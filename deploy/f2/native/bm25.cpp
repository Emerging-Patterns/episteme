// What BM25 counts of a shard's text, and a question's BM25 over a run's
// shards: plain C++, no device. bm25.py is the one that calls it.
//
// A text's words are its longest runs of a-z and 0-9 once it is lowercase,
// each less one light suffix (stemmed). A shard's counts are one run of
// bytes: a Head; the 64-bit hashes of its words, rising; where each word's
// places begin in the last part, and where the last one's end; each
// paragraph's length in words; and the places themselves, word by word in
// paragraph order: a paragraph, from 0, and how often it holds the word.
// A word is known by its hash alone: two words of one store sharing one is
// a matter of one in millions for a store of ten million different words.
#include <math.h>
#include <stdint.h>
#include <string.h>

#include <algorithm>
#include <unordered_map>
#include <vector>

namespace {

struct Head {
    int32_t paras, words, places, unused;
};

struct Place {
    int32_t para, times;
};

struct Counts {  // a shard's counts where they lie
    const Head *head;
    const uint64_t *hash;
    const int32_t *from, *length;
    const Place *place;
    explicit Counts(const void *p) : head((const Head *)p) {
        hash = (const uint64_t *)(head + 1);
        from = (const int32_t *)(hash + head->words);
        length = from + head->words + 1;
        place = (const Place *)(length + head->paras);
    }
};

long bytes(const Head &h) {
    return sizeof(Head) + 8L * h.words + 4L * (h.words + 1) + 4L * h.paras + 8L * h.places;
}

bool ends(const char *w, int n, const char *suffix, int m) {
    return n > m + 3 && !memcmp(w + n - m, suffix, m);
}

// the hash of a word less its suffix: the first of these it ends with, when more than three letters are left
uint64_t stemmed(const char *w, int n) {
    n -= ends(w, n, "ing", 3) ? 3 : ends(w, n, "edly", 4) ? 4 : ends(w, n, "ed", 2) ? 2 : ends(w, n, "es", 2) ? 2 : ends(w, n, "s", 1) ? 1 : ends(w, n, "ly", 2) ? 2 : 0;
    uint64_t h = 14695981039346656037ull;  // FNV-1a, then its bits stirred
    for (int i = 0; i < n; i++) h = (h ^ (unsigned char)w[i]) * 1099511628211ull;
    h = (h ^ (h >> 32)) * 0xd6e8feb86659fd93ull;
    return h ^ (h >> 32);
}

// each byte of ASCII as a word holds it: a letter in lowercase or a digit; 0 for what ends a word
struct Letters {
    char of[128] = {};
    Letters() {
        for (int c = '0'; c <= '9'; c++) of[c] = c;
        for (int c = 'a'; c <= 'z'; c++) of[c] = of[c - 32] = c;
    }
} const letters;

// the words of the UTF-8 text from *at to its character number `upto`, *place the number of the character at *at:
// each(hash); word is room for as many bytes as the text has. Two letters outside ASCII are written in ASCII in
// lowercase: the Kelvin sign is a k, and the capital I with a dot an i before a dot of its own, which ends the word
template <class Each>
void read(const char *text, long size, long *at, long *place, long upto, char *word, Each each) {
    long i = *at, p = *place;
    int n = 0;
    for (; i < size && p < upto; i++, p++) {
        const unsigned char c = text[i];
        char letter = c < 0x80 ? letters.of[c] : 0;
        bool over = !letter;
        if (c >= 0x80) {
            const int more = c >= 0xf0 ? 3 : c >= 0xe0 ? 2 : 1;
            if (more == 2 && !memcmp(text + i, "\xe2\x84\xaa", 3)) letter = 'k', over = false;
            if (more == 1 && !memcmp(text + i, "\xc4\xb0", 2)) letter = 'i';
            i += more;
        }
        if (letter) word[n++] = letter;
        if (over && n) each(stemmed(word, n)), n = 0;
    }
    if (n) each(stemmed(word, n));
    *at = i, *place = p;
}

}  // namespace

extern "C" {

// the counts of a text of `size` bytes of UTF-8 with n paragraphs, the i-th from character spans[2i] to spans[2i + 1],
// in rising order, written at out: how many bytes they take, whether or not there was room for them
long f2_count(const char *text, long size, int n, const int *spans, void *out, long room) {
    struct Seen {
        int32_t word = -1, last = 0;  // its number by first sight, and its last place
    };
    std::unordered_map<uint64_t, Seen> seen;
    seen.reserve(4096);
    std::vector<uint64_t> hashes;
    std::vector<int32_t> of, length(n);  // of: each place's word
    std::vector<Place> places;
    std::vector<char> word(size);
    long at = 0, place = 0;
    for (int i = 0; i < n; i++) {
        for (; at < size && place < spans[2 * i]; at++) place += at + 1 == size || (text[at + 1] & 0xc0) != 0x80;
        read(text, size, &at, &place, spans[2 * i + 1], word.data(), [&](uint64_t h) {
            length[i]++;
            Seen &w = seen[h];
            if (w.word >= 0 && places[w.last].para == i) {
                places[w.last].times++;
                return;
            }
            if (w.word < 0) {
                w.word = (int32_t)hashes.size();
                hashes.push_back(h);
            }
            w.last = (int32_t)places.size();
            places.push_back(Place{i, 1});
            of.push_back(w.word);
        });
    }
    const Head head = {n, (int32_t)hashes.size(), (int32_t)places.size(), 0};
    if (bytes(head) > room) return bytes(head);
    memcpy(out, &head, sizeof head);
    const Counts c(out);
    std::vector<int32_t> order(head.words), rank(head.words);
    for (int i = 0; i < head.words; i++) order[i] = i;
    std::sort(order.begin(), order.end(), [&](int a, int b) { return hashes[a] < hashes[b]; });
    std::vector<int32_t> from(head.words + 1, 0);
    for (int i = 0; i < head.words; i++) {
        rank[order[i]] = i;
        ((uint64_t *)c.hash)[i] = hashes[order[i]];
    }
    for (int32_t w : of) from[rank[w] + 1]++;
    for (int i = 0; i < head.words; i++) from[i + 1] += from[i];
    std::copy(from.begin(), from.end(), (int32_t *)c.from);
    std::copy(length.begin(), length.end(), (int32_t *)c.length);
    for (size_t i = 0; i < places.size(); i++) ((Place *)c.place)[from[rank[of[i]]]++] = places[i];
    return bytes(head);
}

// a question's BM25 (k1 1.2, b 0.75) over the paragraphs of several shards laid end to end, by their counts, into out,
// a double a paragraph; and how much of the question each paragraph holds, into held: the sum over the words it has, each
// weighed by how few of the shards have it. Only the paragraphs that hold a word of the question are visited, and a word
// it says twice is counted twice
void f2_word_scores(int shards, const void *const *counts, const char *question, long size, double *out, double *held) {
    std::vector<Counts> of;
    std::vector<long> first;
    long n = 0, total = 0;
    for (int s = 0; s < shards; s++) {
        of.emplace_back(counts[s]);
        first.push_back(n);
        for (int i = 0; i < of[s].head->paras; i++) total += of[s].length[i];
        n += of[s].head->paras;
    }
    for (long i = 0; i < n; i++) out[i] = held[i] = 0;
    const double mean = (double)total / (n > 1 ? n : 1);
    std::vector<int> found(shards);  // the word's number in each shard, -1 where it has none
    std::vector<char> word(size);
    long at = 0, place = 0;
    read(question, size, &at, &place, size, word.data(), [&](uint64_t h) {
        long holds = 0, have = 0;  // paragraphs, and shards
        for (int s = 0; s < shards; s++) {
            const uint64_t *a = of[s].hash, *b = a + of[s].head->words, *p = std::lower_bound(a, b, h);
            found[s] = p < b && *p == h ? (int)(p - a) : -1;
            if (found[s] >= 0) holds += of[s].from[found[s] + 1] - of[s].from[found[s]], have++;
        }
        const double idf = log(1 + (n - holds + 0.5) / (holds + 0.5)), rare = log(1 + (shards - have + 0.5) / (have + 0.5));
        for (int s = 0; s < shards; s++) {
            if (found[s] < 0) continue;
            for (int j = of[s].from[found[s]]; j < of[s].from[found[s] + 1]; j++) {
                const Place &p = of[s].place[j];
                out[first[s] + p.para] += idf * p.times * 2.2 / (p.times + 1.2 * (0.25 + 0.75 * of[s].length[p.para] / mean));
                held[first[s] + p.para] += rare;
            }
        }
    });
}

}
