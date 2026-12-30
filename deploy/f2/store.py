"""episteme's frozen shards, read from $EPISTEME_HOME the way episteme
writes them, and rendered exactly as src/shard.bend Shard.render does."""
import collections, glob, json, os

HOME = os.environ.get("EPISTEME_HOME") or os.path.expanduser("~/.local/share/episteme")

# src/read.bend Read.prompt
PROMPT = ("You read one slice of a record and find every paragraph that could help answer a question. "
          "Each paragraph starts with a label in square brackets, like [p12]. Return the labels of every "
          "paragraph that is plausibly related to the question: direct answers, definitions, background, "
          "examples, and anything mentioning the same people, terms or events. When unsure, include it. "
          "If nothing is related, return an empty list. Return only labels that appear in the text.")


def shard_dir():
    """shards/<chars>/: chars is shard_tokens * chars_per_token / 100 (src/store.bend Store.cap)"""
    cfg = json.load(open(HOME + "/config.json"))
    return "%s/shards/%d" % (HOME, cfg["shard_tokens"] * cfg["chars_per_token"] // 100)


def source_dir(source):
    """the name of a source's directory (src/shard.bend Shard.dir): the source with % / and . escaped"""
    return source.replace("%", "%25").replace("/", "%2F").replace(".", "%2E")


def sources():
    """each source of the store with its directory, by the directories' names alone"""
    out = {}
    for d in glob.glob(glob.escape(shard_dir()) + "/*/"):
        name = os.path.basename(d.rstrip("/"))
        out[name.replace("%2E", ".").replace("%2F", "/").replace("%25", "%")] = d
    return out


def render(d, path):
    """a shard as {"path", "n", "text", "spans", "authors", "times"}: the text
    Shard.render writes, for each paragraph p<i+1> its (start, end) in the text
    and its own length, and the author and the ts of its record"""
    parts, spans, authors, times, at = [], [], [], [], 0
    for k, it in enumerate(d["items"]):
        rec = it["rec"]
        head = "%s== %s | %s | %s | %s\n" % ("\n" if k else "", rec["source"], rec["ts"], rec["author"], rec["id"])
        parts.append(head)
        at += len(head)
        for (_n, _a, _b, t) in rec["paras"][it["from"] - 1: it["upto"]]:
            line = "[p%d] %s\n" % (len(spans) + 1, t)
            parts.append(line)
            spans.append((at, at + len(line) - 1, len(t)))
            authors.append(rec["author"])
            times.append(rec["ts"])
            at += len(line)
    return {"path": path, "n": d["n"], "text": "".join(parts), "spans": spans, "authors": authors, "times": times}


def read(path):
    d = json.load(open(path))
    return render(d.get("shard", d), path)  # tail.json wraps the open shard


KEPT = int(os.environ.get("SHARDS_MAX", "4096"))


class Store:
    """the shards of each source, in the directory its name says. A source
    is never looked for: a start that read one file of every directory to
    learn whose it is made the first question after it wait for a seek or
    two a source, minutes on a hard disk whatever the question's size.
    The KEPT shards read last are kept as read while their files stay as
    they were (inode, size and time of change; a shard that changed is a new
    file, and the old one is there until it is written), and more when a run
    has more (ahead), which would drop each of its own just before the next
    question of them wants it: a source is asked
    about again and again, and reading its files each time was a quarter of a second of a
    question over seven hundred shards. A caller may add to a shard it is
    given what it works out of it, and changes nothing that is there"""

    def __init__(self):
        self.root = None  # shard_dir() as last read: read again for a shard it lacks, the settings may have changed
        self.kept = collections.OrderedDict()  # path -> ((inode, size, time of change), the shard as read)
        self.most = KEPT  # how many are kept: KEPT, or all of the last run's

    def files(self, source, n):
        """where the source's shard numbered n may lie: its frozen <n>.json, else its open tail"""
        self.root = self.root or shard_dir()
        d = "%s/%s/" % (self.root, source_dir(source))
        return d + "%08d.json" % n, d + "tail.json"

    def ahead(self, shards):
        """of each shard, given by the files it may lie in (files), the first
        that is there asked of the disk, but for those kept as read, and
        none waited for. Asked for all at once, the disk reads them in the
        order they lie, those side by side in one go, while they are taken
        one by one after this (at)"""
        self.most = max(KEPT, len(shards))
        for paths in shards:
            for p in paths:
                if p in self.kept:
                    break
                try:
                    fd = os.open(p, os.O_RDONLY)
                except OSError:
                    continue
                os.posix_fadvise(fd, 0, 0, os.POSIX_FADV_WILLNEED)
                os.close(fd)
                break

    def shard(self, source, n):
        """the source's shard numbered n (its frozen <n>.json, else its open
        tail while that has the number; a tail frozen between the two looks is
        in <n>.json by then, and the new tail is another shard)"""
        got = self.held(source, n)
        if got is None:
            self.root = shard_dir()
            got = self.held(source, n)
        return got

    def held(self, source, n):
        frozen, tail = self.files(source, n)
        for path in (frozen, tail, frozen):
            sh = self.at(path)
            if sh and sh["n"] == n:
                return sh
        return None

    def at(self, path):
        """the shard in the file at path, None when there is no such file;
        OSError when it is there and can't be read"""
        try:
            st = os.stat(path)
        except (FileNotFoundError, NotADirectoryError):
            return None
        stamp = (st.st_ino, st.st_size, st.st_mtime_ns)
        if self.kept.get(path, (None,))[0] != stamp:
            self.kept[path] = (stamp, read(path))
            while len(self.kept) > self.most:
                self.kept.popitem(last=False)
        self.kept.move_to_end(path)
        return self.kept[path][1]


def messages(text, question):
    """src/read.bend Read.messages"""
    return [{"role": "system", "content": PROMPT},
            {"role": "user", "content": text},
            {"role": "user", "content": "Question: " + question}]
