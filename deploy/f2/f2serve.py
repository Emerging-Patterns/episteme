"""F2, an episteme reader: BM25 fused with an attention ranker (model.py).

Trusted, not proved: which paragraphs come first (the fused order, the word
null, WEIGHT, NEIGHBOUR, SHARD, FLOOR). The Bend laws only constrain that
answers are labels and that ask prints the best ranked that fit the budget.

It speaks the reader protocol: GET /health, and POST /v1/chat/completions
for one shard (the messages of src/read.bend Read.request), answered with
{"ids": [...]}. Before a question's reads, episteme posts the run notice
POST /v1/episteme/run {"question", "shards": [{"source", "n"}, ...]}: F2 then
ranks every paragraph of the run's shards together and takes them best
first until BUDGET tokens (characters / 2.55), or until the notice's "depth"
when the question says one that is less (laws/DepthLimitsARankedRun.bend: a
caller that reads only what is printed has the run sifted no deeper, and
episteme then reads fewer shards from their files), and answers "ranked": true
when its store held every named shard (503 when it held only some,
laws/UnrankedRunIsSaid.bend), with "states", how many of the
run's shard states it found on the GPU, in RAM, on disk, or had to prefill,
and how many it did not need ("kept"), had no room for ("words") or no time
("late"; both said to whoever asked in "note"), and with "reads", every shard's
share of the run in the notice's order, each the string a read's reply
holds: {"ids": [...], "ranks": [...]}, beside each label its place among
those the run took, 1 the best. episteme takes those and asks for no shard
(laws/NoticeAnswerTellsReads.bend); one that does not know "reads" reads
each shard by name, POST /v1/episteme/read {"question", "source", "n"},
without its text (laws/RankedReadNamesShard.bend), and each read answers
the same share in the chat completion's shape. episteme prints the
best ranked that fit its own budget (config.json's budget_tokens) and keeps
all of them in run files (laws/BestRankedArePrinted.bend), so BUDGET is how
deep a question can be sifted, not how much it prints. A shard read with no
notice is ranked alone, with SHARD_BUDGET.

A question that names authors (laws/AuthorKeepsNamedAuthors.bend) has them
in its notice, "authors": [...]: the run is scored as any other, over every
paragraph, and the budget is then filled only from paragraphs whose record
is by one of them, so a speaker with a hundredth of the text still gets the
whole budget. Of those, a paragraph is taken only when its attention score,
before it is put in standard units, is at least FLOOR: the question draws
that much more attention to it than the null does. One speaker's lines in a
source are few and short, and without a floor the budget fills with most of
them whatever was asked; with it a question the speaker never spoke to gets
little, sometimes nothing, and episteme then delivers no excerpt. FLOOR is
in the units of the word nulls' score (WORDNULLS above 0). A question that
names no author has no floor: there it cuts the weaker paragraphs beside a
strong one, which an answer of several paragraphs needs.

A question with a since (laws/FilterComesBeforeTheBudget.bend) has it in its
notice, "since": "<ts>", and the budget is likewise filled only from
paragraphs whose record's ts is not before it. That alone sets no floor.

A run is ranked whatever room the device has. A shard's first reading takes
memory in proportion to its length, and the GPU's tier gives up its states
for it. When there is no room even so (the shard is longer than the card can
read, or other programs hold its memory), the shard has no attention scores:
its paragraphs stand by their word score, with the run's mean for the other,
and under an author's name those that hold a word of the question are taken.
That finds less in them: over 136 questions with the longest sixth of each
run's shards read so, three in ten of the paragraphs they would have had
among the first 4,000 tokens stayed there, and nine in ten of the whole
answer. So whoever asked is told, and the first question RETRY_S seconds
later tries the shard again.

A question does not wait for every shard of a large source. Reading a shard
for the first time takes about a second, and reading its kept state from a
hard disk up to a quarter of one, so it would else take minutes the first
time, and the first time after a start. A run scores the shards whose states
are in memory, then reads the others, the likeliest to answer first when
there are more than ENOUGH: those with the best word score, and those with
the paragraph that holds most of the question (places). It stops SOON
seconds after the question came if it has read ENOUGH by then, or else once
it has, and WAIT_S seconds after the question came in any case. Those still
unread stand by their words, as if the device had no room for them. Over 64
judged questions of 65 to 739 shards, and 74 about sixteen novels in 448, an
answer with 96 read held as much of what bears on them as one with every
shard read, within what chance gives. Of shards without a state WAIT_S is
enough for 45 to 80, and with 48 read the first five paragraphs held up to 3
points of recall less. Whoever asked is told how many were not read. Those
are scored for the question afterwards, while no other is being scored
(catch_up), so that it has its whole answer when it is asked again; their
states stay in memory only where there is room, and a question that comes
meanwhile waits for one shard at most. With WAIT_S 0 a question waits for
every shard.

Without a card the processor runs the model (F2_DEVICE), on THREADS threads:
the same library's source, built for it, over the same kept states, and the
scores differ from a card's by a thousandth of their deviation at the median.
It scores two to twelve kept shards a second where a card is held
up by the disk alone, so ENOUGH is 16 there: over 292 judged questions the
likeliest 16 already held 261 of the 265 that a whole reading has among the
first ten paragraphs, where the words alone held 208. WAIT_S is 10 there (in
which some 90 shards were read for those questions, and 263 held), and
a pass that is not through by then is left as it stands: on a busy machine
one now and then took ten times as long as the others. A shard with no state
takes it half a minute: a question never waits for one (WAIT_S 0 apart), has
it by its words, says so, and leaves it to catch_up, whose work is there done
at a low priority and dropped, to be made again, as soon as a question comes.
But beside paragraphs with a score those that have words alone hardly show,
and what nobody has read yet is what was written last. So the question has one
small shard made for it (Run.make): the paragraphs of the unread shards
likeliest by their words, with their neighbours, MADE tokens of them, twice
that when nothing else has been read. It is read first, while the disk brings
the kept states that come after it, and has six seconds of the ten at most:
the likeliest 16 of those fit into the rest. Its state and its scores are
dropped with the question, and the shards' own take their place once catch_up
has read them.
No state is kept in memory (CACHE_GB and RAM_GB 0): the system's cache has the
files, and unpacking one takes longer than reading it. The process has 2.2 GB
at its start, 3.3 after many questions and 4.9 after one over 8,500 shards
(0.7 of it the model's file, which the system can take back): what malloc has
free is handed back every few seconds (trim).

It can stand in for a reader on a card, over the same store and states, for
when that one is stopped or its card is lent: F2_FIRST is the other's URL,
and config.json's pool names both. While the other answers its /health this
one refuses what it is asked with 503, so that episteme passes it over, and
does nothing between questions either. The scores the other has kept it
reads and uses, also those of another version of this code as long as they
mean the same (given), so a question asked again and again is answered at
once by either. Its own go to a file beside them, F2_SCORES with .cpu after
it, which the other never reads. The states it makes are those the other
would make, but for the last digits, and are kept under the same names.

The ranking fuses two scores of each paragraph: BM25 (k1 1.2, b 0.75,
lowercase words, light suffix stemming), and the attention score minus the
same score for the question "N/A", over sqrt(paragraph characters). Each is
put in standard units over the run's paragraphs (less its mean, over its
standard deviation) and the fused score is BM25's plus WEIGHT times the
attention's, so a paragraph a channel singles out stays ahead of one it
merely ranks next. Each paragraph's fused score then gains NEIGHBOUR times
the better of its two neighbours' in the shard, and after that SHARD times
the best score in its shard.

Taking them best first, a paragraph that repeats one already taken is passed
over and the budget goes to the next: both of REPEAT_WORDS words or more, and
the same words in the same order but for at most one in fifty of the longer's
(REPEAT 0.98). A record holds the same text many times over (one brief sent
to several agents, a line that opens every session, a notice printed in every
volume), and the best-scored copy says it once. The test is strict because a
looser one drops statements: two lines that differ in one word of ten (a
commit that moves a pin to another version, "both can" against "neither
can") say different things, and a short line said twice was said twice.
REPEAT 0 takes every paragraph.

A shard's attention scores for a question are kept (the last SCORES
shard-and-question pairs, a few hundred bytes each): the same question over
the same shard text scores the same, so asked again it needs neither the
shard's state nor a pass of the model, and a question asked each hour of a
source that grows costs its new shards only. A run of one shard keeps its
scores apart, its null being another (see wordnulls). The server writes them
to F2_SCORES when it is told to stop and every ten minutes they have changed,
and reads them at its start, so a restart does not cost each standing
question a cold read of every state; a file by another model, other nulls
or another version of this code is left unread. A file that is there and
can't be read (a permission, a disk's error, no file handle left) is not
written over: it is most likely whole, and readable again soon. The reader
says so, serves without it and tries again before each write, of which there
is none until it is read; its scores then join those made meanwhile. One that
is read and isn't whole will not get better: it is moved to F2_SCORES with
.damaged after it, and the scores are written anew.

The same file says which shards were asked about last, whatever made it.
A reader that starts reads their states back from disk into RAM, the last
asked first, until RAM_GB is full (WARM 0 reads none back), and before them
the texts of the SHARDS_MAX shards asked last, seconds in all: a first
question over a large source is nothing but the reading of its states
(a quarter of a second each from a hard disk, two minutes for 448), and
after a restart every question would be a first one. It reads one state at
a time on its own thread and stands back while a run is being scored, so a
question asked meanwhile has the disk. A state whose word null is not kept
yet under this F2_TAIL is still read back (its "N/A" stands in); the first
ask remakes the missing nulls and writes them on the disk writer, so a cold
remake does not fsync the spinning disk under the GPU lock.

A shard's state (model.prefill: the keys and values of the layers a
question reads the shard in, and its linear-attention states) is kept on
the GPU unpacked (CACHE_GB), then in host RAM packed (RAM_GB), then on disk
as those packed bytes under F2_STATES; a miss everywhere is a prefill.
Packed, a state is one run of bytes (model.py), the same in its file, in
RAM and on its way to the GPU; the unpacked states are f2pass's, on the
device, and this process holds each by a handle.

A first question over a large source is the reading of its states, so its
time is their bytes. With a book (F2_BOOK, made once by fit.py from shards
of the store) a state's keys and values are coded together at a few bits a
channel (joint.py), about a third of the bytes; it is unpacked as it
reaches the GPU, where a kept state is held as int8 either way, so a
question over states the GPU holds costs what it did. A state leaving the
GPU is dropped (RAM keeps the packed one it was unpacked from while it has
room, and the disk has it). A state's name on disk is its shard text's,
the model's, the book's and this layout's (names.py): states kept under
another book or by a reader that laid them out otherwise are not read, and
their shards are read anew.
A state is written beside its file, flushed to the disk and then renamed,
and a file that is empty or not a state counts as a miss.
A run scores the shards whose state is on the GPU first, then those in RAM,
then the rest; a reader thread stages the states the GPU lacks up to AHEAD
ahead (read from disk if RAM lacks them, and sent to the GPU by f2pass
through a pinned slab on a stream of its own) while the GPU scores; eviction takes the least
recently used state no run being scored reads later. A run bigger than the
tiers so hits what they hold, where a fixed order under plain LRU evicts
each state just before it is needed and never hits. When a state in RAM
is needed and the GPU holds only states the runs being scored have read, it
is scored from a copy that is not kept: promoting it would push one of
their own states out, and the next question would bring that one up
again. Such a copy is unpacked no further than the pass needs (with a book:
to half precision, not on to the tier's int8). RAM keeps the packed copy
of a state it hands to the GPU, and of one read from disk while it has
room; it evicts those copies first.
The GPU's tier gives way to the work beside it. What a call of the model
needs on the device is its own and varies (the first reading of a long
shard over a gigabyte, a pass over long shards one and a half, of which
f2pass keeps the buffers): when the device has no room for a call, f2pass
first gives back what no call has in hand and tries again, and if there is
still none the reader drops the GIVE_GB of the tier used least recently and
calls again, then twice as much, until there is room or the tier is empty
(roomy). So CACHE_GB is chosen for speed, near what the card holds, and not
for the largest call.

The scoring is done in passes (model.tail), the GPU lock held for one pass
at a time: up to BATCH shards, each scored for several questions at once.
A pass is led by one run, for its next shards, and takes with it the other
runs that wait for the same shards, so questions asked together of one
source (a caller that sends eight at once) share each state's reading and
unpacking and are scored in the same passes, a shard's keys and values held
once for all of them; a run of another source leads its own passes between
(one that has read a new shard ends there when another run waits, so each
pass of either waits for one such reading, not for eight). Each run still
gets a score for every shard it names, as if it had scored them alone. A
pass holds at most PASS tokens of questions' tails over its shards and questions together (the memory a
pass takes grows with them), so the more questions wait, the fewer shards a
pass takes.

What a question needs of its shards that does not depend on the question is
kept from one question to the next: the shards as read from the store
(SHARDS_MAX of them, or all of a bigger run's, each while its file stays as it was), each with what
BM25 counts of it (bm25.py), and the paragraphs of the LOTS sets of shards
asked about last.

Host copies are plain pageable memory, never pinned (only the SLABS slabs
of SLAB_MB a state passes through on its way to the GPU are, in f2pass).
At most SAVES new states wait for the disk writer; a prefill past that
waits for a slot, so the queue cannot hold states RAM_GB evicted.

Setup: this directory is a uv project (pyproject.toml, uv.lock). With the
CUDA 12 toolkit's bin first on PATH,
  UV_PROJECT_ENVIRONMENT=<venv> uv sync --no-editable
makes the venv (the tokenizer's library and little else) and builds into it
f2pass, which runs the model and holds, packs and unpacks the states, in
C++ and CUDA (native/, meson.build); run it again after a change under
native/. Without that toolkit the library for the processor alone is built
(x86-64 with AVX2, by the C++ compiler). There is no PyTorch in it: fit.py alone uses it (--group fit). The
weights:
  uvx --from huggingface_hub hf download Qwen/Qwen3.5-0.8B --local-dir $EPISTEME_HOME/f2/qwen08
(of which the reader reads the safetensors file and tokenizer.json).
Run: EPISTEME_HOME=... <venv>/bin/python f2serve.py, then point config.json's
pool at http://127.0.0.1:<PORT>. One CUDA GPU with about 10 GB at the
defaults, or none: 6 GB of memory and six threads or more.
Once the store has shards, EPISTEME_HOME=... python fit.py (reader stopped,
a few minutes, in an environment made with --group fit) makes the book;
start the reader again after it.
No state is removed here: EPISTEME_HOME=... python prune.py removes those
no shard of the store names any more (names.py says the names).
A packed state's host memory is a mapping of its own (f2pass.memory), so no
setting of the allocator is asked for. GLIBC_TUNABLES=glibc.malloc.hugetlb=1
in particular, which an earlier layout gained by, now gains nothing.

Under a cgroup memory.high (a systemd unit's MemoryHigh=) the RAM tier is
cut to that limit less HEADROOM_GB: a process over memory.high is throttled
until it barely answers, and it also evicts whenever the process's resident
memory is within MARGIN_GB of the limit, since what the process holds beyond
the tier varies.
Without a card a shard's first reading takes the process's own memory, 60 kB a
token (takes), and nobody waits for it. So under a memory.high or a memory.max
it is looked at before each one whether it fits (first_reading). If not, the
texts and counts that can be made again are given up (let_go), and if it
still does not, the shard stands by its words: whoever asks is told, the log
has a line, and it is tried again when there is room for it (unfit).

env: EPISTEME_HOME, PORT (18112), F2_DEVICE (cuda, or cpu with no card), THREADS (without a card: a quarter of those there are),
WARM (1), BUDGET (32000), SHARD_BUDGET (120), CACHE_GB (7; without a card 0), GIVE_GB (1), RETRY_S (600), WAIT_S (45; without a card 10), ENOUGH (96; without a card 16), RAM_GB (24; without a card 0), HEADROOM_GB (8), MARGIN_GB (2), SAVES (4), AHEAD (8), SLABS (12), SLAB_MB (64), SHARDS_MAX (4096), LOTS (4), SCORES (65536), BATCH (8; without a card 4), PASS (768), MADE (2200; without a card alone, 0 makes none), WEIGHT (0.3), NEIGHBOUR (0.4), FLOOR (0.001), SHARD (0.2), REPEAT (0.98), REPEAT_WORDS (6), F2_MODEL ($EPISTEME_HOME/f2/qwen08),
F2_STATES ($EPISTEME_HOME/f2/states), F2_SCORES ($EPISTEME_HOME/f2/scores.f2), F2_BOOK ($EPISTEME_HOME/f2/book.f2),
F2_TAIL (none), F2_FIRST (none).

With F2_TAIL, a safetensors file of attention projections under the model's
own names, a question's tail pass uses those projections in place of the
model's: the question's side of the reader trained to read better, while a
shard is still read by the model as it is. So no kept state depends on the
file, and it may be given, changed or taken away over a store as it stands;
a shard's word null and a kept score are tail passes' numbers and are made
again under it (their names and what made them take the file's bytes).
"""
import array, collections, copy, ctypes, difflib, hashlib, http.client, itertools, json, math, os, random, re, signal, struct, sys, threading, time, traceback, types, urllib.request
from multiprocessing.pool import ThreadPool
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
# A tail pass takes temporaries whose sizes follow the batch's longest shard
# and the question's length, so no two passes ask for the same blocks; the
# stock allocator keeps each size it has handed out and the card fills with
# blocks nothing uses.
# Expandable segments hand a freed block's pages to the next size.
import f2pass
import store
import names
import model
import bm25

CARD = f2pass.DEVICE == "cuda"  # whether a card runs the model, or this machine's processor
PORT = int(os.environ.get("PORT", "18112"))
BUDGET = float(os.environ.get("BUDGET", "32000"))
SHARD_BUDGET = float(os.environ.get("SHARD_BUDGET", "120"))
CACHE_BYTES = float(os.environ.get("CACHE_GB", "7" if CARD else "0")) * 1e9
RAM_BYTES = float(os.environ.get("RAM_GB", "24" if CARD else "0")) * 1e9
HEADROOM = float(os.environ.get("HEADROOM_GB", "8")) * 1e9
MARGIN = float(os.environ.get("MARGIN_GB", "2")) * 1e9
HIGH = None  # this process's memory.high in bytes, set at startup
PAGE = os.sysconf("SC_PAGE_SIZE")
SAVES = int(os.environ.get("SAVES", "4"))
AHEAD = int(os.environ.get("AHEAD", "8"))
WORDNULLS = int(os.environ.get("WORDNULLS", "6"))
NULL = float(os.environ.get("NULL", "1.6"))
# multiply the kept word-null vector at score time (wn files already hold
# NULL). 1.0 leaves them as written; other values retune without remaking wn.
NULL_SCALE = float(os.environ.get("NULL_SCALE", "1.0"))
GIVE_BYTES = float(os.environ.get("GIVE_GB", "1")) * 1e9
RETRY = float(os.environ.get("RETRY_S", "600"))
WAIT = float(os.environ.get("WAIT_S", "45" if CARD else "10"))
SOON = 10  # seconds a run goes on for once it has read ENOUGH of the shards that were not in memory
ENOUGH = int(os.environ.get("ENOUGH", "96" if CARD else "16"))
BATCH = int(os.environ.get("BATCH", "8" if CARD else "4"))
PASS = min(int(os.environ.get("PASS", "768")), model.TOKENS)
MADE = 0 if CARD else float(os.environ.get("MADE", "2200"))  # tokens of the shard made for a question of what nobody has read (Run.make)
SHARE = 0.6  # of a question's time that it may take when kept states are to be read too: on a busy machine it would take it all
LOTS_MAX = int(os.environ.get("LOTS", "4"))
SCORES_MAX = int(os.environ.get("SCORES", "65536"))
WEIGHT = float(os.environ.get("WEIGHT", "0.3"))
ALONE = 1.0  # in the place of WEIGHT when a made shard's scores are all a question has
NEIGHBOUR = float(os.environ.get("NEIGHBOUR", "0.4"))
FLOOR = float(os.environ.get("FLOOR", "0.001"))
SHARD = float(os.environ.get("SHARD", "0.2"))
REPEAT = float(os.environ.get("REPEAT", "0.98"))
REPEAT_WORDS = int(os.environ.get("REPEAT_WORDS", "6"))
STATES_DIR, WN_DIR = names.STATES_DIR, names.WN_DIR
CARDS_PATH = os.environ.get("F2_SCORES") or store.HOME + "/f2/scores.f2"  # where a reader on a card keeps its scores
SCORES_PATH = CARDS_PATH if CARD else CARDS_PATH + ".cpu"
A_PASS = 0.8e9  # the most bytes a pass takes without a card: it was 0.7 GB over the four longest shards, of 45,000 tokens, and 0.24 over four ordinary ones
FIRST = os.environ.get("F2_FIRST", "").rstrip("/")  # the URL of the reader that this one stands in for
WARM = int(os.environ.get("WARM", "1"))
CHARS_PER_TOKEN = 2.55
GPU = threading.Lock()  # the model, the state tiers, ASKING and STAGED: held for one pass at a time
META = threading.RLock()  # LOTS, SCORES, RUNS and the store
WANT = [0]  # runs waiting for or holding the GPU lock
BUSY = (ctypes.c_int * 1)()  # runs being scored
PENDING_WN = []  # (k, state, na) waiting for a batched word-null remake under the GPU lock
FULL = {}  # shard key -> when the device last had no room for the shard, for RETRY seconds: no run gives up the GPU's tier for it again so soon; without a card what its first reading takes, until there is that much (unfit)


class Turn:
    """the GPU lock for one batch. A run that sees another waiting when it
    lets go sleeps a moment, so the lock goes round instead of back to it"""

    def __enter__(self):
        with META:
            WANT[0] += 1
        GPU.acquire()

    def __exit__(self, *exc):
        GPU.release()
        with META:
            WANT[0] -= 1
            others = WANT[0] > 0
        if others:
            time.sleep(0.002)


class Asked:
    """a question at work, from before its shards' texts are read: what is done for nobody gives way to it (BUSY)"""

    def __enter__(self):
        with META:
            BUSY[0] += 1

    def __exit__(self, *exc):
        with META:
            BUSY[0] -= 1


def limit(name):
    """this process's cgroup memory.high or memory.max in bytes, or None
    when there is no limit or no cgroup v2 file to read"""
    try:
        rel = open("/proc/self/cgroup").read().strip().rsplit("::", 1)[1]
        text = open("/sys/fs/cgroup" + rel + "/" + name).read().strip()
        return None if text == "max" else float(text)
    except (OSError, IndexError, ValueError):
        return None


def under(ram, high, headroom):
    """the RAM tier that stays under a memory.high: above it the kernel
    throttles the process until it barely runs, so the tier leaves headroom
    for everything else the process holds (the weights' host side, Python,
    term counts, states on their way to disk)"""
    return ram if high is None else max(0.0, min(ram, high - headroom))


def resident():
    """this process's resident bytes"""
    return int(open("/proc/self/statm").read().split()[1]) * PAGE


def to_spare():
    """the bytes this process can still take before the lesser of its
    cgroup's limits, all there are when it has none. What counts against it
    is memory that no file has: the system can take back the mapped weights
    and the cache of the states' files"""
    limits = [x for x in map(limit, ("memory.high", "memory.max")) if x is not None]
    _, size, shared = map(int, open("/proc/self/statm").read().split()[:3])
    return min(limits, default=math.inf) - (size - shared) * PAGE


def takes(shard):
    """the bytes a shard's first reading takes at its height without a card,
    beside what the process holds: every token's rows of a layer are held at
    once. Measured with shards of 14,232, 20,251 and 45,002 tokens, which
    took 1.08, 1.41 and 2.92 GB: 60 kB a token and 0.25 GB. A tenth is added"""
    return 1.1 * (60e3 * model.count(shard["text"]) + 0.25e9)


TRIMMED = [0.0]  # when freed memory was last handed back to the system


def trim():
    """hand the allocator's freed memory back to the system, at most once
    every 5 s: a state's small tensors (its linear-attention states, under
    the mmap threshold) are freed into malloc's arenas, which keep them, so
    the process grew by gigabytes as states came and went"""
    if time.time() - TRIMMED[0] > 5:
        try:
            ctypes.CDLL("libc.so.6").malloc_trim(0)
        except (OSError, AttributeError):
            pass
        TRIMMED[0] = time.time()


def let_go():
    """what can be made again given up and handed back to the system: the
    texts the store keeps, what is counted of them (LOTS), and the hold on
    them of the runs that have their answer (LEFT), which are 1.4 GB after a
    question over 8,500 shards. A run being scored keeps what it has. The
    caller holds the GPU lock"""
    if not STORE.kept and not LOTS and all(isinstance(run.shards, Again) for run in LEFT.values()):
        return
    with META:
        STORE.kept.clear()
        LOTS.clear()
    for run in LEFT.values():
        run.let_go()
    TRIMMED[0] = 0.0
    trim()


def first_reading(shard):
    """a shard read for the first time (model.prefill). Without a card that
    takes the process's own memory, gigabytes for the longest, and nobody
    waits for it, so it must not end the process: when the limit leaves too
    little, what can be made again is given up first, and NoRoom is raised
    when that is not enough"""
    if not CARD:
        need = takes(shard)
        if need > to_spare():
            let_go()
            if need > to_spare():
                raise f2pass.NoRoom("%.1f GB for a first reading, and the limit leaves %.1f" % (need / 1e9, to_spare() / 1e9))
    return roomy(lambda: model.prefill(shard))


def unfit(k, room):
    """whether the shard k had no room lately and is not tried again yet:
    for RETRY seconds on a card, else until its first reading fits into
    room, or somebody has read it"""
    if k not in FULL:
        return False
    return time.time() - FULL[k] < RETRY if CARD else FULL[k] > room and not STATES.kept(k)


def tight():
    """whether the process is within MARGIN of its memory.high, after
    handing freed memory back: what it holds beyond the RAM tier is not
    constant, so the tier also gives way to what is measured"""
    if HIGH is None or resident() <= HIGH - MARGIN:
        return False
    trim()
    return resident() > HIGH - MARGIN


def said(text):
    """a paragraph's words as written, lowercase, in order"""
    return re.findall(r"[a-z0-9]+", text.lower())


def repeats(a, b):
    """whether word lists a and b say the same thing over: each of
    REPEAT_WORDS words or more, and the same words in the same order but for
    at most a share 1 - REPEAT of the longer's"""
    n, m = sorted((len(a), len(b)))
    if REPEAT <= 0 or n < REPEAT_WORDS or n < REPEAT * m:
        return False
    if a == b:
        return True
    sm = difflib.SequenceMatcher(None, a, b, autojunk=False)
    if sm.quick_ratio() * (n + m) / 2 < REPEAT * m:  # too few words in common, whatever their order
        return False
    return sum(x.size for x in sm.get_matching_blocks()) >= REPEAT * m


key = names.key


def key_of(sh):
    """a shard's key, worked out once for a shard the store keeps read"""
    return sh.get("key") or sh.setdefault("key", key(sh["text"]))


def counts_of(sh):
    """what BM25 counts of a shard (bm25.count), worked out once for a shard the store keeps read"""
    return sh.get("counts") or sh.setdefault("counts", bm25.count(sh))


def roots(sh):
    """the square roots of a shard's paragraphs' lengths in characters, at
    least 1: what a paragraph's attention score is taken over"""
    if "roots" not in sh:
        sh["roots"] = array.array("f", [math.sqrt(max(x[2], 1)) for x in sh["spans"]])
    return sh["roots"]


def parse(text):
    """a shard from its rendered text alone: its [pN] lines in order"""
    starts, n = [], 1
    for m in re.finditer(r"(?m)^\[p(\d+)\] ", text):
        if int(m.group(1)) == n:
            starts.append(m.start())
            n += 1
    spans = []
    for i, a in enumerate(starts):
        seg = text[a:starts[i + 1] if i + 1 < len(starts) else len(text)].rstrip("\n")
        cut = seg.find("\n== ")
        seg = seg if cut < 0 else seg[:cut]
        spans.append((a, a + len(seg), len(seg) - len("[p%d] " % (i + 1))))
    return {"path": None, "text": text, "spans": spans}


def rss():
    """this process's resident and shared (pinned shows as shared) GB"""
    f = dict(l.split(":", 1) for l in open("/proc/self/status") if ":" in l)
    return {k: int(f[k].split()[0]) / 1e6 for k in ("VmRSS", "RssShmem")}


def write(data, path):
    """bytes saved at path whole or not at all: written beside it, flushed
    to the disk, then renamed. Renamed without the flush, a file whose
    blocks had not reached the disk when the host went down comes back empty"""
    with open(path + ".tmp", "wb") as f:
        f.write(data)
        f.flush()
        os.fsync(f.fileno())
    os.replace(path + ".tmp", path)


def kept(path):
    """whether path holds a saved object: a file that is not empty"""
    try:
        return os.path.getsize(path) > 0
    except OSError:
        return False


NULLS = b"F2NULL1\n"  # a null vector's file opens with it: then its floats


def floats(path):
    """the null vector kept at path"""
    raw = open(path, "rb").read()
    if raw[:8] != NULLS:
        raise ValueError("%s is not a null vector's file" % path)
    return array.array("f", raw[8:])


class States:
    """shard states and the scores taken from theirs (their nulls): on the
    GPU unpacked (model.State), then in host RAM packed (bytes), then on
    disk as those bytes"""

    def __init__(self):
        self.gpu, self.ram = collections.OrderedDict(), collections.OrderedDict()
        self.gpu_b = self.ram_b = 0
        self.n = collections.Counter()
        self.used = {}  # GPU key -> the run that read it last
        self.bad = set()  # keys whose file was found to be no state or a damaged one
        os.makedirs(STATES_DIR, exist_ok=True)
        self.writer = ThreadPool(1)
        self.reader = ThreadPool(1)
        self.slots = threading.BoundedSemaphore(SAVES)

    def path(self, k):
        return names.state(k)

    @staticmethod
    def victim(tier, keep):
        """the least recently used key not in keep, else the least recently used"""
        return next((k for k in tier if k not in keep), next(iter(tier)))

    def put_gpu(self, k, st, size, keep=()):
        """an evicted state is dropped: RAM has the packed one it was
        unpacked from while it has room, and the disk has it"""
        self.gpu[k] = (st, size)
        self.gpu_b += size
        while self.gpu_b > CACHE_BYTES and len(self.gpu) > 1:
            k2 = self.victim(self.gpu, keep | {k})
            self.gpu_b -= self.gpu.pop(k2)[1]
            self.used.pop(k2, None)

    def put_ram(self, k, st, size, keep=()):
        """eviction takes host copies of states on the GPU first, then by
        victim: the RAM tier is spent on states the GPU lacks"""
        self.ram[k] = (st, size)
        self.ram_b += size
        while (self.ram_b > RAM_BYTES or tight()) and len(self.ram) > 1:
            k2 = next((x for x in self.ram if x in self.gpu and x != k), None)
            (_, s2) = self.ram.pop(k2 if k2 is not None else self.victim(self.ram, keep))
            self.ram_b -= s2

    def clear(self, size):
        """whether RAM has room for size more bytes, once it gave up as many
        host copies of states the GPU holds as that takes: nothing leaves
        memory by it"""
        while self.ram_b + size > RAM_BYTES or tight():
            dup = next((x for x in self.ram if x in self.gpu), None)
            if dup is None:
                return False
            self.ram_b -= self.ram.pop(dup)[1]
        return True

    def spare(self, k, st, size):
        """a host copy of a state read from disk kept in RAM, if RAM has the
        room (clear): one kept of a state going to the GPU makes its later
        eviction cost nothing, and one of a state scored in passing saves
        its next read from disk"""
        if k not in self.ram and self.clear(size):
            self.ram[k] = (st, size)
            self.ram_b += size

    def give(self, most):
        """the least recently used states of the GPU's tier dropped, most
        bytes of them: whether any was. RAM and the disk have them"""
        gone = 0
        while self.gpu and gone < most:
            k, (_, size) = self.gpu.popitem(last=False)
            self.gpu_b -= size
            self.used.pop(k, None)
            gone += size
        if gone:
            self.n["given"] += 1
        return gone > 0

    def save(self, k, blob):
        try:
            model.seal(blob)
            write(blob, self.path(k))
        finally:
            self.slots.release()

    def save_null(self, k, wn):
        """a word null written off the GPU lock: the spinning disk's fsync
        must not stall a pass (cold-speed-61)"""
        try:
            write(NULLS + wn.tobytes(), self.null_path(k))
        except OSError:
            pass

    @staticmethod
    def null_path(k):
        return names.null(k)

    def kept(self, k):
        """whether disk holds k's state: an empty file is not one"""
        return kept(self.path(k))

    def near(self, k):
        """whether k's state is in memory, the GPU's or the host's"""
        return k in self.gpu or k in self.ram

    def ready(self, k):
        """whether scoring k is all that is left to do of it. A card has a
        state from the host's memory before it is through with the one
        before; the processor takes longer to unpack one than to read it, so
        there only an unpacked one is"""
        return k in self.gpu or CARD and k in self.ram

    def load(self, k):
        """k's packed state and its word null from disk, the null None when
        it was not made yet. Whoever reads the state reads both: a null read
        by the passes' thread while this one reads the next state had the
        two seek against each other, a third of a hard disk's time. A state
        that is not what was written raises ValueError, and is said in the
        log the first time: whoever needs it reads the shard anew"""
        with open(self.path(k), "rb", buffering=0) as f:
            room = f2pass.memory(os.fstat(f.fileno()).st_size)
            blob = room[:f.readinto(room)]
        try:
            model.check(blob)
        except ValueError as e:
            if k not in self.bad:
                print("the state at %s is %s; a question that needs it reads its shard anew" % (self.path(k), e), flush=True)
                self.bad.add(k)
            raise
        return blob, self.try_null(k, f2pass.head(blob).null)

    def stage(self, k):
        """k's packed state as the host holds it (from RAM, else read from
        disk), its word null (None when not made yet), its ticket on the way
        to the GPU (f2pass lays it in a pinned slab and sends it on a stream
        of its own, so the transfer runs while the GPU scores other shards),
        and whether RAM had it"""
        got = self.ram.get(k)
        blob, null = got[0] if got is not None else self.load(k)
        return blob, null, model.stage(blob), got is not None

    def prefetch(self, k):
        """k's state staged on the reader thread: read from disk if RAM
        lacks it, and sent to the GPU, while the GPU scores other shards"""
        return self.reader.apply_async(self.staged, (k,))

    def staged(self, k):
        """stage(k), or None when it failed: the device had no room for the
        state, or its file is none. Whoever needs the state then takes it
        with nothing staged (get), where a failure is dealt with. The error
        itself is not handed on: a result that raises it is held by the frames
        it is raised through, and they by it, so the pass that waited, with
        all the states it had on the device, stayed until Python looked for
        cycles, and the device had no room for the next question's either"""
        try:
            return self.stage(k)
        except Exception:
            return None

    def try_null(self, k, many):
        """k's word null from its file, a score for each of its many
        paragraphs, or None when it was not made yet, cannot be read or
        holds another number of them: it is made again then"""
        if WORDNULLS <= 0:
            return None
        try:
            if kept(self.null_path(k)):
                wn = floats(self.null_path(k))
                return wn if len(wn) == many else None
        except (OSError, ValueError):
            pass
        return None

    def wordnulls(self, need, pool):
        """word nulls for several (k, state, na): each the vector taken from
        k's scores, NULL times the mean score of WORDNULLS nulls in the shape
        of a question, "What about <8 words>?", the words drawn from pool
        (words of the run's shards) by a seed that is the shard's key; kept
        in a file beside the state and in the tiers. With no words to draw it
        is the "N/A" score na. Each shard draws its own questions, so the
        missing ones are scored a shard at a time (a shared pass over every
        question would waste work on the cross terms); their files are
        written on the disk writer, so that no fsync is waited for under the
        GPU lock. Answers {k: null}."""
        out, words = {}, None
        for k, state, na in need:
            wn = self.try_null(k, len(na))
            if wn is None:
                if words is None:
                    words = pool() if pool is not None else []
                if len(words) < 64:
                    out[k] = na
                    continue
                wn = wordnull(state, k, words)
                self.writer.apply_async(self.save_null, (k, wn))
            out[k] = wn
            for tier in (self.gpu, self.ram):
                if k in tier:
                    (st, _old), size = tier[k]
                    tier[k] = ((st, wn), size)
        return out

    def own(self, k, keep, among):
        """whether the state that would leave the GPU for k is one that a
        run being scored (among, their numbers) has read: the GPU then holds
        only those runs' own states"""
        return bool(among) and bool(self.gpu) and self.used.get(self.victim(self.gpu, keep | {k})) in among

    def get(self, k, shard, keep=frozenset(), loading=None, run=None, pool=None, among=None):
        """k's state on the GPU and its null; eviction spares the keys in
        keep (those the runs being scored read later) while any other state
        is resident. loading is a prefetch of k, if one was started; run
        numbers the run that asks, among the runs being scored with it
        (itself when not said). With no run it is read for a question that
        has its answer (catch_up), and no state leaves memory for it. A
        state the GPU has no place for is scored from a copy that is not
        kept there (passing)"""
        among = among if among is not None else frozenset() if run is None else frozenset((run,))
        if k in self.gpu:
            self.gpu.move_to_end(k)
            self.used[k] = run
            self.n["gpu"] += 1
            return self.gpu[k][0]
        try:  # a file that is not a state (cut short, another layout's) is a miss like an empty one: the shard is read anew
            have = loading.get() if loading is not None else None
            if have is None:  # nothing was staged: it is sent as it is taken, with room made for it
                if k in self.ram:
                    have = self.ram[k][0] + (None, True)
                elif self.kept(k):
                    have = self.load(k) + (None, False)
        except (OSError, ValueError):
            have = None
        new = have is None
        if new:
            have = first_reading(shard), self.try_null(k, len(shard["spans"])), None, False
        blob, null, ticket, had = have
        if k in self.ram:
            self.ram.move_to_end(k)
        size = model.unpacked(blob)
        passing = size > CACHE_BYTES or self.gpu_b + size > CACHE_BYTES and (run is None or not new and self.own(k, keep, among))
        staged = [ticket]  # spent by the first try, whatever comes of it

        def unpacked():
            sent = staged.pop() if staged else None
            return model.take(sent, blob, kept=not passing) if sent is not None else model.unpack(blob, kept=not passing)
        there = roomy(unpacked)
        if new:
            model.null(blob, roomy(lambda: model.scores(there, "N/A")))
            self.slots.acquire()
            self.writer.apply_async(self.save, (k, blob))
        # A word null remade under a new F2_TAIL (or missing after rewarm used
        # the state's "N/A") is not scored here: the pass collects them and
        # remakes a BATCH at a time (wordnulls), so a cold ask does not run
        # one null pass and one fsync a shard under the GPU lock. RAM keeps
        # None for it, the GPU's tier the "N/A" score that stands in
        st = (there, null)
        if null is None:
            st = (there, model.null(blob))
            if WORDNULLS > 0:
                PENDING_WN.append((k,) + st)
        self.n["prefill" if new else "ram" if had else "disk"] += 1
        if passing and run is not None and RAM_BYTES > 0 and k not in self.ram:  # into RAM as a state leaving the GPU would go: over what the run does not read later
            self.put_ram(k, (blob, null), len(blob), keep)
        else:
            self.spare(k, (blob, null), len(blob))
        if not passing:
            self.put_gpu(k, st, size, keep)
            self.used[k] = run
        return st


def roomy(call):
    """call(), a call of the model's; and when the device has no room for
    it, though f2pass gave back what no call had in hand, again with states
    of the GPU's tier given up, those used least recently first: GIVE_BYTES
    of them, then twice that, until there is room or the tier is empty
    (NoRoom then: other programs hold the device's memory, or the call needs
    more than it has). So the tier's size says how many states are at hand
    and not what the largest call may need beside them: a shard's first
    reading takes room in proportion to its length, gigabytes for the
    longest. The states a pass has in hand are its own for as long as it
    holds them; those given up are unpacked again when they are next asked"""
    most = GIVE_BYTES
    while True:
        try:
            return call()
        except f2pass.NoRoom:
            if not STATES.give(most):
                raise
            most *= 2


def wordnull(state, seed, words):
    """a word null (States.wordnulls): NULL times the mean score of WORDNULLS questions of eight of the words each"""
    rnd = random.Random(seed)
    qs = ["What about " + " ".join(rnd.choice(words) for _ in range(8)) + "?" for _ in range(WORDNULLS)]
    rows = roomy(lambda: model.tail([state], qs))[0]
    return array.array("f", [NULL * sum(x) / len(rows) for x in zip(*rows)])


def net(row, null, sh):
    """a shard's scores less their null, over the roots (f2pass.less): in single precision, step by step"""
    if NULL_SCALE != 1.0 and null is not None:
        null = array.array("f", (x * NULL_SCALE for x in null))
    return f2pass.less(row, null, roots(sh))


def scored(states, qs):
    """each state's scores for each question (model.tail), in passes of half
    as many shards while the device has no room for one of all; None for a
    shard it has none for alone"""
    try:
        return roomy(lambda: model.tail(states, qs))
    except f2pass.NoRoom:
        if len(states) < 2:
            return [None]
        half = len(states) // 2
        return scored(states[:half], qs) + scored(states[half:], qs)


SCORES = collections.OrderedDict()  # (shard key, question, whether the run had other shards) -> its paragraphs' attention scores
CHANGED = [False]  # whether SCORES holds a score its file lacks
RECALLED = [False]  # whether the scores its file held at the start are in SCORES, or can't be: until then it is not written over
KEEPING = threading.Lock()  # one writer of the scores' file at a time


HERE = os.path.dirname(os.path.abspath(__file__))
CODE = hashlib.sha1(b"".join(open(os.path.join(HERE, f), "rb").read() for f in ("f2serve.py", "model.py"))).hexdigest()


SCORED = 1  # raised when a score is made in another way (tests/reader.py asks for it): tells a reader without a card that a card's scores are not like its own


def made_by():
    """what a kept score depends on besides the shard's text and the
    question: what it means (the model, the nulls, the tail's weights and
    how it is made of them), this reader's code as it was read when the
    process began, and what runs its tail passes (a change to how a score is
    made must not find the scores the old code made)"""
    return [[model.VERSION, WORDNULLS, NULL, names.TAIL_ID, SCORED], CODE, model.by()]


KEPT = b"F2SCORE1"  # the kept scores' file opens with it


def keep(path):
    """the kept scores written at path, least recently used first: after
    KEPT and a length, JSON of what made them, their keys and their
    lengths, then the scores end to end as floats. An empty SCORES does not
    overwrite a file that still names the shards asked about last: rewarm
    and lately read those keys even when made_by has changed (a new F2_TAIL
    drops the scores themselves, not the shard list). Beside them the last
    store.KEPT shards the file before named and ours does not, asked before
    all of ours: a list of their own, since a key among the scores is a
    score to recall. And the files of the shards the store read last, for
    the next start to read (rewarm_texts), those of the file before ours
    first"""
    with KEEPING:
        if not RECALLED[0]:
            recall(path)
        prior, before = lately(path)
        os.makedirs(os.path.dirname(path) or ".", exist_ok=True)
        with META:
            items, CHANGED[0], files = list(SCORES.items()), False, list(STORE.kept)
        if not items:
            return
        have = {k[0] for k, _ in items}
        shards = [k for k in prior if k not in have][:store.KEPT][::-1]
        keys = [k for k, _ in items]
        lens = [len(v) for _, v in items]
        now = set(files)
        files = ([f for f in reversed(before) if f not in now] + files)[-store.KEPT:]
        said = json.dumps({"by": made_by(), "keys": keys, "lens": lens, "shards": shards, "files": files}).encode()
        body = b"".join(v.tobytes() for _, v in items)
        try:
            write(KEPT + struct.pack("<Q", len(said)) + said + body, path)
        except OSError:
            CHANGED[0] = True  # the next time then
            raise


def kept_scores(path):
    """what keep wrote at path: what it said, and the scores end to end;
    None when no file is there, or an empty one. OSError when it can't be
    read, ValueError when it is not whole"""
    try:
        raw = open(path, "rb").read()
    except FileNotFoundError:
        return None
    if not raw:
        return None
    if raw[:8] != KEPT:
        raise ValueError("not a file of kept scores")
    try:
        n = struct.unpack_from("<Q", raw, 8)[0]
        said, flat = json.loads(raw[16:16 + n]), array.array("f", raw[16 + n:])
        if not len(said["keys"]) == len(said["lens"]) or sum(said["lens"]) != len(flat):  # a question it has the end of would be ranked by the wrong scores
            raise ValueError("cut short")
    except (struct.error, LookupError, TypeError) as e:
        raise ValueError("not whole: %r" % e) from e
    return said, flat


def last_first(said, flat):
    """each score that keep wrote, with its key, the last asked first"""
    at = len(flat)
    for k, n in zip(reversed(said["keys"]), reversed(said["lens"])):
        at -= n
        yield tuple(k), flat[at:at + n]


def recall(path):
    """the scores kept at path taken into SCORES, as asked before those that
    are there; how many it holds then. A file that is missing, empty, or not
    made by this model, these nulls and this code gives none, and neither
    does one that is not whole, which is moved aside. OSError when it can't
    be read"""
    try:
        said, flat = kept_scores(path) or ({}, None)
    except ValueError as e:
        os.replace(path, path + ".damaged")
        print("the kept scores are none (%s): %s is now %s.damaged" % (e, path, path), flush=True)
        said = {}
    with META:
        if said.get("by") == made_by():
            for k, score in last_first(said, flat):
                if k not in SCORES and len(SCORES) < SCORES_MAX:
                    SCORES[k] = score
                    SCORES.move_to_end(k, last=False)
        RECALLED[0] = True
        return len(SCORES)


GIVEN = [None, {}]  # a card's scores as given read them last: which file that was, and what it holds


def given():
    """the scores that a reader on a card keeps in CARDS_PATH, for one
    without a card, which takes them before its own. Read again when the
    file has changed, and never written. A reader of another version may have
    made them, as long as they mean the same (made_by): two readers are not
    always started anew at once, and with CODE compared every change of a
    line would leave this one without them until the other has made all of
    them again. A file that is missing or can't be used gives none, and is
    that reader's to deal with"""
    try:
        st = os.stat(CARDS_PATH)
        stamp = (st.st_ino, st.st_size, st.st_mtime_ns)
        if stamp != GIVEN[0]:
            said, flat = kept_scores(CARDS_PATH) or ({"by": None}, None)
            GIVEN[:] = stamp, dict(last_first(said, flat)) if said["by"] and said["by"][0] == made_by()[0] else {}
    except FileNotFoundError:
        GIVEN[:] = None, {}
    except (OSError, ValueError, LookupError, TypeError) as e:
        print("the card's kept scores are not used: %s" % e, flush=True)
        GIVEN[:] = None, {}
    return GIVEN[1]


def lately(path):
    """the keys of the shards the scores kept at path are of, and the files
    of the shards read last, both the last asked first and each once; none
    when the file is missing or not whole. Unlike recall it takes a file
    made by any model, nulls or code: a shard's key is its text's. OSError
    when it can't be read"""
    try:
        said = (kept_scores(path) or ({},))[0]
        shards = said.get("shards", []) + [k[0] for k in said.get("keys", [])]
        return list(dict.fromkeys(reversed(shards))), said.get("files", [])[::-1]
    except ValueError:
        return [], []


def rewarm_texts(files):
    """the shards in files, the last asked first, read into the store with
    what a first question works out of each: from a hard disk that is a few
    milliseconds a shard, most of a question over many whose states are in
    RAM. While a run is being scored it waits, as rewarm does. Answers how
    many it read"""
    n = 0
    for some in itertools.batched(files, 256):
        while BUSY[0] > 0:
            time.sleep(0.05)
        STORE.ahead([(f,) for f in some])
        for f in some:
            with META:
                if f in STORE.kept or len(STORE.kept) >= store.KEPT:
                    continue
                try:
                    sh = STORE.at(f)
                except Exception:  # a file that is no shard is a question's to complain of
                    continue
                if sh is None:
                    continue
                STORE.kept.move_to_end(f, last=False)  # asked before all that are there
            key_of(sh), counts_of(sh)
            n += 1
    return n


def rewarm(keys):
    """the kept states of the shards keys, in that order, read into RAM
    until it is full: each read on this thread with no lock held, then put
    in the tier under the GPU lock as a run would. While a run is being
    scored (BUSY) it waits, so the run has the disk. A state whose word
    null is not yet under this F2_TAIL is still read: its "N/A" stands in
    until the first ask remakes the null in a batch (cold-speed-62). Answers
    how many it read and their bytes"""
    n = size_all = 0
    for k in keys:
        while BUSY[0] > 0:
            time.sleep(0.05)
        if STATES.near(k) or not STATES.kept(k):
            continue
        try:
            size = os.path.getsize(STATES.path(k))
            with Turn():
                if not STATES.clear(size):
                    break
            state = STATES.load(k)
        except Exception:
            continue
        with Turn():
            if not STATES.near(k):
                STATES.spare(k, state, size)
                n, size_all = n + 1, size_all + size
    return n, size_all


def rewarming(path):
    t0 = time.time()
    try:
        keys, files = lately(path)
    except OSError as e:
        return print("no states are read back: %s" % e, flush=True)
    n = rewarm_texts(files)
    if n:
        print("read back %d texts in %.1f s" % (n, time.time() - t0), flush=True)
    t0 = time.time()
    n, size = rewarm(keys)
    if n:
        print("read back %d states, %.1f GB, in %.0f s" % (n, size / 1e9, time.time() - t0), flush=True)


def keeper(path, every=600):
    """the scores written every `every` seconds they have changed; why not, when that is new"""
    last = None
    while True:
        time.sleep(every)
        if CHANGED[0]:
            try:
                keep(path)
                last = None
            except OSError as e:
                if str(e) != last:
                    last = str(e)
                    print("the scores are not kept: %s" % e, flush=True)


def stop(*_):
    """told to stop: the scores written, then out"""
    try:
        if CHANGED[0]:
            keep(SCORES_PATH)
    except OSError as e:
        print("the scores are not kept: %s" % e, flush=True)
    finally:
        os._exit(0)


SERIAL = itertools.count()  # a number for each run
ASKING = {}  # run number -> a run whose shards are being scored
LEFT = collections.OrderedDict()  # (question, shard keys) -> the run that left some of them unread when its time was up, for the LEFT_MAX asked last
LEFT_MAX = 8
STAGED = {}  # shard key -> its state on the way to the GPU (States.prefetch), for the pass that reads it first
LOTS = collections.OrderedDict()  # shard keys -> the Lot of those shards, for the LOTS_MAX sets asked about last
MAKING = threading.Lock()  # one Lot made at a time


class Lot:
    """what some shards give every question asked of them: their paragraphs
    in order and what BM25 counts of them. A source is asked about again
    and again, by several questions at once, and none of this depends on the
    question"""

    def __init__(self, shards):
        self.paras = [(si, li + 1, n, x, y) for si, sh in enumerate(shards)
                      for li, (x, y, n) in enumerate(sh["spans"])]  # (shard index, label number, characters, start and end in the shard's text)
        self.authors, self.times = [], []  # each paragraph's author and its record's ts, None for a shard known by its text alone
        for sh in shards:
            self.authors += sh.get("authors") or [None] * len(sh["spans"])
            self.times += sh.get("times") or [None] * len(sh["spans"])
        self.counts = [counts_of(sh) for sh in shards]
        self.shard = f2pass.ints([p[0] for p in self.paras])
        self.words = None


class Again:
    """a run's shards by their files, each read when it is asked for and not
    kept. A source's open tail is: its file has other text by and by"""

    def __init__(self, shards):
        self.of = [sh if sh["path"].endswith("/tail.json") else (sh["path"], key_of(sh)) for sh in shards]

    def __len__(self):
        return len(self.of)

    def __getitem__(self, i):
        if isinstance(self.of[i], dict):
            return self.of[i]
        path, k = self.of[i]
        sh = store.read(path)
        if key_of(sh) != k:
            raise LookupError("%s has other text than when it was asked about" % path)
        return sh


class Run:
    """a question's shards: their paragraphs (a Lot), and where the scoring
    of them stands"""

    def __init__(self, shards):
        self.shards = shards
        self.serial = next(SERIAL)
        # where attention found each shard's state: gpu, ram, disk, prefill; kept, when its scores were kept and no state
        # was needed; words and late, when the device had no room for it or the run no time and it has its word score alone;
        # made, how many of the late have paragraphs in the shard made for the question
        self.came = collections.Counter()
        self.until = math.inf  # when the run stops reading shards that are not in memory
        self.made = {}  # paragraph's place in the run -> its score in the shard made for the question (make)
        self.keys = [key_of(s) for s in shards]
        if len(shards) < 2:  # a shard read alone: made as it is asked, and no set of shards gives up its place for it
            self.lot = Lot(shards)
            return
        with MAKING:  # questions asked at once of one source make its Lot once
            with META:
                self.lot = LOTS.get(tuple(self.keys))
            if self.lot is None:
                self.lot = Lot(shards)
            with META:
                LOTS[tuple(self.keys)] = self.lot
                LOTS.move_to_end(tuple(self.keys))
                while len(LOTS) > LOTS_MAX:
                    LOTS.popitem(last=False)

    def pool(self):
        """words (letters only, 4 or more, lowercase) of up to eight of the
        run's shards, spread evenly: what the word nulls draw from. A run of
        one shard gives none, so that a shard's null is never drawn from the
        shard alone"""
        if len(self.shards) < 2:
            return []
        if self.lot.words is None:
            step = max(1, len(self.shards) // 8)
            self.lot.words = [w.lower() for sh in self.shards[::step][:8] for w in re.findall(r"[A-Za-z]{4,}", sh["text"])]
        return self.lot.words

    def attention(self, q):
        """per paragraph, in shard order. A shard whose scores for q are
        kept is not scored again. The rest are scored in passes of a few
        shards (turn), each led by one run and shared with the other runs
        that wait for the same shards, so several questions asked at once of
        one source cost its states' reading once and are scored together.
        This run's shards whose state is on the GPU are taken first, then
        those in RAM, then the others: a run bigger than the tiers then hits
        what they hold, where a fixed order under LRU evicts each state just
        before it is needed and never hits. In a run that has until some
        time, more than ENOUGH others are read likeliest first (places);
        fewer in the run's order, in which their states lie together on a
        disk, and then those without one, likeliest first. What is unread
        when the run is late is left (leave). A question longer than a pass
        can hold is refused (Unfit)."""
        if model.tokens(q) > f2pass.TOKENS:
            raise Unfit("the question is %d tokens long and the reader takes at most %d: ask a shorter one" % (model.tokens(q), f2pass.TOKENS))
        tier = lambda k: 0 if k in STATES.gpu else 1 if STATES.ready(k) else 2
        self.q, self.many, self.got = q, len(self.shards) > 1, {}
        with META:
            cards, room = ({}, 0) if CARD else (given(), to_spare())
            for i, k in enumerate(self.keys):
                asked = k, q, self.many
                if asked in cards and len(cards[asked]) == len(self.shards[i]["spans"]):
                    self.got[i] = cards[asked]
                    self.came["kept"] += 1
                elif asked in SCORES:
                    SCORES.move_to_end(asked)
                    self.got[i] = SCORES[asked]
                    self.came["kept"] += 1
                elif unfit(k, room):
                    self.got[i] = None
                    self.came["words"] += 1
        self.need = {}  # shard key -> the places in the run of the shards with that text, not scored yet
        for i, k in enumerate(self.keys):
            if i not in self.got:
                self.need.setdefault(k, []).append(i)
        far = [k for k in self.need if not STATES.ready(k)] if self.until < math.inf else []  # those that take time to come by
        self.far = set(far)
        if len(far) <= ENOUGH:
            far = [k for k in far if not STATES.kept(k)]
        place = self.places(far) if far else {}
        try:
            with Turn():
                self.order = sorted(self.need, key=lambda k: (tier(k), place.get(k, -1)))
                self.ahead = 0  # how far into order states have been staged
                ASKING[self.serial] = self
            limited = not CARD  # a pass on the processor is left when the run's time is up
            if limited:
                f2pass.give_way(until=self.until)
                with Turn():
                    self.make()
            while True:
                with Turn():  # one pass: another run's pass may come between two of this one's
                    if self.late():
                        self.leave([k for k in self.order if k in self.need and not STATES.ready(k)])
                        if limited:
                            f2pass.give_way()
                        limited = False
                    if not self.need:
                        break
                    try:
                        self.turn()
                    except RuntimeError:
                        if not (limited and self.late()):
                            raise
        finally:
            if not CARD:
                f2pass.give_way()
            with Turn():
                ASKING.pop(self.serial, None)
                for k in [k for k in STAGED if not any(k in r.need for r in ASKING.values())]:
                    del STAGED[k]  # staged for this run alone, and it is done or has failed
        # a shard without attention scores has the mean of the others', which adds nothing to its paragraphs or takes from
        # them once the scores are put in standard units: they stand among the run's by their words, but for those that
        # have a score of the made shard's
        self.made = {i: x for i, x in self.made.items() if self.got[self.lot.shard[i]] is None}
        read = [x for scores in self.got.values() if scores is not None for x in scores] if None in self.got.values() else []
        self.read = len(read)
        read += self.made.values()
        mean = sum(read) / max(len(read), 1)
        out = array.array("f")
        for i, sh in enumerate(self.shards):
            out.extend(self.got[i] if self.got[i] is not None else [mean] * len(sh["spans"]))
        for i, x in self.made.items():
            out[i] = x
        return out

    def make(self):
        """one small shard made for the question of the shards nobody has
        read: their paragraphs likeliest by their words, each with the
        record it is of and its two neighbours, MADE tokens of them, twice
        that when the question has nothing else to go by. It is read and
        scored at once, before the states that are kept, which the disk
        reads meanwhile, and dropped when it has not left them their part of
        the question's time (SHARE). Neither its state nor its scores are
        kept: they stand in for this answer until catch_up has read the
        shards"""
        lot, keys = self.lot, self.keys
        new = {k for k in self.need if not STATES.near(k) and not STATES.kept(k)} if MADE > 0 and WAIT > 0 else ()
        if not new or time.monotonic() > self.until - WAIT / 2:  # it waited for other questions: there is no time for one
            return
        self.stage()
        others = len(new) < len(self.need)
        left = MADE if others or any(self.got.values()) else 2 * MADE
        end = self.until - WAIT * (1 - SHARE) if others else self.until
        order = f2pass.fuse(self.bm, array.array("f", bytes(4 * len(lot.paras))), lot.shard, 0, NEIGHBOUR, SHARD)
        likeliest = self.distinct(i for i in order if self.may[i] and self.bm[i] > 0 and keys[lot.shard[i]] in new)
        had = {}  # paragraph's place in the run -> its record's: the shard, and where its head begins there
        for i in itertools.islice(likeliest, 200):
            for j in (i, i - 1, i + 1):
                if not 0 <= j < len(lot.paras) or lot.shard[j] != lot.shard[i] or j in had or lot.paras[j][2] > 8 * left:  # it cannot fit
                    continue
                si, _, chars, x, y = lot.paras[j]
                of = self.shards[si]["text"]
                record = si, of.rfind("\n== ", 0, x) + 1
                head = "" if record in had.values() else of[record[1]:of.index("\n", record[1]) + 1]
                cost = model.count("%s[p10] %s\n" % (head, of[y - chars:y]))
                if cost <= left:
                    had[j] = record
                    left -= cost
        if not had:
            return
        text, spans, last = "", [], None
        for j in sorted(had):
            si, _, chars, _, y = lot.paras[j]
            of, record = self.shards[si]["text"], had[j]
            if record != last:
                last = record
                text += "\n" * bool(text) + of[record[1]:of.index("\n", record[1]) + 1]
            line = "[p%d] %s\n" % (len(spans) + 1, of[y - chars:y])
            spans.append((len(text), len(text) + len(line) - 1, chars))
            text += line
        sh = {"text": text, "spans": spans}
        f2pass.give_way(until=end)
        try:
            state = model.unpack(first_reading(sh), kept=False)
            null = wordnull(state, self.q, self.pool()) if WORDNULLS > 0 and len(self.pool()) >= 64 else model.scores(state, "N/A")
            self.made = dict(zip(sorted(had), net(model.scores(state, self.q), null, sh)))
        except RuntimeError as e:
            if isinstance(e, f2pass.NoRoom) or time.monotonic() > end:  # the words alone then
                return
            raise
        finally:
            f2pass.give_way(until=self.until)
        self.came["made"] = len({lot.shard[j] for j in had})

    def full(self, k, runs):
        """the device has no room for the shard k, with nothing else of the
        tier's there, or the process without a card for its first reading:
        the runs that wait for it do without its attention scores"""
        shard = self.shards[self.need[k][0]]
        FULL[k] = time.time() if CARD else takes(shard)
        print("no room for a shard of %d characters%s: ranked by its words" % (
            len(shard["text"]), "" if CARD else ", which takes %.1f GB, and the limit leaves %.1f" % (FULL[k] / 1e9, to_spare() / 1e9)), file=sys.stderr, flush=True)
        for r in runs:
            for i in r.need.pop(k):
                r.got[i] = None
                r.came["words"] += 1

    def places(self, keys):
        """shard key -> its place among keys when the likeliest to answer the
        question are read first: the better of its places by the best word
        score of its paragraphs and by how much of the question one of them
        holds at most, of the paragraphs the question may be answered with"""
        score, held = {k: () for k in self.keys}, {k: () for k in self.keys}
        for s, may, x, h in zip(self.lot.shard, self.may, self.bm, self.held):
            if may:
                k = self.keys[s]
                score[k], held[k] = max(score[k], (x,)), max(held[k], (h, x))
        by = [{k: n for n, k in enumerate(sorted(keys, key=best.get, reverse=True))} for best in (score, held)]
        return {k: min(place[k] for place in by) for k in keys}

    def late(self):
        """whether the run reads no more shards that are not in memory: its
        time is up, or it is SOON seconds old and has read ENOUGH of them"""
        now = time.monotonic()
        return now > self.until or now > self.until - WAIT + SOON and len(self.far - self.need.keys()) >= ENOUGH

    def leave(self, keys):
        """the shards keys done without their attention scores, and left for
        catch_up to score, beside those the question left before"""
        if not keys:
            return
        more = {k: self.need.pop(k) for k in keys}
        self.far -= more.keys()
        for i in itertools.chain(*more.values()):
            self.got[i] = None
            self.came["late"] += 1
        if not LEFT:
            threading.Thread(target=catch_up, daemon=True).start()
        asked = self.q, tuple(self.keys)
        rest = LEFT.get(asked)
        if rest is None:
            rest = copy.copy(self)
            rest.need, rest.got, rest.came = {}, {}, collections.Counter()
        rest.need.update(more)
        LEFT[asked] = rest
        LEFT.move_to_end(asked)
        if len(LEFT) > LEFT_MAX:
            LEFT.popitem(last=False)

    def let_go(self):
        """the texts of a run that is left to catch_up, and what was counted of them, given up: its shards are read again as they are scored"""
        self.pool()
        self.lot = types.SimpleNamespace(words=self.lot.words)
        self.bm = self.held = self.may = None
        if not isinstance(self.shards, Again):
            self.shards = Again(self.shards)

    def stage(self, taken=()):
        """up to AHEAD of this run's next states the GPU lacks, staged for
        it by the reader thread while it works; none of taken, the shards
        the pass being made has in hand already. A run's place in its order
        lags while other runs lead the passes they share, and a state scored
        in passing is never among the GPU's, so a run that leads again would
        else stage what its pass has just unpacked, for nobody to take. For
        a run left to catch_up it is one, so that a question that comes has
        one read to wait for; without a card a pass's, since reading and
        unpacking a state then take about as long, and go on side by side"""
        while len(STAGED) < (AHEAD if self.serial in ASKING else 1 if CARD else BATCH) and self.ahead < len(self.order):
            k = self.order[self.ahead]
            self.ahead += 1
            if (k in self.need and k not in taken and k not in STAGED and k not in STATES.gpu
                    and (k in STATES.ram or STATES.kept(k))):
                STAGED[k] = STATES.prefetch(k)

    def turn(self):
        """one pass under the GPU lock: this run's next shards, scored for
        its question and for those of the other runs that wait for the same
        shards. The pass holds up to PASS tokens of questions' tails over all
        its shards and questions (model.together: what the questions all open
        with counted once), and at most BATCH shards; each run it serves is
        given its scores as if it had scored the shard itself. Reading a
        shard without a state takes as long as many passes over others, so
        a pass that has read one takes no other when another run waits or
        this one's time is up. A run left to catch_up is scored with the
        others left. Where the process's limit leaves no room for the largest
        pass, what can be made again is given up, and if that is not enough a
        pass holds one shard"""
        mine = (k for k in self.order if k in self.need)
        first = next(mine)
        runs, qs = [self], [self.q]
        asked = self.serial in ASKING
        for r in (ASKING if asked else LEFT).values():
            if r is not self and first in r.need and (r.q in qs or model.together(qs + [r.q]) <= PASS):
                runs.append(r)
                if r.q not in qs:
                    qs.append(r.q)
        most = BATCH
        if not CARD and to_spare() < A_PASS:
            let_go()
            most = BATCH if to_spare() >= A_PASS else 1
        room = max(1, min(most, PASS // model.together(qs)))
        keys = [first] + list(itertools.islice((k for k in mine if all(k in r.need for r in runs)), room - 1))
        among = frozenset(ASKING)
        later = frozenset().union(*(r.need.keys() for r in ASKING.values()))  # what a run being scored still reads, this pass's shards among them
        batch, taken = [], set()
        del PENDING_WN[:]
        for k in keys:
            self.stage(taken)
            taken.add(k)
            where = k in STATES.gpu and "gpu" or k in STATES.ram and "ram" or STATES.kept(k) and "disk" or "prefill"
            if where == "prefill" and asked and WAIT > 0 and not CARD:  # the processor takes minutes to read a few: no question waits for one
                self.leave([k])
                continue
            if asked and k in STAGED:
                STAGED[k].wait(max(0.0, min(self.until - time.monotonic(), threading.TIMEOUT_MAX)))
            late = not STATES.ready(k) and (asked or CARD) and self.late()
            if batch and (where == "prefill" and WANT[0] > 1 or late) or late and asked:
                break
            try:
                state, null = STATES.get(k, self.shards[self.need[k][0]], later, STAGED.pop(k, None), self.serial if asked else None, self.pool, among)
            except f2pass.NoRoom:
                if batch:  # none beside the states in hand: it is the next pass's first, with none beside it
                    break
                self.full(k, runs)
                continue
            batch.append((k, state, null, where))
        self.stage(taken)
        keep = True
        if PENDING_WN:
            try:
                filled = STATES.wordnulls(list(PENDING_WN), self.pool)
            except f2pass.NoRoom:  # scored less their "N/A" scores this once
                filled, keep = {}, False
            del PENDING_WN[:]
            batch = [(k, st, filled.get(k, null), where) for k, st, null, where in batch]
        for (k, _state, null, where), row in zip(batch, scored([b[1] for b in batch], qs) if batch else ()):
            if row is None:
                self.full(k, runs)
                continue
            for r in runs:
                for i in r.need.pop(k):
                    score = net(row[qs.index(r.q)], null, r.shards[i])
                    r.got[i] = score
                    r.came[where] += 1
                    if not keep:
                        continue
                    with META:
                        SCORES[(k, r.q, r.many)] = score
                        CHANGED[0] = True
                        while len(SCORES) > SCORES_MAX:
                            SCORES.popitem(last=False)
        if not CARD:
            trim()

    def distinct(self, order):
        """the paragraphs of order, but for one that repeats one before it"""
        taken = []
        for i in order:
            si, _, chars, _, y = self.lot.paras[i]
            text = said(self.shards[si]["text"][y - chars:y])  # the line less its label
            if not any(repeats(text, t) for t in taken):
                yield i
                taken.append(text)

    def pick(self, q, budget, who=(), since=None):
        """shard key -> (label number, rank) pairs in label order, the
        paragraphs taken best first until the budget, but for a paragraph
        that repeats one taken before it, each with its place among those
        taken, from 1; with authors named in who, only paragraphs by one of
        them are taken, and of those only the ones whose attention score
        reaches FLOOR; with a since, only paragraphs of a record at or after
        it"""
        lot, out = self.lot, {k: [] for k in self.keys}
        self.bm, self.held = bm25.scores(lot.counts, len(lot.paras), q)
        self.may = [(not who or by in who) and (not since or (ts or "") >= since) for by, ts in zip(lot.authors, lot.times)]
        with Asked():
            att = self.attention(q)
        if not lot.paras:
            return out
        # the paragraphs best first: each one's word score and WEIGHT times its attention score, each over the run's
        # mean and deviation; plus NEIGHBOUR times the better of its two neighbours' in its shard (a paragraph next to
        # a strong one is likelier to bear on the question than one that stands alone); plus SHARD times the best in
        # its shard (a shard that holds a strong paragraph is likelier to hold others that bear on it)
        weight = WEIGHT
        if self.made:  # few paragraphs have a score then, and the deviation is theirs, not the run's with all the others at the mean
            weight = (WEIGHT if self.read else ALONE) * math.sqrt((self.read + len(self.made)) / len(att))
        order = f2pass.fuse(self.bm, att, lot.shard, weight, NEIGHBOUR, SHARD)
        # of a shard without attention scores, the paragraphs that hold a word of the question
        reach = [x >= FLOOR if self.got[lot.paras[i][0]] is not None or i in self.made else self.bm[i] > 0 for i, x in enumerate(att)] if who else None
        used = 0.0
        for rank, i in enumerate(self.distinct(i for i in order if self.may[i] and (not who or reach[i])), 1):
            si, label, chars, _, _ = lot.paras[i]
            cost = chars / CHARS_PER_TOKEN
            if used + cost > budget and used > 0:
                break
            out[self.keys[si]].append((label, rank))
            used += cost
        return {k: sorted(v) for k, v in out.items()}


def catch_up():
    """the shards that runs left unread, scored for their questions while no
    run is being scored, the last question's first, so that a question asked
    again has the answer it would have had with no limit; ends when none is
    left. A state stays in memory only where there is room. One the device
    has no room for is not tried again (Run.full), and a run whose scoring
    fails is dropped. The processor's work here has the time that others
    leave, and is dropped, to be done again, when a question comes"""
    if not CARD:
        os.setpriority(os.PRIO_PROCESS, threading.get_native_id(), 10)  # this thread and those it starts, not the process (Linux)
        f2pass.give_way(BUSY)
    while True:
        while BUSY[0] > 0:
            time.sleep(0.05)
        with Turn():
            asked, run = next(reversed(LEFT.items()))
            room = 0 if CARD else to_spare()
            run.need = {k: at for k, at in run.need.items() if (k, run.q, run.many) not in SCORES and not unfit(k, room)}  # it may have been asked again
            if not run.need:
                del LEFT[asked]
                if not LEFT:
                    return
                continue
            run.ahead = 0
            run.stage()
            coming = list(STAGED.values())
        for state in coming:  # read with no lock held: a question that comes now does not wait for it
            state.wait()
        if BUSY[0] > 0:
            continue
        with Turn():
            try:
                run.turn()
            except Exception:
                if BUSY[0] > 0 and not CARD:  # it gave way
                    continue
                traceback.print_exc()
                run.need = {}


STATES = States()
STORE = store.Store()
RUNS = collections.OrderedDict()  # question -> ({shard key: (label number, rank) pairs}, {(source, n): shard key})


class Lacking(Exception):
    """the store holds some of a run's shards and not the others"""


class Unfit(Exception):
    """a question no pass can hold, or a shard whose file does not read"""


def held(source, n):
    """the store's shard of a source by its number, None when it has none;
    Unfit when its file does not read, with the shard's name"""
    try:
        return STORE.shard(source, n)
    except (OSError, ValueError, LookupError, TypeError) as e:
        raise Unfit("shard %d of %s does not read: %r" % (n, source, e)) from e


def notice(question, names, who=(), depth=None, since=None):
    """rank the run's shards, for the authors in who when any are named, from
    the ts since on when there is one, and no deeper than depth tokens when
    the question says one (else BUDGET);
    answers how many of the names the store holds, where the run found
    their states, and each held shard's read (told), in the names' order.
    Lacking when the store holds only some of them, as one does that was
    packed since the question listed its shards: nothing is ranked then"""
    until = time.monotonic() + WAIT if WAIT > 0 else math.inf
    names = [(nm["source"], int(nm["n"])) for nm in names]
    if not CARD and 0.18e6 * len(names) + A_PASS > to_spare():  # its texts and counts were 1.4 GB for 8,494 shards
        with Turn():
            let_go()
    STORE.ahead([STORE.files(*nm) for nm in names])  # with no lock held: most of the disk's time is spent here
    with META:
        found = [(nm, held(*nm)) for nm in names]
    found = [(nm, s) for nm, s in found if s]
    if 0 < len(found) < len(names):
        raise Lacking("the store holds %d of the run's %d shards" % (len(found), len(names)))
    shards = [s for _, s in found]
    run = Run(shards)
    run.until = until
    picks = run.pick(question, BUDGET if depth is None else min(BUDGET, depth), who, since) if shards else {}
    with META:
        RUNS[question] = (picks, {nm: key_of(s) for nm, s in found})
        while len(RUNS) > 64:
            RUNS.popitem(last=False)
    return len(shards), dict(run.came), [told(picks[key_of(s)]) for _, s in found]


def told(labels):
    """a shard's labels and their ranks as a read's reply holds them"""
    return json.dumps({"ids": ["p%d" % n for n, _ in labels], "ranks": [r for _, r in labels]})


def answer(text, question):
    """a shard's labels and their ranks by its text: its share of the run,
    else ranked alone"""
    k = key(text)
    with META:
        picks, _ = RUNS.get(question, ({}, {}))
    if k in picks:
        return picks[k]
    return Run([parse(text)]).pick(question, SHARD_BUDGET)[k]


def answer_named(source, n, question):
    """a shard's labels and their ranks by its own name: its share of the
    run, else ranked alone from the store; None when the store has no such
    shard"""
    with META:
        picks, names = RUNS.get(question, ({}, {}))
        k = names.get((source, n))
        if k in picks:
            return picks[k]
        sh = held(source, n)
    return None if sh is None else Run([sh]).pick(question, SHARD_BUDGET)[key_of(sh)]


def aside():
    """whether the reader this one stands in for answers, and so has the
    questions to itself"""
    try:
        with urllib.request.urlopen(FIRST + "/health", timeout=2) as answer:
            return answer.status == 200
    except (OSError, http.client.HTTPException):
        return False


def standing_aside(there, every=5):
    """BUSY kept above 0 while the reader this one stands in for answers
    (there: whether it did, and BUSY counts it), as if a run were being
    scored: so what is done between questions (catch_up, rewarm) is done by
    one of the two, since both keep their states in one directory"""
    while True:
        time.sleep(every)
        if aside() != there:
            there = not there
            with META:
                BUSY[0] += 1 if there else -1


class Handler(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def send(self, code, obj):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Type", "application/json")
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def body(self):
        return json.loads(self.rfile.read(int(self.headers.get("Content-Length", 0))))

    def do_GET(self):
        if self.path == "/health":
            if FIRST and aside():
                return self.send(503, {"error": "the reader at %s answers: ask it" % FIRST})
            self.send(200, {"status": "ok"})
        elif self.path == "/stats":
            self.send(200, {"gpu_states": len(STATES.gpu), "gpu_gb": STATES.gpu_b / 1e9,
                            "ram_states": len(STATES.ram), "ram_gb": STATES.ram_b / 1e9,
                            "gpu_held_gb": model.LIB.held() / 1e9,
                            "left": sum(len(r.need) for r in list(LEFT.values())), "loads": dict(STATES.n), "passes": model.by(), **rss()})
        else:
            self.send(404, {"error": "not found"})

    def do_POST(self):
        if FIRST and aside():
            self.body()
            return self.send(503, {"error": "the reader at %s answers: ask it" % FIRST})
        try:
            if self.path == "/v1/episteme/run":
                req, t = self.body(), time.time()
                with Asked():
                    n, came, reads = notice(req["question"], req["shards"], frozenset(req.get("authors") or ()),
                                            None if req.get("depth") is None else float(req["depth"]), req.get("since"))
                why = {"words": "the reader had not enough memory to read them",
                       "late": "reading them would have taken too long. The reader goes on now with those it has the memory for, and the same question asked again later counts them in"}
                note = "; ".join("%d of the run's %d shards ranked by their words alone: %s" % (came[k], n, why[k]) for k in why if k in came)
                if "made" in came:
                    note += "; the likeliest paragraphs of %d of them were read" % came["made"]
                return self.send(200, {"shards": n, "ms": round((time.time() - t) * 1000), "states": came,
                                       "ranked": n > 0, **({"reads": reads} if n else {}), **({"note": note} if note else {})})
            if self.path == "/v1/episteme/read":
                req, t = self.body(), time.time()
                labels = answer_named(req["source"], int(req["n"]), req["question"])
                if labels is None:
                    return self.send(404, {"error": "no shard %s %s" % (req["source"], req["n"])})
            elif self.path == "/v1/chat/completions":
                msgs, t = self.body()["messages"], time.time()
                q = msgs[2]["content"]
                labels = answer(msgs[1]["content"], q[len("Question: "):] if q.startswith("Question: ") else q)
            else:
                return self.send(404, {"error": "not found"})
            ms = (time.time() - t) * 1000
        except Lacking as e:
            return self.send(503, {"error": str(e)})
        except Unfit as e:
            return self.send(500, {"error": str(e)})
        except Exception as e:
            traceback.print_exc()  # the reply holds the error's first line; where it came from goes to the log
            return self.send(500, {"error": repr(e)[:300]})
        self.send(200, {"object": "chat.completion", "model": "f2",
                        "choices": [{"index": 0, "finish_reason": "stop", "message": {
                            "role": "assistant", "content": told(labels)}}],
                        "timings": {"prompt_n": 0, "prompt_ms": ms, "cache_n": 0, "predicted_ms": 0}})

    def log_message(self, fmt, *args):
        pass


class Server(ThreadingHTTPServer):
    """the HTTP server, with room for a burst of connections waiting to be
    accepted. The stock server lets five wait; a question's reads come four
    at a time from each command that asks, so a few commands at once
    overflowed that, the kernel dropped the connection requests it had no
    room for, and each dropped one was sent again a second later: every
    question asked beside others waited that second, whatever its size"""
    request_queue_size = 1024


def warm():
    """one prefill and one tail pass on a two-line shard, so the kernels are
    compiled and tuned before the first question rather than during it"""
    model.scores(model.unpack(model.prefill(parse("== warm | 0 | f2 | w\n[p1] warm up\n"))), "N/A")


if __name__ == "__main__":
    if not CARD:
        ctypes.CDLL("libc.so.6").mallopt(-8, 2)  # M_ARENA_MAX: else malloc keeps what the passes freed in an arena for each question's thread, 1.5 GB after sixty
    HIGH = limit("memory.high")
    RAM_BYTES = under(RAM_BYTES, HIGH, HEADROOM)
    warm()
    try:
        had = "%d kept scores" % recall(SCORES_PATH)
    except OSError as e:
        had = "no kept scores (%s; none are written until it is read)" % e
    threading.Thread(target=keeper, args=(SCORES_PATH,), daemon=True).start()
    if FIRST:
        BUSY[0] = int(aside())
        print("standing in for the reader at %s, which %s" % (FIRST, "answers" if BUSY[0] else "does not answer"), flush=True)
        threading.Thread(target=standing_aside, args=(BUSY[0] > 0,), daemon=True).start()
    if WARM and RAM_BYTES > 0:
        threading.Thread(target=rewarming, args=(SCORES_PATH,), daemon=True).start()
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    print("f2 reader on 127.0.0.1:%d, RAM tier %.1f GB, %s, tail passes by %s%s" % (
        PORT, RAM_BYTES / 1e9, had, model.by(), ", the tail's weights %s" % names.TAIL_ID if names.TAIL_ID else ""), flush=True)
    Server(("127.0.0.1", PORT), Handler).serve_forever()
