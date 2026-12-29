#!/usr/bin/env python3
"""Questions asked of a store while an ingest writes it, against a reader of
the test's own that names every paragraph holding a word. One loop ingests
batches: a source that grows, one of whose records is changed, one that loses
records and gets them back, one whose ids name no source, and new ones; two
loops ask, by turns with a prefix and with each source's name, one lists the
sources and one shows ids that name none, which gives the record as some batch
left it, the last written when it began or a later one. No question or list
may be refused, and what each gives of a source has to be what the store gives
when nothing writes it, after the last batch packed when it began or after a
later one: never a part of a batch, and never a source packed again while it
was read, nor between the readings of two of its shards. A question over a
source packed again each time it was asked may end with that source's reads
failed.
usage: beside.py [rounds]; EPISTEME names the binary (default
bin/episteme)."""
import collections, itertools, json, os, shutil, subprocess, sys, tempfile, threading
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer

HERE = os.path.dirname(os.path.abspath(__file__))
BIN = os.environ.get("EPISTEME") or HERE + "/../bin/episteme"
ROUNDS = int(sys.argv[1]) if len(sys.argv) > 1 else 12
WORK = tempfile.TemporaryDirectory()
sys.path.insert(0, HERE + "/../deploy/f2")
import store  # the reader's own way to a shard by its source and number


class Reader(BaseHTTPRequestHandler):
    """tells a run's reads in its answer to the notice; a question opens with the name of the store it is asked of"""
    protocol_version = "HTTP/1.1"
    stores, lock, first = collections.defaultdict(store.Store), threading.Lock(), []

    def send(self, obj, code=200):
        body = json.dumps(obj).encode()
        self.send_response(code)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_GET(self):
        self.send({"status": "ok"})

    def do_POST(self):
        req = json.loads(self.rfile.read(int(self.headers["Content-Length"])))
        if self.path != "/v1/episteme/run":
            return self.send({"error": "this reader only tells whole runs"})
        home = req["question"].split()[0]
        with self.lock:
            store.HOME = WORK.name + "/" + home
            found = [self.stores[home].shard(s["source"], int(s["n"])) for s in req["shards"]]
        if None in found:
            return self.send({"error": "the store lacks some of the run's shards"}, 503)
        rank, reads = 0, []
        for sh in found:
            ids = ["p%d" % (i + 1) for i, (a, b, _) in enumerate(sh["spans"]) if "gull" in sh["text"][a:b]]
            reads.append(json.dumps({"ids": ids, "ranks": list(range(rank + 1, rank + 1 + len(ids)))}))
            rank += len(ids)
        while self.first:  # what is to happen once this question's shards were read and before it is answered
            self.first.pop()()
        self.send({"ranked": True, "reads": reads})

    def log_message(self, fmt, *args):
        pass


def episteme(home, *args, given=None):
    env = {**os.environ, "EPISTEME_HOME": WORK.name + "/" + home}
    return subprocess.run([BIN, *args], input=given, capture_output=True, text=True, env=env)


def loose(i, version):
    """a record whose id names no source"""
    return {**record("s/loose", i, version), "id": "loose%d" % i}


def record(source, i, version=0):
    return {"id": "%s@%d" % (source, i), "ts": "2026-01-01T00:00:%02d.000Z" % i, "source": source, "author": "a",
            "text": "gull %s %d %d %s" % (source, i, version, "tide " * 240)}


def batches():
    """(records, whether they are all of their source), each a batch of one source"""
    yield [record("s/grows", i) for i in range(5)], False
    yield [record("s/changes", i) for i in range(20)], False
    yield [record("s/shrinks", i) for i in range(20)], True
    for r in range(ROUNDS):
        yield [record("s/grows", i) for i in range(5 + 3 * r, 8 + 3 * r)], False
        yield [record("s/changes", r % 20, r + 1)], False
        yield [record("s/new%d" % r, i) for i in range(1 + r % 9)], False
        yield [record("s/shrinks", i) for i in range(20 - 3 * (r % 6))], True
        yield [loose(i, r) for i in range(1 + r % 2)], True  # one changes, one comes and goes


def ingest(home, batch):
    recs, complete = batch
    ran = episteme(home, "ingest", "records", "-", *(["--complete"] if complete else []), given="".join(json.dumps(r) + "\n" for r in recs))
    assert ran.returncode == 0, "ingest: " + ran.stderr


# every source by one prefix, for which the store is listed, and each by its
# name, those not made yet too, for which it is not
FILTERS = itertools.cycle(["s/", ",".join(["s/shrinks", "s/grows", "s/changes", "s/loose", "s/one"] + ["s/new%d" % r for r in range(ROUNDS)])])


def answer(home):
    """a question's exit code, its stderr and its paragraphs by source. The
    line for named sources that are not there is left out: whether a question
    has one is for its filter to say, and the filters differ"""
    ran = episteme(home, "ask", "--json", "--filter", next(FILTERS), home + " which lines hold the word")
    got = collections.defaultdict(list)
    for e in json.loads(ran.stdout)["excerpts"] if ran.stdout else []:
        got[e["source"]].append((e["id"], json.dumps(e["paras"])))
    err = "".join(l for l in ran.stderr.splitlines(True) if not l.startswith("no source matches "))
    return ran.returncode, err, dict(got)


def listed(home):
    """the sources' exit code, stderr and rows by source"""
    ran = episteme(home, "sources")
    return ran.returncode, ran.stderr, {l.split()[0]: l.split()[1:] for l in ran.stdout.splitlines()[1:]}


def told(home):
    """the first words of the two loose records, None for one that is not there"""
    ran = [episteme(home, "show", "loose%d" % i) for i in (0, 1)]
    return [next(l for l in r.stdout.splitlines() if l.startswith("#1: "))[4:30] if r.returncode == 0 else r.stderr for r in ran]


def logged(home):
    """how many batches the log has: a run with nothing new writes none"""
    return len([f for f in os.listdir(WORK.name + "/" + home + "/log") if f.endswith(".jsonl")])


server = ThreadingHTTPServer(("127.0.0.1", 0), Reader)
server.daemon_threads = True
threading.Thread(target=server.serve_forever, daemon=True).start()
for home in ("still", "live"):
    os.mkdir(WORK.name + "/" + home)
    with open(WORK.name + "/" + home + "/config.json", "w") as f:
        json.dump({"shard_tokens": 100, "chars_per_token": 8000, "pool": [["http://127.0.0.1:%d" % server.server_port, 4]],
                   "budget_tokens": 1000000}, f)

# what each source gives after each batch, asked when nothing writes
todo = list(batches())
held = {0: ["episteme: no record loose%d\n" % i for i in (0, 1)]}  # what the loose records are after each batch
gives = {answer: collections.defaultdict(list), listed: collections.defaultdict(list)}
for batch in todo:
    ingest("still", batch)
    k = logged("still")
    for ask in (answer, listed):
        code, err, got = ask("still")
        assert code == 0 and "not packed yet" not in err, "batch %d: %s" % (k, err)
        gives[ask][batch[0][0]["source"]].append((k, got.get(batch[0][0]["source"])))
    held[k] = told("still")
    texts = {r["id"]: r["text"][:26] for r in batch[0]}
    assert "loose0" not in texts or held[k] == [texts.get("loose%d" % i, held[0][i]) for i in (0, 1)], "batch %d: %s" % (k, held[k])

# a source packed again from shard 1 between a question's reading and its
# answer: the labels its reader gave name other paragraphs by then, the last
# of them one the reader was never shown
os.mkdir(WORK.name + "/swap")
shutil.copy(WORK.name + "/still/config.json", WORK.name + "/swap")
ingest("swap", ([record("s/one", i) for i in range(9)], True))


def packed_again():
    """packed again from shard 1, and then on by an ordinary batch, which must not hide that"""
    ingest("swap", ([{**record("s/one", i), "text": "calm sea " * 150} for i in range(4)] + [record("s/one", i) for i in range(4, 9)], True))
    ingest("swap", ([record("s/one", 9)], False))


Reader.first.append(packed_again)
code, err, got = answer("swap")
assert code == 0 and [i for i, _ in got["s/one"]] == ["s/one@%d" % i for i in range(4, 10)], \
    "a source packed again while it was read: exit %d, %s, %s" % (code, err, str(got)[:300])

# the same between the readings of two of its shards: the first shard's file
# gives its text only once the source's directory is another. What is read
# after it is then of other shards than the reader saw, though that text is
# not, so it takes a look at the source after the last reading to tell
shutil.rmtree(WORK.name + "/swap")
os.mkdir(WORK.name + "/swap")
shutil.copy(WORK.name + "/still/config.json", WORK.name + "/swap")
ingest("swap", ([record("s/one", i) for i in range(9)], True))
shutil.copytree(WORK.name + "/swap", WORK.name + "/after")
Reader.stores.clear()
ingest("after", ([{**record("s/one", i), "text": "calm sea " * 150} for i in range(4)] + [record("s/one", i) for i in range(4, 9)], True))
want = answer("after")
ONE = "/shards/8000/s%2Fone"


def exchanged_between():
    first = WORK.name + "/swap" + ONE + "/00000001.json"
    with open(first) as f:
        text = f.read()
    os.remove(first)
    os.mkfifo(first)

    def give():
        with open(first, "w") as f:  # waits for the question to open it
            os.rename(WORK.name + "/swap" + ONE, WORK.name + "/before")
            os.rename(WORK.name + "/after" + ONE, WORK.name + "/swap" + ONE)
            f.write(text)

    threading.Thread(target=give, daemon=True).start()


Reader.first.append(exchanged_between)
got = answer("swap")
assert os.path.exists(WORK.name + "/before"), "no question read the first shard's file"
assert got == want and len(want[2]["s/one"]) == 5, "a source packed again between two readings of it: %s, not %s" % (str(got)[:300], str(want)[:300])

wrong, seen, done = [], collections.Counter(), threading.Event()
for batch in todo[:3]:
    ingest("live", batch)


def writing():
    try:
        for batch in todo[3:]:
            ingest("live", batch)
    except AssertionError as e:
        wrong.append(str(e))
    finally:
        done.set()


def reading(ask):
    while not done.is_set():
        with open(WORK.name + "/live/shards/8000/covered.json") as f:
            mark = json.load(f)["covered"]
        code, err, got = ask("live")
        seen[ask.__name__] += 1
        seen["waiting"] += "not packed yet" in err
        if code != 0 and "its source was packed again meanwhile" in err:
            seen["packed again"] += 1
            continue
        if code != 0:
            wrong.append("%s: exit %d: %s" % (ask.__name__, code, err))
        for source, all in gives[ask].items():
            old = [i for i, (k, _) in enumerate(all) if k <= mark]
            if got.get(source) not in [v for _, v in all[old[-1] if old else 0:]] + ([] if old else [None]):
                wrong.append("%s from mark %d: %s is %s" % (ask.__name__, mark, source, str(got.get(source))[:300]))


def showing():
    while not done.is_set():
        since = logged("live")
        got = told("live")
        upto = logged("live")
        seen["shown"] += 1
        for i in (0, 1):
            if got[i] not in [held[k][i] for k in range(since, upto + 1)]:
                wrong.append("loose%d after batch %d to %d: %s" % (i, since, upto, got[i][:300]))


threads = [threading.Thread(target=writing), threading.Thread(target=showing)] + [threading.Thread(target=reading, args=(ask,)) for ask in (answer, answer, listed)]
for t in threads:
    t.start()
for t in threads:
    t.join()
same = subprocess.run(["diff", "-r", WORK.name + "/still/shards", WORK.name + "/live/shards"], capture_output=True, text=True).stdout
if same:
    wrong.append("the shards differ from those written alone: " + same[:300])
if wrong:
    sys.exit("beside: FAIL: %d wrong of %s\n%s" % (len(wrong), dict(seen), "\n".join(wrong[:8])))
print("beside: ok (%d questions, %d lists, %d looks at the ids that name no source, %d of the first two while a batch waited, %d of a source packed again each time)" % (
    seen["answer"], seen["listed"], seen["shown"], seen["waiting"], seen["packed again"]))
