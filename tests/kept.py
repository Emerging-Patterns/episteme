#!/usr/bin/env python3
"""What is remembered of the store's shard files between two looks: the keys
prune.py keeps beside the states and the shards the reader keeps as read.
Shards of a store of the test's own are changed so that little of their
files tells: the same size, the time set back, a directory exchanged for a
copy, a file only linked anew. After each change prune has to leave the
states of exactly the shards that are there and has to read no more files
than those that may have changed, whatever became of its keys; and the
reader has to be given the shard's new text.
usage: kept.py"""
import contextlib, hashlib, io, json, os, shutil, sys, tempfile, time

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = tempfile.TemporaryDirectory()
os.environ.update(EPISTEME_HOME=WORK.name, F2_MODEL="/no/model", F2_BOOK="/no/book", F2_STATES=WORK.name + "/states")
for name in ("F2_TAIL", "F2_WORDNULLS"):
    os.environ.pop(name, None)
sys.path.insert(0, HERE + "/../deploy/f2")
import names, prune, store

CONFIG = WORK.name + "/config.json"
json.dump({"shard_tokens": 40000, "chars_per_token": 100}, open(CONFIG, "w"))
ROOT = store.shard_dir()
prune.SETTLED = 0  # the test waits a tick between its changes itself
READ = []
read = store.read
store.read = lambda path: READ.append(path) or read(path)


def path(source, n):
    return "%s/%s/%08d.json" % (ROOT, store.source_dir(source), n)


def save(source, n, text, at=None):
    """a shard of one paragraph as ingest saves it: written under another name, then renamed"""
    p = at or path(source, n)
    os.makedirs(os.path.dirname(p), exist_ok=True)
    rec = {"id": "r%d" % n, "ts": "2024-01-01", "source": source, "author": "a", "paras": [[1, 0, 0, text]]}
    with open(p + ".tmp", "w") as f:
        json.dump({"n": n, "items": [{"rec": rec, "from": 1, "upto": 1}]}, f)
    os.replace(p + ".tmp", p)


def look(what, reads):
    """prune beside a state for each shard there and one of no shard's: which it leaves, and how many files it read"""
    time.sleep(0.02)
    live = {names.state(names.key(read(d + "/" + f)["text"])) for d, _, fs in os.walk(ROOT) for f in fs}
    for p in live | {names.state(hashlib.sha1(what.encode()).hexdigest())}:
        open(p, "w").write("x")
    del READ[:]
    with contextlib.redirect_stdout(io.StringIO()):
        assert prune.main(["--force"]) == 0, what
    left = {e.path for e in os.scandir(names.STATES_DIR) if prune.NAME.match(e.name)}
    assert left == live, "%s: %d live states removed, %d others left" % (what, len(live - left), len(left - live))
    assert len(READ) == reads, "%s: %d files read, not %d" % (what, len(READ), reads)
    time.sleep(0.02)


def back(p, st):
    os.utime(p, ns=(st.st_atime_ns, st.st_mtime_ns))


os.makedirs(names.STATES_DIR)
for i in range(1, 7):
    save("s", i, "first text %d" % i)
    save("t", i, "other text %d" % i)
STORE = store.Store()
look("no keys kept", 12)
look("nothing changed", 0)

p, st = path("s", 2), os.stat(path("s", 2))
assert "first text 2" in STORE.shard("s", 2)["text"]
save("s", 2, "newer text 2")
back(p, st)
now = os.stat(p)
assert (now.st_size, now.st_mtime_ns) == (st.st_size, st.st_mtime_ns), "the test's own change shows"
assert "newer text 2" in STORE.shard("s", 2)["text"], "the reader kept a replaced shard"
look("replaced at the same size, its time set back", 1)

p, st = path("s", 3), os.stat(path("s", 3))
with open(p, "r+") as f:
    was = f.read()
    f.seek(was.index("first"))
    f.write("FIRST")
back(p, st)
look("written over in place, its time set back", 1)

d = os.path.dirname(path("t", 1))
shutil.copytree(d, d + ".new")  # its files' times with them
st = os.stat(path("t", 4))
save("t", 4, "OTHER text 4", d + ".new/00000004.json")
back(d + ".new/00000004.json", st)
os.rename(d, d + ".old")
os.rename(d + ".new", d)
shutil.rmtree(d + ".old")
look("a directory exchanged for a copy with one shard changed", 6)

os.mkdir(d + ".new")
for f in os.listdir(d):
    os.link(d + "/" + f, d + ".new/" + f)
os.rename(d, d + ".old")
os.rename(d + ".new", d)
shutil.rmtree(d + ".old")
look("a source packed again, its shards linked", 6)

os.remove(path("s", 6))
save("s", 7, "added text 7")
look("one removed and one added", 1)

whole = open(prune.KEYS, "rb").read()
for what, kept in (("cut short", whole[:len(whole) // 2]), ("empty", b""), ("one byte changed", whole.replace(b"[1", b"[2", 1)), ("no keys", b"x\ny")):
    open(prune.KEYS, "wb").write(kept)
    look("kept keys " + what, 12)
look("and written again", 0)
json.dump({"shard_tokens": 30000, "chars_per_token": 100}, open(CONFIG, "w"))
assert store.shard_dir() != ROOT and prune.remembered() == {}, "keys of another directory of shards"
print("kept: ok")
