#!/usr/bin/env python3
"""What is remembered of the store's shard files between two looks: the keys
prune.py keeps beside the states and the shards the reader keeps as read, and
when prune.py removes nothing.
Shards of a store of the test's own are changed so that little of their
files tells: the same size, the time set back, a directory exchanged for a
copy, a file only linked anew. After each change prune has to leave the
states of exactly the shards that are there and has to read no more files
than those that may have changed, whatever became of its keys; and the
reader has to be given the shard's new text. A shard moved while prune runs
has to keep its state, and a store that can't be read whole has to stop it
before it removes one, --force or not.
usage: kept.py"""
import contextlib, errno, hashlib, io, json, os, shutil, sys, tempfile, time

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
prune.WAITS = (0,) * len(prune.WAITS)
READ = []
THEN = {}  # what is done to the store right after prune read the shard at a path
read = store.read


def reads(path):
    READ.append(path)
    got = read(path)
    THEN.pop(path, lambda: None)()
    return got


store.read = reads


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


def live():
    """a state for each shard of the store, by name"""
    out = {names.state(names.key(read(d + "/" + f)["text"])) for d, _, fs in os.walk(ROOT) for f in fs if prune.SHARD.fullmatch(f)}
    for p in out:
        open(p, "w").write("x")
    return out


def left():
    return {e.path for e in os.scandir(names.STATES_DIR) if prune.NAME.match(e.name)}


def look(what, reads=None):
    """prune beside a state for each shard there and one of no shard's: which it leaves, and how many files it read"""
    time.sleep(0.02)
    want = live()
    open(names.state(hashlib.sha1(what.encode()).hexdigest()), "w").write("x")
    del READ[:]
    with contextlib.redirect_stdout(io.StringIO()):
        assert prune.main(["--force"]) == 0, what
    assert left() == want, "%s: %d live states removed, %d others left" % (what, len(want - left()), len(left() - want))
    assert reads in (None, len(READ)), "%s: %d files read, not %d" % (what, len(READ), reads)
    time.sleep(0.02)


def stops(what, path, args=("--force",)):
    """prune beside those states as well, when it can't know them all: nothing is removed, and the path is said"""
    there, err = left(), io.StringIO()
    with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(err):
        assert prune.main(list(args)) == 1, what
    assert left() == there, "%s: %d states removed" % (what, len(there - left()))
    assert err.getvalue().startswith("nothing removed: ") and path in err.getvalue(), "%s: %s" % (what, err.getvalue())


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

few, store.KEPT = store.KEPT, 2  # a run over more shards than are kept has each read once, not again for its next question
run, big = [("s", i) for i in range(1, 6)], store.Store()
for reads in 5, 0:
    del READ[:]
    big.ahead([big.files(*nm) for nm in run])
    assert all(big.shard(*nm) for nm in run) and len(READ) == reads, "%d files read, not %d" % (len(READ), reads)
big.ahead([big.files("t", 1)])
big.shard("t", 1)
assert len(big.kept) == 2, "a big run's shards are kept after it: %d" % len(big.kept)
store.KEPT = few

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

s, t, u = (os.path.dirname(path(x, 1)) for x in "stu")
save("u", 1, "third text 1")
away = "%s/repack/%s" % (WORK.name, os.path.basename(ROOT))
os.makedirs(away)
THEN[path("s", 1)] = lambda: os.rename(t, away + "/t.old")
THEN[path("u", 1)] = lambda: os.rename(away + "/t.old", t)
os.remove(prune.KEYS)
look("a source away while the others were read")
tail = path("t", 9)
save("t", 9, "the open tail", t + "/tail.json")
THEN[path("t", 1)] = lambda: (os.rename(t + "/tail.json", tail), save("t", 10, "a new tail", t + "/tail.json"))
want = live()
os.remove(prune.KEYS)
with contextlib.redirect_stdout(io.StringIO()):
    assert prune.main(["--force"]) == 0 and not want - left(), "a tail frozen after its directory was listed"
want = live()
os.rename(t, away + "/t.old")
with contextlib.redirect_stdout(io.StringIO()):
    assert prune.main(["--force"]) == 0 and left() == want, "a source left between the two renames of a swap"
os.rename(away + "/t.old", t)

scandir = os.scandir
for d in (t, ROOT, names.STATES_DIR):
    def failing(p):
        if p == d:
            raise OSError(errno.EIO, "no luck", p)
        return scandir(p)
    prune.os.scandir = failing
    try:
        with contextlib.redirect_stderr(io.StringIO()) as err:
            code = prune.main(["--force"])
    finally:
        prune.os.scandir = scandir
    assert code == 1 and left() == want and err.getvalue() == "nothing removed: %s: no luck\n" % d, "%s can't be listed: %s" % (d, err.getvalue())
whole = open(path("t", 2), "rb").read()
for what, kept in (("cut short", whole[:len(whole) // 2]), ("empty", b""), ("no shard", b"[]")):
    open(path("t", 2), "wb").write(kept)
    stops("a shard's file " + what, path("t", 2))
os.remove(path("t", 2))
os.symlink("nowhere", path("t", 2))
stops("a link to nothing", path("t", 2))
os.remove(path("t", 2))
open(path("t", 2), "wb").write(whole)
for f in (path("t", 3), t, ROOT):
    mode = os.stat(f).st_mode
    os.chmod(f, 0)
    if not os.access(f, os.R_OK):  # not so for root
        stops("without permission", f)
    os.chmod(f, mode)
os.mkdir(WORK.name + "/log")
for n in (1, 2):
    open(WORK.name + "/log/%08d.jsonl" % n, "w").close()
stops("a log of which nothing is said to be packed", ROOT + " lacks a batch of the log")
json.dump({"covered": 1}, open(ROOT + "/covered.json", "w"))
stops("a log not packed whole, as in a reshard", ROOT + " lacks a batch of the log")
open(ROOT + "/covered.json", "w").close()
stops("a mark that can't be read", ROOT + "/covered.json")
json.dump({"covered": 2}, open(ROOT + "/covered.json", "w"))
look("a log packed whole")
os.rename(ROOT, ROOT + ".away")
stops("no directory of shards", ROOT)
os.mkdir(ROOT)
stops("an empty one", ROOT)
os.rmdir(ROOT)
os.rename(ROOT + ".away", ROOT)
os.rename(CONFIG, CONFIG + ".away")
stops("no settings", CONFIG)
os.rename(CONFIG + ".away", CONFIG)
for p in live():  # under names that take another tail's weights
    open("%s/%s.wn.f2" % (names.WN_DIR, hashlib.sha1(p.encode()).hexdigest()), "w").write("x")
stops("word nulls of another tail", "word nulls", ())
look("and all is well again")
os.mkdir(WORK.name + "/book")
assert names.book_id(WORK.name + "/book/book.f2") is None, "a book where there is no file"
os.chmod(WORK.name + "/book", 0)
if not os.access(WORK.name + "/book", os.X_OK):
    try:
        assert not names.book_id(WORK.name + "/book/book.f2"), "a book that can't be read is one"
        raise AssertionError("a book that can't be read is taken for none")
    except PermissionError:
        pass
os.chmod(WORK.name + "/book", 0o700)

json.dump({"shard_tokens": 30000, "chars_per_token": 100}, open(CONFIG, "w"))
assert store.shard_dir() != ROOT and prune.remembered() == {}, "keys of another directory of shards"
print("kept: ok")
