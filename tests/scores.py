#!/usr/bin/env python3
"""The scores a reader keeps across a restart (f2serve.py keep and recall),
when their file can't be read. No model is loaded: what makes a score is
stood in for, and the scores are the test's own. A file that is there and
can't be read is not written over, and is taken in once it can be; one that
isn't whole is moved aside; a write that fails is done again. And a shard's
file that can't be read is said, not taken for a shard the store lacks.
usage: scores.py"""
import array, contextlib, errno, io, json, os, sys, tempfile, types

HERE = os.path.dirname(os.path.abspath(__file__))
WORK = tempfile.TemporaryDirectory()
os.environ.update(EPISTEME_HOME=WORK.name, F2_MODEL="/no/model", F2_BOOK="/no/book", F2_STATES=WORK.name + "/states")
for name in ("F2_TAIL", "F2_WORDNULLS", "F2_SCORES", "SCORES"):
    os.environ.pop(name, None)
sys.path.insert(0, HERE + "/../deploy/f2")
sys.modules["model"] = types.SimpleNamespace(TOKENS=1024, VERSION="v", by=lambda: "none")
sys.modules["f2pass"] = sys.modules["bm25"] = types.SimpleNamespace(DEVICE="cuda")
import f2serve, store

PATH = WORK.name + "/f2/scores.f2"


def start(**scores):
    """a reader that has just started and scored these since: name -> number; whether it could read the file"""
    f2serve.SCORES.clear()
    f2serve.CHANGED[0] = f2serve.RECALLED[0] = False
    with contextlib.redirect_stdout(io.StringIO()):
        try:
            f2serve.recall(PATH)
            read = True
        except OSError:
            read = False
    made(**scores)
    return read


def made(**scores):
    for k, x in scores.items():
        f2serve.SCORES[(k, "q", True)] = array.array("f", [x] * 3)
        f2serve.SCORES.move_to_end((k, "q", True))
        f2serve.CHANGED[0] = True


def there():
    return [(k[0], v[0]) for k, v in f2serve.SCORES.items()]


def kept():
    """what the next reader finds, the last asked last"""
    now = list(f2serve.SCORES.items()), f2serve.CHANGED[0], f2serve.RECALLED[0]
    assert start(), "the file can't be read"
    out = there()
    f2serve.SCORES.clear()
    f2serve.SCORES.update(now[0])
    f2serve.CHANGED[0], f2serve.RECALLED[0] = now[1:]
    return out


def fails(what):
    try:
        f2serve.keep(PATH)
    except OSError:
        assert f2serve.CHANGED[0], what + ": the scores are taken for written"
        return
    raise AssertionError(what + ": written")


def unreadable(no):
    def opened(path, *a, **k):
        if path == PATH:
            raise OSError(no, os.strerror(no), path)
        return open(path, *a, **k)
    f2serve.open = opened


assert start(a=1, b=2) and there() == [("a", 1), ("b", 2)], "no file"
f2serve.keep(PATH)
assert not f2serve.CHANGED[0] and kept() == [("a", 1), ("b", 2)], "written and read"
assert start(c=3, a=4)
f2serve.keep(PATH)
assert kept() == [("b", 2), ("c", 3), ("a", 4)], "written over by a reader that had read it"

for no in (errno.EIO, errno.EMFILE, errno.EACCES):
    whole = open(PATH, "rb").read()
    unreadable(no)
    assert not start(d=5, b=6), "a file that can't be read is taken for none"
    fails("a file that can't be read")
    assert open(PATH, "rb").read() == whole, "a file that can't be read is written over"
    made(e=7)
    del f2serve.open
    f2serve.keep(PATH)
    assert kept() == there() == [("c", 3), ("a", 4), ("d", 5), ("b", 6), ("e", 7)], "read at last: %s" % kept()
    open(PATH, "wb").write(whole)

whole = open(PATH, "rb").read()
for what, bad in (("cut short", whole[:-8]), ("its head cut", whole[:20]), ("another's", b"some other program's"), ("other lengths", whole.replace(b'"lens": [3', b'"lens": [2'))):
    open(PATH, "wb").write(bad)
    assert start(f=8), what
    f2serve.keep(PATH)
    assert open(PATH + ".damaged", "rb").read() == bad, what + ": not moved aside"
    assert kept() == [("f", 8)], what
    os.remove(PATH + ".damaged")

open(PATH, "wb").write(whole)
f2serve.model.VERSION = "another"
assert start(g=9) and there() == [("g", 9)], "scores of another model"
f2serve.keep(PATH)
assert kept() == [("g", 9)] and {"a", "b", "c"} < set(f2serve.lately(PATH)[0]), "the shards asked before are not named"
open(PATH, "wb").close()
assert start(h=1), "an empty file"
f2serve.keep(PATH)
assert kept() == [("h", 1)] and os.listdir(WORK.name + "/f2") == ["scores.f2"], "an empty file"

made(i=2)
write, f2serve.write = f2serve.write, lambda data, path: open(WORK.name + "/no/such/directory", "w")
fails("no room to write")
f2serve.write = write
f2serve.keep(PATH)
assert kept() == [("h", 1), ("i", 2)], "written the next time"

json.dump({"shard_tokens": 4000, "chars_per_token": 100}, open(WORK.name + "/config.json", "w"))
d = store.shard_dir() + "/s"
os.makedirs(d)
rec = {"id": "r1", "ts": "2024-01-01", "source": "s", "author": "a", "paras": [[1, 0, 0, "a text"]]}
json.dump({"n": 1, "items": [{"rec": rec, "from": 1, "upto": 1}]}, open(d + "/00000001.json", "w"))
assert f2serve.held("s", 1)["n"] == 1 and f2serve.held("s", 2) is None and f2serve.held("t", 1) is None
stat = os.stat
for no in (errno.EIO, errno.EACCES):
    def failing(path, *a, **k):
        if path == d + "/00000001.json":
            raise OSError(no, os.strerror(no), path)
        return stat(path, *a, **k)
    store.os.stat = failing
    try:
        f2serve.held("s", 1)
        raise AssertionError("a shard that can't be read is one the store lacks")
    except f2serve.Unfit as e:
        assert "shard 1 of s" in str(e) and os.strerror(no) in str(e), e
    finally:
        store.os.stat = stat
print("scores: ok")
