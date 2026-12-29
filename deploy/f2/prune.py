"""prune.py [--dry] [--force]: remove the files under F2_STATES that a reader
reads for no shard the store holds now.

  EPISTEME_HOME=... python prune.py --dry

A reader keeps a state and a word null for every shard text it has read,
under names that are the text's, the model's and the book's (names.py), and
removes none. A tail that grows, a record that changes, a source packed
again or taken out, a book fitted again (fit.py) and a new layout of a
state each leave files no reader says the name of again: a store that is
fed every hour leaves its tails' behind every hour, and a new book or layout
leaves a whole store's.

Kept, for each shard of the store (the frozen shards and the tail of each
source's directory, rendered as the reader renders them): its state and its
word null. Every other file there whose name is a kept file's (forty hex
digits, then a suffix) is removed; --dry removes nothing and prints the
same counts. A file of any other name is left and counted.

Only the shards whose files changed since the last run are read. What a
file's shard is kept under is known by the file's path, size, inode and
times of change (KEYS, beside the states), as the last run read it; the time
of the inode's change is among them since no program can set it back, so a
file written over in place or another put at its path is read again whatever
its size and its own time say (and so is one that was only linked anew, as
ingest does with what it finds unchanged: a third of a millisecond each). A file changed less than SETTLED seconds
before it was read is not remembered: a second change could bear the same
time. When KEYS is missing, not whole, of another directory of shards or by
other code than this, every file is read. --dry reads KEYS and leaves it.

It loads no model and runs beside the reader. The directory is listed
before the store is read, so a state the reader keeps meanwhile for a shard
made since is not among the files looked at; a write not yet renamed
(.tmp) is left unless it is over an hour old. A state removed wrongly costs
its shard's prefill and nothing else.

A file is taken for no shard's only when every shard is known. Nothing is
removed, --force or not, and the path and the reason are said, when a
directory can't be listed, a shard's file or the settings can't be read, the
store holds no shard (its directory gone, empty or not mounted), or it still
changes or lacks a batch of the log after a minute of looks (an ingest is
writing it, or was cut short; shards). The same for a book that is there and
can't be read (names.book_id).

Run with another model directory, book, tail or store than the reader's
(F2_MODEL, F2_BOOK, F2_TAIL, EPISTEME_HOME), every state or every word null
would have a stranger's name. So when more than half of either would go,
nothing is removed and it says so; --force removes anyway, for the store
whose book or tail was just made again. Shards without a state don't count: a
reader that is off most of the time has not read what was added meanwhile.
The exit code is 1 whenever it stopped, 0 when it did its work.

env: EPISTEME_HOME, F2_MODEL, F2_BOOK, F2_TAIL, F2_STATES, F2_WORDNULLS, as the reader's
(a word null made under other tail weights is a stranger's, as one made under another book).
"""
import hashlib, json, os, re, sys, time
import names, store

NAME = re.compile(r"[0-9a-f]{40}\.")  # a state's, a word null's or an unfinished write's
NULL = re.compile(r"[0-9a-f]{40}\.wn\.")  # a word null's
SHARD = re.compile(r"[0-9].*\.json|tail\.json")  # a frozen shard's file or the open tail's
WAITS = (0, 0, 1, 2, 4, 8, 16, 32)  # seconds before each look at the store, until one finds what the look before it did
KEYS = names.STATES_DIR + "/keys.json"  # a line with the digest of the rest, then what each shard file's text is kept under
SETTLED = 10  # seconds since a file's change after which another change shows in its times
TMP_AGE = 3600  # seconds after which an unfinished write is taken for abandoned


class Stop(Exception):
    """why nothing is removed"""


def said(e):
    """an error's reason, without the path"""
    return e.strerror if isinstance(e, OSError) and e.strerror else "%s: %s" % (type(e).__name__, e)


def entries(d):
    """what directory d holds: all of it, or an error"""
    with os.scandir(d) as it:
        return list(it)


def listing(dirs):
    """(path, bytes, modified) of every file in dirs, none of a directory that isn't there"""
    out = []
    for d in dirs:
        try:
            held = entries(d)
        except FileNotFoundError:
            continue
        for e in held:
            try:
                if e.is_file(follow_symlinks=False):
                    out.append((e.path, e.stat().st_size, e.stat().st_mtime))
            except FileNotFoundError:  # renamed since, by the reader that wrote it
                pass
    return out


def stamp():
    """what the remembered keys hold for: these shards, by this code"""
    code = b"".join(open(m.__file__, "rb").read() for m in (names, store))
    return [store.shard_dir(), hashlib.sha1(code).hexdigest()]


def remembered():
    """path -> [what the file was (seen), its shard's key] as the last run
    left them; none when they are not whole or hold for something else"""
    try:
        digest, said = open(KEYS, "rb").read().split(b"\n", 1)
        if hashlib.sha1(said).hexdigest().encode() == digest:
            by, keys = json.loads(said)
            return keys if by == stamp() else {}
    except (OSError, ValueError):
        pass
    return {}


def remember(keys):
    said = json.dumps([stamp(), keys]).encode()
    try:
        with open(KEYS + ".tmp", "wb") as f:  # two runs at once may mix theirs: the digest tells
            f.write(hashlib.sha1(said).hexdigest().encode() + b"\n" + said)
            f.flush()
            os.fsync(f.fileno())
        os.replace(KEYS + ".tmp", KEYS)
    except OSError as e:  # the next run reads every file again
        print("the shards' keys are not kept: %s" % e, file=sys.stderr)


def seen(st):
    return [st.st_size, st.st_ino, st.st_mtime_ns, st.st_ctime_ns]


def root():
    """the directory of the store's shards"""
    try:
        return store.shard_dir()
    except Exception as e:
        raise Stop("%s/config.json: %s" % (store.HOME, said(e)))


def look(top):
    """path -> what it is now (seen), of each directory and each shard file of
    the store: the sources' directories under top, and those a source packed
    again is exchanged through (src/store.bend Store.swap), the one place its
    shards have while that is half done"""
    out, dirs = {top: seen(os.stat(top))}, [top]
    swaps = "%s/repack/%s" % (store.HOME, os.path.basename(top))
    try:
        out[swaps] = seen(os.stat(swaps))
        dirs.append(swaps)
    except FileNotFoundError:
        pass
    for d in [e.path for t in dirs for e in entries(t) if e.is_dir()]:
        out[d] = seen(os.stat(d))
        for e in entries(d):
            if SHARD.fullmatch(e.name):
                out[e.path] = seen(os.stat(e.path))
    return out


def behind(top):
    """whether the log holds a batch the shards don't (src/store.bend
    Store.mark and Store.left): an ingest is packing it or was cut short, and
    while it packs the whole log again sources have no shard yet"""
    path = top + "/covered.json"
    try:
        mark = json.load(open(path))["covered"]
    except FileNotFoundError:
        mark = 0
    except Exception as e:
        raise Stop("%s: %s" % (path, said(e)))
    try:
        os.stat("%s/log/%08d.jsonl" % (store.HOME, mark + 1))
    except FileNotFoundError:
        return False
    return True


def shards(top, had):
    """path -> [what the file is, its shard's key] of the store's shards: the
    keys in had of files that are what they were, and the others read. The
    store is looked at until two looks find the same, with every file read
    between them and all of the log packed, so an ingest that moves a shard
    meanwhile (a tail frozen, a source exchanged for one packed again) hides
    none"""
    os.stat(top)
    last, got = None, dict(had)
    for wait in WAITS:
        time.sleep(wait)
        if behind(top):
            last, why = None, "%s lacks a batch of the log" % top
            continue
        try:
            now = look(top)
        except FileNotFoundError as e:
            if e.filename == top:
                raise
            last, why = None, "%s is listed and not there" % e.filename
            continue
        files = sorted(f for f in now if SHARD.fullmatch(os.path.basename(f)))
        if now == last:
            if not files:
                raise Stop("%s holds no shard" % top)
            return {f: got[f] for f in files}
        last, why = now, "%s changes" % top
        for f in files:
            if f not in got or got[f][0] != now[f]:
                try:
                    got[f] = [now[f], names.key(store.read(f)["text"])]
                except FileNotFoundError:
                    last = None
                except Exception as e:
                    raise Stop("%s: %s" % (f, said(e)))
    raise Stop("%s, still at the last of %d looks: an ingest is writing the store or was cut short" % (why, len(WAITS)))


def kept(path):
    try:
        return os.path.getsize(path) > 0
    except OSError:
        return False


def judged(dry, force):
    """(path, bytes, modified) of the files there, and those of them to remove"""
    t0, top = time.time(), root()
    files = listing(sorted({names.STATES_DIR, names.WN_DIR}))
    had = remembered()
    found = shards(top, had)
    keys = [k for _, k in found.values()]
    if not dry:
        remember({f: x for f, x in found.items() if t0 - max(x[0][2:]) / 1e9 > SETTLED})
    keep, stated = set(), 0
    for k in keys:
        state = names.state(k)
        keep.update((state, names.null(k)))
        stated += kept(state)
    ours = [f for f in files if NAME.match(os.path.basename(f[0]))]
    gone = [f for f in ours if f[0] not in keep and not (f[0].endswith(".tmp") and t0 - f[2] < TMP_AGE)]
    print("%d shards in the store, %d of them read, %d with a state; %d files, %.1f GB, %d of no state's name"
          % (len(keys), sum(had.get(f) is not x for f, x in found.items()), stated, len(files), size(files), len(files) - len(ours)), flush=True)
    for what, null in (("states", False), ("word nulls", True)):
        n, of = (sum(bool(NULL.match(os.path.basename(f[0]))) == null for f in fs) for fs in (gone, ours))
        if n * 2 > of and not force and not dry:
            raise Stop("%d of the %d %s are no shard's under these names (F2_MODEL %s, F2_BOOK %s, book %s, F2_TAIL %s); "
                       "--force removes anyway" % (n, of, what, names.DIR, names.BOOK_PATH, names.BOOK_ID, names.TAIL))
    return files, gone


def size(files):
    return sum(f[1] for f in files) / 1e9


def main(args):
    t0, dry = time.time(), "--dry" in args
    try:
        files, gone = judged(dry, "--force" in args)
    except (Stop, OSError) as e:
        print("nothing removed: %s" % (e if isinstance(e, Stop) else "%s: %s" % (e.filename, said(e))), file=sys.stderr)
        return 1
    for n, f in enumerate(() if dry else gone):
        try:
            os.remove(f[0])
        except FileNotFoundError:
            pass
        except OSError as e:
            print("stopped after %d of %d files: %s: %s" % (n, len(gone), f[0], said(e)), file=sys.stderr)
            return 1
    print("%s %d files, %.1f GB; %d files, %.1f GB kept; %.0f s"
          % ("would remove" if dry else "removed", len(gone), size(gone), len(files) - len(gone), size(files) - size(gone), time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
