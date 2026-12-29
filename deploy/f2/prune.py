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

Run with another model directory, book or store than the reader's (F2_MODEL,
F2_BOOK, EPISTEME_HOME), every state would have a stranger's name. So when
more than half of the files would go, nothing is removed and it says so;
--force removes anyway, for the store whose book was just fitted again.
Shards without a state don't count: a reader that is off most of the time
has not read what was added meanwhile.

env: EPISTEME_HOME, F2_MODEL, F2_BOOK, F2_TAIL, F2_STATES, F2_WORDNULLS, as the reader's
(a word null made under other tail weights is a stranger's, as one made under another book).
"""
import glob, hashlib, json, os, re, sys, time
import names, store

NAME = re.compile(r"[0-9a-f]{40}\.")  # a state's, a word null's or an unfinished write's
KEYS = names.STATES_DIR + "/keys.json"  # a line with the digest of the rest, then what each shard file's text is kept under
SETTLED = 10  # seconds since a file's change after which another change shows in its times
TMP_AGE = 3600  # seconds after which an unfinished write is taken for abandoned


def listing(dirs):
    """(path, bytes, modified) of every file in dirs"""
    out = []
    for d in dirs:
        if os.path.isdir(d):
            with os.scandir(d) as it:
                out += [(e.path, e.stat().st_size, e.stat().st_mtime) for e in it if e.is_file(follow_symlinks=False)]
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


def shards(had):
    """path -> [what the file is, its shard's key] of the store's shards:
    each source directory's frozen shards and its tail; the keys in had of
    files that are what they were, and the others read"""
    keys = {}
    for d in sorted(glob.glob(glob.escape(store.shard_dir()) + "/*/")):
        for f in sorted(glob.glob(glob.escape(d) + "[0-9]*.json")) + [d + "tail.json"]:
            try:
                was = seen(os.stat(f))  # before it is read: a change while it is read shows the next time
            except FileNotFoundError:
                continue
            got = had.get(f)
            keys[f] = got if got and got[0] == was else [was, names.key(store.read(f)["text"])]
    return keys


def kept(path):
    try:
        return os.path.getsize(path) > 0
    except OSError:
        return False


def main(args):
    dry, force = "--dry" in args, "--force" in args
    t0 = time.time()
    files = listing(sorted({names.STATES_DIR, names.WN_DIR}))
    had = remembered()
    found = shards(had)
    keys = [k for _, k in found.values()]
    if not dry:
        remember({f: x for f, x in found.items() if t0 - max(x[0][2:]) / 1e9 > SETTLED})
    keep, stated = set(), 0
    for k in keys:
        state = names.state(k)
        keep.update((state, names.null(k)))
        stated += kept(state)
    gone = [(p, b) for p, b, m in files
            if p not in keep and NAME.match(os.path.basename(p)) and not (p.endswith(".tmp") and t0 - m < TMP_AGE)]
    other = sum(1 for p, b, m in files if not NAME.match(os.path.basename(p)))
    total = sum(b for _, b, _ in files)
    print("%d shards in the store, %d of them read, %d with a state; %d files, %.1f GB, %d of no state's name"
          % (len(keys), sum(had.get(f) is not x for f, x in found.items()), stated, len(files), total / 1e9, other), flush=True)
    if len(gone) * 2 > len(files) and not force and not dry:
        print("nothing removed: %d of the %d files are no shard's under these names "
              "(F2_MODEL %s, F2_BOOK %s, book %s); --force removes anyway"
              % (len(gone), len(files), names.DIR, names.BOOK_PATH, names.BOOK_ID))
        return 1
    if not dry:
        for p, _ in gone:
            try:
                os.remove(p)
            except FileNotFoundError:
                pass
    size = sum(b for _, b in gone)
    print("%s %d files, %.1f GB; %d files, %.1f GB kept; %.0f s"
          % ("would remove" if dry else "removed", len(gone), size / 1e9, len(files) - len(gone), (total - size) / 1e9, time.time() - t0))
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
