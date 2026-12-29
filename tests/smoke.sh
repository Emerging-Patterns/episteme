#!/usr/bin/env bash
# The IO shell end to end on synthetic records given as JSON lines: ingest,
# shards split by source, sources, show, a run with nothing new, a crash
# between the batch and the shards (reads go on and say so, a bare ingest
# packs), a crash at every step of writing a source's shards, new, grown or
# packed again (reads give the shards of before the batch or of after it,
# and the next ingest gives those of after it), a
# crash between a source's shards and the covered mark, a store of which
# nothing is packed, a lost tail, a
# stale shard size, a crash in the middle of a run, the ingest lock (a
# second ingest refused, the lock removed after a failed one), ask (with
# and without --since), its telemetry line and eval without readers, and
# changes and removals (a changed record keeps its place), an id that is
# none, records on a pipe, ids that name no source, found by their notes
# or without them, and by an ingest that has them again, files of the store
# that are there and can't be read, and many sources with few files allowed
# to be open. Each ingest case ends with no id twice in the log, but the
# records', whose changes reuse ids, and shards byte for byte as a reshard
# writes them. EPISTEME names the binary (default bin/episteme, built with
# `bend main.bend -o bin/episteme`).
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
bin=${EPISTEME:-$here/../bin/episteme}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT

export EPISTEME_HOME=$work/home
mkdir -p "$EPISTEME_HOME" "$work/rec"
log=$EPISTEME_HOME/log

fail() { echo "smoke: FAIL: $*" >&2; exit 1; }

# a corpus: the records of the fixture book (tests/fixtures/records, a book
# cut at its headings, offsets into the whole file) under one or more
# names, as $work/rec/<name>.jsonl
corpus() {
  local name=$1; shift
  : > "$work/rec/$name.jsonl"
  for book in "$@"; do
    sed "s#book:tiny/tiny-book#book:$name/$book#g; s#\"author\":\"tiny-book\"#\"author\":\"$book\"#" \
      "$here/fixtures/records/tiny-book.jsonl" >> "$work/rec/$name.jsonl"
  done
}

# ingest a corpus's records
book() { "$bin" ingest records "$work/rec/$1.jsonl"; }

# a config whose shard size is tokens * 80 characters
config() {
  printf '{"shard_tokens": %s, "chars_per_token": 8000, "pool": [["http://127.0.0.1:18130", 2]], "budget_tokens": 60000}\n' \
    "$1" > "$EPISTEME_HOME/config.json"
}

batches() { ls "$log" | wc -l; }

# no record id twice in the log
unique() {
  local dups
  dups=$(cat "$log"/*.jsonl | grep -o '^{"id":"[^"]*"' | sort | uniq -d)
  [ -z "$dups" ] || fail "$1: ids twice in the log: $dups"
}

# every shard of a size holds the one source its directory names
one_source() {
  local d src f
  for d in "$EPISTEME_HOME/shards/$1"/*/; do
    src=$(basename "$d" | sed 's/%2F/\//g; s/%2E/./g; s/%25/%/g')
    for f in "$d"*.json; do
      grep -q "\"sources\":\[\"$src\"\]" "$f" || fail "$2: $f does not hold $src alone"
    done
  done
}

# the frozen shards of the configured size, as paths under its directory
frozen_of() { (cd "$1" && find . -name '*.json' ! -name tail.json ! -name covered.json | sort); }

# the shards of the configured size are those a reshard writes
fresh() {
  local dir=$EPISTEME_HOME/shards/$1
  rm -rf "$work/inc"; cp -r "$dir" "$work/inc"
  "$bin" ingest --reshard > /dev/null
  diff -r "$work/inc" "$dir" > /dev/null || fail "$2: the shards differ from a reshard"
  one_source "$1" "$2"
}

waiting='^1 log batch is not packed yet, and what it holds may be missing here: an ingest is packing it, or run episteme ingest$'

# an ingest cut short at any step of writing the shards of the source whose
# directory is $2: the files of $work/after put into $work/before one after
# the other, as an ingest writes them, the tail after the frozen shards and
# sizes last. At each step the sources and the record $3 (nothing when "")
# are those of before or of after, and the next ingest gives the shards of
# after
cut_short() {
  local what=$1 dir=$2 id=$3 f
  rm -rf "$shards"; cp -r "$work/after" "$shards"
  "$bin" sources > "$work/rows.after"
  [ -z "$id" ] || "$bin" show "$id" > "$work/show.after"
  rm -rf "$shards"; cp -r "$work/before" "$shards"
  "$bin" sources > "$work/rows.before" 2> /dev/null
  for f in - $(cd "$work/after/$dir" && ls | grep -v '^tail.json$\|^sizes$') tail.json sizes; do
    if [ "$f" != - ]; then
      mkdir -p "$shards/$dir"
      cp "$work/after/$dir/$f" "$shards/$dir/$f"
    fi
    "$bin" sources > "$work/rows.txt" 2> "$work/err.txt" || fail "$what, cut short after $f: sources: $(cat "$work/err.txt")"
    cmp -s "$work/rows.txt" "$work/rows.before" || cmp -s "$work/rows.txt" "$work/rows.after" \
      || fail "$what, cut short after $f: sources gives neither the shards of before nor of after: $(cat "$work/rows.txt")"
    grep -q "$waiting" "$work/err.txt" || fail "$what, cut short after $f: sources does not say a batch waits: $(cat "$work/err.txt")"
    if [ -n "$id" ]; then
      "$bin" show "$id" > "$work/show.txt" || fail "$what, cut short after $f: no record $id"
      cmp -s "$work/show.txt" "$work/show.after" || fail "$what, cut short after $f: show gives an old $id"
    fi
    rm -rf "$work/cut"; cp -r "$shards" "$work/cut"
    "$bin" ingest 2> "$work/err.txt" || fail "$what, cut short after $f: the next ingest: $(cat "$work/err.txt")"
    diff -r "$work/after" "$shards" > /dev/null || fail "$what, cut short after $f: the caught-up shards differ"
    rm -rf "$shards"; cp -r "$work/cut" "$shards"
  done
  "$bin" ingest 2> /dev/null
}

corpus tiny tiny-book tiny-two
config 100
shards=$EPISTEME_HOME/shards/8000

book tiny > /dev/null
[ "$(batches)" = 2 ] || fail "one log batch per source after the first ingest"
frozen=$(frozen_of "$shards")
[ -n "$frozen" ] || fail "the fixture should freeze at least one shard"
[ -f "$shards/book:tiny%2Ftiny-book/tail.json" ] || fail "no shard directory for book:tiny/tiny-book: $(ls "$shards")"
[ -f "$shards/book:tiny%2Ftiny-two/tail.json" ] || fail "no shard directory for book:tiny/tiny-two: $(ls "$shards")"
grep -q '^{"covered":2}$' "$shards/covered.json" || fail "the covered mark: $(cat "$shards/covered.json")"
one_source 8000 "first ingest"

"$bin" sources > "$work/sources.txt"
grep -q '^book:tiny/tiny-book ' "$work/sources.txt" || fail "sources lacks book:tiny/tiny-book: $(cat "$work/sources.txt")"

# the second record starts at the first heading, offset 49: its paragraph 1
# is the heading line and the line under it, at whole-file offsets 49..112
"$bin" show 'book:tiny/tiny-book@49#1' > "$work/show.txt"
grep -q 'The lantern keeper counted seven gulls before noon.' "$work/show.txt" \
  || fail "show printed: $(cat "$work/show.txt")"
grep -q '\[1,49,112,"Chapter One\\nThe lantern keeper' "$log/00000001.jsonl" \
  || fail "paragraph offsets are not whole-file offsets"

# nothing new: no batch and no file written
cp -r "$shards" "$work/before"
touch "$work/mark"
book tiny > /dev/null
[ "$(batches)" = 2 ] || fail "a run with nothing new wrote a log batch"
[ -z "$(find "$EPISTEME_HOME" -type f -newer "$work/mark")" ] || fail "a run with nothing new wrote a file"
for f in $frozen; do cmp "$work/before/$f" "$shards/$f" || fail "frozen shard $f changed"; done
unique "nothing new"

# a crash after the batch and before the shards: put the shards back as
# they were; reads give what is packed, say a batch waits and write nothing,
# and the next ingest packs the batch
corpus later tiny-book
book later > /dev/null
[ "$(batches)" = 3 ] || fail "the later book wrote no log batch"
[ -e "$EPISTEME_HOME/lock" ] && fail "an ingest left its lock"
for f in $frozen; do cmp "$work/before/$f" "$shards/$f" || fail "frozen shard $f changed on append"; done
cp -r "$shards" "$work/after"
rm -rf "$shards"
cp -r "$work/before" "$shards"
"$bin" sources > "$work/out.txt" 2> "$work/err.txt" || fail "sources beside a waiting batch: $(cat "$work/err.txt")"
cmp "$work/out.txt" "$work/sources.txt" || fail "sources beside a waiting batch: $(cat "$work/out.txt")"
grep -q "$waiting" "$work/err.txt" || fail "sources does not say a batch waits: $(cat "$work/err.txt")"
"$bin" ask --filter book:later/ "q" > "$work/out.txt" 2> "$work/err.txt" || fail "ask beside a waiting batch: $(cat "$work/err.txt")"
[ "$(tail -n 1 "$work/out.txt" | grep -c "$waiting")" = 1 ] || fail "ask does not end with the batch that waits: $(cat "$work/out.txt")"
"$bin" show 'book:later/tiny-book@49#1' | grep -q 'seven gulls' || fail "show does not find a record of the waiting batch"
diff -r "$work/before" "$shards" > /dev/null || fail "a read wrote the shards"
book later > /dev/null 2> "$work/err.txt"
grep -q 'packed log batches 3 to 3' "$work/err.txt" || fail "no catch-up: $(cat "$work/err.txt")"
[ "$(batches)" = 3 ] || fail "a re-run after a crash wrote a log batch"
diff -r "$work/after" "$shards" > /dev/null || fail "the caught-up shards differ"
unique "crash"
fresh 8000 "crash"
"$bin" sources 2>&1 | grep -q 'not packed' && fail "sources says a batch waits when none does"
cut_short "a new source" 'book:later%2Ftiny-book' ""

# a crash after a source's shards and before the covered mark: the source
# is caught up from its own tail, and its batch is not packed twice
corpus again tiny-book
book again > /dev/null
[ "$(batches)" = 4 ] || fail "the again book wrote no log batch"
[ -f "$shards/book:again%2Ftiny-book/tail.json" ] || fail "a source new in a batch got no shards"
cp "$work/after/covered.json" "$shards/covered.json"
"$bin" ingest 2> "$work/err.txt"
grep -q 'packed log batches 4 to 4' "$work/err.txt" || fail "no catch-up after the mark: $(cat "$work/err.txt")"
grep -q '^{"covered":4}$' "$shards/covered.json" || fail "the mark did not move: $(cat "$shards/covered.json")"
unique "mark"
fresh 8000 "mark"

# a lost tail: a source directory without tail.json, the mark kept and
# then behind its batch, is refused by a read and by an ingest's sync
# rather than packed again from an empty tail over its frozen shard 1, the
# failed ingest removing its lock; a reshard mends it
rm -rf "$work/lost"; cp -r "$shards" "$work/lost"
rm "$shards/book:again%2Ftiny-book/tail.json"
"$bin" show 'book:again/tiny-book@49' | grep -q 'seven gulls' || fail "show read the shards of a source without its tail"
mv "$EPISTEME_HOME/ids" "$work/ids.away"
if "$bin" show 'book:again/tiny-book@49' > /dev/null 2> "$work/err.txt"; then fail "a source without its tail was read"; fi
mv "$work/ids.away" "$EPISTEME_HOME/ids"
grep -q 'book:again%2Ftiny-book lacks a shard its sizes file names; run episteme ingest --reshard' "$work/err.txt" \
  || fail "no lost-tail refusal on read: $(cat "$work/err.txt")"
cp "$work/after/covered.json" "$shards/covered.json"
if "$bin" ingest > /dev/null 2> "$work/err.txt"; then fail "a sync packed onto a lost tail"; fi
grep -q 'has no tail.json; run episteme ingest --reshard' "$work/err.txt" \
  || fail "no lost-tail refusal on sync: $(cat "$work/err.txt")"
[ -e "$EPISTEME_HOME/lock" ] && fail "a failed ingest left its lock"
cmp "$work/lost/book:again%2Ftiny-book/00000001.json" "$shards/book:again%2Ftiny-book/00000001.json" \
  || fail "frozen shard 1 was written over"
"$bin" ingest --reshard > /dev/null 2>&1 || fail "the reshard after a lost tail failed"
diff -r "$work/lost" "$shards" > /dev/null || fail "the reshard after a lost tail differs"

# a store of which nothing is packed: reads refuse rather than answer that
# it holds nothing
rm -rf "$shards"
for args in 'sources' 'ask --filter book:tiny/ q'; do
  rc=0; "$bin" $args > /dev/null 2> "$work/err.txt" || rc=$?
  [ "$rc" = 1 ] || fail "$args over a store with nothing packed exited $rc, not 1"
  grep -q '^episteme: nothing is packed into 8000-character shards yet, and the log holds 4 batches; run episteme ingest$' "$work/err.txt" \
    || fail "$args over a store with nothing packed: $(cat "$work/err.txt")"
done
"$bin" ingest 2> /dev/null
diff -r "$work/lost" "$shards" > /dev/null || fail "the shards packed again from nothing differ"

# a stale size: ingest at 8080 characters, then back at 8000, which has
# missed two batches
config 101
corpus third tiny-book
corpus fourth tiny-book
book third > /dev/null
book fourth > /dev/null
[ "$(batches)" = 6 ] || fail "the 8080 ingests wrote no batches"
fresh 8080 "other size"
config 100
"$bin" ingest 2> "$work/err.txt"
grep -q 'packed log batches 5 to 6' "$work/err.txt" || fail "the stale size was not caught up: $(cat "$work/err.txt")"
"$bin" sources | grep -q '^book:fourth/tiny-book ' || fail "sources lacks book:fourth/tiny-book"
unique "stale size"
fresh 8000 "stale size"

# a crash in the middle of a run (one batch per source), then a run over
# another corpus that has nothing new, then the first again: only the
# source the crash lost is added
corpus pair pair-one pair-two
cp -r "$EPISTEME_HOME" "$work/home-before-pair"
book pair > /dev/null
[ "$(batches)" = 8 ] || fail "the pair corpus wrote no batches"
rm "$log/00000008.jsonl"
rm -rf "$EPISTEME_HOME/shards"
cp -r "$work/home-before-pair/shards" "$EPISTEME_HOME/shards"
book tiny > /dev/null
[ "$(batches)" = 7 ] || fail "a run with nothing new wrote a log batch after the crash"
book pair > "$work/pair.txt"
grep -q '^book:pair/pair-one: 0 records' "$work/pair.txt" || fail "pair-one ran again: $(cat "$work/pair.txt")"
grep -q '^book:pair/pair-two: 6 records' "$work/pair.txt" || fail "pair-two was not added: $(cat "$work/pair.txt")"
[ "$(batches)" = 8 ] || fail "the pair re-run did not add one batch"
unique "crash in a run"
fresh 8000 "crash in a run"

# the lock: while it exists a second ingest refuses, naming it, writes
# nothing and leaves the lock for its holder
corpus locked tiny-book
mkdir "$EPISTEME_HOME/lock"
touch "$work/mark"
rc=0; book locked > /dev/null 2> "$work/err.txt" || rc=$?
[ "$rc" = 75 ] || fail "an ingest while the lock exists exited $rc, not 75"
grep -qF "$EPISTEME_HOME/lock exists: another ingest is running; if none is, remove it by hand" "$work/err.txt" \
  || fail "no lock refusal: $(cat "$work/err.txt")"
[ -d "$EPISTEME_HOME/lock" ] || fail "a refused ingest removed the lock"
[ -z "$(find "$EPISTEME_HOME" -type f -newer "$work/mark")" ] || fail "a refused ingest wrote a file"
rmdir "$EPISTEME_HOME/lock"

# a lock that can't be made and is not there is no other ingest's: the reason
# is said, and it is no run to try again
chmod 500 "$EPISTEME_HOME"
if [ ! -w "$EPISTEME_HOME" ]; then
  rc=0; book locked > /dev/null 2> "$work/err.txt" || rc=$?
  [ "$rc" = 1 ] || fail "an ingest that can't make its lock exited $rc, not 1: $(cat "$work/err.txt")"
  grep -q "^episteme: mkdir: .*$EPISTEME_HOME/lock.*: Permission denied$" "$work/err.txt" || fail "a lock that can't be made: $(cat "$work/err.txt")"
fi
chmod 700 "$EPISTEME_HOME"

# config refusals: a field missing, by name
mv "$EPISTEME_HOME/config.json" "$work/config.json"
sed 's/, "budget_tokens": 60000//' "$work/config.json" > "$EPISTEME_HOME/config.json"
if "$bin" sources 2> "$work/err.txt"; then fail "a config without budget_tokens was read"; fi
grep -q 'budget_tokens' "$work/err.txt" || fail "the refusal does not name the field: $(cat "$work/err.txt")"
mv "$work/config.json" "$EPISTEME_HOME/config.json"

# ask without readers: a refused filter exits 2 with the refusal, a filter
# that hits no shard asks no reader, and a pool with no healthy instance
# exits 2 naming each skipped URL
rc=0; "$bin" ask "q" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] || fail "ask with no filter exited $rc, not 2"
grep -q 'a filter is required' "$work/err.txt" || fail "no refusal: $(cat "$work/err.txt")"
printf '{"shard_tokens": 100, "chars_per_token": 8000, "pool": [["http://127.0.0.1:9", 2]], "budget_tokens": 60000, "refuse": [["notes:all/", "name one notebook"]]}\n' \
  > "$EPISTEME_HOME/config.json"
rc=0; "$bin" ask --filter notes: --filter notes:all/ "q" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] || fail "ask over a refused prefix exited $rc, not 2"
grep -q 'name one notebook' "$work/err.txt" || fail "no configured refusal: $(cat "$work/err.txt")"
"$bin" ask --filter book:none/ "q" > "$work/out.txt" || fail "ask over no shard failed"
grep -q '^shards: 0 read, 0 failed$' "$work/out.txt" || fail "no footer for no shard: $(cat "$work/out.txt")"
# a part of the filter that selects no source is said, and one that selects
# one is not, though a since leaves none of its shards
missed() { grep '^no source matches ' "$work/out.txt" || true; }
[ "$(missed)" = 'no source matches book:none/; run "episteme sources" to list them' ] || fail "a filter with no source: $(cat "$work/out.txt")"
"$bin" ask --filter "book:tiny/, book:tiny" --filter book:none/ --since 2999-01-01 "q" > "$work/out.txt" || fail "ask over two sources that are none failed"
[ "$(missed)" = 'no source matches book:tiny, book:none/; run "episteme sources" to list them' ] || fail "two sources that are none: $(cat "$work/out.txt")"
# --since: a malformed value exits 2 with its refusal; a since after every
# record reads no shard and asks no reader
rc=0; "$bin" ask --filter book:tiny/ --since 2026-1-24 "q" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] || fail "ask with a malformed --since exited $rc, not 2"
grep -q '^episteme: --since takes YYYY-MM-DD or YYYY-MM-DDTHH:MM:SS.mmmZ, not 2026-1-24$' "$work/err.txt" \
  || fail "no --since refusal: $(cat "$work/err.txt")"
"$bin" ask --filter book:tiny/ --since 2999-01-01 "q" > "$work/out.txt" || fail "ask since after every record failed"
grep -q '^shards: 0 read, 0 failed$' "$work/out.txt" || fail "a since after every record read: $(cat "$work/out.txt")"
[ -z "$(missed)" ] || fail "a source the filter selects is said to be none: $(cat "$work/out.txt")"
"$bin" ask --filter book:tiny/ --since 2999-01-01 --author "noah, agent" "q" > "$work/out.txt" || fail "ask with --author failed"
grep -q '^shards: 0 read, 0 failed$' "$work/out.txt" || fail "ask with --author over no shard read: $(cat "$work/out.txt")"
# eval without readers: a question whose filter hits no shard scores 0 of
# 1 and writes its report; a line that is no question exits 1; a label
# with / and a refused filter exit 2
printf '{"id":"q1","question":"q","filter":["book:none/"],"gold":[{"source":"book:none/x","start":0,"end":5}],"answer":"a"}\n' \
  > "$work/q.jsonl"
"$bin" eval "$work/q.jsonl" --label smoke > "$work/out.txt" 2> "$work/err.txt" || fail "eval over no shard failed: $(cat "$work/err.txt")"
grep -q '^| smoke | 1 | 0.0% | 0 | 1 | 0 |' "$work/out.txt" || fail "eval printed: $(cat "$work/out.txt")"
grep -q '"recalled":0,"gold":1' "$EPISTEME_HOME"/runs/eval-smoke-*/report.json || fail "no eval report"
echo 'not json' > "$work/bad.jsonl"
rc=0; "$bin" eval "$work/bad.jsonl" --label bad > /dev/null 2>&1 || rc=$?
[ "$rc" = 1 ] || fail "eval of a line that is no question exited $rc, not 1"
rc=0; "$bin" eval "$work/q.jsonl" --label a/b > /dev/null 2>&1 || rc=$?
[ "$rc" = 2 ] || fail "eval with a label holding / exited $rc, not 2"
printf '{"id":"c1","question":"q","filter":["notes:all/"],"gold":[]}\n' > "$work/wide.jsonl"
rc=0; "$bin" eval "$work/wide.jsonl" --label wide 2> "$work/err.txt" > /dev/null || rc=$?
[ "$rc" = 2 ] || fail "eval over a refused prefix exited $rc, not 2"
grep -q '^episteme: c1: name one notebook' "$work/err.txt" || fail "no eval refusal: $(cat "$work/err.txt")"
rc=0; "$bin" ask --filter book:tiny/ "q" > "$work/out.txt" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] || fail "ask with no healthy reader exited $rc, not 2"
grep -q '^skipping http://127.0.0.1:9: ' "$work/err.txt" || fail "the dead reader is not named: $(cat "$work/err.txt")"
# telemetry: that question's line is the last, refused with exit 2 and no
# reads, naming the source the filter hit and the shards it would have read;
# the eval's line says it came from eval
tele=$EPISTEME_HOME/telemetry.jsonl
line=$(tail -n 1 "$tele")
for want in '"via":"ask","question":"q","filter":["book:tiny/"],"since":null,"authors":[],' '"code":2,"refused":"' \
  '"sources":[{"source":"book:tiny/tiny-book","shards":' '"shards":[{"source":"book:tiny/tiny-book","n":1,"chars":' \
  '"ok":false,"ms":0,"labels":0,"out_paras":0,"out_chars":0}' '"excerpts":0,"out_chars":0,"returned":[]}'; do
  case $line in *"$want"*) ;; *) fail "the telemetry line lacks $want: $line" ;; esac
done
grep -qF '"via":"eval","question":"q","filter":["book:none/"],' "$tele" || fail "no eval telemetry line"
# a line that a power loss cut short stays by itself: the next question's is
# whole on the line after it, and the one after that leaves no line empty
for left in '{"ts":"2026-01-0' '\0\0\0'; do
  : > "$tele"; for i in 1 2; do "$bin" ask --filter book:tiny/ "q" > /dev/null 2>&1 || true; done
  [ "$(wc -l < "$tele")" = 2 ] || fail "two questions left $(wc -l < "$tele") lines in an empty telemetry file"
  printf "$left" >> "$tele"
  for i in 1 2; do "$bin" ask --filter book:tiny/ "q" > /dev/null 2>&1 || true; done
  [ "$(wc -l < "$tele")" = 5 ] && [ "$(grep -ac '^{"ts":"[-0-9T:.]*Z","via":"ask","question":"q".*]}$' "$tele")" = 4 ] \
    || fail "questions asked after a cut line are not on lines of their own"
done
rc=0; "$bin" ask --filter book:tiny/ --since 2000-01-01T00:00:00.000Z "q" > "$work/out.txt" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] || fail "ask since before every record exited $rc, not 2: no shard reached the dead pool"
config 100

# records given as JSON lines: a first run, a run with nothing new, a new
# record, a changed and a removed one with --complete (show gives only the
# new version and exits 1 for the removed one, the shards hold neither old
# text), another source left alone, a refused line, standard input, and the
# lock's exit code
rec() { printf '{"id":"%s","ts":"%s","source":"%s","author":"a","text":"%s"}\n' "$@"; }
{ rec 'note:x@one' 2000-01-01T00:00:00.001Z note:x 'The lamp is lit.\n\nThe door is shut.'
  rec 'note:x@two' 2000-01-01T00:00:00.002Z note:x 'A crow on the sill.'
  printf '{"id":"note:y@k","ts":"1999-01-01T00:00:00.000Z","source":"note:y","paras":[[1,5,9,"abcd"]],"ptr":"file:%s:1"}\n' "$work/ptr.txt"
} > "$work/in1.jsonl"
echo 'pointed line' > "$work/ptr.txt"
"$bin" ingest records "$work/in1.jsonl" > "$work/recs.txt"
grep -q '^note:x: 2 records$' "$work/recs.txt" || fail "the first records run gave: $(cat "$work/recs.txt")"
grep -q '^note:y: 1 records$' "$work/recs.txt" || fail "the first records run gave: $(cat "$work/recs.txt")"
xdir=$shards/note:x
[ -f "$xdir/tail.json" ] || fail "no shards of note:x"
"$bin" show 'note:x@one#2' > "$work/out.txt" || fail "show of a given record's paragraph failed"
grep -q '^#2: The door is shut.$' "$work/out.txt" || fail "show printed: $(cat "$work/out.txt")"
[ "$(head -n 2 "$work/out.txt" | cut -d' ' -f1-2 | tr '\n' ' ')" = "## note:x ### note:x@one " ] || fail "show does not open with the source and the record: $(cat "$work/out.txt")"
"$bin" show 'note:y@k' > "$work/out.txt" || fail "show of a record with paras failed"
grep -q '^#1: abcd$' "$work/out.txt" || fail "show of paras: $(cat "$work/out.txt")"
grep -q '^pointed line$' "$work/out.txt" || fail "show did not resolve the pointer: $(cat "$work/out.txt")"
# a file of a hundred megabytes is not read into memory for one line of it
{ yes "$(printf 'x%.0s' $(seq 99))" | head -n 999999; printf 'pointed line\nlast line'; } > "$work/ptr.txt" || true
for at in 1 1000000 1000001 1000002; do
  printf '{"id":"note:p@%s","ts":"1999-01-01T00:00:00.000Z","source":"note:p","text":"p","ptr":"file:%s:%s"}\n' "$at" "$work/ptr.txt" "$at"
done > "$work/p.jsonl"
"$bin" ingest records "$work/p.jsonl" > /dev/null
for at in 1 1000000 1000001 1000002; do
  "$bin" show "note:p@$at" > "$work/out.txt" || fail "show of line $at of a long file exited $?"
  tail -n +4 "$work/out.txt"
done > "$work/lines.txt"
[ "$(cut -c1-12 "$work/lines.txt" | tr '\n' ,)" = 'xxxxxxxxxxxx,pointed line,last line,,' ] || fail "lines of a long file: $(cut -c1-80 "$work/lines.txt")"
echo 'pointed line' > "$work/ptr.txt"
n=$(batches)
"$bin" ingest records - < "$work/in1.jsonl" > "$work/recs.txt"
[ "$(grep -c ': 0 records$' "$work/recs.txt")" = 2 ] || fail "the same records again gave: $(cat "$work/recs.txt")"
[ "$(batches)" = "$n" ] || fail "the same records again appended a batch"
{ rec 'note:x@one' 2000-01-01T00:00:00.001Z note:x 'The lamp is out.'
  rec 'note:x@three' 2000-01-01T00:00:00.003Z note:x 'The crow flies.'
} > "$work/in2.jsonl"
"$bin" ingest records --complete "$work/in2.jsonl" > "$work/recs.txt"
grep -q '^note:x: 4 records$' "$work/recs.txt" || fail "a change, a new record and a removal gave: $(cat "$work/recs.txt")"
"$bin" show 'note:x@one' > "$work/out.txt" || fail "show of a changed record failed"
grep -q '^#1: The lamp is out.$' "$work/out.txt" || fail "show of a changed record: $(cat "$work/out.txt")"
grep -q 'lamp is lit' "$work/out.txt" && fail "show of a changed record printed the old text"
rc=0; "$bin" show 'note:x@one#2' > /dev/null 2>&1 || rc=$?
[ "$rc" = 1 ] || fail "show of a paragraph the change dropped exited $rc, not 1"
rc=0; "$bin" show 'note:x@two' > /dev/null 2>&1 || rc=$?
[ "$rc" = 1 ] || fail "show of a removed record exited $rc, not 1"
grep -rq 'lamp is lit\|crow on the sill\|(removed)' "$xdir" && fail "the shards hold an old or removed record"
grep -q 'The crow flies' "$xdir"/*.json || fail "the shards lost the new record"
"$bin" show 'note:y@k' > /dev/null || fail "a complete run over note:x removed note:y"
[ -e "$EPISTEME_HOME/repack/8000/note:x" ] && fail "a repack left its swap directory"
[ -e "$EPISTEME_HOME/repack/8000/note:x.old" ] && fail "a repack left the old shards"
# a record changed again keeps its place, ahead of the record that follows it
rec 'note:x@one' 2000-01-01T00:00:00.001Z note:x 'The lamp is dim.' > "$work/in3.jsonl"
"$bin" ingest records "$work/in3.jsonl" > "$work/recs.txt"
grep -q '^note:x: 2 records$' "$work/recs.txt" || fail "a change alone gave: $(cat "$work/recs.txt")"
cat "$xdir"/*.json | tr -d '\n' | grep -q 'lamp is dim.*crow flies' || fail "a changed record left its place"
fresh 8000 "records"
# a source packed again is swapped whole: cut short with its new shards beside
# it, or, where the two are not exchanged in one step, with the old ones
# beside it and none in its place, the next ingest gives those of after
rm -rf "$work/before" "$work/after"
cp -r "$shards" "$work/before"
rec 'note:x@one' 2000-01-01T00:00:00.001Z note:x 'The lamp is dim and low.' > "$work/in4.jsonl"
"$bin" ingest records "$work/in4.jsonl" > /dev/null
cp -r "$shards" "$work/after"
swap=$EPISTEME_HOME/repack/8000
for at in note:x note:x.old; do
  rm -rf "$shards"; cp -r "$work/before" "$shards"
  mkdir -p "$swap"; cp -r "$work/after/note:x" "$swap/note:x"
  [ "$at" = note:x ] || mv "$shards/note:x" "$swap/$at"
  "$bin" sources > /dev/null 2> "$work/err.txt" || fail "sources beside a swap: $(cat "$work/err.txt")"
  "$bin" ingest 2> "$work/err.txt" || fail "the ingest after a swap cut short: $(cat "$work/err.txt")"
  diff -r "$work/after" "$shards" > /dev/null || fail "the shards after a swap cut short differ"
  [ ! -e "$swap" ] || fail "a swap cut short left $(ls -A "$swap")"
done
# a source that grows, its open shard freezing: cut short anywhere
many() { for i in $(seq "$1" "$2"); do rec "note:z@$i" "2000-01-01T00:00:0$i.000Z" note:z "$i $(printf 'tide %.0s' $(seq 600))"; done; }
many 1 4 > "$work/z1.jsonl"; many 5 9 > "$work/z2.jsonl"
"$bin" ingest records "$work/z1.jsonl" > /dev/null
rm -rf "$work/before" "$work/after"
cp -r "$shards" "$work/before"
"$bin" ingest records "$work/z2.jsonl" > /dev/null
cp -r "$shards" "$work/after"
[ "$(ls "$shards/note:z" | wc -l)" -ge 5 ] || fail "note:z does not freeze two shards: $(ls "$shards/note:z")"
cut_short "a source that grows" note:z note:z@9
fresh 8000 "a source that grows"
# and one that was packed again before it grew, which its sizes file goes on
# naming, the batch cut short or not
rec note:z@1 2000-01-01T00:00:01.000Z note:z 'The tide is out.' > "$work/z3.jsonl"
rec note:z@10 2000-01-01T00:00:10.000Z note:z 'The tide is in.' > "$work/z4.jsonl"
"$bin" ingest records "$work/z3.jsonl" > /dev/null
swapped=$(grep -o '"swap":[1-9][0-9]*' "$shards/note:z/sizes") || fail "note:z was not packed again: $(cat "$shards/note:z/sizes")"
rm -rf "$work/before" "$work/after"
cp -r "$shards" "$work/before"
"$bin" ingest records "$work/z4.jsonl" > /dev/null
grep -q "$swapped[,}]" "$shards/note:z/sizes" || fail "a batch after $swapped gave: $(cat "$shards/note:z/sizes")"
cp -r "$shards" "$work/after"
cut_short "a source packed again that grows" note:z note:z@10
fresh 8000 "a source packed again that grows"
# a source packed again has the files of the shards that are as they were, and
# saves the others and its tail
inodes() { (cd "$shards/note:z" && stat -c '%n %i %y' [0-9]*.json); }
rec note:z@10 2000-01-01T00:00:10.000Z note:z 'The tide is up.' > "$work/z5.jsonl"
rm -rf "$work/before" "$work/after"
cp -a "$shards" "$work/before"
inodes > "$work/was"
[ "$(wc -l < "$work/was")" -ge 3 ] || fail "note:z has not three frozen shards: $(cat "$work/was")"
"$bin" ingest records "$work/z5.jsonl" > /dev/null
cp -a "$shards" "$work/after"
inodes | cmp -s - "$work/was" || fail "a change in the tail wrote frozen shards again: $(cat "$work/was") then $(inodes)"
rec note:z@5 2000-01-01T00:00:05.000Z note:z "5 $(printf 'wave %.0s' $(seq 600))" > "$work/z6.jsonl"
"$bin" ingest records "$work/z6.jsonl" > /dev/null
inodes > "$work/now"
kept=$(comm -12 "$work/was" "$work/now" | wc -l)
[ "$kept" = "$(($(wc -l < "$work/was") - 1))" ] || fail "a change in one shard kept $kept files: $(cat "$work/was") then $(cat "$work/now")"
fresh 8000 "a source that keeps files"
# and it gives the same killed once the files are linked, before the new
# directory is in its place, or where no link can be made, or not every one
real=$(command -v ln) || fail "no ln"
mkdir -p "$work/bin"
last() { echo "$log/$(ls "$log" | tail -n 1)"; }
rm "$(last)"
for how in killed none some; do
  rm -rf "$shards" "$work/bin"/*; cp -a "$work/before" "$shards"
  rm "$(last)" # the batch of z5, from the run before
  case $how in
    killed) printf '#!/bin/sh\ncase $1 in --exchange) kill -9 $PPID ;; esac\nexit 1\n' > "$work/bin/mv" ;;
    none) printf '#!/bin/sh\nexit 1\n' > "$work/bin/ln" ;;
    some) printf '#!/bin/sh\n%s "$1" "$2" "$3" "$4"\nexit 1\n' "$real" > "$work/bin/ln" ;;
  esac
  chmod +x "$work/bin"/*
  rc=0; PATH=$work/bin:$PATH "$bin" ingest records "$work/z5.jsonl" > /dev/null 2> "$work/err.txt" || rc=$?
  if [ "$how" = killed ]; then
    [ "$rc" = 137 ] || fail "an ingest killed before the exchange exited $rc: $(cat "$work/err.txt")"
    [ "$(stat -c %h "$shards/note:z/00000001.json")" = 2 ] || fail "the ingest was not killed with files linked"
    diff -r "$work/before" "$shards" > /dev/null || fail "an ingest killed before the exchange changed the shards"
    rmdir "$EPISTEME_HOME/lock"
    "$bin" ingest 2> "$work/err.txt" || fail "the ingest after one killed: $(cat "$work/err.txt")"
  else
    [ "$rc" = 0 ] || fail "an ingest without links ($how) exited $rc: $(cat "$work/err.txt")"
  fi
  diff -r "$work/after" "$shards" > /dev/null || fail "the shards differ from those linked: $how"
  [ "$(stat -c %h "$shards/note:z/00000001.json")" = 1 ] || fail "a file of the shards is linked elsewhere: $how"
done
fresh 8000 "a source packed again without links"
n=$(batches)
{ rec 'note:x@four' 2000-01-01T00:00:00.004Z note:x 'Fine.'; echo '{"id":"note:x@bad","source":"note:x","text":"no ts"}'; } > "$work/bad.jsonl"
rc=0; "$bin" ingest records "$work/bad.jsonl" > /dev/null 2> "$work/err.txt" || rc=$?
[ "$rc" = 1 ] || fail "records with a bad line exited $rc, not 1"
grep -q 'line 2 is no record' "$work/err.txt" || fail "the bad line is not named: $(cat "$work/err.txt")"
[ "$(batches)" = "$n" ] || fail "records with a bad line appended a batch"
# so is a record whose source cannot name a directory: 256 bytes with / as
# three, or a NUL; one of 255 is taken
long=$(printf 'n/%.0s' $(seq 63))
for src in "${long}abcd" "$(printf 'é%.0s' $(seq 128))" 'note\u0000x'; do
  { rec 'note:x@four' 2000-01-01T00:00:00.004Z note:x 'Fine.'; rec long@1 2000-01-01T00:00:00.004Z "$src" 'Nowhere.'; } > "$work/bad.jsonl"
  rc=0; "$bin" ingest records "$work/bad.jsonl" > /dev/null 2> "$work/err.txt" || rc=$?
  [ "$rc" = 1 ] && grep -q 'line 2 is no record' "$work/err.txt" || fail "a source that cannot be a directory: exit $rc, $(cat "$work/err.txt")"
  [ "$(batches)" = "$n" ] || fail "a source that cannot be a directory appended a batch"
done
rec long@1 2000-01-01T00:00:00.004Z "${long}abc" 'Just in.' > "$work/long.jsonl"
"$bin" ingest records "$work/long.jsonl" > /dev/null || fail "a source of 255 bytes is not taken"
# a log that holds such a record, as an earlier version left it, is packed
# without it and stops nothing after it
sed "s|${long}abc|${long}abcd|; s/long@1/long@2/" "$log/$(ls "$log" | tail -n 1)" > "$work/batch"
cp "$work/batch" "$log/$(printf '%08d' $((n + 2))).jsonl"
rec long@3 2000-01-01T00:00:00.005Z "${long}abc" 'After it.' > "$work/long.jsonl"
"$bin" ingest records "$work/long.jsonl" > /dev/null 2> "$work/err.txt" || fail "an ingest after a source that cannot be a directory: $(cat "$work/err.txt")"
grep -q '^episteme: skipped long@2: ' "$work/err.txt" || fail "the record passed over is not named: $(cat "$work/err.txt")"
"$bin" sources > "$work/out.txt" 2>&1
grep -q "^${long}abc " "$work/out.txt" && ! grep -q "abcd\|not packed" "$work/out.txt" || fail "sources after it: $(cat "$work/out.txt")"
[ "$("$bin" show long@3 | tail -n 1)" = '#1: After it.' ] || fail "the record after it is not packed"
fresh 8000 "a source that cannot be a directory"
# and one whose time is 24 characters to a Z, but no time: it would sort
# before or after every other, and --since keep or drop it wrongly
for ts in '29/12/2026 07:01:02.123Z' '2026-12-29 07:01:02.123Z' '2026-12-29T7:01:02.1234Z'; do
  n=$(batches); rec 'note:x@four' "$ts" note:x 'Fine.' > "$work/bad.jsonl"
  rc=0; "$bin" ingest records "$work/bad.jsonl" > /dev/null 2> "$work/err.txt" || rc=$?
  [ "$rc" = 1 ] && grep -q 'line 1 is no record' "$work/err.txt" || fail "the time $ts: exit $rc, $(cat "$work/err.txt")"
  [ "$(batches)" = "$n" ] || fail "the time $ts appended a batch"
done
# show reads the line of the log for an id that names its source too, and not
# a shard; without the notes it reads the shards of that source, and not the log
shown_low() {
  "$bin" show 'note:x@one' > "$work/out.txt" || fail "show $1 failed"
  grep -q '^#1: The lamp is dim and low.$' "$work/out.txt" || fail "show $1: $(cat "$work/out.txt")"
}
low=$(ls -d "$EPISTEME_HOME"/shards/*/note:x)
chmod 000 "$low"
shown_low "by the notes"
chmod 755 "$low"
mv "$EPISTEME_HOME/ids" "$work/ids.away"; chmod 000 "$log"/*.jsonl
shown_low "without the notes"
"$bin" show 'note:x@one#2' > /dev/null 2>&1 && fail "a paragraph that is none without the notes"
chmod 644 "$log"/*.jsonl; mv "$work/ids.away" "$EPISTEME_HOME/ids"

# an id that is none is refused, and no shard is read for it
rc=0; "$bin" show '' > "$work/out.txt" 2>&1 || rc=$?
[ "$rc" = 1 ] && [ "$(cat "$work/out.txt")" = "episteme: show needs an id" ] || fail "show '': exit $rc, $(cat "$work/out.txt")"

mkdir "$EPISTEME_HOME/lock"
rc=0; "$bin" ingest records "$work/in2.jsonl" > /dev/null 2>&1 || rc=$?
[ "$rc" = 75 ] || fail "a records ingest while the lock exists exited $rc, not 75"
rmdir "$EPISTEME_HOME/lock"

# records on a pipe are the text their bytes spell, wherever it is cut: the
# input is read 65,536 bytes at a time, and each character of two, three and
# four bytes lies across such a cut in every way it can
n=0
: > "$work/cuts.jsonl"
: > "$work/want.txt"
for char in '\xc3\xa9' '\xe2\x82\xac' '\xf0\x9f\x98\x80'; do
  for before in $(seq $((${#char} / 4 - 1))); do
    n=$((n + 1))
    head='{"id":"cut:x@'$n'","ts":"2026-01-01T00:00:00.000Z","source":"cut:x","ptr":"'
    mid='","text":"It says '
    at=$(($(wc -c < "$work/cuts.jsonl") + ${#head} + ${#mid} + before))  # where the cut would be with no padding
    { printf '%s' "$head"; head -c $(((65536 - at % 65536) % 65536)) /dev/zero | tr '\0' p; printf '%s' "$mid"
      printf "$char"; printf ' here."}\n'; } >> "$work/cuts.jsonl"
    { printf '#1: It says '; printf "$char"; printf ' here.\n'; } >> "$work/want.txt"
  done
done
cat "$work/cuts.jsonl" | "$bin" ingest records - > "$work/recs.txt" || fail "ingest of a pipe"
[ "$(cat "$work/recs.txt")" = "cut:x: 6 records" ] || fail "ingest of a pipe with a character at each cut: $(cat "$work/recs.txt")"
for n in 1 2 3 4 5 6; do "$bin" show "cut:x@$n"; done | grep -a '^#1: ' > "$work/out.txt"
cmp -s "$work/out.txt" "$work/want.txt" || fail "a character lying across two reads: $(cat "$work/out.txt")"
"$bin" ingest records --complete "$work/cuts.jsonl" > "$work/recs.txt"
[ "$(cat "$work/recs.txt")" = "cut:x: 0 records" ] || fail "a pipe's records are not the file's: $(cat "$work/recs.txt")"

# ids that name no source: each gives the record of the last batch that has
# it, and none when that is a removal, read at the place an ingest noted
export EPISTEME_HOME=$work/ids
log=$EPISTEME_HOME/log
ids=$EPISTEME_HOME/ids
mkdir -p "$EPISTEME_HOME"
config 100
say() { rec "$1" 2026-01-01T00:00:00.000Z "$2" "$3"; }
shown() { for id in "$@"; do "$bin" show "$id" 2>&1 || echo "exit $?"; done; }
none() { echo "episteme: no record $1"; echo "exit 1"; }
[ "$(shown m1)" = "$(none m1)" ] || fail "an id of an empty store: $(shown m1)"
{ say m1 chat:a 'The first.'; say m2 chat:a 'The second.'; say 'm\"3\u00e9' chat:a 'Caf\u00e9 \ud83d\ude00.'
  say m4 chat:a 'The fourth.'; say m5 chat:a 'The fifth.'; say none:such@6 chat:a 'The sixth.'
  say m7 chat:a "$(printf 'tide%.0s' $(seq 40000))"; say m8 chat:a 'The eighth, d\u00f9sk \ud83d\ude00.'; } > "$work/m1.jsonl"
{ grep -v '"m[4]"' "$work/m1.jsonl" | sed 's/The second/The changed/'; } > "$work/m2.jsonl"
say m5 chat:b 'The fifth moved.' > "$work/m3.jsonl"
"$bin" ingest records "$work/m1.jsonl" > /dev/null
grep -q '^#1: The fourth.$' <<< "$(shown m4)" || fail "a record of an id that names no source: $(shown m4)"
"$bin" ingest records --complete "$work/m2.jsonl" > /dev/null
cp -r "$ids" "$work/ids.before"
"$bin" ingest records "$work/m3.jsonl" > /dev/null
said() {
  local got
  got=$(shown m1 m2 'm"3é' m5 none:such@6 m8 | grep -a '^#1: ' | tr '\n' ' ')
  [ "$got" = '#1: The first. #1: The changed. #1: Café 😀. #1: The fifth moved. #1: The sixth. #1: The eighth, dùsk 😀. ' ] || fail "$1: $got"
  [ "$(shown m5 | head -n 1)" = '## chat:b' ] || fail "$1: a record that moved: $(shown m5)"
  [ "$(shown m7 | wc -c)" -gt 160000 ] || fail "$1: a long record: $(shown m7 | head -c 200)"
  [ "$(shown m4 m)" = "$(none m4; none m)" ] || fail "$1: a removed record and none: $(shown m4 m)"
}
said "ids that name no source"
# no batch without the id is read
chmod 000 "$log/00000002.jsonl" "$log/00000003.jsonl"
[ "$(shown m4x m)" = "$(none m4x; none m)" ] || fail "an id that is nowhere: $(shown m4x m)"
chmod 644 "$log/00000002.jsonl" "$log/00000003.jsonl"; chmod 000 "$log/00000001.jsonl"
[ "$(shown m2 m5 | grep -c '^#1: ')" = 2 ] || fail "ids of later batches: $(shown m2 m5)"
chmod 644 "$log/00000001.jsonl"
# and of the batch that has it one line, not a later one that says it is it
cp "$log/00000001.jsonl" "$work/batch"
sed -i 's/^{"id":"m8"/{"id":"m1"/' "$log/00000001.jsonl"
grep -q '^#1: The first.$' <<< "$(shown m1)" || fail "more than the line of an id was read: $(shown m1)"
sed 's/^{"id":"m8"/{"id":"m7"/' "$work/batch" > "$log/00000001.jsonl"
[ "$(shown m7 | wc -c)" -gt 160000 ] || fail "more than the long line of an id was read: $(shown m7 | head -c 200)"
cp "$work/batch" "$log/00000001.jsonl"
# an ingest cut short before its batch was noted, and before anything was
cp -r "$ids" "$work/ids.after"
rm -rf "$ids"; cp -r "$work/ids.before" "$ids"
said "a batch not noted yet"
rm -rf "$ids"
said "no batch noted"
"$bin" ingest 2> "$work/err.txt"
[ "$(cat "$work/err.txt")" = "episteme: noting the ids of log batches 1 to 3" ] || fail "an ingest that notes the log said: $(cat "$work/err.txt")"
diff -r "$work/ids.after" "$ids" || fail "the notes of an ingest cut short differ"
said "batches noted by the next ingest"
# and one killed while it packs a source again: show finds what its batch
# holds, and the next ingest notes it as one that was not killed does
for how in whole killed; do cp -r "$EPISTEME_HOME" "$work/$how"; done
say m2 chat:a 'The changed again.' > "$work/m6.jsonl"
EPISTEME_HOME=$work/whole "$bin" ingest records "$work/m6.jsonl" > /dev/null
rm -f "$work/bin"/*
printf '#!/bin/sh\ncase $1 in --exchange) kill -9 $PPID ;; esac\nexit 1\n' > "$work/bin/mv"
chmod +x "$work/bin/mv"
rc=0; EPISTEME_HOME=$work/killed PATH=$work/bin:$PATH "$bin" ingest records "$work/m6.jsonl" > /dev/null 2>&1 || rc=$?
[ "$rc" = 137 ] || fail "an ingest of a changed record killed before the exchange exited $rc"
again() { [ "$(EPISTEME_HOME=$work/killed shown m2 | tail -n 1)" = '#1: The changed again.' ] || fail "a record of $1: $(EPISTEME_HOME=$work/killed shown m2)"; }
again "an ingest killed as it packs a source again"
rmdir "$work/killed/lock"
EPISTEME_HOME=$work/killed "$bin" ingest 2> /dev/null
again "the ingest after one killed"
diff -r "$work/whole/ids" "$work/killed/ids" || fail "the notes after an ingest killed as it packs a source again"
# many notes go on the shelves; a shelf that is lost or cut short is not
# taken at its word, and a reshard writes them all again as well
seq 8100 | awk '{printf "{\"id\":\"n%d\",\"ts\":\"2026-01-01T00:00:00.000Z\",\"source\":\"chat:c\",\"text\":\"Note %d.\"}\n", $1, $1}' > "$work/n.jsonl"
"$bin" ingest records "$work/n.jsonl" > /dev/null
[ "$(ls "$ids" | wc -l)" = 65 ] && [ "$(wc -l < "$ids/noted")" = 2 ] || fail "8,100 records gave the notes $(ls "$ids")"
said "notes on shelves"
# an ingest cut short once the shelves were written and before that was said
cp "$ids/noted" "$work/noted"; cp "$work/ids.after/noted" "$ids/noted"; cp -r "$ids" "$work/ids.cut"
said "shelves nothing says are written"
"$bin" ingest 2> /dev/null
diff -r "$work/ids.cut" "$ids" -x noted && cmp "$work/noted" "$ids/noted" || fail "the notes after shelves nothing says are written"
say m8 chat:b 'The eighth, d\u00f9sk \ud83d\ude00.' > "$work/m4.jsonl"
"$bin" ingest records "$work/m4.jsonl" > /dev/null
[ "$(wc -l < "$ids/noted")" = 3 ] || fail "a batch after the shelves were written: $(cat "$ids/noted")"
[ "$(shown n1 n77 n8100 n8101 | grep -v '^###* ')" = "$(printf '#1: Note 1.\n#1: Note 77.\n#1: Note 8100.\n'; none n8101)" ] || fail "records of many: $(shown n1 n77 n8100 n8101)"
said "notes on shelves and on none"
cp -r "$ids" "$work/ids.shelves"
"$bin" ingest 2> "$work/err.txt"
[ ! -s "$work/err.txt" ] && diff -r "$work/ids.shelves" "$ids" || fail "an ingest with no note lost: $(cat "$work/err.txt")"
# until the next ingest finds one shelf or all of them so, and notes the log
# from its first batch on
noted_all() { cat "$1"/* | grep ' .* ' | sort; }
for lost in 'rm' 'truncate -s 0' 'truncate -s -9'; do
  for which in '[0-9]*' 63 0; do
    rm -rf "$ids"; cp -r "$work/ids.shelves" "$ids"
    for shelf in "$ids"/$which; do $lost "$shelf"; done
    said "shelves $which after $lost"
    [ "$(shown n77 n8101 | grep -v '^###* ')" = "$(echo '#1: Note 77.'; none n8101)" ] || fail "records of many after $lost: $(shown n77 n8101)"
    "$bin" ingest 2> "$work/err.txt"
    [ "$(cat "$work/err.txt")" = "$(printf 'episteme: %s\n' 'a file under ids/ is lost or cut short, all of them are written again' "noting the ids of log batches 1 to $(ls "$log" | wc -l)")" ] \
      || fail "an ingest after shelves $which and $lost said: $(cat "$work/err.txt")"
    [ "$(ls "$ids" | wc -l)" = 65 ] && [ "$(noted_all "$ids")" = "$(noted_all "$work/ids.shelves")" ] || fail "the notes an ingest wrote again after shelves $which and $lost"
  done
done
said "shelves written again"
# records are compared with what the notes find of them as with the shards,
# which a run reads when a shelf cannot be read: the same one, a changed one, one
# removed before, one that moved to another source and one in both, and new
# ones, of three sources
rm -rf "$ids"; cp -r "$work/ids.shelves" "$ids"
{ sed -n 77p "$work/n.jsonl"; say n78 chat:c 'Note 78 changed.'; say n8101 chat:c 'Note 8101.'; say m1 chat:a 'The first.'
  say m4 chat:a 'The fourth again.'; say m5 chat:a 'The fifth is back.'; say m9 chat:a 'The ninth.'
  say m5 chat:b 'The fifth moved.'; say m8 chat:b 'The eighth changed.'; } > "$work/m9.jsonl"
for how in notes shards; do cp -r "$EPISTEME_HOME" "$work/by-$how"; done
sed -i '1i none' "$work/by-shards/ids"/[0-9]*
for how in notes shards; do
  for run in 1 2; do EPISTEME_HOME=$work/by-$how "$bin" ingest records "$work/m9.jsonl"; done > "$work/by-$how.txt"
done
printf 'chat:c: 3 records\nchat:a: 4 records\nchat:b: 2 records\nchat:c: 0 records\nchat:a: 0 records\nchat:b: 0 records\n' > "$work/by.txt"
for how in notes shards; do diff "$work/by.txt" "$work/by-$how.txt" || fail "records compared by the $how"; done
for part in log shards; do diff -r "$work/by-notes/$part" "$work/by-shards/$part" || fail "the $part of records compared by the notes and by the shards"; done
# and none of the shards packed before is read for new records and known ones
full=$(ls -d "$EPISTEME_HOME"/shards/*/chat:c)
[ "$(ls "$full" | grep -c '^[0-9]')" -gt 5 ] || fail "too few shards: $(ls "$full")"
{ sed -n 77p "$work/n.jsonl"; say n8102 chat:c 'Note 8102.'; } > "$work/m10.jsonl"
chmod 000 "$full"/[0-9]*
[ "$("$bin" ingest records "$work/m10.jsonl")" = "chat:c: 1 records" ] || fail "new records beside known ones"
chmod 644 "$full"/[0-9]*
said "records compared by the notes"
cp -r "$ids" "$work/ids.last"
"$bin" ingest --reshard > /dev/null 2>&1
said "notes written again"
[ "$(noted_all "$ids")" = "$(noted_all "$work/ids.last")" ] || fail "a reshard gave other notes"
# an id that the source which had it last gave up is another's still, by the
# notes, a batch not noted yet and none, and for an id that names that source;
# when none holds it there is none
{ say m5 chat:b 'The fifth moved.'; say m2 chat:b 'The second of b.'; say chat:b@n chat:b 'Of b.'; } > "$work/m11.jsonl"
"$bin" ingest records "$work/m11.jsonl" > /dev/null
rm -rf "$work/before"; cp -r "$EPISTEME_HOME/shards" "$work/before"; cp "$ids/noted" "$work/noted.before"
say chat:b@n chat:c 'Of c.' | "$bin" ingest records - > /dev/null
of_b() { [ "$(shown chat:b@n | tail -n 1)" = '#1: Of b.' ] || fail "an id in the source it names and a later one, $1: $(shown chat:b@n)"; }
of_b "by the notes"
cp -r "$ids" "$work/ids.all"; cp -r "$EPISTEME_HOME/shards" "$work/packed"
rm -rf "$ids"
of_b "without the notes"
rm -rf "$EPISTEME_HOME/shards"; cp -r "$work/before" "$EPISTEME_HOME/shards"
of_b "without the notes, a batch waiting"
# of which no more than its lines with the id are parsed: they may be most of
# the log, as while a reshard runs
late=$(ls "$log"/*.jsonl | tail -n 1); cp "$late" "$work/late"; echo 'no record' >> "$late"
of_b "without the notes, a line waiting that is no record"
cp "$work/late" "$late"
cp -r "$work/ids.all" "$ids"
of_b "by the notes, a batch waiting"
cp "$work/noted.before" "$ids/noted"; rm -rf "$EPISTEME_HOME/shards"; cp -r "$work/packed" "$EPISTEME_HOME/shards"
of_b "the notes behind the shards"
"$bin" ingest 2> /dev/null
diff -r "$work/ids.all" "$ids" || fail "the notes after some were behind"
cp -r "$ids" "$work/ids.held"
"$bin" ingest records --complete "$work/m4.jsonl" > "$work/recs.txt"
[ "$(cat "$work/recs.txt")" = "chat:b: 3 records" ] || fail "three records removed gave: $(cat "$work/recs.txt")"
still() {
  [ "$(shown m5 m2 chat:b@n | grep -v '^###')" = "$(printf '## chat:a\n#1: The fifth.\n## chat:a\n#1: The changed.\n## chat:c\n#1: Of c.')" ] \
    || fail "ids another source holds still, $1: $(shown m5 m2 chat:b@n)"
}
still "by the notes"
rm -rf "$ids"; cp -r "$work/ids.held" "$ids"
still "a batch not noted"
rm -rf "$ids"
still "nothing noted"
grep -v '"m5"' "$work/m2.jsonl" | "$bin" ingest records --complete - > /dev/null 2>&1
[ "$(shown m5)" = "$(none m5)" ] || fail "an id that two sources gave up: $(shown m5)"
# an id that ends as a paragraph's name does: the record with the whole id
# wins, and when there is none the paragraph is shown
{ say k5 chat:d 'One.\n\nTwo of k5.\n\nThree.'; say chat:d@k chat:d 'One.\n\nTwo of k.'; } > "$work/d1.jsonl"
{ cat "$work/d1.jsonl"; say 'k5#2' chat:d 'The record k5#2.'; say 'chat:d@k#2' chat:d 'The record k#2.'; say '#3' chat:d 'The record #3.'; } > "$work/d2.jsonl"
"$bin" ingest records "$work/d2.jsonl" > /dev/null
[ "$(shown 'k5#2' 'k5#3' 'k5#2#1' 'k5#2#2' 'chat:d@k#2' 'chat:d@k#1' '#3' '#4' | grep -v '^##')" = "$(
  printf '#1: The record k5#2.\n#3: Three.\n#1: The record k5#2.\nepisteme: no paragraph k5#2#2\nexit 1\n#1: The record k#2.\n#1: One.\n#1: The record #3.\n'
  none '#4')" ] || fail "ids that end in a number: $(shown 'k5#2' 'k5#3' 'k5#2#1' 'k5#2#2' 'chat:d@k#2' 'chat:d@k#1' '#3' '#4')"
"$bin" ingest records --complete "$work/d1.jsonl" > /dev/null
[ "$(shown 'k5#2' 'chat:d@k#2' | grep -v '^##')" = "$(printf '#2: Two of k5.\n#2: Two of k.')" ] || fail "paragraphs once no record has the whole id: $(shown 'k5#2' 'chat:d@k#2')"
# a record that comes again without a removal, as when its note is taken away
# by hand, is in the shards twice; a reshard packs its last version alone,
# where the first was
twice() { EPISTEME_HOME=$work/twice "$bin" "$@" 2> /dev/null; }
texts() { grep -ho '"The [^"]*"' "$work/twice/shards"/*/s/tail.json | tr '\n' ' '; }
mkdir "$work/twice"; cp "$EPISTEME_HOME/config.json" "$work/twice/config.json"
{ say a1 s 'The lamp is lit.'; say a2 s 'The door is shut.'; } | twice ingest records - > /dev/null
sed -i 3d "$work/twice/ids/noted"
{ say a1 s 'The lamp is out.'; say a3 s 'The sill is wet.'; } | twice ingest records - > /dev/null
[ "$(texts)" = '"The lamp is lit." "The door is shut." "The lamp is out." "The sill is wet." ' ] || fail "a record that came again without a removal: $(texts)"
twice ingest --reshard > /dev/null
[ "$(texts)" = '"The lamp is out." "The door is shut." "The sill is wet." ' ] || fail "a reshard of a record that came again: $(texts)"

# a file or directory of the store that is there and can't be read is not
# taken for one that is not there: each command does as before or stops with
# its name, the store left as it was, and the ingest after one that stopped
# gives what it would have
shut=$work/shut; kept=$work/kept
mkdir "$shut"; cp "$EPISTEME_HOME/config.json" "$shut/config.json"
export EPISTEME_HOME=$shut
"$bin" ingest records "$work/n.jsonl" > /dev/null
{ say x1 chat:x 'The lamp.'; say x2 chat:x@y 'The door.'; } | "$bin" ingest records - > /dev/null
cp -r "$shut" "$kept"
{ say x3 chat:x 'The sill.'; say x4 chat:c 'The river.'; } > "$work/new.jsonl"
say x1 chat:x 'The lamp changed.' > "$work/changed.jsonl"
size=$(basename "$shut"/shards/*)
# a command run with $file shut, its mode $1: $rc and what it says, which is
# what it says of the store at $2 or that $file can't be read
shut() {
  local to=$1 whole=$2 want=0 mode; shift 2
  EPISTEME_HOME=$whole "$bin" "$@" > "$work/want.txt" 2> /dev/null || want=$?
  mode=$(stat -c %a "$shut/$file"); chmod "$to" "$shut/$file"
  rc=0; "$bin" "$@" > "$work/out.txt" 2> "$work/err.txt" || rc=$?
  chmod "$mode" "$shut/$file"
  [ "$rc" = "$want" ] && cmp -s "$work/out.txt" "$work/want.txt" && return
  [ "$rc" = 1 ] && grep -q "Permission denied: '[^']*$file" "$work/err.txt" \
    || fail "$* with $file $to: exit $rc, $(cat "$work/out.txt" "$work/err.txt")"
}
for file in config.json "shards/$size" "shards/$size/covered.json" "shards/$size/chat:x" "shards/$size/chat:x/sizes" \
  "shards/$size/chat:x/tail.json" "shards/$size/chat:c/00000001.json" ids ids/noted ids/7; do
  for args in sources 'show x1' 'show chat:x@y' 'show n77'; do
    shut 000 "$kept" $args
    # one that opens and can't be listed
    [ ! -d "$shut/$file" ] || shut 300 "$kept" $args
  done
  diff -r "$kept" "$shut" || fail "a read with $file shut changed the store"
  for input in new changed; do
    cp -r "$kept" "$work/good"
    shut 000 "$work/good" ingest records "$work/$input.jsonl"
    [ "$rc" = 0 ] || "$bin" ingest records "$work/$input.jsonl" > /dev/null 2>&1
    diff -r -x repack "$work/good" "$shut" || fail "the store after an ingest of $input with $file shut"
    rm -rf "$work/good" "$shut"; cp -r "$kept" "$shut"
  done
done

# few files allowed to be open are enough, however many sources there are
EPISTEME_HOME=$work/many
seq 60 | while read -r i; do say "s$i" "note:$i" "Note $i."; done | "$bin" ingest records - > /dev/null 2>&1
"$bin" sources > "$work/want.txt"
[ "$(wc -l < "$work/want.txt")" = 61 ] || fail "sixty sources: $(cat "$work/want.txt")"
(ulimit -n 24; "$bin" sources > "$work/out.txt" 2> "$work/err.txt") || fail "sources with 24 files: $(cat "$work/err.txt")"
cmp "$work/out.txt" "$work/want.txt" || fail "sources with 24 files: $(cat "$work/out.txt")"

echo "smoke: ok"
