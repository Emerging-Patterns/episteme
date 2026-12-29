#!/usr/bin/env bash
# `episteme serve` end to end on the synthetic fixture book: the tool table,
# sources, show (a record, a missing one, and a commit whose patch is too
# large to hold), ask refused without a filter
# or a question, with an argument that does not read and with a malformed
# since, a filter given as a string and
# as an array read alike, and a pool with no healthy instance answered as a
# tool error while the server keeps serving; the process of a call killed,
# held up, or stopped by a store it cannot read, and no other call the worse
# for it; then, with a reader that ranks
# the run (tests/fixtures/ranker.py), the best ranked printed and all of it
# kept in run files, by `ask` and by the tool, a paragraph that holds the
# question passed over, a reader that tells the run's reads in its answer
# to the notice asked for none and printed as one asked for each, a run's
# depth said by the flag, the tool's argument or the settings, a reader that
# cannot rank the run asked once more and then the question refused with its
# reason, one that ranks no run and names more than fits said to have
# printed nothing, and a since and authors that take nothing of the budget
# for what they leave out, whether the reader knows the since or not.
# EPISTEME names the binary (default bin/episteme); python3 is the MCP client and the ranking reader.
set -euo pipefail

here=$(cd "$(dirname "$0")" && pwd)
bin=${EPISTEME:-$here/../bin/episteme}
work=$(mktemp -d)
pid=
rpid=
tpid=
trap '[ -n "$pid" ] && kill "$pid" 2>/dev/null; [ -n "$rpid" ] && kill "$rpid" 2>/dev/null; [ -n "$tpid" ] && kill "$tpid" 2>/dev/null; rm -rf "$work"' EXIT

export EPISTEME_HOME=$work/home
mkdir -p "$EPISTEME_HOME"

fail() { echo "serve: FAIL: $*" >&2; exit 1; }

# a pool whose one instance is never up
printf '{"shard_tokens": 100, "chars_per_token": 8000, "pool": [["http://127.0.0.1:1", 2]], "budget_tokens": 60000}\n' \
  > "$EPISTEME_HOME/config.json"
"$bin" ingest records "$here/fixtures/records/tiny-book.jsonl" > /dev/null

# commits shown by a git that is none: one with a patch of 5 MB, one at which
# the process that asks for it is killed, and one that waits for a file
mkdir "$work/bin"
cat > "$work/bin/git" <<'EOF'
#!/bin/sh
echo " a.txt | 1 +"
case "$*" in
  *"--patch --end-of-options big") head -c 5000000 /dev/zero | tr '\0' x ;;
  *"--end-of-options killed") kill -9 "$PPID" ;;
  *"--end-of-options held") echo held > "$HELD.now"; while [ ! -e "$HELD" ]; do sleep 0.1; done; echo "+let go" ;;
  *--patch*) echo "+one line" ;;
esac
EOF
chmod +x "$work/bin/git"
export PATH="$work/bin:$PATH" HELD="$work/held"
for at in big small killed held; do
  printf '{"id":"git:repo@%s","ts":"2026-01-01T00:00:00.000Z","source":"git:repo","text":"a commit","ptr":"git:/a/repo@%s"}\n' "$at" "$at"
done > "$work/commits.jsonl"
"$bin" ingest records "$work/commits.jsonl" > /dev/null

# started by its name alone, as a shell finds it in PATH; one put there later
# is not what a call runs
port=${SERVE_PORT:-18131}
ln -s "$bin" "$work/bin/episteme"
episteme serve --port "$port" 2> "$work/serve.err" &
pid=$!

# one JSON-RPC call; prints the reply's result (or error) as JSON
rpc() {
  python3 - "$port" "$1" "$2" <<'EOF'
import json, sys, time, urllib.request
port, method, params = sys.argv[1], sys.argv[2], json.loads(sys.argv[3])
body = json.dumps({"jsonrpc": "2.0", "id": 1, "method": method, "params": params}).encode()
for _ in range(100):
    try:
        req = urllib.request.Request(f"http://127.0.0.1:{port}/mcp", body,
            {"Content-Type": "application/json", "Accept": "application/json, text/event-stream"})
        reply = json.load(urllib.request.urlopen(req, timeout=60))
        break
    except OSError:
        time.sleep(0.1)
else:
    sys.exit("no server")
print(json.dumps(reply.get("result", reply.get("error"))))
EOF
}

# a tool call's isError and text, as "<isError>\t<text>"
call() {
  rpc tools/call "{\"name\": \"$1\", \"arguments\": $2}" | python3 -c '
import json, sys
r = json.load(sys.stdin)
print(str(r.get("isError", False)) + "\t" + "".join(c.get("text", "") for c in r.get("content", [])))'
}

tools=$(rpc tools/list '{}' | python3 -c 'import json,sys; print(" ".join(t["name"] for t in json.load(sys.stdin)["tools"]))')
[ "$tools" = "ask show sources" ] || fail "tools are $tools"

out=$(call sources '{}')
case "$out" in "False	source records paragraphs shards"*"book:tiny/tiny-book "*) ;; *) fail "sources: $out" ;; esac

id=$(grep -o '"id":"book:tiny/tiny-book[^"]*"' "$EPISTEME_HOME"/log/*.jsonl | head -1 | sed 's/.*"id":"//; s/"$//')
out=$(call show "{\"id\": \"$id\"}")
case "$out" in "False	## book:tiny/tiny-book
### $id |"*) ;; *) fail "show $id: $out" ;; esac
# a commit's patch; and one that there is no room for, said to be missing
out=$(call show '{"id": "git:repo@small"}')
case "$out" in *" a.txt | 1 +"*"+one line"*) ;; *) fail "show of a commit: $out" ;; esac
out=$(call show '{"id": "git:repo@big"}')
case "$out" in *" a.txt | 1 +"*"the patch is over 4 MiB, so only its files are listed; git -C /a/repo show big prints it"*) ;;
  *) fail "show of a commit with a large patch: $(printf %s "$out" | cut -c1-300)" ;; esac
out=$(call show '{"id": "nope"}')
[ "$out" = "True	no record nope" ] || fail "show nope: $out"
out=$(rpc tools/call '{"name": "show", "arguments": {}}')
case "$out" in *'"code": -32602'*"show needs an id"*) ;; *) fail "show without an id: $out" ;; esac

# a call whose process is killed is refused, and the server says so too; one
# that is held up holds up no other
out=$(call show '{"id": "git:repo@killed"}')
case "$out" in "True	the process of this call was ended by signal 9 before it answered"*) ;; *) fail "a call whose process was killed: $out" ;; esac
grep -q '^episteme: the process of this call was ended by signal 9' "$work/serve.err" || fail "the server does not say that a call was lost: $(cat "$work/serve.err")"
call show '{"id": "git:repo@held"}' > "$work/held.txt" &
held=$!
for _ in $(seq 100); do [ -e "$HELD.now" ] && break; sleep 0.1; done
[ -e "$HELD.now" ] || fail "the held call did not start"
out=$(call show '{"id": "git:repo@small"}')
case "$out" in "False	"*"+one line"*) ;; *) fail "a call beside a held one: $out" ;; esac

# settings that do not read, or a file of the store that is there and can't
# be read, end the call that meets them, with what the command says: not the
# server, and not the call that is held up meanwhile
lost() {
  "$bin" "$@" > /dev/null 2> "$work/err.txt" && fail "$* was answered: $(cat "$work/out.txt")"
  want="True	the process of this call ended with status 1 before it answered: $(cat "$work/err.txt")"
}
cp "$EPISTEME_HOME/config.json" "$work/config.json"
echo '{' > "$EPISTEME_HOME/config.json"
lost sources
out=$(call sources '{}')
[ "$out" = "$want" ] || fail "a call with settings that do not read: $out"
cp "$work/config.json" "$EPISTEME_HOME/config.json"
chmod 000 "$EPISTEME_HOME"/shards/*/covered.json
lost sources
grep -q "Permission denied: '.*/covered.json'" "$work/err.txt" || fail "sources with a file that can't be read: $(cat "$work/err.txt")"
out=$(call sources '{}')
[ "$out" = "$want" ] || fail "a call with a file that can't be read: $out"
out=$(call ask '{"question": "what", "filter": "book:tiny/"}')
[ "$out" = "$want" ] || fail "an ask with a file that can't be read: $out"
chmod 644 "$EPISTEME_HOME"/shards/*/covered.json
out=$(call sources '{}')
case "$out" in "False	source records"*) ;; *) fail "sources once the file can be read: $out" ;; esac
[ -s "$work/held.txt" ] && fail "the held call was not held: $(cat "$work/held.txt")"
touch "$HELD"
wait "$held" || fail "the held call failed"
grep -q '^+let go$' "$work/held.txt" || fail "the held call's answer: $(cat "$work/held.txt")"

# the word a call's process is started with is not for people
rc=0; "$bin" serve-call ask < /dev/null > "$work/out.txt" 2> "$work/err.txt" || rc=$?
[ "$rc" = 2 ] && grep -q 'not for people' "$work/err.txt" || fail "serve-call by hand: exit $rc: $(cat "$work/err.txt")"
"$bin" --help | grep -q serve-call && fail "the help names serve-call"

out=$(call ask '{"question": "what"}')
case "$out" in "True	a filter is required"*) ;; *) fail "ask without a filter: $out" ;; esac
out=$(call ask '{"filter": "book:tiny/"}')
[ "$out" = "True	ask needs a question" ] || fail "ask without a question: $out"

# an argument that does not read refuses the call by name; one that is null
# is as one not given
unread() {
  out=$(call ask "{\"question\": \"what\", \"filter\": \"book:tiny/\", $1}")
  [ "$out" = "True	$2" ] || fail "ask with $1: $out"
}
unread '"author": ["Tiny"]' "ask takes a string as its author"
unread '"since": 2026' "ask takes a string as its since"
unread '"depth": [4000]' "ask takes a number as its depth"
unread '"sinse": "2026-01-01"' "ask has no argument sinse; it has question, filter, since, author and depth"
unread '"filter": ["book:tiny/", 7]' "ask takes a string or an array of strings as its filter"
unread '"since": null, "author": null, "depth": null' "no reader instance is healthy"
out=$(call ask '{"question": "what", "filter": "book:tiny/", "since": "soon"}')
case "$out" in "True	--since takes"*) ;; *) fail "ask with a bad since: $out" ;; esac

# no healthy reader: a tool error, the same for both filter shapes, and the
# server still answers after it
want="True	no reader instance is healthy"
out=$(call ask '{"question": "what", "filter": "book:tiny/"}')
[ "$out" = "$want" ] || fail "ask with no reader: $out"
grep -q '^skipping http://127.0.0.1:1: ' "$work/serve.err" || fail "what a call says beside its answer is not on the server's stderr: $(cat "$work/serve.err")"
out=$(call ask '{"question": "what", "filter": ["book:tiny/"]}')
[ "$out" = "$want" ] || fail "ask with an array filter: $out"
out=$(call sources '{}')
case "$out" in "False	"*) ;; *) fail "sources after a refused ask: $out" ;; esac

# a reader that ranks the run names two paragraphs of each shard. A budget
# of 80 characters prints only the best ranked, the 63 characters of the
# gulls, and keeps the two of every shard in run files, the ones not printed
# also in pages
rport=${RANKER_PORT:-18132}
python3 "$here/fixtures/ranker.py" "$rport" &
rpid=$!
for _ in $(seq 100); do
  python3 -c "import urllib.request; urllib.request.urlopen('http://127.0.0.1:$rport/health', timeout=1)" 2> /dev/null && break
  sleep 0.1
done
printf '{"shard_tokens": 100, "chars_per_token": 8000, "pool": [["http://127.0.0.1:%s", 2]], "budget_tokens": 1}\n' "$rport" \
  > "$EPISTEME_HOME/config.json"
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of the ranking reader: $(cat "$work/err.txt")"
[ "$(grep -c '^#[0-9]*: ' "$work/out.txt")" = 1 ] || fail "not one paragraph printed: $(head -c 600 "$work/out.txt")"
grep -q 'seven gulls' "$work/out.txt" || fail "the best ranked is not printed: $(cat "$work/out.txt")"
run=$(sed -n 's/^.* all of it is in \(.*\)\/ (one file per source.*$/\1/p' "$work/out.txt")
[ -f "$run/INDEX.md" ] || fail "no INDEX.md under '$run': $(cat "$work/out.txt")"
shards=$(sed -n 's/^shards: \([0-9]*\) read, 0 failed$/\1/p' "$work/out.txt")
[ -n "$shards" ] && [ "$shards" -ge 2 ] || fail "no footer of at least two shards after the run files: $(tail -n 4 "$work/out.txt")"
named=$(grep -c '^book:tiny/tiny-book@[0-9]*#[0-9]*: ' "$run/book:tiny_tiny-book.md")
[ "$named" = $((2 * shards)) ] || fail "the run file holds $named paragraphs, not two of each of $shards shards"
grep -q 'The Tiny Book' "$run/book:tiny_tiny-book.md" || fail "the run file lacks a paragraph that was not printed"

# the next best are in pages after the printed one: no page repeats what was
# printed, and the pages and the printed paragraph are all that was named
ls "$run"/page-*.md > /dev/null 2>&1 || fail "no page file under $run: $(ls "$run")"
[ -e "$run/page-1.md" ] && fail "the printed page was written as a file"
grep -q 'seven gulls' "$run"/page-*.md && fail "a page repeats the printed paragraph"
paged=$(cat "$run"/page-*.md | grep -c '^#[0-9]*: ')
[ "$paged" = $((named - 1)) ] || fail "the pages hold $paged paragraphs, not the $((named - 1)) named and not printed"
page=$(sed -n '1s/ next-best .*$//p' "$run/INDEX.md")
[ -n "$page" ] && [ -f "$run/$page" ] || fail "INDEX.md does not start with a page of the run: $(cat "$run/INDEX.md")"

# show prints a run file, by its path under the home, for the command and
# the tool alike; a path that climbs out of the run files names no run file
name=$(basename "$run")
grep -q "episteme show runs/$name/<file>" "$work/out.txt" || fail "the run's line does not say how to show a file: $(cat "$work/out.txt")"
"$bin" show "runs/$name/$page" > "$work/page.txt" 2> "$work/err.txt" || fail "show of a page: $(cat "$work/err.txt")"
cmp -s "$work/page.txt" "$run/$page" || fail "show of a page is not the page file"
out=$(call show "{\"id\": \"runs/$name/INDEX.md\"}")
case "$out" in "False	$page next-best "*) ;; *) fail "the tool's show of INDEX.md: $out" ;; esac
out=$(call show "{\"id\": \"runs/$name/nope.md\"}")
[ "$out" = "True	no run file runs/$name/nope.md" ] || fail "show of a missing run file: $out"
# one that is there and does not read is not said to be missing
"$bin" show "runs/$name" > "$work/page.txt" 2> "$work/err.txt" && fail "show of a run's directory: $(cat "$work/page.txt")"
grep -q "^episteme: \[Errno 21\] .*/runs/$name'$" "$work/err.txt" || fail "show of a run's directory: $(cat "$work/err.txt")"
out=$(call show "{\"id\": \"runs/$name\"}")
case "$out" in "True	[Errno 21] "*"/runs/$name'") ;; *) fail "the tool's show of a run's directory: $out" ;; esac
chmod 000 "$run/$page"
if [ ! -r "$run/$page" ]; then
  out=$(call show "{\"id\": \"runs/$name/$page\"}")
  case "$out" in "True	[Errno 13] "*"/runs/$name/$page'") ;; *) fail "show of an unreadable run file: $out" ;; esac
fi
chmod 644 "$run/$page"
out=$(call show '{"id": "runs/../config.json"}')
[ "$out" = "True	no record runs/../config.json" ] || fail "show of a path out of the run files: $out"

# sources whose names give one run file, that of the index or of a page, or
# a name too long for a file: INDEX.md names for each a file that holds it
odd="note:a/b note:a_b INDEX page-2 $(printf 'x%.0s' $(seq 254)) $(printf 'x%.0s' $(seq 253))y"
n=0
for src in $odd; do
  n=$((n + 1))
  printf '{"id":"odd@%s","ts":"2026-01-01T00:00:00.000Z","source":"%s","text":"The first of number %s.\\n\\nThe other of it."}\n' "$n" "$src" "$n"
done > "$work/odd.jsonl"
"$bin" ingest records "$work/odd.jsonl" > /dev/null
"$bin" ask --filter "$(echo "$odd" | tr ' ' ,)" "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of odd sources: $(cat "$work/err.txt")"
run=$(sed -n 's/^.*[Aa]ll of it is in \(.*\)\/ (one file per source.*$/\1/p' "$work/out.txt")
grep -v ' next-best ' "$run/INDEX.md" > "$work/index.txt"
n=0
while read -r file src _; do
  n=$((n + 1))
  [ "$(grep -A 1 "^### odd@[0-9]* | $src | " "$run/$file" | grep -c 'The first of number')" = 1 ] || fail "$file does not hold the source $src: $(ls "$run"; cat "$run/$file")"
done < "$work/index.txt"
[ "$n" = 6 ] || fail "INDEX.md lists $n sources, not 6: $(cat "$run/INDEX.md")"

out=$(call ask '{"question": "what", "filter": "book:tiny/"}')
case "$out" in "False	## book:tiny/tiny-book
### "*"seven gulls"*" all of it is in "*"INDEX.md lists them)"*"episteme show runs/"*" next-best "*"book:tiny_tiny-book.md book:tiny/tiny-book "*) ;; *) fail "the tool's ask of the ranking reader: $out" ;; esac

# run files that cannot be written cost neither the answer nor the server:
# the best ranked is printed, then why the rest is not in files, then the
# footer, and the exit code is 1. A name another run has is passed over
unwritten() {
  rc=0; "$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || rc=$?
  [ "$rc" = 1 ] || fail "$1: ask exited $rc, not 1: $(cat "$work/out.txt" "$work/err.txt")"
  [ "$(grep -c '^#[0-9]*: ' "$work/out.txt")" = 1 ] && grep -q 'seven gulls' "$work/out.txt" || fail "$1: the best ranked is not printed: $(cat "$work/out.txt")"
  grep -q "^The readers named more .* The rest could not be written to run files: .*$2" "$work/out.txt" || fail "$1: not said: $(cat "$work/out.txt")"
  grep -q '^wall time: ' "$work/out.txt" || fail "$1: no footer: $(cat "$work/out.txt")"
  out=$(call ask '{"question": "what", "filter": "book:tiny/"}')
  case "$out" in "False	"*"seven gulls"*" could not be written to run files: "*"$2"*"wall time: "*) ;; *) fail "$1: the tool's ask: $out" ;; esac
}
mv "$EPISTEME_HOME/runs" "$work/runs"
echo "a file" > "$EPISTEME_HOME/runs"
unwritten "runs is a file" "File exists"
rm "$EPISTEME_HOME/runs"
mv "$work/runs" "$EPISTEME_HOME/runs"
mkdir=$(command -v mkdir)
printf '#!/bin/sh\nfor dir; do :; done\n%s "$@" || exit $?\ncase "$dir" in */runs/*) %s "$dir/INDEX.md" ;; esac\n' "$mkdir" "$mkdir" > "$work/bin/mkdir"
chmod +x "$work/bin/mkdir"
unwritten "a file cannot be written" "INDEX.md"
printf '#!/bin/sh\nfor dir; do :; done\ncase "$dir" in */runs/*Z|*/runs/*Z-1) %s "$dir" ;; esac\nexec %s "$@"\n' "$mkdir" "$mkdir" > "$work/bin/mkdir"
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask beside runs of the same time: $(cat "$work/err.txt")"
run=$(sed -n 's/^.* all of it is in \(.*\)\/ (one file per source.*$/\1/p' "$work/out.txt")
case "$run" in *Z-2) ;; *) fail "the third run of one time is in $run" ;; esac
[ -f "$run/INDEX.md" ] && [ -z "$(ls "${run%-2}" "${run%-2}-1" | grep INDEX)" ] || fail "a run wrote in another's directory: $(ls "${run%-2}"*)"
rm "$work/bin/mkdir"

# a budget that fits all of them prints them and writes no run files
runs=$(ls "$EPISTEME_HOME/runs" | wc -l)
sed -i 's/"budget_tokens": 1}/"budget_tokens": 60000}/' "$EPISTEME_HOME/config.json"
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of the ranking reader, whole: $(cat "$work/err.txt")"
[ "$(grep -c '^#[0-9]*: ' "$work/out.txt")" = "$named" ] || fail "a whole run does not print all $named paragraphs: $(head -c 600 "$work/out.txt")"
grep -q ' all of it is in ' "$work/out.txt" && fail "a whole run names run files: $(cat "$work/out.txt")"
[ "$(ls "$EPISTEME_HOME/runs" | wc -l)" = "$runs" ] || fail "a whole run wrote run files"

# a paragraph that holds the question, eight words or more of it in order,
# is an asking of it and is passed over, in whatever case and with whatever
# signs it is asked; seven of the same words are a phrase, and it is printed
"$bin" ask --filter book:tiny/ "the LANTERN keeper counted: seven gulls, before noon?" > "$work/out.txt" 2> "$work/err.txt" \
  || fail "ask of a question a paragraph holds: $(cat "$work/err.txt")"
grep -q 'seven gulls' "$work/out.txt" && fail "a paragraph that holds the question is printed: $(head -c 600 "$work/out.txt")"
[ "$(grep -c '^#[0-9]*: ' "$work/out.txt")" = $((named - 1)) ] || fail "passing over one paragraph did not print the other $((named - 1)): $(head -c 600 "$work/out.txt")"
"$bin" ask --filter book:tiny/ "lantern keeper counted seven gulls before noon" > "$work/out.txt" 2> "$work/err.txt" \
  || fail "ask of seven words a paragraph holds: $(cat "$work/err.txt")"
grep -q 'seven gulls' "$work/out.txt" || fail "a paragraph that holds a phrase of seven words is not printed: $(head -c 600 "$work/out.txt")"

# a reader that tells the run's reads in its answer to the notice is asked
# for no shard, and the run prints what the same reads asked one by one do
"$bin" ask --filter book:tiny/ "what" > "$work/asked.txt" 2> "$work/err.txt" || fail "ask of the ranking reader, again: $(cat "$work/err.txt")"
tport=${TELLER_PORT:-18133}
python3 "$here/fixtures/ranker.py" "$tport" tell &
tpid=$!
for _ in $(seq 100); do
  python3 -c "import urllib.request; urllib.request.urlopen('http://127.0.0.1:$tport/health', timeout=1)" 2> /dev/null && break
  sleep 0.1
done
tele=$EPISTEME_HOME/telemetry.jsonl
tail -n 1 "$tele" | grep -qF '"refused":"","sources":[' || fail "the telemetry line of a reader that says nothing of its shards: $(tail -n 1 "$tele" | head -c 400)"
sed -i "s/127.0.0.1:$rport/127.0.0.1:$tport/" "$EPISTEME_HOME/config.json"
"$bin" ask --filter book:tiny/ "what" > "$work/told.txt" 2> "$work/err.txt" || fail "ask of the telling reader: $(cat "$work/err.txt")"
asked=$(python3 -c "import json, urllib.request; print(json.load(urllib.request.urlopen('http://127.0.0.1:$tport/asked', timeout=5))['reads'])")
[ "$asked" = 0 ] || fail "a reader that told its reads was asked for $asked"
grep -q "^shards: $shards read, 0 failed$" "$work/told.txt" || fail "the told run's footer: $(tail -n 4 "$work/told.txt")"
grep -v '^wall time: ' "$work/asked.txt" > "$work/asked.cut"
grep -v '^wall time: ' "$work/told.txt" > "$work/told.cut"
# what it says it had to do for the shards is in the question's telemetry line
tail -n 1 "$tele" | grep -qF "\"refused\":\"\",\"states\":{\"ram\":$shards,\"read anew\":0},\"sources\":[" \
  || fail "the telemetry line lacks what the reader said of $shards shards: $(tail -n 1 "$tele" | head -c 400)"
cmp -s "$work/asked.cut" "$work/told.cut" || fail "told reads print otherwise than asked ones: $(diff "$work/asked.cut" "$work/told.cut" | head -n 6)"

# a question may say how deep its run is sifted: the reader is told, takes no
# more, and a run that prints all it was given writes no file; the settings'
# depth_tokens says it for a question that does not, and the flag wins
said() { python3 -c "import json, urllib.request; print(json.load(urllib.request.urlopen('http://127.0.0.1:$tport/asked', timeout=5))['depth'])"; }
[ "$(said)" = None ] || fail "a question that says no depth was announced with one: $(said)"
runs=$(ls "$EPISTEME_HOME/runs" | wc -l)
"$bin" ask --depth 1 --filter book:tiny/ "what" > "$work/deep.txt" 2> "$work/err.txt" || fail "ask --depth 1: $(cat "$work/err.txt")"
[ "$(said)" = 1 ] || fail "the reader was not told the depth 1: $(said)"
[ "$(grep -c '^#[0-9]*: ' "$work/deep.txt")" = 1 ] || fail "a run of depth 1 does not print one paragraph: $(head -c 600 "$work/deep.txt")"
grep -q 'seven gulls' "$work/deep.txt" || fail "a run of depth 1 does not print the best ranked: $(cat "$work/deep.txt")"
[ "$(ls "$EPISTEME_HOME/runs" | wc -l)" = "$runs" ] || fail "a run of depth 1 wrote run files"
sed -i 's/"budget_tokens": 60000}/"budget_tokens": 60000, "depth_tokens": 1}/' "$EPISTEME_HOME/config.json"
"$bin" ask --filter book:tiny/ "what" > "$work/deep.txt" 2> "$work/err.txt" || fail "ask with depth_tokens set: $(cat "$work/err.txt")"
[ "$(said)" = 1 ] && [ "$(grep -c '^#[0-9]*: ' "$work/deep.txt")" = 1 ] || fail "the settings' depth_tokens was not the run's depth: $(said)"
"$bin" ask --depth 2 --filter book:tiny/ "what" > "$work/deep.txt" 2> "$work/err.txt" || fail "ask --depth 2: $(cat "$work/err.txt")"
[ "$(said)" = 2 ] && [ "$(grep -c '^#[0-9]*: ' "$work/deep.txt")" = 2 ] || fail "the flag's depth did not win over the settings': $(said)"
"$bin" ask --depth 0 --filter book:tiny/ "what" > "$work/deep.txt" 2> "$work/err.txt" || true
[ "$(said)" = 0 ] || fail "the reader was not told the depth 0: $(said)"
if "$bin" ask --depth deep --filter book:tiny/ "what" > "$work/deep.txt" 2> "$work/err.txt"; then fail "a depth that is no number was taken"; fi
grep -q -- '--depth takes a whole number of tokens, not deep' "$work/err.txt" || fail "the refusal of a bad depth: $(cat "$work/err.txt")"

# the tool's depth is the flag's: given as a string or as a number it is read
# alike, and one that is no whole number is refused as the flag's is
out=$(call ask '{"question": "what", "filter": "book:tiny/", "depth": "2"}')
[ "$(said)" = 2 ] && [ "$(printf '%s\n' "$out" | grep -c '^#[0-9]*: ')" = 2 ] || fail "the tool's depth \"2\" was not the run's: $(said): $out"
out=$(call ask '{"question": "what", "filter": "book:tiny/", "depth": 1}')
[ "$(said)" = 1 ] && [ "$(printf '%s\n' "$out" | grep -c '^#[0-9]*: ')" = 1 ] || fail "the tool's depth 1 was not the run's: $(said): $out"
out=$(call ask '{"question": "what", "filter": "book:tiny/", "depth": "deep"}')
[ "$out" = "True	--depth takes a whole number of tokens, not deep" ] || fail "the tool's refusal of a bad depth: $out"

# a reader that knows of runs and cannot rank this one: the question is asked
# once more and then refused with the reason, and no shard is read alone,
# whose answer would be the footer of a record that holds nothing
kill "$tpid"; wait "$tpid" 2> /dev/null || true
turn() {  # the reader at tport started again another way
  [ -z "$tpid" ] || { kill "$tpid" 2> /dev/null; wait "$tpid" 2> /dev/null || true; }
  python3 "$here/fixtures/ranker.py" "$tport" "$1" &
  tpid=$!
  for _ in $(seq 100); do
    python3 -c "import urllib.request; urllib.request.urlopen('http://127.0.0.1:$tport/health', timeout=1)" 2> /dev/null && return
    sleep 0.1
  done
  fail "the reader did not start: $1"
}
count() { python3 -c "import json, urllib.request; got = json.load(urllib.request.urlopen('http://127.0.0.1:$tport/asked', timeout=5)); print(got['notices'], got['reads'])"; }
pool() { printf '{"shard_tokens": 100, "chars_per_token": 8000, "pool": [%s], "budget_tokens": %s}\n' "$1" "$2" > "$EPISTEME_HOME/config.json"; }
one="[\"http://127.0.0.1:$tport\", 2]"
tpid=
pool "$one" 60000
turn break
code=0; "$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || code=$?
[ "$code" = 2 ] && [ ! -s "$work/out.txt" ] || fail "a run no reader could rank: exit $code: $(cat "$work/out.txt")"
grep -q "the record was not searched: the reader at http://127.0.0.1:$tport could not rank the run: HTTP 500: .*no room" "$work/err.txt" \
  || fail "the refusal of a run no reader could rank: $(cat "$work/err.txt")"
[ "$(count)" = "2 0" ] || fail "a reader that cannot rank a run had notices and reads: $(count)"
out=$(call ask '{"question": "what", "filter": "book:tiny/"}')
case "$out" in "True	the record was not searched: "*"no room"*) ;; *) fail "the tool's refusal of a run no reader could rank: $out" ;; esac

# a dead instance beside it changes nothing; a reader that can read the run
# is asked for all of it, and the one that broke for none
pool "[\"http://127.0.0.1:1\", 2], $one" 60000
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" && fail "a dead reader beside one that broke answered"
grep -q "could not rank the run: HTTP 500" "$work/err.txt" || fail "the refusal beside a dead reader: $(cat "$work/err.txt")"
pool "$one, [\"http://127.0.0.1:$rport\", 2]" 60000
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of a reader beside one that broke: $(cat "$work/err.txt")"
grep -v '^wall time: ' "$work/out.txt" | cmp -s - "$work/asked.cut" || fail "one reader beside one that broke answers otherwise: $(tail -n 5 "$work/out.txt")"
case "$(count)" in *" 0") ;; *) fail "a reader that broke was asked for shards: $(count)" ;; esac

# one that breaks once is asked again, and its note ends the footer
pool "$one" 60000
turn once
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of a reader that broke once: $(cat "$work/err.txt")"
[ "$(tail -n 1 "$work/out.txt")" = "one shard by its words" ] || fail "the reader's note does not end the footer: $(tail -n 5 "$work/out.txt")"
grep -v '^wall time: \|^one shard by its words$' "$work/out.txt" | cmp -s - "$work/asked.cut" || fail "a run asked again prints otherwise: $(tail -n 5 "$work/out.txt")"
pool "$one, $one" 60000
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of two readers with a note: $(cat "$work/err.txt")"
[ "$(tail -n 1 "$work/out.txt")" = "one shard by its words" ] || fail "the footer holds the note of a reader whose reads it did not take: $(tail -n 5 "$work/out.txt")"

# one that ranks the run and tells no reads is asked for them, and what it
# says beside is heard all the same: its note, and its states
pool "$one" 60000
turn say
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of a reader that tells no reads and has a note: $(cat "$work/err.txt")"
[ "$(tail -n 1 "$work/out.txt")" = "one shard by its words" ] || fail "the note of a reader that tells no reads is lost: $(tail -n 5 "$work/out.txt")"
tail -n 1 "$tele" | grep -qF "\"states\":{\"ram\":$shards,\"read anew\":0}" \
  || fail "the telemetry line lacks what a reader that tells no reads said: $(tail -n 1 "$tele" | head -c 400)"
[ "$(count)" = "1 $shards" ] || fail "a reader that tells no reads had notices and reads: $(count)"

# a reader that ranks no run and names more than the budget: nothing is
# printed, and the answer says so and where it is
turn alone
pool "$one" 1
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of a reader that ranks nothing: $(cat "$work/err.txt")"
grep -q '^Nothing is printed above: the readers named more than a question prints and ranked none of it before the rest. All of it is in ' "$work/out.txt" \
  || fail "a run of which nothing is printed does not say so: $(cat "$work/out.txt")"
[ "$(tail -n 1 "$work/out.txt")" = "nothing is printed, and the readers did name paragraphs: more than a question prints, none ranked before the rest" ] \
  || fail "the footer of a run of which nothing is printed: $(tail -n 5 "$work/out.txt")"
"$bin" ask --json --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask --json of a reader that ranks nothing: $(cat "$work/err.txt")"
grep -q '^nothing is printed, and the readers did name paragraphs' "$work/err.txt" || fail "--json does not say that nothing is printed: $(cat "$work/err.txt")"
pool "$one" 60000
"$bin" ask --filter book:tiny/ "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask of a reader that ranks nothing, whole: $(cat "$work/err.txt")"
grep -v '^wall time: ' "$work/out.txt" | cmp -s - "$work/asked.cut" || fail "a reader sent each shard answers otherwise: $(tail -n 5 "$work/out.txt")"

# twelve records of one paragraph, of twelve days, by a and b in turn, and a
# budget that fits two; the reader ranks the oldest first. What a since
# leaves out takes nothing of the budget: of a reader that does not know the
# since the two best of those after it are printed, the rest of them and none
# before it are kept, and the footer says how many were left out
for i in $(seq 12); do
  printf '{"id":"d@%s","ts":"2026-01-%02dT00:00:00.000Z","source":"notes:days/log","author":"%s","text":"On day %s of the log the keeper wrote down what the harbour looked like."}\n' \
    "$i" "$i" "$([ $((i % 2)) = 1 ] && echo a || echo b)" "$i"
done > "$work/days.jsonl"
"$bin" ingest records "$work/days.jsonl" > /dev/null
days() {  # the days printed for a question with these flags, in order
  "$bin" ask --filter notes:days/ "$@" "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask $*: $(cat "$work/err.txt")"
  printed=$(sed -n 's/^#1: On day \([0-9]*\) of.*$/\1/p' "$work/out.txt" | tr '\n' ' ')
}
left() { grep -c "^left out, as before --since or not by an --author: $1 of the paragraphs the readers named; others that match may be missing$" "$work/out.txt" || true; }
since() { python3 -c "import json, urllib.request; print(json.load(urllib.request.urlopen('http://127.0.0.1:$tport/asked', timeout=5))['since'])"; }
pool "$one" 2
turn undated
days
[ "$printed" = "1 2 " ] && [ "$(since)" = None ] && ! grep -q '^left out' "$work/out.txt" || fail "with no since: $printed, told $(since)"
days --since 2026-01-11
[ "$printed" = "11 12 " ] && [ "$(left 10)" = 1 ] || fail "the two after the since are not the answer: $(cat "$work/out.txt")"
days --since 2026-01-05
[ "$printed" = "5 6 " ] && [ "$(left 4)" = 1 ] || fail "the best two after a since: $(cat "$work/out.txt")"
run=$(sed -n 's/^.* all of it is in \(.*\)\/ (one file per source.*$/\1/p' "$work/out.txt")
[ "$(sed -n 's/^d@[0-9]*#1: On day \([0-9]*\) of.*$/\1/p' "$run/notes:days_log.md" | tr '\n' ' ')" = "5 6 7 8 9 10 11 12 " ] \
  || fail "the run file of a since: $(cat "$run/notes:days_log.md")"
days --since 2026-01-04 --author b
[ "$printed" = "4 6 " ] && [ "$(left 1)" = 1 ] || fail "the best two by an author after a since: $(cat "$work/out.txt")"
# its depth spent before the since, that reader leaves nothing, and it is said
days --since 2026-01-09 --depth 3
[ "$printed" = "" ] && [ "$(left 3)" = 1 ] || fail "a depth spent before the since: $(cat "$work/out.txt")"
# one that knows the since spends its depth after it
turn days
days --since 2026-01-09 --depth 3
[ "$printed" = "9 10 " ] && [ "$(since)" = 2026-01-09T00:00:00.000Z ] && ! grep -q '^left out' "$work/out.txt" \
  || fail "a reader that knows the since, told $(since): $(cat "$work/out.txt")"
out=$(call ask '{"question": "what", "filter": "notes:days/", "since": "2026-01-12"}')
case "$out" in *"On day 12 of"*) ;; *) fail "the tool's since: $out" ;; esac
[ "$(since)" = 2026-01-12T00:00:00.000Z ] || fail "the tool's since was not told: $(since)"
# a reader sent the shard's text knows neither and ranks nothing: of the two
# it names, more than the budget, the one by b is all that was asked for
turn alone
pool "$one" 1
days --author b
[ "$printed" = "2 " ] && [ "$(left 1)" = 1 ] || fail "an author asked of a reader that ranks nothing: $(cat "$work/out.txt")"
# an author whose name holds a comma is found by the whole value
printf '{"id":"c@1","ts":"2026-01-01T00:00:00.000Z","source":"notes:comma/log","author":"Smith, J.","text":"The lamp was lit at dusk."}\n' > "$work/comma.jsonl"
"$bin" ingest records "$work/comma.jsonl" > /dev/null
"$bin" ask --filter notes:comma/ --author " Smith, J. " "what" > "$work/out.txt" 2> "$work/err.txt" || fail "ask by an author with a comma: $(cat "$work/err.txt")"
grep -q '^#1: The lamp was lit' "$work/out.txt" || fail "an author with a comma is not found: $(cat "$work/out.txt")"

echo "serve: ok"
