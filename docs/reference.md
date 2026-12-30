# episteme reference

## Store & concurrency

- Store root: `$EPISTEME_HOME` (default `~/.local/share/episteme`).
- `config.json` configures shard size, the reader `pool`, optional `budget_tokens` / `depth_tokens`, and optional `refuse`: `[[selector, message], ...]` to reject overly broad filters.
- Ingest acquires `$EPISTEME_HOME/lock` (concurrent ingest exits `75`). `ask` and `sources` are read-only and run safely alongside an active ingest, reporting how many log batches remain unpacked.
- Shard replacement uses `mv --exchange` on `PATH` (GNU coreutils 9.5+ on supported filesystems) for atomic swaps.
- Unreadable store files always fail with path and reason rather than being treated as missing.
- Every `ask`, `serve`, and `eval` appends a telemetry line to `$EPISTEME_HOME/telemetry.jsonl`.

## Records as JSON lines

`episteme ingest records <file|->` reads one UTF-8 JSON record per non-empty line:

```json
{"id": "<source>@<key>", "ts": "YYYY-MM-DDTHH:MM:SS.mmmZ", "source": "<kind>:<name>",
 "author": "", "thread": "", "parent": "", "ptr": "", "text": "..."}
```

- Required non-empty fields: `id`, `ts` (ISO 8601 UTC), `source` (≤ 255 encoded bytes, no NUL).
- Optional fields: `author`, `thread`, `parent`, `ptr` (used by `show`; `"removed"` is refused).
- Body: either `text` (split into 1-indexed paragraphs) or pre-split `paras` (`[[n, start, end, "text"], ...]`); every record must contain at least one paragraph. Any invalid line rejects the whole run (exit 1) before appending.
- Updates & removals: identical records are skipped; changed ids append a removal followed by the new record; `--complete` removes any existing records of the named sources absent from the input.
- `$EPISTEME_HOME/ids/` tracks log locations for non-`<source>@<key>` ids and incremental ingest. Remove `ids/` before the next ingest if editing log files manually.

## Readers & ranking

A reader is an HTTP server exposing `GET /health` and OpenAI-style `POST /v1/chat/completions` returning `{"ids": ["p3", ...]}` per shard.

- **Run-level ranking:** Before per-shard reads, `ask` sends shard names, `authors`, and `since` to `POST /v1/episteme/run`. A ranking reader responds `{"ranked": true}` (optionally including `"reads"`, `"note"`, and `"states"`) and serves ranked shard picks via `POST /v1/episteme/read` as `{"ids": [...], "ranks": [...]}`.
- **Budget & run files:** `ask` prints top-ranked paragraphs fitting `budget_tokens`. When results exceed the printed budget, all named paragraphs are written to `$EPISTEME_HOME/runs/<time>/` (per-source files, `page-2.md`+, and `INDEX.md`), readable via `episteme show runs/<run>/<file>`. Use `--depth <tokens>` or `depth_tokens` to cap reader depth.
- **Self-question suppression:** Paragraphs containing 8+ consecutive words of the question itself are skipped before ranking.

### Included readers

- **`deploy/f2/` (default):** BM25 fused with attention from Qwen3.5-0.8B (layers 0–11), on one CUDA GPU (~10 GB) or without one (below). Set up with `uv sync --no-editable` (for a card, with CUDA 12 `nvcc` on `PATH`). Run `python deploy/f2/fit.py` once to compress shard states (~3× smaller) and `python deploy/f2/prune.py` (`--dry` to preview) to prune obsolete states. The header of `f2serve.py` lists every setting.
- **`deploy/reader.sh`:** Runs `llama-server` with any instruction model as a generating reader.

### The default reader without a GPU

The same `f2serve.py` runs on the processor (x86-64 with AVX2) when there is no card, or with `F2_DEVICE=cpu`. It reads and writes the same shard states, and its scores differ from a card's by about a thousandth of their deviation.

- **Answers:** a question has `WAIT_S` (10) seconds. In that time the shards likeliest to hold the answer are read, 5 to 12 a second; the rest are ranked by their words alone, and the footer says how many. They are read after the answer (10 to 90 s for 200 to 700 shards), so the same question asked later counts them in.
- **Text nobody has read yet:** a shard without a kept state takes 15 to 30 s to read, the longest 90, so no question waits for it. Instead the likeliest paragraphs of all such shards are put into one small shard (`MADE`, 2,200 tokens), which is read for this question alone, usually in about 3 s. `made` in the answer's `states` says how many of the unread shards (`late`) have paragraphs in it. Once the shards have been read, their own scores take its place.
- **Cost:** `THREADS` threads (default: a quarter of the processors) and 2.2 GB of memory at the start, 0.65 of it the model's file, which the system can take back. After many questions it was 3.3 GB, after one over 8,500 shards 4.9. A shard's first reading takes 0.25 GB and 60 kB a token more while it lasts: 1 GB for most, 3 GB for one of 45,000 tokens. What is read after an answer runs at a low priority and stops when a question comes.
- **Memory limit:** give the process one (6 GB, `MemoryMax=6G` in a systemd unit). Before each first reading the reader checks whether it fits under `memory.max` and `memory.high`, and drops the texts it keeps when it needs the room. A shard that still doesn't fit is ranked by its words: the footer says so, the log has a line, and it is tried again when there is room.
- **Limits:** the first question over some 3,000 shards whose text files are not in the system's cache waits 12 to 14 s for a hard disk, and is then answered by words alone. One over 8,500 shards took up to 20 s when their texts had been dropped for the memory limit and were read again.
- **As a stand-in:** `F2_FIRST=<url>` names a reader on a card over the same store. List both in `pool`: while the first answers its `/health`, this one refuses every question with 503 and does nothing in the background. It uses the scores the first has kept, so a question that is asked again and again stays instant when the card is taken away. Its own go to a file beside them.

## MCP server (`episteme serve`)

Exposes `ask`, `show`, and `sources` over streamable HTTP at `/mcp` (via `ezmcp`). Each tool call runs in its own child process (under systemd, set `OOMPolicy=continue`). `episteme serve` performs no authentication — bind `127.0.0.1` unless behind an authenticating proxy.

## Agent skill

Install the included Claude Code skill with:

```bash
ln -s <path-to-repo>/skill ~/.claude/skills/episteme
```
