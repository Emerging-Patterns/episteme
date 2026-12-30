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

- **`deploy/f2/` (default):** BM25 fused with attention from Qwen3.5-0.8B (layers 0–11), on one CUDA GPU (~10 GB) or, without one, on the processor (x86-64 with AVX2, 4 GB of memory). Set up with `uv sync --no-editable` (for a card, with CUDA 12 `nvcc` on `PATH`). Run `python deploy/f2/fit.py` once to compress shard states (~3× smaller) and `python deploy/f2/prune.py` (`--dry` to preview) to prune obsolete states.
- **`deploy/reader.sh`:** Runs `llama-server` with any instruction model as a generating reader.

## MCP server (`episteme serve`)

Exposes `ask`, `show`, and `sources` over streamable HTTP at `/mcp` (via `ezmcp`). Each tool call runs in its own child process (under systemd, set `OOMPolicy=continue`). `episteme serve` performs no authentication — bind `127.0.0.1` unless behind an authenticating proxy.

## Agent skill

Install the included Claude Code skill with:

```bash
ln -s <path-to-repo>/skill ~/.claude/skills/episteme
```
