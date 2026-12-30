# AGENTS.md

## Architecture

Append-only record log packed into per-source shards (`<kind>:<name>`), never rewritten in place (updates and removals append new records and re-pack the source's shards). Decisions live in pure modules under `src/`; IO (files, HTTP, git) only executes what the core decided.

## Build and check

```bash
nix flake check
nix develop -c ez lock   # must leave ez.lock.toml unchanged unless intended
nix develop -c ez prove
nix develop -c ez tool run bolt check --RTS +RTS --gpu off -RTS
```

`git add` new files before `nix flake check`. Run commands through `nix develop -c` so the pinned Bend and fleet versions are used.

## Project rules

- **Spec-first proofs.** New behavior starts with a quantified law file `laws/<Name>.bend` and its proof `proofs/<Name>.bend` (imported by root `LAWS.bend` and `PROOF.bend`; shared helpers in `laws/defs/` and `proofs/lemmas/`). Break each new law once to verify the gate catches it. Cite dependency law files instead of re-proving them; mark code assumptions `# Trusted, not proved:`.
- **Changing laws.** Update an existing law when the work calls for it and name it in the PR. Never weaken a law to make failing code pass, and never lower bolt levels or add suppressions.
- **Generic records only.** No source-specific code; callers pipe records into `episteme ingest records`. Law prose names no source kinds.
- **Core constraints.** No summaries, no embeddings, readers output paragraph labels only. Every new mechanism must earn its place with a measured result.
- **Sizes.** Ingested paragraphs are capped at `PARA_MAX = 4000` (`Para.max()`); shard size must be at least `2 * PARA_MAX`.
- **Readers.** Stop a reader by PID after checking `/proc/<pid>/cmdline`, never with `pkill -f`.
- **No private data in repo.** Never commit corpus/chat text or personal deployment details (hosts, GPUs, paths, services). Data lives under `$EPISTEME_HOME`.
- **Never publish to the hub**, and push only when asked.
- **Docs and commits.** No em dashes anywhere, short README, Conventional Commits (`feat:`, `fix:`, `docs:`, `refactor:`, `chore:`), one change per PR.
