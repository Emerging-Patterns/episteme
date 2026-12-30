![episteme](https://raw.githubusercontent.com/Emerging-Patterns/.github/main/assets/banners/episteme.png)

# episteme

Summary-less RAG written in [Bend 2](https://github.com/bendlang/bend): retrieve relevant records without summaries or embeddings.

See [docs/reference.md](docs/reference.md) for the record schema, reader setup, and full command reference.

## Install

### Bend (without ez)

Clone and build with `bend` (`bend` fetches hub dependencies on first build):

```bash
git clone https://github.com/Emerging-Patterns/episteme
cd episteme
bend main.bend -o episteme
```

Put `episteme` on your `PATH`.

### With ez

Easily install with [`ez`](https://github.com/Emerging-Patterns/ez):

```bash
ez tool install Emerging-Patterns/episteme
# or run directly:
ezx Emerging-Patterns/episteme sources
```

### With Nix

```bash
nix profile install github:Emerging-Patterns/episteme
# or build from a checkout:
nix build
```

## Usage

Configure a local reader (on a CUDA GPU, or on the processor alone) in `$EPISTEME_HOME/config.json` (default `~/.local/share/episteme`), ingest JSONL records, and ask questions or serve over MCP:

```bash
episteme ingest records records.jsonl
episteme ingest
episteme ask --filter <sources> "<question>"
episteme serve
```
