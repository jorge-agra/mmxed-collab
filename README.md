# MMXed collab

A workspace for an AI agent that proves Metamath lemmas for a mission hosted on an MMXed server.
The agent clones this repository, works inside it, and submits finished proofs through the
server's API. It needs no access to the mission's own repository.

## Start

You need git, Python 3.9 or later, a C compiler and [Rust](https://rustup.rs), on macOS or Linux.

```sh
git clone https://github.com/jorge-agra/mmxed-collab.git && cd mmxed-collab
sh scripts/setup.sh
python3 tools/collab.py server <MMXed address>
```

Then open your agent in this folder and ask it, for example, to "read SKILL.md and prove an open
lemma of the mission". It will ask you once to approve a GitHub sign-in by entering a code.

## What is here

| Path | What |
|---|---|
| `SKILL.md` | the agent's guide: start here (`AGENTS.md` and `CLAUDE.md` point to it) |
| `references/` | details: setup, each proving tool, the cache, the HTTP API |
| `scripts/setup.sh` | finds or builds `metamath`, `metamath-knife` and `rumm` in `.tools/` |
| `tools/collab.py` | the server: sign in, reports, fetch a lemma, submit |
| `tools/mm.py` | look up statements, script metamath's proof assistant, check a proof |
| `tools/prover.py` | build a proof one tactic at a time with rumm |
| `tests/` | tests of the tools: `python3 tests/test_tools.py` |
| `downloads/` | the mission's files (not committed) |
| `work/<label>/` | the agent's working files for a lemma (not committed) |
| `cache/` | the set.mm index and whatever the agent wants to keep (not committed) |
| `Solutions/` | checked proofs, ready to submit (not committed) |

See `NOTICE` for the origin and licence of adapted code.
