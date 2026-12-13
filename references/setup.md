# Setup

`sh scripts/setup.sh` finds or builds the three programs, then runs `mm.py doctor`. It uses the
`metamath` and `metamath-knife` already on your `PATH`, outside this folder, if there are any.
What it builds goes into `.tools/`; nothing is installed elsewhere. Name the tools to do only some:
`sh scripts/setup.sh metamath metamath-knife`.

| Program | Needed for | Built from | Needs |
|---|---|---|---|
| `metamath` | checking, the proof assistant | [metamath-exe](https://github.com/metamath/metamath-exe) | git, a C compiler |
| `metamath-knife` | checking | [metamath-knife](https://github.com/metamath/metamath-knife) v0.3.9 (not on crates.io) | git, Rust |
| `rumm` | `tools/prover.py` | [jorge-agra/rumm](https://github.com/jorge-agra/rumm) at a pinned commit | git, Rust |

- `rumm` is always built at the pinned commit, because `master` does not have the `rumm serve` command.
- To use other binaries, set `METAMATH`, `METAMATH_KNIFE` or `RUMM` to their paths.
- Building rumm takes a few minutes the first time.
- `python3` 3.9 or later runs the tools; they need no packages. macOS and Linux only.

The first lookup after a download indexes `set.mm` in `cache/index/`, which takes a few seconds.

## By hand

```sh
cd <metamath-exe>/src && cc -O2 -o metamath *.c
cd <metamath-knife>   && cargo build --release -p metamath-knife
cd <rumm>             && cargo build --release --locked
```

Copy the results (`metamath`, `target/release/metamath-knife`, `target/release/rumm`) to
`.tools/bin/`. The commits are at the top of `scripts/setup.sh`.
