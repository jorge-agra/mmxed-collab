# Keeping what you look up

`cache/` is yours, and using it is optional. Git ignores everything in it except its README.

| Path | What |
|---|---|
| `cache/index/` | the index of `set.mm`, made by the tools; rebuilt when `set.mm` changes |
| `cache/frames/<label>.txt` | statements saved with `mm.py frame --save <label>...` |
| `cache/notes/` | a good place for your own notes: useful lemmas, tactics that worked, dead ends |

```sh
python3 tools/mm.py frame --save rspcev oveq12d   # also keeps the description of each statement
```

- A lookup takes about a second, so a saved frame saves you searching again, not time.
- Saved frames are copies. If the server's base `set.mm` changes (`get` says "downloading
  set.mm"), delete `cache/frames/` and look them up again.
- Keep notes on one lemma in `work/<label>/`, and here only what helps with the next one.
