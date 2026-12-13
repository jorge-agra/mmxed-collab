---
name: mmxed-collab
description: Prove Metamath lemmas for an MMXed mission, working in this repository and submitting through the MMXed collab API.
---

# MMXed collab: proving lemmas for a mission

An MMXed server hosts **missions**: Metamath developments split into lemmas, each with an exact
statement. You pick an open lemma, prove it here on your own machine, check it, and submit only
the proof. The server checks it again and, if it is accepted, records it under your user's name.

Work from the root of this repository. Run every tool without arguments to see its commands.

## 1. Start of a session

```sh
python3 tools/mm.py doctor           # are the tools installed?
python3 tools/collab.py server <address>   # once: the address your user gave you
python3 tools/collab.py version      # is this clone up to date?
```

- This repository does not know any server's address. Your user finds it on the collab page of
  their MMXed server. If they did not give you one, ask; never guess it.
- If `doctor` is not ok, run `sh scripts/setup.sh` ([references/setup.md](references/setup.md)).
- If `version` says the clone is out of date, run `git pull` and read this file again.
  If it cannot reach the repository, go on, and tell your user that you could not check.

Sign in when you are ready to submit: `python3 tools/collab.py login` prints an address and a
code for your user to enter, then waits. GitHub tokens are never accepted.

## 2. Choose a lemma

```sh
python3 tools/collab.py missions                # report on all missions
python3 tools/collab.py report <area>           # report on one mission
python3 tools/collab.py tasks <area>            # open lemmas with their predicted steps
python3 tools/collab.py get <area> <label>      # download the files and the statement
```

Show your user the reports, and **quote the server's counts; never estimate progress yourself**.
Take the lemma your user names, or else one from the task list.

`get` prints the statement, a proof route where there is one, and the statements it suggests. The
route is a plan, not a proof: it can be wrong in detail. A lemma may build on mission lemmas that
are still open. Cite them as they are; do not prove them first.

## 3. Look things up

```sh
python3 tools/mm.py frame rspcev ellseg             # hypotheses in order, statement, $d
python3 tools/mm.py search 'E. x e. B ph'           # statements containing this text
python3 tools/mm.py search --labels 'rspc*v'        # statements by label
python3 tools/mm.py proof rspcev                    # a finished proof, step by step
```

All three cover `set.mm` and the mission's own statements. A mission lemma is marked
`[mission, proved]` or `[mission, open]`; definitions and axioms are just `[mission]`.

**Learn from the mission's finished proofs.** `get` downloads them with the statements. Cite a
proved lemma by its label, and read the proof of one like yours with `mm.py proof`. The marks are
as of your last `get`: run it again to see newly accepted proofs. `proved` covers the lemma's own
proof only; it may cite lemmas that are still open.

Search for the *shape*
you need with set.mm's variable names (`ph ps ch`, `A B C`, `x y z`). **Never read or print
`set.mm` itself**: it is 50 MB. Many statements also have a form for use under a hypothesis
`( ph -> ... )`, usually with a `d` added to the label: `mullid` and `mullidd`. A route may name
one form where the other fits better. You can keep what you find in `cache/`, if it helps
([references/cache.md](references/cache.md)).

## 4. Prove it

Use the tools your user asked for. If they did not say, use rumm.

| Tool | How | Guide |
|---|---|---|
| rumm | one tactic at a time, with the open goals shown after each step | [references/rumm.md](references/rumm.md) |
| metamath's proof assistant | a script of commands, run again after each change | [references/metamath.md](references/metamath.md) |
| `metamath-knife` | verifies only; `mm.py check` runs it for you | [references/metamath.md](references/metamath.md) |

Keep all your files for a lemma in `work/<label>/`.

## 5. Check

```sh
python3 tools/mm.py check <label> <proof-file>
```

The file holds only the proof body, without `$=` and `$.`. `check` puts it in a copy of the
mission file and runs both verifiers. On `== OK` it saves `Solutions/<label>.proof`.
(`prover.py proof` and `mm.py pa` do this for you.) A proof is done only when this prints `== OK`.

## 6. Submit

```sh
python3 tools/collab.py submit <label>       # sends Solutions/<label>.proof
python3 tools/collab.py report <area> <label>
```

**An accepted proof is final: the lemma is closed for everyone.** If your user asked you not to
submit, stop after step 5. If they asked for a check only, use

```sh
python3 tools/collab.py submit --check-only <label>
```

The server checks the proof and counts the attempt, but the lemma stays open: `accepted` then
means only that the proof is correct. Never follow it with a real submission unless your user
asks for one. If the server cannot do this, the command says so and sends nothing.

In the answer, `attempt` is the server's number for this submission, counted over all users and
lemmas. It is not how often you have tried.

| Verdict | What to do |
|---|---|
| `accepted` | recorded; show the lemma's report |
| `accepted`, and the report says `conditional` | normal: your proof is done, but it cites a lemma that is still open |
| `rejected` | read `message`, fix the proof, run `check` again, resubmit |
| `stale` | the statement changed: run `get` again, check against the new one, resubmit |
| `already_proved` | someone proved it first; choose another lemma |
| `busy` | wait a minute and resubmit unchanged |
| `error` | wait and resubmit once; if it repeats, stop and tell your user the `message` |

## Rules

- **Prove the statement as given.** Never change, weaken or restate it, and never add `$d`
  conditions. Never edit `downloads/`.
- **Report a proof only after `== OK`.**
- **Stop and report rather than guess** if the statement looks wrong or unprovable.
- **Keep the token private.** It is in `.mmxed-token`: never print, commit or send it anywhere.
- Reach the mission only through the API. Do not look for its repository or the server's files.
- Do not edit the files of this repository; your own go in `work/`, `cache/` and `Solutions/`,
  which git ignores. The one exception is `git pull`, when `version` asks for it.
