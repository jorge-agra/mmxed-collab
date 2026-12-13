# rumm, through tools/prover.py

Rumm applies one tactic at a time to an open goal and shows what is left. A step that fails leaves
the state as it was. Needs `sh scripts/setup.sh rumm`.

```sh
python3 tools/prover.py init <label>                          # h1, h2, ... (hypotheses) and qed (goal)
python3 tools/prover.py apply <label> qed '{ apply ~syl ? ? }'  # cite syl; its hypotheses become goals
python3 tools/prover.py apply <label> s1 '!'                  # close s1 with a hypothesis
python3 tools/prover.py show <label>
python3 tools/prover.py undo <label>
python3 tools/prover.py proof <label>                         # once PROVED: export and check
```

Always put the tactic in single quotes. After each step you get the worksheet, one step per line
as `label:hyps:ref expr`, with `?` for an open goal, then `OPEN: <goals> | UNBOUND:
<metavariables>`. Go on until it prints `PROVED`. `proof` then builds the compressed proof from
the saved state, checks it with both verifiers and saves it in `Solutions/`.

## Tactics

| Tactic | Effect |
|---|---|
| `?` | leave the goal open |
| `!` | close the goal with a hypothesis (h1, h2, ...) |
| `{ apply ~thm T1 T2 ... }` | cite `thm`, proving its hypotheses with T1, T2, ... in the order `mm.py frame` lists them |
| `{ apply ~thm ? with ~vx $ t $ ~cA $ ( B + C ) $ }` | also fix variables of `thm` |
| `{ try T1 T2 ... }` | the first that succeeds |

- Give one tactic per hypothesis of `thm`; a statement without hypotheses is `{ apply ~thm }`.
- `?` and `!` are written bare: `{ ? }` is an error.
- In `with`, a variable is named by its `$f` label: `~wph` is the wff `ph`, `~cA` the class `A`,
  `~vx` the setvar `x`. Values go between `$ ... $`.
- Tactics nest, so a whole branch can go in one step:
  `{ apply ~eqeq2d { apply ~oveq1d { apply ~oveq2 } } }`.

## Metavariables

A variable of the cited statement that the goal does not determine becomes a metavariable: `&W1`
(wff), `&C1` (class), `&S1` (setvar). A later step that fixes it changes it everywhere. The proof
is complete only when none are left.

- If you know the value, fix it at once using `with`. This is nearly always best for the middle
  term of a chain, and for bound variables: `{ apply ~rspcev ? with ~vx $ t $ }`.
- A statement with a bound variable, such as `E. t e. ...`, can leave it as `&S1` even when
  nothing else is open. Name it when you cite the statement: `{ apply ~ellseg with ~vt $ t $ }`.
- A bound variable must respect the statement's `$d` conditions. `init` and `mm.py frame` list
  them; `$d A t` says that `t` may be used with `A`. `FAILED (distinct-variable)` means the
  choice is not allowed. Only the variables in that list can serve; one that a step has already
  eliminated can be used again. If none is left, look for a proof without it. If there is none,
  the statement lacks a `$d` condition: stop and report it.
- On a goal with a metavariable, `!` takes the first hypothesis that fits and does not try others.
  Fix the metavariable first if that is the wrong one.

## Your own tactics

A pattern you use often can become a named tactic in a file of your own, for example
`work/my.rmm`:

```
tactics half () { apply ~syl ? ? }
```

```sh
export RUMM_LIBRARY=work/my.rmm
python3 tools/prover.py apply <label> s3 '{ use half }'
```

Rumm's own library, `.tools/src/rumm/set.rmm`, cannot be loaded this way: it refers to a lemma
that is not in the mission's database. You can copy single tactics from it into your file. The
full language is in `.tools/src/rumm/rumm.md`.
