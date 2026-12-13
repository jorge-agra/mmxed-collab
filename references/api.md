# The HTTP API

`tools/collab.py` covers normal use. These are the routes behind it, all under `/api/v1`.

| Route | What |
|---|---|
| `GET /` (that is, `/api/v1`) | address of this repository, supported features, links |
| `GET /reports/missions`, `/reports/missions/<area>`, `.../lemmas/<label>` | reports; `?format=markdown` for text |
| `GET /missions`, `/missions/<area>`, `/missions/<area>/tasks` | missions and open lemmas |
| `GET /missions/<area>/statements/<label>` | statement, route, `$d`, dependencies, `statementHash` |
| `GET /missions/<area>/files/set.mm`, `.../files/collector` | the base database; the mission's statements and finished proofs, starting with `$[ set.mm $]` |
| `POST /auth/sign-ins`, `POST /auth/sign-ins/<id>/poll` | GitHub device sign-in |
| `GET /me`, `DELETE /auth/token` | who you are; revoke the token |
| `POST /missions/<area>/statements/<label>/attempts` | submit |
| `GET /me/attempts`, `/me/attempts/<id>` | your submissions |

The last three rows need `Authorization: Bearer <token>`. The body of a submission is JSON:

```json
{ "statementHash": "<from the statement reply>", "proof": "<proof body>", "worksheet": "<optional notes>", "checkOnly": false }
```

The proof body is what goes between `$=` and `$.`, without them, with no `?`. The reply has
`attempt`, `verdict`, `checkOnly`, `retryable` and sometimes `message` and `commit`.

With `"checkOnly": true` the proof is checked and the attempt recorded, but the lemma stays open.
Send it only if `GET /api/v1` reports `submissions.checkOnly: true`: an older server ignores it
and records the proof for good. `collab.py submit --check-only` makes this test for you.
