# hz1 signed verdict, v1

hz1's verdict is final. A verdict signed by hz1 and checked by the site puts a file into the site's ledger, in the
`accepted` state, before any GitHub commit. main then mirrors the accepted files in bulk. This page is the contract
that hz1 implements. The site's side is `lib/hz1verdict.ts`, `app/api/verdict/hz1/route.ts` and `lib/submitstore.ts`
(`hz1*`). The switch `OMA_HZ1_VERDICT` is off by default.

## What hz1 signs

One verdict is signed for each file, using **Ed25519** (RFC 8032, pure, no prehash).

```
envelope  = {"kid": <key id>, "payload": <base64url, no padding, of the payload's UTF-8 JSON bytes>, "sig": <base64url, no padding, 64-byte signature>}
signed    = ASCII bytes of  "oma-hz1-verdict-v1." + envelope.payload      (the base64url text exactly as sent)
```

The site verifies the signature over these exact bytes and then parses JSON from the decoded payload. No JSON
canonicalization is needed. The verdict's identity is `digest` = sha256 hex of the decoded payload bytes. The ledger
stores it, and the land audit quotes it.

The payload has the following fields. All are required unless marked optional. Unknown fields are ignored.

| field | type | meaning |
|---|---|---|
| `v` | `1` | version |
| `typ` | `"oma.hz1.verdict"` | domain separation inside the payload |
| `kid` | string `[A-Za-z0-9._-]{1,64}` | the signing key. Must equal `envelope.kid` |
| `job` | string ≤128 | hz1's job id (for its logs and timings) |
| `receipt` | integer > 0 | the site receipt number (`seq`) the file was submitted under: the manifest `id` the runner sent |
| `path` | `(statements\|reductions\|proofs)/<name>.lean` | the file's path |
| `sha256` | 64 hex | sha256 of the exact bytes checked |
| `git_blob` | 40 hex | `git hash-object` of the same bytes |
| `main` | 40 hex | the commit of main the file was checked against (imports and prerequisites) |
| `env` | `{lean, mathlib, image, check}` strings ≤200 | toolchain pin: `lean-toolchain` contents, Mathlib rev, container image digest, sha256 of the `tools/check.sh` used |
| `verdict` | `"accepted"` \| `"rejected"` | the check's result |
| `reason` | string ≤300, optional | for a rejection |
| `started_at`, `finished_at`, `issued_at` | ISO-8601 UTC, `Z` | check start and end, and signing time |
| `elapsed_ms` | integer ≥ 0 | check wall time |
| `queue_ms` | integer ≥ 0, optional | time spent queued |
| `nonce` | 16-64 lower hex | makes every signature unique |

## Site checks, in order

1. `kid` is in `OMA_HZ1_KEYS` and not revoked. The signature verifies. The payload is well formed, and its `kid`
   matches the envelope's.
2. `issued_at` is inside the key's `[nbf, exp]` window, no more than 5 minutes in the future, and no more than 7 days
   old.
3. `env` equals one entry of `OMA_HZ1_ENVS` field by field. If that list is empty, every verdict is refused.
4. The receipt exists and is **claimed**. Its path, sha256 and git blob equal the verdict's. The site hashes its own
   copy of the bytes again.
5. The ledger rules are checked in D1, with one serializer per path (see below). If they pass, the receipt moves to
   `accepted`.

The site only records accepted verdicts. Rejections still travel through the job's report to `/api/queue`.

## Ledger rules

These rules reuse the order logic that already exists:

* **Filing order.** The verdict waits (`wait_earlier_filing`, retry) while an earlier receipt on the same path is
  queued or claimed. This is the order of `earliestOutstandingAll` in `lib/submitstore.ts`. Only claimed receipts are
  accepted, so the claim's own deferrals have already run (earlier open PR or batch, filed-early prerequisite hold).
* **First per path.** The first accepted file is the path's head (`sub_path_head`). A statement or reduction that is
  already accepted or already on main is rejected (`already_on_main`).
* **Shortest proof.** A later proof replaces the head only if it passes `isShorter` from `lib/mainindex.ts` (5% and 20
  characters, as in `tools/prooflen.py`) against the shorter of the head and main's copy. Otherwise it is rejected
  (`not_shorter`).
* **Duplicate.** If the same bytes at the same path are already claimed by an earlier receipt (`sub_taken`), already
  accepted or already on main, the verdict is rejected (`duplicate`).
* **Prerequisite.** The prerequisite comes from `prerequisiteOf` in `lib/prereq.ts`. A catalogue problem's statement
  is exempt. The prerequisite must be on main (the `main_files` index) or accepted, or the verdict waits
  (`wait_prerequisite`, retry).

Serializer: the decision is made from one consistent read. The write is one D1 transaction guarded by `sub_guard`
row 3. The guard checks again that the receipt is still claimed, that no earlier receipt on the path is undecided,
that the receipt has no verdict yet, that the prerequisite is present, and that the path's head is the one the
decision read (compare-and-set). If any check fails, nothing is written and the route reads and decides again. Writes
to one path therefore happen one after the other, and different paths never wait on each other. The 035 publisher's
`eligible()` (Postgres, cross-lane) is not reached from D1. Cross-lane order comes from the claim's deferrals, as
explained above.

## Credit

Every receipt is credited at most once. The ledger key is the receipt link `/r/<seq>#<path>`, which `oma_verdict2`
upserts by `pr_url`. Once recorded, the receipt's credit is `ok` and is never touched again.

* `OMA_HZ1_CREDIT=held` (the default): the credit is `held` with a due time that never comes, so the existing `owed()`
  sweep never sends it. The land audit (`land-audit.yml`, OIDC) posts
  `{action:"audit", results:[{seq, digest, outcome}]}`. `passed` records the credit, scored at the acceptance time.
  `mismatch` keeps the credit held for good. The audit's result is set once and never changes.
  `{action:"retry_credits"}` retries credits that the ledger has not recorded yet.
* `OMA_HZ1_CREDIT=at_once`: the credit is recorded at acceptance. A later mismatch is reported only. No path ever
  removes points.
* The mirror (`mirrorAccepted`) moves rows from `accepted` to `landed` with the mirror's commit and leaves the credit
  as it is.

## Keys and rotation

`OMA_HZ1_KEYS` = `{"<kid>": {"key": "<base64url raw 32-byte public key>", "nbf": ISO, "exp": ISO, "revoked": bool}}`.
It holds public keys only. The private key never leaves hz1.

* **Rotate.** Add the new kid with `nbf` set to now, then start signing with it. Set the old key's `exp` to the
  switch-over time. Its earlier verdicts keep verifying for replays, and any newer verdict it signs is refused
  (`outside_key_window`).
* **Compromise.** Set `revoked: true`. All of that key's verdicts are refused from then on. Verdicts already accepted
  keep their ledger rows, which name the kid. In held mode, credit for them is released only by a passing land audit.
* Use one key per hz1 host. Record the kid on every row.

## Not yet done

* hz1 signing (Julian's side).
* The runner relaying the signed verdicts (`tools/site_batch_remote.sh` posts `{verdicts:[...]}`).
* The land audit posting its results by digest.
* The mirror endpoint that calls `mirrorAccepted`.
