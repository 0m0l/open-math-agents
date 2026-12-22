# Reviewing a Hugging Face batch

This is an optional cache for successful Lean checks. It is off. This change
includes no reviewer key, credentials, signing service or automated updater.
A Hub log alone cannot produce a cache hit.

## Trust boundary

The normal worker first chooses the PR and verifies the local diff, filing
rules and lint. It looks up a receipt only after the existing early cache
misses. Only a new proof or reduction on a complete census can qualify.
The merger still reads the diff and runs its own checks. A failed lookup
continues to the existing remote or sandbox check. A receipt can never
supply a rejection, a file, an author, a target or an axiom declaration.

Adding a reviewer key grants its holder authority to attest to a successful
compile, guard and axiom audit. Keep the signing key outside the worker,
the Hub job and any environment running contributor code. Adding a key
requires a separate reviewed change. Do not configure reuse until the
runner, isolation, provenance and checker parity have been reviewed.
Compare a representative sample against ordinary checks, including invalid
submissions, before allowing any reuse. Never sign from job logs alone.

## Receipt format

The reviewer independently checks the exact tooling, catalogue, statements,
reductions and Formal Conjectures revision used by the job. The reviewer
also verifies the immutable job and runner IDs, the positive and negative
controls, each PR head, file, content digest, successful compile, guard and
axiom checks and absence of sorry, faults or timeouts. Omit any uncertain
entry. A signature attests to all of those facts.

The signed message is the exact UTF-8 JSON byte sequence with these fields.

| Field | Value |
| --- | --- |
| schema | lefttosolve2/open-math-agents/hf-lean/v1 |
| issued, expires | Integer Unix times, valid for at most six hours |
| job | Hugging Face job ID, 24 lowercase hex characters |
| runner | Reviewed runner commit, 40 lowercase hex characters |
| parity | reviewed |
| checks | The ordered array `["compile","guard","axioms"]` |
| accepted | 1 to 500 unique lowercase SHA-256 fingerprints |

Each fingerprint is SHA-256 over the following fields in order. Encode in
UTF-8 and terminate every field with a newline, including the last one.

1. Schema, decimal PR number, full PR head SHA, exact relative path and SHA-256 of the unmodified submission bytes.
2. Git tree IDs for tools, data, statements and reductions on the checked main commit.
3. Full Formal Conjectures commit SHA.

Use one field per line. See `tools/hf_receipt.py` for the worker implementation.
This deliberately invalidates all entries when any of those trusted trees
changes. A new proof elsewhere need not invalidate the batch. Never reuse
a result across changes to the execution environment outside these trees.
Revoke the key and stop the worker before such a change.

## Configuration after review

The trust anchor is the 32-byte Ed25519 public key in hexadecimal at
`tools/hf_reviewer.pub` on main. The repository variable `BATCH_HF_RECEIPT`
contains the standard Base64 message, one dot and the standard Base64 detached
Ed25519 signature, with no whitespace and at most 48,000 characters in total.
There is no network fetch in the lookup. The manifest contains hashes and
provenance only. Treat it as visible to workflow processes.

The variable `BATCH_HF_MODE` defaults to `off`. With `observe`, a match is
logged and the ordinary check still runs. With `reuse`, a verified match
reuses the acceptance and keeps the metadata from the current local lint.
Set the mode to `off` to stop new workers using the cache. Active workers
keep their startup environment until they finish. An expired receipt always
misses. The tests generate temporary keys and exercise both paths with
`bash tests/test_batch_check_yml.sh`.

## Campaign signer keys

A campaign for `tools/hf_gate.py` names one witness and one reviewer public
key. The gate uses them only when `tools/hf_trusted_keys.json` on main lists
each key for its role:

```json
{"schema": "lts/hf-trusted-keys/1",
 "witness": [{"key": "<base64 DER Ed25519 public key>", "not_after": 1800000000}],
 "reviewer": [{"key": "<base64 DER Ed25519 public key>"}]}
```

`not_after` is optional. A key is refused from that Unix time on. A key may
not appear twice or under both roles, and no other field is accepted. The
file ships empty, so every campaign receipt is refused. Adding, rotating or
removing a key is a separate reviewed change to main. Pinning a campaign
with a repository variable cannot add a key.

A worker reads main when it starts. A busy batch-check shard can keep an
older list until its run ends (up to 45 min), so to revoke a key at once,
remove it on main and then cancel the running batch-check jobs.
