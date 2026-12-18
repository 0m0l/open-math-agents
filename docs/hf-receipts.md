# Reviewing a Hugging Face batch

This is an optional cache for successful Lean checks. It is off. The repository
holds no signer key, credentials, signing service or automated updater.
A Hub log alone cannot produce a cache hit.

## Trust boundary

The normal worker first chooses the PR and verifies the local diff, filing
rules and lint. It asks `tools/hf_gate.py` only for a PR in the HF scope
or hold. Only a new proof or reduction on a complete census can qualify.
The merger still reads the diff and runs its own checks. A failed lookup
continues to the existing remote or sandbox check. A receipt can never
supply a rejection, a file, an author, a target or an axiom declaration.

Adding a reviewer key grants its holder authority to attest to a successful
compile, guard and axiom audit. Keep the signing key outside the worker,
the Hub job and any environment running contributor code. Adding a key
requires a separate reviewed change (see `.github/CODEOWNERS`), shipped
with the HF runner and signer code it relies on and a re-check sample.
Do not configure reuse until the runner, isolation, provenance and
checker parity have been reviewed.
Compare a representative sample against ordinary checks, including invalid
submissions, before allowing any reuse. Never sign from job logs alone.

## One key path

`tools/hf_gate.py` is the only code that can turn a signed HF result into an
acceptance, and it trusts only the keys listed in `tools/hf_trusted_keys.json`
on main (below). The earlier single-key lookup (`tools/hf_receipt.py` with a
trust anchor at `tools/hf_reviewer.pub`) has been removed; adding a file named
`tools/hf_reviewer.pub` has no effect, and `tests/test_batch_check_yml.sh`
fails if that lookup comes back. `BATCH_HF_MODE` defaults to `off`; the gate
acts only with `reuse`.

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
