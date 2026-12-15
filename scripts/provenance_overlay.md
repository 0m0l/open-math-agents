# Review an immutable lean-proofs erratum

This offline utility builds a local review candidate. It never fetches history, edits
Parquet, resolves contributors or publishes. A maintainer must supply a trusted pin
and an independently checked file-level audit. Someone controlling those inputs
can change the result. The utility checks internal consistency, not authenticity.

Run from the repository root with Python 3.10 or later.

```sh
python3 -B -m unittest discover -s tests -p test_provenance_overlay.py -v
python3 -B scripts/provenance_overlay.py pin.json ledger.tsv.gz reviews.jsonl new-directory
```

## Input contract

Use UTF-8. See the [synthetic example](../tests/test_provenance_overlay.py).
All inputs cover one Left-To-Solve/lean-proofs revision and the same
lefttosolve2/open-math-agents source tree. Scope all review decisions to this
exact pin. Reject a partial retrieval. Check shard bytes, disclosure exclusions,
row counts, Git path and body blob against that tree **before** preparing inputs.

* The trusted JSON pin contains integer `schema` 1, Git IDs `dataset_revision`
  and `source_commit`, UTC `cutoff_utc` at second precision ending in Z, ordered
  `shard_sha256` hashes, `classes` mapping each observed status to its positive
  count and raw `ledger_sha256` and `reviews_sha256`. All hashes are lowercase hex.
* The ledger is plain or gzipped unquoted TSV with headers `path`, `blob`, `PR`,
  `status`, `linked_commits`. Other columns are ignored. One row per included
  proof or reduction path. A single cited change can be `exact` (same after-blob),
  `historical` (same path), `statement` (matching statement only) or `other`
  (other delta omitting the path). Only the latter two qualify for this overlay.
  Use `ambiguous` for several change IDs separated by commas and `no_commit`
  when no delta is available. Blank PRs require empty changes and a status of
  `missing_numbered`, `unnumbered`, `unnumbered_after_PR` or `unseen_null`.
  Never treat a title, equal content elsewhere or an unavailable API as proof.
* Reviews contain one JSON line per disputed key with `path`, `blob`,
  `exported_PR` (integer), `cited_change`, `dataset_revision` and `decision` set to
  `withhold`. Verify that the cited change omits this exact path even for a
  batch PR. A blank link establishes neither direct origin nor authorship.

## Using the local copy

Keep the trusted inputs with the candidate. Verify the manifest against the pin,
generator and output hashes. Discard incomplete directories. The overlay contains
only disputed keys and retains the old number for audit. Never display that
number as a source or use it for attribution. Match each row exactly once with
`join(raw, revision, blob, row)` using the independently verified base blob.
Abort on missing or duplicate matches. Pass other records through unchanged.
Honor `allow_pr_author_fallback=false` even for empty credit. Consumers that
ignore this flag cannot safely use the overlay. No replacement is supported.
Keep the advisory with the copy. No release or publisher change is authorized.
