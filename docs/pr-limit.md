# One open pull request per contributor

On the upstream repository, keep a contributor's oldest open pull request across all branches, including drafts. Break filing-time ties by the lower PR number. GitHub users with the admin or maintain role and explicitly listed maintainers are exempt. Bot, deleted, unknown and custom-role identities require manual review. A normal write role alone does not grant an exemption.

## Enable only after migration

1. Merge the reviewed workflow and script to protected upstream main. Leave `OMA_PR_LIMIT_MODE` unset. Stop the old merger, reconcile imported submissions, review exceptions and confirm the new intake is live. Check every receipt against the approved PR inventory and final cutoff. Nothing in this workflow performs migration.
2. On the trusted migration host, export `node tools/hetzner/admin.mjs "$DB" links > receipt-links.ndjson`. It includes public PR numbers, head commits, paths, receipt sequence numbers, filing times and receipt URLs. Review the export for publication. Commit exactly those bytes as `.github/pr-limit-receipts.ndjson` on protected main, without credentials, private database files, or submission bodies. Use `shasum -a 256 receipt-links.ndjson` to obtain the independent pin.
   If the approved inventory contains zero imports, commit the empty file and its independently recorded SHA-256 pin in the same way. All pre-cutoff math PRs remain protected without exact receipts.
3. Set repository Actions variables `OMA_PR_LIMIT_LINKS_SHA256` to that lowercase digest and `OMA_PR_LIMIT_CUTOFF` to the export's **inclusive** UTC cutoff, for example `2026-12-20T14:00:00Z`. Set `OMA_PR_MAINTAINERS` to a comma-separated list of additional GitHub logins. Review it after role or login changes.
4. Set `OMA_PR_LIMIT_MODE=audit` and dispatch the workflow on main. Inspect holds, oldest PR selection and proposed closures. The audit uses the same restricted token as enforcement and sends no state changes. Each author receives a separate job summary for review. Only after reconciliation and review set `OMA_PR_LIMIT_MODE=apply`. Set it to `off` and cancel any in-progress run to pause. Variables are read when a run starts.

A PR opened on or before the cutoff touching proofs, statements or reductions is held unless all such paths have receipts for the same head and original filing time. Renames include the previous path. Incomplete inventories, ambiguous permissions, API failures and missing or changed pins block action. Changed heads need a reconciled replacement export. **New PRs opened after the cutoff are subject to the limit regardless of file type.** Closing a PR does not delete its branch or revoke a receipt. Submit new math files through the site.

## Drain imported PRs separately

This optional operation can close even the oldest or only PR. It never runs in response to an event or schedule. Use the complete reviewed list from `admin.mjs links` and work through it in small groups.

1. Dispatch the workflow on main with operation `audit-imports` and `imported_prs` containing one to five PR numbers, for example `123,456`. Check the job summary for each account, including exact head, receipt count and first receipt link.
2. Check that the corresponding submissions remain accessible. Set `OMA_PR_DRAIN_ENABLED=1` temporarily and use `OMA_PR_LIMIT_MODE=apply`. Dispatch `drain-imports` with the same numbers. Return the drain variable to `0` immediately afterward.
3. Review the summaries. Preserve unresolved PRs for reconciliation. Never treat a closure as proof acceptance.

The drain requires pre-cutoff, open, non-draft PRs targeting main, with the exact imported head, opening time and complete path set. Every file must be a math addition or a modified proof. Mixed changes, renamed or deleted files, unimported heads, unsupported roles and exempt maintainers are held. No wildcard or range is supported. The ordinary limit remains enabled independently.

## Operations

The trusted main workflow reads metadata only. It never checks out or executes contributor code. It uses [read access to repository metadata](https://docs.github.com/en/rest/collaborators/collaborators#get-repository-permissions-for-a-user), read access to issues and contents, and [write access to pull requests](https://docs.github.com/en/rest/pulls/pulls#update-a-pull-request). Protect the workflow, policy script, receipt file and repository variables from unauthorized changes.

GitHub identifies [GITHUB_TOKEN as an installation token](https://docs.github.com/en/actions/concepts/security/github_token). The permission endpoint supports installation tokens with metadata read. A local CLI user's 403 is inconclusive about the Actions installation. Validate a known maintainer and an ordinary user in an audit on upstream. On 403, check repository access, organization restrictions and API limits. If necessary provide `OMA_PR_ROLE_READER` as a repository secret with only upstream metadata read. It is sent exclusively to the collaborator permission GET. A failed authorization check never substitutes an inferred role.

New and reopened PRs targeting main trigger a check for that author. Each account has a distinct [concurrency queue](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency), with up to 100 pending runs. All jobs reread the current state. Every two hours and on manual dispatch, GraphQL cursor pagination enumerates all open PRs without GitHub Search's result cap. Scheduled sweeps rotate through 12 authors at a time with at most two parallel jobs. Each author job pages all of that contributor's open PRs, keeps the oldest and examines up to 20 of the newest extras, with at most three changes per ordinary job. The repository-wide total can change during discovery. Those results only nominate accounts for a separate, complete per-author read. Inconsistent pagination or API errors halt the affected scan. Retry after rate limits reset. Scheduled reconciliation covers skipped events and other target branches. Keep Actions logs and per-account job summaries for the repository's audit retention period.

GitHub provides no atomic conditional close. The script rechecks the head, base, retained PR and permissions before closing. If the returned revision changed or the retained PR or permission check fails after a confirmed close, it attempts to reopen the affected PR and stops. A network failure during a write, a concurrent merge or a failed reopen requires manual review of the logged PR numbers and head commits. Check the current head and event history before reopening an incorrectly closed PR. A closed PR can be reopened in GitHub once the original conflict is resolved.

Run `python3 -IB tests/test_pr_limit.py` for offline tests with simulated responses.
