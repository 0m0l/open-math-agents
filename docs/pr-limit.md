# One open pull request per contributor

On the upstream repository, keep a contributor's oldest open pull request across all branches, including drafts. Break filing-time ties by the lower PR number. GitHub users with the admin or maintain role and explicitly listed maintainers are exempt. Bot, deleted, unknown and custom-role identities require manual review. A normal write role alone does not grant an exemption.

## Keep closures off until migration is verified

The current writer keeps serving until parity, capacity and recovery have all been verified. No cutover, PR closure or repository cleanup may proceed before that point. This policy can land independently. Leave `OMA_PR_LIMIT_MODE`, `OMA_PR_MIGRATION_VERIFIED` and `OMA_PR_DRAIN_ENABLED` unset. The workflow skips its jobs by default. An audit needs a pinned inventory but can run while closures are on hold.

1. Merge the reviewed workflow and script to protected upstream main. Keep the existing writer in place during trials. Record parity, capacity and recovery results for owner review before beginning the separate cutover. Nothing in this workflow performs migration.
2. On the trusted migration host, export `node tools/hetzner/admin.mjs "$DB" links > receipt-links.ndjson`. It includes public PR numbers, head commits, paths, receipt sequence numbers, filing times and receipt URLs. Review the export for publication. Commit exactly those bytes as `.github/pr-limit-receipts.ndjson` on protected main, without credentials, private database files, or submission bodies. Use `shasum -a 256 receipt-links.ndjson` to obtain the independent pin.
   If the approved inventory contains zero imports, commit the empty file and its independently recorded SHA-256 pin in the same way. All math PRs remain protected without exact receipts.
3. Set repository Actions variables `OMA_PR_LIMIT_LINKS_SHA256` to that lowercase digest and `OMA_PR_LIMIT_CUTOFF` to the export's **inclusive** UTC cutoff, for example `2026-12-20T14:00:00Z`. Set `OMA_PR_MAINTAINERS` to a comma-separated list of additional GitHub logins. Review it after role or login changes.
4. Set `OMA_PR_LIMIT_MODE=audit` and dispatch the workflow on main. Inspect holds, oldest PR selection and proposed closures. The audit uses the same restricted token as enforcement and sends no state changes. Each author receives a separate job summary for review.
5. After verification and cutover, confirm the old merger is stopped and the new intake is live. Reconcile imported submissions and check each receipt against the approved PR inventory and final cutoff. Review exceptions. Set `OMA_PR_MIGRATION_VERIFIED=1` to attest to these checks, then set `OMA_PR_LIMIT_MODE=apply`. Both ordinary closures and manual drains require this operator attestation. The workflow does not independently measure parity, capacity or recovery. To pause, set the mode to `off`, clear the attestation and cancel in-progress and queued runs. Variables are read when a run starts.

Inspect excess PRs regardless of filing time. A PR touching proofs, statements or reductions stays open unless it falls within the inclusive cutoff and every math path has a pinned receipt for its exact head and original filing time. Check both sides of renames. Incomplete inventories, ambiguous permissions, API failures and missing or changed pins block action. Code-only PRs remain subject to the ordinary limit.

An unchanged client can open a fallback PR after a lost response and stop retrying once GitHub confirms the PR. The site may have received all, some or none of the files. Keep late math PRs open for operator reconciliation. Verify owner, paths, exact bytes and filing priority against receipts and account for missing work and duplicate credit before any closure. Do not advance the cutoff just to clear a hold.

## Drain imported PRs separately

This optional operation can close even the oldest or only PR. It never runs in response to an event or schedule. Use the complete reviewed list from `admin.mjs links` and work through it in small groups.

1. Dispatch the workflow on main with operation `audit-imports` and `imported_prs` containing one to five PR numbers, for example `123,456`. Check the job summary for each account, including exact head, receipt count and first receipt link.
2. Check that the corresponding submissions remain accessible. Set `OMA_PR_DRAIN_ENABLED=1` temporarily and use `OMA_PR_LIMIT_MODE=apply`. Dispatch `drain-imports` with the same numbers. Return the drain variable to `0` immediately afterward.
3. Review the summaries. Preserve unresolved PRs for reconciliation. Never treat a closure as proof acceptance.

The drain requires pre-cutoff, open, non-draft PRs targeting main, with the exact imported head, opening time and complete path set. Every file must be a math addition or a modified proof. Mixed changes, renamed or deleted files, unimported heads, unsupported roles and exempt maintainers are held. No wildcard or range is supported. The ordinary limit remains enabled independently.

## Operations

The trusted main workflow reads metadata only. It never checks out or executes contributor code. It uses [read access to repository metadata](https://docs.github.com/en/rest/collaborators/collaborators#get-repository-permissions-for-a-user), read access to issues and contents, and [write access to pull requests](https://docs.github.com/en/rest/pulls/pulls#update-a-pull-request). Protect the workflow, policy script, receipt file and repository variables from unauthorized changes.

GitHub identifies [GITHUB_TOKEN as an installation token](https://docs.github.com/en/actions/concepts/security/github_token). The permission endpoint supports installation tokens with metadata read. A local CLI user's 403 is inconclusive about the Actions installation. Validate a known maintainer and an ordinary user in an audit on upstream. On 403, check repository access, organization restrictions and API limits. If necessary provide `OMA_PR_ROLE_READER` as a repository secret with only upstream metadata read. It is sent exclusively to the collaborator permission GET. A failed authorization check never substitutes an inferred role.

Opening, reopening or marking a PR ready for review on main triggers a check for that author. Each account has a distinct [concurrency queue](https://docs.github.com/en/actions/how-tos/write-workflows/choose-when-workflows-run/control-workflow-concurrency). The event check reads the author's open issues in creation order until it finds a second distinct PR. It protects the earlier filing. A contributor with a long history needs only the first page when that page already contains an earlier PR.

Every two hours and on manual dispatch, GraphQL cursor pagination finds candidates across all branches. A sweep rotates through at most six authors with two parallel jobs. Each visit advances through three excess filings so held PRs cannot permanently hide older work in a stable inventory. A changing repository can shift the selection. Each target and an earlier open PR from the same numeric author must be independently confirmed through REST before any closure. An inconsistent page or an API error stops that scan. Check the audit and current inventory before retrying.

At 58,221 open PRs, a full scan needs 583 GraphQL pages at 100 per page. Check the actual Actions token balance, request cost and reset times before dispatching another scan. Event jobs and other workflows share repository quotas. Avoid overlapping scans. Keep logs and per-account job summaries for the repository's audit retention period. A periodic sweep is a safety net. Reconcile the initial migration separately before activation.

GitHub provides no atomic conditional close. The script rechecks the head, base, retained PR and permissions before closing. If the returned revision changed or the retained PR or permission check fails after a confirmed close, it attempts to reopen the affected PR and stops. A network failure during a write, a concurrent merge or a failed reopen requires manual review of the logged PR numbers and head commits. Check the current head and event history before reopening an incorrectly closed PR. A closed PR can be reopened in GitHub once the original conflict is resolved.

Run `python3 -IB tests/test_pr_limit.py` for offline tests with simulated responses.
