# Audit one open pull request per contributor

This report compares each contributor's earliest open PR with later filings across all branches, including drafts. Ties use the lower PR number. Every PR remains open. The workflow has no enforcement operation, schedule or pull request trigger. It cannot change PRs, move the queue or certify a migration.

## Request a report

1. Review the workflow and policy script on protected upstream main. Leave `OMA_PR_LIMIT_MODE` unset or set it to `off` to skip all jobs. Only `audit` enables a manual run. Cancel existing runs separately when disabling it.
2. Set `OMA_PR_MAINTAINERS` to any additional exempt GitHub logins, separated by commas. Review that list after role or login changes.
3. Set `OMA_PR_LIMIT_MODE=audit`. In Actions, choose **Audit open PRs per contributor**, select main, choose `audit` and start at window `0`. Keep the imported PR field blank.
4. For a known contributor, enter their login in `account`. This skips global discovery. The script reads only that account’s open issues and PRs in creation order, keeping the earliest PR and selecting up to three later filings. Increase the window by one for the next three. Each run starts again at the first page. It stops with an error if 100 pages cannot establish the requested window.

**Leaving account blank performs a full discovery scan but reviews only a sample.** The summary counts open PRs seen, multi-PR user accounts and later filings before exemptions. The review covers at most six accounts with three later filings each, two jobs at a time. Every window repeats the entire inventory scan, about 583 pages for 58,221 open PRs. Use account filters for follow-up. In a stable inventory increasing the window rotates the sample. Openings and edits can shift it. Check explicit holds and unreviewed filings before relying on any result.

Admin and maintain roles and the listed maintainers are exempt. Write access alone is insufficient for exemption. The script rechecks the numeric account, role, earlier open PR, target head and base before reporting excess. Bots and missing users are outside automated review. Unknown roles, inconsistent identities and failures to read permissions need operator review. A failed or partial scan cannot establish compliance.

The workflow checks out only the policy script and optional receipt index from the selected main revision. It uses the installation token with contents and pull requests read access. Only the planning job also has issues read access for the account filter. The only POST is a fixed GraphQL read query. REST reads include the [repository permission lookup](https://docs.github.com/en/rest/collaborators/collaborators#get-repository-permissions-for-a-user). If it fails, stop and check the installation's metadata access and rate budget. No extra token is required by this workflow. Check API usage before repeating a scan.

## Optional comparison with imported receipts

Ordinary audits work without an inventory. Leave both `OMA_PR_LIMIT_LINKS_SHA256` and `OMA_PR_LIMIT_CUTOFF` unset. Math changes, including renamed paths, then remain under review. A late fallback PR may contain files missing from the site.

For import comparisons, use an owner-approved receipt inventory from the separate migration project. This standalone policy does not include a coordinator or database. The coordinator's read-only export is `node tools/hetzner/admin.mjs "$DB" links` in the matching migration checkout on the trusted owner host. Each NDJSON row contains `pr`, `head`, `path`, `seq`, `filed_at` and `url`. Filing time belongs to the individual path and can be later than PR creation. Never include a database, credentials or submitted bodies.

Only use an inventory cleared for publication and independently checked against the source. It must be available as `.github/pr-limit-receipts.ndjson` on protected main. Set both variables to the lowercase SHA-256 of those exact bytes and the inclusive UTC cutoff, for example `2026-12-20T14:00:00Z`. Partial configuration or an incorrect digest stops the audit.

Dispatch `audit-imports` on main with one to five distinct PR numbers in `imported_prs`, for example `123,456`. Keep the account field blank. This checks selected records even for an only PR. Both audit modes enforce the same checks for every indexed target. Each requires an open non-draft PR targeting main, an exact head and path set, and filing times from PR creation through the cutoff. Only added math files or modified proofs qualify. Mixed changes, renamed or removed files, missing receipts and changed heads require reconciliation. A match checks metadata only. It establishes neither proof acceptance nor credit.

Run `python3 -IB tests/test_pr_limit.py` for offline tests with simulated responses.
