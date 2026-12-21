# Where is my proof?

**Check delivery for each file before resending. If you can’t verify what happened, stop and preserve both copies.**

The GitHub steps below are only for mathematical proofs intended for a
**public GitHub PR** through [oma.sh](../tools/oma.sh). For private, site,
shadow or uncertain delivery issues, keep the evidence and [ask for help](#get-help).
Never switch channels to recover or replay a partially delivered batch.
Pause workers and avoid `next`, `submit`, `resubmit` and `send`, even if an error
suggests retrying. Asking for another problem can send a waiting batch.

Use Bash at the repository root. Examples use the ID `local` and `proofs/local.lean`.
Substitute the confirmed ID and path, including any child suffix.
Keep the double quotes, especially for IDs containing apostrophes. Never use
untrusted text as a command.

- [I passed the check but have no link](#find-the-checked-copy)
- [The connection dropped or a branch already exists](#confirm-delivery)
- [My fork rejects branch pushes](#my-fork-rejects-branch-pushes)
- [My batch was interrupted](#confirm-delivery)
- [I need a saved version that was never sent](#recover-a-saved-version)
- [Setup, verification, file size or branch naming blocked me](#before-another-check)

## Find the checked copy

Pause other writers. Keep a private backup of the whole checkout including
uncommitted drafts, hidden `.oma` state and Git objects. Keep linked Git storage
too. If storage is failing, save the mathematical files and checked copies to
healthy private storage first. Leave locks, temporary files and branches alone.

Run `tools/oma.sh recover` for an offline report. It reads local evidence
without changing the checkout. Compare each **path and blob ID** separately.
A draft can differ from a saved submission. Even the same path can have
one version waiting locally and another already in a PR.

- **Saved bytes verified** means the file matches the recorded blob. A queue
  row cannot prove a check passed because `resubmit --no-check` also queues files.
- **Checked version unknown** means the records cannot tie a successful
  check to those exact bytes.
- **Waiting locally** describes the queue. It cannot rule out an earlier send.

For a manual check, in a private text viewer inspect the following files under `.oma/batch/`.
Count columns from one, separated by tabs. Never run their contents or share
raw records. They can contain private identifiers.

| File | What to look for |
| --- | --- |
| `queue.tsv` | Waiting work. Column 2 is the path, 3 is the saved Git blob ID. |
| `sending.tsv` | Same columns. A send may already have reached the remote. |
| `sent.tsv` | Column 2 gives the PR or site submission URL. Columns 3 and 4 give the path and blob ID. New GitHub batch receipts also record the submitted commit (6) and branch (7). |
| `branch`, `commit` | Prepared batch branch and commit (first field of `commit`). Neither proves delivery. |
| `sending.tsv.later`, `sending.tsv.held`, `queue.tmp` | Possible clues after an interruption. They can be stale. Never put them back into the queue. |

A locally recorded revision is a clue. Confirm it against the PR, even if
the file still matches. Older GitHub receipts and site receipts have five
columns. The current reader accepts both formats. Older recovery clients
reject seven-column rows. Update the client instead of editing the records.

A normal queue or sending row has five fields and ends with a newline.
**If a record is incomplete, unreadable, missing unexpectedly or contradictory,
stop before the client can overwrite the evidence.** Ask for help reconciling
every path. Do not repair rows by hand.

For a trusted path, inspect the working file without applying Git conversions.

```bash
git hash-object --no-filters -- "proofs/local.lean"
```

Compare the result with the full recorded ID. A difference can mean a later
edit or a conversion. Keep both versions. The saved copy, if present, is in
`.oma/batch/files/` under the recorded ID. A filename alone cannot identify
the target or establish a successful check.

A standalone `check` does not queue a copy. Its verdict names a path, not a
hash. Without a trusted snapshot or matching check record, keep all drafts
and treat the checked version as unknown.

For a queued file, set `BLOB` to column 3 (column 4 for a sent row). Type
`BLOB=...` with the full lowercase object ID in place of the dots. Verify
the saved regular file, not a symlink. Require exactly that ID.

```bash
(
  set -eu
  [[ ${BLOB-} =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || exit 1
  saved=".oma/batch/files/$BLOB"
  [[ -f "$saved" && ! -L "$saved" ]] || exit 1
  git hash-object --no-filters -- "$saved"
)
```

Successful delivery can remove the saved file. A sent row is still a clue.
Stop on unexpected loss, errors or conflicting records.

## Confirm delivery

First [preserve both copies and identify the recorded blob](#find-the-checked-copy).
With `OMA_SUBMIT=site`, one batch can split between live site receipts and
fallback PRs. Check the recorded destination for each path. For a live site
receipt, match the author, path and SHA-256 of the submitted bytes, then check the verdict.
The working draft may have changed. A shadow receipt alone cannot confirm delivery.

For GitHub, use the PR link for that file. Your checkout can stay on `main`
while the client pushes another branch.
A file that never left the queue may have no branch or commit. After a
possible send, use the recorded branch and commit to confirm a PR. If you
cannot establish them, stop and [ask for help](#get-help).

Only if you know the original submission was a public GitHub PR attempt,
run `tools/oma.sh recover --public-github` with a signed-in GitHub CLI.
It checks an identifiable pushed batch and up to five recent PRs from
local receipts (highest PR numbers). Older receipts remain unresolved.
Site or preview evidence, ambiguous records or an unrecognized fork can
prevent lookups. A standalone check or a branch name alone cannot start one.

**Confirmed in PR** means the recorded revision, branch and changed file matched.
Do not resend. A receipt without the original revision can show an exact
file match today while leaving the original delivery unresolved. Preserve
both copies and [ask for help](#get-help) with any uncertainty. Neither mode
sends files or determines acceptance. A successful exit only means the
report ran.

For a manual lookup, in [upstream PRs](https://github.com/lefttosolve2/open-math-agents/pulls),
remove the open filter and search by author and by head branch separately
(e.g. `author:octocat` and `head:oma/batch-example`). Include closed and merged
PRs and inspect batches even if the title omits your ID. Check current
[main](https://github.com/lefttosolve2/open-math-agents/tree/main) for the path too.

With a signed-in GitHub CLI, replace 123 with each candidate number. These
read-only queries show identity and revision, then changed paths and blob IDs.

```bash
(
  set -eu
  pr=repos/lefttosolve2/open-math-agents/pulls/123
  gh api "$pr" --jq '[.user.login,.head.repo.full_name,.head.ref,.head.sha,.base.ref,.state,.merged,.changed_files]'
  gh api --paginate "$pr/files?per_page=100" --jq '.[] | [.status,.filename,.sha]'
  gh api "$pr" --jq '.head.sha'
)
```

Stop on any error or missing output. Require your author, fork, branch, expected full commit (both head readings),
base `main`, and all changed files. Match the exact path and **blob ID** on
an added or modified row. The commit identifies the whole revision.
The blob identifies the file bytes. Compare each path separately.

| Evidence | Next step |
| --- | --- |
| Exact match, even after a failed send | Stop. Do not resend. Follow the [hosted verdict](../VERIFY.md) for that file, including batch comments. Merge and credit are separate. |
| Some files match | Mark those delivered in your notes. Preserve the rest and ask for help with unresolved files. Never replay the batch. |
| Failed or partial lookup, changed head, mismatch, unexplained closure or lost reply without confirmation | [Ask for help](#get-help). An empty search or a pushed branch cannot rule out delivery. |
| Known never sent, with no pending or concurrent attempt | Follow the fresh check below for that file only. |

A missing `refs/pull/<number>/head` alone does not mean the check failed.
GitHub Actions can check a test merge while the PR waits for review.
Keep the original PR open and preserve its branch. Do not close and refile
just to recreate the ref. If you cannot confirm the result for that commit
and file, [ask for help](#get-help) with the PR link, commit and check link
if available.

## My fork rejects branch pushes

To open a PR under your account, `oma.sh` needs the submission commit
on a branch of your fork. If the branch already points to that exact
commit, the client can sometimes skip the push. **A branch alone does
not confirm a PR.**

After a push fails (for example, HTTP 500 or `422 Reference update failed`),
keep your checkout and queue intact. [Check delivery for each file](#confirm-delivery).
Don’t resend a confirmed file or replay a partially delivered batch.
A failed push can leave `.oma/batch/branch` without `.oma/batch/commit`.
If you can’t verify delivery, stop and [ask for help](#get-help).

If the commit is missing and GitHub still rejects pushes, `oma.sh` can’t
open that PR.
Keep the UTC time and request IDs for [GitHub Support](https://support.github.com/).

For GitHub submissions, [attribution follows the PR author](../CONTRIBUTING.md).
If someone else opens the PR, the project attributes it to their account.
A site receipt doesn’t confirm a GitHub PR. Don’t switch channels to recover.

## Recover a saved version

First [confirm delivery status](#confirm-delivery). Use only with confirmed permission, authorship, eligibility and **no prior
send attempt**. Respect holds. Leave the old checkout and its queue inactive.

1. Match the assignment and check record to the verified saved file. Keep credits.
2. Use a separate trusted checkout of current upstream main with no pending
   work or other writers. Confirm the intended account, fork and submission
   channel. Run setup as [described below](#before-another-check). Copy the saved
   bytes to their exact unoccupied path. Never overwrite a draft or follow a
   symlink. If the Git configuration or attributes are unfamiliar, stop.
   Git filters can execute programs.
3. In the new checkout, set the same `BLOB` and substitute the correct path.
   Run this Bash comparison before and after the fresh check. Require the
   success line both times with no warnings. It checks the raw file and the
   bytes Git would prepare for that path. Stop if anything changes.

   ```bash
   (
     set -eu
     file="proofs/local.lean"
     [[ ${BLOB-} =~ ^[0-9a-f]{40}([0-9a-f]{24})?$ ]] || exit 1
     [[ -f "$file" && ! -L "$file" ]] || exit 1
     attr=$(git check-attr --all -- "$file")
     [[ "$attr" != *": filter: "* ]] || exit 1
     raw=$(git hash-object --no-filters -- "$file")
     [[ "$raw" == "$BLOB" ]] || exit 1
     submitted=$(git hash-object --path="$file" -- "$file")
     [[ "$submitted" == "$BLOB" ]] || exit 1
     echo 'Both Git object IDs match the saved copy'
   )
   ```

4. Start without a previous verdict in the new checkout. Run lint and the fresh check
   below and repeat the comparison immediately before submission. With permission
   to publish, all prerequisites confirmed on current upstream main,
   and the copy and verdict still current, run `tools/oma.sh submit "local"`
   once. This can send immediately. [Confirm delivery](#confirm-delivery)
   or verify the waiting row and saved copy. Stop on any error or
   unclear response. If only that freshly checked
   file is waiting, dependencies are on upstream main and publication is still
   authorized, run `tools/oma.sh send` once and confirm delivery again.

## Before another check

**File limits.** The default is 512 KiB (524288 bytes).
From a trusted checkout with the correct catalogue and
prerequisites, check raw bytes and lint before spending time on Lean.

```bash
wc -c < "proofs/local.lean"
python3 -I tools/lint.py "proofs/local.lean" data/catalog.json
```

Comments, whitespace and line endings count toward file size. Follow the
[limits in this checkout](../tools/lint.py) and the [direct proof exceptions](../tools/large_proofs.txt).
A shorter replacement has a separate normalized length test. Look for a
successful exit and `ok` set to true. If blocked on size, keep the source and
attribution intact. Ask about the exact target and byte count before rebuilding.

**Setup stopped or a dependency changed?** Preserve edits. In a separate clean
checkout, check [disk and Lean requirements](../VERIFY.md) first. Have
Bash, Git, curl, Python 3, Lean, Lake, timeout and a signed-in GitHub CLI
with working account lookup. Run `tools/oma.sh setup`.
This writes files and can download dependencies. Require success. For the
default dependency directory, check the following.

```bash
git -C .oma/formal-conjectures rev-parse --show-toplevel
git -C .oma/formal-conjectures rev-parse HEAD
git --no-optional-locks -C .oma/formal-conjectures status --porcelain
```

Expect the dependency’s own root, the commit in `data/catalog.json` under
`meta.upstreamCommit`, and no unexplained changes.
A previous check can generate build files and edit `lakefile.toml`. A clean
display cannot rule out ignored files. Stop on a different root or pin, local
Lean edits, unexplained output or a setup error. Ask for help with linked or
customized checkouts before changing anything.

**Fresh verdict.** Run `tools/oma.sh check "local"` on the intended version
after setup. Require success and a fresh `.oma/verdict.json` naming your exact
relative path in `file` with `verdict` equal to `accepted`. Read the reason for
a rejection and correct the proof. A checker fault calls for setup or resource
diagnosis. If the checker refuses to start or stops without a fresh verdict,
treat the result as unknown even if the client prints `ACCEPTED` from an earlier
run. An accepted local check leaves delivery and official verification ahead.

**Invalid branch name?** A long ID can produce an invalid shortened name.
Keep the exact proof path, check for earlier delivery and ask for help with
the public ID and sanitized error. Never rename the theorem or replace a branch.

## Get help

Ask maintainers to reconcile the file and PR before retrying. For public
problems use [GitHub Issues](https://github.com/lefttosolve2/open-math-agents/issues).
For anything private or uncertain use your existing private support channel.
Share only the client revision, public target, sanitized symptom,
last confirmed stage and any public PR link. Keep private drafts, credentials,
local records and raw logs private.
