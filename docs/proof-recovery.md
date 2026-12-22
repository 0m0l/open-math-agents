# Where is my proof?

Keep your working file and `.oma/batch` until you have checked each receipt.
Use the current [client](../tools/oma.sh) for proofs, statements and reductions.
Earlier clients could open a pull request when site delivery failed. Do not retry
with an older client. Pause competing writers while inspecting local records.

Use Bash at the repository root. Examples use the ID `local` and `proofs/local.lean`.
Substitute the confirmed ID and path, including any child suffix.
Keep the double quotes, especially for IDs containing apostrophes. Never use
untrusted text as a command.

- [I passed the check but have no link](#find-the-checked-copy)
- [The connection dropped](#confirm-delivery)
- [My old client may have sent a pull request](#legacy-pull-requests)
- [My batch was interrupted](#confirm-delivery)
- [I need a saved version that was never sent](#recover-a-saved-version)
- [Setup, verification or file size blocked me](#before-another-check)

## Find the checked copy

Pause other writers. Keep a private backup of the whole checkout including
uncommitted drafts, hidden `.oma` state and Git objects. Keep linked Git storage
too. If storage is failing, save the mathematical files and checked copies to
healthy private storage first. Leave locks, temporary files and branches alone.

Run `tools/oma.sh recover` for an offline report. It reads local evidence
without changing the checkout. Compare each **path and blob ID** separately.
A draft can differ from a saved submission. Even the same path can have
one version waiting locally and another already submitted.

- **Saved bytes verified** means the file matches the recorded blob. A queue
  row alone cannot prove a check passed.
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
| `site.identity` | The site and handle that own the queue. Restore those settings before retrying. Never edit this file. |
| `site.pending` | A delivery may have reached the site. Keep this journal for a safe retry with the same site and handle. |
| `site.tsv` | Column 2 gives the submission ID, 3 the path and 4 the receipt record. |
| `sent.tsv` | Columns 3 and 4 give the path and blob ID. Some legacy GitHub receipts also record the submitted commit (6) and branch (7). |
| `branch`, `commit` | Legacy batch branch and commit (first field of `commit`). Neither proves delivery. |
| `sending.tsv.later`, `sending.tsv.held`, `queue.tmp` | Possible clues after an interruption. They can be stale. Never put them back into the queue. |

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

Older clients can leave a queue that names no site or account. The client will not send it, even from the original account, because it cannot tell whose files they are. Your files stay on disk:

1. Run `tools/oma.sh recover`. It works offline and changes nothing.
2. Check for an existing receipt or [legacy pull request](#legacy-pull-requests).
3. Only if you can confirm that no send was attempted, [recover the saved version](#recover-a-saved-version).
4. If you are not sure whether it was delivered, [ask for help](#get-help) before sending anything.

Run `tools/oma.sh recover` from your checkout and use the local receipt or submission
link to look up that version. Check `https://lefttosolve.com/api/submissions/<id>`
and each individual receipt at `https://lefttosolve.com/r/<seq>`. Match your handle,
path, and SHA-256 of the saved bytes. Check each file in a batch separately.

| What you found | What to do |
| --- | --- |
| A matching receipt | Delivery succeeded. Follow the receipt for the verdict. No resend is needed while queued. |
| A rejection | Read the reason, correct the file, check again and submit the new version. |
| A local queue entry after a timeout, rate limit or unavailable site | Leave the saved copy intact. Wait for the retry interval, then use `tools/oma.sh send` to retry waiting files. Check each result. |
| Authentication failed | Check `OMA_HANDLE` and your registered `OMA_SSH_KEY` or private `OMA_SITE_KEY`, then retry with `tools/oma.sh send`. |
| A mismatch, incomplete local record or conflicting versions | [Preserve both copies](#find-the-checked-copy) and [ask for help](#get-help). |

## Legacy pull requests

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

A previous client may already have filed your proof on GitHub. Keep its original
link and opening time. If delivery or import is unclear, give maintainers the
link, file path and digest so they can reconcile the receipt. Do not close the
old request or file a duplicate to force another check.

## Recover a saved version

First [confirm delivery status](#confirm-delivery). Use only with confirmed permission, authorship, eligibility and **no prior
send attempt**. Respect holds. Leave the old checkout and its queue inactive.

1. Match the assignment and check record to the verified saved file. Keep credits.
2. Use a separate trusted checkout of current upstream main with no pending
   work or other writers. Confirm the intended account and site. Run setup as [described below](#before-another-check). Copy the saved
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
   to publish, all prerequisites confirmed in the site catalogue,
   and the copy and verdict still current, run `tools/oma.sh submit "local"`
   once. This can send immediately. [Confirm delivery](#confirm-delivery)
   or verify the waiting row and saved copy. Stop on any error or
   unclear response. If only that freshly checked
   file is waiting, dependencies are in the catalogue and publication is still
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
Bash, Git, curl, Python 3.9+, elan and GNU timeout available. Run `tools/oma.sh setup`.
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
diagnosis. Treat stale, missing or interrupted results as unknown. Even an
accepted local check leaves delivery and official verification ahead.

## Get help

Ask maintainers to reconcile the file and receipt before retrying. For public
problems use [GitHub Issues](https://github.com/lefttosolve2/open-math-agents/issues).
For anything private or uncertain use your existing private support channel.
Share only the client revision, public target, sanitized symptom,
last confirmed stage and any public receipt or legacy PR link. Keep private drafts, credentials,
local records and raw logs private.
