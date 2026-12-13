# Where is my proof?

**If a send stopped or its result is unclear, pause.** Even asking for the next
problem can send a waiting batch. Avoid `next`, `submit`, `resubmit` and `send`
until you know what happened. A failed command can leave an open pull request.

This guide covers mathematical proofs with the [repository client](../tools/oma.sh).
Start at the repository root. Examples use the ID `local` and `proofs/local.lean`.
Substitute the confirmed ID and path, including any reduction step suffix.
Keep the double quotes, especially for IDs containing apostrophes. Never use
untrusted text as a command.

- [I passed the check but have no link](#find-the-checked-copy)
- [The connection dropped or a branch already exists](#confirm-delivery)
- [My draft changed or the batch was interrupted](#recover-a-saved-version)
- [Setup, verification, file size or branch naming blocked me](#before-another-check)

## Find the checked copy

Pause other writers. Keep a private backup of the whole checkout including
uncommitted drafts, hidden `.oma` state and Git objects. Keep linked Git storage
too. If storage is failing, save the mathematical files and checked copies to
healthy private storage first. Leave locks, temporary files and branches alone.

If you can query site statistics, `tools/oma.sh status` can show waiting paths
before requesting those statistics. The network request can fail. An empty
display does not prove delivery.

In a private text viewer inspect the following files under `.oma/batch/`.
Count columns from one, separated by tabs. Never run their contents or share
raw records. They can contain private identifiers.

| File | What to look for |
| --- | --- |
| `queue.tsv` | Waiting work. Column 2 is the path, 3 is the checked Git object ID. |
| `sending.tsv` | Same columns. A send may already have reached the remote. |
| `sent.tsv` | A local delivery record. Compare columns 3 and 4 with the path and object ID. Confirm remotely. |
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

## Confirm delivery

With read access, check your account and fork, the exact branch and commit,
the target repository and base, and the proof path **and version** in the PR.
Check open, closed and merged PRs, including batches, and current main. Inspect
the files at the relevant head. A title can omit your ID. A branch alone
proves neither PR creation nor acceptance.

- **Found your exact version?** Do not file again. Follow that file’s official
  verdict, including the per-file batch comment. Merge, mathematical review
  and credit are separate. See [verification](../VERIFY.md).
- **Using site submission?** Confirm a live receipt for your submission and file.
  A shadow receipt still needs a PR. Another author’s receipt cannot confirm yours.
- **Missing reply, changed branch tip, unexplained closure, partial listing or
  mixed results?** Stop. Keep the evidence and ask for help. Never force a push
  or resend the batch to find out. Check each file independently.
- **Only waiting locally?** Confirm your identity, fork and submission channel.
  If every item is intact, authorized and ready, no earlier send is in doubt
  for any path, and you want to publish the entire waiting batch,
  run `tools/oma.sh send` once. Confirm each file again. If a dependency is
  waiting, respect the hold. A skipped file or a successful exit alone is
  insufficient.

## Recover a saved version

Use this only for a stranded copy with **no prior or concurrent delivery**.
If you cannot rule that out, or cannot establish the target, authorship,
eligibility and permission to submit, keep the copies and ask for help.
Do not bypass a hold. Leave the old checkout inactive.

1. Match the original assignment and check record to the exact path and saved
   copy. Keep source credits. In Bash, set `BLOB` manually to the trusted full
   lowercase Git object ID. Never paste a row into a shell. From the old
   checkout, verify the saved file is a regular file and run the following.
   Its output must equal that ID. Stop on any error or mismatch.

   ```bash
   git hash-object --no-filters -- ".oma/batch/files/${BLOB:?set the verified object ID}"
   ```

2. Use a separate trusted checkout of current upstream main with no pending
   work or other writers. Confirm the intended account, fork and submission
   channel. Follow [the setup checks](#before-another-check). Copy the saved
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

4. Start without a previous verdict in the new checkout. Run the fresh check
   below and repeat the comparison immediately before submission. With permission
   to publish and all evidence still current, run `tools/oma.sh submit "local"`
   once. This can send immediately. [Confirm delivery](#confirm-delivery)
   or verify the waiting row and saved copy before sending. Keep the original
   checkout inactive until every path is accounted for.

## Before another check

**File too large?** From a trusted checkout with the correct catalogue and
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

**Verification failed?** Run `tools/oma.sh check "local"` on the intended version
after setup. Require success and a fresh `.oma/verdict.json` naming your exact
relative path in `file` with `verdict` equal to `accepted`. Read the reason for
a rejection and correct the proof. A checker fault calls for setup or resource
diagnosis. Treat stale, missing or interrupted results as unknown. Even an
accepted local check leaves delivery and official verification ahead.

**Invalid branch name?** A long ID can produce an invalid shortened name.
Keep the exact proof path, check for earlier delivery and ask for help with
the public ID and sanitized error. Never rename the theorem or replace a branch.

For help, share only the client revision, public target, sanitized symptom,
last confirmed stage and any public PR link. Keep private drafts, credentials,
local records and raw logs private.
