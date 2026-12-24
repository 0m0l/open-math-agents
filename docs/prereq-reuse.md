# Reusing compiled prerequisites between checks

Off by default. Repository variable `OMA_PREREQ_REUSE=1` turns it on for the checks that run on GitHub runners
(`batch-check.yml`, `batch-pr.yml`), from each job's next start. Empty or `0`: every check is made as before.

## What it does

A proof of a step imports its chain of merged statements and reductions; a proof of a problem imports that problem's
file. `tools/check.sh` compiles all of them again for every file. With the switch on, `tools/batch_check.sh` keeps the
compiled files on the runner for the length of the job and mounts them, read-only, for the next check that needs exactly
the same ones. `tools/check.sh` is unchanged (so the checking servers' parity with it holds), and it still runs
`lake build`, the statement guard, the compile and the axiom audit on every file.

`tools/prereq_store.py` keeps the store. Storing a module costs about 25 s (its own sandbox, then the replay) and saves
about 9 s at each use, so it is stored only when at least 3 files of the batch or claim, this one included, still need it.
The lanes write that list from the file names (`files_ahead`); it decides what is worth storing and nothing else. A
formal-conjectures file can hold many problems, which the names do not show, so it is also stored the second time a check
needs it. The shards of `batch-check.yml` have no such list and store every module the second time.

## Why a stored module can be trusted

1. **Where it comes from.** The tree the check itself reads (main, and in a batch the files accepted before this one), or the pinned formal-conjectures checkout. Each module is compiled in a
   sandbox of its own, with no network, no submission and nothing writable but that sandbox's own folders. Nothing that
   a submission's check writes is ever read back.
2. **When it is used.** Its key is a SHA-256 over its source, the keys of all it imports, and the environment: the
   formal-conjectures commit, toolchain, lakefile, manifest, prebuilt libraries, `check.sh`, this tool and the machine
   type. A change anywhere in the chain is another key.
3. **Kernel replay.** Before it is stored, `leanchecker` has Lean's kernel check the compiled file's declarations again,
   in a second sandbox that never ran the module's code. A module that fails is not stored.
4. **On disk.** Every file is hashed when stored and every time it is used. Only plain files with the module's own
   names are kept.
5. **Lake still decides.** In the check, `lake build` compares each module's trace with main's sources and compiles
   again whatever does not match.

## What reuse cannot do to a verdict

- **A wrong rejection.** Whatever is not accepted with reuse is checked again in full, and the full verdict is given.
  If the first check took over 14 minutes, there may be
  no time for a second one: the file then gets no verdict and is checked in full next time.
- **A wrong acceptance.** 5% of the checks that reuse something (`OMA_PREREQ_AUDIT`, percent) are also made in full. The
  full check runs first and its verdict is the one given. Set the repository variable `OMA_PREREQ_AUDIT`
  to `100` to require a full check for every reuse candidate. The comparison runs in a separate directory.
  A full check that consumes at least a quarter of the budget or gives no definite answer skips comparison.
  A failed comparison is logged as inconclusive. Neither counts as agreement.
- If the two checks of a file disagree, reuse stops for that job. The log says `STOPPED for this job`, with the
  file and both verdicts, and the run shows a warning. Then set `OMA_PREREQ_REUSE` to `0` and look at that file.
- A check made alone (a second try, a last attempt) and the sampled re-checks of the checking server reuse nothing.
- Time limits, memory kills and faults count as no answer, not as a disagreement.

## Logs

One line after each file's times, for example

```
check reuse: {"modules": 7, "reused": 6, "built": 1, "why": "", "seconds": 21.40}
check reuse: none: {"modules": 1, "reused": 0, "built": 0, "why": "too few files left that need it", "seconds": 0.14}
```

`seconds` is spent before the check and is not in its `wall`.

| Variable | Default | |
|---|---|---|
| `OMA_PREREQ_REUSE` | `0` | `1`: on |
| `OMA_PREREQ_AUDIT` | `5` | percent of the checks with reuse that are also made in full |
| `OMA_PREREQ_FILL` | `200` | seconds one check may spend on what the store lacks, taken off the check's own limit |
| `OMA_PREREQ_STORE` | `/mnt/oma/prereqs` in the workflows | the store; 4 GiB, least recently used modules go first |

## Not covered

- The checking servers (hz1 and the new box) run their own checker, whose code is not in this repository. The gain there
  is larger, because a server keeps its store for weeks and replays every prerequisite on every check.
  `tools/prereq_store.py overlay` only needs a prepared folder and a formal-conjectures checkout, so they could use it.
- `check-proof.yml` checks one file per runner, so there is nothing to reuse.
- The store is not kept between jobs. That would reuse more, but a job would then trust files that another job wrote.
