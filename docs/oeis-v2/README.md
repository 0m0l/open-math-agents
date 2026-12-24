# OEIS finite corrections · version 2

Review these modules as separate, bounded successors. They share one failure mode and one reproducible check. There is no import from the live catalogue. The [baseline](https://github.com/lefttosolve2/open-math-agents/tree/712cd38042e1f6091b60c56973ab8e13923024df) remains the authority for historical statements and proofs. No status, credit, counters, display, or live targets change here.

All sixteen stored prefixes equal the first 200 characters of the comma-joined OEIS data fields. Each cut falls inside one final decimal. The [index](index.json) pins source snapshots and Git blobs. Take the first %O value and concatenate %S, %T and %U in order. All 633 in-scope integers are checked. The other 52 data-field values are outside these versions. OEIS Foundation and the named contributors to each linked entry retain attribution under the [OEIS licence](https://oeis.org/LICENSE). The finite transcriptions restore the cut digits and restrict the domain as shown.

**Reading a module.** Received restates the exact historical definition and target, with the supplied proof tactics under a fresh namespace. A143105 had no root proof on this baseline. Its local parity check is only a comparison witness. Repaired substitutes the final value while preserving historical defaults for the test. The versioned data interface is lookupV2. It returns none outside the interval. finiteV2 and outsideV2 check both behaviors. Scientific correspondence requires a separate argument even if all these theorems pass.

## Twelve surviving targets

Both checked claims are true in these bindings. Their closed biconditional gives no equality of functions. Repaired.checked is the proposed same-shape theorem. Do not transfer a result to other values, horizons or scientific interpretations.

| Module | Interval | Old → new | Proof history | Consequence |
|---|---|---|---|---|
| [A079156](preserved/A079156.lean) | 2–22 | 17199946077 → [1719994607788950](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A079/A079156.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/88275) | Self-equality works for every function. No walk asymptotic or independent order-22 total is inferred. |
| [A101248](preserved/A101248.lean) | 1–50 | 117 → [1172](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A101/A101248.seq) | [SSmurf](https://github.com/lefttosolve2/open-math-agents/pull/98098) | The interval cardinality proof never uses the table. It says nothing about the growth of formula counts. |
| [A111338](preserved/A111338.lean) | 1–62 | 21 → [215](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A111/A111338.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/87749) | Self-membership in the range gives no sorted rank. The separate A111339 recurrence does not import this binding. |
| [A143105](preserved/A143105.lean) | 0–54 | 48 → [489](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A143/A143105.seq) | No merged root proof at baseline | Support g-wimmer’s [#164108](https://github.com/lefttosolve2/open-math-agents/pull/164108). Index 53 is 473. The existing strict bound excludes 54. This check covers its corrected prefix without adopting the separate extension through 55. |
| [A205494](preserved/A205494.lean) | 0–20 | 16457810085983 → [164578100859837](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A205/A205494.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/55424) | Shared table identity at length 21. Do not extend its length or infer the general row conjecture. |
| [A276817](preserved/A276817.lean) | 0–49 | -6 → [-64](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A276/A276817.seq) | [faddat](https://github.com/lefttosolve2/open-math-agents/pull/179216) | Four earlier values survive. Flat 49 is row 6, column 5. The identity requires a separate argument. |
| [A304321](preserved/A304321.lean) | 1–39 | 517011 → [5170118437](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A304/A304321.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/60122) · [NathanNT](https://github.com/lefttosolve2/open-math-agents/pull/126918) | Both values are positive. The old total function also relies on a positive default. No general automata result follows. |
| [A316984](preserved/A316984.lean) | 0–44 | 1270 → [12703](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A316/A316984.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/130681) | Queries at 5 and 18 survive. The exclusion of later occurrences is unresolved, including for 44. See the separate A316973 statement. |
| [A340706](preserved/A340706.lean) | 1–40 | 45 → [457704](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A340/A340706.seq) | [zarnab222-dev](https://github.com/lefttosolve2/open-math-agents/pull/89084) · [astrosumit-051](https://github.com/lefttosolve2/open-math-agents/pull/223951) | Natural nonnegativity survives. No quantitative gap theorem follows. |
| [A347186](preserved/A347186.lean) | 1–52 | 245 → [2450](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A347/A347186.seq) | [faddat](https://github.com/lefttosolve2/open-math-agents/pull/181376) · [astrosumit-051](https://github.com/lefttosolve2/open-math-agents/pull/224774) | Four early areas survive. Keep the positive offset. A347529 addresses different properties of staircases. |
| [A356730](preserved/A356730.lean) | 1–37 | 4 → [49284](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A356/A356730.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/71029) · [astrosumit-051](https://github.com/lefttosolve2/open-math-agents/pull/223960) | Positive replacement preserves the finite test. This gives no general conductor theorem for the plus curve. |
| [A356731](preserved/A356731.lean) | 1–36 | 388 → [3888](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A356/A356731.seq) | [zarnab222-dev](https://github.com/lefttosolve2/open-math-agents/pull/59689) | Shared table identity at length 36. Exclude zero despite natural subtraction in the historical binding. No general minus-curve result. |

## Four new propositions

Changing only the binding makes each received target false. The forward transfer fails and the converse is vacuous. The proposal is successorV2, a bounded endpoint equality with a new proof. At a shared slot the old and new exact numerals are incompatible. As requirements on one table they exclude each other. In particular old membership and the old repeated list exclude the replacement. Do not transfer the old theorem or award a second solve.

| Module | Interval | Old → new | Proof history | Consequence |
|---|---|---|---|---|
| [A006848](successors/A006848.lean) | 0–20 | 33876594618751675 → [33876594618751675611](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A006/A006848.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/87609) | Printed series only. The labelled vertex count differs already at order three. Replace the clipped equality with the new endpoint fact only. |
| [A088753](successors/A088753.lean) | 1–35 | 131 → [13197](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A088/A088753.seq) | [caa1982](https://github.com/lefttosolve2/open-math-agents/pull/85974) · [astrosumit-051](https://github.com/lefttosolve2/open-math-agents/pull/223636) | Slot 35 escapes the old membership list. 131 reaches palindrome 262. The new seed and its infinite avoidance remain conjectural. Rebuilding membership would be another target. |
| [A299285](successors/A299285.lean) | 0–42 | 1 → [13893](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A299/A299285.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/84556) | Add an explicit arm at 42 before the wildcard. The successor concerns this datum alone. A299286 is an independent recurrence. The tea/tca naming conflict remains. |
| [A331940](successors/A331940.lean) | 1–26 | 16164204 → [1616420411](https://github.com/oeis/oeisdata/blob/ee8c2ae176a4248f9cf5012ca3b9170db0c9bfcc/seq/A331/A331940.seq) | [max-otc](https://github.com/lefttosolve2/open-math-agents/pull/85456) · [astrosumit-051](https://github.com/lefttosolve2/open-math-agents/pull/227841) | At n=25 the old RHS still has 16164204. A new endpoint fact does not prove a record rank or the old equality. A rewritten RHS needs its own review. |

Retain the original statement provenance, each linked proof revision and all coauthor trailers including Claude Opus 5.5 on the five astrosumit-051 changes. Links describe history only. No dependent Lean imports or direct reductions were found at the baseline. Recheck open proof submissions, source rows, problem detail, search, exports and every version-specific proof association before any proposed migration. Preserve both versions, route readers by explicit version and retain a way back to the original. Require a separate maintainer and dataset-owner decision. Do not edit the historical record in place.

## Reproduce

Use the repository with full access to the pinned baseline commit. Use Lean 4.33.1 with Mathlib commit 0df444a360eaa60ab8c11dca51a86af692955474 on LEAN_PATH. Commands below use Bash, Python 3.11+, curl and a C11 compiler with assertions enabled. Use a fresh directory for the cache. Input digests are checked before use.

```bash
set -euo pipefail
d=$PWD/docs/oeis-v2
work=$(mktemp -d)
python3 -B "$d/verify.py" "$work"
(cd "$work" && python3 -B "$d/exact.py")
cc -O3 -std=c11 "$d/last.c" -o "$work/last"
(cd "$work" && ./last)
{
  head -3 "$d/preserved/A079156.lean"
  for f in "$d"/{preserved,successors}/*.lean; do tail -n +4 "$f"; done
  tail -n +2 "$d/Models.lean"
} > "$work/Cases.lean"
lean -j2 "$work/Cases.lean"
lean -j2 "$d/Stanley.lean"
```

Expect 186 assumption reports for cases and source models, 27 for the matrix bridge. Check for no axioms beyond propext, Classical.choice and Quot.sound. These are isolated proofs with Mathlib, independent of the project statement placeholder. The C program checks 5,001 supplied rows through an exclusive horizon of 2³¹. That cannot settle an infinite tail. The Python models check 61 coefficients, exact projected moments through order 20 and staircase calculations through 1000. See [mathematical scope](Scope.md) for the analytical arguments.

Separate contexts in the same model family challenged the source readings and calculations with rational vertex enumeration, power-series inversion, frequency counts and geometric layer tests. The evidence rests on the arguments and executable checks. No consensus or novelty claim is implied.
