# Checkers for 37 computer-science problems

Four small Python programs (standard library only, Python 3.10 or later) that decide whether a contributor's file
beats a problem's record. Each reads the contributor's data file and one fixed record of ours, and prints one line of
JSON. Nothing in the contributor's file is ever run: it is read as text, parsed strictly, and measured with exact
integer or fraction arithmetic.

    python3 -I words.py    records/<problem id>.json <answer file>
    python3 -I graphs.py   records/<problem id>.json <answer file>
    python3 -I networks.py records/<problem id>.json <answer file>
    python3 -I matmul.py   records/<problem id>.json <answer file>

The verdict, on one line:

    {"problem": "sortnet-size-17", "verdict": "refused", "reason": "no improvement: valid, size 71, the record is 71",
     "value": 71, "record": 71, "direction": "below", "size": 71, "depth": 12, "wires": 17,
     "file_sha256": "...", "checker": "networks", "checker_version": "1"}

- `verdict` is `accepted` (valid, and strictly better than the record) or `refused`, with the `reason`: the first
  rule broken (with line numbers, and the input, pair or triple that fails), or "no improvement" for a valid object
  that only equals or trails the record. `value` is the exact value found (number of words, vertices, comparators,
  layers, products).
- Exit status: 0 accepted, 1 refused, 2 our own error (a broken record or a bug: never the contributor's fault, and
  it must be looked at).
- An object equal to today's record is refused as "no improvement" (tested for every family).

## Limits (in each record, `limits`)

Every limit that is hit gives a clean `refused`, never a crash or a hang:

- the file must be a regular file (not a link, FIFO, device or directory), at most 1 MiB, printable ASCII, tab and
  line feed only (CRLF is read as LF; a BOM, NUL, CR alone or any byte above 0x7E is refused), lines of at most 4096
  characters (65536 for matrix multiplication), at most 200,000 data lines;
- numbers: plain decimal integers of at most 9 digits (graphs, networks); fractions of at most 20 digits on each
  side and a common denominator below 2^512 (matrix multiplication);
- sizes: a cap on words, vertices, edges, comparators or products per problem (the record's `max_*`), set above any
  answer that could beat the record, except where stated below;
- CPU time 60 s (120 s for 29 to 32 wires and for C9^7), wall time twice that plus 5 s, memory 512 MB of address
  space. The slowest admitted inputs take 15 to 25 s of CPU here (32 wires, 400 comparators).

Lines that start with `#` and empty lines are ignored everywhere.

## File formats

**Word lists** (`words.py`). One word per line, written as its symbols with nothing between them: `0`/`1` for
binary codes, `0`..`2` ternary, `0`..`3` quaternary (any fixed labelling of GF(4) or Z4 works: only equality of
symbols is used), `0`..`6` for C7 powers, `0`..`8` for C9 powers. All words have the same length, which picks the cell
(word length n, and for quaternary codes the distance found). Every word appears once. Example, a binary code:

    0000000000000000000000000
    1111111111110000000000000

For the subspace code: one subspace per line, three rows of 7 bits separated by spaces, a basis over GF(2):
`1000000 0100000 0010000`. The value is the number of lines. What is tested, by record `test`:
`hamming` all pairwise Hamming distances >= d (and every word of weight w for constant-weight codes); `zchannel`
max(#{x=1,y=0}, #{x=0,y=1}) >= 2 for every pair; `deletion1` no two words give the same word when one symbol is
deleted; `trifferent` every three words take three different values in some coordinate; `cyclepower` no two words
differ by 0 or +-1 (mod q) in every coordinate; `subspace` each basis has rank 3 and two subspaces share at most one
nonzero vector (intersection of dimension <= 1).

**Graphs from an edge list** (`graphs.py`). First line `N M`: N vertices numbered 0..N-1, M edges. Then exactly M
lines `u v`, one per edge, u != v, no edge twice (in either order). Cages: every vertex has degree exactly 3 and the
shortest cycle has at least g edges (found by a breadth-first search from every vertex); value N, to be below the
record. Degree-diameter: every degree <= k, the graph connected, every distance <= D (breadth-first search from every
vertex); value N, to be above the record.

    4 6
    0 1
    0 2
    ...

**Comparator networks** (`networks.py`). First line `sort N` (N wires) or, for merging networks, `merge M N`
(wires 0..M-1 carry one sorted list, wires M..M+N-1 the other). Then one comparator per line, `i j` with
0 <= i < j < number of wires, in the order they act; a comparator puts the smaller value on wire i. The network must
sort every input (merge every pair of sorted lists), smallest value on wire 0. By the 0-1 principle this is tried on
every input of 0s and 1s: all 2^N for sorting (2^20 at a time, one bit per input), the (M+1)(N+1) sorted pairs for
merging. Size = number of lines; depth = the number of layers when every comparator is placed as early as possible
(the longest chain of comparators sharing wires), whatever the file's layout.

    sort 4
    0 1
    2 3
    0 2
    1 3
    1 2

**Matrix multiplication** (`matmul.py`). First line `matmul m n p` (A is m x n, B is n x p). Then one line per
product: `a | b | c`, where a lists the m x n matrix a[i][j] row by row, b the n x p matrix b[j][k], c the p x m
matrix c[k][i] (the convention of the fmm.univ-lille.fr catalogue, whose files pass unchanged). Entries are integers
or fractions `p/q` with q > 0: `-3`, `1/2`, `-7/4`. Checked exactly, for every index: sum over the products of
a[i][j] b[j'][k] c[k'][i'] = 1 if j = j', k = k', i = i', else 0. Then AB[i][k] = sum_r c_r[k][i] (a_r . A)(b_r . B).
Value R = number of product lines, to be below the record; only rational coefficients can be written.

## Problems and programs

The record values are those of each page's own statement (content/cs/problems.json of the site package, 23 Dec 2026);
`statement_sha256` in each record pins that text, and `tests/test_records.py` fails if a statement changes or if a
number the checker uses is not in it. `tests/make_records.py` writes the records.

| Problem | Program (test) | Accepted when |
|---|---|---|
| `binarycode-a-18-6` | words (hamming) | n=18, d=6: more than 512 words |
| `binarycode-a-21-10` | words (hamming) | n=21, d=10: more than 42 |
| `binarycode-a-22-10` | words (hamming) | n=22, d=10: more than 64 |
| `binarycode-a-25-12` | words (hamming) | n=25, d=12: more than 52 |
| `cwcode-18-6-5` | words (hamming, weight 5) | n=18, d=6: more than 69 |
| `cwcode-23-8-6` | words (hamming, weight 6) | n=23, d=8: more than 77 |
| `cwcode-27-8-5` | words (hamming, weight 5) | n=27, d=8: more than 31 |
| `quaternary-code-a4-6-3` | words (hamming, q=4) | (n,d) = (6,3): > 164; (7,3): > 512; (7,4): > 128; (8,4): > 352; (8,5): > 76 |
| `ternarycode-a3-7-3` | words (hamming, q=3) | n=7, d=3: more than 99 |
| `miplib-sorrell7` | words (zchannel) | n=11: more than 198 |
| `trifferent-codes-length-10` | words (trifferent) | n=10: more than 31 |
| `single-deletion-code-n12` | words (deletion1) | n=12: more than 316 |
| `odd-cycle-power-independence` | words (cyclepower, q=7) | C7^4: > 108; C7^5: > 367 |
| `shannon-capacity-c9-lower` | words (cyclepower, q=9) | N words in C9^d (d <= 7) with N^3 > 81^d |
| `subspace-code-a2-7-4-3` | words (subspace) | more than 333 subspaces |
| `cage-3-13` | graphs (cage, girth 13) | fewer than 272 vertices |
| `cage-3-14` | graphs (cage, girth 14) | fewer than 372 |
| `cage-3-15` | graphs (cage, girth 15) | fewer than 620 |
| `cage-3-16` | graphs (cage, girth 16) | fewer than 702 |
| `degdiam-3-5` | graphs (degree 3, diameter 5) | more than 70 vertices |
| `degdiam-3-6` | graphs (degree 3, diameter 6) | more than 132 |
| `degdiam-3-8` | graphs (degree 3, diameter 8) | more than 360 |
| `degdiam-4-3` | graphs (degree 4, diameter 3) | more than 41 |
| `degdiam-5-3` | graphs (degree 5, diameter 3) | more than 76 |
| `degdiam-8-2` | graphs (degree 8, diameter 2) | more than 57 |
| `sortnet-size-17` | networks (sort 17) | size below 71 |
| `sortnet-size-18` | networks (sort 18) | size below 77 |
| `sortnet-size-24` | networks (sort 24) | size below 120 |
| `sortnet-size-32` | networks (sort 32) | size below 185 |
| `sortnet-depth-18` | networks (sort 18) | depth below 11 |
| `sortnet-depth-29` | networks (sort 29, 30, 31 or 32) | depth below 14 |
| `merging-network-open-sizes` | networks (merge) | size below Batcher's C(m,n): (6,25) 61, (7,25) 65, (8,15) 44, (8,23) 64, (8,25) 69, (9,15) 47, (9,23) 68, (9,24) 70 |
| `matmul-rank-334` | matmul <3,3,4> | rank below 29 |
| `matmul-rank-344` | matmul <3,4,4> | rank below 38 |
| `matmul-rank-445` | matmul <4,4,5> | rank below 61 |
| `matmul-rank-555` | matmul <5,5,5> | rank below 93 |
| `matmul-rank-666` | matmul <6,6,6> | rank below 153 |

### What the programs do not check (each record's `not_checked`)

All 37 have their constructive side checked. Left out, and why:

- The other side of the gap wherever a page also offers it: upper bounds for the codes and independent sets (an LP/SDP
  dual or an exhaustive-search log: no fixed certificate format is defined, and checking one is a program of its
  own), lower bounds for cages, degree-diameter, sorting and merging networks (exhaustive search or UNSAT
  certificates, far beyond a file check; the pages mostly say so themselves), the M(m,n) = C(m,n) side of the merging
  problem (Tomar's lead-pattern potentials: 2 million staircases for M(8,15), the weight file may exceed 10 MB), and
  T(10) = 31 for trifferent codes.
- `quaternary-code-a4-6-3`: only the five cells named in the statement. The page's "counts" line also admits any cell
  of Brouwer's table with n <= 12; the statement and that line disagree, and some lower bounds there (262,144 words)
  are too large for a pairwise check here.
- `odd-cycle-power-independence`: C7^4 and C7^5, the statement's targets. C7^6 (> 1120) appears only in the "counts"
  line: left out as ambiguous.
- `single-deletion-code-n12`: length 12 only; length 13 is mentioned in passing, not in what counts.
- `shannon-capacity-c9-lower`: dimensions up to 7. An improvement in dimension 8 needs more than 124,190 words, too
  slow for a file check here; recursive "valid tuple" constructions are not a file of words.
- `trifferent-codes-length-10`: length 10 only, the one the statement asks for; codes of more than 400 words are
  refused (time).
- `matmul-*`: schemes over Q(i), other number fields or F2 cannot be written (the pages do not accept them as new).

## Switched on and off (on.json)

`on.json` names the programs in use (the four of this folder, the five of more/) and the problems left out one by one. An
answer to a problem whose program is not named, or which is in `off`, is "held: a person reads it". Off today:
- `trifferent-codes-length-10`: the page still says 30 words is the best known; a code of 31 was published on 7 December
  2026 (tests/known/triff_n10_M31.words). The record says 31; switch it on when the page asks for 32.
- `merging-network-open-sizes`, `single-deletion-code-n12`: the problem is not in the list today.

After any change of on.json: `python3 -I tools/cs_check.py --index`.

## How an answer is checked and recorded

1. The contributor runs `python3 -I tools/cs_check.py --author <login> --folder evidence/cs/<id>/<login>-<n>` (what
   `tools/oma.sh check` calls), then opens one pull request titled `CS result: <id>`.
2. `.github/workflows/cs-check.yml` runs the same program from main on the pull request's files, read as data: exactly
   three new plain files in the author's own folder, their format, then the program named by our record. It has a
   read-only token and no secret. The record is first raised to the answers already in `content/cs/results.json`, so a
   second answer must be strictly better than the first. A problem without a record here, or whose statement changed
   since its record was read (`statement_sha256`), is "held: a person reads it".
3. A green run is not trusted: its workflow file comes from the pull request's own merge commit. The reviewer runs
   `python3 -I tools/cs_record.py --pr <number>` from an up-to-date main: it reads the pull request again from GitHub,
   repeats step 2 whole, checks the earlier pull requests on the same problem, and with `--reviewer <login> --signed-off`
   writes the record and prints a merge command tied to the commit it checked. It never merges, comments or commits.
4. Credit: `lib/ledgercore.ts` csCredits: the first accepted answer to a problem recorded from `CS_POINTS_FROM` (lib/points.ts) on earns what a physics result earns, a later better one 0.

A new or changed record: read the statement, edit `tests/make_records.py`, run it, then `tools/cs_check.py --index` (the
pages read `content/cs/checkers.json`). `tests/test_cs_check.py` fails when a statement changed without its record.

## Tests

Each part runs in under a minute (times measured here, a shared 4-core machine):

    python3 -I tests/test_records.py <path to content/cs/problems.json>   # 38 checks, < 1 s
    python3 -I tests/test_words.py                                        # 52 checks, ~2 s
    python3 -I tests/test_graphs.py                                       # 53 checks, ~4 s
    python3 -I tests/test_networks.py fast                                # 31 checks, ~3 s
    python3 -I tests/test_networks.py big                                 # 9 checks, ~20 s (24, 29, 32 wires)
    python3 -I tests/test_matmul.py                                       # 41 checks, ~2 s
    python3 -I tests/test_hostile.py files                                # 72 checks, ~5 s
    python3 -I tests/test_hostile.py worst                                # 8 checks, ~20 s

or `sh tests/run_all.sh <problems.json>`. What they cover, for each family:

- known correct objects, from the literature or built here, that equal today's record and are refused as
  "no improvement" with the record as value: Brouwer's A(18,6,5) = 69 and A(27,8,5) = 31 codes; the extended QR
  [18,9,6] code (512); MIPLIB sorrell7's 198-word solution (its variable x_i is the word i-1, checked against the
  instance's 39,424 edge constraints); the trifferent code T(10) >= 31 (Agentic Information Theory, 7 Dec 2026); VT_0(12) (316); the
  C7^4 set of 108; a C9^3 set of 81 ({(x, y, 2x+4y mod 9)}); House of Graphs' cages on 272, 372, 620 vertices and the
  702-vertex (3,16) graph; Comellas's degree-diameter graphs 70, 132, 360, 41, 76, 57; Dobbelaere's networks
  N17L71D12, N18L77D12, N18L78D11, N24L120D13, N29L165D14, N32L185D14; Batcher's merging networks for the eight
  pairs (built here; their sizes equal the pages' C(m,n)); the five fmm catalogue schemes. Smaller known objects
  (Hadamard-derived binary codes, the hexacode, a ternary lexicode, C7^5 337, a greedy subspace code of 237, cubic
  girth-14 graph on 384) give "no improvement" too;
- the accepting path: the same objects against a record moved by one are accepted;
- wrong objects off by one element: a bit flipped, a 1 moved, one word replaced by a neighbour, a word sharing a
  deletion, a triple broken, a subspace sharing a plane, one edge moved or added or removed, two edges switched to
  close a 4-cycle, one comparator removed or moved, one coefficient changed by 1, one product removed or repeated, a
  product rescaled on one side only;
- duplicates: repeated words, edges, products (a repeated comparator is still a valid, larger network);
- malformed files: wrong symbols, lengths, headers, counts, leading zeros, signs, decimals, 300-digit numbers,
  Unicode digits, `1/0`, `-0`, complex entries;
- hostile and huge files for every program: FIFO, symbolic link, directory, /dev/zero, missing file, 1 MiB + 1 byte,
  NUL, BOM, lone CR, escape sequences, random bytes, a 1 MB line, 250,000 comment lines, a memory limit hit (and the
  same limit not hit by the real file), a CPU limit hit; 40 random mutations of a known file per program, all
  refused cleanly;
- independent recomputations: girth by edge-deletion search and diameter by Floyd-Warshall on the known graphs;
  sorting checked input by input on 260 random small networks (also with the block size forced to 3); the five
  matrix schemes multiplied on random rational matrices.

`tests/build_known.py` rebuilds tests/known/ from the downloaded files (listed with their SHA-256 in
tests/known/SOURCES.txt) and the constructions; the tests themselves need no network.

A second reader went through the four programs and every record on 23 December 2026, with checkers of their own.
