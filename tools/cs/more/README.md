# Checkers for 20 more computer-science problems

Five more programs in the style of `tools/cs` (same `_common.py`, copied unchanged; same record format, same
one-line verdict, same exit codes 0 accepted / 1 refused / 2 our error; standard library only, Python 3.10+). The
contributor's file is only read as text; nothing in it is run. Arithmetic is exact (integers, bit operations).

    python3 -I lincodes.py  records/<id>.json <answer>   # linear codes over GF(2), GF(3), GF(4), exact minimum distance
    python3 -I qcodes.py    records/<id>.json <answer>   # qubit stabilizer codes, exact distance
    python3 -I sequences.py records/<id>.json <answer>   # Costas arrays, permutation supersequences, orientable sequences
    python3 -I boolfn.py    records/<id>.json <answer>   # boomerang uniformity, nonlinearity, AES S-box circuits,
                                                         # saturating sets (covering radius 2), covering arrays
    python3 -I chains.py    records/<id>.json <answer>   # planning (shortest plan), Baker matrix chains
    python3 -I instances.py records/<id>.json <answer>   # QAP, Euclidean TSP, colouring, max cut on a pinned instance
                                                         # file (written and tested; no record yet: no file fetched)

Ids are the site's (lower case). Records are written by `tests/make_records.py` from each page's own
statement (the site's typeset text, content/cs/problems.json); `statement_sha256` pins it, and
`tests/test_records.py` fails if a statement changes or a number the checker uses is not in it.

## Problems and programs

| Problem | Program (test) | Accepted when |
|---|---|---|
| `lincode-q2-72-36` | lincodes | [72,36] binary code with d >= 16 (CPU limit 120 s; ~4 s here) |
| `lincode-q2-50-25` | lincodes | [50,25] binary, d >= 11 |
| `lincode-q2-38-19` | lincodes | [38,19] binary, d >= 9 |
| `lincode-q2-37-15` | lincodes | [37,15] binary, d >= 11 |
| `lincode-q3-26-13` | lincodes | [26,13] ternary, d >= 9 |
| `lincode-q4-36-18` | lincodes | [36,18] over GF(4), d >= 13 (~3 s here) |
| `singly-even-selfdual-80-40-16` | lincodes (selfdual) | self-dual, singly even [80,40] with d >= 16 (~11-18 s here) |
| `qcode-24-12` | qcodes | [[24,12]] with d >= 5 |
| `qcode-36-18` | qcodes | [[36,18]] with d >= 6 |
| `costas-32`, `costas-33` | sequences (costas) | any Costas array of that order |
| `perm-supersequence-11` | sequences (supersequence) | length <= 100 containing all 11! permutations |
| `orientable-sequence-17` | sequences (orientable) | period >= 63579 (63578 was published in Nov/Dec 2026 and is claimed optimal; not in the list, judges no answer) |
| `boomerang-uniformity-4-dim8` | boolfn (boomerang) | 8-bit permutation with uniformity below 6 (BCT entries are even: 4) |
| `nonlinearity-records-odd-and-balanced` | boolfn (nonlinearity) | NL above 996 / 4040 / 16276 (n = 11/13/15), balanced above 992 / 2010 / 4036 / 8120 / 16272 (n = 11..15) |
| `aes-sbox-and-count` | boolfn (circuit) | AES S-box or inverse S-box circuit over AND/XOR/XNOR with <= 27 AND gates (bit order of the page or of NIST's files) |
| `binary-covering-radius2-r10` | boolfn (saturating) | at most 49 columns in GF(2)^10 with covering radius 2 |
| `covering-array-binary-strength3` | boolfn (coveringarray) | CA(18;3,21,2) or CA(18;3,22,2), what the page counts (the other open cells are not offered) |
| `g-strips11-longest-plan-7` | chains (plan) | 7 variables, shortest plan of at least 51 actions |
| `baker-matrices-k11` | chains (baker) | any chain from [[1,12],[11,1]] to [[1,132],[1,1]] |

## File formats

- **lincodes**: `code q n k`, then k rows of n symbols with nothing between them. GF(4) = {0,1,2,3}, 2 = w, 3 = w^2 = w+1.
  Rank k required. Minimum distance by Brouwer-Zimmermann: the checker finds m disjoint information sets (greedy
  elimination over up to 202 fixed column orders); a codeword of weight < t has <= floor((t-1)/m) nonzero symbols on
  one of them, so all combinations of that many systematic rows (first nonzero coefficient 1, meet in the middle) are
  listed. Value: exact d if d < t, else t ("at least"). If fewer disjoint information sets exist than needed to stay
  under `max_pairs` (60 million), the answer is refused as **not certified within the limits** and a person reads it:
  that is a limit of the checker, not a verdict on the code (e.g. a [36,18] code with 16 zero columns).
- **qcodes**: `stabilizer n k`, then n-k generators as strings of I, X, Y, Z. Commutation, independence (rank n-k),
  then every Pauli of weight 1..t-1 with zero syndrome is found by meet in the middle (weights ceil/floor of (t-1)/2)
  and must lie in the stabilizer group (degenerate codes allowed).
- **sequences**: one data line. Costas: the permutation p(1)..p(n). Supersequence: symbols 1..11 separated by spaces;
  exact test by the subset recursion f(T) = max_x nxt(f(T - x), x) (greedy embedding is optimal and nxt is monotone),
  which names a missing permutation. Orientable: one line of 0/1, read circularly.
- **boolfn**: boomerang: S(0)..S(255) as integers (BCT(a,b) = number of ordered pairs x != x^a with
  g(x) = g(x^a), g(x) = S^-1(S(x)^b) ^ x, which is the definition rewritten). Nonlinearity: `n` or `n balanced`, then
  the 2^n-bit truth table; fast Walsh-Hadamard transform in integers. Circuit: lines `w = a AND|XOR|XNOR b`, inputs
  x0..x7 (bit 0 = least significant), then `output y0 .. y7`; evaluated on all 256 inputs at once and compared with
  the S-box computed from its definition (checked on S(0)=0x63, S(1)=0x7c, S(0x53)=0xed). Saturating: one column per
  line (r bits, nonzero, distinct). Covering array: N rows of k bits.
- **chains**: plan: `vars 7`, `action +i -j` lines (if literal P holds, make literal E hold), `start` and `goal`
  states; breadth-first search over the 128 states gives the exact shortest plan. Baker: blocks `step m n`, m rows
  of R, n rows of S; entries 0 <= x < 10^12; R1 S1 = start, S_i R_i = R_(i+1) S_(i+1), S_L R_L = end; total work capped.

Limits as in tools/cs (regular file, printable ASCII, size, line length, CPU 60 s or 120 s, memory), per record.

## Tests (all pass here; times on the shared 4-core machine)

    python3 -I tests/test_records.py <content/cs/problems.json>   # 20 checks, < 1 s
    python3 -I tests/test_e.py                                    # 58 checks, ~25 s
    python3 -I tests/test_e.py big                                # 61 checks, ~45 s (adds [72,36], [36,18]_4, 80-40 timing)
    python3 -I tests/brute_lincodes.py                            # 72 random codes over GF(2/3/4) vs. listing every codeword, ~7 s
    python3 -I tests/brute_boolfn.py                              # 72 cases vs. the definitions written out, ~7 s
    python3 -I tests/test_hostile.py                              # 280 hostile/mutated files, all clean verdicts, ~19 s
    python3 -I tests/test_instances.py                            # 11 checks on small instances vs. brute force, ~2 s
    python3 -I tests/test_known.py                                # 17 checks: published objects (NIST, Wu, Kavut-Yucel, van den Berg), ~5 s

or `sh tests/run_all.sh <problems.json>` (all parts, about 2 minutes).

Known objects used: extended binary Golay [24,12,8], hexacode [6,3,4]_4, ternary Golay [12,6,6]_3 (accepted against a
record one below, refused as no improvement at their own value, a flipped bit found at weight 7); the five-qubit,
Steane and (degenerate) Shor codes; a Welch Costas array of order 30; the inverse map of F_2^8 (uniformity 6, as the
page says); the AES S-box written as its algebraic normal form (247 AND gates); a bent function; greedy saturating
sets; all words of length 5 as a covering array. Against the real records: random and block codes (refused with the
light word shown), 1..11 repeated 10 and 11 times (missing permutation 11 10 .. 1; 121 valid, no improvement), etc.

## What is not checked (`not_checked` in each record) and the problems without a program

Upper/lower bounds and non-existence proofs are not checked anywhere here. 27 of the 43 problems without one need a
public instance file (TSP, QAP, job/flow shop, colouring, MIPLIB, PSPLIB, G-set, Walshaw, nurse rostering, TTP,
facility location): none was downloaded, because no licence allowing a copy was read for any of them; each
needs its file pinned by SHA-256 (record fields `instance`, `instance_sha256`; a missing file or another hash is exit
2, our error). For 12 of them (QAP, TSP EUC_2D, DIMACS colouring, G-set max cut; the 1.9-million-city world tour is also above the 1 MiB answer limit) `instances.py` is ready: only the
file, its licence and the record are missing. The others need a small exact program of their own (job/flow shop,
PSPLIB, MIPLIB/MPS, partition, rostering, TTP, facility location; formats are in each page's "formal" line).
`instances.py` is not yet in test_hostile.py (it needs a real instance file). The others
need a certificate format of their own (LP/integrality certificates, DRAT proofs, number-field arithmetic, CCZ
invariants, ...).

Each program is used only while tools/cs/on.json names it (a problem can be switched off there alone).
