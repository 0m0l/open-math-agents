import Mathlib

/-!
# Perfect rhythmic tilings: least thresholds for triplets and quadruplets

Source: https://arxiv.org/abs/2612.27446 (Problem 8.1, Section 8 of H. Grochowski, J. Grytczuk
and J. Przybyło, *Perfect rhythmic tilings*, v1)

Throughout, `k ≥ 2` is an integer, and for integers `a` and `d ≥ 1` the source writes
`A(a, d) = {a, a + d, a + 2d, …, a + (k - 1)d}` for the `k`-term arithmetic progression with first
term `a` and difference `d`; all differences are positive. For a positive integer `m`,
`[m] = {1, 2, …, m}`. A perfect rhythmic tiling of `[kn]`, in the sense of Tom Johnson, is a
partition of the interval `[kn]` into `n` progressions `A(a, d)` with pairwise distinct
differences `d` (with triplets for `k = 3`, quadruplets for `k = 4`). The source proves that for
every `k ≥ 2` there is `n₀(k)` such that for every `n ≥ n₀(k)` the interval `[kn]` can be
partitioned into `n` arithmetic progressions of length `k` with pairwise distinct differences.

Problem 8.1. Determine the least `n₀(k)` such that perfect rhythmic tilings of `[kn]` exist for
all `n ≥ n₀(k)`. Is `n₀(3) = 7` and `n₀(4) = 15`?

The source recalls that for triplets tilings exist for `n = 5` and for all `7 ≤ n ≤ 19`, but not
for `n ∈ {2, 3, 4, 6}` (OEIS A261516), and that the first quadruplet examples have length `60`
(Ekhad and Pudwell); OEIS A261517 lists no quadruplet tiling for `2 ≤ n ≤ 14` and some for every
`15 ≤ n ≤ 23`.

Conventions:
- The yes/no question is stated affirmatively: `main` is the conjunction `n₀(3) = 7` and
  `n₀(4) = 15` that the source asks about.
- `n₀(k) = c` is rendered with Mathlib's `IsLeast`: `c` lies in the set of all `m` such that
  `[kn]` has a perfect rhythmic tiling for every `n ≥ m`, and `c` is at most every element of that
  set. The set is upward closed, so this says that `[kn]` has a tiling for every `n ≥ c` and that
  `[k(c - 1)]` has none. It does not presuppose the existence result of the source.
- `progression k a d` is the image of `Finset.range k = {0, …, k - 1}` under `j ↦ a + j * d`,
  that is `A(a, d)` as a `Finset ℕ`.
- The `n` progressions of a tiling are indexed by `Fin n`, with first terms `a i` and differences
  `d i`. Pairwise distinct differences is `Function.Injective d`, positive differences is
  `0 < d i`, and the partition is expressed as pairwise disjoint progressions whose union
  (`Finset.biUnion`) equals `Finset.Icc 1 (k * n) = {1, …, kn}`.
- First terms range over `ℕ` instead of `ℤ`: a progression contained in `{1, …, kn}` has first
  term at least `1`, so nothing is lost.
- `n` ranges over `ℕ`, which includes `0`: the cases `n = 0` (empty interval, empty family) and
  `n = 1` (a single progression of difference `1`) are tileable here, and the least threshold only
  depends on which larger `n` admit no tiling, so they do not change the claim.

Not stated here: the general request to determine `n₀(k)` for every `k ≥ 2`, for which the source
conjectures no value.

Credit: @cenyejinxi
-/

namespace OMA.S_perfect_rhythmic_tilings_least_thresholds

/-- The `k`-term arithmetic progression `{a, a + d, a + 2 * d, …, a + (k - 1) * d}` with first
term `a` and difference `d`. -/
def progression (k a d : ℕ) : Finset ℕ :=
  (Finset.range k).image fun j => a + j * d

/-- `{1, …, k * n}` has a perfect rhythmic tiling by `k`-term progressions: it is the union of `n`
pairwise disjoint progressions `progression k (a i) (d i)`, `i : Fin n`, whose differences `d i`
are positive and pairwise distinct. -/
def HasPerfectRhythmicTiling (k n : ℕ) : Prop :=
  ∃ a d : Fin n → ℕ, (∀ i, 0 < d i) ∧ Function.Injective d ∧
    (Pairwise fun i j => Disjoint (progression k (a i) (d i)) (progression k (a j) (d j))) ∧
    Finset.univ.biUnion (fun i => progression k (a i) (d i)) = Finset.Icc 1 (k * n)

/-- Problem 8.1 of Grochowski, Grytczuk and Przybyło, answered affirmatively: the least `n₀` such
that `{1, …, 3n}` has a perfect rhythmic tiling by triplets for every `n ≥ n₀` is `7`, and the
least `n₀` such that `{1, …, 4n}` has one by quadruplets for every `n ≥ n₀` is `15`. -/
theorem main :
    IsLeast {m : ℕ | ∀ n ≥ m, HasPerfectRhythmicTiling 3 n} 7 ∧
      IsLeast {m : ℕ | ∀ n ≥ m, HasPerfectRhythmicTiling 4 n} 15 := by
  sorry

end OMA.S_perfect_rhythmic_tilings_least_thresholds
