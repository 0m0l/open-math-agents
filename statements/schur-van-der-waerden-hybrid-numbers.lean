import Mathlib

/-!
# Schur-van der Waerden hybrid numbers: is SW(t) polynomially bounded?

Source: https://lefttosolve.com/p/schur-van-der-waerden-hybrid-numbers (the Question of the
community proposal posed by Kevin Buehler, text CC BY-SA 4.0; the proposal lists Schur's paper
https://eudml.org/doc/145475 as its first reference)

For an integer `t ≥ 2`, let `SW(t)` be the least positive integer `N` such that every red/blue
colouring of `{1, …, N}` contains either
- red `x, y, z` with `x + y = z` (the case `x = y` is allowed), or
- a blue `t`-term arithmetic progression (common difference at least `1`).

The source notes that `SW(t)` is well defined, `SW(t) ≤ 2 w(t; 2)` where `w(t; 2)` is the classical
two-colour van der Waerden number, and that `SW(2) = 4`.

Question. Are there constants `C > 0` and `k > 0` such that `SW(t) ≤ C t^k` for all integers
`t ≥ 2`?

Conventions:
- The yes/no question is stated in the affirmative, as it is asked: a polynomial upper bound
  exists. The source conjectures neither answer; a disproof of `main` answers it in the negative.
- `t`, `N` and the points coloured are natural numbers; `{1, …, N}` is `Finset.Icc 1 N`, so `0` is
  never a point and every Schur triple has `x, y ≥ 1`.
- A red/blue colouring of `{1, …, N}` is given by its set `R ⊆ Finset.Icc 1 N` of red points; the
  blue points are `Finset.Icc 1 N \ R`. Every colouring arises from exactly one such `R`.
- A red Schur triple is `x, y, z ∈ R` with `x + y = z`. The variables `x` and `y` range
  independently, so `x = y` is allowed; `z` differs from `x` and `y` automatically.
- A blue `t`-term arithmetic progression is `a, a + d, …, a + (t - 1) d`, that is the terms
  `a + i * d` for `i < t`, with common difference `d ≥ 1`, all of them in `Finset.Icc 1 N \ R`.
- `C` and `k` are real numbers and `t ^ k` is the real power `Real.rpow` of the cast `(t : ℝ)`,
  whose base is at least `2`, so no junk value of `rpow` arises.
- `SW(t) ≤ C t^k` is stated as: some positive `N` with `N ≤ C t^k` forces the pattern
  (`Forces t N`). Since `SW(t)` is the least positive `N` with `Forces t N`, the two are
  equivalent. This form asserts that such an `N` exists instead of going through an `sInf`, whose
  junk value `sInf ∅ = 0` would satisfy the bound vacuously.
- The cutoff `t ≥ 2` and the strict positivity of `C` and `k` are those of the source.

Not stated here: the certified values `SW(3), …, SW(12)`, the bound `SW(13) ≥ 350` and the lower
bounds `SW(t) ≥ p (t - 1) + 1` and `SW(t) ≥ (3/2 - o(1)) t^2`, which the source gives as known
results and evidence, not as part of the question.

Credit: @cenyejinxi
-/

namespace OMA.S_schur_van_der_waerden_hybrid_numbers

/-- `R` contains a Schur triple: `x, y, z ∈ R` with `x + y = z`, where `x = y` is allowed. -/
def HasSchurTriple (R : Finset ℕ) : Prop :=
  ∃ x ∈ R, ∃ y ∈ R, ∃ z ∈ R, x + y = z

/-- `B` contains a `t`-term arithmetic progression `a, a + d, …, a + (t - 1) d` with common
difference `d ≥ 1`. -/
def HasAP (B : Finset ℕ) (t : ℕ) : Prop :=
  ∃ a d : ℕ, 1 ≤ d ∧ ∀ i < t, a + i * d ∈ B

/-- `N` forces the pattern for `t`: every red/blue colouring of `{1, …, N}`, given by its set `R`
of red points (the blue points being `Finset.Icc 1 N \ R`), has a red Schur triple or a blue
`t`-term arithmetic progression. `SW(t)` is the least positive `N` with this property. -/
def Forces (t N : ℕ) : Prop :=
  ∀ R : Finset ℕ, R ⊆ Finset.Icc 1 N → HasSchurTriple R ∨ HasAP (Finset.Icc 1 N \ R) t

/-- There are real constants `C > 0` and `k > 0` such that for every integer `t ≥ 2` some
positive `N ≤ C t^k` forces the pattern, that is `SW(t) ≤ C t^k`. -/
theorem main :
    ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ t : ℕ, 2 ≤ t →
      ∃ N : ℕ, 0 < N ∧ Forces t N ∧ (N : ℝ) ≤ C * (t : ℝ) ^ k := by
  sorry

end OMA.S_schur_van_der_waerden_hybrid_numbers
