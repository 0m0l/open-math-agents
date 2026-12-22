import Mathlib

/-!
# Parity of coefficients of the fifth-order mock theta functions f₀ and f₁

Source: https://arxiv.org/abs/2007.03664
Credit: Sudharsan Rajendiran

L. Wang, Parity of coefficients of mock theta functions (arXiv:2007.03664). A power series `g` with
integer coefficients `c(g; n)` is of parity type `(a, 1 - a)` if `c(g; n)` is even with probability
`a` for `n ≥ 0`, i.e. `#{0 ≤ n ≤ N : c(g; n) even} / (N + 1) → a`. Conjecture 1.2 of the paper states
that 19 classical mock theta functions are of parity type `(1/2, 1/2)` and that the 4 functions
`f₀(q)`, `f₁(q)` (fifth order), `2μ(q)` and `λ(q)` (sixth order) are of parity type `(3/4, 1/4)`.

We state the part of the conjecture about Ramanujan's fifth-order mock theta functions
`f₀(q) = ∑_{n ≥ 0} q^{n²} / (-q; q)_n` and `f₁(q) = ∑_{n ≥ 0} q^{n² + n} / (-q; q)_n`, where
`(-q; q)_n = ∏_{j=1}^{n} (1 + q^j)`: both are of parity type `(3/4, 1/4)`. (The `(1/2, 1/2)` part
contains `f(q)` of order 3, whose coefficients are congruent to `p(n)` mod 4, so it contains the
famous open parity problem for the partition function; the sixth-order `μ` and `λ` are not given
by formally convergent series and are omitted.)

Conventions: the series are taken in `PowerSeries ℚ`; the coefficient of `q^N` only involves the
summands with index at most `N`, so we truncate the sum there. Evenness of a rational coefficient
`c` means `c = 2 m` for an integer `m` (all coefficients are integers).
-/

namespace OMA.S_arxiv_2007_03664

open PowerSeries

/-- The `N`-th coefficient of `∑_k q^{e k} / (-q; q)_k`, truncated to `k ≤ N` (exact when `e k ≥ k`). -/
noncomputable def mockCoeff (e : ℕ → ℕ) (N : ℕ) : ℚ :=
  coeff N (∑ k ∈ Finset.range (N + 1),
    (X : PowerSeries ℚ) ^ e k * (∏ j ∈ Finset.Icc 1 k, (1 + (X : PowerSeries ℚ) ^ j))⁻¹)

/-- Coefficients of the fifth-order mock theta function `f₀(q) = ∑ q^{n²} / (-q; q)_n`. -/
noncomputable def f0 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2) N

/-- Coefficients of the fifth-order mock theta function `f₁(q) = ∑ q^{n² + n} / (-q; q)_n`. -/
noncomputable def f1 (N : ℕ) : ℚ := mockCoeff (fun k => k ^ 2 + k) N

open Classical in
/-- `c` has parity type `(a, 1 - a)`: the proportion of `0 ≤ n ≤ N` with `c n` even tends to `a`. -/
def ParityType (c : ℕ → ℚ) (a : ℝ) : Prop :=
  Filter.Tendsto
    (fun N : ℕ => ((((Finset.range (N + 1)).filter (fun n => ∃ m : ℤ, c n = 2 * m)).card : ℝ) /
      ((N : ℝ) + 1)))
    Filter.atTop (nhds a)

theorem main : ParityType f0 (3 / 4) ∧ ParityType f1 (3 / 4) := by
  sorry

end OMA.S_arxiv_2007_03664
