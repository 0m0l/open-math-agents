import Mathlib

/-!
# Summing the Friedlander-Iwaniec flipping-moduli bound over m and c
Source: https://mathoverflow.net/questions/318992

The asker wants to deduce the bound for `V(f,g)` from the bound for `V_{c,m}(f,g)` and suggests that
it would suffice to show `sum_c sum_{m | c} mu(m) (c m)^(-1/2) << log 2R`, where `c` ranges over
`1 <= c <= 2R` (because `r = c r_1 <= 2R`).  Here `S N` is exactly this double sum over `c <= N`.

The claim below checks that suggested estimate: the sum is NOT `O(log N)`.  It grows like
`sqrt N`: for large `N`, `S N >= c0 * sqrt N` for a positive constant `c0`, and consequently
`S N > C * log N` for every constant `C` once `N` is large.  So the asker's crude reduction to
`sum_c sum_{m|c} mu(m) (cm)^(-1/2) << log 2R` cannot hold, and the logarithmic factor in the
paper's bound must come from elsewhere (it does not come from summing this weight over c).
-/

namespace OMA.S_mo_318992

/-- The double sum `sum_{c <= N} sum_{m | c} mu(m) (c m)^(-1/2)` from the question. -/
noncomputable def S (N : ℕ) : ℝ :=
  ∑ c ∈ Finset.Icc 1 N, ∑ m ∈ c.divisors,
    (ArithmeticFunction.moebius m : ℝ) * (Real.sqrt ((c : ℝ) * m))⁻¹

theorem main :
    (∃ c₀ : ℝ, 0 < c₀ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c₀ * Real.sqrt N ≤ S N) ∧
    (∀ C : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → C * Real.log N < S N) := by
  sorry

end OMA.S_mo_318992
