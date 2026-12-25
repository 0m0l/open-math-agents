import Mathlib

/-!
Source: https://mathoverflow.net/questions/339867
Credit: @Kay0k1

Finite jump clock estimate in a weighted sample model: pairwise orthogonal centered clock errors with second moments bounded by C times jump fourth moments give the same mean-square bound for the total clock error. No embedding existence claim.
-/

namespace OMA.S_mo_339867

theorem main :
  ∀ (Ω J : Type) [Fintype Ω] [Fintype J] (p : Ω → ℝ) (e Δ : J → Ω → ℝ) (C : ℝ),
    (∀ i j, i ≠ j → ∑ w, p w * (e i w * e j w) = 0) →
    (∀ i, ∑ w, p w * (e i w)^2 ≤ C * ∑ w, p w * (Δ i w)^4) →
    ∑ w, p w * (∑ i, e i w)^2 ≤ C * ∑ i, ∑ w, p w * (Δ i w)^4 := by
  sorry

end OMA.S_mo_339867
