import Mathlib

/-!
Source: https://mathoverflow.net/questions/212619
Credit: @Kay0k1

Finite twist family criterion: a vanishing sum of real root signs forces a positive sign, and the conjugate-inverse identity persists under twisting. Assumes cancellation, not a Hecke root number formula.
-/

namespace OMA.S_mo_212619

theorem main :
  ∀ (G : Type) [Group G] (c : G → G) (L : G →* ℂˣ)
    (S : Finset (G →* ℂˣ)) (W : (G →* ℂˣ) → ℝ),
    W L = -1 → (∀ x, L (c x) = (L x)⁻¹) → S.Nonempty →
    (∀ χ ∈ S, IsOfFinOrder χ ∧ ∀ x, χ (c x) = (χ x)⁻¹) →
    (∀ χ ∈ S, W (L * χ) = -1 ∨ W (L * χ) = 1) →
    (∑ χ ∈ S, W (L * χ)) = 0 →
    ∃ χ ∈ S, χ ≠ 1 ∧ IsOfFinOrder χ ∧ W (L * χ) = 1 ∧
      ∀ x, (L * χ) (c x) = ((L * χ) x)⁻¹ := by
  sorry

end OMA.S_mo_212619
