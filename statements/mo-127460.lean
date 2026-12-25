import Mathlib

/-!
Source: https://mathoverflow.net/questions/127460
Credit: @Kay0k1

Square-zero nonunital algebra V: compute the one-vertex Ext loop parameters via two-dimensional self-extensions of the trivial module. Upper triangular actions indexed by linear forms satisfy the product law and split exactly for the zero form.
-/

namespace OMA.S_mo_127460

theorem main :
  ∀ (V : Type) [AddCommGroup V] [Module ℝ V] (φ : V →ₗ[ℝ] ℝ),
    let act := fun (v : V) (x : ℝ × ℝ) => (φ v * x.2, (0 : ℝ))
    (∀ v w x, act v (act w x) = act 0 x) ∧
    ((∃ x : ℝ × ℝ, x.2 = 1 ∧ ∀ v, act v x = 0) ↔ φ = 0) := by
  sorry

end OMA.S_mo_127460
