import OMAStatements.S_mo_370616
import Mathlib

namespace OMA.MO370616

open OMA.S_mo_370616

open OMA.S_mo_370616

theorem main' : 
    ∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L],
      (∀ f : L →ₗ[k] k, (∀ y z : L, f ⁅y, z⁆ = 0) → ∀ x y : L, -f ⁅x, y⁆ = 0) ∧
      (∀ ω : L →ₗ[k] L →ₗ[k] k, (∀ y : L, ω y y = 0) →
        (∀ y z w : L, ω ⁅y, z⁆ w + ω ⁅z, w⁆ y + ω ⁅w, y⁆ z = 0) →
          ∀ x y z : L, -ω ⁅x, y⁆ z - ω y ⁅x, z⁆ = -ω x ⁅y, z⁆)
    := by
  intro k L _ _ _
  refine ⟨fun f hf x y => by rw [hf, neg_zero], fun ω halt hcoc x y z => ?_⟩
  have hskew : ∀ a b : L, ω a b = -ω b a := by
    intro a b
    have h := halt (a + b)
    simp only [map_add, LinearMap.add_apply, halt a, halt b, zero_add, add_zero] at h
    linear_combination h
  have h := hcoc x y z
  rw [hskew ⁅y, z⁆ x, hskew ⁅z, x⁆ y, ← lie_skew z x, map_neg, neg_neg] at h
  linear_combination (-1 : k) * h

end OMA.MO370616

theorem OMA.solution : type_of% @OMA.S_mo_370616.main := by
  exact OMA.MO370616.main'
