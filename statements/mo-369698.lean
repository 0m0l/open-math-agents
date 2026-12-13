import Mathlib

namespace OMA.S_mo_369698

universe u v

/-!
MathOverflow #369698:
Given a Lie algebra `g` over a field `k` and a Lie subalgebra `h ≤ g`, does there exist a
`g`-representation `V` and a vector `v ∈ V` such that `h = {x ∈ g | ⁅x, v⁆ = 0}` and
`g ⧸ h ≃ₗ[k] ⁅g, v⁆` compatibly with the quotient map and `x ↦ ⁅x, v⁆`?
-/

theorem main :
    ∀ (k : Type u) [Field k] (g : Type v) [LieRing g] [LieAlgebra k g]
      (h : LieSubalgebra k g),
      ∃ (V : Type (max u v)) (_ : AddCommGroup V) (_ : Module k V)
        (_ : LieRingModule g V) (_ : LieModule k g V) (v : V),
        (∀ x : g, x ∈ h ↔ ⁅x, v⁆ = 0) ∧
        ∃ e : (g ⧸ h.toSubmodule) ≃ₗ[k]
            LinearMap.range
              ({ toFun := fun x : g => ⁅x, v⁆
                 map_add' := fun x y => add_lie x y v
                 map_smul' := fun r x => smul_lie r x v } : g →ₗ[k] V),
          ∀ x : g, (e (Submodule.Quotient.mk x) : V) = ⁅x, v⁆ := by
  sorry

end OMA.S_mo_369698
