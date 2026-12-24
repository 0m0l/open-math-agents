import Mathlib

/-!
Source: https://mathoverflow.net/questions/403949
Credit: @Kay0k1

Affine complex line source: joint continuous contraction of the evaluation family to evaluation at zero, fixing constant maps. Compact-open exponential law gives the corresponding deformation; no regular-map claim.
-/

namespace OMA.S_mo_403949

theorem main :
  ∀ (Y : Type) [TopologicalSpace Y],
    ∃ H : ℝ × C(ℂ, Y) × ℂ → Y, Continuous H ∧
    (∀ f z, H (0,f,z) = f 0) ∧ (∀ f z, H (1,f,z) = f z) ∧
    (∀ t y z, H (t, ContinuousMap.const ℂ y, z) = y) := by
  sorry

end OMA.S_mo_403949
