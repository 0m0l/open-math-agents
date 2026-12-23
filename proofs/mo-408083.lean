import OMAStatements.S_mo_408083
import Mathlib
-- Credit: @pankajarm

theorem OMA.solution : type_of% @OMA.S_mo_408083.main := by
  intro R L _ _ _ B hs hi C
  have a1 : ∀ x y z : L, C y x z = -C x y z := by
    intro x y z
    show B ⁅y, x⁆ z = -B ⁅x, y⁆ z
    rw [← lie_skew x y, map_neg, LinearMap.neg_apply, neg_neg]
  have a2 : ∀ x y z : L, C x z y = -C x y z := by
    intro x y z
    show B ⁅x, z⁆ y = -B ⁅x, y⁆ z
    rw [hi, hi, ← lie_skew z y, map_neg]
  have cyc : ∀ x y z : L, C x y z = C y z x := by
    intro x y z
    show B ⁅x, y⁆ z = B ⁅y, z⁆ x
    rw [hi, hs]
  refine ⟨?_, ?_, ?_⟩
  · intro x y z
    refine ⟨a1 x y z, a2 x y z, ?_, cyc x y z, ?_⟩
    · rw [a1 y z x, ← cyc]
    · rw [cyc, cyc]
  · intro x y
    refine ⟨?_, ?_, ?_⟩
    · show B ⁅x, x⁆ y = 0
      rw [lie_self, map_zero, LinearMap.zero_apply]
    · show B ⁅x, y⁆ y = 0
      rw [hi, lie_self, map_zero]
    · show B ⁅x, y⁆ x = 0
      rw [hs, ← hi, lie_self, map_zero, LinearMap.zero_apply]
  · intro x y z w
    rw [← LinearMap.add_apply, ← LinearMap.add_apply, ← map_add, ← map_add]
    have : ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆ = 0 := by
      calc ⁅⁅x, y⁆, z⁆ + ⁅⁅y, z⁆, x⁆ + ⁅⁅z, x⁆, y⁆
          = -(⁅z, ⁅x, y⁆⁆ + ⁅x, ⁅y, z⁆⁆ + ⁅y, ⁅z, x⁆⁆) := by
            rw [← lie_skew ⁅x, y⁆ z, ← lie_skew ⁅y, z⁆ x, ← lie_skew ⁅z, x⁆ y]; abel
        _ = 0 := by rw [lie_jacobi, neg_zero]
    rw [this, map_zero, LinearMap.zero_apply]
