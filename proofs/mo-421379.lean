import OMAStatements.S_mo_421379
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hne, hu, hc⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri _ _ _
        _ ≤ (d a a + d x (R a y)) + 0 := by
            rw [hc a y]; exact add_le_add (tensor _ _ _ _) le_rfl
        _ = d x (R a y) := by rw [refl a, zero_add, add_zero]
    · calc d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri _ _ _
        _ ≤ 0 + d (mul a x) y := by
            rw [hu a x]; exact add_le_add le_rfl (hne _ _ _)
        _ = d (mul a x) y := zero_add _
  · intro h
    choose R hR using h
    refine ⟨R, ?_, ?_, ?_⟩
    · intro a y z
      have h0 : d (mul a (R a y)) y = 0 := by rw [hR a y (R a y), refl]
      calc d (R a y) (R a z) = d (mul a (R a y)) z := (hR a z (R a y)).symm
        _ ≤ d (mul a (R a y)) y + d y z := tri _ _ _
        _ = d y z := by rw [h0, zero_add]
    · intro a x
      rw [← hR a (mul a x) x, refl]
    · intro a y
      rw [hR a y (R a y), refl]
