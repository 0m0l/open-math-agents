import OMAStatements.S_mo_421379
import Mathlib

open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_421379.main := by
  intro X d mul e refl tri tensor assoc unit
  constructor
  · rintro ⟨R, hR1, hR2, hR3⟩ a y
    refine ⟨R a y, fun x => le_antisymm ?_ ?_⟩
    · calc d (mul a x) y ≤ d (mul a x) (mul a (R a y)) + d (mul a (R a y)) y := tri _ _ _
        _ ≤ (d a a + d x (R a y)) + 0 := add_le_add (tensor _ _ _ _) (hR3 a y).le
        _ = d x (R a y) := by rw [refl, zero_add, add_zero]
    · calc d x (R a y) ≤ d x (R a (mul a x)) + d (R a (mul a x)) (R a y) := tri _ _ _
        _ ≤ 0 + d (mul a x) y := add_le_add (hR2 a x).le (hR1 _ _ _)
        _ = d (mul a x) y := zero_add _
  · intro h
    choose R hR using h
    refine ⟨R, fun a y z => ?_, fun a x => ?_, fun a y => ?_⟩
    · rw [← hR a z (R a y)]
      calc d (mul a (R a y)) z ≤ d (mul a (R a y)) y + d y z := tri _ _ _
        _ = 0 + d y z := by rw [hR a y (R a y), refl]
        _ = d y z := zero_add _
    · rw [← hR a (mul a x) x, refl]
    · rw [hR a y (R a y), refl]
