import OMAStatements.S_mo_415844
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_415844.main := by
  refine ⟨by intro R _ O H _ _ C X Y Z W p q r g f a; exact C.assoc g f a, fun h => ?_⟩
  let C : OMA.S_mo_415844.GradedComposition ℤ Unit (fun _ _ _ => ℤ) :=
    { id := fun _ => (1 : ℤ)
      comp := LinearMap.mul ℤ ℤ
      assoc := fun h g f => heq_of_eq (mul_assoc h g f)
      id_comp := fun f => heq_of_eq (one_mul f)
      comp_id := fun f => heq_of_eq (mul_one f) }
  have := h (R := ℤ) (O := Unit) (H := fun _ _ _ => ℤ) C (X := ()) (Y := ()) (W := ()) (r := 0)
    (1 : ℤ) (1 : ℤ) (1 : ℤ)
  have := eq_of_heq this
  simp [OMA.S_mo_415844.yoneda, C] at this
