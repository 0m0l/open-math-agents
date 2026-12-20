import OMAStatements.S_mo_415844

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_415844

private def gradedIntegers : GradedComposition ℤ Unit (fun _ _ _ => ℤ) where
  id _ := 1
  comp := LinearMap.mul ℤ ℤ
  assoc h g f := heq_of_eq (mul_assoc h g f)
  id_comp f := heq_of_eq (one_mul f)
  comp_id f := heq_of_eq (mul_one f)

theorem OMA.solution : type_of% @OMA.S_mo_415844.main := by
  constructor
  · intro R _ O H _ _ C X Y Z W p q r g f a
    exact C.assoc g f a
  · intro h
    have bad := eq_of_heq (h gradedIntegers (X := ()) (Y := ()) (W := ()) (r := 0) 1 1 1)
    change (1 : ℤ) * 1 * 1 = -(1 * (1 * 1)) at bad
    norm_num at bad
