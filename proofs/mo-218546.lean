import OMAStatements.S_mo_218546

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_218546.main := by
  intro z hz
  have hd : 0 < normSq (1 - z) := by
    apply normSq_pos.mpr
    intro h
    have he : z = 1 := (sub_eq_zero.mp h).symm
    simp [he] at hz
  rw [div_im, ← sub_div]
  apply div_pos _ hd
  simp [mul_im, mul_re]
  rw [normSq_apply] at hz
  nlinarith
