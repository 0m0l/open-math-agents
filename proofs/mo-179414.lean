import OMAStatements.S_mo_179414

open OMA.S_mo_179414 in
theorem OMA.solution : type_of% @OMA.S_mo_179414.main := by
  intro b c d h
  have h0 : (q b c d).re = 0 := rfl
  have h1 : (q b c d).imI = b := rfl
  have h2 : (q b c d).imJ = c := rfl
  have h3 : (q b c d).imK = d := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext <;> simp [h0, h1, h2, h3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
      Quaternion.imK_one] <;> first | ring1 | linear_combination h | linear_combination -h
  · intro z w
    ext <;> simp [φ, h0, h1, h2, h3, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;>
      first
        | ring1
        | linear_combination (z.im * w.im) * h
        | linear_combination (-(z.im * w.im)) * h
  · ext <;> simp [φ]
  · intro z hz
    have hz2 : z.re * z.re + z.im * z.im = 1 := by
      have := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at this
      linarith
    rw [Quaternion.normSq_def']
    simp [φ, h0, h1, h2, h3]
    linear_combination (z.im ^ 2) * h + hz2
