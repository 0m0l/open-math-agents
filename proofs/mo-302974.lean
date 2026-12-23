import OMAStatements.S_mo_302974

open WittVector in
theorem OMA.solution : type_of% @OMA.S_mo_302974.main := by
  intro p hp
  let R := DualNumber (ZMod p)
  have : CharP R p := charP_of_injective_ringHom
    (f := TrivSqZeroExt.inlHom _ _) TrivSqZeroExt.inl_injective p
  let e : R := DualNumber.eps
  have he : e ^ p = 0 := pow_eq_zero_of_le hp.out.two_le (by rw [pow_two]; exact DualNumber.eps_mul_eps)
  refine ⟨R, inferInstance, WittVector.mk p (fun _ => e), fun h => ?_, ?_⟩
  · have := congrArg (fun w : WittVector p R => (w.coeff 0).snd) h
    simp [e] at this
  rw [mul_comm]
  apply WittVector.ext
  intro i
  cases i <;> simp [mul_charP_coeff_zero, mul_charP_coeff_succ, he]
