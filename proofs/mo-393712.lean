import OMAStatements.S_mo_393712

open OMA.S_mo_393712

theorem OMA.solution : type_of% @OMA.S_mo_393712.main := by
  intro G _ _ v hv k ξ η
  refine Eq.trans ?_ (Equiv.sum_comp (Equiv.mulLeft k⁻¹) (fun l => star (ξ l) * η l))
  apply Finset.sum_congr rfl
  intro l _
  have h : star (v (l⁻¹, k)) * v (l⁻¹, k) = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      hv, one_pow, Complex.ofReal_one]
  rw [twistedLeftReg, twistedLeftReg, star_mul, mul_assoc, ← mul_assoc (star (v (l⁻¹, k))),
    h, one_mul]
  rfl
