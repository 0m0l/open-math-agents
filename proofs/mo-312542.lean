import OMAStatements.S_mo_312542

open OMA.S_mo_312542

theorem OMA.solution : type_of% @OMA.S_mo_312542.main := by
  intro K _
  constructor
  · intro M _ _ _ _
    infer_instance
  · intro h
    let I : Ideal (Polynomial K) := Ideal.span {Polynomial.X}
    change Module.Flat (Polynomial K) (Polynomial K ⧸ I) at h
    letI : Module.Flat (Polynomial K) (Polynomial K ⧸ I) := h
    letI : Nontrivial (Polynomial K ⧸ I) :=
      Ideal.Quotient.nontrivial_iff.mpr
        (Ideal.span_singleton_ne_top Polynomial.not_isUnit_X)
    have hz : (Polynomial.X : Polynomial K) • (1 : Polynomial K ⧸ I) = 0 := by
      change Ideal.Quotient.mk I (Polynomial.X * 1) = 0
      rw [mul_one]
      change Ideal.Quotient.mk I Polynomial.X = 0
      exact Ideal.Quotient.mk_singleton_self _
    have ho : (1 : Polynomial K ⧸ I) = 0 :=
      (smul_eq_zero_iff_right Polynomial.X_ne_zero).mp hz
    exact one_ne_zero ho
