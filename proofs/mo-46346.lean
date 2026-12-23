import OMAStatements.S_mo_46346

open OMA.S_mo_46346

theorem OMA.solution : type_of% @OMA.S_mo_46346.main := by
  intro K A _ _ _ _ n b
  classical
  have hcoeff (x : Fin n → K) (k : Fin n) :
      b.equivFun ((b.equivFun.symm x) ^ 2) k =
        ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k := by
    rw [pow_two, b.equivFun_symm_apply, Finset.sum_mul]
    simp only [Finset.mul_sum, smul_mul_smul_comm, map_sum, Finset.sum_apply,
      map_smul, Pi.smul_apply, smul_eq_mul]
  constructor
  · intro h x hx
    letI : IsSemisimpleRing A := h
    have hz : (b.equivFun.symm x) ^ 2 = 0 := b.equivFun.injective (by
      ext k
      rw [hcoeff, map_zero]
      exact hx k)
    have hzero : b.equivFun.symm x = 0 := eq_zero_of_pow_eq_zero hz
    exact b.equivFun.symm.injective (by simpa only [map_zero] using hzero)
  · intro h
    letI : IsArtinianRing A := IsArtinianRing.of_finite K A
    letI : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 (by
      intro a ha
      have hz : b.equivFun a = 0 := h (b.equivFun a) (by
        intro k
        rw [← hcoeff, LinearEquiv.symm_apply_apply, ha, map_zero]
        rfl)
      exact b.equivFun.injective (by simpa only [map_zero] using hz))
    exact IsArtinianRing.isSemisimpleRing_of_isReduced A
