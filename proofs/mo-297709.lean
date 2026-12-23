import OMAStatements.S_mo_297709

open Matrix ComplexOrder

-- The counterexample of #123916 has diagonal (1, 1/4) and kernel spanned by (1, -2).
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_297709.main) := by
  intro h
  have := h 2 (vecMulVec ![1, 1/2] (star ![1, 1/2]))
    (fun e => by simpa [vecMulVec_apply] using congr($e 0 0))
    ⟨⟨posSemidef_vecMulVec_self_star _, fun i => by fin_cases i <;> norm_num [vecMulVec_apply]⟩, ?_⟩ 1
  · norm_num [vecMulVec_apply] at this
  rintro A hA B hB ⟨t, s, ht, hs, hts, e⟩
  -- Both nonnegative quadratic forms must vanish on the kernel.
  have q := congr(star ![1, -2] ⬝ᵥ ($e *ᵥ ![1, -2]))
  rw [add_mulVec, dotProduct_add, vecMulVec_mulVec] at q
  have a := hA.1.smul ht.le
  have K := (a.dotProduct_mulVec_zero_iff _).1
    ((add_eq_zero_iff_of_nonneg (a.dotProduct_mulVec_nonneg _)
      ((hB.1.smul hs.le).dotProduct_mulVec_nonneg _)).1 (q.trans (by norm_num [dotProduct, map_ofNat]))).1
  rw [smul_mulVec, smul_eq_zero_iff_right ht.ne'] at K
  -- The top left entry saturates its bound. Hermitian symmetry fixes the other entries.
  have d := congr(($e 0 0).re)
  have H := congr($(hA.1.1) 0 1)
  have p := hA.1.diag_nonneg (i := 0)
  simp [funext_iff, Fin.forall_fin_two, vecMulVec_apply,
    Complex.ext_iff, Complex.nonneg_iff] at K d H p
  have : (A 0 0).re = 1 := by nlinarith [hA.2 0, hB.2 0]
  ext i j
  apply Complex.ext <;> fin_cases i <;> fin_cases j <;> norm_num [vecMulVec_apply] <;> linarith
