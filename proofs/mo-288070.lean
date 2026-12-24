import OMAStatements.S_mo_288070

open LaurentPolynomial OMA.S_mo_288070

theorem OMA.solution : type_of% @OMA.S_mo_288070.main := by
  have hC_pos : ∀ c : ℂ, IsPosLaurent (C c) := by
    intro c n hn
    rw [LaurentPolynomial.C_apply, if_neg (by omega)]
  have hC_neg : ∀ c : ℂ, IsNegLaurent (C c) := by
    intro c n hn
    rw [LaurentPolynomial.C_apply, if_neg (by omega)]
  have hneg_zero : IsNegLaurent (0 : ℂ[T;T⁻¹]) := fun n _ => by simp
  have hpos_zero : IsPosLaurent (0 : ℂ[T;T⁻¹]) := fun n _ => by simp
  have hneg_mul : ∀ (c : ℂ) (m : ℤ), m ≤ 0 → IsNegLaurent (C c * T m) := by
    intro c m hm n hn
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (by omega)]
  have hpos_mul : ∀ (c : ℂ) (m : ℤ), 0 ≤ m → IsPosLaurent (C c * T m) := by
    intro c m hm n hn
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply,
      if_neg (by omega)]
  have hindec_unique : ∀ x : ℤ × ℤ, IsIndecomposableEff x → interF2 x x < 0 → x = (0, 1) := by
    rintro ⟨a, b⟩ ⟨⟨ha, hb⟩, hne, hindec⟩ hneg
    have h1 : 2 * a * b - 2 * b * b < 0 := by
      dsimp only [interF2] at hneg
      linarith
    have hb_pos : 0 < b := by nlinarith
    have hsplit : (a, b) = ((a, b - 1).1 + (0, 1).1, (a, b - 1).2 + (0, 1).2) := by
      apply Prod.ext <;> dsimp only <;> omega
    rcases hindec (a, b - 1) (0, 1) ⟨ha, by omega⟩ ⟨le_rfl, by omega⟩ hsplit with h0 | h0
    · have ha0 : a = 0 := congrArg Prod.fst h0
      have hb1 : b - 1 = 0 := congrArg Prod.snd h0
      apply Prod.ext <;> dsimp only <;> omega
    · exfalso
      have : (1 : ℤ) = 0 := congrArg Prod.snd h0
      omega
  refine ⟨?_, hindec_unique, ?_, ?_⟩
  · intro t ht
    let A : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹] := ![![C t⁻¹, 0], ![C (-t⁻¹) * T 1, C 1]]
    let B : Matrix (Fin 2) (Fin 2) ℂ[T;T⁻¹] := ![![C t⁻¹ * T (-1), C 1], ![C (-t⁻¹), 0]]
    refine ⟨A, B, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      · exact hC_pos t⁻¹
      · exact hpos_zero
      · exact hpos_mul (-t⁻¹) 1 (by omega)
      · exact hC_pos 1
    · intro i j
      fin_cases i <;> fin_cases j
      · exact hneg_mul t⁻¹ (-1) (by omega)
      · exact hC_neg 1
      · exact hC_neg (-t⁻¹)
      · exact hneg_zero
    · refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
      change C t⁻¹ * C 1 - 0 * (C (-t⁻¹) * T 1) = C t⁻¹
      rw [zero_mul, sub_zero, map_one, mul_one]
    · refine ⟨t⁻¹, inv_ne_zero ht, ?_⟩
      change (C t⁻¹ * T (-1)) * 0 - C 1 * C (-t⁻¹) = C t⁻¹
      rw [mul_zero, zero_sub, ← map_mul, one_mul, ← map_neg, neg_neg]
    · apply Matrix.ext
      intro i j
      rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [A, B, transMat]
      · rw [← map_mul, inv_mul_cancel₀ ht, map_one]
      · rw [mul_right_comm, ← map_mul, inv_mul_cancel₀ ht, map_one, one_mul, neg_add_cancel]
  · intro φ hinter heff
    apply hindec_unique (φ (0, 1))
    · refine ⟨(heff (0, 1)).mpr ⟨le_rfl, by omega⟩, ?_, ?_⟩
      · intro h0
        have : ((0 : ℤ), (1 : ℤ)) = (0, 0) := by
          apply φ.injective
          rw [h0]
          exact (map_zero φ).symm
        have : (1 : ℤ) = 0 := congrArg Prod.snd this
        omega
      · intro y z hy hz hsum
        have hadd : φ (0, 1) = y + z := hsum
        have hpre : ((0 : ℤ), (1 : ℤ)) = φ.symm y + φ.symm z := by
          apply φ.injective
          rw [map_add, φ.apply_symm_apply, φ.apply_symm_apply, hadd]
        have hy' : IsEff (φ.symm y) := by
          rw [← heff (φ.symm y), φ.apply_symm_apply]; exact hy
        have hz' : IsEff (φ.symm z) := by
          rw [← heff (φ.symm z), φ.apply_symm_apply]; exact hz
        obtain ⟨hy'1, hy'2⟩ := hy'
        obtain ⟨hz'1, hz'2⟩ := hz'
        have hfst : (φ.symm y).1 + (φ.symm z).1 = 0 := (congrArg Prod.fst hpre).symm
        have hsnd : (φ.symm y).2 + (φ.symm z).2 = 1 := (congrArg Prod.snd hpre).symm
        have hy1 : (φ.symm y).1 = 0 := by omega
        have hz1 : (φ.symm z).1 = 0 := by omega
        by_cases hy2 : (φ.symm y).2 = 0
        · left
          have hsy : φ.symm y = 0 := Prod.ext hy1 hy2
          have h1 : y = 0 := by
            have := congrArg φ hsy
            simpa using this
          exact h1
        · right
          have hz2 : (φ.symm z).2 = 0 := by omega
          have hsz : φ.symm z = 0 := Prod.ext hz1 hz2
          have h1 : z = 0 := by
            have := congrArg φ hsz
            simpa using this
          exact h1
    · rw [hinter]
      norm_num [interF2]
  · intro ⟨a, b⟩ ⟨ha, hb⟩
    dsimp only [interF0]
    nlinarith
