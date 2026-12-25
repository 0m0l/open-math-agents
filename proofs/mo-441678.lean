import OMAStatements.S_mo_441678

theorem OMA.solution : type_of% @OMA.S_mo_441678.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β t
    exact ⟨by ring, by ring, by ring⟩
  · intro f hf u
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (f : ℂ))
    have hζ : IsPrimitiveRoot ζ f := Complex.isPrimitiveRoot_exp f (by omega)
    have hexp : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) = ζ ^ j := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    have hprod : ∏ j ∈ Finset.range f, (1 - Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / (f : ℂ)) * u) =
        ∏ j ∈ Finset.range f, (1 - ζ ^ j * u) :=
      Finset.prod_congr rfl fun j _ => by rw [hexp j]
    rw [hprod]
    by_cases hu : u = 0
    · subst hu
      simp [zero_pow (by omega : f ≠ 0)]
    · have hmonP : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
      have hmonQ : (Polynomial.X ^ f - (1 : Polynomial ℂ)).Monic :=
        Polynomial.monic_X_pow_sub_C 1 (by omega)
      have hdegP : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))).natDegree = f := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
        simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      have hdegQ : (Polynomial.X ^ f - (1 : Polynomial ℂ)).natDegree = f :=
        Polynomial.natDegree_X_pow_sub_C
      have hdvd : (∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j))) ∣
          (Polynomial.X ^ f - (1 : Polynomial ℂ)) := by
        refine Finset.prod_dvd_of_coprime ?_ ?_
        · intro i hi j hj hij
          exact Polynomial.isCoprime_X_sub_C_of_isUnit_sub
            (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (hζ.injOn_pow.ne (by simpa using hi) (by simpa using hj) hij)))
        · intro j _
          rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_sub,
            Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← pow_mul, mul_comm,
            pow_mul, hζ.pow_eq_one, one_pow, sub_self]
      obtain ⟨q, hq⟩ := hdvd
      have hqne : q ≠ 0 := by
        rintro rfl
        rw [mul_zero] at hq
        exact hmonQ.ne_zero hq
      have hqdeg : q.natDegree = 0 := by
        have h := congrArg Polynomial.natDegree hq
        rw [Polynomial.natDegree_mul hmonP.ne_zero hqne, hdegP, hdegQ] at h
        omega
      have hqmon : q.Monic := by
        have hlc := congrArg Polynomial.leadingCoeff hq
        rw [Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, hmonQ.leadingCoeff, one_mul] at hlc
        exact hlc.symm
      have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hqmon hqdeg
      have hpoly : Polynomial.X ^ f - (1 : Polynomial ℂ) =
          ∏ j ∈ Finset.range f, (Polynomial.X - Polynomial.C (ζ ^ j)) := by
        rw [hq, hq1, mul_one]
      have heval := congrArg (Polynomial.eval u⁻¹) hpoly
      simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_prod, Polynomial.eval_C] at heval
      calc ∏ j ∈ Finset.range f, (1 - ζ ^ j * u)
          = ∏ j ∈ Finset.range f, (u * (u⁻¹ - ζ ^ j)) := by
            refine Finset.prod_congr rfl fun j _ => ?_
            field_simp [hu]
        _ = u ^ f * ∏ j ∈ Finset.range f, (u⁻¹ - ζ ^ j) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
        _ = u ^ f * ((u⁻¹) ^ f - 1) := by rw [← heval]
        _ = 1 - u ^ f := by
            rw [mul_sub, ← mul_pow, mul_inv_cancel₀ hu, one_pow, mul_one]
  · intro n hn k
    let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))
    have hζ : IsPrimitiveRoot ζ n := Complex.isPrimitiveRoot_exp n (by omega)
    have hexp : ∀ j : ℕ, Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (k : ℂ) / (n : ℂ)) = (ζ ^ k) ^ j := by
      intro j
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      congr 1
      ring
    rw [Finset.sum_congr rfl fun j _ => hexp j]
    split_ifs with hdvd
    · have h1 : ζ ^ k = 1 := hζ.pow_eq_one_iff_dvd k |>.mpr hdvd
      simp [h1]
    · have hne : ζ ^ k ≠ 1 := fun h => hdvd (hζ.pow_eq_one_iff_dvd k |>.mp h)
      have hpow : (ζ ^ k) ^ n = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
      have hsum := geom_sum_mul (ζ ^ k) n
      rw [hpow, sub_self] at hsum
      exact (mul_eq_zero.mp hsum).resolve_right (sub_ne_zero.mpr hne)
