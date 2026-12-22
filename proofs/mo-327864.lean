import OMAStatements.S_mo_327864

open OMA.S_mo_327864 ZMod

section Aux

variable (p : ℕ) [hpf : Fact p.Prime]

private lemma sum_sq_eq_gauss (a : ZMod p) (ha : a ≠ 0) (hp2 : p ≠ 2) :
    ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) =
      (quadraticChar (ZMod p) a : ℂ) *
        gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) stdAddChar := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have h1 : ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) =
      ∑ y : ZMod p, ((quadraticChar (ZMod p) y : ℂ) + 1) * stdAddChar (a * y) := by
    rw [← Finset.sum_fiberwise Finset.univ (fun x : ZMod p => x ^ 2)]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    have hc := quadraticChar_card_sqrts hF y
    have : ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = y),
        (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) =
        ∑ x ∈ Finset.univ.filter (fun x : ZMod p => x ^ 2 = y), stdAddChar (a * y) := by
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [(Finset.mem_filter.mp hx).2]
    rw [this, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have hc' : ((Finset.univ.filter (fun x : ZMod p => x ^ 2 = y)).card : ℤ) =
        quadraticChar (ZMod p) y + 1 := by
      simpa using hc
    exact_mod_cast hc'
  rw [h1]
  simp only [add_mul, Finset.sum_add_distrib, one_mul]
  have h2 : ∑ y : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (a * y) = 0 := by
    have := AddChar.sum_eq_zero_of_ne_one (isPrimitive_stdAddChar p ha)
    simpa [AddChar.mulShift_apply] using this
  rw [h2, add_zero]
  have h3 := gaussSum_mulShift_eq ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
    stdAddChar (Units.mk0 a ha)
  have hq : MulChar.IsQuadratic ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  rw [hq.inv] at h3
  simp only [Units.val_mk0] at h3
  have h4 : ∑ x : ZMod p, (quadraticChar (ZMod p) x : ℂ) *
      (stdAddChar : AddChar (ZMod p) ℂ) (a * x) =
      gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ))
        ((stdAddChar : AddChar (ZMod p) ℂ).mulShift a) := by
    simp [gaussSum, AddChar.mulShift_apply]
  rw [h4, h3]
  simp

private lemma exists_gauss (h4 : p % 4 = 1) :
    ∃ a : ZMod p, a ≠ 0 ∧
      ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) = (Real.sqrt p : ℂ) := by
  have hp2 : p ≠ 2 := by omega
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  have hq : MulChar.IsQuadratic ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) :=
    (quadraticChar_isQuadratic (ZMod p)).comp _
  have hne : (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ) ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff (RingHom.injective_int _)).mpr (quadraticChar_ne_one hF)
  have hsq := gaussSum_sq hne hq (isPrimitive_stdAddChar p)
  have hm1 : quadraticChar (ZMod p) (-1) = 1 := by
    rw [quadraticChar_one_iff_isSquare (neg_ne_zero.mpr one_ne_zero)]
    exact ZMod.exists_sq_eq_neg_one_iff.2 (by omega)
  have hG : gaussSum ((quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)) stdAddChar ^ 2 =
      ((Real.sqrt p : ℝ) : ℂ) ^ 2 := by
    rw [hsq, ← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [hm1, ZMod.card]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hG with h | h
  · refine ⟨1, one_ne_zero, ?_⟩
    rw [sum_sq_eq_gauss p 1 one_ne_zero hp2, h]
    simp
  · obtain ⟨b, hb⟩ := FiniteField.exists_nonsquare hF
    have hb0 : b ≠ 0 := by
      rintro rfl
      exact hb ⟨0, by simp⟩
    refine ⟨b, hb0, ?_⟩
    rw [sum_sq_eq_gauss p b hb0 hp2, h, quadraticChar_neg_one_iff_not_isSquare.mpr hb]
    simp

private lemma omega_pow (k : ℕ) :
    (Complex.exp (2 * Real.pi * Complex.I / p)) ^ k =
      (stdAddChar : AddChar (ZMod p) ℂ) ((k : ℕ) : ZMod p) := by
  have h := ZMod.stdAddChar_coe (N := p) (k : ℤ)
  simp only [Int.cast_natCast] at h
  rw [h, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma sum_fin_eq (f : ZMod p → ℂ) :
    ∑ i : Fin p, f ((i : ℕ) : ZMod p) = ∑ x : ZMod p, f x := by
  have : NeZero p := ⟨hpf.out.ne_zero⟩
  refine Fintype.sum_bijective (fun i : Fin p => ((i : ℕ) : ZMod p)) ?_ _ _ (fun _ => rfl)
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun i k hik => ?_, by simp [ZMod.card]⟩
  have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hik
  rw [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt] at this
  exact Fin.ext this

private lemma shift_sum (a : ZMod p) (ha : a ≠ 0) (hp2 : p ≠ 2) (J : ZMod p)
    (S : ℂ) (hS : ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) = S) :
    ∑ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (x * J) *
        (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) =
      (stdAddChar : AddChar (ZMod p) ℂ) (-(a * ((2 * a)⁻¹ * J) ^ 2)) * S := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := (Nat.prime_dvd_prime_iff_eq hpf.out Nat.prime_two).mp h'
    exact hp2 this
  have h2a : (2 * a) ≠ 0 := mul_ne_zero h2 ha
  set c : ZMod p := (2 * a)⁻¹ * J with hc
  have key : ∀ x : ZMod p, (stdAddChar : AddChar (ZMod p) ℂ) (x * J) *
        (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2) =
      (stdAddChar : AddChar (ZMod p) ℂ) (-(a * c ^ 2)) *
        (stdAddChar : AddChar (ZMod p) ℂ) (a * (x + c) ^ 2) := by
    intro x
    rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul]
    congr 1
    have hJ : J = 2 * a * c := by
      rw [hc, ← mul_assoc, mul_inv_cancel₀ h2a, one_mul]
    rw [hJ]
    ring
  simp_rw [key]
  rw [← Finset.mul_sum, ← hS]
  congr 1
  exact Fintype.sum_equiv (Equiv.addRight c) _ _ (fun x => rfl)

end Aux

section Aux2

variable (p : ℕ) [hpf : Fact p.Prime]

private lemma std_star_mul (x : ZMod p) :
    star ((stdAddChar : AddChar (ZMod p) ℂ) x) * (stdAddChar : AddChar (ZMod p) ℂ) x = 1 := by
  rw [ZMod.stdAddChar_apply]
  have h : ‖((ZMod.toCircle x : Circle) : ℂ)‖ = 1 := Circle.norm_coe _
  rw [Complex.star_def, Complex.conj_mul', h]
  simp

private lemma std_mul_star (x : ZMod p) :
    (stdAddChar : AddChar (ZMod p) ℂ) x * star ((stdAddChar : AddChar (ZMod p) ℂ) x) = 1 := by
  rw [mul_comm]
  exact std_star_mul p x

private lemma std_pow (x : ZMod p) :
    ((stdAddChar : AddChar (ZMod p) ℂ) x) ^ p = 1 := by
  rw [← AddChar.map_nsmul_eq_pow]
  simp

end Aux2

theorem OMA.solution : type_of% @OMA.S_mo_327864.main := by
  intro p hp h4 n hn
  have hpf : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  obtain ⟨a, ha, hS⟩ := exists_gauss p h4
  have hp0 : (Real.sqrt p : ℂ) ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    exact_mod_cast this.ne'
  refine ⟨fun i => (stdAddChar : AddChar (ZMod p) ℂ) (a * ((i : ℕ) : ZMod p) ^ 2) •
    (1 : Matrix (Fin n) (Fin n) ℂ), ?_, ?_, ?_⟩
  · intro i
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      Matrix.mul_smul, smul_smul, mul_one, std_mul_star, one_smul]
  · intro i
    simp only [smul_pow, one_pow, std_pow, one_smul]
  · intro j
    have hsum : ∑ i : Fin p, (Complex.exp (2 * Real.pi * Complex.I / p)) ^ ((i : ℕ) * (j : ℕ)) •
        ((stdAddChar : AddChar (ZMod p) ℂ) (a * ((i : ℕ) : ZMod p) ^ 2) •
          (1 : Matrix (Fin n) (Fin n) ℂ)) =
        ((stdAddChar : AddChar (ZMod p) ℂ) (-(a * ((2 * a)⁻¹ * ((j : ℕ) : ZMod p)) ^ 2)) *
          (Real.sqrt p : ℂ)) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
      rw [← shift_sum p a ha hp2 ((j : ℕ) : ZMod p) _ hS, ← sum_fin_eq p (fun x =>
        (stdAddChar : AddChar (ZMod p) ℂ) (x * ((j : ℕ) : ZMod p)) *
        (stdAddChar : AddChar (ZMod p) ℂ) (a * x ^ 2)), Finset.sum_smul]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [smul_smul, omega_pow, ← Nat.cast_mul, Nat.cast_mul]
    rw [hsum, ← Complex.coe_smul, smul_smul, smul_pow, one_pow]
    have hc : (((Real.sqrt p)⁻¹ : ℝ) : ℂ) * ((stdAddChar : AddChar (ZMod p) ℂ)
        (-(a * ((2 * a)⁻¹ * ((j : ℕ) : ZMod p)) ^ 2)) * (Real.sqrt p : ℂ)) =
        (stdAddChar : AddChar (ZMod p) ℂ) (-(a * ((2 * a)⁻¹ * ((j : ℕ) : ZMod p)) ^ 2)) := by
      rw [Complex.ofReal_inv]
      field_simp
    rw [hc, std_pow, one_smul]
