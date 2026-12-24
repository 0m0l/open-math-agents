import OMAReductions.R_mo_490214_R1_H1_R3

-- Step mo-490214.R1.H1.R3.H1: hypothesis H1 of reduction mo-490214.R1.H1.R3
-- Credit: @zepedroc
-- H1 := ∀ k : ℕ, 3 < k → k % 2 = 1 → ∃ Q : ℚ[X],     Q.natDegree = (k-3)/2 ∧     faulhaber k = faulhaber 3 * Q.comp (X * (X+1))

open Polynomial OMA.S_mo_490214 OMA.R_mo_490214_R1 OMA.R_mo_490214_R1_H1_R3

/-- The reflection `x ↦ -1 - x` has degree one. -/
private lemma fh_refl_natDegree : (-(X + 1) : ℚ[X]).natDegree = 1 := by
  rw [natDegree_neg, ← C_1, natDegree_X_add_C]

private lemma fh_refl_leadingCoeff : (-(X + 1) : ℚ[X]).leadingCoeff = -1 := by
  rw [leadingCoeff_neg, ← C_1, leadingCoeff_X_add_C]

/-- The triangular variable `X * (X + 1)` is fixed by the reflection. -/
private lemma fh_tri_comp : (X * (X + 1) : ℚ[X]).comp (-(X + 1)) = X * (X + 1) := by
  simp only [mul_comp, add_comp, X_comp, one_comp]
  ring

private lemma fh_tri_monic : (X * (X + 1) : ℚ[X]).Monic := by
  rw [← C_1]
  exact monic_X.mul (monic_X_add_C 1)

private lemma fh_tri_natDegree : (X * (X + 1) : ℚ[X]).natDegree = 2 := by
  rw [← C_1, natDegree_X_mul (X_add_C_ne_zero 1), natDegree_X_add_C]

/-- A rational polynomial fixed by `x ↦ -1 - x` is a polynomial in `x * (x + 1)`. -/
private lemma fh_compress : ∀ (n : ℕ) (R : ℚ[X]), R.natDegree ≤ n → R.comp (-(X + 1)) = R →
    ∃ Q : ℚ[X], R = Q.comp (X * (X + 1)) := by
  intro n
  induction n with
  | zero =>
    intro R hd _
    refine ⟨C (R.coeff 0), ?_⟩
    rw [C_comp]
    exact eq_C_of_natDegree_le_zero hd
  | succ n ih =>
    intro R hd hs
    by_cases hle : R.natDegree ≤ n
    · exact ih R hle hs
    have hdeg : R.natDegree = n + 1 := by omega
    have hne : R ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdeg
      omega
    have hlc0 : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
    have hlc := congrArg leadingCoeff hs
    rw [leadingCoeff_comp (by rw [fh_refl_natDegree]; exact one_ne_zero),
      fh_refl_leadingCoeff, hdeg] at hlc
    have hpow : (-1 : ℚ) ^ (n + 1) = 1 :=
      mul_left_cancel₀ hlc0 (by rw [hlc, mul_one])
    obtain ⟨m, hm⟩ := (neg_one_pow_eq_one_iff_even (by norm_num : (-1 : ℚ) ≠ 1)).mp hpow
    have hdegT : (C R.leadingCoeff * (X * (X + 1)) ^ m : ℚ[X]).natDegree = n + 1 := by
      rw [natDegree_C_mul hlc0, natDegree_pow, fh_tri_natDegree]
      omega
    have hlcT : (C R.leadingCoeff * (X * (X + 1)) ^ m : ℚ[X]).leadingCoeff = R.leadingCoeff := by
      rw [leadingCoeff_mul, leadingCoeff_C, leadingCoeff_pow, fh_tri_monic.leadingCoeff, one_pow,
        mul_one]
    have hneT : (C R.leadingCoeff * (X * (X + 1)) ^ m : ℚ[X]) ≠ 0 := by
      intro h0
      rw [h0, natDegree_zero] at hdegT
      omega
    have hlt : (R - C R.leadingCoeff * (X * (X + 1)) ^ m).degree < R.degree :=
      degree_sub_lt_left
        (by rw [degree_eq_natDegree hne, degree_eq_natDegree hneT, hdeg, hdegT]) hne hlcT.symm
    have hle' : (R - C R.leadingCoeff * (X * (X + 1)) ^ m).natDegree ≤ n := by
      by_cases h0 : R - C R.leadingCoeff * (X * (X + 1)) ^ m = 0
      · rw [h0, natDegree_zero]
        exact Nat.zero_le n
      · have h1 := natDegree_lt_natDegree h0 hlt
        omega
    obtain ⟨Q, hQ⟩ := ih _ hle' (by
      rw [sub_comp, mul_comp, pow_comp, C_comp, fh_tri_comp, hs])
    refine ⟨Q + C R.leadingCoeff * X ^ m, ?_⟩
    rw [add_comp, mul_comp, pow_comp, C_comp, X_comp, ← hQ]
    ring

private lemma fh_bernoulli_natDegree (n : ℕ) : (Polynomial.bernoulli n).natDegree = n := by
  apply le_antisymm
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Polynomial.coeff_bernoulli, if_neg (by omega)]
  · apply le_natDegree_of_ne_zero
    rw [Polynomial.coeff_bernoulli, if_pos le_rfl]
    simp

private lemma fh_natDegree (k : ℕ) : (faulhaber k).natDegree = k + 1 := by
  unfold faulhaber
  rw [natDegree_C_mul (by positivity), natDegree_sub_C, natDegree_comp, fh_bernoulli_natDegree,
    ← C_1, natDegree_X_add_C, mul_one]

/-- Reflection symmetry of the odd Faulhaber polynomials. -/
private lemma fh_sym (k : ℕ) (hodd : k % 2 = 1) :
    (faulhaber k).comp (-(X + 1)) = faulhaber k := by
  apply Polynomial.funext
  intro x
  have hev : Even (k + 1) := ⟨(k + 1) / 2, by omega⟩
  have h := Polynomial.bernoulli_eval_one_sub (k + 1) (x + 1)
  rw [hev.neg_one_pow, one_mul] at h
  unfold faulhaber
  simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_add, eval_X, eval_one, eval_neg]
  rw [show -(x + 1) + 1 = 1 - (x + 1) by ring, h]

theorem OMA.solution : OMA.R_mo_490214_R1_H1_R3.H1 := by
  intro k hk hodd
  obtain ⟨R, hR⟩ := faulhaber_three_dvd_of_odd (show 3 ≤ k by omega) hodd
  have hRs : R.comp (-(X + 1)) = R := by
    apply mul_left_cancel₀ cube_nonzero
    have h := fh_sym k hodd
    rw [hR, mul_comp, fh_sym 3 (by decide)] at h
    exact h
  obtain ⟨Q, hQ⟩ := fh_compress _ R le_rfl hRs
  have hRne : R ≠ 0 := by
    intro h0
    have h1 := fh_natDegree k
    rw [hR, h0, mul_zero, natDegree_zero] at h1
    omega
  have hd := congrArg natDegree hR
  rw [fh_natDegree, natDegree_mul cube_nonzero hRne, fh_natDegree, hQ, natDegree_comp,
    fh_tri_natDegree] at hd
  refine ⟨Q, by omega, ?_⟩
  rw [hR, hQ]
