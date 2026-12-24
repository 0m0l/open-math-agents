import OMAReductions.R_mse_5049175_R2_H2_R1

section

open Polynomial OMA.S_mse_5049175 OMA.R_mse_5049175_R2 OMA.R_mse_5049175_R2_H2_R1

private lemma sq_dvd_of_eval_and_deriv_eq_zero {p : ℚ[X]} {a : ℚ}
    (h0 : p.eval a = 0) (h1 : (derivative p).eval a = 0) :
    (X - C a) ^ 2 ∣ p := by
  have hdvd1 : X - C a ∣ p := Polynomial.dvd_iff_isRoot.mpr h0
  rcases hdvd1 with ⟨q, rfl⟩
  have hderiv : derivative ((X - C a) * q) = q + (X - C a) * derivative q := by
    simp [derivative_mul]
  rw [hderiv, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero] at h1
  have hdvd2 : X - C a ∣ q := Polynomial.dvd_iff_isRoot.mpr h1
  rcases hdvd2 with ⟨r, rfl⟩
  exact ⟨r, by ring⟩

private lemma f_eval_zero (n : ℕ) (hn : 0 < n) : (f n).eval 0 = 0 := by
  have h := value_nat n 0
  simp [hn.ne'] at h
  exact h

private lemma f_eval_neg_one (n : ℕ) : (f n).eval (-1) = 0 := by
  simp [f]

private lemma f_step_eval (n : ℕ) (x : ℚ) :
    (f n).eval (x + 1) = (f n).eval x + (x + 1) ^ n := by
  have hpoly : (f n).comp (X + 1) - f n = (X + 1) ^ n := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono
    rintro _ ⟨k, rfl⟩
    change ((f n).comp (X + 1) - f n).eval (k : ℚ) = ((X + 1) ^ n).eval (k : ℚ)
    simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow]
    have h1 : (f n).eval ((k : ℚ) + 1) = (f n).eval ((k + 1 : ℕ) : ℚ) := by norm_cast
    rw [h1, value_nat, value_nat, Finset.sum_range_succ]
    push_cast
    ring
  have heval := congrArg (fun p : ℚ[X] => p.eval x) hpoly
  simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one, eval_pow] at heval
  linarith

private lemma f_comp_neg_X_sub_one (n : ℕ) (hn : 0 < n) (hodd : Odd n) :
    (f n).comp (-X - 1) = f n := by
  symm
  apply by_difference hn ((f n).comp (-X - 1))
  · simp [f_eval_neg_one]
  · intro x
    simp only [eval_comp, eval_sub, eval_neg, eval_X, eval_one]
    have hstep := f_step_eval n (-x - 2)
    have h1 : -x - 2 + 1 = -x - 1 := by ring
    have h2 : -(x + 1) - 1 = -x - 2 := by ring
    have h3 : (-x - 1) ^ n = -((x + 1) ^ n) := by
      rw [show -x - 1 = -(x + 1) by ring, hodd.neg_pow]
    rw [h1, h3] at hstep
    rw [h2]
    linarith

private lemma deriv_f_eq (n : ℕ) : derivative (f n) = (Polynomial.bernoulli n).comp (X + 1) := by
  rw [f]
  simp only [derivative_smul, derivative_sub, derivative_C, sub_zero,
    derivative_comp, derivative_add, derivative_X, derivative_one, add_zero, one_mul,
    Polynomial.derivative_bernoulli, Nat.add_sub_cancel]
  rw [Polynomial.smul_eq_C_mul, Polynomial.mul_comp, Polynomial.natCast_comp, ← mul_assoc]
  have hc : C (1 / ((n : ℚ) + 1)) * ((n + 1 : ℕ) : ℚ[X]) = 1 := by
    rw [← Polynomial.C_eq_natCast, ← map_mul]
    have h1 : (1 / ((n : ℚ) + 1)) * ((n + 1 : ℕ) : ℚ) = 1 := by
      push_cast
      field_simp
    rw [h1, map_one]
  rw [hc, one_mul]

private lemma deriv_f_eval_zero (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    (derivative (f n)).eval 0 = 0 := by
  rw [deriv_f_eq, eval_comp, eval_add, eval_X, eval_one, zero_add, Polynomial.bernoulli_eval_one]
  exact bernoulli'_eq_zero_of_odd hodd (by omega)

private lemma deriv_f_eval_neg_one (n : ℕ) (hn : 3 ≤ n) (hodd : Odd n) :
    (derivative (f n)).eval (-1) = 0 := by
  rw [deriv_f_eq, eval_comp, eval_add, eval_X, eval_one, neg_add_cancel,
    Polynomial.bernoulli_eval_zero]
  exact bernoulli_eq_zero_of_odd hodd (by omega)

private lemma f3_eq : f 3 = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) := by
  rw [form_3]
  ring

private lemma f3_ne_zero : f 3 ≠ 0 := by
  intro h
  have h1 := value_one (degree := 3) (by omega)
  rw [h, eval_zero] at h1
  norm_num at h1

private lemma f_leadingCoeff (n : ℕ) : (f n).leadingCoeff = 1 / ((n : ℚ) + 1) := by
  have bdeg : (Polynomial.bernoulli (n + 1)).natDegree = n + 1 := by
    apply le_antisymm
    · exact Polynomial.natDegree_le_iff_coeff_eq_zero.mpr (fun m hm => by
        simp [Polynomial.coeff_bernoulli, hm.not_ge])
    · apply Polynomial.le_natDegree_of_ne_zero
      simp [Polynomial.coeff_bernoulli]
  have hbm : (Polynomial.bernoulli (n + 1)).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, bdeg]
    simp [Polynomial.coeff_bernoulli]
  have hX1 : (X + 1 : ℚ[X]).Monic := by
    simpa only [map_one] using Polynomial.monic_X_add_C (1 : ℚ)
  have hX1deg : (X + 1 : ℚ[X]).natDegree = 1 := by
    simpa only [map_one] using Polynomial.natDegree_X_add_C (1 : ℚ)
  have hcomp_monic : ((Polynomial.bernoulli (n + 1)).comp (X + 1)).Monic :=
    hbm.comp hX1 (by rw [hX1deg]; decide)
  have hcomp_deg : ((Polynomial.bernoulli (n + 1)).comp (X + 1)).natDegree = n + 1 := by
    rw [Polynomial.natDegree_comp, bdeg, hX1deg, mul_one]
  have hsub_monic :
      ((Polynomial.bernoulli (n + 1)).comp (X + 1) -
        C ((Polynomial.bernoulli (n + 1)).eval 0)).Monic := by
    have hlead : ((Polynomial.bernoulli (n + 1)).comp (X + 1)).coeff (n + 1) = 1 := by
      have h := hcomp_monic.leadingCoeff
      rwa [Polynomial.leadingCoeff, hcomp_deg] at h
    rw [Polynomial.Monic, Polynomial.leadingCoeff, Polynomial.natDegree_sub_C, hcomp_deg,
      Polynomial.coeff_sub, Polynomial.coeff_C, if_neg (by omega), sub_zero]
    exact hlead
  rw [f, Polynomial.smul_eq_C_mul, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
    hsub_monic.leadingCoeff, mul_one]

theorem OMA.solution : OMA.R_mse_5049175_R2_H2_R1.H1 := by
  intro n hn hodd
  have hX2 : X ^ 2 ∣ f n := by
    simpa using sq_dvd_of_eval_and_deriv_eq_zero (f_eval_zero n (by omega))
      (deriv_f_eval_zero n hn hodd)
  have hX12 : (X + 1) ^ 2 ∣ f n := by
    have h := sq_dvd_of_eval_and_deriv_eq_zero (f_eval_neg_one n)
      (deriv_f_eval_neg_one n hn hodd)
    simpa [sub_eq_add_neg] using h
  have hcop : IsCoprime (X ^ 2 : ℚ[X]) ((X + 1) ^ 2) := by
    have h1 : IsCoprime (X : ℚ[X]) (X + 1) := ⟨-1, 1, by ring⟩
    exact (h1.pow_left).pow_right
  have hprod : X ^ 2 * (X + 1) ^ 2 ∣ f n := hcop.mul_dvd hX2 hX12
  rcases hprod with ⟨q, hq⟩
  have hfn_eq : f n = f 3 * (C (4 : ℚ) * q) := by
    rw [f3_eq, hq]
    have h4 : (C (1 / 4 : ℚ)) * (C (4 : ℚ)) = 1 := by
      rw [← map_mul]; norm_num
    calc X ^ 2 * (X + 1) ^ 2 * q
        = (C (1 / 4 : ℚ) * C (4 : ℚ)) * (X ^ 2 * (X + 1) ^ 2 * q) := by rw [h4, one_mul]
      _ = C (1 / 4 : ℚ) * (X ^ 2 * (X + 1) ^ 2) * (C (4 : ℚ) * q) := by ring
  refine ⟨C (4 : ℚ) * q, hfn_eq, ?_, ?_, ?_⟩
  · have hg_ne : C (4 : ℚ) * q ≠ 0 := by
      intro hg0
      rw [hg0, mul_zero] at hfn_eq
      have hv := value_one (degree := n) (by omega)
      rw [hfn_eq, eval_zero] at hv
      norm_num at hv
    have hdeg_mul := Polynomial.natDegree_mul f3_ne_zero hg_ne
    rw [← hfn_eq, degree_formula n, degree_formula 3] at hdeg_mul
    omega
  · have hlc_mul := congrArg Polynomial.leadingCoeff hfn_eq
    rw [Polynomial.leadingCoeff_mul, f_leadingCoeff n, f_leadingCoeff 3] at hlc_mul
    have h3 : (1 / (((3 : ℕ) : ℚ) + 1)) = 1 / 4 := by norm_num
    rw [h3] at hlc_mul
    have h4 : (4 : ℚ) / ((n : ℚ) + 1) = 4 * (1 / ((n : ℚ) + 1)) := by ring
    rw [h4]
    linarith
  · have hf3_sym : (f 3).comp (-X - 1) = f 3 :=
      f_comp_neg_X_sub_one 3 (by omega) (by decide)
    have hfn_sym : (f n).comp (-X - 1) = f n :=
      f_comp_neg_X_sub_one n (by omega) hodd
    have hmul : f 3 * (C (4 : ℚ) * q).comp (-X - 1) = f 3 * (C (4 : ℚ) * q) := by
      calc f 3 * (C (4 : ℚ) * q).comp (-X - 1)
          = (f 3).comp (-X - 1) * (C (4 : ℚ) * q).comp (-X - 1) := by rw [hf3_sym]
        _ = (f 3 * (C (4 : ℚ) * q)).comp (-X - 1) := by rw [← Polynomial.mul_comp]
        _ = (f n).comp (-X - 1) := by rw [← hfn_eq]
        _ = f n := hfn_sym
        _ = f 3 * (C (4 : ℚ) * q) := hfn_eq
    exact mul_left_cancel₀ f3_ne_zero hmul

end
