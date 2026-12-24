import OMAReductions.R_mse_3257373_R2_H2_R1

theorem OMA.solution : OMA.R_mse_3257373_R2_H2_R1.H1 := by
  intro n ho hgt hm
  rintro ⟨p, hp, hp_eq⟩
  let k : ℕ := (n + 1) / 2
  have h2k : 2 * k = n + 1 := by omega
  have hk_ne : k ≠ 0 := by omega
  have hk_even : Even (k + 1) := ⟨(n + 3) / 4, by omega⟩
  have hB_nonneg : (0 : ℝ) ≤ (bernoulli (2 * k) : ℝ) := by
    have hsum := (hasSum_zeta_nat hk_ne).nonneg fun _ => by positivity
    rw [hk_even.neg_one_pow, one_mul] at hsum
    by_contra hneg
    push Not at hneg
    have hlt : 2 ^ (2 * k - 1) * Real.pi ^ (2 * k) * (bernoulli (2 * k) : ℝ) /
        ((2 * k).factorial : ℝ) < 0 :=
      div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hneg) (by positivity)
    linarith
  have hBn1_nonneg : (0 : ℝ) ≤ (bernoulli (n + 1) : ℝ) := by
    rwa [← h2k]
  have hre : (riemannZeta (-(n : ℂ))).re = -(bernoulli (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) := by
    rw [riemannZeta_neg_nat_eq_bernoulli n, ho.neg_one_pow]
    trans (((-(bernoulli (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ)).re
    · congr 1
      push_cast
      ring
    · exact Complex.ofReal_re _
  have hre_nonpos : (riemannZeta (-(n : ℂ))).re ≤ 0 := by
    rw [hre]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hBn1_nonneg) (by positivity)
  have hfloor_le : (OMA.S_mse_3257373.floorZetaNeg n : ℝ) ≤ (riemannZeta (-(n : ℂ))).re :=
    Int.floor_le _
  have hp_two : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  rw [hp_eq, Int.cast_natCast] at hfloor_le
  linarith
