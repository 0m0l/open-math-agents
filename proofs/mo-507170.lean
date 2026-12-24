import OMAStatements.S_mo_507170

open Real OMA.S_mo_507170

namespace OMA_Helpers

lemma gamma_bound : Gamma (1 / 24) ≤ 24 := by
  have h := convexOn_Gamma.2 (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (show (0 : ℝ) ≤ 23 / 24 by norm_num)
    (show (0 : ℝ) ≤ 1 / 24 by norm_num) (by norm_num)
  norm_num at h
  rw [show (25 / 24 : ℝ) = 1 / 24 + 1 by norm_num, Gamma_add_one (by norm_num)] at h
  linarith

lemma K_bound {k : ℝ} (hk : 0 ≤ k) (hk' : k < 1) : 1.57 ≤ ellipticK k := by
  have hpos (x : ℝ) : 0 < √(1 - k ^ 2 * sin x ^ 2) := by
    apply Real.sqrt_pos.2
    have h := mul_le_mul_of_nonneg_left (Real.sin_sq_le_one x) (sq_nonneg k)
    nlinarith
  have hc : Continuous (fun x : ℝ => (√(1 - k ^ 2 * sin x ^ 2))⁻¹) :=
    Continuous.inv₀ (by fun_prop) (fun x => (hpos x).ne')
  calc
    (1.57 : ℝ) ≤ π / 2 := by linarith [Real.pi_gt_d2]
    _ = ∫ _x in (0 : ℝ)..(π / 2), (1 : ℝ) := by simp
    _ ≤ ellipticK k := by
      unfold ellipticK
      refine intervalIntegral.integral_mono_on (by positivity)
        intervalIntegrable_const (hc.intervalIntegrable _ _) ?_
      intro x _
      apply (one_le_inv₀ (hpos x)).2
      apply Real.sqrt_le_iff.2
      constructor
      · norm_num
      · simpa using sub_le_self (1 : ℝ) (show 0 ≤ k ^ 2 * sin x ^ 2 by positivity)

lemma pow_two_bound : (850000000 : ℝ) ≤ 2 ^ ((89 : ℝ) / 3) := by
  apply le_of_pow_le_pow_left₀ (n := 3) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show (89 : ℝ) / 3 * ↑(3 : ℕ) = ↑(89 : ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

lemma pow_three_bound : (950 : ℝ) ≤ 3 ^ ((25 : ℝ) / 4) := by
  apply le_of_pow_le_pow_left₀ (n := 4) (by decide) (by positivity)
  rw [← Real.rpow_mul_natCast (by norm_num), show (25 : ℝ) / 4 * ↑(4 : ℕ) = ↑(25 : ℕ) by norm_num,
    Real.rpow_natCast]
  norm_num

end OMA_Helpers

open OMA_Helpers

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507170.main) := by
  apply ne_of_lt
  have h₂ : 1.41 ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₃ : 1.73 ≤ √3 := Real.le_sqrt_of_sq_le (by norm_num)
  have h₃' : √3 ≤ 2 := Real.sqrt_le_iff.2 (by norm_num)
  have hπ : 1.77 ≤ √π := Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_d2])
  have hg := Gamma_pos_of_pos (show (0 : ℝ) < 1 / 24 by norm_num)
  have ha := K_bound (k := 1 / √2) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hb := K_bound (k := (√3 - 1) / (2 * √2))
    (div_nonneg (by linarith) (by positivity))
    (by rw [div_lt_iff₀ (by positivity)]; linarith)
  have hc := K_bound (k := (2 - √3) * (√3 - √2))
    (mul_nonneg (by linarith) (sub_nonneg.2 (Real.sqrt_le_sqrt (by norm_num))))
    (by nlinarith)
  calc
    _ ≤ (24 : ℝ) ^ 12 / 1.77 := by gcongr; exact gamma_bound
    _ < (850000000 : ℝ) * 950 * 2.41 ^ 6 * 0.73 ^ 3 * 1.57 ^ 3 * 1.57 ^ 4 * 1.57 ^ 6 := by
      norm_num
    _ ≤ _ := by
      have hs : 0 ≤ √3 - 1 := by linarith
      have hka := le_trans (by norm_num : (0 : ℝ) ≤ 1.57) ha
      gcongr
      · exact pow_two_bound
      · exact pow_three_bound
      · linarith
      · linarith
