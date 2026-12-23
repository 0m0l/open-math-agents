import OMAStatements.S_mo_353251

open OMA.S_mo_353251
open MeasureTheory Set Filter

namespace OMA.P_mo_353251

lemma fac_pos (n : ℕ) : 0 < (n.factorial : ℝ) := by positivity

lemma series_sum (a : ℝ) (ha : 1 ≤ a) (z : ℝ) :
    Summable (fun n : ℕ => z ^ n / (n.factorial : ℝ) ^ a) := by
  apply (Real.summable_pow_div_factorial |z|).of_norm_bounded
  intro n
  rw [Real.norm_eq_abs, abs_div, abs_pow, abs_of_pos (Real.rpow_pos_of_pos (fac_pos n) _)]
  exact div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) _) (fac_pos n)
    (Real.self_le_rpow_of_one_le (by exact_mod_cast Nat.factorial_pos n) ha)

lemma kernel_int (n : ℕ) :
    IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ n) (Ioi 0) := by
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using
    (Real.GammaIntegral_convergent (s := (n : ℝ) + 1) (by positivity))

lemma kernel_val (n : ℕ) :
    (∫ t : ℝ in Ioi 0, Real.exp (-t) * t ^ n) = (n.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (s := (n : ℝ) + 1) (by positivity)
  rw [Real.Gamma_nat_eq_factorial] at h
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h.symm

lemma cancel_fac (a z : ℝ) (n : ℕ) :
    (z ^ n / (n.factorial : ℝ) ^ (a + 1)) * (n.factorial : ℝ) =
      z ^ n / (n.factorial : ℝ) ^ a := by
  rw [Real.rpow_add_one (fac_pos n).ne']
  field_simp

end OMA.P_mo_353251

open OMA.P_mo_353251

theorem OMA.solution : type_of% @OMA.S_mo_353251.main := by
  refine ⟨series_sum, ?_, ?_⟩
  · intro z
    rw [besselLike, Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    simp only [Real.rpow_one]
  · intro a ha z
    let c : ℕ → ℝ := fun n => z ^ n / (n.factorial : ℝ) ^ (a + 1)
    let F : ℕ → ℝ → ℝ := fun n t => c n * (Real.exp (-t) * t ^ n)
    have hF (n : ℕ) : Integrable (F n) (volume.restrict (Ioi (0 : ℝ))) :=
      (kernel_int n).const_mul (c n)
    have hval (n : ℕ) : (∫ t in Ioi (0 : ℝ), F n t) =
        z ^ n / (n.factorial : ℝ) ^ a := by
      change (∫ t in Ioi (0 : ℝ), c n * (Real.exp (-t) * t ^ n)) = _
      rw [integral_const_mul, kernel_val]
      exact cancel_fac a z n
    have hnorm (n : ℕ) : (∫ t in Ioi (0 : ℝ), ‖F n t‖) =
        |z| ^ n / (n.factorial : ℝ) ^ a := by
      calc
        _ = ∫ t in Ioi (0 : ℝ), (|z| ^ n / (n.factorial : ℝ) ^ (a + 1)) *
            (Real.exp (-t) * t ^ n) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro t ht
          have ht' : 0 ≤ t := le_of_lt ht
          simp only [F, c, Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
            abs_of_pos (Real.rpow_pos_of_pos (fac_pos n) _),
            abs_of_pos (Real.exp_pos _), abs_of_nonneg ht']
        _ = _ := by
          rw [integral_const_mul, kernel_val]
          exact cancel_fac a |z| n
    have hs : Summable (fun n => ∫ t in Ioi (0 : ℝ), ‖F n t‖) := by
      simp only [hnorm]
      exact series_sum a ha |z|
    calc
      _ = ∫ t in Ioi (0 : ℝ), ∑' n, F n t := by
        apply integral_congr_ae
        apply Eventually.of_forall
        intro t
        change Real.exp (-t) * besselLike (a + 1) (z * t) = ∑' n, F n t
        rw [besselLike, ← tsum_mul_left]
        apply tsum_congr
        intro n
        simp only [F, c, mul_pow]
        ring
      _ = ∑' n, ∫ t in Ioi (0 : ℝ), F n t :=
        (integral_tsum_of_summable_integral_norm hF hs).symm
      _ = besselLike a z := by
        simp only [hval, besselLike]
