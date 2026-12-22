import OMAStatements.S_mo_140407

open OMA.S_mo_140407

namespace OMA.P_mo_140407

open MeasureTheory

lemma mul_exp_le (eta x : ℝ) (heta : 0 < eta) :
    x * Real.exp (-(eta * x)) ≤ 1 / (Real.exp 1 * eta) := by
  have h1 := Real.add_one_le_exp (eta * x - 1)
  have h2 : eta * x * Real.exp (-(eta * x)) ≤ Real.exp (-1) := by
    have hp : 0 < Real.exp (-(eta * x)) := Real.exp_pos _
    have : Real.exp (eta * x - 1) * Real.exp (-(eta * x)) = Real.exp (-1) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [← this]
    exact mul_le_mul_of_nonneg_right (by linarith) hp.le
  have he : Real.exp (-1) = 1 / Real.exp 1 := by rw [Real.exp_neg]; ring
  rw [he] at h2
  rw [div_mul_eq_div_div, le_div_iff₀ heta]
  linarith [h2]

end OMA.P_mo_140407

open MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_140407.main := by
  intro lam eta hstar L hlam heta
  simp only
  set G : ℝ → ℝ := fun h => Real.exp (-(lam / 2 * h ^ 2)) with hG
  have hGi : Integrable G := by
    have := integrable_exp_neg_mul_sq (b := lam / 2) (by linarith)
    refine this.congr (Filter.Eventually.of_forall fun h => ?_)
    simp [hG, neg_mul]
  set g : ℝ → ℝ := fun h => Real.exp (-(eta * L * |h - hstar|) - lam / 2 * h ^ 2) with hg
  have hgi : Integrable g := by
    refine hGi.mono' (by fun_prop) (Filter.Eventually.of_forall fun h => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), hG]
    simp only
    apply Real.exp_le_exp.mpr
    have : 0 ≤ eta * L * |h - hstar| := by positivity
    linarith
  have hD : 0 < ∫ h, g h := integral_exp_pos hgi
  have hGnn : 0 ≤ ∫ h, G h := integral_nonneg fun h => (Real.exp_pos _).le
  set c : ℝ := 1 / (Real.exp 1 * eta) with hc
  have hcnn : 0 ≤ c := by positivity
  set B : ℝ := c * (∫ h, G h) / (∫ h, g h) with hB
  have hBnn : 0 ≤ B := by positivity
  have hbound : ∀ r ∈ admissibleRatios lam eta hstar L, r ≤ B := by
    rintro r ⟨u, hu0, hulip, rfl⟩
    unfold delta
    have hcont : Continuous u := hulip.continuous
    have hule : ∀ h, u h ≤ L * |h - hstar| := by
      intro h
      have := hulip.dist_le_mul h hstar
      rw [Real.dist_eq, Real.dist_eq, hu0, sub_zero] at this
      exact (le_abs_self _).trans this
    by_cases hden : Integrable (fun h => Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))
    swap
    · rw [integral_undef hden]; simp [hBnn]
    have hDle : ∫ h, g h ≤ ∫ h, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) := by
      refine integral_mono hgi hden fun h => ?_
      simp only [hg]
      rw [sub_eq_add_neg, Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      apply Real.exp_le_exp.mpr
      have := hule h
      have : eta * u h ≤ eta * (L * |h - hstar|) := mul_le_mul_of_nonneg_left this heta.le
      linarith
    have hdpos : 0 < ∫ h, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) :=
      lt_of_lt_of_le hD hDle
    by_cases hnum : Integrable (fun h => u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)))
    swap
    · rw [integral_undef hnum]; simp [hBnn]
    have hNle : ∫ h, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2)) ≤ c * ∫ h, G h := by
      rw [← integral_const_mul]
      refine integral_mono hnum (hGi.const_mul c) fun h => ?_
      simp only [hG]
      exact mul_le_mul_of_nonneg_right (OMA.P_mo_140407.mul_exp_le eta (u h) heta)
        (Real.exp_pos _).le
    set N := ∫ h, u h * Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))
    set Dn := ∫ h, Real.exp (-(eta * u h)) * Real.exp (-(lam / 2 * h ^ 2))
    rcases le_or_gt N 0 with hN | hN
    · exact (div_nonpos_of_nonpos_of_nonneg hN hdpos.le).trans hBnn
    · calc N / Dn ≤ N / (∫ h, g h) := div_le_div_of_nonneg_left hN.le hD hDle
        _ ≤ B := div_le_div_of_nonneg_right hNle hD.le
  have hne : (admissibleRatios lam eta hstar L).Nonempty := by
    refine ⟨0, fun _ => 0, rfl, LipschitzWith.const' 0, ?_⟩
    simp [delta]
  exact isLUB_csSup hne ⟨B, hbound⟩
