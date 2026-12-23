import OMAStatements.S_mo_211156

open OMA.S_mo_211156
open Filter Set MeasureTheory Real
open scoped Topology Interval

namespace OMA.P_mo_211156

noncomputable def H (x : ℝ) : ℝ :=
  min 1 (max 0 x) / Real.Gamma (min 1 (max 0 x) + 1)

lemma H_cont : Continuous H := by
  have hc : Continuous (fun x : ℝ => min 1 (max 0 x)) := by fun_prop
  have hp (x : ℝ) : 0 < min 1 (max 0 x) + 1 := by
    have : 0 ≤ min 1 (max 0 x) := le_min zero_le_one (le_max_left _ _)
    linarith
  have hg : Continuous (fun x : ℝ => Real.Gamma (min 1 (max 0 x) + 1)) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (Real.differentiableAt_Gamma (fun m => by linarith [hp x, Nat.cast_nonneg (α := ℝ) m])).continuousAt.comp
      (hc.add continuous_const).continuousAt
  exact hc.div hg (fun x => (Real.Gamma_pos_of_pos (hp x)).ne')
  
lemma H_eq (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : H x = x / Real.Gamma (x+1) := by
  simp [H, max_eq_right hx.1, min_eq_right hx.2]

lemma H_one : H 1 = 1 := by
  norm_num [H]

lemma H_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖H x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (H_cont.continuousOn (s := Icc (0 : ℝ) 1))
  refine ⟨max 0 C, le_max_left _ _, fun x => ?_⟩
  let y := min 1 (max 0 x)
  have hy : y ∈ Icc (0 : ℝ) 1 := ⟨le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have he : H x = H y := by rw [H_eq y hy]; rfl
  exact he ▸ (le_trans (hC y hy) (le_max_right 0 C))

lemma gamma_ratio (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
    -(1 / Real.Gamma (x-1)) = (1-x) * H x := by
  rw [H_eq x hx]
  rcases eq_or_lt_of_le hx.1 with h | h
  · subst x
    have he := Real.Gamma_neg_nat_eq_zero 1
    norm_num at he
    simp [he]
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · subst x
    simp
  have h1 := Real.Gamma_add_one (s := x-1) (by linarith : x-1 ≠ 0)
  have h2 := Real.Gamma_add_one (s := x) h.ne'
  rw [sub_add_cancel] at h1
  have hg := (Real.Gamma_pos_of_pos (show 0 < x+1 by linarith)).ne'
  have hg' : Real.Gamma (x-1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h1
    rw [h1, mul_zero] at h2
    exact hg h2
  field_simp
  rw [h2, h1]
  ring

noncomputable def F (l t : ℝ) : ℝ := exp (-t) * t * H (1-t/l)

lemma scaled (n : ℕ) (hn : 1 < (n : ℝ)) :
    I n * (log (n : ℝ))^2 = ∫ t in (0 : ℝ)..log (n : ℝ), F (log (n : ℝ)) t := by
  let l := log (n : ℝ)
  have hl : 0 < l := Real.log_pos hn
  change I n * l^2 = _
  rw [I, ← intervalIntegral.integral_neg, ← intervalIntegral.integral_mul_const]
  have he := intervalIntegral.smul_integral_comp_sub_mul (a := (0 : ℝ))
    (b := 1) (F l) l l
  simp only [mul_one, sub_self, mul_zero, sub_zero, smul_eq_mul] at he
  rw [← he, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x hx
  have hx' : x ∈ Icc (0 : ℝ) 1 := by simpa [uIcc_of_le zero_le_one] using hx
  change -((n : ℝ) ^ (x-1) / Gamma (x-1)) * l^2 = l * F l (l-l*x)
  rw [F, Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ))]
  change -(exp (l*(x-1)) / Gamma (x-1)) * l^2 = _
  have hx1 : 1 - (l-l*x)/l = x := by field_simp; ring
  rw [hx1, show -(l-l*x) = l*(x-1) by ring]
  rw [show -(exp (l*(x-1)) / Gamma (x-1)) =
      exp (l*(x-1)) * -(1 / Gamma (x-1)) by ring, gamma_ratio x hx']
  ring

end OMA.P_mo_211156

open OMA.P_mo_211156

theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  let L := fun n : ℕ => log (n : ℝ)
  have ht : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  let G := fun n : ℕ => (Ioc (0 : ℝ) (L n)).indicator (F (L n))
  obtain ⟨C,hC,hb⟩ := H_bound
  have hi : IntegrableOn (fun t : ℝ => exp (-t) * t) (Ioi 0) := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.GammaIntegral_convergent (s := 2) (by norm_num))
  have hm : Tendsto (fun n : ℕ => ∫ t in Ioi (0 : ℝ), G n t) atTop
      (𝓝 (∫ t in Ioi (0 : ℝ), exp (-t) * t)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun t : ℝ => exp (-t) * t * C)
    · exact Eventually.of_forall fun n => (((continuous_id.neg.rexp.mul continuous_id).mul
        (H_cont.comp (by fun_prop : Continuous fun t : ℝ => 1-t/L n))).aestronglyMeasurable.indicator measurableSet_Ioc)
    · refine Eventually.of_forall fun n => ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp : 0 < t := ht'
      change ‖(Ioc (0 : ℝ) (L n)).indicator (F (L n)) t‖ ≤ exp (-t) * t * C
      by_cases h : t ∈ Ioc (0 : ℝ) (L n)
      · rw [indicator_of_mem h, F, norm_mul, norm_mul, Real.norm_eq_abs, abs_of_pos (exp_pos _), Real.norm_eq_abs, abs_of_pos hp]
        exact mul_le_mul_of_nonneg_left (hb _) (by positivity)
      · rw [indicator_of_notMem h, norm_zero]
        positivity
    · exact hi.mul_const C
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
      have hp : 0 < t := ht'
      have h₁ : Tendsto (fun n : ℕ => 1-t/L n) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.sub ((tendsto_const_nhds (x := t)).div_atTop ht)
      have h₂ := H_cont.continuousAt.tendsto.comp h₁
      rw [H_one] at h₂
      refine ((tendsto_const_nhds (x := exp (-t)*t)).mul h₂).congr' ?_ |>.trans_eq (by simp)
      filter_upwards [ht.eventually_ge_atTop t] with n hn
      simp [G, F, indicator_of_mem (show t ∈ Ioc (0 : ℝ) (L n) from ⟨hp, hn⟩)]
  have hv : (∫ t in Ioi (0 : ℝ), exp (-t) * t) = 1 := by
    simpa [show (2 : ℝ) - 1 = 1 by norm_num] using (Real.Gamma_eq_integral (s := 2) (by norm_num)).symm
  rw [hv] at hm
  refine hm.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  rw [scaled n hn', intervalIntegral.integral_of_le (Real.log_pos hn').le]
  change (∫ t in Ioi (0 : ℝ), (Ioc (0 : ℝ) (L n)).indicator (F (L n)) t) = _
  rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self]
