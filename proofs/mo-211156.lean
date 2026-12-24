import OMAStatements.S_mo_211156
import Mathlib

-- Problem: mo-211156
-- Upstream: https://mathoverflow.net/questions/211156
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux211156

open MeasureTheory Filter Set

noncomputable def chi (x : ℝ) : ℝ := ((Complex.Gamma (x : ℂ))⁻¹).re

lemma chi_cont : Continuous chi := by
  unfold chi
  exact Complex.continuous_re.comp
    (Complex.differentiable_one_div_Gamma.continuous.comp Complex.continuous_ofReal)

lemma chi_eq (x : ℝ) : chi x = (Real.Gamma x)⁻¹ := by
  unfold chi
  rw [Complex.Gamma_ofReal, ← Complex.ofReal_inv, Complex.ofReal_re]

lemma key (x : ℝ) : 1 / Real.Gamma (x - 1) = (x - 1) * chi x := by
  rw [chi_eq]
  by_cases hx : x - 1 = 0
  · rw [hx, Real.Gamma_zero]; simp
  · have h := Real.Gamma_add_one hx
    rw [sub_add_cancel] at h
    rw [h]
    by_cases h0 : Real.Gamma (x - 1) = 0
    · rw [h0]; simp
    · field_simp

noncomputable def F (L t : ℝ) : ℝ := Real.exp (-t) * t * chi (1 - t / L)

lemma F_cont (L : ℝ) : Continuous (F L) := by
  unfold F
  have := chi_cont
  fun_prop

lemma claimA (n : ℕ) (hn : 2 ≤ n) :
    OMA.S_mo_211156.I n * (Real.log n) ^ 2 = ∫ t in (0:ℝ)..Real.log n, F (Real.log n) t := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set L := Real.log n with hLdef
  set g : ℝ → ℝ := fun y => Real.exp (-(L * y)) * (y * chi (1 - y)) with hg
  have h1 : OMA.S_mo_211156.I n = ∫ x in (0:ℝ)..1, g (1 - x) := by
    unfold OMA.S_mo_211156.I
    rw [← intervalIntegral.integral_neg]
    congr 1
    funext x
    rw [div_eq_mul_one_div, key, Real.rpow_def_of_pos hn0, hg]
    simp only [sub_sub_cancel]
    rw [← hLdef]
    have : -(L * (1 - x)) = L * (x - 1) := by ring
    rw [this]; ring
  have h2 : ∫ x in (0:ℝ)..1, g (1 - x) = ∫ x in (0:ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_sub_left]; simp
  have h3 : ∫ t in (0:ℝ)..L, g (t / L) = L • ∫ x in (0:ℝ)..1, g x := by
    rw [intervalIntegral.integral_comp_div _ hL.ne']
    simp [hL.ne']
  have h4 : ∫ t in (0:ℝ)..L, F L t = L * ∫ t in (0:ℝ)..L, g (t / L) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1
    funext t
    simp only [F, hg]
    have : L * (t / L) = t := by field_simp
    rw [this]; field_simp
  rw [h4, h3, h1, h2, smul_eq_mul]; ring

lemma gamma_int : ∫ t in Ioi (0:ℝ), Real.exp (-t) * t = 1 := by
  have h := Real.Gamma_eq_integral (s := 2) (by norm_num)
  rw [Real.Gamma_two] at h
  rw [h]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t _
  norm_num

lemma bound_int : IntegrableOn (fun t : ℝ => Real.exp (-t) * t) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := 2) (by norm_num)
  refine h.congr_fun ?_ measurableSet_Ioi
  intro t _
  norm_num

lemma claimB : Tendsto
    (fun n : ℕ => ∫ t in Ioi (0:ℝ), indicator (Iic (Real.log n)) (F (Real.log n)) t)
    atTop (nhds 1) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    chi_cont.continuousOn
  rw [← gamma_int]
  refine tendsto_integral_of_dominated_convergence
    (fun t => M * (Real.exp (-t) * t)) ?_ ?_ ?_ ?_
  · intro n
    exact ((F_cont _).aestronglyMeasurable).indicator measurableSet_Iic
  · exact bound_int.const_mul M
  · intro n
    refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
    intro t ht
    have ht0 : (0:ℝ) < t := ht
    have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (by simp))
    by_cases htL : t ≤ Real.log n
    · rw [indicator_of_mem (by exact htL)]
      have hL : 0 < Real.log n := lt_of_lt_of_le ht0 htL
      have hmem : 1 - t / Real.log n ∈ Icc (0:ℝ) 1 := by
        constructor
        · have : t / Real.log n ≤ 1 := (div_le_one hL).2 htL
          linarith
        · have : 0 ≤ t / Real.log n := by positivity
          linarith
      have := hM _ hmem
      unfold F
      rw [norm_mul, mul_comm]
      have h2 : ‖Real.exp (-t) * t‖ = Real.exp (-t) * t := by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      rw [h2]
      exact mul_le_mul_of_nonneg_right this (by positivity)
    · rw [indicator_of_notMem (by exact htL)]
      simp only [norm_zero]
      positivity
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall ?_)
    intro t ht
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, indicator (Iic (Real.log n)) (F (Real.log n)) t
        = F (Real.log n) t := by
      filter_upwards [hlog.eventually_ge_atTop t] with n hn
      exact indicator_of_mem (by exact hn) _
    refine Tendsto.congr' (EventuallyEq.symm hev) ?_
    have hdiv : Tendsto (fun n : ℕ => t / Real.log n) atTop (nhds 0) :=
      Tendsto.div_atTop tendsto_const_nhds hlog
    have hc : Tendsto (fun n : ℕ => chi (1 - t / Real.log n)) atTop (nhds (chi (1 - 0))) :=
      (chi_cont.tendsto _).comp (tendsto_const_nhds.sub hdiv)
    have h1 : chi (1 - 0) = 1 := by rw [chi_eq]; simp
    rw [h1] at hc
    have := (tendsto_const_nhds (x := Real.exp (-t) * t)).mul hc
    rw [mul_one] at this
    exact this

end OMA.Aux211156

open OMA.Aux211156 MeasureTheory Filter Set in
theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  refine Tendsto.congr' ?_ claimB
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [claimA n hn]
  have hL : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  rw [intervalIntegral.integral_of_le hL.le, setIntegral_indicator measurableSet_Iic,
    Ioi_inter_Iic]
