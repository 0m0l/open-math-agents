import OMAStatements.S_mo_211156
import Mathlib

open OMA.S_mo_211156

lemma hv15_gamma_le (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : Real.Gamma (x + 1) ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (show (1:ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2:ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 - x by linarith) h0 (by ring : (1 - x) + x = 1)
  have e : (1 - x) • (1 : ℝ) + x • (2 : ℝ) = x + 1 := by simp [smul_eq_mul]; ring
  rw [e, Real.Gamma_one, Real.Gamma_two] at h
  simp [smul_eq_mul] at h
  linarith

lemma hv15_gamma_ge (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : x ≤ Real.Gamma (x + 1) := by
  have h2x : 0 < 2 - x := by linarith
  have h := Real.convexOn_Gamma.2 (show x + 1 ∈ Set.Ioi 0 by simp; linarith)
    (show (3:ℝ) ∈ Set.Ioi 0 by norm_num) (show 0 ≤ 1 / (2 - x) by positivity)
    (div_nonneg (by linarith : 0 ≤ 1 - x) h2x.le)
    (by field_simp; ring : 1 / (2 - x) + (1 - x) / (2 - x) = 1)
  have e : (1 / (2 - x)) • (x + 1) + ((1 - x) / (2 - x)) • (3 : ℝ) = 2 := by
    simp only [smul_eq_mul]; field_simp; ring
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3:ℝ) = ((2:ℕ):ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; norm_num
  rw [e, Real.Gamma_two, g3] at h
  simp only [smul_eq_mul] at h
  have h' : 2 - x ≤ Real.Gamma (x + 1) + (1 - x) * 2 := by
    have := mul_le_mul_of_nonneg_left h h2x.le
    have e2 : (2 - x) * (1 / (2 - x) * Real.Gamma (x + 1) + (1 - x) / (2 - x) * 2)
        = Real.Gamma (x + 1) + (1 - x) * 2 := by field_simp
    rw [e2] at this
    linarith
  linarith

lemma hv15_gamma_pos (x : ℝ) (h0 : 0 ≤ x) : 0 < Real.Gamma (x + 1) :=
  Real.Gamma_pos_of_pos (by linarith)

lemma hv15_pt (L x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    Real.exp (L * (x - 1)) / Real.Gamma (x - 1)
      = -((1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1))) := by
  rcases eq_or_lt_of_le h0 with rfl | hx0
  · have : Real.Gamma (0 - 1) = 0 := by
      have := Real.Gamma_neg_nat_eq_zero 1
      norm_num at this ⊢
      exact this
    rw [this]; simp
  rcases eq_or_lt_of_le h1 with rfl | hx1
  · simp [Real.Gamma_zero]
  have hg := hv15_gamma_pos x h0
  have e1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have e2 : Real.Gamma (x - 1 + 1) = (x - 1) * Real.Gamma (x - 1) :=
    Real.Gamma_add_one (by linarith)
  rw [sub_add_cancel] at e2
  rw [e2] at e1
  have hne : Real.Gamma (x - 1) ≠ 0 := by
    intro h; rw [h] at e1; simp at e1; linarith
  rw [e1]
  have : x - 1 ≠ 0 := by linarith
  field_simp
  ring

lemma hv15_cont : ContinuousOn (fun x : ℝ => x / Real.Gamma (x + 1)) (Set.uIcc 0 1) := by
  intro x hx
  rw [Set.uIcc_of_le zero_le_one] at hx
  have hg := hv15_gamma_pos x hx.1
  apply ContinuousAt.continuousWithinAt
  have hd : DifferentiableAt ℝ Real.Gamma (x + 1) := by
    apply Real.differentiableAt_Gamma
    intro m hm
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    linarith [hx.1]
  exact ContinuousAt.div (f := fun x : ℝ => x) (g := fun x => Real.Gamma (x + 1)) continuousAt_id
    (hd.continuousAt.comp (f := fun x : ℝ => x + 1) (by fun_prop)) hg.ne'

lemma hv15_upper (L : ℝ) (hL : 0 < L) :
    ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) = 1 / L ^ 2 - Real.exp (-L) * (1 / L + 1 / L ^ 2) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => Real.exp (L * (x - 1)) * ((1 - x) / L + 1 / L ^ 2))
      ((1 - x) * Real.exp (L * (x - 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => Real.exp (L * (x - 1))) (Real.exp (L * (x - 1)) * (L * 1)) x :=
      (((hasDerivAt_id x).sub_const 1).const_mul L).exp
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) / L + 1 / L ^ 2) ((0 - 1) / L) x :=
      (((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).div_const L).add_const _
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [show L * ((0:ℝ) - 1) = -L by ring]
    simp
  · apply Continuous.intervalIntegrable
    fun_prop

lemma hv15_lower (L : ℝ) (hL : 0 < L) :
    ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.exp (L * (x - 1))
      = 1 / L ^ 2 - 2 / L ^ 3 + Real.exp (-L) * (1 / L ^ 2 + 2 / L ^ 3) := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt
      (fun x => Real.exp (L * (x - 1)) * ((1 - x) / L + 1 / L ^ 2
        - ((1 - x) ^ 2 / L + 2 * (1 - x) / L ^ 2 + 2 / L ^ 3)))
      (x * (1 - x) * Real.exp (L * (x - 1))) x := by
    intro x _
    have h1 : HasDerivAt (fun x => Real.exp (L * (x - 1))) (Real.exp (L * (x - 1)) * (L * 1)) x :=
      (((hasDerivAt_id x).sub_const 1).const_mul L).exp
    have h3 : HasDerivAt (fun x : ℝ => 1 - x) (0 - 1) x := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) / L + 1 / L ^ 2
        - ((1 - x) ^ 2 / L + 2 * (1 - x) / L ^ 2 + 2 / L ^ 3))
        ((0 - 1) / L - ((2 * (1 - x) * (0 - 1)) / L + 2 * (0 - 1) / L ^ 2)) x := by
      have a1 := (h3.div_const L).add_const (1 / L ^ 2)
      have a2 := ((((h3.pow 2).div_const L).add ((h3.const_mul 2).div_const (L ^ 2))).add_const
        (2 / L ^ 3))
      refine (a1.sub a2).congr_deriv ?_
      ring
    refine (h1.mul h2).congr_deriv ?_
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
  · rw [show L * ((0:ℝ) - 1) = -L by ring]
    simp
    ring
  · apply Continuous.intervalIntegrable
    fun_prop

lemma hv15_bounds (L : ℝ) (hL : 0 < L) :
    1 - 2 / L ≤ L ^ 2 * ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1))
    ∧ L ^ 2 * (∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1))) ≤ 1 := by
  have hc : ContinuousOn (fun x => (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1)))
      (Set.uIcc 0 1) := by
    refine ContinuousOn.mul (f := fun x : ℝ => (1 - x) * Real.exp (L * (x - 1))) ?_ hv15_cont
    exact Continuous.continuousOn (by fun_prop)
  have hi := hc.intervalIntegrable (μ := MeasureTheory.volume)
  have hup : ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1))
      ≤ ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) := by
    apply intervalIntegral.integral_mono_on zero_le_one hi
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro x hx
    have hg := hv15_gamma_pos x hx.1
    have h1 : x / Real.Gamma (x + 1) ≤ 1 := by
      rw [div_le_one hg]; exact hv15_gamma_ge x hx.1 hx.2
    have h2 : 0 ≤ (1 - x) * Real.exp (L * (x - 1)) :=
      mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le
    calc (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1))
        ≤ (1 - x) * Real.exp (L * (x - 1)) * 1 := mul_le_mul_of_nonneg_left h1 h2
      _ = _ := mul_one _
  have hlo : ∫ x in (0 : ℝ)..1, x * (1 - x) * Real.exp (L * (x - 1))
      ≤ ∫ x in (0 : ℝ)..1, (1 - x) * Real.exp (L * (x - 1)) * (x / Real.Gamma (x + 1)) := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _) hi
    intro x hx
    have hg := hv15_gamma_pos x hx.1
    have h1 : x ≤ x / Real.Gamma (x + 1) := by
      rw [le_div_iff₀ hg]
      have := hv15_gamma_le x hx.1 hx.2
      nlinarith [hx.1]
    have h2 : 0 ≤ (1 - x) * Real.exp (L * (x - 1)) :=
      mul_nonneg (by linarith [hx.2]) (Real.exp_pos _).le
    calc x * (1 - x) * Real.exp (L * (x - 1)) = (1 - x) * Real.exp (L * (x - 1)) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 h2
  rw [hv15_upper L hL] at hup
  rw [hv15_lower L hL] at hlo
  have hL2 : 0 < L ^ 2 := by positivity
  have he := Real.exp_pos (-L)
  constructor
  · have := mul_le_mul_of_nonneg_left hlo hL2.le
    have e : L ^ 2 * (1 / L ^ 2 - 2 / L ^ 3 + Real.exp (-L) * (1 / L ^ 2 + 2 / L ^ 3))
        = 1 - 2 / L + Real.exp (-L) * (1 + 2 / L) := by field_simp
    rw [e] at this
    have : 0 ≤ Real.exp (-L) * (1 + 2 / L) := by positivity
    linarith
  · have := mul_le_mul_of_nonneg_left hup hL2.le
    have e : L ^ 2 * (1 / L ^ 2 - Real.exp (-L) * (1 / L + 1 / L ^ 2))
        = 1 - Real.exp (-L) * (L + 1) := by field_simp
    rw [e] at this
    have : 0 ≤ Real.exp (-L) * (L + 1) := by positivity
    linarith

theorem OMA.solution : type_of% @OMA.S_mo_211156.main := by
  have hlog : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hI : ∀ n : ℕ, 2 ≤ n → I n = ∫ x in (0 : ℝ)..1,
      (1 - x) * Real.exp (Real.log n * (x - 1)) * (x / Real.Gamma (x + 1)) := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    unfold I
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro x hx
    rw [Set.uIcc_of_le zero_le_one] at hx
    simp only
    rw [Real.rpow_def_of_pos hn0, hv15_pt _ x hx.1 hx.2, neg_neg]
  have hlow : Filter.Tendsto (fun n : ℕ => 1 - 2 / Real.log (n : ℝ)) Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (2 : ℝ))).div_atTop hlog
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [hI n (by omega), mul_comm]
    exact (hv15_bounds _ hL).1
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have hL : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [hI n (by omega), mul_comm]
    exact (hv15_bounds _ hL).2
