import OMAReductions.R_aist_optimal_komlos_constant_R1

namespace OMA_Komlos_R1_H3

open MeasureTheory

private lemma nonneg_of_hasDerivAt {f f' : ℝ → ℝ} (h0 : 0 ≤ f 0)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hp : ∀ x, 0 ≤ x → 0 ≤ f' x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by
        rw [(hd x).deriv]
        exact hp x (le_of_lt (by simpa [interior_Ici] using hx)))
  intro x hx
  exact h0.trans (hmono (Set.mem_Ici.mpr le_rfl) hx hx)

private noncomputable def P6 (x : ℝ) : ℝ :=
  1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 + x ^ 6 / 720

private lemma hasDerivAt_exp_neg (x : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (-t)) (-Real.exp (-x)) x := by
  exact ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).congr_deriv (by ring)

private lemma exp_neg_le_P6 (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ P6 x := by
  have h0 : ∀ t, 0 ≤ t → 0 ≤ 1 - Real.exp (-t) := nonneg_of_hasDerivAt (by simp)
    (fun t => by
      exact ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_exp_neg t)).congr_deriv (by ring))
    (fun t _ => (Real.exp_pos _).le)
  have h1 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t) := nonneg_of_hasDerivAt (by simp)
    (fun t => by
      have hd := (hasDerivAt_exp_neg t).sub ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t))
      exact hd.congr_deriv (by ring))
    (fun t ht => h0 t ht)
  have h2 : ∀ t, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2) - Real.exp (-t) := nonneg_of_hasDerivAt (by simp)
    (fun t => by
      have hd := (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub (hasDerivAt_exp_neg t)
      exact hd.congr_deriv (by ring))
    (fun t ht => h1 t ht)
  have h3 : ∀ t, 0 ≤ t → 0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6) :=
    nonneg_of_hasDerivAt (by simp)
    (fun t => by
      have hd := (hasDerivAt_exp_neg t).sub ((((hasDerivAt_const t (1 : ℝ)).sub
        (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6))
      exact hd.congr_deriv (by ring))
    (fun t ht => h2 t ht)
  have h4 : ∀ t, 0 ≤ t → 0 ≤ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t) :=
    nonneg_of_hasDerivAt (by simp)
    (fun t => by
      have hd := (((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub (hasDerivAt_exp_neg t)
      exact hd.congr_deriv (by ring))
    (fun t ht => h3 t ht)
  have h5 : ∀ t, 0 ≤ t →
      0 ≤ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120) :=
    nonneg_of_hasDerivAt (by simp)
    (fun t => by
      have hd := (hasDerivAt_exp_neg t).sub ((((((hasDerivAt_const t (1 : ℝ)).sub
        (hasDerivAt_id t)).add ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_pow 3 t).div_const 6)).add ((hasDerivAt_pow 4 t).div_const 24)).sub
        ((hasDerivAt_pow 5 t).div_const 120))
      exact hd.congr_deriv (by ring))
    (fun t ht => h4 t ht)
  have h6 : ∀ t, 0 ≤ t → 0 ≤ P6 t - Real.exp (-t) := nonneg_of_hasDerivAt (by simp [P6])
    (fun t => by
      have hd := (((((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub ((hasDerivAt_pow 3 t).div_const 6)).add
        ((hasDerivAt_pow 4 t).div_const 24)).sub ((hasDerivAt_pow 5 t).div_const 120)).add
        ((hasDerivAt_pow 6 t).div_const 720)).sub (hasDerivAt_exp_neg t)
      exact hd.congr_deriv (by ring))
    (fun t ht => h5 t ht)
  linarith [h6 x hx]

private noncomputable def Q6 (u : ℝ) : ℝ :=
  u - u ^ 3 / 6 + u ^ 5 / 40 - u ^ 7 / 336 + u ^ 9 / 3456 - u ^ 11 / 42240 + u ^ 13 / 599040

private lemma hasDerivAt_Q6 (u : ℝ) : HasDerivAt Q6 (P6 (u ^ 2 / 2)) u := by
  have hd := ((((((hasDerivAt_id u).sub ((hasDerivAt_pow 3 u).div_const 6)).add
    ((hasDerivAt_pow 5 u).div_const 40)).sub ((hasDerivAt_pow 7 u).div_const 336)).add
    ((hasDerivAt_pow 9 u).div_const 3456)).sub ((hasDerivAt_pow 11 u).div_const 42240)).add
    ((hasDerivAt_pow 13 u).div_const 599040)
  exact hd.congr_deriv (by unfold P6; ring)

private lemma integral_P6 (u : ℝ) :
    ∫ s in (0 : ℝ)..u, P6 (s ^ 2 / 2) = Q6 u := by
  have hcont : Continuous (fun s : ℝ => P6 (s ^ 2 / 2)) := by
    unfold P6
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_Q6 x) (hcont.intervalIntegrable 0 u)
  have h0 : Q6 0 = 0 := by norm_num [Q6]
  linarith [h, h0]

private noncomputable def aHi : ℝ := 3141593 / (2 * 6901290)

private noncomputable def R6 (t : ℝ) : ℝ :=
  aHi * (6 * t ^ 2 / 2 - t ^ 3 / 3)
  - aHi ^ 3 / 6 * (6 * t ^ 4 / 4 - t ^ 5 / 5)
  + aHi ^ 5 / 40 * (6 * t ^ 6 / 6 - t ^ 7 / 7)
  - aHi ^ 7 / 336 * (6 * t ^ 8 / 8 - t ^ 9 / 9)
  + aHi ^ 9 / 3456 * (6 * t ^ 10 / 10 - t ^ 11 / 11)
  - aHi ^ 11 / 42240 * (6 * t ^ 12 / 12 - t ^ 13 / 13)
  + aHi ^ 13 / 599040 * (6 * t ^ 14 / 14 - t ^ 15 / 15)

private lemma hasDerivAt_term (c d1 d2 : ℝ) (k : ℕ) (hd1 : d1 = k + 1) (hd2 : d2 = k + 2) (t : ℝ) :
    HasDerivAt (fun x : ℝ => c * (6 * x ^ (k + 1) / d1 - x ^ (k + 2) / d2))
      (c * ((6 - t) * t ^ k)) t := by
  have h1 : HasDerivAt (fun x : ℝ => 6 * x ^ (k + 1) / d1) (6 * t ^ k) t := by
    have hd := ((hasDerivAt_pow (k + 1) t).const_mul 6).div_const d1
    exact hd.congr_deriv (by
      have hne : d1 ≠ 0 := by rw [hd1]; positivity
      rw [hd1]; field_simp; push_cast; ring)
  have h2 : HasDerivAt (fun x : ℝ => x ^ (k + 2) / d2) (t ^ (k + 1)) t := by
    have hd := (hasDerivAt_pow (k + 2) t).div_const d2
    exact hd.congr_deriv (by
      have hne : d2 ≠ 0 := by rw [hd2]; positivity
      rw [hd2]; field_simp; push_cast; ring)
  exact ((h1.sub h2).const_mul c).congr_deriv (by rw [pow_succ]; ring)

private lemma hasDerivAt_R6 (t : ℝ) : HasDerivAt R6 ((6 - t) * Q6 (aHi * t)) t := by
  have t1 := hasDerivAt_term aHi 2 3 1 (by norm_num) (by norm_num) t
  have t3 := hasDerivAt_term (aHi ^ 3 / 6) 4 5 3 (by norm_num) (by norm_num) t
  have t5 := hasDerivAt_term (aHi ^ 5 / 40) 6 7 5 (by norm_num) (by norm_num) t
  have t7 := hasDerivAt_term (aHi ^ 7 / 336) 8 9 7 (by norm_num) (by norm_num) t
  have t9 := hasDerivAt_term (aHi ^ 9 / 3456) 10 11 9 (by norm_num) (by norm_num) t
  have t11 := hasDerivAt_term (aHi ^ 11 / 42240) 12 13 11 (by norm_num) (by norm_num) t
  have t13 := hasDerivAt_term (aHi ^ 13 / 599040) 14 15 13 (by norm_num) (by norm_num) t
  have hd := (((((t1.sub t3).add t5).sub t7).add t9).sub t11).add t13
  exact hd.congr_deriv (by unfold Q6; ring)

private lemma integral_R6 :
    ∫ t in (0 : ℝ)..6, (6 - t) * Q6 (aHi * t) = R6 6 := by
  have hcont : Continuous (fun t : ℝ => (6 - t) * Q6 (aHi * t)) := by
    unfold Q6
    fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hasDerivAt_R6 x) (hcont.intervalIntegrable 0 6)
  have h0 : R6 0 = 0 := by norm_num [R6]
  linarith

end OMA_Komlos_R1_H3

theorem OMA.solution : OMA.R_aist_optimal_komlos_constant_R1.H3 := by
  unfold OMA.R_aist_optimal_komlos_constant_R1.H3
  have hpi_lo : (3141592 / 1000000 : ℝ) < Real.pi := by
    have := Real.pi_gt_d6
    linarith
  have hpi_hi : Real.pi < (3141593 / 1000000 : ℝ) := by
    have := Real.pi_lt_d6
    linarith
  have ha_le : Real.pi / (2 * (690129 / 100000 : ℝ)) ≤ OMA_Komlos_R1_H3.aHi := by
    have h1 : Real.pi / (2 * (690129 / 100000 : ℝ)) ≤ (3141593 / 1000000 : ℝ) / (2 * (690129 / 100000 : ℝ)) :=
      div_le_div_of_nonneg_right hpi_hi.le (by norm_num)
    have h2 : (3141593 / 1000000 : ℝ) / (2 * (690129 / 100000 : ℝ)) = OMA_Komlos_R1_H3.aHi := by
      unfold OMA_Komlos_R1_H3.aHi; norm_num
    linarith
  have hgauss_le : ∀ t ∈ Set.Icc (0 : ℝ) 6,
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2) ≤
        OMA_Komlos_R1_H3.Q6 (OMA_Komlos_R1_H3.aHi * t) := by
    intro t ht
    have h1 : Real.pi * t / (2 * (690129 / 100000 : ℝ)) ≤ OMA_Komlos_R1_H3.aHi * t := by
      have hmul : Real.pi / (2 * (690129 / 100000 : ℝ)) * t ≤ OMA_Komlos_R1_H3.aHi * t :=
        mul_le_mul_of_nonneg_right ha_le ht.1
      have heq : Real.pi * t / (2 * (690129 / 100000 : ℝ)) = Real.pi / (2 * (690129 / 100000 : ℝ)) * t := by ring
      linarith
    have hstep1 := OMA.R_aist_optimal_komlos_constant_R1.gauss_mono h1
    have ha0 : 0 ≤ OMA_Komlos_R1_H3.aHi * t := by
      unfold OMA_Komlos_R1_H3.aHi
      linarith [ht.1]
    have hcexp : Continuous (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) := by fun_prop
    have hcP6 : Continuous (fun s : ℝ => OMA_Komlos_R1_H3.P6 (s ^ 2 / 2)) := by
      unfold OMA_Komlos_R1_H3.P6
      fun_prop
    have hstep2 : ∫ s in (0 : ℝ)..(OMA_Komlos_R1_H3.aHi * t), Real.exp (-(s ^ 2) / 2) ≤
        ∫ s in (0 : ℝ)..(OMA_Komlos_R1_H3.aHi * t), OMA_Komlos_R1_H3.P6 (s ^ 2 / 2) := by
      apply intervalIntegral.integral_mono_on ha0 (hcexp.intervalIntegrable _ _)
        (hcP6.intervalIntegrable _ _)
      intro s _
      have harg : -(s ^ 2) / 2 = -(s ^ 2 / 2) := by ring
      rw [harg]
      exact OMA_Komlos_R1_H3.exp_neg_le_P6 (s ^ 2 / 2) (by positivity)
    rw [OMA_Komlos_R1_H3.integral_P6] at hstep2
    exact hstep1.trans hstep2
  have hc_lhs : Continuous (fun t : ℝ => (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2))) := by
    have hc : Continuous (fun s : ℝ => Real.exp (-(s ^ 2) / 2)) := by fun_prop
    have hprim : Continuous (fun b : ℝ => ∫ s in (0 : ℝ)..b, Real.exp (-(s ^ 2) / 2)) :=
      intervalIntegral.continuous_primitive (fun a b => hc.intervalIntegrable a b) 0
    have hlin : Continuous (fun t : ℝ => Real.pi * t / (2 * (690129 / 100000 : ℝ))) := by
      fun_prop
    exact (continuous_const.sub continuous_id).mul (continuous_const.mul (hprim.comp hlin))
  have hc_rhs : Continuous (fun t : ℝ =>
      (4 / Real.sqrt (2 * Real.pi)) * ((6 - t) * OMA_Komlos_R1_H3.Q6 (OMA_Komlos_R1_H3.aHi * t))) := by
    unfold OMA_Komlos_R1_H3.Q6
    fun_prop
  have hint_le : ∫ t in (0 : ℝ)..6, (6 - t) * (4 / Real.sqrt (2 * Real.pi) *
      ∫ s in (0 : ℝ)..(Real.pi * t / (2 * (690129 / 100000))), Real.exp (-(s ^ 2) / 2)) ≤
      ∫ t in (0 : ℝ)..6, (4 / Real.sqrt (2 * Real.pi)) *
        ((6 - t) * OMA_Komlos_R1_H3.Q6 (OMA_Komlos_R1_H3.aHi * t)) := by
    apply intervalIntegral.integral_mono_on (by norm_num) (hc_lhs.intervalIntegrable 0 6)
      (hc_rhs.intervalIntegrable 0 6)
    intro t ht
    have hc0 : 0 ≤ (6 - t) * (4 / Real.sqrt (2 * Real.pi)) :=
      mul_nonneg (by linarith [ht.2]) (by positivity)
    have hmul := mul_le_mul_of_nonneg_left (hgauss_le t ht) hc0
    linarith
  rw [intervalIntegral.integral_const_mul, OMA_Komlos_R1_H3.integral_R6] at hint_le
  have hsq : OMA_Komlos_R1_H3.R6 6 ^ 2 ≤ 18 * (3141592 / 1000000 : ℝ) := by
    norm_num [OMA_Komlos_R1_H3.R6, OMA_Komlos_R1_H3.aHi]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  have hsqrt_sq : Real.sqrt (2 * Real.pi) ^ 2 = 2 * Real.pi :=
    Real.sq_sqrt (by positivity)
  have hR6_le : OMA_Komlos_R1_H3.R6 6 ≤ 3 * Real.sqrt (2 * Real.pi) := by
    nlinarith [hsq, hpi_lo, hsqrt_pos, hsqrt_sq]
  have hfinal : (1 / 12 : ℝ) * (4 / Real.sqrt (2 * Real.pi) * OMA_Komlos_R1_H3.R6 6) ≤ 1 := by
    have hdiv : OMA_Komlos_R1_H3.R6 6 / (3 * Real.sqrt (2 * Real.pi)) ≤ 1 :=
      (div_le_one (by positivity)).mpr hR6_le
    have heq : (1 / 12 : ℝ) * (4 / Real.sqrt (2 * Real.pi) * OMA_Komlos_R1_H3.R6 6) =
        OMA_Komlos_R1_H3.R6 6 / (3 * Real.sqrt (2 * Real.pi)) := by
      field_simp [hsqrt_pos.ne']
      ring
    linarith
  linarith
