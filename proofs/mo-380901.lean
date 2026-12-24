import OMAStatements.S_mo_380901
import Mathlib

open OMA.S_mo_380901

private lemma hasDerivAt_exp_lin (c x : ℝ) :
    HasDerivAt (fun s => Real.exp (c * s)) (c * Real.exp (c * x)) x := by
  have h1 : HasDerivAt (fun s => c * s) c x := by
    simpa using (hasDerivAt_id x).const_mul c
  have h2 := (Real.hasDerivAt_exp (c * x)).comp x h1
  exact h2.congr_deriv (by ring)

private lemma deriv_exp_lin (c x : ℝ) :
    deriv (fun s => Real.exp (c * s)) x = c * Real.exp (c * x) :=
  (hasDerivAt_exp_lin c x).deriv

private lemma deriv_exp_neg (x : ℝ) :
    deriv (fun s => Real.exp (-s)) x = -Real.exp (-x) := by
  have h := deriv_exp_lin (-1) x
  simpa using h

private lemma integral_exp_neg_mul_Ioi {c T : ℝ} (hc : 0 < c) :
    MeasureTheory.IntegrableOn (fun s => Real.exp (-c * s)) (Set.Ioi T) MeasureTheory.volume ∧
    ∫ s in Set.Ioi T, Real.exp (-c * s) = Real.exp (-c * T) / c := by
  have h := integral_exp_mul_Ioi (a := -c) (by linarith) T
  have hint := integrableOn_exp_mul_Ioi (a := -c) (by linarith) T
  refine ⟨hint, ?_⟩
  rw [h]; field_simp [hc.ne']

private lemma not_integrableOn_exp_nonneg_Ioi {c T : ℝ} (hc : 0 ≤ c) :
    ¬ MeasureTheory.IntegrableOn (fun s => Real.exp (c * s)) (Set.Ioi T) MeasureTheory.volume := by
  intro hint
  have h1 : MeasureTheory.IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Ioi (max T 0)) MeasureTheory.volume := by
    refine (hint.mono_set (Set.Ioi_subset_Ioi (le_max_left T 0))).mono'
      MeasureTheory.aestronglyMeasurable_const ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with s hs
    have hs0 : 0 ≤ s := le_trans (le_max_right T 0) (Set.mem_Ioi.mp hs).le
    rw [Real.norm_eq_abs, abs_of_pos zero_lt_one]
    exact Real.one_le_exp (mul_nonneg hc hs0)
  have hvol : MeasureTheory.volume (Set.Ioi (max T 0)) < ⊤ :=
    ((MeasureTheory.integrableOn_const_iff (C := (1 : ℝ)) (by simp)).mp h1).resolve_left (by simp)
  simp [Real.volume_Ioi] at hvol

private lemma exp_combine (α s : ℝ) :
    Real.exp (α * s) * Real.exp (-s) = Real.exp ((α - 1) * s) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma exp_mode_combine (r s : ℝ) :
    Real.exp (-s) * (Real.exp (r * s)) ^ 2 = Real.exp ((2 * r - 1) * s) := by
  rw [pow_two, ← Real.exp_add, ← Real.exp_add]; congr 1; ring

theorem OMA.solution : type_of% @OMA.S_mo_380901.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Hyperbolic cusp metric, curvature K = -1, finite area, infinite length
    intro t _
    have hdet : (cuspMetric t).det = Real.exp (-2 * t) := by
      simp [cuspMetric, Matrix.det_fin_two]
    have harea := integral_exp_neg_mul_Ioi (c := 1) (T := t) zero_lt_one
    have harea_eq : (fun s => 2 * Real.pi * Real.exp (-s)) =
        (fun s => (2 * Real.pi) * Real.exp (-1 * s)) := by ext s; ring_nf
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hdet]; exact Real.exp_pos _
    · rw [hdet]
      have heq : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [heq, Real.sqrt_mul_self (Real.exp_pos _).le]
    · simp [cuspMetric]
    · simp only [cuspMetric, Matrix.of_apply, Matrix.cons_val_one]
      change (Real.exp (-2 * t))⁻¹ = Real.exp (2 * t)
      rw [← Real.exp_neg]; congr 1; ring
    · have hfn : (fun s : ℝ => (cuspMetric s 1 1)⁻¹) = (fun s : ℝ => Real.exp (2 * s)) := by
        ext s
        simp only [cuspMetric, Matrix.of_apply, Matrix.cons_val_one]
        change (Real.exp (-2 * s))⁻¹ = Real.exp (2 * s)
        rw [← Real.exp_neg]; congr 1; ring
      rw [hfn]
      exact Real.tendsto_exp_atTop.comp (Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2))
    · have hd1 : deriv (fun s => Real.exp (-s)) = fun s => -Real.exp (-s) :=
        funext deriv_exp_neg
      rw [hd1]
      have hd2 : deriv (fun s => -Real.exp (-s)) t = Real.exp (-t) := by
        change deriv (-(fun s => Real.exp (-s))) t = Real.exp (-t)
        rw [deriv.neg, deriv_exp_neg, neg_neg]
      rw [hd2]
      have hne : Real.exp (-t) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]
    · rw [harea_eq]; exact harea.1.const_mul (2 * Real.pi)
    · rw [harea_eq, MeasureTheory.integral_const_mul, harea.2]
      ring_nf
    · have hfn : (fun R : ℝ => ∫ _ in (0 : ℝ)..R, (1 : ℝ)) = fun R => R := by
        ext R; simp
      rw [hfn]; exact Filter.tendsto_id
  · -- (2) Upper half-plane and punctured unit disk coordinate realizations
    intro t θ
    have hd_e : deriv (fun s => Real.exp s) t = Real.exp t := (Real.hasDerivAt_exp t).deriv
    have hd_en : deriv (fun s => Real.exp (-s)) t = -Real.exp (-t) := deriv_exp_neg t
    have hd_cos : deriv (fun φ => Real.cos φ) θ = -Real.sin θ := (Real.hasDerivAt_cos θ).deriv
    have hd_sin : deriv (fun φ => Real.sin φ) θ = Real.cos θ := (Real.hasDerivAt_sin θ).deriv
    have hnorm : (diskMap t θ).1 ^ 2 + (diskMap t θ).2 ^ 2 = Real.exp (-2 * t) := by
      simp only [diskMap]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      nlinarith
    have hdt1 : deriv (fun s => (diskMap s θ).1) t = -Real.exp (-t) * Real.cos θ := by
      have h : HasDerivAt (fun s => Real.exp (-1 * s) * Real.cos θ) (-Real.exp (-t) * Real.cos θ) t :=
        ((hasDerivAt_exp_lin (-1) t).mul_const (Real.cos θ)).congr_deriv (by ring_nf)
      simpa only [diskMap, neg_one_mul] using h.deriv
    have hdt2 : deriv (fun s => (diskMap s θ).2) t = -Real.exp (-t) * Real.sin θ := by
      have h : HasDerivAt (fun s => Real.exp (-1 * s) * Real.sin θ) (-Real.exp (-t) * Real.sin θ) t :=
        ((hasDerivAt_exp_lin (-1) t).mul_const (Real.sin θ)).congr_deriv (by ring_nf)
      simpa only [diskMap, neg_one_mul] using h.deriv
    have hdθ1 : deriv (fun φ => (diskMap t φ).1) θ = Real.exp (-t) * (-Real.sin θ) :=
      ((Real.hasDerivAt_cos θ).const_mul (Real.exp (-t))).deriv
    have hdθ2 : deriv (fun φ => (diskMap t φ).2) θ = Real.exp (-t) * Real.cos θ :=
      ((Real.hasDerivAt_sin θ).const_mul (Real.exp (-t))).deriv
    have hdt_sq : deriv (fun s => (diskMap s θ).1) t ^ 2 + deriv (fun s => (diskMap s θ).2) t ^ 2 =
        Real.exp (-2 * t) := by
      rw [hdt1, hdt2]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      nlinarith
    refine ⟨?_, ?_, ?_, hnorm, hdt_sq, ?_, ?_, ?_⟩
    · simp only [uhpMap, deriv_const', hd_e]
      have hne : Real.exp t ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne]; ring
    · simp only [uhpMap, deriv_id'', deriv_const']
      rw [one_pow, zero_pow two_ne_zero, add_zero, one_div, ← Real.exp_nat_mul,
        ← Real.exp_neg]
      congr 1; push_cast; ring
    · simp only [uhpMap, deriv_const', deriv_id'', hd_e]; ring
    · rw [hdθ1, hdθ2]
      have hsc := Real.sin_sq_add_cos_sq θ
      have hexp : Real.exp (-t) ^ 2 = Real.exp (-2 * t) := by
        rw [pow_two, ← Real.exp_add]; congr 1; ring
      nlinarith
    · rw [hdt1, hdt2, hdθ1, hdθ2]; ring
    · intro ht
      rw [hdt_sq, hnorm]
      have heq : Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) := by
        rw [← Real.exp_add]; congr 1; ring
      have hsqrt : Real.sqrt (Real.exp (-2 * t)) = Real.exp (-t) := by
        rw [heq, Real.sqrt_mul_self (Real.exp_pos _).le]
      rw [hsqrt, Real.log_exp]
      have hne : Real.exp (-2 * t) ≠ 0 := (Real.exp_pos _).ne'
      field_simp [hne, ht.ne']
  · -- (3) Unweighted L^2 failure and weighted L^2 dichotomy
    intro T α
    refine ⟨?_, ?_, ?_⟩
    · have hfn : (fun R : ℝ => ∫ _ in T..R, (1 : ℝ)) = fun R => R - T := by
        ext R; simp
      rw [hfn]
      exact Filter.tendsto_atTop_add_const_right _ (-T) Filter.tendsto_id
    · intro hα
      have hfn : (fun s => Real.exp (α * s) * Real.exp (-s)) =
          (fun s => Real.exp (-(1 - α) * s)) := by
        ext s; rw [exp_combine]; congr 1; ring
      rw [hfn]
      have h := integral_exp_neg_mul_Ioi (c := 1 - α) (T := T) (by linarith)
      refine ⟨h.1, ?_⟩
      rw [h.2]; congr 2; ring
    · intro hα
      have hfn : (fun s => Real.exp (α * s) * Real.exp (-s)) =
          (fun s => Real.exp ((α - 1) * s)) := funext (exp_combine α)
      rw [hfn]
      exact not_integrableOn_exp_nonneg_Ioi (by linarith)
  · -- (4) Weighted Hardy and cusp-Poincare inequalities on [a, b]
    intro u a b hu hab hua
    have hu_diff : Differentiable ℝ u := hu.differentiable (by norm_num)
    have hu_cont : Continuous u := hu.continuous
    have hdu_cont : Continuous (deriv u) := hu.continuous_deriv le_rfl
    refine ⟨?_, ?_, ?_⟩
    · intro ha
      have hpos : ∀ s ∈ Set.uIcc a b, s ≠ 0 := by
        intro s hs
        rw [Set.uIcc_of_le hab] at hs
        linarith [hs.1]
      have hF_deriv : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun x => -(u x) ^ 2 / x) ((u s / s) ^ 2 - 2 * ((u s / s) * deriv u s)) s := by
        intro s hs
        have hs0 : s ≠ 0 := hpos s hs
        have hsq : HasDerivAt (fun x => -(u x) ^ 2) (-(2 * u s * deriv u s)) s :=
          ((hu_diff s).hasDerivAt.pow 2).neg.congr_deriv (by ring)
        exact (hsq.div (hasDerivAt_id s) hs0).congr_deriv (by simp only [id_eq]; field_simp [hs0]; ring)
      have hcont1 : ContinuousOn (fun s => (u s / s) ^ 2) (Set.uIcc a b) :=
        ((hu_cont.continuousOn.div continuousOn_id (fun s hs => hpos s hs)).pow 2)
      have hcont2p : ContinuousOn (fun s => (u s / s) * deriv u s) (Set.uIcc a b) :=
        (hu_cont.continuousOn.div continuousOn_id (fun s hs => hpos s hs)).mul hdu_cont.continuousOn
      have hcont2 : ContinuousOn (fun s => 2 * ((u s / s) * deriv u s)) (Set.uIcc a b) :=
        continuousOn_const.mul hcont2p
      have hcont3 : ContinuousOn (fun s => (deriv u s) ^ 2) (Set.uIcc a b) :=
        (hdu_cont.pow 2).continuousOn
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((hcont1.sub hcont2).intervalIntegrable)
      rw [intervalIntegral.integral_sub hcont1.intervalIntegrable hcont2.intervalIntegrable,
        intervalIntegral.integral_const_mul, hua] at hftc
      have hid : ∫ s in a..b, (u s / s) ^ 2 = -(u b) ^ 2 / b + 2 * ∫ s in a..b, (u s / s) * deriv u s := by
        norm_num at hftc; linarith
      refine ⟨hid, ?_⟩
      have hbd : 0 ≤ (u b) ^ 2 / b := div_nonneg (sq_nonneg _) (by linarith)
      have hpoint : ∀ s ∈ Set.Icc a b,
          2 * ((u s / s) * deriv u s) ≤ (1 / 2 : ℝ) * (u s / s) ^ 2 + 2 * (deriv u s) ^ 2 := by
        intro s _; nlinarith [sq_nonneg (u s / s - 2 * deriv u s)]
      have hle : ∫ s in a..b, 2 * ((u s / s) * deriv u s) ≤
          ∫ s in a..b, ((1 / 2 : ℝ) * (u s / s) ^ 2 + 2 * (deriv u s) ^ 2) :=
        intervalIntegral.integral_mono_on hab
          hcont2.intervalIntegrable
          ((hcont1.const_mul (1 / 2 : ℝ)).add (hcont3.const_mul (2 : ℝ))).intervalIntegrable
          hpoint
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        ((hcont1.const_mul (1 / 2 : ℝ)).intervalIntegrable)
        ((hcont3.const_mul (2 : ℝ)).intervalIntegrable)
      rw [intervalIntegral.integral_const_mul] at hle
      change 2 * ∫ s in a..b, (u s / s) * deriv u s ≤
        (∫ s in a..b, (1 / 2 : ℝ) * (u s / s) ^ 2 + 2 * (deriv u s) ^ 2) at hle
      have hadd' : (∫ s in a..b, (1 / 2 : ℝ) * (u s / s) ^ 2 + 2 * (deriv u s) ^ 2) =
          ((1 / 2 : ℝ) * ∫ s in a..b, (u s / s) ^ 2) + (2 * ∫ s in a..b, (deriv u s) ^ 2) := by
        rw [hadd, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      rw [neg_div] at hid
      linarith
    · -- Cusp-Poincare identity
      have hF_deriv : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun x => -Real.exp (-x) * (u x) ^ 2)
            (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-s)) s := by
          have h := (hasDerivAt_exp_lin (-1) s).neg
          have hfn : (fun x : ℝ => -Real.exp (-x)) = fun x => -Real.exp (-1 * x) := by ext x; ring_nf
          rw [hfn]; exact h.congr_deriv (by ring_nf)
        have h2 : HasDerivAt (fun x => (u x) ^ 2) (2 * u s * deriv u s) s :=
          ((hu_diff s).hasDerivAt.pow 2).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hc1 : Continuous (fun s => Real.exp (-s) * (u s) ^ 2) :=
        (Real.continuous_exp.comp continuous_neg).mul (hu_cont.pow 2)
      have hc2 : Continuous (fun s => Real.exp (-s) * u s * deriv u s) :=
        ((Real.continuous_exp.comp continuous_neg).mul hu_cont).mul hdu_cont
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((hc1.sub (hc2.const_mul 2)).intervalIntegrable a b)
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (hc1.intervalIntegrable a b)
        ((hc2.const_mul 2).intervalIntegrable a b)
      have hmul2 : ∫ s in a..b, 2 * (Real.exp (-s) * u s * deriv u s) =
          2 * ∫ s in a..b, Real.exp (-s) * u s * deriv u s :=
        intervalIntegral.integral_const_mul 2 _
      change ∫ s in a..b, (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) = _ at hftc
      change ∫ s in a..b, (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) =
        (∫ s in a..b, Real.exp (-s) * (u s) ^ 2) - ∫ s in a..b, 2 * (Real.exp (-s) * u s * deriv u s) at hsub
      rw [hua] at hftc; norm_num at hftc; linarith
    · -- Cusp-Poincare inequality: lambda_1 >= 1/4
      have hF_deriv : ∀ s ∈ Set.uIcc a b,
          HasDerivAt (fun x => -Real.exp (-x) * (u x) ^ 2)
            (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) s := by
        intro s _
        have h1 : HasDerivAt (fun x => -Real.exp (-x)) (Real.exp (-s)) s := by
          have h := (hasDerivAt_exp_lin (-1) s).neg
          have hfn : (fun x : ℝ => -Real.exp (-x)) = fun x => -Real.exp (-1 * x) := by ext x; ring_nf
          rw [hfn]; exact h.congr_deriv (by ring_nf)
        have h2 : HasDerivAt (fun x => (u x) ^ 2) (2 * u s * deriv u s) s :=
          ((hu_diff s).hasDerivAt.pow 2).congr_deriv (by ring)
        exact (h1.mul h2).congr_deriv (by ring)
      have hc1 : Continuous (fun s => Real.exp (-s) * (u s) ^ 2) :=
        (Real.continuous_exp.comp continuous_neg).mul (hu_cont.pow 2)
      have hc2 : Continuous (fun s => Real.exp (-s) * u s * deriv u s) :=
        ((Real.continuous_exp.comp continuous_neg).mul hu_cont).mul hdu_cont
      have hc3 : Continuous (fun s => Real.exp (-s) * (deriv u s) ^ 2) :=
        (Real.continuous_exp.comp continuous_neg).mul (hdu_cont.pow 2)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
        ((hc1.sub (hc2.const_mul 2)).intervalIntegrable a b)
      have hsub := intervalIntegral.integral_sub (μ := MeasureTheory.volume)
        (hc1.intervalIntegrable a b)
        ((hc2.const_mul 2).intervalIntegrable a b)
      have hmul2 : ∫ s in a..b, 2 * (Real.exp (-s) * u s * deriv u s) =
          2 * ∫ s in a..b, Real.exp (-s) * u s * deriv u s :=
        intervalIntegral.integral_const_mul 2 _
      change ∫ s in a..b, (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) = _ at hftc
      change ∫ s in a..b, (Real.exp (-s) * (u s) ^ 2 - 2 * (Real.exp (-s) * u s * deriv u s)) =
        (∫ s in a..b, Real.exp (-s) * (u s) ^ 2) - ∫ s in a..b, 2 * (Real.exp (-s) * u s * deriv u s) at hsub
      rw [hua] at hftc; norm_num at hftc
      have hid : ∫ s in a..b, Real.exp (-s) * (u s) ^ 2 =
          -Real.exp (-b) * (u b) ^ 2 + 2 * ∫ s in a..b, Real.exp (-s) * u s * deriv u s := by
        linarith
      have hbd : 0 ≤ Real.exp (-b) * (u b) ^ 2 := mul_nonneg (Real.exp_pos _).le (sq_nonneg _)
      have hle : ∫ s in a..b, 2 * (Real.exp (-s) * u s * deriv u s) ≤
          ∫ s in a..b, ((1 / 2 : ℝ) * (Real.exp (-s) * (u s) ^ 2) +
            2 * (Real.exp (-s) * (deriv u s) ^ 2)) :=
        intervalIntegral.integral_mono_on hab
          ((hc2.const_mul 2).intervalIntegrable a b)
          (((hc1.const_mul (1 / 2 : ℝ)).add (hc3.const_mul 2)).intervalIntegrable a b)
          (fun s _ => by nlinarith [Real.exp_pos (-s), sq_nonneg (u s - 2 * deriv u s)])
      have hadd := intervalIntegral.integral_add (μ := MeasureTheory.volume)
        ((hc1.const_mul (1 / 2 : ℝ)).intervalIntegrable a b)
        ((hc3.const_mul 2).intervalIntegrable a b)
      change ∫ s in a..b, ((1 / 2 : ℝ) * (Real.exp (-s) * (u s) ^ 2) + 2 * (Real.exp (-s) * (deriv u s) ^ 2)) =
        (∫ s in a..b, (1 / 2 : ℝ) * (Real.exp (-s) * (u s) ^ 2)) +
          ∫ s in a..b, 2 * (Real.exp (-s) * (deriv u s) ^ 2) at hadd
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hadd
      rw [hmul2] at hle
      linarith
  · -- (5) Radial cusp Laplacian spectrum and L^2 mode dichotomy
    intro T r ξ t
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hd1 : deriv (fun s => Real.exp (r * s)) = fun s => r * Real.exp (r * s) :=
        funext (deriv_exp_lin r)
      simp only [cuspLap, hd1, deriv_const_mul_field r, deriv_exp_lin]
      ring
    · have hmode1 : ∀ s : ℝ,
          HasDerivAt (fun x => Real.exp (x / 2) * Real.cos (ξ * x))
            (Real.exp (s / 2) * ((1 / 2 : ℝ) * Real.cos (ξ * s) - ξ * Real.sin (ξ * s))) s := by
        intro s
        have he : HasDerivAt (fun x => Real.exp (x / 2)) ((1 / 2 : ℝ) * Real.exp (s / 2)) s := by
          have h := hasDerivAt_exp_lin (1 / 2) s
          simpa only [show ∀ x : ℝ, (1 / 2 : ℝ) * x = x / 2 by intro x; ring] using h
        have hlin : HasDerivAt (fun x => ξ * x) ξ s := by simpa using (hasDerivAt_id s).const_mul ξ
        have hc : HasDerivAt (fun x => Real.cos (ξ * x)) (-Real.sin (ξ * s) * ξ) s :=
          (Real.hasDerivAt_cos (ξ * s)).comp s hlin
        exact (he.mul hc).congr_deriv (by ring)
      have hd1 : deriv (fun s => Real.exp (s / 2) * Real.cos (ξ * s)) =
          fun s => Real.exp (s / 2) * ((1 / 2 : ℝ) * Real.cos (ξ * s) - ξ * Real.sin (ξ * s)) :=
        funext fun s => (hmode1 s).deriv
      have hmode2 : HasDerivAt
          (fun x => Real.exp (x / 2) * ((1 / 2 : ℝ) * Real.cos (ξ * x) - ξ * Real.sin (ξ * x)))
          (Real.exp (t / 2) * (((1 / 4 : ℝ) - ξ ^ 2) * Real.cos (ξ * t) - ξ * Real.sin (ξ * t))) t := by
        have he : HasDerivAt (fun x => Real.exp (x / 2)) ((1 / 2 : ℝ) * Real.exp (t / 2)) t := by
          have h := hasDerivAt_exp_lin (1 / 2) t
          simpa only [show ∀ x : ℝ, (1 / 2 : ℝ) * x = x / 2 by intro x; ring] using h
        have hlin : HasDerivAt (fun x => ξ * x) ξ t := by simpa using (hasDerivAt_id t).const_mul ξ
        have hc : HasDerivAt (fun x => Real.cos (ξ * x)) (-Real.sin (ξ * t) * ξ) t :=
          (Real.hasDerivAt_cos (ξ * t)).comp t hlin
        have hs : HasDerivAt (fun x => Real.sin (ξ * x)) (Real.cos (ξ * t) * ξ) t :=
          (Real.hasDerivAt_sin (ξ * t)).comp t hlin
        exact (he.mul ((hc.const_mul (1 / 2)).sub (hs.const_mul ξ))).congr_deriv (by
          simp only [Pi.sub_apply]; ring)
      simp only [cuspLap, hd1, hmode2.deriv]; ring
    · have hfn : (fun s => Real.exp (-s) * (Real.exp (r * s)) ^ 2) =
          (fun s => Real.exp ((2 * r - 1) * s)) := funext (exp_mode_combine r)
      rw [hfn]
      constructor
      · intro hint; by_contra hge; push Not at hge
        exact not_integrableOn_exp_nonneg_Ioi (by linarith) hint
      · intro hlt
        exact integrableOn_exp_mul_Ioi (by linarith) T
    · intro hlt
      have hfn : (fun s => Real.exp (-s) * (Real.exp (r * s)) ^ 2) =
          (fun s => Real.exp (-(1 - 2 * r) * s)) := by
        ext s; rw [exp_mode_combine]; congr 1; ring
      rw [hfn]
      have h := (integral_exp_neg_mul_Ioi (c := 1 - 2 * r) (T := T) (by linarith)).2
      rw [h]; congr 2; ring
