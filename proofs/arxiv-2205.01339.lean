import OMAStatements.S_arxiv_2205_01339
import Mathlib

open OMA.S_arxiv_2205_01339
open MeasureTheory

namespace Proof_2205_01339

private lemma cs_integral {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {u v : α → ℝ}
    (hu : Integrable (fun ω => u ω ^ 2) ν)
    (hv : Integrable (fun ω => v ω ^ 2) ν)
    (huv : Integrable (fun ω => u ω * v ω) ν) :
    (∫ ω, u ω * v ω ∂ν) ^ 2 ≤ (∫ ω, u ω ^ 2 ∂ν) * (∫ ω, v ω ^ 2 ∂ν) := by
  set A := ∫ ω, u ω ^ 2 ∂ν
  set B := ∫ ω, u ω * v ω ∂ν
  set D := ∫ ω, v ω ^ 2 ∂ν
  have hquad : ∀ t : ℝ, 0 ≤ A - 2 * t * B + t ^ 2 * D := by
    intro t
    have hnonneg : 0 ≤ ∫ ω, (u ω - t * v ω) ^ 2 ∂ν :=
      integral_nonneg fun ω => sq_nonneg _
    have hexp : (fun ω => (u ω - t * v ω) ^ 2) =
        fun ω => (u ω ^ 2 - (2 * t) * (u ω * v ω)) + t ^ 2 * v ω ^ 2 := by
      ext ω; ring
    have h1 : Integrable (fun ω => u ω ^ 2 - (2 * t) * (u ω * v ω)) ν :=
      hu.sub (huv.const_mul (2 * t))
    have h2 : Integrable (fun ω => t ^ 2 * v ω ^ 2) ν := hv.const_mul (t ^ 2)
    rw [hexp, integral_add h1 h2, integral_sub hu (huv.const_mul (2 * t)),
      integral_const_mul, integral_const_mul] at hnonneg
    exact hnonneg
  by_cases hD : D = 0
  · by_cases hB : B = 0
    · simp [hB, hD]
    · exfalso
      have h := hquad ((A + 1) / (2 * B))
      rw [hD, mul_zero, add_zero] at h
      have hsimp : 2 * ((A + 1) / (2 * B)) * B = A + 1 := by field_simp
      linarith
  · have hDpos : 0 < D :=
      lt_of_le_of_ne (integral_nonneg fun ω => sq_nonneg _) (Ne.symm hD)
    have h := hquad (B / D)
    have hmul := mul_le_mul_of_nonneg_right h hDpos.le
    rw [zero_mul] at hmul
    have hcalc : (A - 2 * (B / D) * B + (B / D) ^ 2 * D) * D = A * D - B ^ 2 := by
      field_simp; ring
    linarith

private lemma deriv_integral_of_diffUnderInt {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {h : α → ℝ → ℝ} {t₀ : ℝ} (hd : DiffUnderInt ν h t₀) :
    HasDerivAt (fun t => ∫ ω, h ω t ∂ν) (∫ ω, deriv (h ω) t₀ ∂ν) t₀ := by
  rcases hd with ⟨δ, hδ, B, hmeas, hint, hmeas', hBint, hbound, hderiv⟩
  have hball : Metric.ball t₀ δ ∈ nhds t₀ := Metric.ball_mem_nhds t₀ hδ
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hball hmeas hint hmeas' hbound hBint hderiv).2

private lemma lap_log_eq {f : ℝ → ℝ → ℝ} {x₀ y₀ : ℝ}
    (hpos : 0 < f x₀ y₀)
    (hdx : ∀ᶠ t in nhds x₀, DifferentiableAt ℝ (fun s => f s y₀) t)
    (hdy : ∀ᶠ t in nhds y₀, DifferentiableAt ℝ (fun s => f x₀ s) t)
    (hdxx : DifferentiableAt ℝ (fun t => px f t y₀) x₀)
    (hdyy : DifferentiableAt ℝ (fun t => py f x₀ t) y₀) :
    lap (fun x y => Real.log (f x y)) x₀ y₀ =
      (f x₀ y₀ * lap f x₀ y₀ - (px f x₀ y₀ ^ 2 + py f x₀ y₀ ^ 2) / 4) / (f x₀ y₀ ^ 2) := by
  have h1d : ∀ (g : ℝ → ℝ) (t₀ : ℝ),
      0 < g t₀ →
      (∀ᶠ t in nhds t₀, DifferentiableAt ℝ g t) →
      DifferentiableAt ℝ (fun t => deriv g t) t₀ →
      deriv (fun t => deriv (fun s => Real.log (g s)) t) t₀ =
        (g t₀ * deriv (fun t => deriv g t) t₀ - deriv g t₀ ^ 2) / (g t₀ ^ 2) := by
    intro g t₀ hgpos hgd hgdd
    have hcont : ContinuousAt g t₀ := hgd.self_of_nhds.continuousAt
    have hpos_ev : ∀ᶠ t in nhds t₀, 0 < g t :=
      hcont.eventually (Ioi_mem_nhds hgpos)
    have heq : (fun t => deriv (fun s => Real.log (g s)) t) =ᶠ[nhds t₀]
        fun t => deriv g t / g t := by
      filter_upwards [hgd, hpos_ev] with t hdt hpt
      exact (hdt.hasDerivAt.log hpt.ne').deriv
    rw [heq.deriv_eq]
    exact (hgdd.hasDerivAt.div hgd.self_of_nhds.hasDerivAt hgpos.ne').deriv.trans (by
      ring)
  have hx := h1d (fun s => f s y₀) x₀ hpos hdx hdxx
  have hy := h1d (fun s => f x₀ s) y₀ hpos hdy hdyy
  unfold lap pxx pyy px py at *
  rw [hx, hy]
  field_simp [hpos.ne']
  ring

end Proof_2205_01339

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_01339.main := by
  intro α _ ν _ g a x₀ y₀ ha hmass hgpos hdx hdy hdxx hdyy hdiff1 hdiffx hdiffy
    hint_g hint_g2 hint_px hint_py hint_px2 hint_py2 hint_pxx hint_pyy hcurv
  set C : ℝ := ν.real Set.univ
  set G : ℝ := ∫ ω, g ω x₀ y₀ ∂ν
  set Gx : ℝ := ∫ ω, px (g ω) x₀ y₀ ∂ν
  set Gy : ℝ := ∫ ω, py (g ω) x₀ y₀ ∂ν
  set Gxx : ℝ := ∫ ω, pxx (g ω) x₀ y₀ ∂ν
  set Gyy : ℝ := ∫ ω, pyy (g ω) x₀ y₀ ∂ν
  have hGpos : 0 < G := by
    refine (integral_pos_iff_support_of_nonneg (fun ω => (hgpos ω).le) hint_g).mpr ?_
    have hsupp : Function.support (fun ω => g ω x₀ y₀) = Set.univ := by
      ext ω; simp [(hgpos ω).ne']
    rw [hsupp]
    have : ν.real Set.univ ≠ 0 := hmass.ne'
    exact pos_iff_ne_zero.mpr fun h0 => this (by simp [Measure.real, h0])
  rcases hdiff1 with ⟨δ, hδ, hdx_u, hdy_u⟩
  have havg_dx_ev : ∀ᶠ t in nhds x₀,
      HasDerivAt (fun s => ∫ ω, g ω s y₀ ∂ν) (∫ ω, px (g ω) t y₀ ∂ν) t := by
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with t ht
    exact Proof_2205_01339.deriv_integral_of_diffUnderInt (hdx_u t ht)
  have havg_dy_ev : ∀ᶠ t in nhds y₀,
      HasDerivAt (fun s => ∫ ω, g ω x₀ s ∂ν) (∫ ω, py (g ω) x₀ t ∂ν) t := by
    filter_upwards [Metric.ball_mem_nhds y₀ hδ] with t ht
    exact Proof_2205_01339.deriv_integral_of_diffUnderInt (hdy_u t ht)
  have hpx_eq : (fun t => px (fun x y => ∫ ω, g ω x y ∂ν) t y₀) =ᶠ[nhds x₀]
      fun t => ∫ ω, px (g ω) t y₀ ∂ν := by
    filter_upwards [havg_dx_ev] with t ht
    exact ht.deriv
  have hpy_eq : (fun t => py (fun x y => ∫ ω, g ω x y ∂ν) x₀ t) =ᶠ[nhds y₀]
      fun t => ∫ ω, py (g ω) x₀ t ∂ν := by
    filter_upwards [havg_dy_ev] with t ht
    exact ht.deriv
  have havg_pxx_has : HasDerivAt (fun t => ∫ ω, px (g ω) t y₀ ∂ν) Gxx x₀ :=
    Proof_2205_01339.deriv_integral_of_diffUnderInt hdiffx
  have havg_pyy_has : HasDerivAt (fun t => ∫ ω, py (g ω) x₀ t ∂ν) Gyy y₀ :=
    Proof_2205_01339.deriv_integral_of_diffUnderInt hdiffy
  have havg_px : px (fun x y => ∫ ω, g ω x y ∂ν) x₀ y₀ = Gx := hpx_eq.self_of_nhds
  have havg_py : py (fun x y => ∫ ω, g ω x y ∂ν) x₀ y₀ = Gy := hpy_eq.self_of_nhds
  have havg_pxx : pxx (fun x y => ∫ ω, g ω x y ∂ν) x₀ y₀ = Gxx := by
    unfold pxx; rw [hpx_eq.deriv_eq]; exact havg_pxx_has.deriv
  have havg_pyy : pyy (fun x y => ∫ ω, g ω x y ∂ν) x₀ y₀ = Gyy := by
    unfold pyy; rw [hpy_eq.deriv_eq]; exact havg_pyy_has.deriv
  have havg_lap : lap (fun x y => ∫ ω, g ω x y ∂ν) x₀ y₀ = (Gxx + Gyy) / 4 := by
    unfold lap; rw [havg_pxx, havg_pyy]
  have havg_dxx : DifferentiableAt ℝ (fun t => px (fun x y => ∫ ω, g ω x y ∂ν) t y₀) x₀ :=
    (havg_pxx_has.congr_of_eventuallyEq hpx_eq).differentiableAt
  have havg_dyy : DifferentiableAt ℝ (fun t => py (fun x y => ∫ ω, g ω x y ∂ν) x₀ t) y₀ :=
    (havg_pyy_has.congr_of_eventuallyEq hpy_eq).differentiableAt
  have havg_dx_diff : ∀ᶠ t in nhds x₀, DifferentiableAt ℝ (fun s => ∫ ω, g ω s y₀ ∂ν) t := by
    filter_upwards [havg_dx_ev] with t ht; exact ht.differentiableAt
  have havg_dy_diff : ∀ᶠ t in nhds y₀, DifferentiableAt ℝ (fun s => ∫ ω, g ω x₀ s ∂ν) t := by
    filter_upwards [havg_dy_ev] with t ht; exact ht.differentiableAt
  have hpt : ∀ ω, a * g ω x₀ y₀ ^ 2 + (px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ +
      py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) / 4 ≤ (pxx (g ω) x₀ y₀ + pyy (g ω) x₀ y₀) / 4 := by
    intro ω
    have hc := hcurv ω
    have hl := Proof_2205_01339.lap_log_eq (hgpos ω) (hdx ω) (hdy ω) (hdxx ω) (hdyy ω)
    rw [hl] at hc
    have hgp := hgpos ω
    have hmul := mul_le_mul_of_nonneg_right hc (sq_nonneg (g ω x₀ y₀))
    have hcancel : (g ω x₀ y₀ * lap (g ω) x₀ y₀ - (px (g ω) x₀ y₀ ^ 2 + py (g ω) x₀ y₀ ^ 2) / 4) /
        (g ω x₀ y₀ ^ 2) * g ω x₀ y₀ ^ 2 =
        g ω x₀ y₀ * lap (g ω) x₀ y₀ - (px (g ω) x₀ y₀ ^ 2 + py (g ω) x₀ y₀ ^ 2) / 4 := by
      field_simp [hgp.ne']
    rw [hcancel] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul hgp.le
    unfold lap at hdiv
    field_simp [hgp.ne'] at hdiv ⊢
    linarith
  have hint_lhs : Integrable (fun ω => a * g ω x₀ y₀ ^ 2 +
      (px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ + py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) / 4) ν :=
    (hint_g2.const_mul a).add ((hint_px2.add hint_py2).div_const 4)
  have hint_rhs : Integrable (fun ω => (pxx (g ω) x₀ y₀ + pyy (g ω) x₀ y₀) / 4) ν :=
    (hint_pxx.add hint_pyy).div_const 4
  have hint_ineq := integral_mono hint_lhs hint_rhs hpt
  have hL_eq : (∫ ω, a * g ω x₀ y₀ ^ 2 +
      (px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ + py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) / 4 ∂ν) =
      a * (∫ ω, g ω x₀ y₀ ^ 2 ∂ν) +
        ((∫ ω, px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) +
          (∫ ω, py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν)) / 4 := by
    have h1 := integral_add (μ := ν)
      (f := fun ω => a * g ω x₀ y₀ ^ 2)
      (g := fun ω => (px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ + py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) / 4)
      (hint_g2.const_mul a) ((hint_px2.add hint_py2).div_const 4)
    have h2 : (∫ ω, (px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ + py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀) / 4 ∂ν) =
        ((∫ ω, px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) +
          (∫ ω, py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν)) / 4 := by
      rw [integral_div, integral_add hint_px2 hint_py2]
    have h3 : (∫ ω, a * g ω x₀ y₀ ^ 2 ∂ν) = a * ∫ ω, g ω x₀ y₀ ^ 2 ∂ν := integral_const_mul a _
    exact h1.trans (by rw [h3, h2])
  have hR_eq : (∫ ω, (pxx (g ω) x₀ y₀ + pyy (g ω) x₀ y₀) / 4 ∂ν) = (Gxx + Gyy) / 4 := by
    rw [integral_div, integral_add hint_pxx hint_pyy]
  rw [hL_eq, hR_eq] at hint_ineq
  have hcs_g : G ^ 2 ≤ C * ∫ ω, g ω x₀ y₀ ^ 2 ∂ν := by
    have h := Proof_2205_01339.cs_integral (ν := ν) (u := fun _ => (1 : ℝ))
      (v := fun ω => g ω x₀ y₀)
      (by simp)
      hint_g2
      (by simpa using hint_g)
    simpa [G, C, Measure.real] using h
  have hcs_x : Gx ^ 2 ≤ (∫ ω, px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) * G := by
    have h := Proof_2205_01339.cs_integral (ν := ν)
      (u := fun ω => px (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀))
      (v := fun ω => Real.sqrt (g ω x₀ y₀))
      (by
        convert hint_px2 using 1; ext ω
        rw [div_pow, Real.sq_sqrt (hgpos ω).le])
      (by
        convert hint_g using 1; ext ω
        exact Real.sq_sqrt (hgpos ω).le)
      (by
        convert hint_px using 1; ext ω
        exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hgpos ω)))
    have hu2 : (fun ω => (px (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀)) ^ 2) =
        fun ω => px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ := by
      ext ω; rw [div_pow, Real.sq_sqrt (hgpos ω).le]
    have hv2 : (fun ω => Real.sqrt (g ω x₀ y₀) ^ 2) = fun ω => g ω x₀ y₀ := by
      ext ω; exact Real.sq_sqrt (hgpos ω).le
    have huv : (fun ω => px (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀) * Real.sqrt (g ω x₀ y₀)) =
        fun ω => px (g ω) x₀ y₀ := by
      ext ω; exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hgpos ω))
    rw [hu2, hv2, huv] at h
    exact h
  have hcs_y : Gy ^ 2 ≤ (∫ ω, py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) * G := by
    have h := Proof_2205_01339.cs_integral (ν := ν)
      (u := fun ω => py (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀))
      (v := fun ω => Real.sqrt (g ω x₀ y₀))
      (by
        convert hint_py2 using 1; ext ω
        rw [div_pow, Real.sq_sqrt (hgpos ω).le])
      (by
        convert hint_g using 1; ext ω
        exact Real.sq_sqrt (hgpos ω).le)
      (by
        convert hint_py using 1; ext ω
        exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hgpos ω)))
    have hu2 : (fun ω => (py (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀)) ^ 2) =
        fun ω => py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ := by
      ext ω; rw [div_pow, Real.sq_sqrt (hgpos ω).le]
    have hv2 : (fun ω => Real.sqrt (g ω x₀ y₀) ^ 2) = fun ω => g ω x₀ y₀ := by
      ext ω; exact Real.sq_sqrt (hgpos ω).le
    have huv : (fun ω => py (g ω) x₀ y₀ / Real.sqrt (g ω x₀ y₀) * Real.sqrt (g ω x₀ y₀)) =
        fun ω => py (g ω) x₀ y₀ := by
      ext ω; exact div_mul_cancel₀ _ (Real.sqrt_ne_zero'.mpr (hgpos ω))
    rw [hu2, hv2, huv] at h
    exact h
  refine ⟨hGpos, ?_⟩
  rw [Proof_2205_01339.lap_log_eq hGpos havg_dx_diff havg_dy_diff havg_dxx havg_dyy,
    havg_lap, havg_px, havg_py]
  have h1 : (a / C) * G ^ 2 ≤ a * ∫ ω, g ω x₀ y₀ ^ 2 ∂ν := by
    have : G ^ 2 / C ≤ ∫ ω, g ω x₀ y₀ ^ 2 ∂ν := (div_le_iff₀ hmass).mpr (by linarith [hcs_g])
    calc (a / C) * G ^ 2 = a * (G ^ 2 / C) := by ring
      _ ≤ a * ∫ ω, g ω x₀ y₀ ^ 2 ∂ν := mul_le_mul_of_nonneg_left this ha.le
  have h2 : (Gx ^ 2 + Gy ^ 2) / G ≤
      (∫ ω, px (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) + (∫ ω, py (g ω) x₀ y₀ ^ 2 / g ω x₀ y₀ ∂ν) := by
    refine (div_le_iff₀ hGpos).mpr ?_
    linarith
  have h3 : (a / C) * G ^ 2 + (Gx ^ 2 + Gy ^ 2) / (4 * G) ≤ (Gxx + Gyy) / 4 := by
    have h2' : (Gx ^ 2 + Gy ^ 2) / (4 * G) = ((Gx ^ 2 + Gy ^ 2) / G) / 4 := by ring
    linarith
  have h4 : (a / C) * G * G ^ 2 ≤ G * (Gxx + Gyy) / 4 - (Gx ^ 2 + Gy ^ 2) / 4 := by
    have hm := mul_le_mul_of_nonneg_left h3 hGpos.le
    have : G * ((Gx ^ 2 + Gy ^ 2) / (4 * G)) = (Gx ^ 2 + Gy ^ 2) / 4 := by
      field_simp [hGpos.ne']
    linarith
  exact (le_div_iff₀ (sq_pos_of_pos hGpos)).mpr (by linarith)
