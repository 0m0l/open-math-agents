import OMAStatements.S_mo_331531
import Mathlib
open Filter Topology in
theorem p1_331531 (y : ℂ → ℂ) (hy : AnalyticAt ℂ y 0) (h0 : y 0 = 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, ‖z‖ < r → 0 < (y z).re := by
  have hc : ContinuousAt (fun z => (y z).re) 0 :=
    Complex.continuous_re.continuousAt.comp hy.continuousAt
  have : ∀ᶠ z in 𝓝 (0:ℂ), 0 < (y z).re := by
    apply hc.eventually
    simp only [h0, Complex.one_re]
    exact Ioi_mem_nhds (by norm_num)
  obtain ⟨r, hr, hb⟩ := Metric.eventually_nhds_iff_ball.1 this
  refine ⟨r, hr, fun z hz => hb z ?_⟩
  simpa [Metric.mem_ball, dist_zero_right] using hz

theorem dinv_331531 : deriv (fun z : ℂ => 1 / z) = fun z => -(z ^ 2)⁻¹ := by
  funext z
  simp only [one_div]
  exact deriv_inv

theorem ddinv_331531 (z : ℂ) (hz : z ≠ 0) :
    HasDerivAt (fun z : ℂ => -(z ^ 2)⁻¹) (2 / z ^ 3) z := by
  have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * z) z := by
    simpa using hasDerivAt_pow 2 z
  have h2 := (h1.inv (pow_ne_zero 2 hz)).neg
  refine h2.congr_deriv ?_
  field_simp

theorem sol_331531 :
    OMA.S_mo_331531.SolvesHeunNearZero 2 1 1 1 0 2 (fun z => 1 / z) := by
  refine ⟨by norm_num, by norm_num, by norm_num, 1, by norm_num, ?_⟩
  intro z _ hz0 hz1 hza
  rw [dinv_331531, (ddinv_331531 z hz0).deriv]
  refine ⟨?_, ?_, ?_⟩
  · exact (differentiableAt_const _).div differentiableAt_id hz0
  · exact (ddinv_331531 z hz0).differentiableAt
  · have h1 : z - 1 ≠ 0 := sub_ne_zero.2 hz1
    have h2 : z - 2 ≠ 0 := sub_ne_zero.2 hza
    push_cast
    field_simp
    ring

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_331531.main := by
  refine ⟨fun a q α β δ γ y _ hy h0 => p1_331531 y hy h0, ?_⟩
  refine ⟨2, 1, 1, 1, 0, fun z => 1 / z, sol_331531, ?_, ?_⟩
  · apply tendsto_nhdsWithin_congr (f := fun _ : ℂ => (1:ℂ))
    · intro z hz
      have : z ≠ 0 := hz
      field_simp
    · exact tendsto_const_nhds
  · intro r hr
    refine ⟨⟨(r/2 : ℝ), ?_, ?_, ?_⟩, ⟨(-(r/2) : ℝ), ?_, ?_, ?_⟩⟩
    · simp [abs_of_pos hr]; linarith
    · simp [abs_of_pos hr]; linarith
    · simp; positivity
    · simp [abs_of_pos hr]; linarith
    · simp [abs_of_pos hr]; linarith
    · simp only [one_div, Complex.inv_re, Complex.ofReal_re, Complex.normSq_ofReal]
      have : 0 < r / 2 := by linarith
      have : 0 < (-(r/2)) * (-(r/2)) := by nlinarith
      apply div_neg_of_neg_of_pos <;> linarith
