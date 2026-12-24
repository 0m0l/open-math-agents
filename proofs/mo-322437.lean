import OMAStatements.S_mo_322437
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv

open OMA.S_mo_322437 Set Filter Topology Real

namespace Oscillation

noncomputable def wave (x : ℝ) := x ^ 2 * sin (1 / x)

lemma wave_zero : HasDerivAt wave 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have h : Tendsto (fun x : ℝ => |x|) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    simpa using (continuous_abs.continuousWithinAt :
      ContinuousWithinAt (fun x : ℝ => |x|) ({0}ᶜ) 0).tendsto
  refine squeeze_zero_norm (fun x => ?_) h
  rw [slope_def_field, Real.norm_eq_abs]
  have he : (wave x - wave 0) / (x - 0) = x * sin (1 / x) := by
    by_cases hx : x = 0
    · simp [hx, wave]
    simp [wave]
    field_simp
  rw [he, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

lemma wave_deriv {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt wave (2 * x * sin (1 / x) - cos (1 / x)) x := by
  have hi := hasDerivAt_id' x
  have hs := ((hasDerivAt_const x (1 : ℝ)).div hi hx).sin
  convert (hi.pow 2).mul hs using 1
    <;> first | rfl | (simp only [Pi.div_apply, Pi.pow_apply]; field_simp; ring)

noncomputable def rate (x : ℝ) :=
  1 + (1 / 10 : ℝ) * ((2 * x * sin (1 / x) / (1 + x ^ 2) - cos (1 / x)) / (1 + x ^ 2))

lemma chart_eq : d1ChartMap = fun x => x + (1 / 10 : ℝ) * (wave x / (1 + x ^ 2)) := by
  ext x
  unfold d1ChartMap wave
  ring

lemma chart_zero : HasDerivAt d1ChartMap 1 0 := by
  rw [chart_eq]
  have hh := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).add ((hasDerivAt_id' (0 : ℝ)).pow 2)
  convert (hasDerivAt_id' (0 : ℝ)).add
    ((wave_zero.div hh (by norm_num)).const_mul (1 / 10 : ℝ)) using 1
    <;> first | rfl | norm_num [wave]

lemma chart_deriv {x : ℝ} (hx : x ≠ 0) : HasDerivAt d1ChartMap (rate x) x := by
  rw [chart_eq]
  have hi := hasDerivAt_id' x
  have hh := (hasDerivAt_const x (1 : ℝ)).add (hi.pow 2)
  convert hi.add (((wave_deriv hx).div hh (show 1 + x ^ 2 ≠ 0 by positivity)).const_mul (1 / 10 : ℝ)) using 1
    <;> first | rfl | (simp [rate, wave, Pi.add_apply]; field_simp; ring)

lemma noninj_deriv {x d : ℝ} (h : HasDerivAt wave d x) :
    HasDerivAt d1NonInjMap (1 + 2 * d) x := by
  have he : d1NonInjMap = fun y => y + 2 * wave y := by
    ext y
    simp [d1NonInjMap, wave, mul_assoc]
  rw [he]
  exact (hasDerivAt_id' x).add (h.const_mul 2)

lemma noninj_zero : HasDerivAt d1NonInjMap 1 0 := by
  simpa using noninj_deriv wave_zero

lemma sample {ε : ℝ} (hε : 0 < ε) :
    ∃ x : ℝ, 0 < x ∧ x < ε ∧ sin (1 / x) = 0 ∧ cos (1 / x) = 1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((1 / ε) / (2 * π))
  have h : 1 / ε < (n : ℝ) * (2 * π) := (div_lt_iff₀ (by positivity)).mp hn
  have hp := lt_trans (by positivity : 0 < 1 / ε) h
  refine ⟨1 / (n * (2 * π)), by positivity, ?_, ?_, ?_⟩
  · simpa using one_div_lt_one_div_of_lt (by positivity) h
  · rw [one_div_one_div]
    have hs := sin_sq_add_cos_sq (n * (2 * π))
    rw [cos_nat_mul_two_pi] at hs
    nlinarith
  · rw [one_div_one_div, cos_nat_mul_two_pi]

lemma noninj_diff : Differentiable ℝ d1NonInjMap := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact noninj_zero.differentiableAt
  exact (noninj_deriv (wave_deriv hx)).differentiableAt

lemma fails_inj (ε : ℝ) (hε : 0 < ε) : ¬ InjOn d1NonInjMap (Ioo (-ε) ε) := by
  intro hi
  rcases ContinuousOn.strictMonoOn_of_injOn_Ioo (neg_lt_self hε)
      noninj_diff.continuous.continuousOn hi with hm | hm
  · obtain ⟨x, hx, hxe, hs, hc⟩ := sample hε
    have h := hm.monotoneOn.derivWithin_nonneg (x := x)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (lt_trans (neg_neg_of_pos hε) hx) hxe),
      (noninj_deriv (wave_deriv hx.ne')).deriv, hs, hc] at h
    norm_num at h
  · have h := hm.antitoneOn.derivWithin_nonpos (x := 0)
    rw [derivWithin_of_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hε) hε), noninj_zero.deriv] at h
    norm_num at h

lemma chart_discont : ¬ Continuous (deriv d1ChartMap) := by
  intro h
  obtain ⟨δ, hd, he⟩ := Metric.continuousAt_iff.mp (h.continuousAt (x := 0))
    (1 / 20) (by norm_num)
  obtain ⟨x, hx, hxe, hs, hc⟩ := sample (lt_min hd zero_lt_one)
  have hh := he (x := x) (by simpa [Real.dist_eq, abs_of_pos hx] using (lt_min_iff.mp hxe).1)
  rw [Real.dist_eq, chart_zero.deriv, (chart_deriv hx.ne').deriv, rate, hs, hc] at hh
  have hlo := (abs_lt.mp hh).1
  have hx1 := (lt_min_iff.mp hxe).2
  have hd' : 0 < 1 + x ^ 2 := by positivity
  simp only [mul_zero, zero_div] at hlo
  field_simp at hlo
  nlinarith

lemma chart_diff : Differentiable ℝ d1ChartMap := by
  intro x
  by_cases hx : x = 0
  · subst x
    exact chart_zero.differentiableAt
  exact (chart_deriv hx).differentiableAt

lemma chart_pos (x : ℝ) : 0 < deriv d1ChartMap x := by
  by_cases hx : x = 0
  · subst x
    rw [chart_zero.deriv]
    norm_num
  rw [(chart_deriv hx).deriv, rate]
  have hd : 0 < 1 + x ^ 2 := by positivity
  have hb : -1 ≤ 2 * x * sin (1 / x) / (1 + x ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith [sq_nonneg (x + sin (1 / x)), sin_sq_add_cos_sq (1 / x),
      sq_nonneg (cos (1 / x))]
  have hh : -2 ≤ (2 * x * sin (1 / x) / (1 + x ^ 2) - cos (1 / x)) / (1 + x ^ 2) := by
    rw [le_div_iff₀ hd]
    nlinarith [cos_le_one (1 / x)]
  linarith

lemma chart_bound (x : ℝ) : |d1ChartMap x - x| ≤ 1 := by
  rw [d1ChartMap, add_sub_cancel_left, abs_mul, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 1 / 10),
    abs_of_nonneg (show 0 ≤ x ^ 2 / (1 + x ^ 2) by positivity)]
  have he : x ^ 2 / (1 + x ^ 2) ≤ 1 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  exact (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)).trans (by linarith)

lemma chart_surj : Function.Surjective d1ChartMap := by
  intro y
  have h₁ := (abs_le.mp (chart_bound (y - 1))).2
  have h₂ := (abs_le.mp (chart_bound (y + 1))).1
  obtain ⟨x, _, he⟩ := intermediate_value_Icc (show y - 1 ≤ y + 1 by linarith)
    chart_diff.continuous.continuousOn (show y ∈ Icc _ _ from ⟨by linarith, by linarith⟩)
  exact ⟨x, he⟩

noncomputable def chart : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective d1ChartMap (strictMono_of_deriv_pos chart_pos)
    chart_surj).toHomeomorph

lemma inverse_deriv (y : ℝ) :
    HasDerivAt chart.symm (deriv d1ChartMap (chart.symm y))⁻¹ y := by
  exact HasDerivAt.of_local_left_inverse chart.symm.continuous.continuousAt
    (chart_diff _).hasDerivAt (chart_pos _).ne' (Eventually.of_forall chart.apply_symm_apply)

lemma inverse_not_smooth : ¬ ContDiff ℝ 1 chart.symm := by
  intro h
  have hc := h.continuous_deriv_one.comp chart.continuous
  have he : deriv chart.symm ∘ chart = fun x => (deriv d1ChartMap x)⁻¹ := by
    ext x
    simp only [Function.comp_apply, (inverse_deriv _).deriv, Homeomorph.symm_apply_apply]
  rw [he] at hc
  apply chart_discont
  simpa only [Pi.inv_def, inv_inv] using hc.inv₀ (fun x => inv_ne_zero (chart_pos x).ne')

lemma tangent_discont :
    ¬ Continuous (fun p : ℝ × ℝ => (d1ChartMap p.1, deriv d1ChartMap p.1 * p.2)) := by
  intro h
  apply chart_discont
  have hc : Continuous (fun x : ℝ => (x, (1 : ℝ))) := continuous_id.prodMk continuous_const
  simpa [Function.comp_def] using h.snd.comp hc

lemma regular (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F]
    (k : ℕ) (hk : 1 ≤ k) (f : E → F)
    (hf : ∀ m : ℕ, m < k → Differentiable ℝ (iteratedFDeriv ℝ m f)) :
    ContDiff ℝ ((k - 1 : ℕ) : ℕ∞) f := by
  rw [contDiff_iff_continuous_differentiable]
  constructor
  · intro m hm
    have hm' : m ≤ k - 1 := by exact_mod_cast hm
    exact (hf m (by omega)).continuous
  · intro m hm
    have hm' : m < k - 1 := by exact_mod_cast hm
    exact hf m (by omega)

end Oscillation

open Oscillation

theorem OMA.solution : type_of% @OMA.S_mo_322437.main := by
  refine ⟨⟨chart, fun _ => rfl, chart_diff, fun y => (inverse_deriv y).differentiableAt,
    ?_, inverse_not_smooth⟩, ⟨noninj_diff, noninj_zero, fails_inj⟩, tangent_discont, regular⟩
  exact fun h => chart_discont h.continuous_deriv_one
