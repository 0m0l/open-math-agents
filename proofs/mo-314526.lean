import OMAStatements.S_mo_314526
import Mathlib

namespace P314526
open MeasureTheory

theorem tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (h2 : Integrable (fun ω => Z ω ^ 2) μ) (C R : ℝ) (hR : 0 < R)
    (hC : ∫ ω, Z ω ^ 2 ∂μ ≤ C) : μ.real {ω | R ≤ |Z ω|} ≤ C / R ^ 2 := by
  have hm := mul_meas_ge_le_integral_of_nonneg (μ := μ)
    (Filter.Eventually.of_forall (fun ω => sq_nonneg (Z ω))) h2 (R ^ 2)
  have hset : {ω | R ≤ |Z ω|} = {ω | R ^ 2 ≤ Z ω ^ 2} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [← sq_abs (Z ω), pow_le_pow_iff_left₀ hR.le (abs_nonneg _) two_ne_zero]
  rw [hset, le_div_iff₀ (by positivity)]
  linarith

theorem lower {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : Ω → ℝ) (hZ : Measurable Z) (h2 : Integrable (fun ω => Z ω ^ 2) μ)
    (h4 : Integrable (fun ω => Z ω ^ 4) μ) (v D : ℝ) (hv : 0 < v) (hD : 0 ≤ D)
    (hv2 : v ≤ ∫ ω, Z ω ^ 2 ∂μ) (h4D : ∫ ω, Z ω ^ 4 ∂μ ≤ D) :
    v ^ 2 / (2 * (D + 1)) ≤ μ.real {ω | Real.sqrt v / 2 ≤ |Z ω|} := by
  set r := Real.sqrt v / 2 with hr
  have hr2 : r ^ 2 = v / 4 := by
    rw [hr, div_pow, Real.sq_sqrt hv.le]; norm_num
  set K := 2 * (D + 1) / v with hK
  have hKpos : 0 < K := by positivity
  set A := {ω | r ≤ |Z ω|} with hA
  have hAm : MeasurableSet A := measurableSet_le measurable_const hZ.abs
  have hpt : ∀ ω, Z ω ^ 2 ≤ r ^ 2 + Z ω ^ 4 / (2 * K) + K / 2 * A.indicator 1 ω := by
    intro ω
    by_cases hω : ω ∈ A
    · rw [Set.indicator_of_mem hω, Pi.one_apply, mul_one]
      have h1 : Z ω ^ 2 ≤ Z ω ^ 4 / (2 * K) + K / 2 := by
        rw [div_add' _ _ _ (by positivity), le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (Z ω ^ 2 - K)]
      nlinarith [sq_nonneg r]
    · rw [Set.indicator_of_notMem hω, mul_zero, add_zero]
      simp only [hA, Set.mem_setOf_eq, not_le] at hω
      have h1 : Z ω ^ 2 < r ^ 2 := by
        rw [← sq_abs (Z ω)]
        exact pow_lt_pow_left₀ hω (abs_nonneg _) two_ne_zero
      have : 0 ≤ Z ω ^ 4 / (2 * K) := by positivity
      linarith
  have i0 : Integrable (fun ω => Z ω ^ 4 / (2 * K)) μ := h4.div_const _
  have i1 : Integrable (fun ω => r ^ 2 + Z ω ^ 4 / (2 * K)) μ := (integrable_const _).add i0
  have i2 : Integrable (fun ω => K / 2 * A.indicator 1 ω) μ :=
    ((integrable_const (1:ℝ)).indicator hAm).const_mul _
  have hint : Integrable (fun ω => r ^ 2 + Z ω ^ 4 / (2 * K) + K / 2 * A.indicator 1 ω) μ :=
    i1.add i2
  have hmono := integral_mono h2 hint hpt
  have e : ∫ ω, (r ^ 2 + Z ω ^ 4 / (2 * K) + K / 2 * A.indicator 1 ω) ∂μ =
      r ^ 2 + (∫ ω, Z ω ^ 4 ∂μ) / (2 * K) + K / 2 * μ.real A := by
    rw [integral_add i1 i2, integral_add (integrable_const _) i0, integral_const, integral_div,
      integral_const_mul, integral_indicator_one hAm]
    simp
  rw [e] at hmono
  have hP0 : 0 ≤ μ.real A := measureReal_nonneg
  have e1 : (∫ ω, Z ω ^ 4 ∂μ) / (2 * K) ≤ v / 4 := by
    rw [div_le_iff₀ (by positivity), hK]
    have : D ≤ D + 1 := by linarith
    field_simp
    nlinarith
  rw [hr2] at hmono
  have hKe : K / 2 * μ.real A = (D + 1) / v * μ.real A := by rw [hK]; ring
  rw [hKe] at hmono
  have key : v / 2 ≤ (D + 1) / v * μ.real A := by linarith
  rw [div_le_iff₀ (by positivity)]
  rw [div_mul_eq_mul_div, le_div_iff₀ hv] at key
  nlinarith

end P314526

open MeasureTheory P314526 in
theorem OMA.solution : type_of% @OMA.S_mo_314526.main := by
  intro Ω _ μ _ X v C D hX hv hC hD mean Y hY
  have hYm : ∀ n, Measurable (Y n) := fun n => by
    simp only [Y]
    exact (Finset.measurable_sum _ (fun i _ => (hX _).sub_const _)).div_const _
  refine ⟨fun ε hε => ?_, ?_⟩
  · refine ⟨Real.sqrt (C / ε + 1), Real.sqrt_pos.2 (by positivity), fun n => ?_⟩
    obtain ⟨h2, -, -, hC2, -⟩ := hY n
    have := tail μ (Y n) h2 C (Real.sqrt (C / ε + 1)) (Real.sqrt_pos.2 (by positivity)) hC2
    rw [Real.sq_sqrt (by positivity)] at this
    have hb : C / (C / ε + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      field_simp
      linarith
    linarith
  · refine ⟨Real.sqrt v / 2, v ^ 2 / (2 * (D + 1)), by positivity, by positivity, fun n => ?_⟩
    obtain ⟨h2, h4, hv2, -, h4D⟩ := hY n
    exact lower μ (Y n) (hYm n) h2 h4 v D hv hD hv2 h4D
