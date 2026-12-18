import OMAStatements.S_mo_498811
import Mathlib

open MeasureTheory Set OMA.S_mo_498811 in
theorem OMA.solution : type_of% @OMA.S_mo_498811.main := by
  intro N hN
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hcont : Continuous (wave N) := by unfold wave; fun_prop
  have hmem : ∀ t : ℝ, wave N t ∈ Ico (0 : ℝ) 1 := by
    intro t
    have h1 := Real.neg_one_le_cos (2 * Real.pi * N * t)
    have h2 := Real.cos_le_one (2 * Real.pi * N * t)
    simp only [wave, mem_Ico]
    constructor <;> linarith
  have hocc : occupation N (Ico 0 1) = 1 := by
    unfold occupation
    rw [Measure.map_apply hcont.measurable measurableSet_Ico]
    have : wave N ⁻¹' Ico 0 1 = univ := by
      ext t; simp only [mem_preimage, mem_univ, iff_true]; exact hmem t
    rw [this, Measure.restrict_apply_univ, Real.volume_Ioc]
    simp
  have hint : (∫ t in (0 : ℝ)..1, wave N t) = 1 / 2 := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun t : ℝ => Real.sin ((2 * Real.pi * N) * t) / (8 * Real.pi * N) + t / 2)
        (wave N t) t := by
      intro t _
      have h1 : HasDerivAt (fun t : ℝ => (2 * Real.pi * N) * t) (2 * Real.pi * N) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * Real.pi * N)
      have h2 := ((h1.sin).div_const (8 * Real.pi * N)).add ((hasDerivAt_id t).div_const 2)
      refine h2.congr_deriv ?_
      unfold wave; field_simp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable _ _)]
    have : Real.sin (2 * Real.pi * N * 1) = 0 := by
      rw [mul_one, show 2 * Real.pi * N = ((2 * N : ℕ) : ℝ) * Real.pi by push_cast; ring]
      exact Real.sin_nat_mul_pi _
    simp only [this, mul_zero, Real.sin_zero, zero_div, add_zero]
    norm_num
  have hmean : (∫ x, x ∂occupation N) = 1 / 2 := by
    unfold occupation
    have hm := integral_map (μ := volume.restrict (Ioc (0 : ℝ) 1)) hcont.measurable.aemeasurable
      (f := fun x : ℝ => x) measurable_id.aestronglyMeasurable
    rw [hm]
    rw [← hint, intervalIntegral.integral_of_le zero_le_one]
  have hval : valueRule N = 1 / 2 := by
    unfold valueRule; rw [hocc]; simp
  have htime : timeRule N = 3 / 4 := by
    unfold timeRule
    have : ∀ k ∈ Finset.range N, wave N ((k : ℝ) / N) = 3 / 4 := by
      intro k _
      unfold wave
      have : 2 * Real.pi * N * ((k : ℝ) / N) = (k : ℝ) * (2 * Real.pi) := by
        field_simp
      rw [this, Real.cos_nat_mul_two_pi]
      norm_num
    rw [Finset.sum_congr rfl this, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  refine ⟨hcont, hmem, hocc, hint, hmean, hval, htime, ?_, ?_⟩
  · rw [hval, hint]; simp
  · rw [htime, hint]; norm_num
