import OMAStatements.S_mo_263135
import Mathlib

open MeasureTheory Set in
theorem OMA.W230.reg_top :
    volume (regionBetween 0 (fun x : ℝ => 1 / (2 * x)) (Ioi 1)) = ⊤ := by
  rw [Measure.volume_eq_prod, volume_regionBetween_eq_lintegral' measurable_zero
    (by fun_prop) measurableSet_Ioi]
  by_contra hne
  apply not_integrableOn_Ioi_inv (a := 1)
  have hint : IntegrableOn (fun x : ℝ => 1 / (2 * x)) (Ioi 1) := by
    refine ⟨(by fun_prop : Measurable (fun x : ℝ => 1 / (2 * x))).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · have : (fun x : ℝ => ENNReal.ofReal ((fun x : ℝ => 1 / (2 * x)) x)) =
          fun y => ENNReal.ofReal (((fun x : ℝ => 1 / (2 * x)) - 0) y) := by
        funext y; simp
      rw [this]; exact lt_top_iff_ne_top.mpr hne
    · refine (ae_restrict_mem measurableSet_Ioi).mono fun x hx => ?_
      have : (0:ℝ) < x := lt_trans one_pos hx
      show (0:ℝ) ≤ 1 / (2 * x)
      positivity
  have h2 : IntegrableOn (fun x : ℝ => 2 * (1 / (2 * x))) (Ioi 1) := hint.const_mul 2
  refine h2.congr_fun (fun x hx => ?_) measurableSet_Ioi
  have : (0:ℝ) < x := lt_trans one_pos hx
  field_simp

open MeasureTheory Set in
theorem OMA.solution : type_of% @OMA.S_mo_263135.main := by
  refine ⟨0, 1, 0, 1, 2, by norm_num [OMA.S_mo_263135.cubicDiscriminant], le_rfl, ?_⟩
  rw [eq_top_iff, ← OMA.W230.reg_top]
  apply measure_mono
  rintro ⟨x, y⟩ ⟨hx, hy0, hy1⟩
  simp only [Pi.zero_apply] at hy0 hy1
  simp only [mem_Ioi] at hx
  have hx0 : (0:ℝ) < x := lt_trans one_pos hx
  have h1 : y * (2 * x) < 1 := by rwa [lt_div_iff₀ (by positivity)] at hy1
  have hxy : x * y < 1 / 2 := by nlinarith
  have hy2 : y < 1 / 2 := by nlinarith
  simp only [mem_ofPred_eq, OMA.S_mo_263135.cubic]
  have hpos : (0:ℝ) < x ^ 2 * (y ^ 2) + (y ^ 2) ^ 3 := by positivity
  push_cast
  rw [abs_of_pos (by nlinarith)]
  refine ⟨by nlinarith, ?_⟩
  have hxy0 : 0 < x * y := by positivity
  have a1 : (x * y) ^ 2 ≤ 1 / 4 := by nlinarith
  have a2 : (y ^ 2) ^ 3 ≤ (1/4) ^ 3 := by
    have : y ^ 2 ≤ 1/4 := by nlinarith
    exact pow_le_pow_left₀ (by positivity) this 3
  nlinarith
