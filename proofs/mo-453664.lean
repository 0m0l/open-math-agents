import OMAStatements.S_mo_453664
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory Set

namespace OMA.P_mo_453664

lemma gaussian_interval_ne_zero {v : NNReal} (hv : v ≠ 0) {a b : ℝ}
    (hab : a < b) : gaussianReal 0 v (Ioo a b) ≠ 0 := by
  intro h
  have hvol := gaussianReal_absolutelyContinuous' 0 hv h
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hvol
  exact (sub_pos.mpr hab).not_ge hvol

end OMA.P_mo_453664

open OMA.P_mo_453664

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453664.main) := by
  rintro ⟨R, hR, h⟩
  let t := R + 1
  have ht : 1 < t := by dsimp [t]; linarith
  have ht0 : 0 < t := by linarith
  let μ := (gaussianReal 0 (Real.toNNReal t)).prod
    (gaussianReal 0 (Real.toNNReal 1))
  let rect := Ioo (t + 1) (t + 2) ×ˢ Ioo (0 : ℝ) 1
  let m := (μ rect).toReal
  have hm : 0 < m := by
    apply ENNReal.toReal_pos _ (measure_ne_top μ rect)
    change (gaussianReal 0 (Real.toNNReal t)).prod
      (gaussianReal 0 (Real.toNNReal 1)) rect ≠ 0
    rw [show rect = Ioo (t + 1) (t + 2) ×ˢ Ioo (0 : ℝ) 1 from rfl,
      Measure.prod_prod]
    exact mul_ne_zero
      (gaussian_interval_ne_zero (Real.toNNReal_pos.mpr ht0).ne' (by linarith))
      (gaussian_interval_ne_zero (Real.toNNReal_pos.mpr (by norm_num)).ne' (by norm_num))
  let d := min 1 (m / 2)
  have hd : 0 < d := lt_min (by norm_num) (by linarith)
  have hd1 : d ≤ 1 := min_le_left _ _
  have hdm : d < m := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hRt : R < t := by dsimp [t]; linarith
  have hbound := h t (t + 1) t (t + d) hRt (by linarith) hRt (by linarith)
  have hsubset : rect ⊆ {p : ℝ × ℝ | t ≤ p.1 ∧ t + d ≤ p.1 + p.2} := by
    intro p hp
    change p.1 ∈ Ioo (t + 1) (t + 2) ∧ p.2 ∈ Ioo (0 : ℝ) 1 at hp
    change t ≤ p.1 ∧ t + d ≤ p.1 + p.2
    exact ⟨by linarith [hp.1.1], by linarith [hp.1.1, hp.2.1]⟩
  have hmass : m ≤ (μ {p : ℝ × ℝ | t ≤ p.1 ∧ t + d ≤ p.1 + p.2}).toReal :=
    ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsubset)
  simp only [add_sub_cancel_left, mul_one, div_self ht0.ne', one_mul, one_div,
    inv_inv, div_one] at hbound
  have hp : (1 : ℝ) ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hexp : Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / t + d ^ 2)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hrhs :
      (2 * Real.pi) ^ (-(1 : ℝ)) * t ^ (-(1 / 2 : ℝ)) * d *
        Real.exp (-(1 / 2 : ℝ) * (t ^ 2 / t + d ^ 2)) ≤ d := by
    calc
      _ ≤ (1 * 1 * d) * 1 := by
        gcongr
        · exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num)
        · exact Real.rpow_le_one_of_one_le_of_nonpos ht.le (by norm_num)
      _ = d := by simp
  simp only [one_div] at hrhs
  exact hdm.not_ge (hmass.trans (hbound.trans hrhs))
