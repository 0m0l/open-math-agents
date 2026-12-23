import OMAStatements.S_mo_41062
import Mathlib
open MeasureTheory Set Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_41062.main := by
  refine ⟨fun t x => Real.exp t * x, by fun_prop, by simp, fun s t x => by simp [Real.exp_add, mul_assoc], fun x r hr => ?_⟩
  simp only [mul_left_iterate]
  simp only [← smul_eq_mul, Set.image_smul, Measure.addHaar_smul, Real.volume_ball, Module.finrank_self, pow_one, ← Real.exp_nat_mul, abs_of_pos (Real.exp_pos _), Real.volume_univ]
  simp only [smul_eq_mul, mul_one, mul_neg_one, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  exact ⟨ENNReal.tendsto_ofReal_atTop.comp ((Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (by positivity)), by simpa using ENNReal.tendsto_ofReal ((Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop).mul_const (2*r))⟩
