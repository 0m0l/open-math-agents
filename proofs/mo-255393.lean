import OMAStatements.S_mo_255393
import Mathlib

open MeasureTheory
open OMA.S_mo_255393

private lemma norm_formula (Y L t : ℝ) (ht : 0 < t) : ‖integrand Y L t‖ = t ^ (-2 : ℝ) := by
  rw [integrand, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  simp [abs_of_pos ht]

theorem OMA.solution : type_of% @OMA.S_mo_255393.main := by
  intro Y L
  refine ⟨norm_formula Y L, ?_⟩
  intro h
  have hi : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Set.Ioo (0 : ℝ) 1) := by
    apply h.norm.congr
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact norm_formula Y L t ht.1
  have := (intervalIntegral.integrableOn_Ioo_rpow_iff (by norm_num : (0 : ℝ) < 1)).mp hi
  norm_num at this
