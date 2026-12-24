import OMAStatements.S_arxiv_2505_23497
import Mathlib

open Real

theorem OMA.solution : type_of% @OMA.S_arxiv_2505_23497.main := by
  intro d hd
  have hP : (∏ i ∈ Finset.Icc (1 : ℕ) 6, Real.Gamma ((i : ℝ) / 2)) = 3 / 4 * (π * Real.sqrt π) := by
    rw [show Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} by decide]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    norm_num
    have g1 : Real.Gamma (1 / 2) = Real.sqrt π := Real.Gamma_one_half_eq
    have g32 : Real.Gamma (3 / 2) = 1 / 2 * Real.sqrt π := by
      rw [show (3:ℝ)/2 = 1/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g1]
    have g52 : Real.Gamma (5 / 2) = 3 / 4 * Real.sqrt π := by
      rw [show (5:ℝ)/2 = 3/2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g32]; ring
    have g2 : Real.Gamma 2 = 1 := Real.Gamma_two
    have g3 : Real.Gamma 3 = 2 := by
      rw [show (3:ℝ) = 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), g2]; norm_num
    have hs : Real.sqrt π * Real.sqrt π = π := Real.mul_self_sqrt (le_of_lt Real.pi_pos)
    rw [g1, g32, g52]
    linear_combination (3 / 4 * Real.sqrt π) * hs
  rw [hP]
  have hpi : (0:ℝ) < π := Real.pi_pos
  have he : π ^ ((6 : ℝ) * (6 + 1) / 4) = π ^ 9 * (π * Real.sqrt π) := by
    rw [Real.sqrt_eq_rpow, show (6 : ℝ) * (6 + 1) / 4 = 9 + 1 + 1/2 by norm_num,
      Real.rpow_add hpi, Real.rpow_add hpi, Real.rpow_one, mul_assoc]
    norm_cast
  have he2 : ((6 : ℝ) + 1) / 2 = 7 / 2 := by norm_num
  rw [he, he2]
  have hs : 0 < Real.sqrt π := Real.sqrt_pos.mpr hpi
  field_simp
  ring
