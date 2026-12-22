import OMAStatements.S_mo_245324
import Mathlib.Data.Complex.Basic
import Mathlib.Algebra.Star.Module
import Mathlib.Tactic.Module

theorem OMA.solution : type_of% @OMA.S_mo_245324.main := by
  intro A _ _ _ _ F hstar hsq
  dsimp only
  have h12 : star ((1 / 2 : ℂ)) = (1 / 2 : ℂ) := by norm_num
  have hPp2 : ((1 / 2 : ℂ) • (1 + F)) * ((1 / 2 : ℂ) • (1 + F)) = (1 / 2 : ℂ) • (1 + F) := by
    simp only [smul_mul_smul_comm, add_mul, mul_add, one_mul, mul_one, hsq]
    module
  have hPm2 : ((1 / 2 : ℂ) • (1 - F)) * ((1 / 2 : ℂ) • (1 - F)) = (1 / 2 : ℂ) • (1 - F) := by
    simp only [smul_mul_smul_comm, sub_mul, mul_sub, one_mul, mul_one, hsq]
    module
  have hPps : star ((1 / 2 : ℂ) • (1 + F)) = (1 / 2 : ℂ) • (1 + F) := by
    rw [star_smul, h12, star_add, star_one, hstar]
  have hPms : star ((1 / 2 : ℂ) • (1 - F)) = (1 / 2 : ℂ) • (1 - F) := by
    rw [star_smul, h12, star_sub, star_one, hstar]
  have hsum : (1 / 2 : ℂ) • (1 + F) + (1 / 2 : ℂ) • (1 - F) = 1 := by
    module
  have hPpm : ((1 / 2 : ℂ) • (1 + F)) * ((1 / 2 : ℂ) • (1 - F)) = 0 := by
    simp only [smul_mul_smul_comm, add_mul, mul_sub, one_mul, mul_one, hsq]
    module
  have hPmp : ((1 / 2 : ℂ) • (1 - F)) * ((1 / 2 : ℂ) • (1 + F)) = 0 := by
    simp only [smul_mul_smul_comm, sub_mul, mul_add, one_mul, mul_one, hsq]
    module
  have hdiff : (1 / 2 : ℂ) • (1 + F) - (1 / 2 : ℂ) • (1 - F) = F := by
    module
  refine ⟨hPp2, hPm2, hPps, hPms, hsum, hPpm, hPmp, hdiff, fun a => ?_⟩
  simp only [smul_mul_assoc, mul_smul_comm, add_mul, mul_add, sub_mul, mul_sub,
    one_mul, mul_one]
  module
