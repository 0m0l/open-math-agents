import OMAStatements.S_mo_353368
import Mathlib

-- Problem: the rank-5 simple fusion ring of multiplicity one (MathOverflow 353368)
-- Credit: @yhay81
-- Finite checks by kernel decision; the dimension identities by cases and √2² = 2.

open OMA.S_mo_353368

theorem OMA.solution : type_of% @OMA.S_mo_353368.main := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [N, Fin.sum_univ_five] <;> ring_nf <;> simp only [h2] <;> ring
