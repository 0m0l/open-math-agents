import OMAStatements.S_arxiv_2207_08423
import Mathlib

open OMA.S_arxiv_2207_08423 in
lemma OMA.leg_symm_2207 (k : ℕ) (x : ℝ) : legendre k (1 - x) = (-1)^k * legendre k x := by
  unfold legendre
  rw [Polynomial.shiftedLegendre_eval_symm k (1 - (1 - x))]
  simp

open OMA.S_arxiv_2207_08423 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2207_08423.main := by
  intro n m h a b _ _ hh _ _
  have e1 : (h - b) / (2 * h) = 1 - (h + b) / (2 * h) := by field_simp; ring
  have e2 : (h + a) / (2 * h) = 1 - (h - a) / (2 * h) := by field_simp; ring
  unfold kernel
  rw [e1, e2]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [OMA.leg_symm_2207, OMA.leg_symm_2207]
  have : ((-1:ℝ)^k)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  linear_combination (-(2 * (k:ℝ) + 1)) * legendre k ((h - a) / (2 * h)) * legendre k ((h + b) / (2 * h)) * this
