import OMAStatements.S_arxiv_2605_12911
import Mathlib

open scoped TensorProduct
open UniversalEnvelopingAlgebra

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_12911.main := by
  intro L I _ _ _ X
  classical
  simp only [map_sum, map_pow]
  congr 1
  funext i
  simp [OMA.S_arxiv_2605_12911.primitiveCoproduct]
  change (ι ℂ (X i) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] ι ℂ (X i)) ^ 2 = ((ι ℂ (X i) ^ 2) ⊗ₜ[ℂ] 1 + 1 ⊗ₜ[ℂ] (ι ℂ (X i) ^ 2) + 2 * (ι ℂ (X i) ⊗ₜ[ℂ] ι ℂ (X i)))
  simp only [pow_two, add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one, two_mul]
  abel
