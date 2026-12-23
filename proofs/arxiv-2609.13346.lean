import OMAStatements.S_arxiv_2609_13346
import Mathlib

open OMA.S_arxiv_2609_13346
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_13346.main := by
  intro d _ L A γ ξ _ _
  have hc : (A * (ξ * Lᴴ)).trace = (Lᴴ * (A * ξ)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [measurementDerivative, measurementAdjoint, Matrix.mul_sub, Matrix.sub_mul,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_sub,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc]
  rw [hc]
  ring
