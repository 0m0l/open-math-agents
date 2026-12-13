import OMAStatements.S_arxiv_2407_08048
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_arxiv_2407_08048.main := by
  intro d I _ _ P U hU
  have hu : U * star U = 1 := Unitary.mul_star_self_of_mem hU
  have key : ∀ A B C : Matrix d d ℂ,
      trace ((star U * A * U) * (star U * B * U) * (star U * C * U)) = trace (A * B * C) := by
    intro A B C
    have e : (star U * A * U) * (star U * B * U) * (star U * C * U)
        = star U * (A * (U * star U) * B * (U * star U) * C) * U := by
      simp only [Matrix.mul_assoc]
    rw [e, hu, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hu]
    simp
  constructor
  · unfold OMA.S_arxiv_2407_08048.tripleProductField
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, key]
  · unfold OMA.S_arxiv_2407_08048.tripleProductField
    congr 1
    ext z
    simp only [Set.mem_ofPred_eq, key]
    have t : ∀ i j k, trace ((P i)ᵀ * (P j)ᵀ * (P k)ᵀ) = trace (P k * P j * P i) := by
      intro i j k
      rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, Matrix.trace_transpose, Matrix.mul_assoc]
    simp only [t]
    constructor
    · rintro ⟨i, j, k, h⟩; exact ⟨k, j, i, h⟩
    · rintro ⟨i, j, k, h⟩; exact ⟨k, j, i, h⟩
