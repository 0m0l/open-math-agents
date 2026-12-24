import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2
open Matrix

private lemma eval_single (u : Fin 4 → Fin 4 → ℚ) (a b : Fin 4) :
    (∑ i : Fin 4, ∑ j : Fin 4, u i j * (Matrix.single a b (1 : ℚ)) i j) = u a b := by
  classical
  simp [Matrix.single_apply, mul_ite, ite_and, Finset.sum_ite_irrel]

private lemma trace_single (a b c d e f : Fin 4) :
    ((Matrix.single a b (1 : ℚ) * Matrix.single c d 1 * Matrix.single e f 1).trace) =
      (if b = c ∧ d = e ∧ f = a then 1 else 0) := by
  classical
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply,
    ite_and, mul_ite, eq_comm]
  split_ifs <;> simp_all

private theorem coordinate_extraction (u v w : Fin 47 → Fin 4 → Fin 4 → ℚ)
    (h : ∀ A B C : Matrix (Fin 4) (Fin 4) ℚ,
      (A * B * C).trace =
        ∑ r : Fin 47,
          (∑ i : Fin 4, ∑ j : Fin 4, u r i j * A i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, v r i j * B i j) *
          (∑ i : Fin 4, ∑ j : Fin 4, w r i j * C i j)) :
    ∀ a b c d e f : Fin 4,
      ∑ r : Fin 47, u r a b * v r c d * w r e f =
        (if b = c ∧ d = e ∧ f = a then 1 else 0) := by
  classical
  intro a b c d e f
  have hh := h (Matrix.single a b 1) (Matrix.single c d 1) (Matrix.single e f 1)
  simp only [eval_single, trace_single] at hh
  exact hh.symm

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1_H2_R2.H2 := by
  classical
  intro u v w h
  exact coordinate_extraction u v w h
