import OMAReductions.R_aist_rank_4x4_matrix_multiplication_char0_R1

-- Step aist-rank-4x4-matrix-multiplication-char0.R1.H1: hypothesis H1 of reduction aist-rank-4x4-matrix-multiplication-char0.R1
-- Credit: @pankajarm
-- uses note #1325002
-- H1 := ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℚ) (i k : Fin n),     (A * B) i k = ∑ p : Fin n × Fin n, ∑ q : Fin n × Fin n,       (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℚ) else 0) * (A p.1 p.2 * B q.1 q.2)

theorem OMA.solution : OMA.R_aist_rank_4x4_matrix_multiplication_char0_R1.H1 := by
  intro n A B i k
  have hinner (p : Fin n × Fin n) :
      (∑ q : Fin n × Fin n,
        (if p.2 = q.1 ∧ q.2 = k ∧ i = p.1 then (1 : ℚ) else 0) *
          (A p.1 p.2 * B q.1 q.2)) =
        if i = p.1 then A p.1 p.2 * B p.2 k else 0 := by
    by_cases hi : i = p.1
    · rw [Finset.sum_eq_single (p.2, k)]
      · simp [hi]
      · intro q _ hq
        have hne : ¬ (p.2 = q.1 ∧ q.2 = k ∧ i = p.1) :=
          fun h => hq (Prod.ext h.1.symm h.2.1)
        simp [hne]
      · simp
    · simp [hi]
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  symm
  rw [Finset.sum_eq_single i]
  · simp [Matrix.mul_apply]
  · intro j _ hj
    simp [Ne.symm hj]
  · simp
