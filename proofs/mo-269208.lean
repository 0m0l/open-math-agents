import OMAStatements.S_mo_269208

-- Counterexample: d₀ = 1, d₁ = 1, d₂ = 2, W₁ = 0, W₂ = (1, 1) as a column, so R = 0, and
-- ε = 1. For any δ > 0 take P = (0, δ/2) as a column (rank at most 1). If V₂ V₁ = P with V₂
-- within 1 of W₂, then the first entry of V₂ is nonzero, so the zero first entry of P forces
-- V₁ = 0, contradicting the second entry δ/2 ≠ 0.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_269208.main) := fun h => by
  obtain ⟨d, p, H⟩ := h 1 1 2 0 !![1; 1] (Matrix.rank_le_width _) 1 one_pos
  obtain ⟨A, B, e, -, q⟩ := H !![0; d/2] (by simp [Fin.forall_fin_two, p, abs_of_pos]) (Matrix.rank_le_width _)
  simp [← Matrix.ext_iff, Matrix.mul_apply, Fin.forall_fin_two] at e q
  obtain ⟨e | e, f⟩ := e <;> simp [e] at f q
  linarith
