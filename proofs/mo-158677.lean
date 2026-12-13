import OMAStatements.S_mo_158677

-- Upstream: statements/mo-158677.lean (declaration OMA.S_mo_158677.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)

open OMA.S_mo_158677 in
theorem OMA.solution : type_of% @OMA.S_mo_158677.main := by
  intro k _ _ p _ _ f
  constructor
  · intro h
    refine ⟨MvPolynomial.eval ![1, 0] f, ?_⟩
    have hv : ∀ v : Fin 2 → k, v ≠ 0 → MvPolynomial.eval v f = MvPolynomial.eval ![1, 0] f := by
      intro v hv
      by_cases h0 : v 0 = 0
      · have h1 : v 1 ≠ 0 := by
          intro h1
          apply hv
          ext i
          fin_cases i <;> simp [h0, h1]
        have := h !![0, -(v 1)⁻¹; v 1, 0] (by simp [Matrix.det_fin_two, h1]) ![1, 0]
        have hw : (!![0, -(v 1)⁻¹; v 1, 0] : Matrix (Fin 2) (Fin 2) k).mulVec ![1, 0] = v := by
          ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h0]
        rwa [hw] at this
      · have := h !![v 0, 0; v 1, (v 0)⁻¹] (by rw [Matrix.det_fin_two_of, mul_inv_cancel₀ h0]; ring) ![1, 0]
        have hw : (!![v 0, 0; v 1, (v 0)⁻¹] : Matrix (Fin 2) (Fin 2) k).mulVec ![1, 0] = v := by
          ext i
          fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
        rwa [hw] at this
    have key : (f - MvPolynomial.C (MvPolynomial.eval ![1, 0] f)) * MvPolynomial.X 0 = 0 := by
      apply MvPolynomial.funext
      intro x
      by_cases hx : x = 0
      · simp [hx]
      · simp [hv x hx]
    rcases mul_eq_zero.mp key with h2 | h2
    · exact sub_eq_zero.mp h2
    · exact absurd h2 (MvPolynomial.X_ne_zero 0)
  · rintro ⟨c, rfl⟩ A _ v
    simp
