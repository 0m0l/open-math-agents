import OMAReductions.R_mo_295705_R1

open OMA.S_mo_295705

/-- The edge set of the counterexample: both edges of `V₁` end at `0` of `V₂`. -/
private def testE : Finset (Fin 2 × Fin 2) := {(0, 0), (1, 0)}

private lemma testE_card : testE.card = 2 := by decide

/-- The degree sum of the counterexample equals `6`. -/
private lemma testE_sum :
    (∑ e ∈ testE, (((testE.filter (fun f => f.1 = e.1)).card +
      (testE.filter (fun f => f.2 = e.2)).card : ℕ) : ℝ)) = 6 := by
  have : (∑ e ∈ testE, ((testE.filter (fun f => f.1 = e.1)).card +
      (testE.filter (fun f => f.2 = e.2)).card)) = 6 := by decide
  rw [← Nat.cast_sum, this]
  norm_num

/-- The counterexample: two vertices on each side, with both edges of the first side ending at
the same vertex of the second side.  It has `m = 2 = |V₁||V₂|/2` edges and degree sum `6`,
while the right-hand side is `8 * (1 - c)`. -/
private theorem admissible_le_quarter (c : ℝ) (h : Admissible c) : c ≤ 1 / 4 := by
  have h2 := h (Fin 2) (Fin 2) testE rfl (by rw [testE_card]; norm_num)
  rw [testE_sum, testE_card] at h2
  norm_num at h2
  linarith

theorem OMA.solution : OMA.R_mo_295705_R1.H2 := by
  rintro c ⟨-, hc⟩
  exact admissible_le_quarter c hc