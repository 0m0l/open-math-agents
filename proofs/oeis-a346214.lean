import OMAStatements.S_oeis_a346214

open OMA.S_oeis_a346214 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a346214.main) := by
  intro h
  have t : table 3 1 = 1 := by
    unfold table
    rw [show {M : BinaryMatrix 3 | 0 < 1 ∧ M ^ 1 = 0 ∧
      ∀ i : ℕ, 0 < i → i < 1 → M ^ i ≠ 0} = {0} by ext; simp; omega,
      Set.ncard_singleton]
  have e := h.2 3 2 (by decide) (by decide) (by decide)
  change table 3 1 * glOrder 2 * 8 = glOrder 3 * 2 at e
  rw [t] at e
  revert e
  decide
