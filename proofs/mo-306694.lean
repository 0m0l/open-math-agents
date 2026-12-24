import OMAStatements.S_mo_306694

open OMA.S_mo_306694

-- One kernel decide over all j checks the record pair and that no a up to recA j (with b < a) beats it.
set_option synthInstance.maxSize 999 in
theorem OMA.solution : type_of% @OMA.S_mo_306694.main := by
  intro j
  have ⟨h, k⟩ : (0 < recB j ∧ recB j < recA j ∧ HasLength (recA j) (recB j) (j + 2)) ∧
      ∀ a ≤ recA j, ∀ b < a, 0 < b → HasLength a b (j + 2) → a = recA j ∧ recB j ≤ b := by
    unfold HasLength; revert j; decide
  exact ⟨⟨⟨_, h⟩, fun a ⟨b, h0, h1, h2⟩ => not_lt.1 fun l => l.ne (k a l.le b h1 h0 h2).1⟩, h,
    fun b ⟨h0, h1, h2⟩ => (k _ le_rfl b h1 h0 h2).2⟩
