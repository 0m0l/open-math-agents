import OMAStatements.S_mo_464666

open CategoryTheory

-- Use Mathlib's Order.gc_pred_succ adjunction on ℕ; succ is full, so pred is a localization,
-- and pred is not an equivalence because a preimage of 𝟙 0 would give 1 ≤ 0.
theorem OMA.solution : type_of% @OMA.S_mo_464666.main := by
  let g := @Order.gc_pred_succ ℕ _ _ _
  have : g.monotone_u.functor.Full := ⟨fun f => ⟨homOfLE (by simpa using f.le), rfl⟩⟩
  exact ⟨_, g.adjunction.isLocalization, fun _ => Nat.not_succ_le_zero 0 (g.monotone_l.functor.preimage (𝟙 0)).le⟩
