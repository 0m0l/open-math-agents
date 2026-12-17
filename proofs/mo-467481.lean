import OMAStatements.S_mo_467481

/-- The empty graph on one vertex with a trivial drawing. -/
def OMA.trivDrawing : OMA.S_mo_467481.PlaneDrawing (⊥ : SimpleGraph (Fin 1)) where
  pos := fun _ => (0, 0)
  pos_inj := fun a b _ => Subsingleton.elim a b
  arc := fun _ _ h => absurd h (by simp)
  arc_cont := fun _ _ h => absurd h (by simp)
  arc_inj := fun _ _ h => absurd h (by simp)
  arc_start := fun _ _ h => absurd h (by simp)
  arc_end := fun _ _ h => absurd h (by simp)
  arc_symm := fun _ _ h => absurd h (by simp)
  arc_avoid := fun _ _ h => absurd h (by simp)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_467481.main) := by
  rintro ⟨f, _, h⟩
  obtain ⟨S, _, _, hS⟩ := h 1 ⊥ OMA.trivDrawing
  have h0 := hS 0
  have key : ∀ (p : Fin 1 → Prop) (inst : DecidablePred p), p 0 →
      1 ≤ (@Finset.filter _ p inst Finset.univ).card :=
    fun p inst hp => Finset.card_pos.mpr ⟨0, by simpa using hp⟩
  revert h0
  apply not_le.mpr
  refine lt_of_lt_of_le (show 2 * 1 < 3 * 1 by norm_num) (Nat.mul_le_mul_left 3 (key _ _ ?_))
  exact SimpleGraph.Reachable.refl _
