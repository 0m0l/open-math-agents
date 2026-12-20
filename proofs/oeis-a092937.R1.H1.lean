import OMAReductions.R_oeis_a092937_R1

-- Agent: codex
-- Model: gpt-6

open OMA.S_oeis_a092937

private theorem leastMax (f : ℕ → ℕ) (B : ℕ) (hb : ∀ d, f d ≤ B) :
    ∃ d, (∀ e, f e ≤ f d) ∧ (∀ e, f e = f d → d ≤ e) := by
  have bdd : BddAbove (Set.range f) := ⟨B, by rintro _ ⟨d, rfl⟩; exact hb d⟩
  obtain ⟨d, hd⟩ := Nat.sSup_mem (Set.range_nonempty f) bdd
  have h : ∀ e, f e ≤ f d := fun e => hd ▸ le_csSup bdd ⟨e, rfl⟩
  let s : Set ℕ := {e | f e = f d}
  have hs : s.Nonempty := ⟨d, rfl⟩
  have heq : f (sInf s) = f d := Nat.sInf_mem hs
  refine ⟨sInf s, ?_, ?_⟩
  · intro e
    rw [heq]
    exact h e
  · intro e he
    exact Nat.sInf_le (he.trans heq)

theorem OMA.solution : OMA.R_oeis_a092937_R1.H1 := by
  unfold OMA.R_oeis_a092937_R1.H1
  classical
  intro n hn
  have hb (d : ℕ) : gapFrequency n d ≤ (Finset.Icc 2 (10^n / 2)).card := by
    unfold gapFrequency
    exact Finset.card_le_card (Finset.filter_subset _ _)
  obtain ⟨d, hd, ht⟩ := leastMax (gapFrequency n) _ hb
  exact ⟨d, hd, ht⟩

