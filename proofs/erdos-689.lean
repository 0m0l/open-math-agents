import OMAStatements.S_erdos_689

open OMA.S_erdos_689

theorem OMA.disproof : ¬ (type_of% @OMA.S_erdos_689.main) := by
  intro h
  have h1 : TwoCoveringResidues 1 := by
    simpa [Filter.eventually_pure] using @h (pure 1)
  rcases h1 with ⟨a, ha⟩
  have hm := ha 1 (by decide)
  have hle : ((Finset.range (1 + 1)).filter (fun p => p.Prime ∧ ((1 : ℕ) : ZMod p) = a p)).card ≤
      ((Finset.range (1 + 1)).filter Nat.Prime).card := by
    apply Finset.card_le_card
    intro p hp
    simp only [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  have h0 : ((Finset.range (1 + 1)).filter Nat.Prime).card = 0 := by decide
  omega
