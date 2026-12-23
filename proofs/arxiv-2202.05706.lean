import OMAStatements.S_arxiv_2202_05706

open OMA.S_arxiv_2202_05706 SimpleGraph

theorem OMA.solution : type_of% @OMA.S_arxiv_2202_05706.main := by
  intro V _ T w lv _ _
  constructor
  · refine ⟨⟨w, ?_⟩, fun v => rfl⟩
    intro u v
    have key : ∀ a b : ℕ, (((Fintype.card V : ℕ) : ℤ) - b < ((Fintype.card V : ℕ) : ℤ) - a) ↔ a < b := by
      intro a b; omega
    simp only [compatibility, inversionGraph, Equiv.symm_apply_apply, key]
    tauto
  · intro root parent _ hroot _ _
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight ?_
    intro p
    constructor
    · rintro ⟨_, _, h3, h4, h5 | ⟨h5, h6⟩⟩
      · exact ⟨‹_›, h3, h5, h4⟩
      · exfalso
        have : p.1 = p.2 := w.injective h5.symm
        rw [this] at h6
        exact lt_irrefl _ h6
    · rintro ⟨h1, h3, h5, h4⟩
      refine ⟨h1, ?_, h3, h4, Or.inl h5⟩
      intro h2
      obtain ⟨k, hk, hk2⟩ := h3
      rw [h2, Function.iterate_fixed hroot k] at hk2
      exact h1 hk2.symm
