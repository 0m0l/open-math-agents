import OMAStatements.S_mo_481782

open OMA.S_mo_481782

theorem OMA.solution : type_of% @OMA.S_mo_481782.main := by
  intro L _
  have cc := @OrthocomplementedLattice.compl_compl L _
  have ca := @OrthocomplementedLattice.compl_antitone L _
  have sw {a b : L} (h : a ≤ bᶜ) : b ≤ aᶜ := by have := ca h; rwa [cc] at this
  have dm (a b : L) : aᶜ ⊓ bᶜ ≤ (a ⊔ b)ᶜ := by
    rw [← cc (aᶜ ⊓ bᶜ)]
    exact ca (sup_le (sw inf_le_left) (sw inf_le_right))
  refine ⟨fun h p q hC => ?_, fun h p q hpq => ?_⟩
  · unfold Commutes at hC ⊢
    rw [inf_comm q p]
    convert h _ q inf_le_right using 2
    refine le_antisymm (inf_le_inf_left _ (ca inf_le_left)) (le_inf inf_le_left ?_)
    exact (le_inf inf_le_right (inf_le_left.trans (sw inf_le_right))).trans ((dm _ _).trans (by rw [← hC]))
  · have := h p q (by
      rw [Commutes, inf_eq_left.2 hpq, le_bot_iff.1 ((inf_le_inf_right _ hpq).trans
        (OrthocomplementedLattice.inf_compl_eq_bot q).le), sup_bot_eq])
    rwa [Commutes, inf_eq_right.2 hpq] at this
