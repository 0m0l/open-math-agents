import OMAReductions.R_Erdos151_erdos_151_R2_H2_R1_H2_R2

/- Credit: Astra 6.3 Medium.
Erdős 151, triangle-edge incidence reduction.

The surplus-two branch cannot occur. The matching balances the two
vertex classes, and deleting just one left vertex leaves a nonempty
family whose surplus is at most one. This also explains why the
surplus-one branch is essential, regardless of the matching chosen.
-/

open Finset

private lemma small_surplus {α β : Type*} [DecidableEq α] [DecidableEq β]
    (T : Finset α) (E : α → Finset β) (ne : T.Nonempty)
    (M : ↥T ≃ ↥(T.biUnion E))
    (reg : ∀ e ∈ T.biUnion E, (T.filter (fun t => e ∈ E t)).card = 3) :
    ∃ A ⊂ T, A.Nonempty ∧ (A.biUnion E).card ≤ A.card + 1 := by
  obtain ⟨t, ht⟩ := ne
  have bal : T.card = (T.biUnion E).card := by simpa using Fintype.card_congr M
  have lower : 3 ≤ T.card :=
    (reg _ (M ⟨t,ht⟩).property).symm.le.trans (card_filter_le _ _)
  have sz := card_erase_of_mem ht
  refine ⟨T.erase t, erase_ssubset ht, card_pos.mp (by omega), ?_⟩
  have sub : (T.erase t).biUnion E ⊆ T.biUnion E := by
    intro e he
    obtain ⟨u, hu, eu⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨u, (mem_erase.mp hu).2, eu⟩
  have := card_le_card sub
  omega

theorem OMA.solution : OMA.R_Erdos151_erdos_151_R2_H2_R1_H2_R2.H1 := by
  intro m G T E ne _ _ reg expand M _
  obtain ⟨A, sub, pos, ub⟩ := small_surplus T E ne M reg
  have := expand A sub pos
  omega
