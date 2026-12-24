import OMAReductions.R_wpc_evasiveness_conjecture_R2

-- Credit: @vavo

open OMA.S_wpc_evasiveness_conjecture SimpleGraph Finset

theorem OMA.solution : OMA.R_wpc_evasiveness_conjecture_R2.H2 := by
  classical
  intro n t
  induction t with
  | leaf b =>
    intro U _ h
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < U.card from h)
    refine ⟨fun _ => a, fun G => (G.edgeFinset.erase a).card, fun _ => ha, ?_, ?_⟩
    · intro G H same
      have eq : G.edgeFinset.erase a = H.edgeFinset.erase a := by
        ext e
        by_cases he : e = a
        · simp [he]
        · simp [he, mem_edgeFinset, same e he]
      exact ⟨rfl, congrArg Finset.card eq, rfl⟩
    · intro G H le e hin hout ne
      apply card_lt_card
      refine ⟨erase_subset_erase _ (edgeFinset_mono le), fun sub => hout ?_⟩
      exact mem_edgeFinset.mp (mem_erase.mp (sub (mem_erase.mpr ⟨ne,mem_edgeFinset.mpr hin⟩))).2
  | node s l r il ir =>
    intro U sub h
    rw [DTree.depth] at h
    have size : max l.depth r.depth < (U.erase s).card := by
      by_cases hs : s ∈ U
      · have := card_erase_add_one hs
        omega
      · rw [erase_eq_of_notMem hs]
        omega
    have sub' := Subset.trans (erase_subset s U) sub
    obtain ⟨d,k,dm,df,di⟩ := il _ sub' (lt_of_le_of_lt (le_max_left _ _) size)
    obtain ⟨f,j,fm,ff,fi⟩ := ir _ sub' (lt_of_le_of_lt (le_max_right _ _) size)
    let M := univ.sup k + 1
    refine ⟨fun G => if s ∈ G.edgeSet then f G else d G,
      fun G => if s ∈ G.edgeSet then M + j G else k G, ?_, ?_, ?_⟩
    · intro G
      dsimp only
      split
      · exact (mem_erase.mp (fm G)).2
      · exact (mem_erase.mp (dm G)).2
    · intro G H same
      by_cases g : s ∈ G.edgeSet
      · simp only [if_pos g] at same
        have h' := (same s (mem_erase.mp (fm G)).1.symm).mp g
        obtain ⟨a,b,c⟩ := ff G H same
        simp only [DTree.eval, if_pos g, if_pos h', a, b, c, and_self]
      · simp only [if_neg g] at same
        have h' := mt (same s (mem_erase.mp (dm G)).1.symm).mpr g
        obtain ⟨a,b,c⟩ := df G H same
        simp only [DTree.eval, if_neg g, if_neg h', a, b, c, and_self]
    · intro G H le e hin hout ne
      by_cases g : s ∈ G.edgeSet
      · have h' : s ∈ H.edgeSet := edgeSet_mono le g
        simp only [if_pos g, if_pos h'] at ne ⊢
        exact Nat.add_lt_add_left (fi G H le e hin hout ne) M
      · simp only [if_neg g] at ne ⊢
        split
        · have hk : k G ≤ univ.sup k := le_sup (f := k) (mem_univ G)
          unfold M
          omega
        · exact di G H le e hin hout ne
