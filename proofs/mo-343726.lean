import OMAStatements.S_mo_343726

open Set OMA.S_mo_343726

theorem OMA.solution : type_of% @OMA.S_mo_343726.main := by
  intro B D hB hgame hD
  refine ⟨hB.mono subset_union_left, ?_, ?_⟩
  · rintro ⟨first, s, hlegal, hwin⟩
    apply hgame.1
    refine ⟨first, s, hlegal, fun b hfirst hnext ⟨x, hx, hplay⟩ => ?_⟩
    exact hwin b hfirst hnext ⟨x, Or.inl hx, hplay⟩
  · rintro ⟨s, hlegal, hwin⟩
    obtain ⟨F, hopen, hdense, hcount, hsubset⟩ := mem_residual_iff.mp hD
    obtain ⟨G, hG⟩ := (hcount.insert univ).exists_eq_range
      ⟨univ, mem_insert _ _⟩
    have hGprop (n : ℕ) : IsOpen (G n) ∧ Dense (G n) := by
      have hmem : G n ∈ insert univ F := hG ▸ mem_range_self n
      rcases mem_insert_iff.mp hmem with heq | hf
      · rw [heq]
        exact ⟨isOpen_univ, dense_univ⟩
      · exact ⟨hopen _ hf, hdense _ hf⟩
    let cut (n : ℕ) (U : Move) : Move :=
      ⟨U.val ∩ G n, U.prop.1.inter (hGprop n).1,
        (hGprop n).2.inter_open_nonempty U.val U.prop.1 U.prop.2⟩
    let refined : Strategy := fun n hist U => cut n (s n hist U)
    apply hgame.2
    refine ⟨refined, fun n hist U => inter_subset_left.trans (hlegal n hist U), ?_⟩
    intro a ha
    obtain ⟨x, hx, hxplay⟩ := hwin a fun n => (ha n).trans inter_subset_left
    -- The next opposing move lies in the refined reply.
    have hcut (n : ℕ) : x ∈ (reply refined a n).val :=
      ha n (hlegal (n + 1) (fun j => a j.val) (a (n + 1)) (hxplay (n + 1)))
    have havoid : x ∉ D := hsubset (mem_sInter.mpr fun U hU => by
      have hmem : U ∈ range G := hG ▸ mem_insert_of_mem _ hU
      obtain ⟨n, rfl⟩ := hmem
      exact (hcut n).2)
    exact ⟨x, hx.resolve_right havoid, hcut⟩
