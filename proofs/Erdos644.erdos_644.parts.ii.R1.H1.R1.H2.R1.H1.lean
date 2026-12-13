import OMAReductions.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos644_erdos_644_parts_ii_R1_H1_R1_H2_R1.H1 := by
  classical
  intro V F t hF
  have finiteBad : ∃ E : Finset (Finset V), (↑E : Set _) ⊆ F ∧
      ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
    induction t generalizing F with
    | zero =>
      obtain ⟨e, he⟩ : F.Nonempty := by
        by_contra hn
        exact hF ⟨∅, by simp, fun a ha => (hn ⟨a, ha⟩).elim⟩
      refine ⟨{e}, by simpa, ?_⟩
      rintro ⟨S, hs, hit⟩
      obtain ⟨x, hx, _⟩ := hit e (by simp)
      exact (Nat.not_lt_of_le hs) (Finset.card_pos.mpr ⟨x, hx⟩)
    | succ t ih =>
      obtain ⟨e, he⟩ : F.Nonempty := by
        by_contra hn
        exact hF ⟨∅, by simp, fun a ha => (hn ⟨a, ha⟩).elim⟩
      -- Each possible point hitting e leaves a smaller obstruction.
      have branch (x : V) : ∃ D : Finset (Finset V),
          (↑D : Set _) ⊆ {a ∈ F | x ∉ a} ∧
          ¬ (D : Set (Finset V)).HasFiniteTransversal t := by
        apply ih
        rintro ⟨S, hs, hit⟩
        refine hF ⟨insert x S, (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hs), ?_⟩
        intro a ha
        by_cases hx : x ∈ a
        · exact ⟨x, Finset.mem_insert_self _ _, hx⟩
        obtain ⟨y, hy, hya⟩ := hit a ⟨ha, hx⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, hya⟩
      choose D sub bad using branch
      refine ⟨insert e (e.biUnion D), ?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.mp ha with rfl | ha
        · exact he
        obtain ⟨x, _, hx⟩ := Finset.mem_biUnion.mp ha
        exact (sub x hx).1
      rintro ⟨S, hs, hit⟩
      obtain ⟨x, hx, hxe⟩ := hit e (Finset.mem_insert_self _ _)
      refine bad x ⟨S.erase x, by rw [Finset.card_erase_of_mem hx]; omega, ?_⟩
      intro a ha
      obtain ⟨y, hy, hya⟩ := hit a (Finset.mem_insert_of_mem
        (Finset.mem_biUnion.mpr ⟨x, hxe, ha⟩))
      exact ⟨y, Finset.mem_erase.mpr ⟨fun h => (sub x ha).2 (h ▸ hya), hy⟩, hya⟩
  have sizes : ∃ n : ℕ, ∃ E : Finset (Finset V), E.card = n ∧
      (↑E : Set _) ⊆ F ∧ ¬ (E : Set (Finset V)).HasFiniteTransversal t := by
    obtain ⟨E, hs, hb⟩ := finiteBad
    exact ⟨_, E, rfl, hs, hb⟩
  obtain ⟨E, hc, hs, hb⟩ := Nat.find_spec sizes
  refine ⟨E, hs, hb, ?_⟩
  intro D hd
  by_contra h
  exact Nat.find_min sizes (hc ▸ Finset.card_lt_card hd : D.card < Nat.find sizes)
    ⟨D, rfl, fun _ ha => hs (hd.1 ha), h⟩
