import OMAStatements.S_mo_386891

theorem OMA.solution : type_of% @OMA.S_mo_386891.main := by
  classical
  intro C V _ I s t H D h d speed hH weights deg
  have edge (c : C) (hc : c ∈ I) : 0 < D c ↔ d (s c) < d (t c) := by
    obtain ⟨hp, _, hd⟩ := weights c hc
    symm
    rw [← sub_pos, hd, mul_pos_iff_of_pos_left hp]
  constructor
  · constructor
    · intro pos
      let slope (p : V × V) := (d p.2 - d p.1) / (h p.2 - h p.1)
      let E := Finset.univ.filter (fun p : V × V => 0 < slope p)
      have bound : ∃ ε : ℝ, 0 < ε ∧ ∀ p ∈ E, ε ≤ slope p := by
        by_cases hn : E.Nonempty
        · obtain ⟨p, hp, hm⟩ := Finset.exists_min_image E slope hn
          exact ⟨slope p, (Finset.mem_filter.mp hp).2, hm⟩
        · exact ⟨1, one_pos, fun p hp => False.elim (hn ⟨p, hp⟩)⟩
      obtain ⟨ε, he, hb⟩ := bound
      have low (c : C) (hc : c ∈ I) : ε * H c ≤ D c := by
        obtain ⟨hp, hh, hd⟩ := weights c hc
        have ratio : slope (s c, t c) = D c / H c := by
          dsimp [slope]
          rw [hd, hh, mul_div_mul_left _ _ hp.ne']
        apply (le_div_iff₀ (hH c)).mp
        rw [← ratio]
        exact hb _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [ratio]; exact div_pos (pos c hc) (hH c)⟩)
      refine ⟨ε, he, fun c => ?_⟩
      obtain ⟨n, u, w, hw, hh, hd⟩ := deg c
      rw [hh, hd, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      rw [mul_left_comm]
      exact mul_le_mul_of_nonneg_left (low _ (hw i).1) (hw i).2
    · rintro ⟨ε, he, hb⟩ c _
      exact lt_of_lt_of_le (mul_pos he (hH c)) (hb c)
  · constructor
    · rintro pos _ _ ⟨c, hc, rfl, rfl⟩
      exact (edge c hc).mp (pos c hc)
    · intro pos c hc
      exact (edge c hc).mpr (pos _ _ ⟨c, hc, rfl, rfl⟩)
