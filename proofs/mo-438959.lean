import OMAStatements.S_mo_438959

open Finset OMA.S_mo_438959

theorem OMA.solution : type_of% @OMA.S_mo_438959.main := by
  intro n i j
  have count (h : i ≤ j) :
      (mappingSet n i j).card = 2 ^ (j.val - i.val - 1) := by
    rw [← Fin.card_Ioo i j, ← card_powerset]
    refine card_bij' (fun s _ => (s.erase i).erase j) (fun s _ => insert i (insert j s)) ?_ ?_ ?_ ?_
    · intro s hs
      obtain ⟨_, _, _, hb⟩ := mem_filter.mp hs
      apply mem_powerset.mpr
      intro x hx
      simp only [mem_erase] at hx
      obtain ⟨hl, hu⟩ := hb x hx.2.2
      exact mem_Ioo.mpr ⟨lt_of_le_of_ne hl hx.2.1.symm, lt_of_le_of_ne hu hx.1⟩
    · intro s hs
      unfold mappingSet
      refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), by simp, by simp, ?_⟩
      intro x hx
      simp only [mem_insert] at hx
      rcases hx with rfl | rfl | hx
      · exact ⟨le_rfl, h⟩
      · exact ⟨h, le_rfl⟩
      · exact (mem_Ioo.mp (mem_powerset.mp hs hx)).imp LT.lt.le LT.lt.le
    · intro s hs
      obtain ⟨_, hi, hj, _⟩ := mem_filter.mp hs
      ext x
      simp only [mem_insert, mem_erase]
      grind
    · intro s hs
      ext x
      have hb (hx : x ∈ s) := mem_Ioo.mp (mem_powerset.mp hs hx)
      simp only [mem_insert, mem_erase]
      grind
  refine ⟨?_, fun h => count h.le, ?_⟩
  · rintro rfl
    simp [count le_rfl]
  · intro h
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro s hs
    obtain ⟨_, hi, _, hb⟩ := mem_filter.mp hs
    exact h.not_ge (hb i hi).2
