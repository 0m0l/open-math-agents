import OMAStatements.S_mo_497922

open OMA.S_mo_497922

theorem OMA.solution : type_of% @OMA.S_mo_497922.main := by
  refine ⟨(1, 0), (1, 2), by unfold primitive; decide, by unfold primitive; decide,
    by unfold det; decide, by unfold det; decide, ?_⟩
  rintro a ⟨⟨hnn, h1, h2⟩, hne, hext⟩
  norm_num at h1 h2
  have h13 : a 1 = a 3 := by linarith
  have h02 : a 0 = a 2 := by linarith
  have ha0 := hnn 0
  have ha1 := hnn 1
  let b : Edges := ![a 0, 0, a 0, 0]
  let c : Edges := ![0, a 1, 0, a 1]
  have hb : nef (1, 0) (1, 2) b := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [b, ha0]
    · simp [b]
    · simp [b]
  have hc : nef (1, 0) (1, 2) c := by
    refine ⟨?_, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [c, ha1]
    · simp [c]
    · simp [c]
  have hbc : b + c = a := by
    funext i; fin_cases i <;> simp [b, c] <;> linarith
  obtain ⟨r, _, hr⟩ := hext b c hb hc hbc
  have e0 := congrFun hr 0
  have e1 := congrFun hr 1
  simp [b] at e0 e1
  by_cases hz : a 0 = 0
  · have hz1 : a 1 ≠ 0 := by
      intro h; apply hne; funext i; fin_cases i <;> simp <;> linarith
    left
    refine ⟨hz, by linarith, lt_of_le_of_ne ha1 (Ne.symm hz1), ?_⟩
    have : 0 ≤ a 1 := ha1
    have : 0 < a 1 := lt_of_le_of_ne ha1 (Ne.symm hz1)
    linarith
  · have hpos : 0 < a 0 := lt_of_le_of_ne ha0 (Ne.symm hz)
    have hr1 : r = 1 := by
      have : (r - 1) * a 0 = 0 := by linarith
      rcases mul_eq_zero.mp this with h | h
      · linarith
      · exact absurd h hz
    subst hr1
    have h1z : a 1 = 0 := by
      rcases e1 with h | h
      · norm_num at h
      · exact h
    right
    exact ⟨h1z, by linarith, hpos, by linarith⟩
