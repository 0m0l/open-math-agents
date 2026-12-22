import OMAReductions.R_oeis_a077391_R1

theorem OMA.solution : OMA.R_oeis_a077391_R1.H3 := by
  intro n hk hzero
  obtain ⟨k, hklt, hktrue⟩ := hk
  have hmem : k ∈ List.range (9 * 10 ^ (n - 1)) := List.mem_range.mpr hklt
  unfold OMA.S_oeis_a077391.a at hzero
  have hne : (List.range (9 * 10 ^ (n - 1))).find?
      (fun k => OMA.S_oeis_a077391.goodF n n (10 ^ (n - 1) + k)) ≠ none := by
    intro hnone
    exact ((List.find?_eq_none.mp hnone) k hmem) hktrue
  cases hfind : (List.range (9 * 10 ^ (n - 1))).find?
      (fun k => OMA.S_oeis_a077391.goodF n n (10 ^ (n - 1) + k)) with
  | none => exact hne hfind
  | some m =>
      rw [hfind] at hzero
      simp only [Option.elim] at hzero
      have hpos : 0 < 10 ^ (n - 1) := pow_pos (by norm_num : (0:ℕ) < 10) _
      omega
