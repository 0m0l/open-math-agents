import OMAReductions.R_oeis_a179240_R1

-- Step oeis-a179240.R1.H2: each Farey row contributes at least one denominator, so index n lies inside the list, and every entry is a rational denominator, hence positive.

open OMA.S_oeis_a179240 in
theorem OMA.solution : OMA.R_oeis_a179240_R1.H2 := by
  intro n
  show 1 ≤ A006843 (n + 1)
  unfold A006843
  have hrow : ∀ m : ℕ, 1 ≤ (fareyRow (m + 1)).length := by
    intro m
    unfold fareyRow
    rw [List.length_map, Finset.length_sort]
    apply Finset.card_pos.2
    exact ⟨(0 : ℚ) / (1 : ℚ), Finset.mem_image.2 ⟨(0, 1), by simp, rfl⟩⟩
  have htot : ∀ k : ℕ, k ≤ ((List.range k).flatMap (fun m => fareyRow (m + 1))).length := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, List.length_append]
      have := hrow k
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      omega
  have hmem : ∀ x ∈ (List.range (n + 1 + 1)).flatMap (fun m => fareyRow (m + 1)), 1 ≤ x := by
    intro x hx
    simp only [List.mem_flatMap, fareyRow, List.mem_map] at hx
    obtain ⟨_, _, q, _, rfl⟩ := hx
    exact q.den_pos
  have hlen := htot (n + 1 + 1)
  rw [show n + 1 - 1 = n by omega, List.getD_eq_getElem _ _ (by omega)]
  exact hmem _ (List.getElem_mem _)
