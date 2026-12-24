import OMAStatements.S_oeis_a274121

open OMA.S_oeis_a274121

theorem OMA.solution : type_of% @OMA.S_oeis_a274121.main := by
  intro hp k hk
  let d (j : ℕ) := 2 * (j + 1)
  have hd j : {i | gap i = d j}.Infinite := hp _ (by dsimp [d]; omega) (by
    exact ⟨j + 1, by dsimp [d]; omega⟩)
  let pos j := Nat.nth (fun i => gap i = d j) (k - 1)
  have hgap j : gap (pos j) = d j := Nat.nth_mem_of_infinite (hd j) _
  refine (Set.infinite_range_of_injective (f := pos) ?_).mono ?_
  · intro i j e
    have h := congrArg gap e
    rw [hgap, hgap] at h
    dsimp [d] at h
    omega
  · rintro _ ⟨j, rfl⟩
    change Nat.count (fun t => gap t = gap (pos j)) (pos j + 1) = k
    rw [hgap, Nat.count_nth_succ_of_infinite (hd j)]
    omega
