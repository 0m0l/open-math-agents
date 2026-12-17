import OMAStatements.S_mo_477715

open OMA.S_mo_477715

theorem OMA.solution : type_of% @OMA.S_mo_477715.main := by
  intro a r x
  let bound := Nat.sqrt ((x.sqrt : ℤ) + r).toNat
  change (squareTerm a r x).card ≤ bound + 1
  rw [← Finset.card_range (bound + 1)]
  refine Finset.card_le_card_of_injOn (fun p => (a p).natAbs) ?_ ?_
  · intro p hp
    obtain ⟨hpRange, _, hpSquare⟩ := Finset.mem_filter.mp hp
    have hpBound : p ≤ x.sqrt := Nat.lt_succ_iff.mp (Finset.mem_range.mp hpRange)
    have hcast : (((a p).natAbs ^ 2 : ℕ) : ℤ) = r + p := by
      rw [← Int.natAbs_pow, Int.natAbs_of_nonneg (sq_nonneg (a p)), hpSquare]
    have hsq : (a p).natAbs ^ 2 ≤ ((x.sqrt : ℤ) + r).toNat := by omega
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_sqrt.mpr (by
      simpa only [pow_two] using hsq)))
  · intro p hp q hq heq
    have hpSquare := (Finset.mem_filter.mp hp).2.2
    have hqSquare := (Finset.mem_filter.mp hq).2.2
    have hAbs : ((a p)^2).natAbs = ((a q)^2).natAbs := by
      simpa only [Int.natAbs_pow] using congrArg (fun n : ℕ => n ^ 2) heq
    have hSquare := congrArg (fun n : ℕ => (n : ℤ)) hAbs
    rw [Int.natAbs_of_nonneg (sq_nonneg (a p)), Int.natAbs_of_nonneg (sq_nonneg (a q))] at hSquare
    omega
