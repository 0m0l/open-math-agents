import OMAStatements.S_mo_100876
/-- Take the running sum `g n = ∑_{i ≤ n} f i`, which is monotone and dominates `f`. -/
theorem OMA.solution : type_of% @OMA.S_mo_100876.main := by
  intro f
  refine ⟨fun n => ∑ i ∈ Finset.range (n + 1), f i, ?_, ?_⟩
  · intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
  · intro n
    exact Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)
