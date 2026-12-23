import OMAStatements.S_mse_2347403

theorem OMA.solution : type_of% @OMA.S_mse_2347403.main := by
  intro q hq _
  refine ⟨q 0 + q 1, fun k hk => ?_⟩
  have h2 : 2 ≤ k := by
    by_contra! h
    have := hq.monotone (show k ≤ 1 by omega)
    omega
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h2
  have htail := Finset.sum_le_sum (s := Finset.range j) (g := fun _ => q (2 + j))
    fun i hi => hq.monotone (Nat.add_le_add_left (Finset.mem_range.mp hi).le 2)
  simp at htail
  calc
    _ ≤ ∑ i ∈ Finset.range (2 + j), q i := by
      rw [Finset.sum_filter]
      exact Finset.sum_le_sum fun i _ => by split <;> simp
    _ = q 0 + q 1 + ∑ i ∈ Finset.range j, q (2 + i) := by
      rw [Finset.sum_range_add]
      simp [Finset.sum_range_succ]
    _ ≤ _ := by
      simpa [show 2 + j - 1 = j + 1 by omega, Nat.add_mul, Nat.add_comm] using Nat.add_le_add hk.le htail
