import OMAStatements.S_oeis_a134195
open OMA.S_oeis_a134195 Finset

-- arrayEntry q m is the sum of geometric q (i+1) over i < m; then Finset.sum_range_diag_flip swaps the double sum.
theorem OMA.solution : type_of% @OMA.S_oeis_a134195.main := by
  intro n
  have h q : ∀ m, arrayEntry q m = ∑ i ∈ range m, geometric q (i+1) :=
    Nat.rec rfl fun m ih => by rw [arrayEntry, ih, sum_range_succ']; simp [geometric, geom_sum_succ, mul_add, sum_add_distrib, mul_sum]; ring
  simp only [antidiagonalSum, row, h, ← sum_range_diag_flip]
  exact sum_congr rfl fun k _ => sum_congr rfl fun q hq => by congr 1; simp at hq; omega
