import OMAStatements.S_oeis_a159881


open OMA.S_oeis_a159881 Finset

def M (n k : ℕ) : ℕ := ∑ t ∈ range (n+1), (n+1-t)*Nat.stirlingSecond t k

lemma signed (n k : ℕ) : triangle n k = (-1:ℤ)^k * M n k := by
  induction n generalizing k with
  | zero => cases k <;> simp [triangle, M]
  | succ n ih =>
    cases k with
    | zero => simp [triangle, M, sum_range_succ']; ring
    | succ k =>
      rw [triangle, ih, ih, M, M, M, sum_range_succ' _ (n+1)]
      simp [mul_sum, Nat.stirlingSecond_succ_succ, pow_succ, mul_add, sum_add_distrib, mul_left_comm]
      ring

theorem OMA.solution : type_of% @OMA.S_oeis_a159881.main := by
  intro n
  simp [signed, Int.natAbs_mul]
  unfold M; rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← mul_sum, bellCount]
  congr 1
  symm
  apply sum_subset (range_mono (by simp at hm; omega))
  intro k _ hk
  exact Nat.stirlingSecond_eq_zero_of_lt (by simp at hk; omega)
