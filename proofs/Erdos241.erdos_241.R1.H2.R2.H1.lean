import OMAReductions.R_Erdos241_erdos_241_R1_H2_R2

open Finset

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R1_H2_R2.H1 := by
  intro A N L hN count
  have bins (i : ℕ) : ∑ r ∈ range N, count i r = (A.card : ℝ)^3 := by
    have h := card_eq_sum_card_fiberwise (s := A ×ˢ A ×ˢ A) (t := range N)
      (f := fun t => (t.1 + t.2.1 + t.2.2 + i) % N)
      (fun _ _ => mem_range.mpr (Nat.mod_lt _ hN))
    unfold count
    rw [← Nat.cast_sum, ← h, card_product, card_product]
    push_cast
    ring
  have total : ∑ r ∈ range N, ∑ i ∈ range L, count i r =
      (L : ℝ) * (A.card : ℝ)^3 := by
    rw [sum_comm]
    simp [bins]
  rw [← total]
  simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1 : ℝ))
    (fun r => ∑ i ∈ range L, count i r)
