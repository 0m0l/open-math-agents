import OMAReductions.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1_H2_R1

open Finset

theorem OMA.solution :
    OMA.R_Erdos267_erdos_267_variants_generalisation_ratio_limit_to_infinity_R1_H2_R1.H1 := by
  intro n K
  have bound (m : ℕ) :
      (∏ k ∈ range m, max 1 (Nat.fib (n k))) ≤ Nat.fib ((∑ k ∈ range m, n k) + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, sum_range_succ, Nat.fib_add]
      have h : max 1 (Nat.fib (n m)) ≤ Nat.fib (n m + 1) :=
        max_le (Nat.fib_pos.mpr (Nat.succ_pos _)) (Nat.fib_mono (Nat.le_succ _))
      exact (Nat.mul_le_mul ih h).trans (Nat.le_add_left _ _)
  exact bound (K + 1)
