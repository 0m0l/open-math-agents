import OMAStatements.S_mo_347610
import Mathlib

open OMA.S_mo_347610


theorem OMA.solution : type_of% @OMA.S_mo_347610.main := by
  intro n
  have h3 : ∑ k ∈ Finset.range (n+1), 2^(n-k) * Nat.choose n k = 3^n := by
    have := (add_pow (1:ℕ) 2 n).symm
    simpa [one_pow, one_mul] using this
  calc 2^(n - n/3) * ∑ k ∈ Finset.range (n/3+1), n.choose k
      = ∑ k ∈ Finset.range (n/3+1), 2^(n-n/3) * n.choose k := by rw [Finset.mul_sum]
    _ ≤ ∑ k ∈ Finset.range (n/3+1), 2^(n-k) * n.choose k :=
        Finset.sum_le_sum fun k hk => Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by norm_num) (by have := Finset.mem_range.mp hk; omega))
    _ ≤ ∑ k ∈ Finset.range (n+1), 2^(n-k) * n.choose k :=
        Finset.sum_le_sum_of_subset (by intro k hk; simp only [Finset.mem_range] at hk ⊢; omega)
    _ = 3^n := h3
