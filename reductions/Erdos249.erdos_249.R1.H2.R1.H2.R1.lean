import OMAReductions.R_Erdos249_erdos_249_R1_H2_R1

namespace OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1

open scoped Nat

/-- Exponential growth eventually puts the whole error allowance below half a period. -/
def H1 : Prop :=
  ∀ q : ℕ, ∃ N : ℕ, ∀ k : ℕ, N ≤ k → 2 * (q * (k + k + 2)) < 2 ^ k

/-- For each multiplier, arbitrarily long blocks of totients from k+1 through 2k
have a zero in bit k-1 after dyadic weighting and multiplication.
Only the low k bits matter, and no candidate numerator occurs. -/
def H2 : Prop :=
  ∀ q : ℕ, 3 ≤ q → ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧
    2 * ((q * (∑ i ∈ Finset.range k, φ (k + 1 + i) * 2 ^ (k - 1 - i))) % 2 ^ k) < 2 ^ k

theorem main : H1 → H2 → OMA.R_Erdos249_erdos_249_R1_H2_R1.H2 := by
  intro growth blocks p q hq _ _ _
  obtain ⟨N, hN⟩ := growth q
  obtain ⟨k, hk, hb⟩ := blocks q hq N
  have he := hN k hk
  let B := ∑ i ∈ Finset.range k, φ (k + 1 + i) * 2 ^ (k - 1 - i)
  let A := ∑ i ∈ Finset.range (k + 1), φ i * 2 ^ (k - i)
  have split : (∑ i ∈ Finset.range (k + k + 1), φ i * 2 ^ (k + k - i)) =
      A * 2 ^ k + B := by
    rw [show k + k + 1 = k + 1 + k by omega, Finset.sum_range_add]
    unfold A B
    rw [Finset.sum_mul]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have := Finset.mem_range.mp hi
      rw [mul_assoc, ← pow_add, show k + k - i = k - i + k by omega]
    · apply Finset.sum_congr rfl
      intro i hi
      rw [show k + k - (k + 1 + i) = k - 1 - i by omega]
  refine ⟨k + k, ?_⟩
  rw [split, mul_add q, ← mul_assoc q A, pow_add, ← mul_assoc p]
  change 2 * (q * B % 2 ^ k) < 2 ^ k at hb
  have hd := Nat.mod_add_div (q * B) (2 ^ k)
  rw [mul_comm (2 ^ k)] at hd
  by_cases h : p * 2 ^ k ≤ q * A + q * B / 2 ^ k
  · left
    have ht := Nat.mul_le_mul_right (2 ^ k) h
    rw [add_mul] at ht
    omega
  · right
    have ht := Nat.mul_le_mul_right (2 ^ k) (Nat.succ_le_of_lt (lt_of_not_ge h))
    rw [Nat.succ_mul, add_mul] at ht
    omega

end OMA.R_Erdos249_erdos_249_R1_H2_R1_H2_R1
