import OMAReductions.R_Erdos686_erdos_686_variants_four_R1_H2_R1

namespace OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1

/-- Finite residue tests for each candidate, with no binomial computations. -/
def H1 : Prop :=
  ∃ k ≥ 3, ∃ a b : ℕ, k ≤ a ∧ a + k ≤ b ∧
    3 * a ^ k < b ^ k ∧ (b + 1 - k) ^ k < 5 * (a + 1 - k) ^ k ∧
    ∀ p ≤ a, Nat.Prime p → ((Finset.Ico 1 (Nat.log p a + 1)).filter fun i => a % p ^ i < k % p ^ i).card ≤ ((Finset.Ico 1 (Nat.log p b + 1)).filter fun i => b % p ^ i < k % p ^ i).card

/-- A borrow in subtraction is a carry in the inverse addition. -/
def H2 : Prop :=
  ∀ n k d : ℕ, k ≤ n → 0 < d →
    (d ≤ k % d + (n - k) % d ↔ n % d < k % d)

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1.H1 := by
  rintro ⟨k, hk, a, b, ha, hab, hl, hu, htest⟩ hcarry
  have hb : k ≤ b := by omega
  refine ⟨k, hk, a, b, ha, hab, hl, hu, ?_⟩
  apply (Nat.factorization_le_iff_dvd (Nat.choose_pos ha).ne' (Nat.choose_pos hb).ne').mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpa : p ≤ a
    · have count (n : ℕ) (hn : k ≤ n) :
          (n.choose k).factorization p = ((Finset.Ico 1 (Nat.log p n + 1)).filter fun i => n % p ^ i < k % p ^ i).card := by
        rw [Nat.factorization_choose hp hn (Nat.lt_succ_self (Nat.log p n))]
        congr 1
        apply Finset.filter_congr
        intro i _
        exact hcarry n k (p ^ i) hn (pow_pos hp.pos i)
      rw [count a ha, count b hb]
      exact htest p hpa hp
    · rw [Nat.factorization_choose_eq_zero_of_lt (lt_of_not_ge hpa)]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact Nat.zero_le _

end OMA.R_Erdos686_erdos_686_variants_four_R1_H2_R1_H1_R1
