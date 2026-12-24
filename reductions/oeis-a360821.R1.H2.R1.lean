import OMAReductions.R_oeis_a360821_R1

-- Reduction oeis-a360821.R1.H2.R1 of step oeis-a360821.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a360821_R1_H2_R1

/-- There are arbitrarily large indices whose square plus one is prime. -/
def H1 : Prop :=
  ∀ a : ℕ, ∃ b : ℕ, a < b ∧ Nat.Prime (b ^ 2 + 1)

/-- A bound for the gap between consecutive indices with prime square plus one. -/
def H2 : Prop :=
  ∀ a b : ℕ, 887 ≤ a → a < b →
    Nat.Prime (a ^ 2 + 1) → Nat.Prime (b ^ 2 + 1) →
    (∀ j : ℕ, a < j → j < b → ¬ Nat.Prime (j ^ 2 + 1)) →
    b ^ 2 + 1 < 2 * (a + 1) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a360821_R1.H2 := by
  intro hunbounded hgaps
  have cover : ∀ n : ℕ, 887 ≤ n →
      ∃ k : ℕ, n ≤ k ∧ Nat.Prime (k ^ 2 + 1) ∧ k ^ 2 + 1 < 2 * n ^ 2 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      exact ⟨890, by decide, by norm_num, by decide⟩
    | succ n hn ih =>
      obtain ⟨k, hnk, hk, hhi⟩ := ih
      by_cases hnext : n + 1 ≤ k
      · have hsq : n ^ 2 ≤ (n + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        exact ⟨k, hnext, hk, hhi.trans_le (Nat.mul_le_mul_left 2 hsq)⟩
      · have heq : k = n := by omega
        subst k
        let l := Nat.find (hunbounded n)
        have hl : n < l ∧ Nat.Prime (l ^ 2 + 1) := Nat.find_spec (hunbounded n)
        have hgap : ∀ j : ℕ, n < j → j < l → ¬ Nat.Prime (j ^ 2 + 1) := by
          intro j hnj hjl hj
          exact Nat.find_min (hunbounded n) hjl ⟨hnj, hj⟩
        exact ⟨l, hl.1, hl.2, hgaps n l hn hl.1 hk hl.2 hgap⟩
  intro n _ _ hn
  obtain ⟨k, hnk, hk, hhi⟩ := cover n (by omega)
  exact ⟨k, hk, Nat.lt_succ_of_le (Nat.pow_le_pow_left hnk 2), hhi⟩

end OMA.R_oeis_a360821_R1_H2_R1
