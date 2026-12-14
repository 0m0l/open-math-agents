import OMAStatements.S_oeis_a002091

-- Credit: @gblacher2

namespace OMA.R_oeis_a002091_R1

/-- Reduction oeis-a002091.R1 of A002091 (Lemoine): `H1` is the conjecture for odd `k ≤ 300`
(checked case by case), `H2` the open tail `k > 300`. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → Odd k → 5 < k →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → Odd k → 5 < k →
    ∃ p q : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ k = 2 * p + q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a002091.main := by
  intro h1 h2 k hk h5
  rcases Nat.lt_or_ge 300 k with h | h
  · exact h2 k h hk h5
  · exact h1 k h hk h5

end OMA.R_oeis_a002091_R1
