import OMAStatements.S_oeis_a066881

-- Reduction oeis-a066881.R1 of A066881: Numbers k such that sigma(phi(k))/sigma(k) is an integer >= 4.
-- Split of the conjecture (every m ≥ 1 is a value σ(φ(k))/σ(k)) into the finite range m ≤ 5 and the open tail m > 5.
-- Credit: @gblacher2

namespace OMA.R_oeis_a066881_R1

open ArithmeticFunction

/-- Finite range: 1 ≤ m ≤ 5. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 5 → 1 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ sigma 1 (Nat.totient k) = m * sigma 1 k

/-- Open tail: m > 5. -/
def H2 : Prop :=
  ∀ m : ℕ, 5 < m → 1 ≤ m → ∃ k : ℕ, 1 ≤ k ∧ sigma 1 (Nat.totient k) = m * sigma 1 k

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066881.main := by
  intro h1 h2 m hm
  rcases Nat.lt_or_ge 5 m with h | h
  · exact h2 m h hm
  · exact h1 m h hm

end OMA.R_oeis_a066881_R1
