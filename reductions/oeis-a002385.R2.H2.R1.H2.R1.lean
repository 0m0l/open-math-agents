import OMAReductions.R_oeis_a002385_R2_H2_R1

open OMA.S_oeis_a002385
namespace OMA.R_oeis_a002385_R2_H2_R1_H2_R1

/-- Even case of `oeis-a002385.R2.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ p : ℕ, Even p → 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    9 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 13 →
    (Nat.digits 10 p.primeCounting).length = (Nat.digits 10 p).length - 2 → False

/-- Odd case of `oeis-a002385.R2.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ p : ℕ, Odd p → 100 ≤ p → IsPalindromicPrime p → IsPalindromicPrime p.primeCounting →
    9 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 13 →
    (Nat.digits 10 p.primeCounting).length = (Nat.digits 10 p).length - 2 → False

theorem main : H1 → H2 → OMA.R_oeis_a002385_R2_H2_R1.H2 := by
  intro h1 h2 p
  rcases Nat.even_or_odd p with he | ho
  · exact h1 p he
  · exact h2 p ho

end OMA.R_oeis_a002385_R2_H2_R1_H2_R1
