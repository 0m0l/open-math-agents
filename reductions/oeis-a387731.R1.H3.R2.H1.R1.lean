import OMAReductions.R_oeis_a387731_R1_H3_R2

/-!
Reduction of step `oeis-a387731.R1.H3.R2.H1` by parity of the index.
H1 is the even-index half of the parity claim and H2 the odd-index half;
each is strictly weaker than the full statement, and `main` reassembles them
with `Nat.even_or_odd`.
-/

namespace OMA.R_oeis_a387731_R1_H3_R2_H1_R1

open OMA.S_oeis_a387731

/-- Even-index half of the parity claim. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → Even n → a n % 2 = n % 2

/-- Odd-index half of the parity claim. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → Odd n → a n % 2 = n % 2

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1_H3_R2.H1 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he
  · exact h2 n hn ho

end OMA.R_oeis_a387731_R1_H3_R2_H1_R1
