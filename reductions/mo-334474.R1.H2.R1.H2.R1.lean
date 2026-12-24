import OMAReductions.R_mo_334474_R1_H2_R1

namespace OMA.R_mo_334474_R1_H2_R1_H2_R1

/-- Even case of `mo-334474.R1.H2.R1.H2`. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 1150 < n → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

/-- Odd case of `mo-334474.R1.H2.R1.H2`. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 1150 < n → ∃ x y a b c d : ℕ, n = x ^ 2 + y ^ 2 + (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2

theorem main : H1 → H2 → OMA.R_mo_334474_R1_H2_R1.H2 := by
  intro h1 h2 n
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n he
  · exact h2 n ho

end OMA.R_mo_334474_R1_H2_R1_H2_R1
