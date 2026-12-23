import OMAReductions.R_oeis_a141345_R1

/-
  The claim that the prime distance after a highly composite number is 1 or
  prime is split into a finite range n ≤ 55440 and the unbounded tail n > 55440.
-/

namespace OMA.R_oeis_a141345_R1_H1_R1

open OMA.S_oeis_a141345

/-- Prime distances after highly composite n ≤ 55440 are 1 or prime. -/
def H1 : Prop :=
  ∀ n : ℕ, IsHighlyComposite n → n ≤ 55440 → primeDistance n = 1 ∨ (primeDistance n).Prime

/-- Prime distances after highly composite n > 55440 are 1 or prime. -/
def H2 : Prop :=
  ∀ n : ℕ, IsHighlyComposite n → 55440 < n → primeDistance n = 1 ∨ (primeDistance n).Prime

theorem main : H1 → H2 → OMA.R_oeis_a141345_R1.H1 := by
  intro h1 h2 n hhc
  rcases Nat.lt_or_ge 55440 n with hgt | hle
  · exact h2 n hhc hgt
  · exact h1 n hhc hle

end OMA.R_oeis_a141345_R1_H1_R1
