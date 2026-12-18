import OMAReductions.R_oeis_a324309_R1

/-
  Finite settlement of the double-digit claim for 2^n on the range 126 < n <= 200,
  leaving the unbounded tail n > 200 as a leftover.  The factor 10 does not
  divide 2, so parent H1 is exactly this HasDouble statement.
-/

namespace OMA.R_oeis_a324309_R1_H1_R1

open OMA.S_oeis_a324309

/-- Adjacent repeated decimal digits of 2^n on the finite range 126 < n <= 200. -/
def H1 : Prop :=
  ∀ n : ℕ, 126 < n → n ≤ 200 → HasDouble (2 ^ n)

/-- Adjacent repeated decimal digits of 2^n for every n > 200. -/
def H2 : Prop :=
  ∀ n : ℕ, 200 < n → HasDouble (2 ^ n)

theorem main : H1 → H2 → OMA.R_oeis_a324309_R1.H1 := by
  intro h1 h2 n hn
  refine ⟨by decide, ?_⟩
  rcases Nat.lt_or_ge 200 n with hgt | hle
  · exact h2 n hgt
  · exact h1 n hn hle

end OMA.R_oeis_a324309_R1_H1_R1
