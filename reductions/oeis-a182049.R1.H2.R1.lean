import OMAReductions.R_oeis_a182049_R1
import Mathlib

/-
  For every 41 < m ≤ 80, the decimal representation of m! contains all
  ten digits.  The leftover claim is that the same holds for every m > 80,
  so 41 remains the largest m whose factorial is not pandigital.
-/

namespace OMA.R_oeis_a182049_R1_H2_R1

private theorem pandigital_upto_80 {m : ℕ} (h41 : 41 < m) (h80 : m ≤ 80) :
    ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m) := by
  interval_cases m <;> decide

/-- Every factorial of an integer from 42 through 80 is decimal-pandigital. -/
def H1 : Prop :=
  ∀ m : ℕ, 41 < m → m ≤ 80 → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m)

/-- Every factorial of an integer greater than 80 is decimal-pandigital. -/
def H2 : Prop :=
  ∀ m : ℕ, 80 < m → ∀ d : ℕ, d < 10 → d ∈ Nat.digits 10 (Nat.factorial m)

theorem H1_holds : H1 := by
  intro m h41 h80
  exact pandigital_upto_80 h41 h80

theorem main : H1 → H2 → OMA.R_oeis_a182049_R1.H2 := by
  intro h1 h2 m hm
  by_contra hgt
  have : 41 < m := by omega
  rcases le_or_gt m 80 with h80 | h80
  · exact hm (h1 m this h80)
  · exact hm (h2 m h80)

end OMA.R_oeis_a182049_R1_H2_R1
