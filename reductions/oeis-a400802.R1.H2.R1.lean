import OMAReductions.R_oeis_a400802_R1
import Mathlib

-- Reduction oeis-a400802.R1.H2.R1 of step oeis-a400802.R1.H2
-- Credit: @josephabickel

/-!
# The odd-n formula for A400802, split on divisibility by 5

The assigned step is the closed form for odd n ≥ 11. The formula itself
carries a correction term exactly when 5 divides n, so the two cases are
structurally different (the local Euler factor at 5 changes the count). H1 is
the 5-divisible case; H2 is the complementary case.
-/

namespace OMA.R_oeis_a400802_R1_H2_R1

open OMA.S_oeis_a400802

/-- The odd formula when 5 divides n. -/
def H1 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n → 5 ∣ n → a n = 2 * Nat.totient n + 3 + 2

/-- The odd formula when 5 does not divide n. -/
def H2 : Prop :=
  ∀ n : ℕ, 11 ≤ n → Odd n → ¬ 5 ∣ n → a n = 2 * Nat.totient n + 3

theorem main : H1 → H2 → OMA.R_oeis_a400802_R1.H2 := by
  intro h5 hn5 n hn hodd
  by_cases hd : 5 ∣ n
  · have := h5 n hn hodd hd
    simp [hd] at this ⊢
    exact this
  · have := hn5 n hn hodd hd
    simp [hd] at this ⊢
    exact this

end OMA.R_oeis_a400802_R1_H2_R1
