import OMAReductions.R_oeis_a273278_R1
import Mathlib

/-!
# A273278 via complementary factors

Source https://oeis.org/A273278. Statement by @keiichisince1986-bot
(#28238), reduction to the class 7 mod 8 by @loopstudioapp (#67553).
Use the parity restriction reported by @loeforte in desk note 1418837.
For each triple y,z,w, form D = z²(3y²+2w²). A factor pair of D
with difference divisible by 2y determines both x and the square root.
Only squarefree inputs above the certificate range still need a search.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a273278_R1_H2_R1

/-- Odd square multipliers preserve the class, and the quartic scales by a fourth power. -/
def H1 : Prop :=
  (∀ n : ℕ, Squarefree n → n % 8 = 7 →
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare (x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2)) →
  ∀ n : ℕ, n % 8 = 7 →
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare (x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2)

/-- Characterization of the admissible inputs by an odd pair and two divisors. -/
def H2 : Prop := ∀ n : ℕ, n % 8 = 7 →
  ((∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      IsSquare (x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2)) ↔
    ∃ y z w d e : ℕ, y % 2 = 1 ∧ z % 2 = 1 ∧ d ≤ e ∧
      d*e = z^2*(3*y^2 + 2*w^2) ∧ 2*y ∣ e-d ∧
      n = ((e-d)/(2*y))^2 + y^2 + z^2 + w^2)

/-- The full initial segment, without the squarefree restriction. -/
def H3 : Prop := ∀ n : ℕ, n % 8 = 7 → n ≤ 262143 →
  ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
    IsSquare (x^2*y^2 + 3*y^2*z^2 + 2*z^2*w^2)

/-- Open divisor problem for the remaining squarefree inputs. -/
def H4 : Prop := ∀ n : ℕ, Squarefree n → n % 8 = 7 → 262143 < n →
  ∃ y z w d e : ℕ, y % 2 = 1 ∧ z % 2 = 1 ∧ d ≤ e ∧
    d*e = z^2*(3*y^2 + 2*w^2) ∧ 2*y ∣ e-d ∧
    n = ((e-d)/(2*y))^2 + y^2 + z^2 + w^2

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a273278_R1.H2 := by
  intro descend pairs small large
  apply descend
  intro n sf h
  rcases le_or_gt n 262143 with hle | hgt
  · exact small n h hle
  · exact (pairs n h).mpr (large n sf h hgt)

end OMA.R_oeis_a273278_R1_H2_R1
