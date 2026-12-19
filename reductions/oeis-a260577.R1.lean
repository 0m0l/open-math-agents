import OMAStatements.S_oeis_a260577
import Mathlib

/-!
# A260577: Shevelev's majority conjecture for multiples of 3

Split the conjecture at `x = 25`. The finite range `6 <= x <= 25` is a purely
computational statement about the first 25 terms of the sequence, while the
general asymptotic range `25 < x` is the genuine open part. Each half is kept
as an explicit hypothesis, and `main` only performs the case split.
-/

open OMA.S_oeis_a260577

namespace OMA.R_oeis_a260577_R1

/-- Bounded range: the conjecture for `6 <= x <= 25`. -/
def H1 : Prop := ∀ x : ℕ, 6 ≤ x → x ≤ 25 →
    x ≤ 2 * ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i).card

/-- General range: the conjecture for `25 < x`. -/
def H2 : Prop := ∀ x : ℕ, 25 < x →
    x ≤ 2 * ((Finset.range x).filter fun i => 3 ∣ Nat.nth P i).card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a260577.main := by
  intro h1 h2 x hx
  by_cases h : x ≤ 25
  · exact h1 x hx h
  · exact h2 x (by omega)

end OMA.R_oeis_a260577_R1
