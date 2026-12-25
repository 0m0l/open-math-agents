import OMAReductions.R_oeis_a299537_R1_H3_R1
import Mathlib

/-!
# Sun's A299537, second conjecture, above 1000

@azmiozgen stated both parts, @PieLord757 removed multiples of four and
@dogaozden split at 1000. Following @loisperrigon's desk note 1202110,
use the count only at half an even argument. We also seek the converse,
and an exact criterion eliminating all four original coordinates.
For odd n, the two choices of a distinguished coordinate give a ratio c
with 1+3c or c+3 a power of four. Test the remainder by its prime factors.
The source is https://oeis.org/A299537. As @math3matica noted (822288),
the doubled conditions are essential. The large-input test H4 is open.
-/
-- Credit: @pankajarm

namespace OMA.R_oeis_a299537_R1_H3_R1_H2_R1
open OMA.S_oeis_a299537

/-- On even input the doubled condition is equivalent to a positive count. -/
def H1 : Prop := ∀ m : ℕ, 0 < a m ↔
  ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = (2*m) ^ 2 ∧
    (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))

/-- All admissible pairs and the sum-of-two-squares criterion for their remainder. -/
def H2 : Prop := ∀ n : ℕ,
  (∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
    (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))) ↔
  ∃ i c j R : ℕ, (1 + 3*c = 4^j ∨ c + 3 = 4^j) ∧
    n^2 = (2 * 4^i)^2 * (1 + c^2) + R ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)

/-- The finite extension avoids repeating the parent check through 1000. -/
def H3 : Prop := ∀ n : ℕ, 1000 < n → n ≤ 16384 → ¬ 4 ∣ n →
  ∃ x y z w : ℕ, x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 = n ^ 2 ∧
    (IsPow4 (2 * x) ∨ IsPow4 (2 * y)) ∧ IsPow4 (2 * (x + 3 * y))

/-- Open. The even branch now needs only the positivity part of the first
conjecture at odd arguments. The odd branch tests two exponents and a remainder. -/
def H4 : Prop := ∀ n : ℕ, 16384 < n → ¬ 4 ∣ n →
  if 2 ∣ n then 0 < a (n / 2)
  else ∃ i c j R : ℕ, (1 + 3*c = 4^j ∨ c + 3 = 4^j) ∧
    n^2 = (2 * 4^i)^2 * (1 + c^2) + R ∧
    ∀ q ∈ R.primeFactors, q % 4 = 3 → Even (padicValNat q R)

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a299537_R1_H3_R1.H2 := by
  intro he ho hf ht n _ h4 hn
  by_cases h : n ≤ 16384
  · exact hf n hn h h4
  have t := ht n (by omega) h4
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2] at t
    have u := (he _).mp t
    rwa [Nat.mul_div_cancel' h2] at u
  · rw [if_neg h2] at t
    exact (ho n).mpr t

end OMA.R_oeis_a299537_R1_H3_R1_H2_R1
