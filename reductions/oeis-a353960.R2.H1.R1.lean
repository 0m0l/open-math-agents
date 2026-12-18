import OMAReductions.R_oeis_a353960_R2
import Mathlib

/-!
Split the remaining prime-visitation claim into two independent arithmetic
questions: whether every large prime is a value of floor(j / tau(j)), and
whether the Sycamore orbit visits at least one such preimage.
Credit: @josephabickel
-/

namespace OMA.R_oeis_a353960_R2_H1_R1

open OMA.S_oeis_a353960

/-- Every prime p with p / tau(p) > 10 lies in the image of j ↦ ⌊j / tau(j)⌋. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 10 < p / p.divisors.card →
    ∃ x : ℕ, 0 < x ∧ x / x.divisors.card = p

/-- Some preimage of such a prime is visited by the orbit. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10 < p / p.divisors.card →
    (∃ x : ℕ, 0 < x ∧ x / x.divisors.card = p) →
    ∃ x : ℕ, (0 < x ∧ x / x.divisors.card = p) ∧ ∃ i : ℕ, a (i + 1) = x

theorem main : H1 → H2 → OMA.R_oeis_a353960_R2.H1 := by
  intro hexists hvisit p hp hquot
  exact hvisit p hp hquot (hexists p hp hquot)

end OMA.R_oeis_a353960_R2_H1_R1
