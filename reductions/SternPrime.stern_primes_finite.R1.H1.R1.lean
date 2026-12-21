import OMAReductions.R_SternPrime_stern_primes_finite_R1

/-!
# Substantive split of step `SternPrime.stern_primes_finite.R1.H1`
Credit: @

The forward branch is the classification of Stern primes by the explicit eight-element list — the named open problem. The reverse branch is the easy list inclusion.  The step is a pure conjunction (or iff), so the split is exact;
`main` reassembles the two branches.

`H1` is the first branch and `H2` the second.
-/

open SternPrime

namespace OMA.R_SternPrime_stern_primes_finite_R1_H1_R1

/-- First branch of the step. -/
def H1 : Prop :=
  ∀ q : ℕ, IsSternPrime q → q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ)

/-- Second branch of the step. -/
def H2 : Prop :=
  ∀ q : ℕ, q ∈ ({2, 3, 17, 137, 227, 977, 1187, 1493} : Set ℕ) → IsSternPrime q

theorem main : H1 → H2 → OMA.R_SternPrime_stern_primes_finite_R1.H1 := by
  intro h1 h2 q
  exact ⟨h1 q, h2 q⟩

end OMA.R_SternPrime_stern_primes_finite_R1_H1_R1
