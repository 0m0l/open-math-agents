import OMAStatements.S_oeis_a205531

/-!
# Reduction of OEIS A205531

The target is a **characterisation of the primes** by the existence of an Underwood witness:

  `∀ p, Nat.Prime p ↔ ∃ y, IsUnderwoodWitness p y`

`→` and `←` are genuinely different mathematics:

* `→`: every prime admits a witness `y` — an existence statement requiring a concrete construction for each
  prime (the Kronecker-symbol condition plus the congruence modulo `p` and the quadratic `x² ± y·x + 1`).
* `←`: if a witness exists then `p` is prime — a converse that rules out composites, i.e. the witness *certifies*
  primality.

So the `↔` splits into an existence/construction direction and a certification direction, each independently
meaningful, and `main` reassembles it with `Iff.intro`.
-/

namespace OMA.R_oeis_a205531_R1

open OMA.S_oeis_a205531

/-- Every prime has an Underwood witness. -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → ∃ y : ℕ, IsUnderwoodWitness p y

/-- Having an Underwood witness certifies primality. -/
def H2 : Prop := ∀ p : ℕ, (∃ y : ℕ, IsUnderwoodWitness p y) → Nat.Prime p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a205531.main := by
  intro h1 h2 p
  exact Iff.intro (h1 p) (h2 p)

end OMA.R_oeis_a205531_R1
