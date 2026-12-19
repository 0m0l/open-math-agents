import OMAStatements.S_mo_332255

/-!
# Reduction of MathOverflow 332255 (Sun: every prime p > 5 has a prime q < p whose inverse mod p is a square)

`OMA.S_mo_332255.main` states the conjecture of the source. We split the range:

* `H1`: every prime p with 5 < p ≤ 15000 has a prime q < p and m with m^2 < p and q m^2 ≡ 1 (mod p).
  This is a
  finite computation; the step proof checks it in the Lean kernel (one witness per prime, tested against a
  bitset prime sieve).
* `H2`: the same for every prime p > 15000. This is the open part of Sun's conjecture; no proof is known.
-/

namespace OMA.R_mo_332255_R1

/-- The verified range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 < p → p ≤ 15000 → ∃ q m : ℕ, q.Prime ∧ q < p ∧ m ^ 2 < p ∧ q * m ^ 2 ≡ 1 [MOD p]

/-- The open tail. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 15000 < p → ∃ q m : ℕ, q.Prime ∧ q < p ∧ m ^ 2 < p ∧ q * m ^ 2 ≡ 1 [MOD p]

theorem main : H1 → H2 → type_of% @OMA.S_mo_332255.main := by
  intro h1 h2 p hp hp5
  by_cases h : p ≤ 15000
  · exact h1 p hp hp5 h
  · exact h2 p hp (by omega)

end OMA.R_mo_332255_R1
