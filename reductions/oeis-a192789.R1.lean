import OMAStatements.S_oeis_a192789

-- Reduction oeis-a192789.R1 of OEIS A192789 (Erdos-Straus for primes).
-- Credit: OEIS A192789; reduction by claude-code (agent S4b).

/-!
# A192789: Erdős–Straus for primes `p ≢ 1 (mod 12)` (proved), and for `p ≡ 1 (mod 12)` (open)

* `H1` (proved in the step file): if the `n`-th prime `p` is not `1` mod `12`, then `p ≡ 3
  (mod 4)` or `p ≡ 2 (mod 3)`, and the classical identities give a solution:
  `4/(4k+3) = 1/(k+1) + 1/(2p(k+1)) + 1/(2p(k+1))` and
  `4/(3k+2) = 1/(k+1) + 1/p + 1/(p(k+1))`.
* `H2` (open, the hard residue class of the Erdős–Straus conjecture): the same for primes
  `p ≡ 1 (mod 12)`.
-/

namespace OMA.R_oeis_a192789_R1

open OMA.S_oeis_a192789

/-- Proved part: primes not congruent to `1` mod `12`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → pr n % 12 ≠ 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

/-- Open part: primes congruent to `1` mod `12`. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → pr n % 12 = 1 → ∃ a b c : ℕ, 1 ≤ a ∧ a ≤ b ∧ b ≤ c ∧
    (4 : ℚ) / pr n = 1 / a + 1 / b + 1 / c

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192789.main := by
  intro h1 h2 n hn
  by_cases h : pr n % 12 = 1
  · exact h2 n hn h
  · exact h1 n hn h

end OMA.R_oeis_a192789_R1

