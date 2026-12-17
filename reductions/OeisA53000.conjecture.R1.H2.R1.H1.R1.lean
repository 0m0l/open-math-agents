import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1

/-!
# Reduction OeisA53000.conjecture.R1.H2.R1.H1.R1 (size split)

Step `OMA.R_OeisA53000_conjecture_R1_H2_R1.H1`: every `x ≤ 4 * 10^8` has a prime in `(x, x + 250]`.
This is a finite sieve computation; a single kernel certificate for the whole range does not fit
the checker's memory cap, so the range is split into four blocks of `10^8`. Each block is the
same statement restricted to `lo ≤ x < hi`, checked by a segmented kernel sieve.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H1_R1

/-- Block `0 ≤ x < 10^8`. -/
def H1 : Prop :=
  ∀ x : ℕ, x < 100000000 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 250

/-- Block `10^8 ≤ x < 2 * 10^8`. -/
def H2 : Prop :=
  ∀ x : ℕ, 100000000 ≤ x → x < 200000000 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 250

/-- Block `2 * 10^8 ≤ x < 3 * 10^8`. -/
def H3 : Prop :=
  ∀ x : ℕ, 200000000 ≤ x → x < 300000000 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 250

/-- Block `3 * 10^8 ≤ x ≤ 4 * 10^8`. -/
def H4 : Prop :=
  ∀ x : ℕ, 300000000 ≤ x → x ≤ 400000000 → ∃ p : ℕ, p.Prime ∧ x < p ∧ p ≤ x + 250

theorem main : H1 → H2 → H3 → H4 → OMA.R_OeisA53000_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 x hx
  by_cases a : x < 100000000
  · exact h1 x a
  by_cases b : x < 200000000
  · exact h2 x (by omega) b
  by_cases c : x < 300000000
  · exact h3 x (by omega) c
  exact h4 x (by omega) hx

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H1_R1
