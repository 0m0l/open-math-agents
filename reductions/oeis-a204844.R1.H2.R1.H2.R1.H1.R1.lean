import OMAReductions.R_oeis_a204844_R1_H2_R1_H2_R1

-- Reduction oeis-a204844.R1.H2.R1.H2.R1.H1.R1 of oeis-a204844.R1.H2.R1.H2.R1.H1.
-- Decomposes the finite circular-prime elimination (7 <= length <= 12) into:
-- H1: every circular prime with at least 2 decimal digits has all digits in {1, 3, 7, 9};
-- H2: no circular prime of length 7 has all digits in {1, 3, 7, 9};
-- H3: no circular prime of length in {8, 9, 10, 11, 12} has all digits in {1, 3, 7, 9}.

namespace OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a204844 OMA.R_oeis_a204844_R1_H2_R1_H2_R1

/-- Every circular prime with at least two decimal digits uses only digits from `{1, 3, 7, 9}`. -/
def H1 : Prop := ∀ p : ℕ, IsCircularPrime p → 2 ≤ (Nat.digits 10 p).length →
  ∀ d ∈ Nat.digits 10 p, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9

/-- No circular prime of decimal length `7` uses only digits from `{1, 3, 7, 9}`. -/
def H2 : Prop := ∀ p : ℕ, IsCircularPrime p → (Nat.digits 10 p).length = 7 →
  (∀ d ∈ Nat.digits 10 p, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) → False

/-- No circular prime of decimal length `8` through `12` uses only digits from `{1, 3, 7, 9}`. -/
def H3 : Prop := ∀ p : ℕ, IsCircularPrime p →
  8 ≤ (Nat.digits 10 p).length → (Nat.digits 10 p).length ≤ 12 →
  (∀ d ∈ Nat.digits 10 p, d = 1 ∨ d = 3 ∨ d = 7 ∨ d = 9) → False

theorem main : H1 → H2 → H3 → OMA.R_oeis_a204844_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 p hc h7 h12
  have hdigs := h1 p hc (by omega)
  by_cases hlen7 : (Nat.digits 10 p).length = 7
  · exact h2 p hc hlen7 hdigs
  · exact h3 p hc (by omega) h12 hdigs

end OMA.R_oeis_a204844_R1_H2_R1_H2_R1_H1_R1
