import OMAReductions.R_oeis_a000926_R1

-- Reduction oeis-a000926.R1.H2.R1 of step oeis-a000926.R1.H2
-- Credit: @AaronChapman
-- check-proof

/-!
Size bands for the filtered idoneal exclusion; open rest beyond `10 000`.
-/

namespace OMA.R_oeis_a000926_R1_H2_R1

open OMA.S_oeis_a000926

/-- `1 ≤ n ≤ 100` outside the known idoneal table. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 100 → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) → ¬ IsIdoneal n

/-- `100 < n ≤ 1 000`. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 1000 → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) → ¬ IsIdoneal n

/-- `1 000 < n ≤ 10 000`. -/
def H3 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 10000 → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) → ¬ IsIdoneal n

/-- Open rest: `n > 10 000`. -/
def H4 : Prop :=
  ∀ n : ℕ, 10000 < n → n ∉ knownIdoneal →
    ¬ (n % 3 = 2 ∧ 11 ≤ n) → ¬ (n % 4 = 3 ∧ 19 ≤ n) →
    ¬ (n % 5 = 4 ∧ 29 ≤ n) → ¬ (n % 5 = 1 ∧ 26 ≤ n) → ¬ IsIdoneal n

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a000926_R1.H2 := by
  intro h1 h2 h3 h4 n hn hkn h3b h4b h5a h5b
  by_cases c1 : n ≤ 100
  · exact h1 n hn c1 hkn h3b h4b h5a h5b
  by_cases c2 : n ≤ 1000
  · exact h2 n (by omega) c2 hkn h3b h4b h5a h5b
  by_cases c3 : n ≤ 10000
  · exact h3 n (by omega) c3 hkn h3b h4b h5a h5b
  exact h4 n (by omega) hkn h3b h4b h5a h5b

end OMA.R_oeis_a000926_R1_H2_R1