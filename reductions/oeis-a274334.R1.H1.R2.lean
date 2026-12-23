import OMAReductions.R_oeis_a274334_R1

-- Reduction oeis-a274334.R1.H1.R2 of step R1.H1 (every prime p ≥ 73 is a term of A274334).
-- Credit: @timosachsenberg

/-!
For positive integers with `a + b + c = p` one has the identity
`p ^ 3 = a ^ 3 + b ^ 3 + c ^ 3 + 3 (a + b) (b + c) (c + a)`.
So `p` is a term as soon as `3 (a + b) (b + c) (c + a)` is a perfect cube for some such split
(three terms summing to p; these are exactly the positive points of the toric identity
`(P + Q + R) ^ 3 = (P - Q + R) ^ 3 + (-P + Q + R) ^ 3 + (P + Q - R) ^ 3 + 24 P Q R`).

A. Van Kerckhoven (avk-lab), Cubes of primes as sums of four positive cubes (OEIS A274334),
Zenodo 10.5281/zenodo.24890486 (2026, not refereed; the toric lemma, the density-one theorem and its corollary
on three terms, and the subsection on three terms summing to p): a complete search finds 904 primes
below 10^6 with no such split, the largest being 973537, and the primes with a split have density 1
(outline proof via Hecke's theorem). The paper also verifies by computer that every prime 73 ≤ p < 10^11 is a term.

This reduction splits R1.H1 into three finite ranges below 10^6 (H1, H2, H3: one explicit witness per prime,
~26 000 primes each) and the open part H4: a prime p ≥ 10^6 with no three-term split is a term.
H4 follows from the three-terms conjecture of the paper (every large prime has a split), and by the data above
it is expected to be vacuous: no prime between 973537 and 10^6 lacks a split.
-/

namespace OMA.R_oeis_a274334_R1_H1_R2

open OMA.S_oeis_a274334

/-- Finite: every prime `73 ≤ p < 300000` is a term. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 73 ≤ p → p < 300000 → IsTerm p

/-- Finite: every prime `300000 ≤ p < 650000` is a term. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 300000 ≤ p → p < 650000 → IsTerm p

/-- Finite: every prime `650000 ≤ p < 1000000` is a term. -/
def H3 : Prop := ∀ p : ℕ, p.Prime → 650000 ≤ p → p < 1000000 → IsTerm p

/-- The open part: a prime `p ≥ 10^6` that is not `a + b + c` (all positive) with
`3 (a + b) (b + c) (c + a)` a cube is a term. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → 1000000 ≤ p →
    (∀ a b c m : ℕ, 0 < a → 0 < b → 0 < c → a + b + c = p →
      3 * ((a + b) * (b + c) * (c + a)) ≠ m ^ 3) →
    IsTerm p

theorem three_terms {a b c m : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hm : 3 * ((a + b) * (b + c) * (c + a)) = m ^ 3) : IsTerm (a + b + c) := by
  have hpos : 0 < m ^ 3 := by rw [← hm]; positivity
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · rw [h] at hpos; simp at hpos
    · exact h
  exact ⟨a, b, c, m, ha, hb, hc, hm0, by rw [← hm]; ring⟩

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a274334_R1.H1 := by
  intro h1 h2 h3 h4 p hp h73
  by_cases r1 : p < 300000
  · exact h1 p hp h73 r1
  by_cases r2 : p < 650000
  · exact h2 p hp (by omega) r2
  by_cases r3 : p < 1000000
  · exact h3 p hp (by omega) r3
  by_cases split : ∃ a b c m : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a + b + c = p ∧
      3 * ((a + b) * (b + c) * (c + a)) = m ^ 3
  · obtain ⟨a, b, c, m, ha, hb, hc, rfl, hm⟩ := split
    exact three_terms ha hb hc hm
  · exact h4 p hp (by omega) (fun a b c m ha hb hc hs hm => split ⟨a, b, c, m, ha, hb, hc, hs, hm⟩)

end OMA.R_oeis_a274334_R1_H1_R2
