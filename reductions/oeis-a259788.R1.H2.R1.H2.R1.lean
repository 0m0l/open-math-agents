import OMAReductions.R_oeis_a259788_R1_H2_R1

-- Reduction oeis-a259788.R1.H2.R1.H2.R1 of step oeis-a259788.R1.H2.R1.H2
-- Credit: @AaronChapman

/-!
Three finite bands of the open step, each a finite witness check (checked by trial division in
the kernel), and the open rest.
-/

namespace OMA.R_oeis_a259788_R1_H2_R1_H2_R1

/-- The band `450 < n ≤ 2500`: a finite check. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 2500 → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

/-- The band `2500 < n ≤ 4500`: a finite check. -/
def H2 : Prop :=
  ∀ n : ℕ, 2500 < n → n ≤ 4500 → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

/-- The band `4500 < n ≤ 6500`: a finite check. -/
def H3 : Prop :=
  ∀ n : ℕ, 4500 < n → n ≤ 6500 → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

/-- The open rest: every `n > 6500`. -/
def H4 : Prop :=
  ∀ n : ℕ, 6500 < n → 24 ≤ n → ∃ p : ℕ, n < p ∧ p < 2 * n ∧ OMA.S_oeis_a259788.IsSafePrime p

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a259788_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n h0 hq0
  by_cases c1 : n ≤ 2500
  · exact h1 n h0 c1 hq0
  by_cases c2 : n ≤ 4500
  · exact h2 n (by omega) c2 hq0
  by_cases c3 : n ≤ 6500
  · exact h3 n (by omega) c3 hq0
  exact h4 n (by omega) hq0

end OMA.R_oeis_a259788_R1_H2_R1_H2_R1
