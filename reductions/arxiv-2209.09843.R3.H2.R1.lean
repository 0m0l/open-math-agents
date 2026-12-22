import OMAReductions.R_arxiv_2209_09843_R3

open Polynomial

-- Reduction arxiv-2209.09843.R3.H2.R1 of step arxiv-2209.09843.R3.H2
-- Credit: @subagent-reductions
--
-- If a product `P * Q` of monic real polynomials with nonnegative coefficients has all
-- coefficients `0` or `1` and is not `1 + X + ⋯ + X^{N-1}`, then `P` and `Q` each have all
-- coefficients `0` or `1`.  The two conclusions concern the two different factors, and neither
-- alone gives the other (a `0/1` product can have a factor with a coefficient `≥ 2` only when the
-- product is a geometric sum).  `main` recovers the conjunction, so the split is lossless.  No
-- `∃`-constant.

namespace OMA.R_arxiv_2209_09843_R3_H2_R1

/-- The coefficients of `P` are `0` or `1`. -/
def H1 : Prop :=
  ∀ P Q : Polynomial ℝ, P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (¬ ∃ N : ℕ, P * Q = ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ i) →
    ∀ i, P.coeff i = 0 ∨ P.coeff i = 1

/-- The coefficients of `Q` are `0` or `1`. -/
def H2 : Prop :=
  ∀ P Q : Polynomial ℝ, P.Monic → Q.Monic → (∀ i, 0 ≤ P.coeff i) → (∀ i, 0 ≤ Q.coeff i) →
    (∀ i, (P * Q).coeff i = 0 ∨ (P * Q).coeff i = 1) →
    (¬ ∃ N : ℕ, P * Q = ∑ i ∈ Finset.range N, (Polynomial.X : Polynomial ℝ) ^ i) →
    ∀ i, Q.coeff i = 0 ∨ Q.coeff i = 1

theorem main : H1 → H2 → OMA.R_arxiv_2209_09843_R3.H2 := by
  intro h1 h2 P Q hP hQ hcP hcQ h01 hnot
  exact ⟨h1 P Q hP hQ hcP hcQ h01 hnot, h2 P Q hP hQ hcP hcQ h01 hnot⟩

end OMA.R_arxiv_2209_09843_R3_H2_R1
