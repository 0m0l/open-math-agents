import OMAReductions.R_oeis_a143109_R1

-- Reduction oeis-a143109.R1.H1.R1 of step oeis-a143109.R1.H1
-- Credit: @rough93

open MvPolynomial OMA.S_oeis_a143109

namespace OMA.R_oeis_a143109_R1_H1_R1

/-- Algebraic part of the D'Angelo-Kos-Riehl argument: a normalized
polynomial determines a finite coefficient diagram whose positive outgoing
differences are exactly its nonzero coefficients. -/
def H1 : Prop :=
  ∀ r : Bivariate, (∀ m, 0 ≤ r.coeff m) → r.coeff 0 = 0 →
    (∀ x y : ℝ, x + y = 1 → MvPolynomial.eval ![x, y] r = 1) →
    ∃ q : ℕ → ℕ → ℝ,
      q 0 0 = 1 ∧
      (∀ a b, r.totalDegree ≤ a + b → q a b = 0) ∧
      (∀ a b, q a b ≤ (Nat.choose (a + b) a : ℝ)) ∧
      (∀ a b,
        r.coeff (Finsupp.equivFunOnFinite.symm ![a, b]) =
          (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
          (if a = 0 then 0 else q (a - 1) b) +
          (if b = 0 then 0 else q a (b - 1)) - q a b) ∧
      (∃ a b, a + b + 1 = r.totalDegree ∧ 0 < q a b) ∧
      r.support.card =
        (((Finset.range (r.totalDegree + 1)) ×ˢ
            (Finset.range (r.totalDegree + 1))).filter fun z =>
          z.1 + z.2 ≤ r.totalDegree ∧
          0 <
            (if z.1 = 0 ∧ z.2 = 0 then (1 : ℝ) else 0) +
            (if z.1 = 0 then 0 else q (z.1 - 1) z.2) +
            (if z.2 = 0 then 0 else q z.1 (z.2 - 1)) - q z.1 z.2).card

/-- Pure finite Newton-diagram part of the sharp degree bound. A triangular
array dominated by the full binomial diagram, with nonnegative outgoing
differences and a nonzero top diagonal, has sufficiently many positive
outgoing differences. -/
def H2 : Prop :=
  ∀ (d : ℕ) (q : ℕ → ℕ → ℝ),
    q 0 0 = 1 →
    (∀ a b, d ≤ a + b → q a b = 0) →
    (∀ a b, q a b ≤ (Nat.choose (a + b) a : ℝ)) →
    (∀ a b,
      0 ≤
        (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
        (if a = 0 then 0 else q (a - 1) b) +
        (if b = 0 then 0 else q a (b - 1)) - q a b) →
    (∃ a b, a + b + 1 = d ∧ 0 < q a b) →
    d + 3 ≤
      2 * ((((Finset.range (d + 1)) ×ˢ
          (Finset.range (d + 1))).filter fun z =>
        z.1 + z.2 ≤ d ∧
        0 <
          (if z.1 = 0 ∧ z.2 = 0 then (1 : ℝ) else 0) +
          (if z.1 = 0 then 0 else q (z.1 - 1) z.2) +
          (if z.2 = 0 then 0 else q z.1 (z.2 - 1)) - q z.1 z.2).card)

theorem main : H1 → H2 → OMA.R_oeis_a143109_R1.H1 := by
  intro hAlg hDiagram r hnon hzero hline
  obtain ⟨q, hq0, hvanish, hmajor, hcoeff, htop, hcard⟩ :=
    hAlg r hnon hzero hline
  have hout :
      ∀ a b,
        0 ≤
          (if a = 0 ∧ b = 0 then (1 : ℝ) else 0) +
          (if a = 0 then 0 else q (a - 1) b) +
          (if b = 0 then 0 else q a (b - 1)) - q a b := by
    intro a b
    rw [← hcoeff a b]
    exact hnon _
  have hb := hDiagram r.totalDegree q hq0 hvanish hmajor hout htop
  have hnat : r.totalDegree + 3 ≤ 2 * r.support.card := by
    simpa [hcard] using hb
  have hz : (r.totalDegree : ℤ) + 3 ≤ 2 * (r.support.card : ℤ) := by
    exact_mod_cast hnat
  omega

end OMA.R_oeis_a143109_R1_H1_R1
