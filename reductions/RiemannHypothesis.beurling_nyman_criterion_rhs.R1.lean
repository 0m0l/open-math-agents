import FormalConjectures.Paper.RiemannHypothesisEquivalents

-- Reduction RiemannHypothesis.beurling_nyman_criterion_rhs.R1 of RiemannHypothesis.beurling_nyman_criterion_rhs
-- Credit: @LordMike
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Beurling-Nyman density from the Riemann Hypothesis

The row `beurling_nyman_criterion_rhs` asks for the density in `L²(0, 1)` of the span of the
functions `x ↦ {θ / x}` with `∑ c_ν θ_ν = 0` (the Nyman-Beurling space).

* `H1` is the Beurling-Nyman criterion, the sibling row `RiemannHypothesis.beurling_nyman_criterion`
  word for word. It has a merged proof (`proofs/RiemannHypothesis.beurling_nyman_criterion.lean`,
  PR 10298 by @caa1982).
* `H2` is the Riemann Hypothesis itself, the open part.

This is an honest link, not progress on the analysis: by `H1` the row is equivalent to `H2`.
-/

namespace OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R1

/-- The Beurling-Nyman criterion (Nyman 1950, Beurling 1955). -/
def H1 : Prop :=
  RiemannHypothesis ↔
    Dense { RiemannHypothesis.fractScalarInvSumL2 n c θ | (n) (c) (θ)
      (hθ : ∀ ν, θ ν ∈ Set.Ioc 0 1) (h : ∑ ν, c ν * θ ν = 0) }

/-- The open part: the Riemann Hypothesis. -/
def H2 : Prop :=
  RiemannHypothesis

theorem main : H1 → H2 → type_of% @RiemannHypothesis.beurling_nyman_criterion_rhs := by
  intro h1 h2
  exact h1.mp h2

end OMA.R_RiemannHypothesis_beurling_nyman_criterion_rhs_R1
