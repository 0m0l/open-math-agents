import OMAStatements.S_arxiv_2101_00763

/-!
# Reduction arxiv-2101.00763.R1 of Dyadic bi-parameter repeated commutator and dyadic product BMO

The pinned statement is the conjunction of the two questions the source keeps apart:
Nehari's theorem on the bidisc, and the dyadic bi-parameter characterization of the repeated
commutator with a constant uniform in the symbol. The paper proves neither (its Theorems 9.1
and 9.2 assume the symbol skips scales, and Section 7 says where the general argument fails),
so each conjunct is a separate open problem. Splitting them lets the two be attacked
independently; a proof of both closes the problem.

Credit: @theopavlove
-/

namespace OMA.R_arxiv_2101_00763_R1

/-- Nehari's theorem on the bidisc: the little Hankel form with symbol `a` is bounded exactly
when `a` is the Fourier transform of a bounded function on the two-torus. -/
def H1 : Prop := OMA.S_arxiv_2101_00763.BidiscNehari

/-- The dyadic bi-parameter characterization: for a symbol `b` integrable on compact subsets of
the plane, the repeated commutator `[T2,[T1,b]]` has bounded form exactly when `b` has bounded
dyadic product BMO, with two constants that do not depend on `b`. No restriction is imposed on
the parity of the nonzero Haar coefficients of `b`. -/
def H2 : Prop := OMA.S_arxiv_2101_00763.DyadicCharacterization

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2101_00763.main := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_arxiv_2101_00763_R1
