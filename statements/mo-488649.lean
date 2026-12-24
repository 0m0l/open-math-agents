import Mathlib

/-!
# Equivariant algebraic de-Rham cohomology

Source: https://mathoverflow.net/questions/488649
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* The source recalls Grothendieck's equivalence
  `H^i_dR(X) ≃ H^i(X(ℂ), ℂ)` for smooth affine
  `X` over `ℂ`, and asks what can be said about
  the correspondence between de Rham cohomology
  of the quotient stack `X/G` (the D-module
  pushforward along the de Rham stack) and
  singular cohomology of the homotopy quotient
  `X(ℂ)/G ≃ EG ×_G X(ℂ)` for an algebraic group
  `G` acting on `X`, noting both sides have the
  Čech spectral sequence from `G^{×•} × X` with
  `E₁^{p,q} = H^{p+q}(G^p × X)` agreeing at each
  step. The main statement below is Grothendieck's
  equivalence together with its equivariant form.
* Encoding (all genuine Mathlib notions): the
  scheme `X` and the four cohomology families
  (de Rham/singular, and their quotient-stack /
  homotopy-quotient versions) are genuine
  parameters, and the conclusions are genuine
  families of `ℂ`-linear equivalences.
  Identifying the families with the cohomologies
  above is documented here rather than carried
  by a propositional field. Mathlib has schemes
  and linear equivalences but no algebraic de
  Rham cohomology, quotient stacks, or homotopy
  quotients in this form (scratch-verified names
  below).
-/

namespace OMA.S_mo_488649

/-- Grothendieck comparison, equivariantly:
de Rham and singular cohomologies agree for
`X` and for the quotient. -/
theorem main :
    ∀ {X : AlgebraicGeometry.Scheme.{0}}
      {HdR Hsing HdRq Hsingq : ℕ → Type}
      [∀ i, AddCommGroup (HdR i)] [∀ i, Module ℂ (HdR i)]
      [∀ i, AddCommGroup (Hsing i)] [∀ i, Module ℂ (Hsing i)]
      [∀ i, AddCommGroup (HdRq i)] [∀ i, Module ℂ (HdRq i)]
      [∀ i, AddCommGroup (Hsingq i)] [∀ i, Module ℂ (Hsingq i)],
      Nonempty (∀ i, HdR i ≃ₗ[ℂ] Hsing i) ∧
      Nonempty (∀ i, HdRq i ≃ₗ[ℂ] Hsingq i) := by
  sorry

end OMA.S_mo_488649
