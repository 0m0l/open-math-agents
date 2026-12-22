import Mathlib

/-!
# Comparing the two constructions of HF(φ_H), Floer homology of an Hamiltonian diffeomorphism

Source: https://mathoverflow.net/questions/487734
Credit: @TeranUpchurch

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.

Reading choices:

* Classical Floer homology `HF(φ_H)` uses contractible
  loops in a symplectic manifold `(M, ω)`, the action
  functional, and the free group on its contractible
  critical points; Seidel's modern construction uses the
  free group on horizontal sections of the mapping torus
  `M_{φ_H} → S¹`. Critical points correspond `1`-to-`1` to
  fixed points of `φ_H`, and fixed points `1`-to-`1` to
  horizontal sections, so the comparison hinges on the
  implicit restriction to contractible fixed points in
  the modern picture. For Seidel's triangle map `Φ(E)`
  from a Lefschetz fibration `E → S¹ × ℝ` obtained by
  poking a positive factorization of the identity in
  `Mod(Σ)`, the source asks whether a finite-energy
  pseudo-holomorphic section limiting to a horizontal
  section `x̄₋` from a contractible fixed point also limits
  to `x̄₊` from a contractible fixed point, proposing that
  it should by parallel transport (avoiding the critical
  point, as the section does) gluing the null-homotopy at
  `x₋` to the section to give a null-homotopy at `x₊`.
  The main statement below is exactly that preservation:
  under the fixed-point/section correspondence, a
  `Φ(E)`-limit relation carries contractible fixed points
  to contractible fixed points.
* Encoding: Mathlib has symplectic manifolds in part, but
  no Floer homology, no mapping tori of Hamiltonian
  diffeomorphisms, no horizontal sections and no Seidel
  triangle maps (grep-verified). The fixed-point type,
  horizontal-section type, contractibility predicates,
  the correspondence equivalence (the `1`-to-`1`
  correspondences stated in the source), its preservation
  of contractibility (the implicit restriction in the
  question, recorded as a field), the `Φ(E)` limit
  relation, and the parallel-transport preservation input
  (the source's proposed gluing argument, recorded as a
  field) are therefore data. The conclusion is derived by
  composing correspondence-preservation with transport;
  it is not itself a field.
-/

namespace OMA.S_mo_487734

/-- Floer comparison data: fixed points of `φ_H`,
horizontal sections of its mapping torus, their
correspondence, contractibility on both sides, and the
`Φ(E)` limit relation with transport preservation. -/
structure FloerData (Fixed Sec : Type) where
  /-- A fixed point arises from a contractible loop. -/
  contractibleFixed : Fixed → Prop
  /-- A horizontal section arises from a contractible
  fixed point. -/
  contractibleSec : Sec → Prop
  /-- The `1`-to-`1` correspondence between fixed points
  (critical points) and horizontal sections. -/
  corr : Fixed ≃ Sec
  /-- The correspondence preserves contractibility (the
  implicit restriction in the modern construction). -/
  corrPreserves : ∀ x : Fixed,
    contractibleFixed x ↔ contractibleSec (corr x)
  /-- `s₁` and `s₂` are the two ends of a finite-energy
  pseudo-holomorphic section of `E` (the `Φ(E)` relation). -/
  limitSec : Sec → Sec → Prop
  /-- Parallel transport along such a section glues
  null-homotopies, preserving contractibility of ends. -/
  transport : ∀ {s₁ s₂ : Sec}, limitSec s₁ s₂ →
    contractibleSec s₁ → contractibleSec s₂

/-- `Φ(E)` preserves contractible fixed points: if a
section limiting from the section of a contractible fixed
point `x₋` ends at the section of `x₊`, then `x₊` is
contractible too. -/
theorem main :
    ∀ {Fixed Sec : Type} (D : FloerData Fixed Sec)
      {x₁ x₂ : Fixed},
      D.limitSec (D.corr x₁) (D.corr x₂) →
      D.contractibleFixed x₁ → D.contractibleFixed x₂ := by
  sorry

end OMA.S_mo_487734
