import Mathlib

/-!
# Smoothness and reducedness of the inertia stack

Source: https://mathoverflow.net/questions/294681

Does smoothness over a field pass from a separated, finite type Deligne–Mumford stack
to its inertia stack? Does reducedness pass? We formalize Jason Starr's counterexample
for the field `𝔽₂`, with the constant cyclic group of order two acting on the affine
plane by the involution `(x, y) ↦ (x, y + x²)`.

The formulation uses the affine atlases of this quotient and its inertia. For a
finite constant group acting on `Spec A`, the quotient has the finite étale
surjective atlas `Spec A`. Its diagonal is finite: on that atlas it is the
finite disjoint union of the graphs of the action maps, each a closed immersion.
The base is the spectrum of a field, hence Noetherian. The atlas of the inertia
is the disjoint union, over group elements, of the scheme-theoretic fixed loci
(Stacks Project, tag 06PB). A fixed locus for `g` has coordinate ring
`A / (g(a) - a | a ∈ A)`. Smoothness and reducedness of the quotient and its
inertia are tested on these étale atlases. In the counterexample the plane is
smooth and reduced, while the fixed locus for the nonidentity element is
neither smooth nor reduced.
-/

namespace OMA.S_mo_294681

abbrev K := ZMod 2
abbrev Plane := MvPolynomial (Fin 2) K
abbrev G := Multiplicative K

noncomputable def fixedIdeal (σ : Plane ≃ₐ[K] Plane) : Ideal Plane :=
  Ideal.span (Set.range fun a : Plane => σ a - a)

abbrev fixedRing (σ : Plane ≃ₐ[K] Plane) := Plane ⧸ fixedIdeal σ

theorem main :
    ∃ ρ : G →* (Plane ≃ₐ[K] Plane),
      (ρ (Multiplicative.ofAdd 1)) (MvPolynomial.X 0) = MvPolynomial.X 0 ∧
      (ρ (Multiplicative.ofAdd 1)) (MvPolynomial.X 1) =
        MvPolynomial.X 1 + MvPolynomial.X 0 ^ 2 ∧
      Algebra.Smooth K Plane ∧ IsReduced Plane ∧
      ¬ Algebra.Smooth K (fixedRing (ρ (Multiplicative.ofAdd 1))) ∧
      ¬ IsReduced (fixedRing (ρ (Multiplicative.ofAdd 1))) := by
  sorry

end OMA.S_mo_294681
