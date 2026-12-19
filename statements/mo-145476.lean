import Mathlib

/-!
# On infinitesimal deformation of projective varieties

Source: https://mathoverflow.net/questions/145476
Asked by Jana.

For a smooth complex projective variety embedded in projective space, does vanishing
of the normal section of a first-order deformation along a reduced closed subscheme
force that deformation to be trivial on one open neighborhood of the subscheme?

In the sentence introducing a smooth complex projective variety and its embedding,
variety means an integral scheme, and the embedding is a closed immersion over
`Spec ℂ`. Projective space is the Proj of the standard graded polynomial ring.
The flat morphism to the dual numbers in the question means a scheme morphism to
their spectrum, and the indicated special fiber is recorded by a pullback square.

The phrase corresponding to a global section uses the embedded interpretation from
the comment referring to Hartshorne, Deformation Theory, Proposition 2.3.
https://mathoverflow.net/questions/145476#comment375197_145476
The deformation is embedded in projective space over the dual numbers, lifting
the given embedding. On ambient affine opens the section is a compatible family
of module maps from the ideal of X to the functions on X, representing
`Hom(I/I², 𝒪_X)`. Its value at a local equation a is the reduction of b when
the pullback of a to the deformation is ε times b. This fixes the sign of the
correspondence. In the sentence about the image of s on Z, vanishing is expressed
by composing these maps with restriction of functions to Z. The conormal sheaf
is locally free for the given smooth closed embedding, so this computes
restriction of the normal section.

The concluding product is over `Spec ℂ`, and triviality means an isomorphism
over the dual-number base. Its special-fiber map can be made the identity by
composing with the base change of the inverse of its special-fiber automorphism.

For a check on a nondegenerate candidate, take the diagonal quartic surface
`x₀⁴ - x₁⁴ + x₂⁴ - x₃⁴ = 0`, its hyperplane section `x₀ = 0`, and the
perturbation `x₀ x₁ x₂ x₃`. Over the field with 17 elements, enumeration gave
600 projective points on the surface and 12 on the section, with the perturbation
zero at all 12. On the line `(u : u : v : v)`, the perturbation has coefficient
1 at `u²v²`. All 83521 first-order variations of the quartic equation from
moving that line had coefficient 0 there.
-/

namespace OMA.S_mo_145476

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

noncomputable abbrev ComplexBase : Scheme.{0} := Spec (CommRingCat.of ℂ)

noncomputable abbrev DualBase : Scheme.{0} := Spec (CommRingCat.of (DualNumber ℂ))

noncomputable def dualProjection : DualBase ⟶ ComplexBase :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)))

noncomputable def specialPoint : ComplexBase ⟶ DualBase :=
  Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom)

noncomputable local instance projectiveGrading (n : ℕ) :
    GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) :=
  MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := ℂ)

noncomputable abbrev projectiveSpace (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ)

noncomputable def projectiveProjection (n : ℕ) : projectiveSpace n ⟶ ComplexBase :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℂ) ≫
    Spec.map (CommRingCat.ofHom
      { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C (Fin (n + 1)) c⟩
        map_one' := Subtype.ext (map_one MvPolynomial.C)
        map_mul' a b := Subtype.ext (map_mul MvPolynomial.C a b)
        map_zero' := Subtype.ext (map_zero MvPolynomial.C)
        map_add' a b := Subtype.ext (map_add MvPolynomial.C a b) })

abbrev equations {X P : Scheme.{0}} (j : X ⟶ P) (U : P.Opens) :=
  RingHom.ker (j.app U).hom

def restrictEquation {X P : Scheme.{0}} (j : X ⟶ P)
    {U V : P.Opens} (h : V ≤ U) (a : equations j U) : equations j V :=
  ⟨P.presheaf.map (homOfLE h).op a.val, by
    change j.app V (P.presheaf.map (homOfLE h).op a.val) = 0
    rw [← CommRingCat.comp_apply, j.naturality (homOfLE h).op, CommRingCat.comp_apply]
    rw [show j.app U a.val = 0 from a.property, map_zero]⟩

abbrev localNormalSection {X P : Scheme.{0}} (j : X ⟶ P) (U : P.Opens) :=
  letI := (j.app U).hom.toAlgebra
  equations j U →ₗ[Γ(P, U)] Γ(X, j ⁻¹ᵁ U)

structure NormalSection {X P : Scheme.{0}} (j : X ⟶ P) where
  app (U : P.affineOpens) : localNormalSection j U.val
  compatible (U V : P.affineOpens) (h : V.val ≤ U.val) (a : equations j U.val) :
    X.presheaf.map (homOfLE (j.preimage_mono h)).op (app U a) =
      app V (restrictEquation j h a)

def NormalSection.vanishesOn {X P Z : Scheme.{0}} {j : X ⟶ P}
    (s : NormalSection j) (z : Z ⟶ X) : Prop :=
  ∀ (U : P.affineOpens) (a : equations j U.val),
    z.app (j ⁻¹ᵁ U.val) (s.app U a) = 0

structure EmbeddedDeformation {X P : Scheme.{0}} (p : P ⟶ ComplexBase) (j : X ⟶ P) where
  total : Scheme.{0}
  toAmbient : total ⟶ P
  toBase : total ⟶ DualBase
  overBase : toAmbient ≫ p = toBase ≫ dualProjection
  closedImmersion : IsClosedImmersion (pullback.lift toAmbient toBase overBase)
  flat : Flat toBase
  specialFiber : X ⟶ total
  fiberSquare : IsPullback specialFiber (j ≫ p) toBase specialPoint
  liftsEmbedding : specialFiber ≫ toAmbient = j

noncomputable def parameter {T : Scheme.{0}} (f : T ⟶ DualBase) (U : T.Opens) : Γ(T, U) :=
  f.appLE ⊤ U le_top ((Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).inv DualNumber.eps)

def EmbeddedDeformation.corresponds {X P : Scheme.{0}} {p : P ⟶ ComplexBase}
    {j : X ⟶ P} (D : EmbeddedDeformation p j) (s : NormalSection j) : Prop :=
  ∀ (U : P.affineOpens) (a : equations j U.val),
    ∃ b : Γ(D.total, D.toAmbient ⁻¹ᵁ U.val),
      D.specialFiber.appLE (D.toAmbient ⁻¹ᵁ U.val) (j ⁻¹ᵁ U.val)
          (by rw [← Scheme.Hom.comp_preimage, D.liftsEmbedding]) b = s.app U a ∧
      D.toAmbient.app U.val a.val = parameter D.toBase (D.toAmbient ⁻¹ᵁ U.val) * b

def EmbeddedDeformation.trivialOn {X P : Scheme.{0}} {p : P ⟶ ComplexBase}
    {j : X ⟶ P} (D : EmbeddedDeformation p j) (U : D.total.Opens) : Prop :=
  let V := D.specialFiber ⁻¹ᵁ U
  let v : V.toScheme ⟶ ComplexBase := V.ι ≫ j ≫ p
  ∃ e : U.toScheme ≅ pullback v dualProjection,
    e.hom ≫ pullback.snd v dualProjection = U.ι ≫ D.toBase

theorem main :
    ∀ (n : ℕ) (X Z : Scheme.{0}) [IsIntegral X] [IsReduced Z]
      (j : X ⟶ projectiveSpace n) [IsClosedImmersion j] [Smooth (j ≫ projectiveProjection n)]
      (z : Z ⟶ X) [IsClosedImmersion z]
      (D : EmbeddedDeformation (projectiveProjection n) j) (s : NormalSection j),
      D.corresponds s → s.vanishesOn z →
      ∃ U : D.total.Opens, (∀ x : Z, D.specialFiber (z x) ∈ U) ∧ D.trivialOn U := by
  sorry

end OMA.S_mo_145476
