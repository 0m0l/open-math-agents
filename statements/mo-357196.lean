import Mathlib

namespace OMA.S_mo_357196

open AlgebraicGeometry CategoryTheory Limits

universe u

noncomputable abbrev ProjectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)

noncomputable def projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    ProjectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin (n + 1)) (R := k)
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

def IsProjectiveOver {k : Type u} [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ ProjectiveSpace k n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToSpec k n = f

noncomputable abbrev AffineLine (Y : Scheme.{u}) : Scheme.{u} :=
  AffineSpace (ULift.{u} (Fin 1)) Y

noncomputable def endpoint (Y : Scheme.{u}) (e : ℕ) : Y ⟶ AffineLine Y :=
  AffineSpace.homOfVector (𝟙 Y) (fun _ ↦ e)

def IsVectorBundle {Y : Scheme.{u}} (M : Y.Modules) : Prop :=
  ∀ y : Y, ∃ (U : Y.Opens) (r : ℕ), y ∈ U ∧
    Nonempty (M.restrict U.ι ≅ SheafOfModules.free
      (R := U.toScheme.ringCatSheaf) (ULift.{u} (Fin r)))

/--
Stably deforming vector bundles, asked by user127776.
Source: https://mathoverflow.net/questions/357196

The first question asks for a single bundle on the product with two affine lines.
If two bundles on the product with one affine line have isomorphic restrictions
at both 0 and 1, the restrictions of the new bundle at 0 and 1 in the second
coordinate must be the two given bundles with the same summand K added.

The opening sentence, Let X be a smooth projective variety, is read with
variety meaning an integral scheme over the ground field. Smoothness is for
the structure map, and projectivity means a closed immersion over the field
into a finite-dimensional projective space. The parenthetical sentence
specifies that X is over a finite field, so k ranges over finite fields.
The affine lines in the products are over k, represented by the affine line
over X and then the affine line over that product. The displayed slices
at 0 and 1 are pullbacks along the sections with those constant coordinates.
The vector bundles in the question are finite locally free sheaves, and the
displayed direct sums are binary biproducts of sheaves of modules. In the
sentence defining the two restrictions of V, both direct sums are on
X times the first affine line, so K is a bundle on that product.

Not stated here: constancy on the two lines in the first coordinate is
the separate second question. The deformation of short exact sequences
in Edit 2 is a separate question.

Controls: over F₂, F₃ and F₅, enumerated points of the affine square and
checked that the two coordinate contractions evaluate to (t, 0) at s = 0
and (0, t) at s = 1. For trivial bundles of ranks 0, 1 and 2, compared fibre
cardinalities at each end with the product of the two summand cardinalities.
-/
theorem main :
    ∀ (k : Type u) [Field k] [Finite k] (X : Scheme.{u})
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [Smooth f]
    (projective : IsProjectiveOver f)
    (V₁ V₂ : (AffineLine X).Modules)
    (hV₁ : IsVectorBundle V₁) (hV₂ : IsVectorBundle V₂)
    (h₀ : Nonempty ((Scheme.Modules.pullback (endpoint X 0)).obj V₁ ≅
      (Scheme.Modules.pullback (endpoint X 0)).obj V₂))
    (h₁ : Nonempty ((Scheme.Modules.pullback (endpoint X 1)).obj V₁ ≅
      (Scheme.Modules.pullback (endpoint X 1)).obj V₂)),
    ∃ (K : (AffineLine X).Modules) (V : (AffineLine (AffineLine X)).Modules),
      IsVectorBundle K ∧ IsVectorBundle V ∧
      Nonempty ((Scheme.Modules.pullback (endpoint (AffineLine X) 0)).obj V ≅ V₁ ⊞ K) ∧
      Nonempty ((Scheme.Modules.pullback (endpoint (AffineLine X) 1)).obj V ≅ V₂ ⊞ K) := by
  sorry

end OMA.S_mo_357196
