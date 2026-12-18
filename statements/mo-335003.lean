import Mathlib

/-!
# Rational curves on ruled surfaces

Source: https://mathoverflow.net/questions/335003 (Dimitri Koshelev, 28 June 2019)
Credit: @sobrien032

Question (MathOverflow 335003). "Let $S$ be a ruled surface (over an algebraically closed field)
with an $\mathbb{P}^1$-bundle $\pi\!: S \to E$ onto an elliptic curve $E$. What is the
classification of (possibly singular) irreducible rational curves on $S$? Are they only fibres
of $\pi$?"

`main` states the affirmative classification in both directions. See the comments by Ben
McKay and Angelo on the source question.

Conventions:
* All schemes and morphisms are over the arbitrary algebraically closed field `k`, in any
  characteristic. `FieldSpec k` is its spectrum. The structural morphism of the smooth proper
  integral surface `S` is `π ≫ p`.
* `IsEllipticCurve` uses the one-dimensional abelian variety definition. It is a smooth proper
  integral curve with a commutative group scheme structure over `k`.
* `functionFieldBase` is the map from `k` to the function field induced by the structural
  morphism. `IsRationalCurve` says that an integral curve has function field isomorphic to
  `RatFunc k` over `k`. The curve can be singular.
* `IsProjectiveLine` uses the characterization of the projective line as the smooth proper
  model of the rational function field in one variable. `IsProjectiveLineBundle` expresses
  Zariski local triviality with this model. The pullback square says that the restriction
  over `U` is the product of `U` and the line over `k`.
* `IsRationalSubcurve` represents a closed integral subcurve by the image of its closed
  immersion. `IsClosedFibre` means the pullback over a `k`-point of `E`. These points
  are exactly the closed points since `k` is algebraically closed. Equality of the images
  gives equality of the curves, since a closed subset has a unique reduced closed
  subscheme structure and the fibres are reduced.
* Both questions are expressed by the same equivalence. No part of the question is omitted.
-/

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

universe u

namespace OMA.S_mo_335003

variable {k : Type u} [Field k]

noncomputable abbrev FieldSpec (k : Type u) [Field k] := Spec (CommRingCat.of k)

noncomputable def functionFieldBase {X : Scheme.{u}} [IsIntegral X]
    (p : X ⟶ FieldSpec k) : k →+* X.functionField :=
  (Spec.preimage (X.fromSpecStalk (genericPoint X) ≫ p)).hom

def IsRationalCurve {X : Scheme.{u}} (p : X ⟶ FieldSpec k) : Prop :=
  ∃ h : IsIntegral X,
    letI := h
    topologicalKrullDim X = 1 ∧ ∃ e : X.functionField ≃+* RatFunc k,
      ∀ c : k, e (functionFieldBase p c) = algebraMap k (RatFunc k) c

open MonObj in
def IsEllipticCurve {E : Scheme.{u}} (p : E ⟶ FieldSpec k) : Prop :=
  IsIntegral E ∧ topologicalKrullDim E = 1 ∧ Smooth p ∧ IsProper p ∧
    ∃ group : GrpObj (Over.mk p),
      letI := group
      IsCommMonObj (Over.mk p)

def IsProjectiveLine {P : Scheme.{u}} (p : P ⟶ FieldSpec k) : Prop :=
  IsRationalCurve p ∧ Smooth p ∧ IsProper p

def IsProjectiveLineBundle {S E P : Scheme.{u}} (π : S ⟶ E)
    (base : E ⟶ FieldSpec k) (line : P ⟶ FieldSpec k) : Prop :=
  ∀ x : E, ∃ U : E.Opens, x ∈ U ∧
    ∃ φ : (π ⁻¹ᵁ U).toScheme ⟶ P, IsPullback (π ∣_ U) φ (U.ι ≫ base) line

def IsRationalSubcurve {S : Scheme.{u}} (p : S ⟶ FieldSpec k) (Z : Set S) : Prop :=
  ∃ (C : Scheme.{u}) (i : C ⟶ S),
    IsClosedImmersion i ∧ IsRationalCurve (i ≫ p) ∧ Set.range i = Z

def IsClosedFibre {S E : Scheme.{u}} (π : S ⟶ E) (p : E ⟶ FieldSpec k) (Z : Set S) : Prop :=
  ∃ y : FieldSpec k ⟶ E, y ≫ p = 𝟙 _ ∧ Set.range (pullback.fst π y) = Z

/-- The closed integral rational curves on the ruled surface are exactly the closed fibres. -/
theorem main : ∀ (k : Type u) [Field k] [IsAlgClosed k]
    (S E P : Scheme.{u}) (π : S ⟶ E) (p : E ⟶ FieldSpec k) (q : P ⟶ FieldSpec k),
    IsIntegral S → topologicalKrullDim S = 2 → Smooth (π ≫ p) → IsProper (π ≫ p) →
    IsEllipticCurve p → IsProjectiveLine q → IsProjectiveLineBundle π p q →
    ∀ Z : Set S, IsRationalSubcurve (π ≫ p) Z ↔ IsClosedFibre π p Z := by
  sorry

end OMA.S_mo_335003
