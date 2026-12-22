import Mathlib

/-!
# Non-uniruled connected smooth fibers implies flat

Source: https://mathoverflow.net/questions/370312
Credit: @chenyangsu

Let `f : X ⟶ Y` be a surjective morphism of connected smooth projective varieties over an
algebraically closed field `k`. Assume that every fiber of `f` is connected, smooth, and not
uniruled. Does it follow that `f` is flat?

Formalization notes:
- Projective `n`-space over a commutative ring `R` is constructed natively as
  `Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)` with its canonical structure morphism
  to `Spec R`.
- A scheme `X` over `Spec R` is projective over `R` if it admits a closed immersion into
  `projectiveSpace R n` over `Spec R` for some `n : ℕ`.
- Over an algebraically closed field `k`, a connected smooth projective `k`-scheme is automatically
  nonempty, reduced, and irreducible, hence a connected smooth projective variety over `k`.
- A finite-type scheme `Z` over a field `K` is uniruled if there exists an integral scheme `W` of
  finite type over `K` with `dim W = d` and `dim Z = d + 1` (using `topologicalKrullDim`) together
  with a dominant `K`-rational map `W ×_K ℙ¹_K ⤏ Z` (using Mathlib's `Scheme.RationalMap` and
  `RationalMap.IsDominant`).
- For a surjective morphism `f : X ⟶ Y` of connected smooth projective varieties over an
  algebraically closed field `k`, requiring all scheme-theoretic fibers `f.fiber y` to be
  connected, smooth over `κ(y)`, and non-uniruled is equivalent to requiring the same for all
  closed-point fibers (by generic flatness, openness of the smooth locus, upper semicontinuity
  of `h⁰`, and spreading out).
- The base field `k` and schemes live in `Type` (`Scheme.{0}`), which is equivalent to any universe
  since finite-type morphisms over an algebraically closed field descend to the algebraic closure of
  a finitely generated subfield.
-/

namespace OMA.S_mo_370312

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

/-- Projective `n`-space over a commutative ring `R`, defined as `Proj R[x₀, ..., xₙ]`. -/
noncomputable def projectiveSpace (R : CommRingCat.{u}) (n : ℕ) : Scheme.{u} :=
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    MvPolynomial.gradedAlgebra
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)

/-- The canonical structure morphism `ℙⁿ_R ⟶ Spec R`. -/
noncomputable def projectiveSpaceToSpec (R : CommRingCat.{u}) (n : ℕ) :
    projectiveSpace R n ⟶ Spec R :=
  letI : GradedRing (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) :=
    MvPolynomial.gradedAlgebra
  let toDegZero : R →+* MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R 0 :=
    { toFun := fun c => ⟨MvPolynomial.C c, MvPolynomial.isHomogeneous_C _ c⟩
      map_one' := Subtype.ext (map_one MvPolynomial.C)
      map_mul' := fun a b => Subtype.ext (map_mul MvPolynomial.C a b)
      map_zero' := Subtype.ext (map_zero MvPolynomial.C)
      map_add' := fun a b => Subtype.ext (map_add MvPolynomial.C a b) }
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) ≫
    Spec.map (CommRingCat.ofHom toDegZero)

/-- A morphism `p : X ⟶ Spec R` is projective if it factors as a closed immersion into
`projectiveSpace R n` for some `n : ℕ` followed by `projectiveSpaceToSpec R n`. -/
def IsProjectiveOver {X : Scheme.{u}} (R : CommRingCat.{u}) (p : X ⟶ Spec R) : Prop :=
  ∃ (n : ℕ) (i : X ⟶ projectiveSpace R n),
    IsClosedImmersion i ∧ i ≫ projectiveSpaceToSpec R n = p

/-- A scheme `Z` over `Spec K` (for a field `K`) is uniruled if there exists an integral scheme `W`
of finite type over `Spec K` of dimension `d`, with `dim Z = d + 1`, and a dominant `K`-rational map
`W ×_K ℙ¹_K ⤏ Z`. -/
def IsUniruled {K : CommRingCat.{u}} [Field K] {Z : Scheme.{u}} (pZ : Z ⟶ Spec K) : Prop :=
  ∃ (W : Scheme.{u}) (pW : W ⟶ Spec K) (d : ℕ),
    IsIntegral W ∧ LocallyOfFiniteType pW ∧ QuasiCompact pW ∧
    topologicalKrullDim W = (d : WithBot ℕ∞) ∧
    topologicalKrullDim Z = ((d + 1 : ℕ) : WithBot ℕ∞) ∧
    ∃ (φ : pullback pW (projectiveSpaceToSpec K 1) ⤏ Z),
      φ.IsDominant ∧
      φ.compHom pZ = (pullback.fst pW (projectiveSpaceToSpec K 1) ≫ pW).toRationalMap

/-- If `f : X ⟶ Y` is a surjective morphism of connected smooth projective varieties over an
algebraically closed field `k` whose fibers are all connected, smooth, and non-uniruled, then `f`
is flat. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k]
      (X Y : Scheme.{0})
      (pX : X ⟶ Spec (CommRingCat.of k))
      (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y),
      f ≫ pY = pX →
      ConnectedSpace X → ConnectedSpace Y →
      Smooth pX → Smooth pY →
      IsProjectiveOver (CommRingCat.of k) pX →
      IsProjectiveOver (CommRingCat.of k) pY →
      AlgebraicGeometry.Surjective f →
      (∀ y : Y, ConnectedSpace (f.fiber y)) →
      (∀ y : Y, Smooth (f.fiberToSpecResidueField y)) →
      (∀ y : Y, ¬ IsUniruled (f.fiberToSpecResidueField y)) →
      Flat f := by
  sorry

end OMA.S_mo_370312
