import Mathlib

/-!
# Does constructible and analytically open imply Zariski open

Source: https://mathoverflow.net/questions/249953 (Xi Lan, 15 September 2016)
Credit: @sobrien032

> Let $U$ be a constructible subset of a complex algebraic variety. Is the following statement true?
>
> If $U$ is open in the analytic topology, then $U$ is open in the Zariski topology on $X$.

`main` states the affirmative answer.

We use the convention that a complex algebraic variety is a reduced, separated scheme of finite
type over `Spec ℂ`. Finite type is expressed by local finite type and quasi-compactness of the
structure morphism. This convention allows reducible and singular varieties.

The ambient set is `X(ℂ)`. Its elements are morphisms `Spec ℂ ⟶ X` over `Spec ℂ` and its Zariski
topology is induced by the map to the underlying space of `X`. Over the algebraically closed
field `ℂ`, these morphisms correspond to the closed points of a variety. Mathlib's
`IsConstructible` in this Noetherian topology means a finite union of locally closed sets.

Analytic openness is tested on every affine open chart `Spec A ⟶ X` over `ℂ`. On the chart the
points are the complex algebra homomorphisms `A →ₐ[ℂ] ℂ`, with the topology of pointwise
evaluation in the usual topology of `ℂ`. For any finite set of algebra generators this is the
subspace topology from the corresponding complex affine space, since every other evaluation is
polynomial in those coordinates.

The implication is stated for every subset of complex points satisfying both hypotheses.
All mathematical content of the question is included.
-/

namespace OMA.S_mo_249953

open AlgebraicGeometry CategoryTheory

/-- Affine analytic topology, given by evaluation of regular functions. -/
noncomputable abbrev analyticAffine (A : Type*) [CommRing A] [Algebra ℂ A] :
    TopologicalSpace (A →ₐ[ℂ] ℂ) :=
  TopologicalSpace.induced (fun p : A →ₐ[ℂ] ℂ => (p : A → ℂ)) inferInstance

/-- Complex-valued points, viewed as sections over the complex base. -/
def ComplexPoints {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) :=
  {p : Spec (CommRingCat.of ℂ) ⟶ X // p ≫ f = 𝟙 _}

/-- The underlying point of a complex-valued point. -/
noncomputable def underlyingPoint {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of ℂ)}
    (p : ComplexPoints f) : X :=
  p.1 (IsLocalRing.closedPoint ℂ)

/-- The usual Zariski topology of the complex points. -/
noncomputable abbrev zariskiTopology {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ)) :
    TopologicalSpace (ComplexPoints f) :=
  TopologicalSpace.induced underlyingPoint inferInstance

/-- A point of an affine chart, composed with its map into the variety. -/
noncomputable def chartPoint {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    {A : Type} [CommRing A] [Algebra ℂ A] (j : Spec (CommRingCat.of A) ⟶ X)
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
    (q : A →ₐ[ℂ] ℂ) : ComplexPoints f :=
  ⟨Spec.map (CommRingCat.ofHom q.toRingHom) ≫ j, by
    rw [Category.assoc, hj, ← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext c
    simp⟩

/-- Analytic openness is tested in the Euclidean topology on affine open charts. -/
def IsAnalyticallyOpen {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℂ))
    (U : Set (ComplexPoints f)) : Prop :=
  ∀ (A : Type) [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    (j : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion j]
    (hj : j ≫ f = Spec.map (CommRingCat.ofHom (algebraMap ℂ A))),
    @IsOpen _ (analyticAffine A) (chartPoint f j hj ⁻¹' U)

/-- An analytically open constructible subset of a complex algebraic variety is Zariski open. -/
theorem main : ∀ (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of ℂ)),
    ∀ [IsReduced X] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
      (U : Set (ComplexPoints f)),
      @Topology.IsConstructible _ (zariskiTopology f) U →
      IsAnalyticallyOpen f U →
      @IsOpen _ (zariskiTopology f) U := by
  sorry

end OMA.S_mo_249953
