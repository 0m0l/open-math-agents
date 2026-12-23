import Mathlib

/-!
# Faces of polyhedral cones and open immersions of affine toric schemes

Source: https://mathoverflow.net/questions/306280 (Fred Rohrer, 18 July 2018)
Credit: @sobrien032

> Conjecture: If the canonical morphism $h_{\tau,\sigma}(R)\colon
> X_\tau(R)\rightarrow X_\sigma(R)$ is an open immersion for some non-zero
> ring $R$, then $\tau$ is a face of $\sigma$.

`main` states the affirmative answer.

* A Z-structure is the integer span of a finite real basis of the ambient vector space.
  Its dual lattice consists of real linear forms with integer values on that Z-structure.
* Rational polyhedral cones use the finite homogeneous half-space description with normals
  in the dual lattice. This is equivalent to finite generation by lattice vectors by the
  rational polyhedral cone theorem. Pointedness means that the cone contains no nonzero
  linear subspace. Mathlib's `PointedCone` supplies the cone operations and contains zero.
  The explicit `Salient` condition gives the intended pointedness.
* The toric schemes are spectra of the additive monoid algebras on integral forms
  nonnegative on the cone. The morphism is induced by inclusion of those monoids.
  Rings are commutative and unital, as in the definition of a scheme.
  The open immersion property is applied to the underlying scheme morphism of the
  canonical morphism over the base, since it is a property of that underlying map.
* Mathlib's `PointedCone.IsFaceOf` expresses the usual cone face property. The established
  forward direction is background. The literature query asks for references and is
  omitted because it is bibliographic.
-/

namespace OMA.S_mo_306280

open AlgebraicGeometry

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A Z-structure on a finite-dimensional real vector space. -/
def IsIntegralStructure (N : Submodule ℤ V) : Prop :=
  ∃ (n : ℕ) (e : Module.Basis (Fin n) ℝ V), N = Submodule.span ℤ (Set.range e)

/-- The group of real linear forms taking integer values on the integral structure. -/
def dualLattice (N : Submodule ℤ V) : AddSubgroup (Module.Dual ℝ V) where
  carrier := {f | ∀ x ∈ N, ∃ k : ℤ, (k : ℝ) = f x}
  zero_mem' := by
    intro x hx
    exact ⟨0, by simp⟩
  add_mem' := by
    rintro f g hf hg x hx
    obtain ⟨a, ha⟩ := hf x hx
    obtain ⟨b, hb⟩ := hg x hx
    exact ⟨a + b, by simp [ha, hb]⟩
  neg_mem' := by
    rintro f hf x hx
    obtain ⟨a, ha⟩ := hf x hx
    exact ⟨-a, by simp [ha]⟩

/-- The rational homogeneous half-space description of a polyhedral cone. -/
def IsRationalPolyhedral (N : Submodule ℤ V) (C : PointedCone ℝ V) : Prop :=
  ∃ s : Finset (dualLattice N), ∀ x, x ∈ C ↔ ∀ m ∈ s, 0 ≤ m.val x

/-- The additive monoid of integral points of the dual cone. -/
def dualMonoid (N : Submodule ℤ V) (C : PointedCone ℝ V) :
    AddSubmonoid (dualLattice N) where
  carrier := {m | ∀ x ∈ C, 0 ≤ m.val x}
  zero_mem' := by
    intro x hx
    simp
  add_mem' := by
    intro m n hm hn x hx
    exact add_nonneg (hm x hx) (hn x hx)

/-- Inclusion of the integral dual monoids, in the opposite direction to cone inclusion. -/
def dualInclusion (N : Submodule ℤ V) {C D : PointedCone ℝ V} (h : D ≤ C) :
    dualMonoid N C →+ dualMonoid N D where
  toFun m := ⟨m.val, fun x hx ↦ m.property x (h hx)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The canonical morphism of affine toric schemes over the coefficient ring. -/
noncomputable def toricMap (R : Type*) [CommRing R] (N : Submodule ℤ V)
    {C D : PointedCone ℝ V} (h : D ≤ C) :
    Spec (CommRingCat.of (AddMonoidAlgebra R (dualMonoid N D))) ⟶
      Spec (CommRingCat.of (AddMonoidAlgebra R (dualMonoid N C))) :=
  Spec.map (CommRingCat.ofHom (AddMonoidAlgebra.mapDomainRingHom R (dualInclusion N h)))

/-- The open immersion for some nonzero base ring implies the face condition. -/
theorem main : ∀ (V : Type*) [AddCommGroup V] [Module ℝ V]
    (N : Submodule ℤ V), IsIntegralStructure N →
    ∀ (σ τ : PointedCone ℝ V), IsRationalPolyhedral N σ → IsRationalPolyhedral N τ →
    σ.toConvexCone.Salient → τ.toConvexCone.Salient → ∀ (h : τ ≤ σ),
    (∃ (R : Type*) (r : CommRing R), letI := r; Nontrivial R ∧ IsOpenImmersion (toricMap R N h)) →
    τ.IsFaceOf σ := by
  sorry

end OMA.S_mo_306280
