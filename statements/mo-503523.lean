import Mathlib

namespace OMA.S_mo_503523

open CategoryTheory AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

noncomputable abbrev complexSpectrum : Scheme.{u} :=
  Spec (CommRingCat.of (ULift.{u} ℂ))

def ComplexPoints {X : Scheme.{u}} (s : X ⟶ complexSpectrum) :=
  {p : complexSpectrum ⟶ X // p ≫ s = 𝟙 complexSpectrum}

def AffineComplexPoints {X : Scheme.{u}} (s : X ⟶ complexSpectrum)
    {U : X.Opens} (hU : IsAffineOpen U) :=
  {p : Γ(X, U) →+* ℂ //
    Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp p)) ≫
      hU.fromSpec ≫ s = 𝟙 complexSpectrum}

noncomputable def affineChart {X : Scheme.{u}} {s : X ⟶ complexSpectrum}
    {U : X.Opens} {hU : IsAffineOpen U} (p : AffineComplexPoints s hU) :
    ComplexPoints s :=
  ⟨Spec.map (CommRingCat.ofHom (ULift.ringEquiv.symm.toRingHom.comp p.1)) ≫
    hU.fromSpec, by simpa only [Category.assoc] using p.2⟩

noncomputable instance {X : Scheme.{u}} {s : X ⟶ complexSpectrum}
    {U : X.Opens} {hU : IsAffineOpen U} : TopologicalSpace (AffineComplexPoints s hU) :=
  TopologicalSpace.induced (fun p (a : Γ(X, U)) ↦ p.1 a) inferInstance

noncomputable instance {X : Scheme.{u}} {s : X ⟶ complexSpectrum} : TopologicalSpace (ComplexPoints s) :=
  ⨆ (U : X.Opens) (hU : IsAffineOpen U),
    TopologicalSpace.coinduced (affineChart (s := s) (hU := hU)) inferInstance

noncomputable def analytificationMap {X Y : Scheme.{u}} {sX : X ⟶ complexSpectrum}
    {sY : Y ⟶ complexSpectrum} (f : X ⟶ Y) (overBase : f ≫ sY = sX)
    (p : ComplexPoints sX) : ComplexPoints sY :=
  ⟨p.1 ≫ f, by rw [Category.assoc, overBase, p.2]⟩

def TopologicallyUniversallyClosed {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] (f : A → B) : Prop :=
  ∀ (Z : Type u) [TopologicalSpace Z] (g : Z → B), Continuous g →
    IsClosedMap (fun p : {p : Z × A // g p.1 = f p.2} ↦ p.1.1)

/--
Elías Guisado Villalgordo, https://mathoverflow.net/questions/503523.

For a finite type morphism between schemes locally of finite type over ℂ, is
universal closedness of the scheme morphism equivalent to universal closedness
of its analytification?

The opening sentence gives the locally finite type structure maps to Spec ℂ
and the requirement that the morphism commute with them. The first displayed
question gives the finite type condition on the morphism, expressed as locally
of finite type and quasi-compact. The opening reference to SGA 1, 1.2 gives the
analytification. The underlying space is the space of ℂ-points with the
topology glued from the affine opens, including for nonseparated schemes. On
each affine open, pointwise convergence on its coordinate ring agrees with the
Euclidean subspace topology in a finite set of algebra generators. The analytic
map acts by postcomposition. The lifted ring in complexSpectrum places ℂ in the
universe of the schemes.

The displayed question cites Stacks 01KB for scheme universal closedness and
005O for topological universal closedness. The latter tests all continuous base
changes, with the fiber product carrying the subspace topology from the product.
Testing spaces in the same universe suffices by the ultrafilter characterization
of universal closedness for continuous maps.

Not stated here: the optional removal of the finite type condition in the
follow-up question. This states the explicit finite type equivalence.

Controls: the analytic space of Spec ℂ is a singleton, and the identity map
is universally closed on both sides. On the affine line, evaluation at the
polynomial variable gives the usual topology of ℂ. For the affine-line projection
to a point, base change by the affine line sends the closed hyperbola xy = 1
onto the punctured line on both sides. Exact rational samples at (1/n, n) for
n = 1, 2, 10, 100, 1000 checked the projection toward the missing value 0.
-/
theorem main :
    ∀ {X Y : Scheme.{u}} (sX : X ⟶ complexSpectrum) (sY : Y ⟶ complexSpectrum)
      [LocallyOfFiniteType sX] [LocallyOfFiniteType sY]
      (f : X ⟶ Y) (overBase : f ≫ sY = sX) [LocallyOfFiniteType f] [QuasiCompact f],
      UniversallyClosed f ↔ TopologicallyUniversallyClosed (analytificationMap f overBase) := by
  sorry

end OMA.S_mo_503523
