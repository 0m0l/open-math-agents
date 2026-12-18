import Mathlib

namespace OMA.S_mo_371296

open CategoryTheory Opposite AlgebraicGeometry

universe u

/- Credit: @evnsnclr -/

/-- The affine line over the ground field. -/
noncomputable abbrev Line (k : Type u) [Field k] : Scheme.{u} :=
  Spec (CommRingCat.of (Polynomial k))

/-- The closed point defined by evaluation of the affine coordinate at zero. -/
noncomputable def origin (k : Type u) [Field k] : Line k where
  asIdeal := RingHom.ker (Polynomial.evalRingHom (0 : k))
  isPrime := RingHom.ker_isPrime _

/-- The base ring action on sections over an open of the source. -/
noncomputable abbrev sectionAlgebra {X Y : Scheme.{u}} (p : X ⟶ Y) (U : X.Opens) :
    Algebra Γ(Y, ⊤) Γ(X, U) :=
  (p.appLE ⊤ U (by simp)).hom.toAlgebra

/-- The structure presheaf of the source with scalars from the affine base. -/
noncomputable def sectionModules {X Y : Scheme.{u}} (p : X ⟶ Y) :
    X.Opensᵒᵖ ⥤ ModuleCat.{u} Γ(Y, ⊤) where
  obj U := by
    letI := sectionAlgebra p U.unop
    exact ModuleCat.of Γ(Y, ⊤) Γ(X, U.unop)
  map {U V} f := by
    letI := sectionAlgebra p U.unop
    letI := sectionAlgebra p V.unop
    let res : Γ(X, U.unop) →ₐ[Γ(Y, ⊤)] Γ(X, V.unop) :=
      { (X.presheaf.map f).hom with
        commutes' := fun r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom
          (p.appLE_map (U := ⊤) (V := U.unop) (by simp) f)) r }
    exact ModuleCat.ofHom res.toLinearMap
  map_id U := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.map_id U)) x
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro x
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (X.presheaf.map_comp f g)) x

/-- Three terms of the Čech cochain complex computing cohomology in degree i. -/
noncomputable def cechAt {X Y : Scheme.{u}} (p : X ⟶ Y)
    {m : ℕ} (U : Fin m → X.Opens) (i : ℕ) :
    ShortComplex (ModuleCat.{u} Γ(Y, ⊤)) :=
  ((cechComplexFunctor U).obj (sectionModules p)).sc i

/-- The canonical map from extended cohomology to cohomology after extension of scalars. -/
noncomputable def cohomologyComparison {R S : Type u} [CommRing R] [CommRing S]
    (f : R →+* S) (C : ShortComplex (ModuleCat.{u} R)) :
    (ModuleCat.extendScalars f).obj C.homology ⟶
      (C.map (ModuleCat.extendScalars f)).homology := by
  let A := ModuleCat.extendRestrictScalarsAdj.{u,u,u} f
  let D := C.map (ModuleCat.extendScalars f)
  exact (A.homEquiv C.homology D.homology).symm
    (ShortComplex.homologyMap (C.mapNatTrans A.unit) ≫
      (D.mapHomologyIso (ModuleCat.restrictScalars f)).hom)

/--
Q1 of Leo Herr, https://mathoverflow.net/questions/371296.

For a flat, quasi-compact, separated morphism to the affine line, suppose the
degree-i higher direct image of the structure sheaf has zero stalk at every
point except possibly the origin. The canonical map from the stalk tensored
with the residue field to degree-i structure-sheaf cohomology of the fiber
is an isomorphism at every scheme point.

The opening sentence specifies the affine line and its origin. Here these are
the spectrum of a polynomial ring over an arbitrary field and the kernel of
evaluation at zero. The degree i is arbitrary as in Q1. The comment by Herr
asks in particular about degrees at least two.

The finite affine open cover is a choice of model for the groups and map in
Q1. Here the fiber carries its scheme-theoretic structure sheaf. Such covers exist by quasi-compactness over the affine line. Separatedness
over the affine base makes the finite intersections affine. The higher direct
image stalk is computed by localizing Čech cohomology over the affine base.
Tensoring that stalk with the residue field agrees with extending scalars
directly from the base ring to the residue field, using tensor symmetry. On the target side the
finite Čech cochain products extend to the corresponding products for the
pulled-back affine opens in the fiber. The comparison is induced by the
cochain maps sending sections to their scalar extensions.
[The Stacks Project, Cohomology and base change, I](https://stacks.math.columbia.edu/tag/02KE).

Not stated here: Q2 asks for vanishing of the higher direct image, and Q3
asks for base change along a different morphism in a proper factorization.
The title asks for the isomorphism in Q1.

Controls: The counterexample suggested in Piotr Achinger's comment
(https://mathoverflow.net/questions/371296#comment938880_371296) is
the coordinate projection from punctured affine three-space, in degree one.
The coordinate projection from punctured affine four-space gives the same
failure in degree two. For the standard principal-open covers, I computed
the ranks of the ordered Čech differentials over the fields of two and
three elements. Ambient cohomology was zero in the indicated degree for
all 27 and 81 exponent vectors, respectively, with entries in {-1, 0, 1}.
In each special fiber the multidegree with every exponent equal to -1
gave a one-dimensional cohomology group, represented by the reciprocal
of the product of the remaining coordinates.
-/
theorem main :
    ∀ (k : Type u) [Field k] (X : Scheme.{u}) (p : X ⟶ Line k)
      [Flat p] [QuasiCompact p] [IsSeparated p] (i : ℕ)
      (m : ℕ) (U : Fin m → X.Opens) (hU : ∀ j, IsAffineOpen (U j))
      (hcover : (⨆ j, U j) = ⊤),
      (∀ s : Line k, s ≠ origin k →
        Limits.IsZero ((ModuleCat.extendScalars
          ((Line k).presheaf.germ ⊤ s trivial).hom).obj (cechAt p U i).homology)) →
      ∀ s : Line k, IsIso (cohomologyComparison ((Line k).Γevaluation s).hom (cechAt p U i)) := by
  sorry

end OMA.S_mo_371296
