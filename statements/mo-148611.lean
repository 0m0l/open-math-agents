import Mathlib

/-!
# The determinant torsor of the classifying space of the general linear group

Source: https://mathoverflow.net/questions/148611/classifying-spaces-of-algebraic-groups

For every field and every positive rank, the inclusion of the special linear group induces
a multiplicative-group torsor from its classifying space to the classifying space of the
general linear group in the affine-line homotopy category.

We use a simplicial representative on affine test schemes, with the functors written in the
covariant ring direction. The total space is the nerve of the action groupoid of invertible
matrices acting on units by the determinant. Its projection forgets the unit. We state that
the inclusion factors through this projection by a pointwise equivalence of groupoids,
and that the projection is a simplicial torsor. In simplicial degree n a lift is uniquely
specified by the base simplex and its initial unit. Multiplication by units translates
the lift, with the same matrix labels on every edge. The maps commute with change of test
ring. These formulas apply to all commutative rings, in particular on the smooth affine
site over any field. The pointwise equivalence of nerves is inverted in the
affine-line homotopy category. The localized comparison below is stated for any
localization that inverts these pointwise equivalences, after restriction to affine tests.
-/

namespace OMA.S_mo_148611

open CategoryTheory

universe u v w

/-- The determinant action groupoid, also used for a general homomorphism of groups. -/
structure Transport {G Q : Type u} [Group G] [CommGroup Q] (d : G →* Q) where
  unit : Q

namespace Transport

variable {G Q : Type u} [Group G] [CommGroup Q] {d : G →* Q}

/-- An arrow from x to y is a matrix whose determinant sends x to y. -/
def Arrow (x y : Transport d) := { g : G // d g * x.unit = y.unit }

instance : Category (Transport d) where
  Hom := Arrow
  id x := ⟨1, by simp⟩
  comp f g := ⟨g.val * f.val, by rw [map_mul, mul_assoc, f.property, g.property]⟩
  id_comp _ := Subtype.ext (mul_one _)
  comp_id _ := Subtype.ext (one_mul _)
  assoc _ _ _ := Subtype.ext (mul_assoc _ _ _).symm

instance : Groupoid (Transport d) where
  inv f := ⟨f.val⁻¹, by
    simpa only [map_inv, inv_mul_cancel_left] using
      congrArg (fun t => (d f.val)⁻¹ * t) f.property.symm⟩
  inv_comp f := Subtype.ext (mul_inv_cancel _)
  comp_inv f := Subtype.ext (inv_mul_cancel _)

/-- Forget the initial unit and retain the matrix label. -/
def project (d : G →* Q) : Transport d ⥤ SingleObj G where
  obj _ := SingleObj.star G
  map f := f.val
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Multiply the units at all vertices by the same unit. -/
def translate (t : Q) : Transport d ⥤ Transport d where
  obj x := ⟨x.unit * t⟩
  map f := ⟨f.val, by rw [← mul_assoc, f.property]⟩
  map_id _ := rfl
  map_comp _ _ := rfl

variable {G' Q' : Type u} [Group G'] [CommGroup Q'] {d' : G' →* Q'}

/-- The functor induced by a square of group homomorphisms. -/
def change (a : G →* G') (b : Q →* Q') (h : ∀ g, d' (a g) = b (d g)) :
    Transport d ⥤ Transport d' where
  obj x := ⟨b x.unit⟩
  map f := ⟨a f.val, by rw [h, ← map_mul, f.property]⟩
  map_id _ := Subtype.ext (map_one a)
  map_comp _ _ := Subtype.ext (map_mul a _ _)

end Transport

open Matrix

abbrev det (R : Type u) [CommRing R] (r : ℕ) :
    GeneralLinearGroup (Fin (r + 1)) R →* Rˣ := GeneralLinearGroup.det

/-- View a determinant-one matrix as an arrow at the unit vertex. -/
def includeSL (R : Type u) [CommRing R] (r : ℕ) :
    SingleObj (SpecialLinearGroup (Fin (r + 1)) R) ⥤ Transport (det R r) where
  obj _ := ⟨1⟩
  map f := ⟨SpecialLinearGroup.toGL f, by simp⟩
  map_id _ := Subtype.ext (map_one SpecialLinearGroup.toGL)
  map_comp _ _ := Subtype.ext (map_mul SpecialLinearGroup.toGL _ _)

/-- The change-of-ring functor on determinant action groupoids. -/
def changeRing (r : ℕ) {R S : CommRingCat.{0}} (f : R ⟶ S) :
    Transport (det R r) ⥤ Transport (det S r) :=
  Transport.change (GeneralLinearGroup.map f.hom) (Units.map f.hom.toMonoidHom)
    (GeneralLinearGroup.map_det f.hom)

/-- The groupoids whose nerves model BSL. -/
def affineSL (r : ℕ) : CommRingCat.{0} ⥤ Cat.{0, 0} where
  obj R := Cat.of (SingleObj (SpecialLinearGroup (Fin (r + 1)) R))
  map f := (SpecialLinearGroup.map f.hom).toFunctor.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The groupoids whose nerves model BGL. -/
def affineGL (r : ℕ) : CommRingCat.{0} ⥤ Cat.{0, 0} where
  obj R := Cat.of (SingleObj (GeneralLinearGroup (Fin (r + 1)) R))
  map f := (GeneralLinearGroup.map f.hom).toFunctor.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The groupoids whose nerves give the strict torsor model. -/
def affineTotal (r : ℕ) : CommRingCat.{0} ⥤ Cat.{0, 0} where
  obj R := Cat.of (Transport (det R r))
  map f := (changeRing r f).toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The map of models induced by SL being the stabilizer of the unit vertex. -/
def affineCompare (r : ℕ) : affineSL r ⟶ affineTotal r where
  app R := (includeSL R r).toCatHom
  naturality R S f := by
    apply Cat.ext
    change (SpecialLinearGroup.map f.hom).toFunctor ⋙ includeSL S r =
      includeSL R r ⋙ changeRing r f
    have ho (x : SingleObj (SpecialLinearGroup (Fin (r + 1)) R)) :
        ((SpecialLinearGroup.map f.hom).toFunctor ⋙ includeSL S r).obj x =
          (includeSL R r ⋙ changeRing r f).obj x :=
      congrArg Transport.mk (map_one (Units.map f.hom.toMonoidHom)).symm
    refine CategoryTheory.Functor.ext ho (fun x y g => ?_)
    apply Subtype.ext
    have h {x y : Transport (OMA.S_mo_148611.det S r)} (e : x = y) :
        (eqToHom e : x ⟶ y).val = 1 := by
      subst y
      rfl
    change SpecialLinearGroup.toGL (SpecialLinearGroup.map f.hom g) =
      ((eqToHom (ho y).symm).val *
        GeneralLinearGroup.map f.hom (SpecialLinearGroup.toGL g)) * (eqToHom (ho x)).val
    rw [h (ho y).symm, h (ho x), one_mul, mul_one]
    apply Units.ext
    rfl

/-- The torsor projection. -/
def affineProject (r : ℕ) : affineTotal r ⟶ affineGL r where
  app R := (Transport.project (det R r)).toCatHom
  naturality _ _ _ := rfl

/-- The classifying-space map of the actual group inclusion. -/
def affineInclusion (r : ℕ) : affineSL r ⟶ affineGL r where
  app R := (SpecialLinearGroup.toGL :
    SpecialLinearGroup (Fin (r + 1)) R →* GeneralLinearGroup (Fin (r + 1)) R).toFunctor.toCatHom
  naturality R S f := by
    apply Cat.ext
    change (SpecialLinearGroup.map f.hom).toFunctor ⋙ SpecialLinearGroup.toGL.toFunctor =
      SpecialLinearGroup.toGL.toFunctor ⋙ (GeneralLinearGroup.map f.hom).toFunctor
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun _ _ g => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    apply Units.ext
    rfl

/-- Take the nerve on a test category with a functor to its coordinate rings. -/
def testNerve {C : Type} [SmallCategory C] (A : C ⥤ CommRingCat.{0}) :
    (CommRingCat.{0} ⥤ Cat.{0, 0}) ⥤ (C ⥤ SSet.{0}) where
  obj F := A ⋙ F ⋙ nerveFunctor
  map α := CategoryTheory.Functor.whiskerLeft A (CategoryTheory.Functor.whiskerRight α nerveFunctor)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Any localization that inverts the nerves of pointwise equivalences carries the
factorization to an isomorphism over the localized classifying space of GL. -/
def LocalizedTorsorComparison (r : ℕ) : Prop :=
  ∀ (C : Type) [SmallCategory C] (A : C ⥤ CommRingCat.{0})
    (D : Type v) [Category.{w} D] (L : (C ⥤ SSet.{0}) ⥤ D),
    (∀ {X Y : CommRingCat.{0} ⥤ Cat.{0, 0}} (α : X ⟶ Y),
      (∀ c : C, (α.app (A.obj c)).toFunctor.IsEquivalence) →
        IsIso (L.map ((testNerve A).map α))) →
    ∃ e : L.obj ((testNerve A).obj (affineSL r)) ≅
          L.obj ((testNerve A).obj (affineTotal r)),
      e.hom ≫ L.map ((testNerve A).map (affineProject r)) =
        L.map ((testNerve A).map (affineInclusion r))

theorem main :
    (∀ (R : Type u) [CommRing R] (r : ℕ),
      (includeSL R r).IsEquivalence ∧
      includeSL R r ⋙ Transport.project (det R r) =
        (SpecialLinearGroup.toGL :
          SpecialLinearGroup (Fin (r + 1)) R →*
            GeneralLinearGroup (Fin (r + 1)) R).toFunctor ∧
      (∀ n : ℕ, Function.Bijective
        (fun s : ComposableArrows (Transport (det R r)) n =>
          ((s.obj 0).unit, s ⋙ Transport.project (det R r)))) ∧
      Transport.translate (d := det R r) 1 = 𝟭 _ ∧
      (∀ a b : Rˣ, Transport.translate (d := det R r) a ⋙ Transport.translate b =
        Transport.translate (a * b)) ∧
      (∀ a : Rˣ, Transport.translate a ⋙ Transport.project (det R r) =
        Transport.project (det R r))) ∧
    (∀ r : ℕ,
      (∀ (R S : CommRingCat.{0}) (f : R ⟶ S) (a : Rˣ),
        Transport.translate a ⋙ changeRing r f =
          changeRing r f ⋙ Transport.translate (Units.map f.hom.toMonoidHom a)) ∧
      LocalizedTorsorComparison.{v, w} r) := by
  sorry

end OMA.S_mo_148611
