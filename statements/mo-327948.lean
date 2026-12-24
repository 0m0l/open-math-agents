import Mathlib

/-!
# Does etale homotopy type see the existence of rational points?

Source: https://mathoverflow.net/questions/327948
Credit: @qadmium
Conventions: absolute étale homotopy type in Ho(pro-sSet), as in Schmidt–Stix,
arXiv:1504.01068, p. 1. Use Friedlander's rigid hypercovers (Isaksen, arXiv:math/0106158,
§§3, 5, 6). Boundary maps over geometric points are points of the matching schemes.
Represent pro-objects by their filtered colimits of corepresentables. Weak steps use
Isaksen, arXiv:math/0106152, Theorem 7.3(d), with a cofinal shift of the connectivity bound.
-/

namespace OMA.S_mo_327948

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicTopology Topology
open scoped Simplicial

noncomputable section

def components : Scheme.{0} ⥤ Type where
  obj X := _root_.ConnectedComponents X
  map f := ↾(f.continuous.connectedComponentsMap)
  map_id X := by
    ext a
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe a
    rfl
  map_comp f g := by
    ext a
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe a
    rfl

variable {X : Scheme.{0}}

abbrev geo (x : X) : Over X :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (algebraMap (X.residueField x) (AlgebraicClosure (X.residueField x)))) ≫
      X.fromSpecResidueField x)

abbrev fiber (U : SimplicialObject (Over X)) (x : X) : SSet :=
  U ⋙ coyoneda.obj (Opposite.op (geo x))

abbrev lifts (U : SimplicialObject (Over X)) (n : ℕ) :=
  Σ x : X, geo x ⟶ U.obj (Opposite.op ⦋n⦌)

def part {U : SimplicialObject (Over X)} {n : ℕ} (p : lifts U n) :
    _root_.ConnectedComponents (U.obj (Opposite.op ⦋n⦌)).left :=
  _root_.ConnectedComponents.mk (p.2.left (IsLocalRing.closedPoint
    (AlgebraicClosure (X.residueField p.1))))

structure Rigid (X : Scheme.{0}) where
  U : SimplicialObject (Over X)
  separated : ∀ i, IsSeparated (U.obj i).hom
  etale : ∀ i, Etale (U.obj i).hom
  marks : ∀ n : ℕ, Set (lifts U n)
  boundary : ∀ (n : ℕ) (x : X) (b : (SSet.boundary n).toSSet ⟶ fiber U x),
    ∃! s : (fiber U x).obj (Opposite.op ⦋n⦌),
      (⟨x, s⟩ : lifts U n) ∈ marks n ∧
        (SSet.boundary n).ι ≫ SSet.yonedaEquiv.symm s = b
  indexing : ∀ n, Function.Bijective fun p : marks n => part p.val

instance : Category (Rigid X) where
  Hom A B := {f : A.U ⟶ B.U // ∀ (n : ℕ) (p : lifts A.U n),
    p ∈ A.marks n → (⟨p.1, p.2 ≫ f.app (Opposite.op ⦋n⦌)⟩ : lifts B.U n) ∈ B.marks n}
  id A := ⟨𝟙 A.U, by rintro n ⟨x, s⟩ h; simpa using h⟩
  comp f g := ⟨f.val ≫ g.val, by
    rintro n ⟨x, s⟩ h
    simpa only [NatTrans.comp_app, Category.assoc] using g.property n _ (f.property n _ h)⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

def rigidDiagram (X : Scheme.{0}) : Rigid X ⥤ SSet.{0} :=
  let U : Rigid X ⥤ SimplicialObject (Over X) :=
    { obj := Rigid.U
      map := fun f => f.val
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  U ⋙ (Functor.whiskeringRight _ _ _).obj (Over.forget X ⋙ components)

def postLoop {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) (p : GenLoop (Fin n) X x) :
    GenLoop (Fin n) Y (f x) :=
  ⟨f.comp p.val, fun t ht => congrArg f (p.property t ht)⟩

def induced {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (x : X) (n : ℕ) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map (postLoop f x n) fun a b h =>
    ContinuousMap.HomotopicRel.comp_continuousMap
      (show a.val.HomotopicRel b.val (Cube.boundary (Fin n)) from h) f

abbrev TestFunctor := SSet.{0} ⥤ Type 1

def pro.{v} {J : Type 1} [Category.{v} J] (D : J ⥤ SSet.{0}) :
    SSet.{0} ⥤ Type (max 1 v) :=
  colimit (D.op ⋙ coyoneda ⋙ (Functor.whiskeringRight _ _ _).obj uliftFunctor.{max 1 v, 0})

def highlyConnected {A B : SSet.{0}} (g : A ⟶ B) (n : ℕ) : Prop :=
  let f := (SSet.toTop.map g).hom
  (∀ y, ∃ x, Joined (f x) y) ∧
    ∀ x, ∀ k ≤ n, Function.Bijective (induced f x k)

def weakStep (F G : TestFunctor) : Prop :=
  ∃ (I : Type 1) (_ : PartialOrder I) (_ : Nonempty I) (_ : IsDirectedOrder I)
      (_ : NoMaxOrder I) (r : I → ℕ) (D E : Iᵒᵖ ⥤ SSet.{0}) (g : D ⟶ E),
    (∀ i : I, (Set.Iic i).Finite) ∧ StrictMono r ∧
      Nonempty (pro D ≅ F) ∧ Nonempty (pro E ≅ G) ∧
        ∀ i, highlyConnected (g.app (Opposite.op i)) (r i)

abbrev Base := Spec (CommRingCat.of ℚ)

def projectiveSpace (n : ℕ) : Over Base :=
  let A := MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℚ
  letI : GradedAlgebra A := MvPolynomial.gradedAlgebra
  Over.mk (Proj.toSpecZero A ≫ Spec.map (CommRingCat.ofHom (algebraMap ℚ ↥(A 0))))

def SmoothProjective (T : Over Base) : Prop :=
  Smooth T.hom ∧ ∃ (n : ℕ) (i : T ⟶ projectiveSpace n), IsClosedImmersion i.left

def RationalPoint (T : Over Base) : Prop :=
  ∃ s : Base ⟶ T.left, s ≫ T.hom = 𝟙 Base

def etaleType (T : Over Base) := pro (rigidDiagram T.left)

theorem main :
    ∃ X Y : Over Base, SmoothProjective X ∧ SmoothProjective Y ∧
      Relation.EqvGen weakStep (etaleType X) (etaleType Y) ∧
      RationalPoint X ∧ ¬ RationalPoint Y := by
  sorry

end

end OMA.S_mo_327948
