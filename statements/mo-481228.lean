import Mathlib

/-!
Source: https://mathoverflow.net/questions/481228

In an exact ∞-category in the sense of Dyckerhoff–Kapranov, does a
pointwise cofibration between two spans with homotopy pushouts induce
a cofibration on their pushouts? A cube records the homotopy-coherent
map of spans and its extension to the two pushout cones. The hypothesis
tests the three span vertices. The conclusion tests the apex.

For a diagram indexed by the nerve of a category J, its cocone
simplicial set has n-simplices given by diagrams on the nerve of
J joined with [n] that extend the given diagram on J. The dual
construction gives the cone simplicial set. The comparison from
cocones under a candidate colimit cone to cocones under the original
diagram must be a trivial Kan fibration. The limit test is dual.
-/

namespace OMA.S_mo_481228

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

/-- Joins of the ordinary indexing categories for the two kinds of slices. -/
def Joined (right : Bool) (J A : Cat.{0,0}) : Cat.{0,0} :=
  match right with
  | true => Cat.of (Join J A)
  | false => Cat.of (Join A J)

def insert (right : Bool) (J A : Cat.{0,0}) : J ⥤ Joined right J A :=
  match right with
  | true => Join.inclLeft J A
  | false => Join.inclRight A J

def joinedMap (right : Bool) {J K A B : Cat.{0,0}} (i : J ⥤ K) (f : A ⥤ B) :
    Joined right J A ⥤ Joined right K B :=
  match right with
  | true => Join.mapPair i f
  | false => Join.mapPair f i

def insert_joinedMap (right : Bool) {J K A B : Cat.{0,0}} (i : J ⥤ K) (f : A ⥤ B) :
    insert right J A ⋙ joinedMap right i f = i ⋙ insert right K B := by
  cases right <;> rfl

def joinedMap_id (right : Bool) (J A : Cat.{0,0}) :
    joinedMap right (𝟭 J) (𝟭 A) = 𝟭 (Joined right J A) := by
  cases right <;> apply CategoryTheory.Functor.hext <;> try (intro x; cases x <;> rfl)
  all_goals
    intro x y f
    cases f using Join.homInduction <;> rfl

def joinedMap_comp (right : Bool) {J K L A B D : Cat.{0,0}}
    (i : J ⥤ K) (j : K ⥤ L) (f : A ⥤ B) (g : B ⥤ D) :
    joinedMap right (i ⋙ j) (f ⋙ g) = joinedMap right i f ⋙ joinedMap right j g := by
  cases right <;> apply CategoryTheory.Functor.hext <;> try (intro x; cases x <;> rfl)
  all_goals
    intro x y h
    cases h using Join.homInduction <;> rfl

abbrev Ord (n : SimplexCategoryᵒᵖ) : Cat.{0,0} := SimplexCategory.toCat.obj n.unop

def nerve_map_comp {A B C : Type} [SmallCategory A] [SmallCategory B] [SmallCategory C]
    (f : A ⥤ B) (g : B ⥤ C) : nerveMap (f ⋙ g) = nerveMap f ≫ nerveMap g := rfl

def slice (right : Bool) {J : Cat.{0,0}} {X : SSet.{0}} (d : nerve J ⟶ X) : SSet.{0} where
  obj n := { v : nerve (Joined right J (Ord n)) ⟶ X //
    nerveMap (insert right J (Ord n)) ≫ v = d }
  map {a b} f := ↾fun v => ⟨nerveMap (joinedMap right (𝟭 J)
    (SimplexCategory.toCat.map f.unop).toFunctor) ≫ v.val, by
      rw [← Category.assoc, ← nerve_map_comp, insert_joinedMap,
        Functor.id_comp, v.property]⟩
  map_id a := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change nerveMap (joinedMap right (𝟭 J)
      (SimplexCategory.toCat.map (𝟙 a.unop)).toFunctor) ≫ v.val = v.val
    rw [CategoryTheory.Functor.map_id]
    change nerveMap (joinedMap right (𝟭 J) (𝟭 (Ord a))) ≫ v.val = _
    rw [joinedMap_id]
    exact Category.id_comp _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change nerveMap (joinedMap right (𝟭 J)
      (SimplexCategory.toCat.map (g.unop ≫ f.unop)).toFunctor) ≫ v.val = _
    rw [CategoryTheory.Functor.map_comp]
    change nerveMap (joinedMap right (𝟭 J)
      ((SimplexCategory.toCat.map g.unop).toFunctor ⋙
        (SimplexCategory.toCat.map f.unop).toFunctor)) ≫ v.val = _
    nth_rw 1 [← CategoryTheory.Functor.id_comp (𝟭 J)]
    rw [joinedMap_comp right (𝟭 J) (𝟭 J), nerve_map_comp]
    exact (Category.assoc _ _ _)
    
def comparison (right : Bool) {J K : Cat.{0,0}} {X : SSet.{0}} (i : J ⥤ K)
    (d : nerve K ⟶ X) : slice right d ⟶ slice right (nerveMap i ≫ d) where
  app n := ↾fun v => ⟨nerveMap (joinedMap right i (𝟭 (Ord n))) ≫ v.val, by
    rw [← Category.assoc, ← nerve_map_comp, insert_joinedMap,
      nerve_map_comp, Category.assoc, v.property]⟩
  naturality a b f := by
    apply ConcreteCategory.hom_ext
    intro v
    apply Subtype.ext
    change _ ≫ _ ≫ v.val = _ ≫ _ ≫ v.val
    simp only [← Category.assoc, ← nerve_map_comp, ← joinedMap_comp,
      Functor.id_comp, Functor.comp_id]

/-- Universality of a cone or cocone by the slice criterion. -/
def Universal (right : Bool) {J K : Cat.{0,0}} {X : SSet.{0}} (i : J ⥤ K)
    (d : nerve K ⟶ X) : Prop :=
  ∀ {A B : SSet.{0}} (m : A ⟶ B) [Mono m], HasLiftingProperty m (comparison right i d)

abbrev Sq := Fin 2 × Fin 2
abbrev SpanPart := { q : Sq // q ≠ (1, 1) }
abbrev CospanPart := { q : Sq // q ≠ (0, 0) }

def sqHom {q r : Sq} (h : q ≤ r) : q ⟶ r :=
  (homOfLE h.1, homOfLE h.2)

def spanInclusion : SpanPart ⥤ Sq where
  obj q := q.val
  map f := sqHom (leOfHom f)

def cospanInclusion : CospanPart ⥤ Sq where
  obj q := q.val
  map f := sqHom (leOfHom f)

abbrev Square (X : SSet.{0}) := nerve Sq ⟶ X

def Push {X : SSet.{0}} (d : Square X) : Prop := Universal true (J := Cat.of SpanPart) (K := Cat.of Sq) spanInclusion d
def Pull {X : SSet.{0}} (d : Square X) : Prop := Universal false (J := Cat.of CospanPart) (K := Cat.of Sq) cospanInclusion d

abbrev Vertex (X : SSet.{0}) := X _⦋0⦌
abbrev EdgeClass (X : SSet.{0}) := X _⦋1⦌ → Prop

def vertex {J : Type} [SmallCategory J] {X : SSet.{0}} (d : nerve J ⟶ X) (j : J) :
    Vertex X := d.app _ (ComposableArrows.mk₀ j)

def edge {J : Type} [SmallCategory J] {X : SSet.{0}} (d : nerve J ⟶ X)
    {j k : J} (f : j ⟶ k) : X _⦋1⦌ :=
  d.app _ (ComposableArrows.mk₁ f)

abbrev top {X : SSet.{0}} (d : Square X) := edge d (sqHom (show (0, 0) ≤ (0, 1) from by decide))
abbrev left {X : SSet.{0}} (d : Square X) := edge d (sqHom (show (0, 0) ≤ (1, 0) from by decide))
abbrev bottom {X : SSet.{0}} (d : Square X) := edge d (sqHom (show (1, 0) ≤ (1, 1) from by decide))
abbrev right {X : SSet.{0}} (d : Square X) := edge d (sqHom (show (0, 1) ≤ (1, 1) from by decide))

def Closed {X : SSet.{0}} (M : EdgeClass X) : Prop :=
  (∀ {a b : Vertex X} (f : X.Edge a b), Nonempty (Edge.InvStruct f) → M f.edge) ∧
  (∀ {a b c : Vertex X} {f : X.Edge a b} {g : X.Edge b c} {h : X.Edge a c},
    Edge.CompStruct f g h → M f.edge → M g.edge → M h.edge)

def singleton {X : SSet.{0}} (z : Vertex X) : nerve (Discrete PUnit.{1}) ⟶ X :=
  SSet.const z

def emptyInclusion : Discrete PEmpty.{1} ⥤ Discrete PUnit.{1} where
  obj x := x.as.elim
  map {x} _ := x.as.elim
  map_id x := x.as.elim
  map_comp {x} _ _ := x.as.elim

def IsZero {X : SSet.{0}} (z : Vertex X) : Prop :=
  Universal true (J := Cat.of (Discrete PEmpty.{1})) (K := Cat.of (Discrete PUnit.{1}))
    emptyInclusion (singleton z) ∧
  Universal false (J := Cat.of (Discrete PEmpty.{1})) (K := Cat.of (Discrete PUnit.{1}))
    emptyInclusion (singleton z)

def spanStart : SpanPart := ⟨(0,0), by decide⟩
def spanRight : SpanPart := ⟨(0,1), by decide⟩
def spanLeft : SpanPart := ⟨(1,0), by decide⟩
def cospanRight : CospanPart := ⟨(0,1), by decide⟩
def cospanLeft : CospanPart := ⟨(1,0), by decide⟩
def cospanEnd : CospanPart := ⟨(1,1), by decide⟩

/-- Dyckerhoff–Kapranov, Higher Segal Spaces I, Definition 7.2.1.
The conditions are expressed by existence of universal squares with the required
edges. The same conditions hold for all choices of universal square, by
uniqueness up to equivalence and closure of the edge classes. It suffices to
test the exactness conditions at the chosen zero object. -/
def Exact {X : SSet.{0}} (M E : EdgeClass X) : Prop :=
  Closed M ∧ Closed E ∧ ∃ z : Vertex X, IsZero z ∧
  (∀ (s : nerve SpanPart ⟶ X),
    M (edge s (homOfLE (show spanStart ≤ spanRight from by decide))) →
    ∃ d : Square X, nerveMap spanInclusion ≫ d = s ∧ Push d ∧ M (bottom d) ∧
      (vertex s spanLeft = z → Pull d ∧ E (right d))) ∧
  (∀ (s : nerve CospanPart ⟶ X),
    E (edge s (homOfLE (show cospanRight ≤ cospanEnd from by decide))) →
    ∃ d : Square X, nerveMap cospanInclusion ≫ d = s ∧ Pull d ∧ E (left d) ∧
      (vertex s cospanLeft = z → Push d ∧ M (top d)))

def face (i : Fin 2) : Sq ⥤ (Sq × Fin 2) where
  obj q := (q, i)
  map f := (f, 𝟙 i)

def component {X : SSet.{0}} (t : nerve (Sq × Fin 2) ⟶ X) (q : Sq) : X _⦋1⦌ :=
  edge t (j := (q, 0)) (k := (q, 1)) (𝟙 q, homOfLE (by decide : (0 : Fin 2) ≤ 1))

theorem main :
    ∀ (X : SSet.{0}) [Quasicategory X] (M E : EdgeClass X), Exact M E →
      ∀ t : nerve (Sq × Fin 2) ⟶ X,
        Push (nerveMap (face 0) ≫ t) → Push (nerveMap (face 1) ≫ t) →
        (∀ q : SpanPart, M (component t q.val)) → M (component t (1, 1)) := by
  sorry

end OMA.S_mo_481228
