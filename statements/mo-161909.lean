import Mathlib

/-!
# Hammock localization and hom-wise nerves of maximal subgroupoids

Peter Arndt, https://mathoverflow.net/questions/161909
Credit: @evnsnclr

The question asks whether, for every category enriched in categories, the hammock
localization at the 1-cells invertible up to 2-isomorphism and the simplicial
category obtained by taking the nerve of each hom-category's core are connected
by a zigzag of Dwyer–Kan equivalences.

The opening sentence specifies enrichment in categories, so the input is a
strict 2-category, with small object and morphism types at an arbitrary
universe level. The description of W as morphisms having inverses up to
2-isomorphisms uses the ordinary category of objects and 1-cells for
localization. Its 1-cells are presented as functors from the chosen terminal
category into the hom-categories. The next paragraph specifies the core of the
entire hom-category and its ordinary nerve, with composition induced by the
enriched composition.

The question names the hammock localization. Its simplices are presented as
paths of natural-transformation columns between constant boundary diagrams,
modulo deleting identity columns and composing successive columns of the same
direction. This is the reduced-hammock presentation in Dwyer and Kan,
Calculating simplicial localizations, §2.1.
https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/dwyer-kan-2.pdf#page=3

The final question uses Dwyer–Kan equivalence of categories. Each leg of the
zigzag induces weak homotopy equivalences on mapping spaces and is essentially
surjective on the category of components. The definition of weak equivalence
uses simplicial connected components and the positive homotopy groups of
geometric realization.

Not stated here: the bracketed paragraph describes an unspecified particular
case with preorder hom-categories. The general comparison is the title question.

Control: for the involution example in comment 413395, the two 1-cells were
represented by bits. An exhaustive enumeration of 2341 unreduced two-row hammocks with
up to four horizontal columns checked that both boundary rows have the same
total parity. The nerve of the core has an edge joining the two 1-cells.
The asker acknowledged the examples in comments 413340 and 413399.
https://mathoverflow.net/questions/161909#comment413395_161909
-/

namespace OMA.S_mo_161909

open CategoryTheory MonoidalCategory Opposite Simplicial Limits

universe u

abbrev TwoCategory := EnrichedCat.{u, u + 1, u} (Cat.{u, u})
abbrev SimplicialCategory := EnrichedCat.{u, u + 1, u} (SSet.{u})

section
variable (C : TwoCategory.{u})

abbrev Underlying := ForgetEnrichment Cat C

abbrev underlyingCell {x y : Underlying C} (f : x ⟶ y) : x ⟶[Cat] y :=
  (ForgetEnrichment.homTo Cat f).toFunctor.obj ⟨⟨PUnit.unit⟩⟩

def EquivalenceCell {x y : Underlying C} (f : x ⟶ y) : Prop :=
  ∃ g : y ⟶ x,
    Nonempty (underlyingCell C (f ≫ g) ≅ underlyingCell C (𝟙 x)) ∧
    Nonempty (underlyingCell C (g ≫ f) ≅ underlyingCell C (𝟙 y))

def equivalenceCells : MorphismProperty (Underlying C) := fun _ _ f => EquivalenceCell C f

instance : (equivalenceCells C).IsMultiplicative where
  id_mem x := by
    exact ⟨𝟙 x, ⟨eqToIso (by rw [Category.id_comp])⟩,
      ⟨eqToIso (by rw [Category.id_comp])⟩⟩
  comp_mem {x y z} f g hf hg := by
    obtain ⟨f', ⟨hf₁⟩, ⟨hf₂⟩⟩ := hf
    obtain ⟨g', ⟨hg₁⟩, ⟨hg₂⟩⟩ := hg
    have whiskerLeft {a b c : Underlying C} (h : a ⟶ b) {k l : b ⟶ c}
        (e : underlyingCell C k ≅ underlyingCell C l) :
        underlyingCell C (h ≫ k) ≅ underlyingCell C (h ≫ l) :=
      (eComp Cat a b c).toFunctor.mapIso ((Iso.refl (underlyingCell C h)).prod e)
    have whiskerRight {a b c : Underlying C} {h k : a ⟶ b} (l : b ⟶ c)
        (e : underlyingCell C h ≅ underlyingCell C k) :
        underlyingCell C (h ≫ l) ≅ underlyingCell C (k ≫ l) :=
      (eComp Cat a b c).toFunctor.mapIso (e.prod (Iso.refl (underlyingCell C l)))
    refine ⟨g' ≫ f', ⟨?_⟩, ⟨?_⟩⟩
    · rw [Category.assoc, ← Category.assoc g g']
      exact whiskerLeft f (whiskerRight f' hg₁) ≪≫
        eqToIso (congrArg (fun h => underlyingCell C (f ≫ h)) (Category.id_comp f')) ≪≫ hf₁
    · rw [Category.assoc, ← Category.assoc f' f]
      exact whiskerLeft g' (whiskerRight g hf₂) ≪≫
        eqToIso (congrArg (fun h => underlyingCell C (g' ≫ h)) (Category.id_comp g)) ≪≫ hg₂

end

/-- A column is a chain of vertical weak equivalences. -/
structure Column {A : Type u} [Category.{u} A] (W : MorphismProperty A) (n : SimplexCategory) where
  diagram : (SimplexCategory.toCat.obj n) ⥤ A
  vertical : ∀ {i j} (f : i ⟶ j), W (diagram.map f)

section
variable {A : Type u} [Category.{u} A] {W : MorphismProperty A} [W.IsMultiplicative]
variable {m n : SimplexCategory}

/-- The edges are rightward natural transformations and leftward pointwise weak equivalences. -/
inductive ColumnArrow (X Y : Column W n) : Type u where
  | right (f : X.diagram ⟶ Y.diagram)
  | left (f : Y.diagram ⟶ X.diagram) (weak : ∀ i, W (f.app i))

instance : Quiver.{u} (Column W n) where
  Hom := ColumnArrow

abbrev rightPath {X Y : Column W n} (f : X.diagram ⟶ Y.diagram) :
    (Paths.of _).obj X ⟶ (Paths.of _).obj Y :=
  (Paths.of _).map (ColumnArrow.right f)

abbrev leftPath {X Y : Column W n} (f : Y.diagram ⟶ X.diagram) (hf : ∀ i, W (f.app i)) :
    (Paths.of _).obj X ⟶ (Paths.of _).obj Y :=
  (Paths.of _).map (ColumnArrow.left f hf)

/-- The path quotient deletes identity columns and composes adjacent columns of the same direction. -/
inductive HammockRelation (W : MorphismProperty A) [W.IsMultiplicative]
    (n : SimplexCategory) : HomRel (Paths (Column W n)) where
| rightId (X : Column W n) : HammockRelation W n (rightPath (X := X) (Y := X) (𝟙 X.diagram)) (𝟙 _)
| leftId (X : Column W n) : HammockRelation W n (leftPath (X := X) (Y := X) (𝟙 X.diagram) (fun _ => W.id_mem _)) (𝟙 _)
| rightComp {X Y Z : Column W n} (f : X.diagram ⟶ Y.diagram) (g : Y.diagram ⟶ Z.diagram) :
      HammockRelation W n (rightPath (X := X) f ≫ rightPath (Y := Z) g)
        (rightPath (X := X) (Y := Z) (f ≫ g))
| leftComp {X Y Z : Column W n} (f : Y.diagram ⟶ X.diagram) (g : Z.diagram ⟶ Y.diagram)
      (hf : ∀ i, W (f.app i)) (hg : ∀ i, W (g.app i)) :
      HammockRelation W n (leftPath (X := X) f hf ≫ leftPath (Y := Z) g hg)
        (leftPath (X := X) (Y := Z) (g ≫ f) (fun i => W.comp_mem _ _ (hg i) (hf i)))

abbrev ColumnCategory (W : MorphismProperty A) [W.IsMultiplicative] (n : SimplexCategory) :=
  CategoryTheory.Quotient (HammockRelation W n)

def constantColumn (W : MorphismProperty A) [W.IsMultiplicative] (n : SimplexCategory) (x : A) :
    ColumnCategory W n :=
  (CategoryTheory.Quotient.functor (HammockRelation W n)).obj
    ((Paths.of _).obj ⟨(Functor.const _).obj x, fun _ => W.id_mem _⟩)

def restrictColumns (θ : m ⟶ n) : Column W n ⥤q Column W m where
  obj X :=
    ⟨(SimplexCategory.toCat.map θ).toFunctor ⋙ X.diagram,
      fun f => X.vertical ((SimplexCategory.toCat.map θ).toFunctor.map f)⟩
  map := fun e =>
    match e with
    | .right f => .right ((SimplexCategory.toCat.map θ).toFunctor.whiskerLeft f)
    | .left f h =>
      .left ((SimplexCategory.toCat.map θ).toFunctor.whiskerLeft f)
        (fun i => h ((SimplexCategory.toCat.map θ).toFunctor.obj i))

def restrictPaths (θ : m ⟶ n) : Paths (Column W n) ⥤ ColumnCategory W m :=
  Paths.lift ((restrictColumns (W := W) θ) ⋙q Paths.of _ ⋙q
    (CategoryTheory.Quotient.functor (HammockRelation W m)).toPrefunctor)

def restrictHammocks (θ : m ⟶ n) : ColumnCategory W n ⥤ ColumnCategory W m :=
  CategoryTheory.Quotient.lift _ (restrictPaths (W := W) θ) (by
    intro X Y p q h
    let Q := CategoryTheory.Quotient.functor (HammockRelation W m)
    have sound {a b : Paths (Column W m)} {p q : a ⟶ b} :
        HammockRelation W m p q → Q.map p = Q.map q := CategoryTheory.Quotient.sound _
    have mapEdge {a b : Column W n} (e : a ⟶ b) :
        (restrictPaths θ).map ((Paths.of _).map e) =
          Q.map ((Paths.of _).map ((restrictColumns θ).map e)) :=
      Paths.lift_toPath _ e
    let R := restrictColumns (W := W) θ
    let T := (SimplexCategory.toCat.map θ).toFunctor
    cases h with
    | rightId X =>
      simp only [rightPath, mapEdge]
      rw [(restrictPaths (W := W) θ).map_id ((Paths.of _).obj X)]
      exact (sound (HammockRelation.rightId (R.obj X))).trans (Q.map_id _)
    | leftId X =>
      simp only [leftPath, mapEdge]
      rw [(restrictPaths (W := W) θ).map_id ((Paths.of _).obj X)]
      exact (sound (HammockRelation.leftId (R.obj X))).trans (Q.map_id _)
    | @rightComp X Y Z f g =>
      simp only [rightPath, Functor.map_comp, mapEdge]
      exact (Q.map_comp _ _).symm.trans
        (sound (HammockRelation.rightComp (X := R.obj X) (Y := R.obj Y) (Z := R.obj Z)
          (T.whiskerLeft f) (T.whiskerLeft g)))
    | @leftComp X Y Z f g hf hg =>
      simp only [leftPath, Functor.map_comp, mapEdge]
      exact (Q.map_comp _ _).symm.trans
        (sound (HammockRelation.leftComp (X := R.obj X) (Y := R.obj Y) (Z := R.obj Z)
          (T.whiskerLeft f) (T.whiskerLeft g) (fun i => hf (T.obj i)) (fun i => hg (T.obj i)))))

def hammockHom (W : MorphismProperty A) [W.IsMultiplicative] (x y : A) : SSet.{u} where
  obj n := (constantColumn W n.unop x ⟶ constantColumn W n.unop y)
  map θ := ↾fun p => (restrictHammocks (W := W) θ.unop).map p
  map_id n := by
    apply TypeCat.homEquiv.injective
    funext p
    change (restrictHammocks (W := W) (𝟙 n.unop)).map p = p
    have h : restrictHammocks (W := W) (𝟙 n.unop) = 𝟭 _ := by
      apply CategoryTheory.Quotient.lift_unique'
      refine Paths.ext_functor rfl ?_
      intro a b e
      change ColumnArrow a b at e
      cases e <;> simp only [restrictHammocks, restrictPaths] <;> rfl
    have hp := Functor.congr_hom h p
    change _ = 𝟙 _ ≫ p ≫ 𝟙 _ at hp
    rw [Category.id_comp, Category.comp_id] at hp
    exact hp
  map_comp θ φ := by
    apply TypeCat.homEquiv.injective
    funext p
    change (restrictHammocks (W := W) (φ.unop ≫ θ.unop)).map p =
      (restrictHammocks (W := W) φ.unop).map ((restrictHammocks θ.unop).map p)
    have h : restrictHammocks (W := W) (φ.unop ≫ θ.unop) =
        restrictHammocks θ.unop ⋙ restrictHammocks φ.unop := by
      apply CategoryTheory.Quotient.lift_unique'
      refine Paths.ext_functor rfl ?_
      intro a b e
      change ColumnArrow a b at e
      cases e <;> simp only [restrictHammocks, restrictPaths] <;> rfl
    have hp := Functor.congr_hom h p
    change _ = 𝟙 _ ≫ (restrictHammocks (W := W) φ.unop).map
      ((restrictHammocks θ.unop).map p) ≫ 𝟙 _ at hp
    rw [Category.id_comp, Category.comp_id] at hp
    exact hp

abbrev hammockEnrichment (W : MorphismProperty A) [W.IsMultiplicative] :
    EnrichedCategory SSet.{u} A where
  Hom := hammockHom W
  id x :=
    { app := fun n => ↾fun _ => 𝟙 (constantColumn W n.unop x)
      naturality := by
        intro n m θ
        apply TypeCat.homEquiv.injective
        funext p
        exact ((restrictHammocks (W := W) θ.unop).map_id (constantColumn W n.unop x)).symm }
  comp x y z :=
    { app := fun n => ↾fun p => (p.1 ≫ p.2 : constantColumn W n.unop x ⟶ _)
      naturality := by
        intro n m θ
        apply TypeCat.homEquiv.injective
        funext p
        exact ((restrictHammocks (W := W) θ.unop).map_comp p.1 p.2).symm }
  id_comp x y := by
    ext1 n
    apply TypeCat.homEquiv.injective
    funext p
    exact Category.id_comp p
  comp_id x y := by
    ext1 n
    apply TypeCat.homEquiv.injective
    funext p
    exact Category.comp_id p
  assoc w x y z := by
    ext1 n
    apply TypeCat.homEquiv.injective
    funext p
    exact Category.assoc p.1 p.2.1 p.2.2

end

def hammockLocalization (C : TwoCategory.{u}) : SimplicialCategory.{u} :=
  ⟨Underlying C, hammockEnrichment (equivalenceCells C)⟩

def coreFunctor : Cat.{u, u} ⥤ Cat.{u, u} where
  obj X := Cat.of (Core X)
  map f := f.toFunctor.core.toCatHom
  map_id _ := rfl
  map_comp _ _ := rfl

instance : coreFunctor.{u}.LaxMonoidal where
  ε := ((Functor.const Cat.chosenTerminal).obj
    (⟨⟨⟨PUnit.unit⟩⟩⟩ : Core Cat.chosenTerminal)).toCatHom
  μ X Y := (Core.functorToCore ((Core.inclusion X).prod (Core.inclusion Y))).toCatHom
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := rfl
  left_unitality _ := rfl
  right_unitality _ := rfl

noncomputable instance : nerveFunctor.{u, u}.Monoidal :=
  Functor.Monoidal.ofChosenFiniteProducts _

noncomputable def coreNerve (C : TwoCategory.{u}) : SimplicialCategory.{u} :=
  EnrichedCat.of SSet.{u} (TransportEnrichment (coreFunctor.{u} ⋙ nerveFunctor.{u, u}) C)

def homotopyGroupMap {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ) (x : X) :
    HomotopyGroup (Fin n) X x → HomotopyGroup (Fin n) Y (f x) :=
  Quotient.map
    (fun p => ⟨f.hom.comp p.val, fun t ht => congrArg f (p.property t ht)⟩)
    (by
      intro p q h
      obtain ⟨H⟩ := h
      exact ⟨H.compContinuousMap f.hom⟩)

/-- A weak homotopy equivalence of simplicial sets, using simplicial components and
the positive-dimensional homotopy groups of geometric realization. -/
def WeakEquivalence {X Y : SSet.{u}} (f : X ⟶ Y) : Prop :=
  Function.Bijective (SSet.mapπ₀ f) ∧
    ∀ (n : ℕ) (x : SSet.toTop.obj X),
      Function.Bijective (homotopyGroupMap (SSet.toTop.map f) (n + 1) x)

def component {C : SimplicialCategory.{u}} {x y : ForgetEnrichment SSet C} (f : x ⟶ y) :
    (x ⟶[SSet] y).π₀ :=
  SSet.π₀.mk (SSet.unitHomEquiv _ (ForgetEnrichment.homTo SSet f))

def DwyerKanEquivalence {C D : SimplicialCategory.{u}} (F : EnrichedFunctor SSet C D) : Prop :=
  (∀ x y, WeakEquivalence (F.map x y)) ∧
    ∀ y : ForgetEnrichment SSet D, ∃ x : C,
      ∃ (f : ForgetEnrichment.of SSet (F.obj x) ⟶ y)
        (g : y ⟶ ForgetEnrichment.of SSet (F.obj x)),
        component (C := D) (f ≫ g) = component (C := D) (𝟙 _) ∧
        component (C := D) (g ≫ f) = component (C := D) (𝟙 y)

def DwyerKanEquivalent : SimplicialCategory.{u} → SimplicialCategory.{u} → Prop :=
  Relation.EqvGen (fun C D => ∃ F : EnrichedFunctor SSet C D, DwyerKanEquivalence F)

theorem main : ∀ (C : TwoCategory.{u}),
    DwyerKanEquivalent (hammockLocalization C) (coreNerve C) := by
  sorry

end OMA.S_mo_161909
