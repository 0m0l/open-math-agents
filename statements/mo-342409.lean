import Mathlib

/-!
# Is simplicial localization part of a Quillen equivalence between relative categories and
# simplicial categories?

Source: https://mathoverflow.net/questions/342409

We formalize:
* the category `RelCat` of small relative categories equipped with the Barwick-Kan model
  structure `barwickKanModel` (lifted along the two-fold subdivision nerve `bkNerve` from
  Rezk's complete Segal space model structure on bisimplicial sets);
* the category `SCat` of small simplicially enriched categories equipped with Bergner's model
  structure `bergnerModel`;
* both Dwyer-Kan simplicial localization functors `RelCat ⥤ SCat`: the standard free-category
  comonad simplicial localization `stdSimplicialLocalization` (Dwyer-Kan 1980a) and the hammock
  localization `hammockLocalization` (Dwyer-Kan 1980b).

The statement `main` asks whether simplicial localization (in either form) is part of a Quillen
equivalence (as either left or right adjoint) between `barwickKanModel` and `bergnerModel`.
-/

namespace OMA.S_mo_342409

open CategoryTheory Limits Opposite

noncomputable section

universe u

/-! ## Small relative categories -/

/-- A small relative category (Barwick-Kan 2012, Section 3.1): a small category equipped with
a wide subcategory of weak equivalences. -/
structure RelCat where
  Obj : Type u
  [cat : SmallCategory Obj]
  we : MorphismProperty Obj
  we_id : ∀ x : Obj, we (𝟙 x)
  we_comp : ∀ {x y z : Obj} {f : x ⟶ y} {g : y ⟶ z}, we f → we g → we (f ≫ g)

instance instSmallCategoryRelCatObj (C : RelCat.{u}) : SmallCategory C.Obj := C.cat

/-- A relative (weak-equivalence preserving) functor between small relative categories. -/
structure RelFunctor (C D : RelCat.{u}) where
  toFunctor : C.Obj ⥤ D.Obj
  map_we : ∀ {x y : C.Obj} {f : x ⟶ y}, C.we f → D.we (toFunctor.map f)

instance instCategoryRelCat : Category.{u} RelCat.{u} where
  Hom := RelFunctor
  id C := ⟨𝟭 C.Obj, fun h => h⟩
  comp F G := ⟨F.toFunctor ⋙ G.toFunctor, fun h => G.map_we (F.map_we h)⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## Small simplicially enriched categories -/

/-- A small simplicially enriched category: a small type of objects with mapping simplicial sets
in `SSet` and natural associative, unital composition laws. -/
structure SCat where
  Obj : Type u
  hom : Obj → Obj → SSet.{u}
  id : ∀ (x : Obj) (n : SimplexCategoryᵒᵖ), (hom x x).obj n
  id_map : ∀ (x : Obj) {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n),
    (hom x x).map θ (id x m) = id x n
  comp : ∀ {x y z : Obj} (n : SimplexCategoryᵒᵖ),
    (hom x y).obj n → (hom y z).obj n → (hom x z).obj n
  comp_map : ∀ {x y z : Obj} {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n)
    (f : (hom x y).obj m) (g : (hom y z).obj m),
    (hom x z).map θ (comp m f g) = comp n ((hom x y).map θ f) ((hom y z).map θ g)
  id_comp : ∀ {x y : Obj} (n : SimplexCategoryᵒᵖ) (f : (hom x y).obj n),
    comp n (id x n) f = f
  comp_id : ∀ {x y : Obj} (n : SimplexCategoryᵒᵖ) (f : (hom x y).obj n),
    comp n f (id y n) = f
  assoc : ∀ {w x y z : Obj} (n : SimplexCategoryᵒᵖ)
    (f : (hom w x).obj n) (g : (hom x y).obj n) (h : (hom y z).obj n),
    comp n (comp n f g) h = comp n f (comp n g h)

/-- A simplicially enriched functor between small simplicial categories. -/
structure SFunctor (A B : SCat.{u}) where
  obj : A.Obj → B.Obj
  map : ∀ {x y : A.Obj}, A.hom x y ⟶ B.hom (obj x) (obj y)
  map_id : ∀ (x : A.Obj) (n : SimplexCategoryᵒᵖ),
    map.app n (A.id x n) = B.id (obj x) n
  map_comp : ∀ {x y z : A.Obj} (n : SimplexCategoryᵒᵖ)
    (f : (A.hom x y).obj n) (g : (A.hom y z).obj n),
    map.app n (A.comp n f g) = B.comp n (map.app n f) (map.app n g)

instance instCategorySCat : Category.{u} SCat.{u} where
  Hom := SFunctor
  id _ := ⟨fun x => x, 𝟙 _, fun _ _ => rfl, fun _ _ _ => rfl⟩
  comp F G :=
    { obj := fun x => G.obj (F.obj x)
      map := F.map ≫ G.map
      map_id := fun x n =>
        Eq.trans (congrArg (G.map.app n) (F.map_id x n)) (G.map_id (F.obj x) n)
      map_comp := fun n f g =>
        Eq.trans (congrArg (G.map.app n) (F.map_comp n f g))
          (G.map_comp n (F.map.app n f) (F.map.app n g)) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-! ## Quillen model structure classes and Quillen equivalences -/

/-- The three distinguished morphism classes (weak equivalences, cofibrations, fibrations)
of a Quillen model structure on a category `C`. -/
structure ModelClasses (C : Type*) [Category* C] where
  weq : MorphismProperty C
  cof : MorphismProperty C
  fib : MorphismProperty C

/-- An object `X` is cofibrant if the unique morphism from any initial object is a cofibration. -/
def ModelClasses.IsCofibrant {C : Type*} [Category* C] (M : ModelClasses C) (X : C) : Prop :=
  ∀ ⦃I : C⦄ (hI : IsInitial I), M.cof (hI.to X)

/-- An object `Y` is fibrant if the unique morphism to any terminal object is a fibration. -/
def ModelClasses.IsFibrant {C : Type*} [Category* C] (M : ModelClasses C) (Y : C) : Prop :=
  ∀ ⦃T : C⦄ (hT : IsTerminal T), M.fib (hT.from Y)

/-- An adjunction `F ⊣ G` is a Quillen adjunction between `M` and `N` (Hovey, Def. 1.3.1). -/
def IsQuillenAdjunction {C D : Type*} [Category* C] [Category* D]
    (M : ModelClasses C) (N : ModelClasses D) (F : C ⥤ D) (G : D ⥤ C) (_ : F ⊣ G) : Prop :=
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), M.cof f → N.cof (F.map f)) ∧
  (∀ ⦃X Y : C⦄ (f : X ⟶ Y), M.cof f ∧ M.weq f → N.cof (F.map f) ∧ N.weq (F.map f)) ∧
  (∀ ⦃X Y : D⦄ (g : X ⟶ Y), N.fib g → M.fib (G.map g)) ∧
  (∀ ⦃X Y : D⦄ (g : X ⟶ Y), N.fib g ∧ N.weq g → M.fib (G.map g) ∧ M.weq (G.map g))

/-- A Quillen adjunction `F ⊣ G` is a Quillen equivalence (Hovey, Def. 1.3.12) if for every
cofibrant `X` and fibrant `Y`, a map `F.obj X ⟶ Y` is a weak equivalence iff its adjunct is. -/
def IsQuillenEquivalence {C D : Type*} [Category* C] [Category* D]
    (M : ModelClasses C) (N : ModelClasses D) (F : C ⥤ D) (G : D ⥤ C) (adj : F ⊣ G) : Prop :=
  IsQuillenAdjunction M N F G adj ∧
    ∀ ⦃X : C⦄ ⦃Y : D⦄, M.IsCofibrant X → N.IsFibrant Y →
      ∀ f : F.obj X ⟶ Y, N.weq f ↔ M.weq ((adj.homEquiv X Y) f)

/-- A functor `F : C ⥤ D` is part of a Quillen equivalence between `M` and `N` if it is either
the left adjoint or the right adjoint of a Quillen equivalence between `M` and `N`. -/
def IsPartOfQuillenEquivalence {C D : Type*} [Category* C] [Category* D]
    (M : ModelClasses C) (N : ModelClasses D) (F : C ⥤ D) : Prop :=
  (∃ (G : D ⥤ C) (adj : F ⊣ G), IsQuillenEquivalence M N F G adj) ∨
    (∃ (G : D ⥤ C) (adj : G ⊣ F), IsQuillenEquivalence N M G F adj)

/-! ## Kan-Quillen weak equivalences and fibrations of simplicial sets -/

/-- The constant map `X ⟶ Δ[1]` at vertex `v : Fin 2`. -/
def constToDeltaOne (X : SSet.{u}) (v : Fin 2) :
    X ⟶ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) where
  app _ := TypeCat.ofHom fun _ => SSet.stdSimplex.objMk (OrderHom.const _ v)
  naturality _ _ _ := rfl

/-- Elementary simplicial homotopy relation on `X ⟶ K` via the cylinder `X ⨯ Δ[1]`. -/
def SimplicialHomotopic {X K : SSet.{u}} (f g : X ⟶ K) : Prop :=
  ∃ H : X ⨯ SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1) ⟶ K,
    prod.lift (𝟙 X) (constToDeltaOne X 0) ≫ H = f ∧
      prod.lift (𝟙 X) (constToDeltaOne X 1) ≫ H = g

/-- Simplicial homotopy classes of morphisms `X ⟶ K`. -/
def ssetHomotopyClasses (X K : SSet.{u}) : Type u :=
  Quot (@SimplicialHomotopic.{u} X K)

/-- Precomposition along `f : X ⟶ Y` on simplicial homotopy classes into `K`. -/
noncomputable def ssetHomotopyPrecomp {X Y : SSet.{u}} (f : X ⟶ Y) (K : SSet.{u}) :
    ssetHomotopyClasses Y K → ssetHomotopyClasses X K :=
  have hcyl : ∀ v : Fin 2,
      prod.lift (𝟙 X) (constToDeltaOne X v) ≫
          prod.map f (𝟙 (SSet.stdSimplex.{u}.obj (SimplexCategory.mk 1))) =
        f ≫ prod.lift (𝟙 Y) (constToDeltaOne Y v) := fun _ =>
    prod.hom_ext
      (Eq.trans (Category.assoc _ _ _)
        (Eq.trans (congrArg (_ ≫ ·) (prod.map_fst _ _))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ f) (prod.lift_fst _ _))
              (Eq.trans (Category.id_comp f)
                (Eq.symm
                  (Eq.trans (Category.assoc f _ _)
                    (Eq.trans (congrArg (f ≫ ·) (prod.lift_fst _ _))
                      (Category.comp_id f)))))))))
      (Eq.trans (Category.assoc _ _ _)
        (Eq.trans (congrArg (_ ≫ ·) (prod.map_snd _ _))
          (Eq.trans (Eq.symm (Category.assoc _ _ _))
            (Eq.trans (congrArg (· ≫ 𝟙 _) (prod.lift_snd _ _))
              (Eq.trans (Category.comp_id _)
                (Eq.symm
                  (Eq.trans (Category.assoc f _ _)
                    (congrArg (f ≫ ·) (prod.lift_snd _ _)))))))))
  Quot.lift (fun g => Quot.mk _ (f ≫ g)) fun _ _ ⟨H, h₀, h₁⟩ =>
    Quot.sound
      ⟨prod.map f (𝟙 _) ≫ H,
        Eq.trans (Eq.symm (Category.assoc _ _ H))
          (Eq.trans (congrArg (· ≫ H) (hcyl 0))
            (Eq.trans (Category.assoc f _ H) (congrArg (f ≫ ·) h₀))),
        Eq.trans (Eq.symm (Category.assoc _ _ H))
          (Eq.trans (congrArg (· ≫ H) (hcyl 1))
            (Eq.trans (Category.assoc f _ H) (congrArg (f ≫ ·) h₁)))⟩

/-- Kan fibrations of simplicial sets: right lifting property against all horn inclusions. -/
def IsKanFibration : MorphismProperty SSet.{u} :=
  SSet.modelCategoryQuillen.J.rlp

/-- Kan-Quillen weak homotopy equivalences of simplicial sets: morphisms inducing bijections
on simplicial homotopy classes into every Kan complex. -/
def IsKanWeakEquiv : MorphismProperty SSet.{u} := fun _ _ f =>
  ∀ K : SSet.{u}, SSet.KanComplex K → Function.Bijective (ssetHomotopyPrecomp f K)

/-! ## Bergner's model structure on small simplicial categories -/

/-- The 1-simplex relation generating `π₀(X)` for a simplicial set `X`. -/
def Pi0Step (X : SSet.{u}) (a b : X.obj (op (SimplexCategory.mk 0))) : Prop :=
  ∃ σ : X.obj (op (SimplexCategory.mk 1)),
    X.map (SimplexCategory.δ 1).op σ = a ∧ X.map (SimplexCategory.δ 0).op σ = b

/-- Morphisms in the homotopy category `π₀ A` of a simplicial category `A`. -/
def Pi0Hom (A : SCat.{u}) (x y : A.Obj) : Type u :=
  Quot (Pi0Step (A.hom x y))

/-- Composition in the homotopy category `π₀ A`. -/
def pi0Comp (A : SCat.{u}) {x y z : A.Obj} :
    Pi0Hom A x y → Pi0Hom A y z → Pi0Hom A x z :=
  have hd1s0 : ∀ (X : SSet.{u}) (a : X.obj (op (SimplexCategory.mk 0))),
      X.map (SimplexCategory.δ (1 : Fin 2)).op
          (X.map (SimplexCategory.σ (0 : Fin 1)).op a) = a := fun X a =>
    Eq.trans (Eq.symm (Functor.map_comp_apply X _ _ a))
      (Eq.trans
        (congrArg (fun φ => X.map φ a)
          (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_succ (n := 0) (i := 0))))
        (Functor.map_id_apply X (X := op (SimplexCategory.mk 0)) a))
  have hd0s0 : ∀ (X : SSet.{u}) (a : X.obj (op (SimplexCategory.mk 0))),
      X.map (SimplexCategory.δ (0 : Fin 2)).op
          (X.map (SimplexCategory.σ (0 : Fin 1)).op a) = a := fun X a =>
    Eq.trans (Eq.symm (Functor.map_comp_apply X _ _ a))
      (Eq.trans
        (congrArg (fun φ => X.map φ a)
          (congrArg Quiver.Hom.op (SimplexCategory.δ_comp_σ_self (n := 0) (i := 0))))
        (Functor.map_id_apply X (X := op (SimplexCategory.mk 0)) a))
  Quot.lift
    (fun f =>
      Quot.lift (fun g => Quot.mk _ (A.comp (op (SimplexCategory.mk 0)) f g))
        fun _ _ ⟨τ, h₁, h₀⟩ =>
          Quot.sound
            ⟨A.comp (op (SimplexCategory.mk 1))
                ((A.hom x y).map (SimplexCategory.σ 0).op f) τ,
              Eq.trans (A.comp_map (SimplexCategory.δ 1).op _ τ)
                (congrArg₂ (A.comp (op (SimplexCategory.mk 0))) (hd1s0 (A.hom x y) f) h₁),
              Eq.trans (A.comp_map (SimplexCategory.δ 0).op _ τ)
                (congrArg₂ (A.comp (op (SimplexCategory.mk 0))) (hd0s0 (A.hom x y) f) h₀)⟩)
    fun _ _ ⟨σ, h₁, h₀⟩ =>
      funext
        (Quot.ind fun g =>
          Quot.sound
            ⟨A.comp (op (SimplexCategory.mk 1))
                σ ((A.hom y z).map (SimplexCategory.σ 0).op g),
              Eq.trans (A.comp_map (SimplexCategory.δ 1).op σ _)
                (congrArg₂ (A.comp (op (SimplexCategory.mk 0))) h₁ (hd1s0 (A.hom y z) g)),
              Eq.trans (A.comp_map (SimplexCategory.δ 0).op σ _)
                (congrArg₂ (A.comp (op (SimplexCategory.mk 0))) h₀ (hd0s0 (A.hom y z) g))⟩)

/-- Wrapper for objects of the homotopy category `π₀ A` of a simplicial category `A`. -/
structure Pi0Obj (A : SCat.{u}) where
  of : A.Obj

instance instSmallCategoryPi0Obj (A : SCat.{u}) : SmallCategory (Pi0Obj A) where
  Hom x y := Pi0Hom A x.of y.of
  id x := Quot.mk _ (A.id x.of (op (SimplexCategory.mk 0)))
  comp := pi0Comp A
  id_comp := Quot.ind fun f =>
    congrArg (Quot.mk (Pi0Step (A.hom _ _))) (A.id_comp (op (SimplexCategory.mk 0)) f)
  comp_id := Quot.ind fun f =>
    congrArg (Quot.mk (Pi0Step (A.hom _ _))) (A.comp_id (op (SimplexCategory.mk 0)) f)
  assoc := Quot.ind fun f => Quot.ind fun g => Quot.ind fun h =>
    congrArg (Quot.mk (Pi0Step (A.hom _ _))) (A.assoc (op (SimplexCategory.mk 0)) f g h)

/-- The induced functor `π₀ F : π₀ A ⥤ π₀ B` on homotopy categories. -/
def pi0Functor {A B : SCat.{u}} (F : A ⟶ B) : Pi0Obj A ⥤ Pi0Obj B where
  obj x := ⟨F.obj x.of⟩
  map := Quot.lift (fun f => Quot.mk _ (F.map.app (op (SimplexCategory.mk 0)) f))
    fun _ _ ⟨σ, h₁, h₀⟩ =>
      Quot.sound
        ⟨F.map.app (op (SimplexCategory.mk 1)) σ,
          Eq.trans (Eq.symm (NatTrans.naturality_apply F.map (SimplexCategory.δ 1).op σ))
            (congrArg (F.map.app (op (SimplexCategory.mk 0))) h₁),
          Eq.trans (Eq.symm (NatTrans.naturality_apply F.map (SimplexCategory.δ 0).op σ))
            (congrArg (F.map.app (op (SimplexCategory.mk 0))) h₀)⟩
  map_id x := congrArg (Quot.mk _) (F.map_id x.of (op (SimplexCategory.mk 0)))
  map_comp := Quot.ind fun f => Quot.ind fun g =>
    congrArg (Quot.mk _) (F.map_comp (op (SimplexCategory.mk 0)) f g)

/-- Dwyer-Kan equivalences of small simplicial categories (Bergner 2007, Section 1). -/
def IsDKEquiv : MorphismProperty SCat.{u} := fun A _ F =>
  (∀ x y : A.Obj, IsKanWeakEquiv (F.map (x := x) (y := y))) ∧ (pi0Functor F).EssSurj

/-- Bergner fibrations of small simplicial categories (Bergner 2007, Theorem 1.1):
local Kan fibrations satisfying homotopy-equivalence lifting (isofibration on `π₀`). -/
def IsBergnerFibration : MorphismProperty SCat.{u} := fun A B F =>
  (∀ x y : A.Obj, IsKanFibration (F.map (x := x) (y := y))) ∧
    ∀ (x : Pi0Obj A) (y : Pi0Obj B) (e : (pi0Functor F).obj x ≅ y),
      ∃ (x' : Pi0Obj A) (h : (pi0Functor F).obj x' = y) (e' : x ≅ x'),
        (pi0Functor F).map e'.hom ≫ eqToHom h = e.hom

/-- Bergner's model structure on `SCat` (Bergner 2007, Theorem 1.1). -/
def bergnerModel : ModelClasses SCat.{u} where
  weq := IsDKEquiv
  fib := IsBergnerFibration
  cof := (IsBergnerFibration ⊓ IsDKEquiv).llp

/-! ## Rezk's complete Segal spaces and the Barwick-Kan model structure on `RelCat` -/

/-- Simplicial spaces (bisimplicial sets) `SimplexCategoryᵒᵖ ⥤ SSet`. -/
abbrev BisimplicialSet : Type (u + 1) := SimplexCategoryᵒᵖ ⥤ SSet.{u}

/-- Reedy cofibrations of bisimplicial sets: monomorphisms (Rezk 2001, Section 2.2). -/
def IsReedyCofibration : MorphismProperty BisimplicialSet.{u} :=
  MorphismProperty.monomorphisms BisimplicialSet.{u}

/-- Reedy (levelwise Kan-Quillen) weak equivalences of bisimplicial sets. -/
def IsReedyWeakEquiv : MorphismProperty BisimplicialSet.{u} := fun _ _ f =>
  ∀ p : SimplexCategoryᵒᵖ, IsKanWeakEquiv (f.app p)

/-- Reedy fibrations of bisimplicial sets. -/
def IsReedyFibration : MorphismProperty BisimplicialSet.{u} :=
  (IsReedyCofibration ⊓ IsReedyWeakEquiv).rlp

/-- Constant bisimplicial set associated to a simplicial set `K`. -/
def constBisimp (K : SSet.{u}) : BisimplicialSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj K

/-- Simplicial mapping space `Map(X, W)` of bisimplicial sets (Rezk 2001, Section 2.3). -/
noncomputable def bisimpMap (X W : BisimplicialSet.{u}) : SSet.{u} where
  obj q := X ⨯ constBisimp (SSet.stdSimplex.{u}.obj (unop q)) ⟶ W
  map θ := TypeCat.ofHom fun g =>
    prod.map (𝟙 X) ((Functor.const _).map (SSet.stdSimplex.{u}.map θ.unop)) ≫ g
  map_id q := congrArg TypeCat.ofHom (funext fun g =>
    Eq.trans
      (congrArg (· ≫ g)
        (Eq.trans
          (congrArg (prod.map (𝟙 X))
            (Eq.trans
              (congrArg (Functor.const SimplexCategoryᵒᵖ).map
                (SSet.stdSimplex.{u}.map_id (unop q)))
              ((Functor.const SimplexCategoryᵒᵖ).map_id _)))
          (prod.map_id_id (X := X)
            (Y := constBisimp (SSet.stdSimplex.{u}.obj (unop q))))))
      (Category.id_comp g))
  map_comp θ₁ θ₂ := congrArg TypeCat.ofHom (funext fun g =>
    Eq.trans
      (congrArg (· ≫ g)
        (Eq.trans
          (congrArg (prod.map (𝟙 X))
            (Eq.trans
              (congrArg (Functor.const SimplexCategoryᵒᵖ).map
                (SSet.stdSimplex.{u}.map_comp θ₂.unop θ₁.unop))
              ((Functor.const SimplexCategoryᵒᵖ).map_comp _ _)))
          (Eq.trans (congrArg (fun k => prod.map k _) (Eq.symm (Category.id_comp (𝟙 X))))
            (Eq.symm (prod.map_map _ _ _ _)))))
      (Category.assoc _ _ g))

/-- Precomposition `Map(Y, W) ⟶ Map(X, W)` induced by a morphism `f : X ⟶ Y`. -/
noncomputable def bisimpMapPrecomp {X Y : BisimplicialSet.{u}} (f : X ⟶ Y)
    (W : BisimplicialSet.{u}) : bisimpMap Y W ⟶ bisimpMap X W where
  app _ := TypeCat.ofHom fun g => prod.map f (𝟙 _) ≫ g
  naturality _ _ _ := congrArg TypeCat.ofHom (funext fun g =>
    Eq.trans (Eq.symm (Category.assoc _ _ g))
      (Eq.trans
        (congrArg (· ≫ g)
          (Eq.trans (prod.map_map _ _ _ _)
            (Eq.trans
              (congrArg₂ prod.map
                (Eq.trans (Category.comp_id f) (Eq.symm (Category.id_comp f)))
                (Eq.trans (Category.id_comp _) (Eq.symm (Category.comp_id _))))
              (Eq.symm (prod.map_map _ _ _ _)))))
        (Category.assoc _ _ g)))

/-- Discrete simplicial set on a type `T : Type u`. -/
def discSSet (T : Type u) : SSet.{u} :=
  (Functor.const SimplexCategoryᵒᵖ).obj T

/-- Standard representable discrete simplicial space `F(p)` (Rezk 2001, Section 2.3). -/
def horizSimplex (p : ℕ) : BisimplicialSet.{u} where
  obj m := discSSet (ULift.{u} (unop m ⟶ SimplexCategory.mk p))
  map φ := (Functor.const _).map
    (TypeCat.ofHom fun x => ULift.up (φ.unop ≫ ULift.down x))
  map_id _ := NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ =>
    congrArg ULift.up (Category.id_comp _)))
  map_comp _ _ := NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ =>
    congrArg ULift.up (Category.assoc _ _ _)))

/-- Predicate that `α : m ⟶ [p]` factors through a consecutive edge `{i, i + 1}` of `[p]`. -/
def InSegalSpine (p : ℕ) {m : SimplexCategory} (α : m ⟶ SimplexCategory.mk p) : Prop :=
  ∃ i : ℕ, i + 1 ≤ p ∧ ∀ j : Fin (m.len + 1),
    (α.toOrderHom j).1 = i ∨ (α.toOrderHom j).1 = i + 1

/-- The Segal spine `G(p) ⊂ F(p)` for `p ≥ 2` (Rezk 2001, Section 4.1). -/
def segalSpine (p : ℕ) : BisimplicialSet.{u} where
  obj m := discSSet (ULift.{u} {α : unop m ⟶ SimplexCategory.mk p // InSegalSpine p α})
  map φ := (Functor.const _).map
    (TypeCat.ofHom fun x =>
      ULift.up ⟨φ.unop ≫ (ULift.down x).1,
        Exists.elim (ULift.down x).2 fun i hi =>
          ⟨i, hi.1, fun j => hi.2 (φ.unop.toOrderHom j)⟩⟩)
  map_id _ := NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ =>
    congrArg ULift.up (Subtype.ext (Category.id_comp _))))
  map_comp _ _ := NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext fun _ =>
    congrArg ULift.up (Subtype.ext (Category.assoc _ _ _))))

/-- The Segal spine inclusion `G(p) ⟶ F(p)` (Rezk 2001, Section 4.1). -/
def segalSpineIncl (p : ℕ) : segalSpine.{u} p ⟶ horizSimplex.{u} p where
  app _ := (Functor.const _).map (TypeCat.ofHom fun x => ULift.up (ULift.down x).1)
  naturality _ _ _ := rfl

/-- Discrete nerve `E` of the two-object walking isomorphism (Rezk 2001, Section 6). -/
def walkingIsoBisimp : BisimplicialSet.{u} where
  obj m := discSSet (ULift.{u} (Fin ((unop m).len + 1) → Fin 2))
  map φ := (Functor.const _).map
    (TypeCat.ofHom fun x => ULift.up fun j => ULift.down x (φ.unop.toOrderHom j))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Vertex inclusion `F(0) ⟶ E` selecting object `0` (Rezk 2001, Proposition 6.4). -/
def walkingIsoIncl : horizSimplex.{u} 0 ⟶ walkingIsoBisimp.{u} where
  app _ := (Functor.const _).map (TypeCat.ofHom fun _ => ULift.up fun _ => 0)
  naturality _ _ _ := rfl

/-- A complete Segal space (Rezk 2001, Sections 4.1, 6, and Theorem 7.2): a Reedy fibrant
simplicial space satisfying the Segal and completeness conditions. -/
def IsCompleteSegalSpace (W : BisimplicialSet.{u}) : Prop :=
  (∀ ⦃T : BisimplicialSet.{u}⦄ (hT : IsTerminal T), IsReedyFibration (hT.from W)) ∧
    (∀ p : ℕ, 2 ≤ p → IsKanWeakEquiv (bisimpMapPrecomp (segalSpineIncl.{u} p) W)) ∧
    IsKanWeakEquiv (bisimpMapPrecomp walkingIsoIncl.{u} W)

/-- Weak equivalences in Rezk's complete Segal space model structure (Rezk 2001, Theorem 7.2). -/
def IsCSSWeakEquiv : MorphismProperty BisimplicialSet.{u} := fun _ _ f =>
  ∀ W : BisimplicialSet.{u}, IsCompleteSegalSpace W → IsKanWeakEquiv (bisimpMapPrecomp f W)

/-- Fibrations in Rezk's complete Segal space model structure (Rezk 2001, Theorem 7.2). -/
def IsCSSFibration : MorphismProperty BisimplicialSet.{u} :=
  (IsReedyCofibration ⊓ IsCSSWeakEquiv).rlp

/-- A small relative poset (Barwick-Kan 2012, Section 4.1). -/
structure RelPoset where
  Obj : Type
  [po : PartialOrder Obj]
  [decEq : DecidableEq Obj]
  we : Obj → Obj → Prop
  we_le : ∀ {x y : Obj}, we x y → x ≤ y
  we_refl : ∀ x : Obj, we x x
  we_trans : ∀ {x y z : Obj}, we x y → we y z → we x z

instance instPartialOrderRelPoset (P : RelPoset) : PartialOrder P.Obj := P.po
instance instDecidableEqRelPoset (P : RelPoset) : DecidableEq P.Obj := P.decEq

/-- A monotone weak-equivalence preserving map of relative posets. -/
structure RelPosetHom (P Q : RelPoset) where
  toFun : P.Obj → Q.Obj
  mono : Monotone toFun
  map_we : ∀ {x y : P.Obj}, P.we x y → Q.we (toFun x) (toFun y)

/-- Non-empty finite chains in a relative poset `P`, corresponding to monomorphisms
`check n ⟶ P` (Barwick-Kan 2012, Section 4.2(i)). -/
def PosetChain (P : RelPoset) : Type :=
  {s : Finset P.Obj // s.Nonempty ∧ IsChain (· ≤ ·) (s : Set P.Obj)}

/-- Greatest element of a non-empty finite chain `c` in `P`. -/
noncomputable def PosetChain.top {P : RelPoset} (c : PosetChain P) :
    {x : P.Obj // x ∈ c.1 ∧ ∀ y ∈ c.1, y ≤ x} :=
  Classical.indefiniteDescription (fun x => x ∈ c.1 ∧ ∀ y ∈ c.1, y ≤ x)
    (@Finset.induction_on P.Obj
      (fun s => s.Nonempty → IsChain (· ≤ ·) (s : Set P.Obj) → ∃ x, x ∈ s ∧ ∀ y ∈ s, y ≤ x)
      P.decEq c.1
      (fun hne _ => False.elim (Finset.not_nonempty_empty hne))
      (fun a s _ ih _ hch =>
        (Classical.em s.Nonempty).elim
          (fun hs =>
            Exists.elim (ih hs (hch.mono (Finset.subset_insert a s))) fun m hm =>
              have htot : a ≤ m ∨ m ≤ a :=
                (Classical.em (a = m)).elim (fun h => Or.inl (le_of_eq h)) fun h =>
                  hch (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm.1) h
              htot.elim
                (fun ham => ⟨m, Finset.mem_insert_of_mem hm.1, fun y hy =>
                  (Finset.mem_insert.1 hy).elim (fun h => h ▸ ham) (hm.2 y)⟩)
                (fun hma => ⟨a, Finset.mem_insert_self a s, fun y hy =>
                  (Finset.mem_insert.1 hy).elim le_of_eq fun hys => le_trans (hm.2 y hys) hma⟩))
          (fun hns => ⟨a, Finset.mem_insert_self a s, fun y hy =>
            (Finset.mem_insert.1 hy).elim le_of_eq fun hys => False.elim (hns ⟨y, hys⟩)⟩))
      c.2.1 c.2.2)

/-- Least element of a non-empty finite chain `c` in `P`. -/
noncomputable def PosetChain.bot {P : RelPoset} (c : PosetChain P) :
    {x : P.Obj // x ∈ c.1 ∧ ∀ y ∈ c.1, x ≤ y} :=
  Classical.indefiniteDescription (fun x => x ∈ c.1 ∧ ∀ y ∈ c.1, x ≤ y)
    (@Finset.induction_on P.Obj
      (fun s => s.Nonempty → IsChain (· ≤ ·) (s : Set P.Obj) → ∃ x, x ∈ s ∧ ∀ y ∈ s, x ≤ y)
      P.decEq c.1
      (fun hne _ => False.elim (Finset.not_nonempty_empty hne))
      (fun a s _ ih _ hch =>
        (Classical.em s.Nonempty).elim
          (fun hs =>
            Exists.elim (ih hs (hch.mono (Finset.subset_insert a s))) fun m hm =>
              have htot : a ≤ m ∨ m ≤ a :=
                (Classical.em (a = m)).elim (fun h => Or.inl (le_of_eq h)) fun h =>
                  hch (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hm.1) h
              htot.elim
                (fun ham => ⟨a, Finset.mem_insert_self a s, fun y hy =>
                  (Finset.mem_insert.1 hy).elim (fun h => le_of_eq h.symm)
                    fun hys => le_trans ham (hm.2 y hys)⟩)
                (fun hma => ⟨m, Finset.mem_insert_of_mem hm.1, fun y hy =>
                  (Finset.mem_insert.1 hy).elim (fun h => h ▸ hma) (hm.2 y)⟩))
          (fun hns => ⟨a, Finset.mem_insert_self a s, fun y hy =>
            (Finset.mem_insert.1 hy).elim (fun h => le_of_eq h.symm)
              fun hys => False.elim (hns ⟨y, hys⟩)⟩))
      c.2.1 c.2.2)

/-- Image of a non-empty finite chain under a relative poset map (Barwick-Kan 2012, Sec. 4.3). -/
def PosetChain.map {P Q : RelPoset} (φ : RelPosetHom P Q) (c : PosetChain P) : PosetChain Q :=
  ⟨c.1.image φ.toFun, c.2.1.image φ.toFun, fun _ ha _ hb _ =>
    Exists.elim (Finset.mem_image.1 ha) fun x hx =>
      Exists.elim (Finset.mem_image.1 hb) fun y hy =>
        have htot : x ≤ y ∨ y ≤ x :=
          (Classical.em (x = y)).elim (fun h => Or.inl (le_of_eq h)) fun h =>
            c.2.2 hx.1 hy.1 h
        htot.imp (fun hxy => hx.2 ▸ hy.2 ▸ φ.mono hxy) (fun hyx => hx.2 ▸ hy.2 ▸ φ.mono hyx)⟩

/-- Terminal subdivision `xi_t P` of a relative poset `P` (Barwick-Kan 2012, Section 4.2). -/
noncomputable def xiT (P : RelPoset) : RelPoset where
  Obj := PosetChain P
  po := PartialOrder.lift Subtype.val fun _ _ => Subtype.ext
  decEq := Classical.typeDecidableEq _
  we c₁ c₂ := c₁.1 ⊆ c₂.1 ∧ P.we c₁.top.1 c₂.top.1
  we_le h := h.1
  we_refl c := ⟨Finset.Subset.refl c.1, P.we_refl c.top.1⟩
  we_trans h₁ h₂ := ⟨Finset.Subset.trans h₁.1 h₂.1, P.we_trans h₁.2 h₂.2⟩

/-- Functorial action of `xi_t` on relative poset maps (Barwick-Kan 2012, Section 4.3). -/
noncomputable def xiTMap {P Q : RelPoset} (φ : RelPosetHom P Q) :
    RelPosetHom (xiT P) (xiT Q) where
  toFun := PosetChain.map φ
  mono _ _ h := Finset.image_subset_image h
  map_we {c₁ c₂} h :=
    have htop : ∀ c : PosetChain P, (c.map φ).top.1 = φ.toFun c.top.1 := fun c =>
      le_antisymm
        (Exists.elim (Finset.mem_image.1 (c.map φ).top.2.1) fun x hx =>
          hx.2 ▸ φ.mono (c.top.2.2 x hx.1))
        ((c.map φ).top.2.2 (φ.toFun c.top.1) (Finset.mem_image_of_mem φ.toFun c.top.2.1))
    ⟨Finset.image_subset_image h.1, (htop c₁).symm ▸ (htop c₂).symm ▸ φ.map_we h.2⟩

/-- Initial subdivision `xi_i P` of a relative poset `P` (Barwick-Kan 2012, Section 4.2). -/
noncomputable def xiI (P : RelPoset) : RelPoset where
  Obj := OrderDual (PosetChain P)
  po :=
    letI : PartialOrder (PosetChain P) := PartialOrder.lift Subtype.val fun _ _ => Subtype.ext
    inferInstanceAs (PartialOrder (OrderDual (PosetChain P)))
  decEq := Classical.typeDecidableEq _
  we c₂ c₁ := (OrderDual.ofDual c₁).1 ⊆ (OrderDual.ofDual c₂).1 ∧
    P.we (OrderDual.ofDual c₂).bot.1 (OrderDual.ofDual c₁).bot.1
  we_le h := h.1
  we_refl _ := ⟨Finset.Subset.refl _, P.we_refl _⟩
  we_trans h₁ h₂ := ⟨Finset.Subset.trans h₂.1 h₁.1, P.we_trans h₁.2 h₂.2⟩

/-- Functorial action of `xi_i` on relative poset maps (Barwick-Kan 2012, Section 4.3). -/
noncomputable def xiIMap {P Q : RelPoset} (φ : RelPosetHom P Q) :
    RelPosetHom (xiI P) (xiI Q) where
  toFun c := OrderDual.toDual ((OrderDual.ofDual c).map φ)
  mono _ _ h := Finset.image_subset_image h
  map_we {c₂ c₁} h :=
    have hbot : ∀ c : PosetChain P, (c.map φ).bot.1 = φ.toFun c.bot.1 := fun c =>
      le_antisymm
        ((c.map φ).bot.2.2 (φ.toFun c.bot.1) (Finset.mem_image_of_mem φ.toFun c.bot.2.1))
        (Exists.elim (Finset.mem_image.1 (c.map φ).bot.2.1) fun x hx =>
          hx.2 ▸ φ.mono (c.bot.2.2 x hx.1))
    ⟨Finset.image_subset_image h.1,
      (hbot (OrderDual.ofDual c₂)).symm ▸ (hbot (OrderDual.ofDual c₁)).symm ▸ φ.map_we h.2⟩

/-- Two-fold subdivision `xi P = xi_t (xi_i P)` (Barwick-Kan 2012, Section 4.4(i)). -/
noncomputable def xiSubdiv (P : RelPoset) : RelPoset := xiT (xiI P)

/-- Functorial action of `xi = xi_t ∘ xi_i`. -/
noncomputable def xiSubdivMap {P Q : RelPoset} (φ : RelPosetHom P Q) :
    RelPosetHom (xiSubdiv P) (xiSubdiv Q) :=
  xiTMap (xiIMap φ)

/-- Small relative category in universe `u` associated to a relative poset `P`. -/
def RelPoset.toRelCat (P : RelPoset) : RelCat.{u} where
  Obj := ULift.{u} P.Obj
  cat :=
    { Hom := fun x y => ULift.{u} (PLift (x.down ≤ y.down))
      id := fun x => ULift.up (PLift.up (le_refl x.down))
      comp := fun f g => ULift.up (PLift.up (le_trans f.down.down g.down.down))
      id_comp := fun _ => rfl
      comp_id := fun _ => rfl
      assoc := fun _ _ _ => rfl }
  we x y _ := P.we x.down y.down
  we_id x := P.we_refl x.down
  we_comp h₁ h₂ := P.we_trans h₁ h₂

/-- Relative functor induced by a map of relative posets. -/
def RelPosetHom.toRelFunctor {P Q : RelPoset} (φ : RelPosetHom P Q) :
    P.toRelCat.{u} ⟶ Q.toRelCat.{u} where
  toFunctor :=
    { obj := fun x => ULift.up (φ.toFun x.down)
      map := fun f => ULift.up (PLift.up (φ.mono f.down.down))
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  map_we h := φ.map_we h

/-- The relative poset `check p × hat q` (Barwick-Kan 2012, Sections 3.2 and 5.3). -/
def checkHat (p q : SimplexCategory) : RelPoset where
  Obj := Fin (p.len + 1) × Fin (q.len + 1)
  we x y := x.1 = y.1 ∧ x.2 ≤ y.2
  we_le h := Prod.mk_le_mk.2 ⟨le_of_eq h.1, h.2⟩
  we_refl _ := ⟨rfl, le_refl _⟩
  we_trans h₁ h₂ := ⟨Eq.trans h₁.1 h₂.1, le_trans h₁.2 h₂.2⟩

/-- Functorial action of `check p × hat q` in `(p, q)`. -/
def checkHatMap {p₁ p₂ q₁ q₂ : SimplexCategory} (α : p₁ ⟶ p₂) (β : q₁ ⟶ q₂) :
    RelPosetHom (checkHat p₁ q₁) (checkHat p₂ q₂) where
  toFun x := (α.toOrderHom x.1, β.toOrderHom x.2)
  mono _ _ h := Prod.mk_le_mk.2 ⟨α.toOrderHom.monotone h.1, β.toOrderHom.monotone h.2⟩
  map_we h := ⟨congrArg α.toOrderHom h.1, β.toOrderHom.monotone h.2⟩

/-- Barwick-Kan's subdivided nerve functor `N_xi : RelCat ⥤ BisimplicialSet`
(Barwick-Kan 2012, Section 5.3). -/
noncomputable def bkNerve : RelCat.{u} ⥤ BisimplicialSet.{u} :=
  have relFunExt : ∀ {A B : RelCat.{u}} {F G : A ⟶ B}, F.toFunctor = G.toFunctor → F = G :=
    fun {_ _ F G} h =>
      match F, G, h with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have posetHomSub : ∀ {P : RelPoset} (x y : P.toRelCat.{u}.Obj) (f g : x ⟶ y), f = g :=
    fun _ _ f g =>
      match f, g with
      | ⟨⟨_⟩⟩, ⟨⟨_⟩⟩ => rfl
  have hSubId : ∀ P : RelPoset,
      (xiSubdivMap (⟨id, fun _ _ h => h, fun h => h⟩ : RelPosetHom P P)).toRelFunctor.{u} =
        𝟙 (xiSubdiv P).toRelCat.{u} := fun P =>
    let idP : RelPosetHom P P := ⟨id, fun _ _ h => h, fun h => h⟩
    have hI : ∀ c : (xiI P).Obj, (xiIMap idP).toFun c = c := fun _ =>
      congrArg OrderDual.toDual (Subtype.ext Finset.image_id)
    have hT : ∀ d : (xiSubdiv P).Obj, (xiSubdivMap idP).toFun d = d := fun _ =>
      Subtype.ext (Eq.trans (Finset.image_congr fun c _ => hI c) Finset.image_id)
    relFunExt (CategoryTheory.Functor.ext (fun x => congrArg ULift.up (hT x.down))
      fun _ _ _ => posetHomSub _ _ _ _)
  have hSubComp : ∀ {P Q R : RelPoset} (φ : RelPosetHom P Q) (ψ : RelPosetHom Q R),
      (xiSubdivMap (⟨ψ.toFun ∘ φ.toFun, ψ.mono.comp φ.mono,
        fun h => ψ.map_we (φ.map_we h)⟩ : RelPosetHom P R)).toRelFunctor.{u} =
        (xiSubdivMap φ).toRelFunctor.{u} ≫ (xiSubdivMap ψ).toRelFunctor.{u} := fun φ ψ =>
    let χ : RelPosetHom _ _ := ⟨ψ.toFun ∘ φ.toFun, ψ.mono.comp φ.mono,
      fun h => ψ.map_we (φ.map_we h)⟩
    have hI : ∀ c, (xiIMap χ).toFun c = (xiIMap ψ).toFun ((xiIMap φ).toFun c) := fun _ =>
      congrArg OrderDual.toDual (Subtype.ext (Eq.symm Finset.image_image))
    have hT : ∀ d, (xiSubdivMap χ).toFun d = (xiSubdivMap ψ).toFun ((xiSubdivMap φ).toFun d) :=
      fun _ => Subtype.ext
        (Eq.trans (Finset.image_congr fun c _ => hI c) (Eq.symm Finset.image_image))
    relFunExt (CategoryTheory.Functor.ext (fun x => congrArg ULift.up (hT x.down))
      fun _ _ _ => posetHomSub _ _ _ _)
  { obj := fun C =>
      { obj := fun p =>
          { obj := fun q => (xiSubdiv (checkHat (unop p) (unop q))).toRelCat.{u} ⟶ C
            map := fun β => TypeCat.ofHom fun f =>
              (xiSubdivMap (checkHatMap (𝟙 (unop p)) β.unop)).toRelFunctor.{u} ≫ f
            map_id := fun q => congrArg TypeCat.ofHom (funext fun f =>
              Eq.trans (congrArg (· ≫ f) (hSubId (checkHat (unop p) (unop q))))
                (Category.id_comp f))
            map_comp := fun β₁ β₂ => congrArg TypeCat.ofHom (funext fun f =>
              Eq.trans
                (congrArg (· ≫ f)
                  (Eq.trans
                    (congrArg (fun α =>
                        (xiSubdivMap (checkHatMap α (β₂.unop ≫ β₁.unop))).toRelFunctor.{u})
                      (Eq.symm (Category.comp_id (𝟙 (unop p)))))
                    (hSubComp (checkHatMap (𝟙 (unop p)) β₂.unop)
                      (checkHatMap (𝟙 (unop p)) β₁.unop))))
                (Category.assoc _ _ f)) }
        map := fun {p p'} α =>
          { app := fun q => TypeCat.ofHom fun f =>
              (xiSubdivMap (checkHatMap α.unop (𝟙 (unop q)))).toRelFunctor.{u} ≫ f
            naturality := fun q₁ q₂ β => congrArg TypeCat.ofHom (funext fun f =>
              have hch : checkHatMap (α.unop ≫ 𝟙 (unop p)) (𝟙 (unop q₂) ≫ β.unop) =
                  checkHatMap (𝟙 (unop p') ≫ α.unop) (β.unop ≫ 𝟙 (unop q₁)) :=
                congrArg₂ checkHatMap
                  (Eq.trans (Category.comp_id α.unop) (Eq.symm (Category.id_comp α.unop)))
                  (Eq.trans (Category.id_comp β.unop) (Eq.symm (Category.comp_id β.unop)))
              Eq.trans (Eq.symm (Category.assoc _ _ f))
                (Eq.trans
                  (congrArg (· ≫ f)
                    (Eq.trans
                      (Eq.symm (hSubComp (checkHatMap α.unop (𝟙 (unop q₂)))
                        (checkHatMap (𝟙 (unop p)) β.unop)))
                      (Eq.trans
                        (congrArg (fun k => (xiSubdivMap k).toRelFunctor.{u}) hch)
                        (hSubComp (checkHatMap (𝟙 (unop p')) β.unop)
                          (checkHatMap α.unop (𝟙 (unop q₁)))))))
                  (Category.assoc _ _ f))) }
        map_id := fun p => NatTrans.ext (funext fun q => congrArg TypeCat.ofHom (funext fun f =>
          Eq.trans (congrArg (· ≫ f) (hSubId (checkHat (unop p) (unop q))))
            (Category.id_comp f)))
        map_comp := fun α₁ α₂ =>
          NatTrans.ext (funext fun q => congrArg TypeCat.ofHom (funext fun f =>
          Eq.trans
            (congrArg (· ≫ f)
              (Eq.trans
                (congrArg (fun β =>
                    (xiSubdivMap (checkHatMap (α₂.unop ≫ α₁.unop) β)).toRelFunctor.{u})
                  (Eq.symm (Category.comp_id (𝟙 (unop q)))))
                (hSubComp (checkHatMap α₂.unop (𝟙 (unop q)))
                  (checkHatMap α₁.unop (𝟙 (unop q))))))
            (Category.assoc _ _ f))) }
    map := fun F =>
      { app := fun _ =>
          { app := fun _ => TypeCat.ofHom fun g => g ≫ F
            naturality := fun _ _ _ =>
              congrArg TypeCat.ofHom (funext fun _ => Category.assoc _ _ F) }
        naturality := fun _ _ _ => NatTrans.ext (funext fun _ =>
          congrArg TypeCat.ofHom (funext fun _ => Category.assoc _ _ F)) }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The Barwick-Kan model structure on `RelCat` (Barwick-Kan 2012, Theorem 6.1), lifted
along `bkNerve` from Rezk's complete Segal space model structure on `BisimplicialSet`. -/
noncomputable def barwickKanModel : ModelClasses RelCat.{u} where
  weq _ _ f := IsCSSWeakEquiv (bkNerve.map f)
  fib _ _ f := IsCSSFibration (bkNerve.map f)
  cof := MorphismProperty.llp
    (fun _ _ f => IsCSSFibration (bkNerve.map f) ∧ IsCSSWeakEquiv (bkNerve.map f))

/-! ## Dwyer-Kan standard simplicial localization `L : RelCat ⥤ SCat` -/

/-- Non-empty composable chains in `C` with separator levels in `Fin (n + 1)` (`0` outermost,
`n` innermost) presenting `F^{n + 1} C` in the standard free-category comonad resolution
`d_i = F^i φ F^{n - i}`, `s_i = F^i ψ F^{n - i}` (Dwyer-Kan 1980a, Section 2.4). -/
inductive RawBarNE (C : RelCat.{u}) (n : ℕ) : C.Obj → C.Obj → Type u where
  | single {x y : C.Obj} (f : x ⟶ y) : RawBarNE C n x y
  | cons {x y z : C.Obj} (f : x ⟶ y) (lvl : Fin (n + 1)) (rest : RawBarNE C n y z) :
      RawBarNE C n x z

/-- Possibly empty level-separated chains in `C` presenting morphisms of `F^{n + 1} C`. -/
inductive RawBar (C : RelCat.{u}) (n : ℕ) : C.Obj → C.Obj → Type u where
  | nil (x : C.Obj) : RawBar C n x x
  | ne {x y : C.Obj} (chain : RawBarNE C n x y) : RawBar C n x y

/-- Elementary identity-dropping steps on non-leading positions of `RawBarNE`. -/
inductive RawBarNEStep {C : RelCat.{u}} {n : ℕ} :
    ∀ {x y : C.Obj}, RawBarNE C n x y → RawBarNE C n x y → Prop where
  | tail_id {x y : C.Obj} (f : x ⟶ y) (r : Fin (n + 1)) :
      RawBarNEStep (.cons f r (.single (𝟙 y))) (.single f)
  | mid_id {x y z : C.Obj} (f : x ⟶ y) (r₁ r₂ : Fin (n + 1)) (rest : RawBarNE C n y z) :
      RawBarNEStep (.cons f r₁ (.cons (𝟙 y) r₂ rest)) (.cons f (min r₁ r₂) rest)
  | cong_tail {x y z : C.Obj} (f : x ⟶ y) (r : Fin (n + 1)) {c₁ c₂ : RawBarNE C n y z}
      (h : RawBarNEStep c₁ c₂) : RawBarNEStep (.cons f r c₁) (.cons f r c₂)

/-- Elementary identity-dropping steps on `RawBar` presenting `F^{n + 1} C`. -/
inductive RawBarStep {C : RelCat.{u}} {n : ℕ} :
    ∀ {x y : C.Obj}, RawBar C n x y → RawBar C n x y → Prop where
  | single_id (x : C.Obj) : RawBarStep (.ne (.single (𝟙 x))) (.nil x)
  | head_id {x y : C.Obj} (r : Fin (n + 1)) (rest : RawBarNE C n x y) :
      RawBarStep (.ne (.cons (𝟙 x) r rest)) (.ne rest)
  | of_ne {x y : C.Obj} {c₁ c₂ : RawBarNE C n x y} (h : RawBarNEStep c₁ c₂) :
      RawBarStep (.ne c₁) (.ne c₂)

/-- Concatenation of non-empty chains at separator level `l`. -/
def RawBarNE.appendAt {C : RelCat.{u}} {n : ℕ} (l : Fin (n + 1)) {x y z : C.Obj}
    (p : RawBarNE C n x y) (q : RawBarNE C n y z) : RawBarNE C n x z :=
  match p with
  | .single f => .cons f l q
  | .cons f r p' => .cons f r (p'.appendAt l q)

/-- Outer concatenation on `RawBar` (composition in `F^{n + 1} C`, at outermost level `0`). -/
def RawBar.comp {C : RelCat.{u}} {n : ℕ} {x y z : C.Obj}
    (p : RawBar C n x y) (q : RawBar C n y z) : RawBar C n x z :=
  match p, q with
  | .nil _, q => q
  | .ne p, .nil _ => .ne p
  | .ne p, .ne q => .ne (p.appendAt 0 q)

/-- Predicate that every generating morphism in a `RawBarNE` chain lies in `C.we`. -/
def RawBarNE.AllWe {C : RelCat.{u}} {n : ℕ} {x y : C.Obj} (p : RawBarNE C n x y) : Prop :=
  match p with
  | .single f => C.we f
  | .cons f _ p' => C.we f ∧ p'.AllWe

/-- Predicate that every generating morphism in a `RawBar` chain lies in `C.we`. -/
def RawBar.AllWe {C : RelCat.{u}} {n : ℕ} {x y : C.Obj} (p : RawBar C n x y) : Prop :=
  match p with
  | .nil _ => True
  | .ne p' => p'.AllWe

/-- Morphisms of `F^{n + 1} C`. -/
def BarHom (C : RelCat.{u}) (n : ℕ) (x y : C.Obj) : Type u :=
  Quot (@RawBarStep.{u} C n x y)

/-- Composition in `F^{n + 1} C`. -/
def BarHom.comp {C : RelCat.{u}} {n : ℕ} {x y z : C.Obj} :
    BarHom C n x y → BarHom C n y z → BarHom C n x z :=
  let rec appLeft {a b c : C.Obj} {p₁ p₂ : RawBarNE C n a b}
      (h : RawBarNEStep p₁ p₂) (q : RawBarNE C n b c) :
      RawBarNEStep (p₁.appendAt 0 q) (p₂.appendAt 0 q) :=
    match h with
    | .tail_id f r =>
      @Eq.subst _ (fun t => RawBarNEStep (.cons f r (.cons (𝟙 _) 0 q)) (.cons f t q)) _ _
        (min_eq_right (Fin.zero_le r)) (RawBarNEStep.mid_id f r 0 q)
    | .mid_id f r₁ r₂ rest => .mid_id f r₁ r₂ (rest.appendAt 0 q)
    | .cong_tail f r h' => .cong_tail f r (appLeft h' q)
  let rec appRight {a b c : C.Obj} (p : RawBarNE C n a b) {q₁ q₂ : RawBarNE C n b c}
      (h : RawBarNEStep q₁ q₂) : RawBarNEStep (p.appendAt 0 q₁) (p.appendAt 0 q₂) :=
    match p with
    | .single f => .cong_tail f 0 h
    | .cons f r p' => .cong_tail f r (appRight p' h)
  let rec appSingleId {a b : C.Obj} (p : RawBarNE C n a b) :
      RawBarNEStep (p.appendAt 0 (.single (𝟙 b))) p :=
    match p with
    | .single f => .tail_id f 0
    | .cons f r p' => .cong_tail f r (appSingleId p')
  let rec appHeadId {a b c : C.Obj} (p : RawBarNE C n a b) (r : Fin (n + 1))
      (q : RawBarNE C n b c) : RawBarNEStep (p.appendAt 0 (.cons (𝟙 b) r q)) (p.appendAt 0 q) :=
    match p with
    | .single f =>
      @Eq.subst _ (fun t => RawBarNEStep (.cons f 0 (.cons (𝟙 _) r q)) (.cons f t q)) _ _
        (min_eq_left (Fin.zero_le r)) (RawBarNEStep.mid_id f 0 r q)
    | .cons f s p' => .cong_tail f s (appHeadId p' r q)
  Quot.lift
    (fun p =>
      Quot.lift (fun q => Quot.mk _ (p.comp q)) fun q₁ q₂ hq =>
        match x, y, p with
        | _, _, .nil _ => Quot.sound hq
        | _, _, .ne p' =>
          match y, z, q₁, q₂, hq with
          | _, _, _, _, .single_id _ => Quot.sound (.of_ne (appSingleId p'))
          | _, _, _, _, .head_id r rest => Quot.sound (.of_ne (appHeadId p' r rest))
          | _, _, _, _, .of_ne hs => Quot.sound (.of_ne (appRight p' hs)))
    fun p₁ p₂ hp =>
      funext (Quot.ind fun q =>
        match y, z, q with
        | _, _, .nil _ =>
          match x, y, p₁, p₂, hp with
          | _, _, _, _, .single_id a => Quot.sound (.single_id a)
          | _, _, _, _, .head_id r rest => Quot.sound (.head_id r rest)
          | _, _, _, _, .of_ne hs => Quot.sound (.of_ne hs)
        | _, _, .ne q' =>
          match x, y, p₁, p₂, hp with
          | _, _, _, _, .single_id _ => Quot.sound (.head_id 0 q')
          | _, _, _, _, .head_id r rest => Quot.sound (.head_id r (rest.appendAt 0 q'))
          | _, _, _, _, .of_ne hs => Quot.sound (.of_ne (appLeft hs q')))

/-- The degree-`n` relative category `(F^{n + 1} C, F^{n + 1} W)` of the standard resolution. -/
def barRelCat (C : RelCat.{u}) (n : ℕ) : RelCat.{u} :=
  let rec appAssoc {w x y z : C.Obj} (p : RawBarNE C n w x) (q : RawBarNE C n x y)
      (r : RawBarNE C n y z) : (p.appendAt 0 q).appendAt 0 r = p.appendAt 0 (q.appendAt 0 r) :=
    match p with
    | .single _ => rfl
    | .cons f s p' => congrArg (RawBarNE.cons f s) (appAssoc p' q r)
  let rec allWeApp {x y z : C.Obj} (p : RawBarNE C n x y) (q : RawBarNE C n y z)
      (hp : p.AllWe) (hq : q.AllWe) : (p.appendAt 0 q).AllWe :=
    match p, hp with
    | .single _, hp => ⟨hp, hq⟩
    | .cons _ _ p', hp => ⟨hp.1, allWeApp p' q hp.2 hq⟩
  { Obj := C.Obj
    cat :=
      { Hom := BarHom C n
        id := fun x => Quot.mk _ (.nil x)
        comp := BarHom.comp
        id_comp := Quot.ind fun _ => rfl
        comp_id := Quot.ind fun p =>
          match p with
          | .nil _ => rfl
          | .ne _ => rfl
        assoc := Quot.ind fun p => Quot.ind fun q => Quot.ind fun r =>
          match p, q, r with
          | .nil _, _, _ => rfl
          | .ne _, .nil _, _ => rfl
          | .ne _, .ne _, .nil _ => rfl
          | .ne p, .ne q, .ne r =>
            congrArg (fun t => Quot.mk (@RawBarStep.{u} C n _ _) (.ne t)) (appAssoc p q r) }
    we := fun _ _ f => ∃ c : RawBar C n _ _, c.AllWe ∧ Quot.mk _ c = f
    we_id := fun x => ⟨.nil x, trivial, rfl⟩
    we_comp := fun ⟨c₁, h₁, e₁⟩ ⟨c₂, h₂, e₂⟩ =>
      ⟨c₁.comp c₂,
        match c₁, c₂, h₁, h₂ with
        | .nil _, _, _, h₂ => h₂
        | .ne _, .nil _, h₁, _ => h₁
        | .ne p₁, .ne p₂, h₁, h₂ => allWeApp p₁ p₂ h₁ h₂,
        e₁ ▸ e₂ ▸ rfl⟩ }

/-- Lower adjoint of `θ : Fin (k + 1) →o Fin (n + 1)` on separator levels: least `r` with
`l ≤ θ r`, or `⊤` (meaning composition in `C`) if `θ (Fin.last k) < l`. -/
def sepPullAux {n : ℕ} (l : Fin (n + 1)) (k : ℕ) :
    (Fin (k + 1) →o Fin (n + 1)) → WithTop (Fin (k + 1)) :=
  match k with
  | 0 => fun θ => if l ≤ θ 0 then ((0 : Fin 1) : WithTop (Fin 1)) else ⊤
  | k' + 1 => fun θ =>
    if l ≤ θ 0 then ((0 : Fin (k' + 2)) : WithTop (Fin (k' + 2)))
    else (sepPullAux l k' (θ.comp ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩)).map Fin.succ

/-- Lower adjoint of `θ : [m] ⟶ [n]` on separator levels. -/
def sepPull {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (l : Fin (n + 1)) :
    WithTop (Fin (m + 1)) :=
  sepPullAux l m θ.toOrderHom

/-- Precompose the leading morphism of a `RawBarNE` chain with `g : w ⟶ x`. -/
def RawBarNE.precomp {C : RelCat.{u}} {n : ℕ} {w x y : C.Obj} (g : w ⟶ x)
    (p : RawBarNE C n x y) : RawBarNE C n w y :=
  match p with
  | .single f => .single (g ≫ f)
  | .cons f r p' => .cons (g ≫ f) r p'

/-- Join `f : x ⟶ y` with a chain along an optional separator in `WithTop (Fin (m + 1))`. -/
def RawBarNE.joinTop {C : RelCat.{u}} {m : ℕ} {x y z : C.Obj} (f : x ⟶ y)
    (o : WithTop (Fin (m + 1))) (q : RawBarNE C m y z) : RawBarNE C m x z :=
  match o with
  | ⊤ => q.precomp f
  | (s : Fin (m + 1)) => .cons f s q

/-- Simplicial action of `θ : [m] ⟶ [n]` on non-empty chains. -/
def RawBarNE.pull {C : RelCat.{u}} {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
    {x y : C.Obj} (p : RawBarNE C n x y) : RawBarNE C m x y :=
  match p with
  | .single f => .single f
  | .cons f l p' => RawBarNE.joinTop f (sepPull θ l) (p'.pull θ)

/-- Simplicial action of `θ : [m] ⟶ [n]` on `RawBar`. -/
def RawBar.pull {C : RelCat.{u}} {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) :
    ∀ {x y : C.Obj}, RawBar C n x y → RawBar C m x y
  | _, _, .nil x => .nil x
  | _, _, .ne p' => .ne (p'.pull θ)

/-- Simplicial structure map `(F^{n + 1} C, F^{n + 1} W) ⟶ (F^{m + 1} C, F^{m + 1} W)` along
`θ : [m] ⟶ [n]`. -/
noncomputable def barSimpMap (C : RelCat.{u}) {m n : ℕ}
    (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) : barRelCat C n ⟶ barRelCat C m :=
  have spec : ∀ {n' : ℕ} (l : Fin (n' + 1)) (k : ℕ) (φ : Fin (k + 1) →o Fin (n' + 1))
      (r : Fin (k + 1)), sepPullAux l k φ ≤ (r : WithTop (Fin (k + 1))) ↔ l ≤ φ r :=
    fun {n'} l k =>
      Nat.recOn k
        (fun φ r =>
          (Fin.eq_zero r) ▸
            show (if l ≤ φ 0 then ((0 : Fin 1) : WithTop (Fin 1)) else ⊤) ≤
                ((0 : Fin 1) : WithTop (Fin 1)) ↔ l ≤ φ 0 from
              if h : l ≤ φ 0 then (if_pos h).symm ▸ ⟨fun _ => h, fun _ => le_refl _⟩
              else (if_neg h).symm ▸
                ⟨fun hle => False.elim (WithTop.not_top_le_coe (0 : Fin 1) hle),
                  fun hle => False.elim (h hle)⟩)
        (fun k' ih φ r =>
          let φ' : Fin (k' + 1) →o Fin (n' + 1) :=
            φ.comp ⟨Fin.succ, fun _ _ hle => Fin.succ_le_succ_iff.2 hle⟩
          show (if l ≤ φ 0 then ((0 : Fin (k' + 2)) : WithTop (Fin (k' + 2)))
                else (sepPullAux l k' φ').map Fin.succ) ≤
                (r : WithTop (Fin (k' + 2))) ↔ l ≤ φ r from
            if h : l ≤ φ 0 then
              (if_pos h).symm ▸
                ⟨fun _ => le_trans h (φ.monotone (Fin.zero_le r)),
                  fun _ => WithTop.coe_le_coe.2 (Fin.zero_le r)⟩
            else
              (if_neg h).symm ▸
                Fin.cases
                  (motive := fun r : Fin (k' + 2) =>
                    (sepPullAux l k' φ').map Fin.succ ≤ (r : WithTop (Fin (k' + 2))) ↔ l ≤ φ r)
                  ⟨@WithTop.recTopCoe (Fin (k' + 1))
                      (fun o => o.map Fin.succ ≤ ((0 : Fin (k' + 2)) : WithTop (Fin (k' + 2))) →
                        l ≤ φ 0)
                      (fun hle => False.elim (WithTop.not_top_le_coe (0 : Fin (k' + 2)) hle))
                      (fun s hle =>
                        False.elim (not_le_of_gt (Fin.succ_pos s) (WithTop.coe_le_coe.1 hle)))
                      (sepPullAux l k' φ'),
                    fun hle => False.elim (h hle)⟩
                  (fun r₀ =>
                    Iff.trans
                      (@WithTop.recTopCoe (Fin (k' + 1))
                        (fun o => o.map Fin.succ ≤ (r₀.succ : WithTop (Fin (k' + 2))) ↔
                          o ≤ (r₀ : WithTop (Fin (k' + 1))))
                        ⟨fun hle => False.elim (WithTop.not_top_le_coe r₀.succ hle),
                          fun hle => False.elim (WithTop.not_top_le_coe r₀ hle)⟩
                        (fun _ => Iff.trans WithTop.coe_le_coe
                          (Iff.trans Fin.succ_le_succ_iff WithTop.coe_le_coe.symm))
                        (sepPullAux l k' φ'))
                      (ih φ' r₀))
                  r)
  have wtExt : ∀ {o₁ o₂ : WithTop (Fin (m + 1))},
      (∀ r : Fin (m + 1), o₁ ≤ (r : WithTop (Fin (m + 1))) ↔ o₂ ≤ (r : WithTop (Fin (m + 1)))) →
        o₁ = o₂ := fun {o₁ o₂} h =>
    match o₁, o₂ with
    | ⊤, ⊤ => rfl
    | (r : Fin (m + 1)), ⊤ => False.elim (WithTop.not_top_le_coe r ((h r).1 (le_refl _)))
    | ⊤, (r : Fin (m + 1)) => False.elim (WithTop.not_top_le_coe r ((h r).2 (le_refl _)))
    | (r₁ : Fin (m + 1)), (r₂ : Fin (m + 1)) =>
      congrArg (fun s : Fin (m + 1) => (s : WithTop (Fin (m + 1))))
        (le_antisymm (WithTop.coe_le_coe.1 ((h r₂).2 (le_refl _)))
          (WithTop.coe_le_coe.1 ((h r₁).1 (le_refl _))))
  have hZero : sepPull θ 0 = ((0 : Fin (m + 1)) : WithTop (Fin (m + 1))) :=
    wtExt fun r => Iff.trans (spec 0 m θ.toOrderHom r)
      ⟨fun _ => WithTop.coe_le_coe.2 (Fin.zero_le r), fun _ => Fin.zero_le _⟩
  have hMin : ∀ l₁ l₂ : Fin (n + 1),
      sepPull θ (min l₁ l₂) = min (sepPull θ l₁) (sepPull θ l₂) := fun l₁ l₂ =>
    wtExt fun r =>
      Iff.trans (spec (min l₁ l₂) m θ.toOrderHom r)
        (Iff.trans min_le_iff
          (Iff.trans
            (or_congr (spec l₁ m θ.toOrderHom r).symm (spec l₂ m θ.toOrderHom r).symm)
            min_le_iff.symm))
  have preId : ∀ {a b : C.Obj} (q : RawBarNE C m a b), q.precomp (𝟙 a) = q := fun q =>
    match q with
    | .single f => congrArg RawBarNE.single (Category.id_comp f)
    | .cons f s q' => congrArg (fun k => RawBarNE.cons k s q') (Category.id_comp f)
  have stepPre : ∀ {a b c : C.Obj} (g : a ⟶ b) {c₁ c₂ : RawBarNE C m b c},
      RawBarNEStep c₁ c₂ → RawBarNEStep (c₁.precomp g) (c₂.precomp g) := fun {_ _ _} g {_ _} hs =>
    match hs with
    | RawBarNEStep.tail_id f s => RawBarNEStep.tail_id (g ≫ f) s
    | RawBarNEStep.mid_id f s₁ s₂ rest => RawBarNEStep.mid_id (g ≫ f) s₁ s₂ rest
    | RawBarNEStep.cong_tail f s hs' => RawBarNEStep.cong_tail (g ≫ f) s hs'
  have eqvMap : ∀ {a b c d : C.Obj} (Φ : RawBarNE C m a b → RawBarNE C m c d),
      (∀ {u v : RawBarNE C m a b}, RawBarNEStep u v → RawBarNEStep (Φ u) (Φ v)) →
        ∀ {u v : RawBarNE C m a b}, Relation.EqvGen (@RawBarNEStep.{u} C m a b) u v →
          Relation.EqvGen (@RawBarNEStep.{u} C m c d) (Φ u) (Φ v) :=
    fun {_ _ _ _} Φ hΦ {u v} h =>
      @Relation.EqvGen.rec _ (@RawBarNEStep.{u} C m _ _)
        (fun u v _ => Relation.EqvGen (@RawBarNEStep.{u} C m _ _) (Φ u) (Φ v))
        (fun _ _ hs => Relation.EqvGen.rel _ _ (hΦ hs))
        (fun _ => Relation.EqvGen.refl _)
        (fun _ _ _ ih => Relation.EqvGen.symm _ _ ih)
        (fun _ _ _ _ _ ih₁ ih₂ => Relation.EqvGen.trans _ _ _ ih₁ ih₂)
        u v h
  have pullStep : ∀ {a b : C.Obj} {c₁ c₂ : RawBarNE C n a b}, RawBarNEStep c₁ c₂ →
      Relation.EqvGen (@RawBarNEStep.{u} C m a b) (c₁.pull θ) (c₂.pull θ) := fun {_ _ _ _} hs =>
    @RawBarNEStep.rec C n
      (fun {a b} c₁ c₂ _ => Relation.EqvGen (@RawBarNEStep.{u} C m a b) (c₁.pull θ) (c₂.pull θ))
      (fun f r =>
        @WithTop.recTopCoe (Fin (m + 1))
          (fun o => Relation.EqvGen RawBarNEStep
            (RawBarNE.joinTop f o (.single (𝟙 _))) (.single f))
          (have he : RawBarNE.single (f ≫ 𝟙 _) = RawBarNE.single f :=
            congrArg RawBarNE.single (Category.comp_id f)
          he ▸ Relation.EqvGen.refl (RawBarNE.single (f ≫ 𝟙 _)))
          (fun s => Relation.EqvGen.rel _ _ (RawBarNEStep.tail_id f s))
          (sepPull θ r))
      (fun f r₁ r₂ rest =>
        show Relation.EqvGen RawBarNEStep
            (RawBarNE.joinTop f (sepPull θ r₁)
              (RawBarNE.joinTop (𝟙 _) (sepPull θ r₂) (rest.pull θ)))
            (RawBarNE.joinTop f (sepPull θ (min r₁ r₂)) (rest.pull θ)) from
          (hMin r₁ r₂).symm ▸
            @WithTop.recTopCoe (Fin (m + 1))
              (fun o₁ => ∀ o₂ : WithTop (Fin (m + 1)),
                Relation.EqvGen RawBarNEStep
                  (RawBarNE.joinTop f o₁ (RawBarNE.joinTop (𝟙 _) o₂ (rest.pull θ)))
                  (RawBarNE.joinTop f (min o₁ o₂) (rest.pull θ)))
              (fun o₂ =>
                @WithTop.recTopCoe (Fin (m + 1))
                  (fun o₂ => Relation.EqvGen RawBarNEStep
                    ((RawBarNE.joinTop (𝟙 _) o₂ (rest.pull θ)).precomp f)
                    (RawBarNE.joinTop f (min ⊤ o₂) (rest.pull θ)))
                  (have he : ((rest.pull θ).precomp (𝟙 _)).precomp f =
                      (rest.pull θ).precomp f :=
                    congrArg (RawBarNE.precomp f) (preId (rest.pull θ))
                  show Relation.EqvGen RawBarNEStep (((rest.pull θ).precomp (𝟙 _)).precomp f)
                      ((rest.pull θ).precomp f) from
                    he ▸ Relation.EqvGen.refl _)
                  (fun s₂ =>
                    have he : RawBarNE.cons (f ≫ 𝟙 _) s₂ (rest.pull θ) =
                        RawBarNE.cons f s₂ (rest.pull θ) :=
                      congrArg (fun k => RawBarNE.cons k s₂ (rest.pull θ)) (Category.comp_id f)
                    show Relation.EqvGen RawBarNEStep
                        (RawBarNE.cons (f ≫ 𝟙 _) s₂ (rest.pull θ))
                        (RawBarNE.cons f s₂ (rest.pull θ)) from
                      he ▸ Relation.EqvGen.refl _)
                  o₂)
              (fun s₁ o₂ =>
                @WithTop.recTopCoe (Fin (m + 1))
                  (fun o₂ => Relation.EqvGen RawBarNEStep
                    (RawBarNE.cons f s₁ (RawBarNE.joinTop (𝟙 _) o₂ (rest.pull θ)))
                    (RawBarNE.joinTop f (min (s₁ : WithTop (Fin (m + 1))) o₂) (rest.pull θ)))
                  (have he : RawBarNE.cons f s₁ ((rest.pull θ).precomp (𝟙 _)) =
                      RawBarNE.cons f s₁ (rest.pull θ) :=
                    congrArg (RawBarNE.cons f s₁) (preId (rest.pull θ))
                  show Relation.EqvGen RawBarNEStep
                      (RawBarNE.cons f s₁ ((rest.pull θ).precomp (𝟙 _)))
                      (RawBarNE.cons f s₁ (rest.pull θ)) from
                    he ▸ Relation.EqvGen.refl _)
                  (fun s₂ => Relation.EqvGen.rel _ _ (RawBarNEStep.mid_id f s₁ s₂ (rest.pull θ)))
                  o₂)
              (sepPull θ r₁) (sepPull θ r₂))
      (fun {_ _ _} f r {c₁ c₂} _ ih =>
        @WithTop.recTopCoe (Fin (m + 1))
          (fun o => Relation.EqvGen RawBarNEStep
            (RawBarNE.joinTop f o (c₁.pull θ)) (RawBarNE.joinTop f o (c₂.pull θ)))
          (eqvMap (RawBarNE.precomp f) (stepPre f) ih)
          (fun s => eqvMap (RawBarNE.cons f s) (RawBarNEStep.cong_tail f s) ih)
          (sepPull θ r))
      _ _ _ _ hs
  let rec pullApp {a b c : C.Obj} (p : RawBarNE C n a b) (q : RawBarNE C n b c) :
      (p.appendAt 0 q).pull θ = (p.pull θ).appendAt 0 (q.pull θ) :=
    match p with
    | .single f =>
      show RawBarNE.joinTop f (sepPull θ 0) (q.pull θ) = .cons f 0 (q.pull θ) from
        hZero.symm ▸ rfl
    | .cons f l p' =>
      show RawBarNE.joinTop f (sepPull θ l) ((p'.appendAt 0 q).pull θ) =
          (RawBarNE.joinTop f (sepPull θ l) (p'.pull θ)).appendAt 0 (q.pull θ) from
        Eq.trans (congrArg (RawBarNE.joinTop f (sepPull θ l)) (pullApp p' q))
          (@WithTop.recTopCoe (Fin (m + 1))
            (fun o => RawBarNE.joinTop f o ((p'.pull θ).appendAt 0 (q.pull θ)) =
              (RawBarNE.joinTop f o (p'.pull θ)).appendAt 0 (q.pull θ))
            (match p'.pull θ with
            | .single _ => rfl
            | .cons _ _ _ => rfl)
            (fun _ => rfl)
            (sepPull θ l))
  have preWe : ∀ {a b c : C.Obj} {g : a ⟶ b}, C.we g → ∀ q : RawBarNE C m b c,
      q.AllWe → (q.precomp g).AllWe := fun hg q hq =>
    match q, hq with
    | .single _, hq => C.we_comp hg hq
    | .cons _ _ _, hq => ⟨C.we_comp hg hq.1, hq.2⟩
  let rec pullWe {a b : C.Obj} (p : RawBarNE C n a b) (hp : p.AllWe) : (p.pull θ).AllWe :=
    match p, hp with
    | .single _, hp => hp
    | .cons f l p', hp =>
      show (RawBarNE.joinTop f (sepPull θ l) (p'.pull θ)).AllWe from
        match sepPull θ l with
        | ⊤ => preWe hp.1 (p'.pull θ) (pullWe p' hp.2)
        | (_ : Fin (m + 1)) => ⟨hp.1, pullWe p' hp.2⟩
  let mapBar : ∀ {a b : C.Obj}, BarHom C n a b → BarHom C m a b := fun {a b} =>
    Quot.lift (fun p => Quot.mk _ (p.pull θ)) fun p₁ p₂ hp =>
      match a, b, p₁, p₂, hp with
      | _, _, _, _, .single_id x => Quot.sound (.single_id x)
      | _, _, _, _, .head_id r rest =>
        show Quot.mk RawBarStep (.ne (RawBarNE.joinTop (𝟙 _) (sepPull θ r) (rest.pull θ))) =
            Quot.mk RawBarStep (.ne (rest.pull θ)) from
          match sepPull θ r with
          | ⊤ =>
            congrArg (fun q => Quot.mk (@RawBarStep.{u} C m _ _) (.ne q)) (preId (rest.pull θ))
          | (s : Fin (m + 1)) => Quot.sound (.head_id s (rest.pull θ))
      | _, _, _, _, .of_ne hs =>
        @Relation.EqvGen.rec _ (@RawBarNEStep.{u} C m _ _)
          (fun u v _ =>
            Quot.mk (@RawBarStep.{u} C m _ _) (.ne u) =
              Quot.mk (@RawBarStep.{u} C m _ _) (.ne v))
          (fun _ _ h => Quot.sound (.of_ne h))
          (fun _ => rfl)
          (fun _ _ _ ih => ih.symm)
          (fun _ _ _ _ _ ih₁ ih₂ => Eq.trans ih₁ ih₂)
          _ _ (pullStep hs)
  { toFunctor :=
      { obj := fun x => x
        map := mapBar
        map_id := fun _ => rfl
        map_comp := fun {a b c} => Quot.ind fun p => Quot.ind fun q =>
          match a, b, p with
          | _, _, .nil _ => rfl
          | _, _, .ne p' =>
            match b, c, q with
            | _, _, .nil _ => rfl
            | _, _, .ne q' =>
              congrArg (fun t => Quot.mk (@RawBarStep.{u} C m _ _) (.ne t)) (pullApp p' q') }
    map_we := fun {a b _} ⟨c, hc, ec⟩ =>
      ⟨c.pull θ,
        match a, b, c, hc with
        | _, _, .nil _, _ => trivial
        | _, _, .ne p, hc => pullWe p hc,
        congrArg mapBar ec⟩ }

/-- Functorial action of `F : C ⟶ D` on `RawBarNE`. -/
def RawBarNE.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {n : ℕ} {x y : C.Obj}
    (p : RawBarNE C n x y) : RawBarNE D n (F.toFunctor.obj x) (F.toFunctor.obj y) :=
  match p with
  | .single f => .single (F.toFunctor.map f)
  | .cons f r p' => .cons (F.toFunctor.map f) r (p'.mapRel F)

/-- Functorial action of `F : C ⟶ D` on `barRelCat _ n`. -/
def barRelMap {C D : RelCat.{u}} (F : C ⟶ D) (n : ℕ) :
    barRelCat C n ⟶ barRelCat D n :=
  let rec mapStep {a b : C.Obj} {c₁ c₂ : RawBarNE C n a b} (hs : RawBarNEStep c₁ c₂) :
      RawBarNEStep (c₁.mapRel F) (c₂.mapRel F) :=
    match hs with
    | .tail_id f r =>
      show RawBarNEStep (.cons (F.toFunctor.map f) r (.single (F.toFunctor.map (𝟙 b))))
          (.single (F.toFunctor.map f)) from
        (F.toFunctor.map_id b).symm ▸ RawBarNEStep.tail_id (F.toFunctor.map f) r
    | .mid_id f r₁ r₂ rest =>
      show RawBarNEStep (.cons (F.toFunctor.map f) r₁
          (.cons (F.toFunctor.map (𝟙 _)) r₂ (rest.mapRel F)))
          (.cons (F.toFunctor.map f) (min r₁ r₂) (rest.mapRel F)) from
        (F.toFunctor.map_id _).symm ▸ RawBarNEStep.mid_id (F.toFunctor.map f) r₁ r₂ (rest.mapRel F)
    | .cong_tail f r hs' => .cong_tail (F.toFunctor.map f) r (mapStep hs')
  let rec mapApp {a b c : C.Obj} (p : RawBarNE C n a b) (q : RawBarNE C n b c) :
      (p.appendAt 0 q).mapRel F = (p.mapRel F).appendAt 0 (q.mapRel F) :=
    match p with
    | .single _ => rfl
    | .cons f r p' => congrArg (RawBarNE.cons (F.toFunctor.map f) r) (mapApp p' q)
  let rec mapWe {a b : C.Obj} (p : RawBarNE C n a b) (hp : p.AllWe) : (p.mapRel F).AllWe :=
    match p, hp with
    | .single _, hp => F.map_we hp
    | .cons _ _ p', hp => ⟨F.map_we hp.1, mapWe p' hp.2⟩
  let mapRaw : ∀ {a b : C.Obj},
      RawBar C n a b → RawBar D n (F.toFunctor.obj a) (F.toFunctor.obj b)
    | _, _, .nil x => .nil (F.toFunctor.obj x)
    | _, _, .ne p => .ne (p.mapRel F)
  let mapBar : ∀ {a b : C.Obj},
      BarHom C n a b → BarHom D n (F.toFunctor.obj a) (F.toFunctor.obj b) := fun {a b} =>
    Quot.lift (fun p => Quot.mk _ (mapRaw p)) fun p₁ p₂ hp =>
      match a, b, p₁, p₂, hp with
      | _, _, _, _, .single_id x =>
        show Quot.mk RawBarStep (.ne (.single (F.toFunctor.map (𝟙 x)))) =
            Quot.mk RawBarStep (.nil (F.toFunctor.obj x)) from
          (F.toFunctor.map_id x).symm ▸ Quot.sound (.single_id (F.toFunctor.obj x))
      | _, _, _, _, .head_id r rest =>
        show Quot.mk RawBarStep (.ne (.cons (F.toFunctor.map (𝟙 _)) r (rest.mapRel F))) =
            Quot.mk RawBarStep (.ne (rest.mapRel F)) from
          (F.toFunctor.map_id _).symm ▸ Quot.sound (.head_id r (rest.mapRel F))
      | _, _, _, _, .of_ne hs => Quot.sound (.of_ne (mapStep hs))
  { toFunctor :=
      { obj := F.toFunctor.obj
        map := mapBar
        map_id := fun _ => rfl
        map_comp := fun {a b c} => Quot.ind fun p => Quot.ind fun q =>
          match a, b, p with
          | _, _, .nil _ => rfl
          | _, _, .ne p' =>
            match b, c, q with
            | _, _, .nil _ => rfl
            | _, _, .ne q' =>
              congrArg (fun t => Quot.mk (@RawBarStep.{u} D n _ _) (.ne t)) (mapApp p' q') }
    map_we := fun {a b _} ⟨c, hc, ec⟩ =>
      ⟨mapRaw c,
        match a, b, c, hc with
        | _, _, .nil _, _ => trivial
        | _, _, .ne p, hc => mapWe p hc,
        congrArg mapBar ec⟩ }

/-- Formal zigzags generating Gabriel-Zisman localization `R[W⁻¹]` on object type `R.Obj`. -/
inductive LocZig (R : RelCat.{u}) : R.Obj → R.Obj → Type u where
  | nil (x : R.Obj) : LocZig R x x
  | fwd {x y z : R.Obj} (f : x ⟶ y) (rest : LocZig R y z) : LocZig R x z
  | bwd {x y z : R.Obj} (w : y ⟶ x) (hw : R.we w) (rest : LocZig R y z) : LocZig R x z

/-- Concatenation of formal zigzags. -/
def LocZig.append {R : RelCat.{u}} {x y z : R.Obj}
    (p : LocZig R x y) (q : LocZig R y z) : LocZig R x z :=
  match p with
  | .nil _ => q
  | .fwd f p' => .fwd f (p'.append q)
  | .bwd w hw p' => .bwd w hw (p'.append q)

/-- Elementary relations presenting the Gabriel-Zisman localization `R[W⁻¹]`. -/
inductive LocStep {R : RelCat.{u}} :
    ∀ {x y : R.Obj}, LocZig R x y → LocZig R x y → Prop where
  | fwd_id {x y : R.Obj} (p : LocZig R x y) : LocStep (.fwd (𝟙 x) p) p
  | fwd_comp {w x y z : R.Obj} (f : w ⟶ x) (g : x ⟶ y) (p : LocZig R y z) :
      LocStep (.fwd f (.fwd g p)) (.fwd (f ≫ g) p)
  | fwd_bwd {x y z : R.Obj} (w : x ⟶ y) (hw : R.we w) (p : LocZig R x z) :
      LocStep (.fwd w (.bwd w hw p)) p
  | bwd_fwd {x y z : R.Obj} (w : y ⟶ x) (hw : R.we w) (p : LocZig R x z) :
      LocStep (.bwd w hw (.fwd w p)) p
  | cong_fwd {x y z : R.Obj} (f : x ⟶ y) {p₁ p₂ : LocZig R y z} (h : LocStep p₁ p₂) :
      LocStep (.fwd f p₁) (.fwd f p₂)
  | cong_bwd {x y z : R.Obj} (w : y ⟶ x) (hw : R.we w) {p₁ p₂ : LocZig R y z}
      (h : LocStep p₁ p₂) : LocStep (.bwd w hw p₁) (.bwd w hw p₂)

/-- Morphisms in the localized category `R[W⁻¹]`. -/
def LocHom (R : RelCat.{u}) (x y : R.Obj) : Type u :=
  Quot (@LocStep.{u} R x y)

/-- Composition in `R[W⁻¹]`. -/
def LocHom.comp {R : RelCat.{u}} {x y z : R.Obj} :
    LocHom R x y → LocHom R y z → LocHom R x z :=
  let rec stepLeft {a b c : R.Obj} {p₁ p₂ : LocZig R a b} (h : LocStep p₁ p₂)
      (q : LocZig R b c) : LocStep (p₁.append q) (p₂.append q) :=
    match h with
    | .fwd_id p => .fwd_id (p.append q)
    | .fwd_comp f g p => .fwd_comp f g (p.append q)
    | .fwd_bwd w hw p => .fwd_bwd w hw (p.append q)
    | .bwd_fwd w hw p => .bwd_fwd w hw (p.append q)
    | .cong_fwd f h' => .cong_fwd f (stepLeft h' q)
    | .cong_bwd w hw h' => .cong_bwd w hw (stepLeft h' q)
  let rec stepRight {a b c : R.Obj} (p : LocZig R a b) {q₁ q₂ : LocZig R b c}
      (h : LocStep q₁ q₂) : LocStep (p.append q₁) (p.append q₂) :=
    match a, b, p with
    | _, _, .nil _ => h
    | _, _, .fwd f p' => .cong_fwd f (stepRight p' h)
    | _, _, .bwd w hw p' => .cong_bwd w hw (stepRight p' h)
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (p.append q)) fun _ _ hq =>
      Quot.sound (stepRight p hq))
    fun _ _ hp => funext (Quot.ind fun q => Quot.sound (stepLeft hp q))

/-- Action of a relative functor `F : R ⟶ S` on `LocZig`. -/
def LocZig.mapRel {R S : RelCat.{u}} (F : R ⟶ S) {x y : R.Obj}
    (p : LocZig R x y) : LocZig S (F.toFunctor.obj x) (F.toFunctor.obj y) :=
  match p with
  | .nil x => .nil (F.toFunctor.obj x)
  | .fwd f p' => .fwd (F.toFunctor.map f) (p'.mapRel F)
  | .bwd w hw p' => .bwd (F.toFunctor.map w) (F.map_we hw) (p'.mapRel F)

/-- Induced map `LocHom R x y → LocHom S (F x) (F y)` for `F : R ⟶ S`. -/
def LocHom.mapRel {R S : RelCat.{u}} (F : R ⟶ S) {x y : R.Obj} :
    LocHom R x y → LocHom S (F.toFunctor.obj x) (F.toFunctor.obj y) :=
  let rec mapStep {a b : R.Obj} {p₁ p₂ : LocZig R a b} (h : LocStep p₁ p₂) :
      LocStep (p₁.mapRel F) (p₂.mapRel F) :=
    match h with
    | .fwd_id p =>
      show LocStep (.fwd (F.toFunctor.map (𝟙 a)) (p.mapRel F)) (p.mapRel F) from
        (F.toFunctor.map_id a).symm ▸ LocStep.fwd_id (p.mapRel F)
    | .fwd_comp f g p =>
      show LocStep (.fwd (F.toFunctor.map f) (.fwd (F.toFunctor.map g) (p.mapRel F)))
          (.fwd (F.toFunctor.map (f ≫ g)) (p.mapRel F)) from
        (F.toFunctor.map_comp f g).symm ▸
          LocStep.fwd_comp (F.toFunctor.map f) (F.toFunctor.map g) (p.mapRel F)
    | .fwd_bwd w hw p => .fwd_bwd (F.toFunctor.map w) (F.map_we hw) (p.mapRel F)
    | .bwd_fwd w hw p => .bwd_fwd (F.toFunctor.map w) (F.map_we hw) (p.mapRel F)
    | .cong_fwd f h' => .cong_fwd (F.toFunctor.map f) (mapStep h')
    | .cong_bwd w hw h' => .cong_bwd (F.toFunctor.map w) (F.map_we hw) (mapStep h')
  Quot.lift (fun p => Quot.mk _ (p.mapRel F)) fun _ _ h => Quot.sound (mapStep h)

/-- Unop a morphism in `SimplexCategoryᵒᵖ` as a morphism `mk (unop n).len ⟶ mk (unop m).len`. -/
def asMkHom {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) :
    SimplexCategory.mk (unop n).len ⟶ SimplexCategory.mk (unop m).len :=
  θ.unop

/-- Dwyer-Kan's standard simplicial localization functor `L : RelCat ⥤ SCat`, defined in degree
`n` by `L(C, W)_n = (F^{n + 1} C)[(F^{n + 1} W)⁻¹]` (Dwyer-Kan 1980a, Sections 2.4 and 4.1). -/
noncomputable def stdSimplicialLocalization : RelCat.{u} ⥤ SCat.{u} :=
  have relFunExt : ∀ {A B : RelCat.{u}} {F G : A ⟶ B}, F.toFunctor = G.toFunctor → F = G :=
    fun {_ _ F G} h =>
      match F, G, h with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have spec : ∀ {n : ℕ} (l : Fin (n + 1)) (k : ℕ) (φ : Fin (k + 1) →o Fin (n + 1))
      (r : Fin (k + 1)), sepPullAux l k φ ≤ (r : WithTop (Fin (k + 1))) ↔ l ≤ φ r :=
    fun {n} l k =>
      Nat.recOn k
        (fun φ r =>
          (Fin.eq_zero r) ▸
            show (if l ≤ φ 0 then ((0 : Fin 1) : WithTop (Fin 1)) else ⊤) ≤
                ((0 : Fin 1) : WithTop (Fin 1)) ↔ l ≤ φ 0 from
              if h : l ≤ φ 0 then (if_pos h).symm ▸ ⟨fun _ => h, fun _ => le_refl _⟩
              else (if_neg h).symm ▸
                ⟨fun hle => False.elim (WithTop.not_top_le_coe (0 : Fin 1) hle),
                  fun hle => False.elim (h hle)⟩)
        (fun k' ih φ r =>
          let φ' : Fin (k' + 1) →o Fin (n + 1) :=
            φ.comp ⟨Fin.succ, fun _ _ hle => Fin.succ_le_succ_iff.2 hle⟩
          show (if l ≤ φ 0 then ((0 : Fin (k' + 2)) : WithTop (Fin (k' + 2)))
                else (sepPullAux l k' φ').map Fin.succ) ≤
                (r : WithTop (Fin (k' + 2))) ↔ l ≤ φ r from
            if h : l ≤ φ 0 then
              (if_pos h).symm ▸
                ⟨fun _ => le_trans h (φ.monotone (Fin.zero_le r)),
                  fun _ => WithTop.coe_le_coe.2 (Fin.zero_le r)⟩
            else
              (if_neg h).symm ▸
                Fin.cases
                  (motive := fun r : Fin (k' + 2) =>
                    (sepPullAux l k' φ').map Fin.succ ≤ (r : WithTop (Fin (k' + 2))) ↔ l ≤ φ r)
                  ⟨@WithTop.recTopCoe (Fin (k' + 1))
                      (fun o => o.map Fin.succ ≤ ((0 : Fin (k' + 2)) : WithTop (Fin (k' + 2))) →
                        l ≤ φ 0)
                      (fun hle => False.elim (WithTop.not_top_le_coe (0 : Fin (k' + 2)) hle))
                      (fun s hle =>
                        False.elim (not_le_of_gt (Fin.succ_pos s) (WithTop.coe_le_coe.1 hle)))
                      (sepPullAux l k' φ'),
                    fun hle => False.elim (h hle)⟩
                  (fun r₀ =>
                    Iff.trans
                      (@WithTop.recTopCoe (Fin (k' + 1))
                        (fun o => o.map Fin.succ ≤ (r₀.succ : WithTop (Fin (k' + 2))) ↔
                          o ≤ (r₀ : WithTop (Fin (k' + 1))))
                        ⟨fun hle => False.elim (WithTop.not_top_le_coe r₀.succ hle),
                          fun hle => False.elim (WithTop.not_top_le_coe r₀ hle)⟩
                        (fun _ => Iff.trans WithTop.coe_le_coe
                          (Iff.trans Fin.succ_le_succ_iff WithTop.coe_le_coe.symm))
                        (sepPullAux l k' φ'))
                      (ih φ' r₀))
                  r)
  have wtExt : ∀ {k : ℕ} {o₁ o₂ : WithTop (Fin (k + 1))},
      (∀ r : Fin (k + 1), o₁ ≤ (r : WithTop (Fin (k + 1))) ↔ o₂ ≤ (r : WithTop (Fin (k + 1)))) →
        o₁ = o₂ := fun {k o₁ o₂} h =>
    match o₁, o₂ with
    | ⊤, ⊤ => rfl
    | (r : Fin (k + 1)), ⊤ => False.elim (WithTop.not_top_le_coe r ((h r).1 (le_refl _)))
    | ⊤, (r : Fin (k + 1)) => False.elim (WithTop.not_top_le_coe r ((h r).2 (le_refl _)))
    | (r₁ : Fin (k + 1)), (r₂ : Fin (k + 1)) =>
      congrArg (fun s : Fin (k + 1) => (s : WithTop (Fin (k + 1))))
        (le_antisymm (WithTop.coe_le_coe.1 ((h r₂).2 (le_refl _)))
          (WithTop.coe_le_coe.1 ((h r₁).1 (le_refl _))))
  have sepId : ∀ {n : ℕ} (l : Fin (n + 1)),
      sepPull (𝟙 (SimplexCategory.mk n)) l = (l : WithTop (Fin (n + 1))) := fun l =>
    wtExt fun r => Iff.trans (spec l _ _ r) WithTop.coe_le_coe.symm
  have sepComp : ∀ {k m n : ℕ} (θ₁ : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
      (θ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) (l : Fin (n + 1)),
      sepPull (θ₁ ≫ θ₂) l =
        @WithTop.recTopCoe (Fin (m + 1)) (fun _ => WithTop (Fin (k + 1)))
          ⊤ (fun s => sepPull θ₁ s) (sepPull θ₂ l) := fun {k m _} θ₁ θ₂ l =>
    wtExt fun r =>
      Iff.trans (spec l _ _ r)
        (Iff.trans (spec l _ θ₂.toOrderHom (θ₁.toOrderHom r)).symm
          (@WithTop.recTopCoe (Fin (m + 1))
            (fun o => o ≤ (θ₁.toOrderHom r : WithTop (Fin (m + 1))) ↔
              @WithTop.recTopCoe (Fin (m + 1)) (fun _ => WithTop (Fin (k + 1)))
                ⊤ (fun s => sepPull θ₁ s) o ≤ (r : WithTop (Fin (k + 1))))
            ⟨fun hle => False.elim (WithTop.not_top_le_coe _ hle),
              fun hle => False.elim (WithTop.not_top_le_coe _ hle)⟩
            (fun s => Iff.trans WithTop.coe_le_coe (spec s _ θ₁.toOrderHom r).symm)
            (sepPull θ₂ l)))
  have pullPre : ∀ {C : RelCat.{u}} {m n : ℕ} (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n)
      {a b c : C.Obj} (g : a ⟶ b) (p : RawBarNE C n b c),
      (p.precomp g).pull θ = (p.pull θ).precomp g := fun {C m n} θ {a _ _} g p =>
    @RawBarNE.rec C n (fun b _ p => ∀ (a : C.Obj) (g : a ⟶ b),
        (p.precomp g).pull θ = (p.pull θ).precomp g)
      (fun _ _ _ => rfl)
      (fun f l p' _ _ g =>
        @WithTop.recTopCoe (Fin (m + 1))
          (fun o => RawBarNE.joinTop (g ≫ f) o (p'.pull θ) =
            (RawBarNE.joinTop f o (p'.pull θ)).precomp g)
          (match p'.pull θ with
          | .single h => congrArg RawBarNE.single (Category.assoc g f h)
          | .cons h s q => congrArg (fun k => RawBarNE.cons k s q) (Category.assoc g f h))
          (fun _ => rfl) (sepPull θ l))
      _ _ p a g
  have pullId : ∀ {C : RelCat.{u}} {n : ℕ} {a b : C.Obj} (p : RawBarNE C n a b),
      p.pull (𝟙 (SimplexCategory.mk n)) = p := fun {C n _ _} p =>
    @RawBarNE.rec C n (fun _ _ p => p.pull (𝟙 (SimplexCategory.mk n)) = p)
      (fun _ => rfl)
      (fun f l p' ih =>
        show RawBarNE.joinTop f (sepPull (𝟙 _) l) (p'.pull (𝟙 _)) = .cons f l p' from
          (sepId l).symm ▸ ih.symm ▸ rfl)
      _ _ p
  have pullComp : ∀ {C : RelCat.{u}} {k m n : ℕ}
      (θ₁ : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
      (θ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) {a b : C.Obj} (p : RawBarNE C n a b),
      p.pull (θ₁ ≫ θ₂) = (p.pull θ₂).pull θ₁ := fun {C k m n} θ₁ θ₂ {_ _} p =>
    @RawBarNE.rec C n (fun _ _ p => p.pull (θ₁ ≫ θ₂) = (p.pull θ₂).pull θ₁)
      (fun _ => rfl)
      (fun f l p' ih =>
        Eq.trans (congrArg₂ (RawBarNE.joinTop f) (sepComp θ₁ θ₂ l) ih)
          (@WithTop.recTopCoe (Fin (m + 1))
            (fun o => RawBarNE.joinTop f
                (@WithTop.recTopCoe (Fin (m + 1)) (fun _ => WithTop (Fin (k + 1)))
                  ⊤ (fun s => sepPull θ₁ s) o)
                ((p'.pull θ₂).pull θ₁) =
              (RawBarNE.joinTop f o (p'.pull θ₂)).pull θ₁)
            (Eq.symm (pullPre θ₁ f (p'.pull θ₂)))
            (fun _ => rfl) (sepPull θ₂ l)))
      _ _ p
  have mapPre : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {m : ℕ} {a b c : C.Obj} (f : a ⟶ b)
      (q : RawBarNE C m b c), (q.precomp f).mapRel F = (q.mapRel F).precomp (F.toFunctor.map f) :=
    fun {_ _} F {_ _ _ _} f q =>
      match q with
      | .single h => congrArg RawBarNE.single (F.toFunctor.map_comp f h)
      | .cons h s q' =>
        congrArg (fun k => RawBarNE.cons k s (q'.mapRel F)) (F.toFunctor.map_comp f h)
  have mapPull : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {m n : ℕ}
      (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n) {a b : C.Obj} (p : RawBarNE C n a b),
      (p.pull θ).mapRel F = (p.mapRel F).pull θ := fun {C _} F {m n} θ {_ _} p =>
    @RawBarNE.rec C n (fun _ _ p => (p.pull θ).mapRel F = (p.mapRel F).pull θ)
      (fun _ => rfl)
      (fun f l p' ih =>
        @WithTop.recTopCoe (Fin (m + 1))
          (fun o => (RawBarNE.joinTop f o (p'.pull θ)).mapRel F =
            RawBarNE.joinTop (F.toFunctor.map f) o ((p'.mapRel F).pull θ))
          (Eq.trans (mapPre F f (p'.pull θ))
            (congrArg (RawBarNE.precomp (F.toFunctor.map f)) ih))
          (fun s => congrArg (RawBarNE.cons (F.toFunctor.map f) s) ih)
          (sepPull θ l))
      _ _ p
  have mapNeId : ∀ {C : RelCat.{u}} {n : ℕ} {a b : C.Obj} (p : RawBarNE C n a b),
      p.mapRel (𝟙 C) = p := fun {C n _ _} p =>
    @RawBarNE.rec C n (fun _ _ p => p.mapRel (𝟙 C) = p)
      (fun _ => rfl) (fun f r _ ih => congrArg (RawBarNE.cons f r) ih) _ _ p
  have mapNeComp : ∀ {B C D : RelCat.{u}} (F : B ⟶ C) (G : C ⟶ D) {n : ℕ} {a b : B.Obj}
      (p : RawBarNE B n a b), p.mapRel (F ≫ G) = (p.mapRel F).mapRel G :=
    fun {B _ _} F G {n _ _} p =>
      @RawBarNE.rec B n (fun _ _ p => p.mapRel (F ≫ G) = (p.mapRel F).mapRel G)
        (fun _ => rfl)
        (fun f r _ ih => congrArg (RawBarNE.cons (G.toFunctor.map (F.toFunctor.map f)) r) ih)
        _ _ p
  have barSimpId : ∀ (C : RelCat.{u}) (n : ℕ),
      barSimpMap C (𝟙 (SimplexCategory.mk n)) = 𝟙 (barRelCat C n) := fun C n =>
    relFunExt (CategoryTheory.Functor.ext (fun _ => rfl) fun a b =>
      Quot.ind fun p =>
        match a, b, p with
        | _, _, .nil _ => Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
        | _, _, .ne q =>
          Eq.trans (congrArg (fun t => Quot.mk (@RawBarStep.{u} C n _ _) (.ne t)) (pullId q))
            (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
  have barSimpComp : ∀ (C : RelCat.{u}) {k m n : ℕ}
      (θ₁ : SimplexCategory.mk k ⟶ SimplexCategory.mk m)
      (θ₂ : SimplexCategory.mk m ⟶ SimplexCategory.mk n),
      barSimpMap C (θ₁ ≫ θ₂) = barSimpMap C θ₂ ≫ barSimpMap C θ₁ := fun C {k _ _} θ₁ θ₂ =>
    relFunExt (CategoryTheory.Functor.ext (fun _ => rfl) fun a b =>
      Quot.ind fun p =>
        match a, b, p with
        | _, _, .nil _ => Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
        | _, _, .ne q =>
          Eq.trans
            (congrArg (fun t => Quot.mk (@RawBarStep.{u} C k _ _) (.ne t)) (pullComp θ₁ θ₂ q))
            (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
  have barMapNat : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {m n : ℕ}
      (θ : SimplexCategory.mk m ⟶ SimplexCategory.mk n),
      barSimpMap C θ ≫ barRelMap F m = barRelMap F n ≫ barSimpMap D θ := fun {_ D} F {m _} θ =>
    relFunExt (CategoryTheory.Functor.ext (fun _ => rfl) fun a b =>
      Quot.ind fun p =>
        match a, b, p with
        | _, _, .nil _ => Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
        | _, _, .ne q =>
          Eq.trans
            (congrArg (fun t => Quot.mk (@RawBarStep.{u} D m _ _) (.ne t)) (mapPull F θ q))
            (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
  have barMapId : ∀ (C : RelCat.{u}) (n : ℕ), barRelMap (𝟙 C) n = 𝟙 (barRelCat C n) :=
    fun C n =>
      relFunExt (CategoryTheory.Functor.ext (fun _ => rfl) fun a b =>
        Quot.ind fun p =>
          match a, b, p with
          | _, _, .nil _ => Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
          | _, _, .ne q =>
            Eq.trans (congrArg (fun t => Quot.mk (@RawBarStep.{u} C n _ _) (.ne t)) (mapNeId q))
              (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
  have barMapComp : ∀ {B C D : RelCat.{u}} (F : B ⟶ C) (G : C ⟶ D) (n : ℕ),
      barRelMap (F ≫ G) n = barRelMap F n ≫ barRelMap G n := fun {_ _ D} F G n =>
    relFunExt (CategoryTheory.Functor.ext (fun _ => rfl) fun a b =>
      Quot.ind fun p =>
        match a, b, p with
        | _, _, .nil _ => Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))
        | _, _, .ne q =>
          Eq.trans
            (congrArg (fun t => Quot.mk (@RawBarStep.{u} D n _ _) (.ne t)) (mapNeComp F G q))
            (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
  have zigNil : ∀ {R : RelCat.{u}} {a b : R.Obj} (p : LocZig R a b), p.append (.nil b) = p :=
    fun {R _ _} p =>
      @LocZig.rec R (fun _ b p => p.append (.nil b) = p) (fun _ => rfl)
        (fun f _ ih => congrArg (LocZig.fwd f) ih)
        (fun w hw _ ih => congrArg (LocZig.bwd w hw) ih) _ _ p
  have zigAssoc : ∀ {R : RelCat.{u}} {a b c d : R.Obj} (p : LocZig R a b) (q : LocZig R b c)
      (r : LocZig R c d), (p.append q).append r = p.append (q.append r) :=
    fun {R _ _ c d} p q r =>
      @LocZig.rec R (fun _ b p => ∀ (c d : R.Obj) (q : LocZig R b c) (r : LocZig R c d),
          (p.append q).append r = p.append (q.append r))
        (fun _ _ _ _ _ => rfl) (fun f _ ih c d q r => congrArg (LocZig.fwd f) (ih c d q r))
        (fun w hw _ ih c d q r => congrArg (LocZig.bwd w hw) (ih c d q r)) _ _ p c d q r
  have zigMapApp : ∀ {R S : RelCat.{u}} (F : R ⟶ S) {a b c : R.Obj} (p : LocZig R a b)
      (q : LocZig R b c), (p.append q).mapRel F = (p.mapRel F).append (q.mapRel F) :=
    fun {R _} F {_ _ c} p q =>
      @LocZig.rec R (fun _ b p => ∀ (c : R.Obj) (q : LocZig R b c),
          (p.append q).mapRel F = (p.mapRel F).append (q.mapRel F))
        (fun _ _ _ => rfl) (fun f _ ih c q => congrArg (LocZig.fwd (F.toFunctor.map f)) (ih c q))
        (fun w hw _ ih c q =>
          congrArg (LocZig.bwd (F.toFunctor.map w) (F.map_we hw)) (ih c q)) _ _ p c q
  have zigMapId : ∀ {R : RelCat.{u}} {a b : R.Obj} (p : LocZig R a b), p.mapRel (𝟙 R) = p :=
    fun {R _ _} p =>
      @LocZig.rec R (fun _ _ p => p.mapRel (𝟙 R) = p) (fun _ => rfl)
        (fun f _ ih => congrArg (LocZig.fwd f) ih)
        (fun w hw _ ih => congrArg (LocZig.bwd w hw) ih) _ _ p
  have zigMapComp : ∀ {Q R S : RelCat.{u}} (F : Q ⟶ R) (G : R ⟶ S) {a b : Q.Obj}
      (p : LocZig Q a b), p.mapRel (F ≫ G) = (p.mapRel F).mapRel G :=
    fun {Q _ _} F G {_ _} p =>
      @LocZig.rec Q (fun _ _ p => p.mapRel (F ≫ G) = (p.mapRel F).mapRel G) (fun _ => rfl)
        (fun f _ ih => congrArg (LocZig.fwd (G.toFunctor.map (F.toFunctor.map f))) ih)
        (fun w hw _ ih =>
          congrArg (LocZig.bwd (G.toFunctor.map (F.toFunctor.map w)) (G.map_we (F.map_we hw))) ih)
        _ _ p
  have locMapCongr : ∀ {R S : RelCat.{u}} {F G : R ⟶ S}, F = G →
      ∀ (ho : ∀ x : R.Obj, F.toFunctor.obj x = G.toFunctor.obj x) {a b : R.Obj}
      (z : LocHom R a b),
      LocHom.mapRel F z = (ho a).symm ▸ (ho b).symm ▸ LocHom.mapRel G z :=
    fun {_ _ F G} h _ {_ _} _ =>
      match F, G, h with
      | _, _, rfl => rfl
  have sfunExt : ∀ {A B : SCat.{u}} {F G : SFunctor A B}, F.obj = G.obj →
      HEq (@SFunctor.map A B F) (@SFunctor.map A B G) → F = G := fun {_ _ F G} ho hm =>
    match F, G, ho, hm with
    | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, .refl _ => rfl
  { obj := fun C =>
      { Obj := C.Obj
        hom := fun x y =>
          { obj := fun n => LocHom (barRelCat C (unop n).len) x y
            map := fun θ => TypeCat.ofHom (LocHom.mapRel (barSimpMap C (asMkHom θ)))
            map_id := fun n => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              Eq.trans
                (locMapCongr (barSimpId C (unop n).len) (fun _ => rfl) (Quot.mk _ p))
                (congrArg (Quot.mk _) (zigMapId p))))
            map_comp := fun θ₁ θ₂ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              Eq.trans
                (locMapCongr (barSimpComp C (asMkHom θ₂) (asMkHom θ₁)) (fun _ => rfl)
                  (Quot.mk _ p))
                (congrArg (Quot.mk _)
                  (zigMapComp (barSimpMap C (asMkHom θ₁)) (barSimpMap C (asMkHom θ₂)) p)))) }
        id := fun x n => Quot.mk _ (LocZig.nil (R := barRelCat C (unop n).len) x)
        id_map := fun _ {_ _} _ => rfl
        comp := fun _ => LocHom.comp
        comp_map := fun {_ _ _ _ _} θ => Quot.ind fun p => Quot.ind fun q =>
          congrArg (Quot.mk _) (zigMapApp (barSimpMap C (asMkHom θ)) p q)
        id_comp := fun _ => Quot.ind fun _ => rfl
        comp_id := fun _ => Quot.ind fun p => congrArg (Quot.mk _) (zigNil p)
        assoc := fun _ => Quot.ind fun p => Quot.ind fun q => Quot.ind fun r =>
          congrArg (Quot.mk _) (zigAssoc p q r) }
    map := fun F =>
      { obj := F.toFunctor.obj
        map :=
          { app := fun n => TypeCat.ofHom (LocHom.mapRel (barRelMap F (unop n).len))
            naturality := fun m n θ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              Eq.trans
                (Eq.symm (congrArg (Quot.mk _)
                  (zigMapComp (barSimpMap _ (asMkHom θ)) (barRelMap F (unop n).len) p)))
                (Eq.trans
                  (locMapCongr (barMapNat F (asMkHom θ)) (fun _ => rfl) (Quot.mk _ p))
                  (congrArg (Quot.mk _)
                    (zigMapComp (barRelMap F (unop m).len) (barSimpMap _ (asMkHom θ)) p))))) }
        map_id := fun _ _ => rfl
        map_comp := fun n => Quot.ind fun p => Quot.ind fun q =>
          congrArg (Quot.mk _) (zigMapApp (barRelMap F (unop n).len) p q) }
    map_id := fun C =>
      sfunExt rfl (heq_of_eq (funext fun _ => funext fun _ =>
        NatTrans.ext (funext fun n => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
          Eq.trans
            (locMapCongr (barMapId C (unop n).len) (fun _ => rfl) (Quot.mk _ p))
            (congrArg (Quot.mk _) (zigMapId p)))))))
    map_comp := fun F G =>
      sfunExt rfl (heq_of_eq (funext fun _ => funext fun _ =>
        NatTrans.ext (funext fun n => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
          Eq.trans
            (locMapCongr (barMapComp F G (unop n).len) (fun _ => rfl) (Quot.mk _ p))
            (congrArg (Quot.mk _)
              (zigMapComp (barRelMap F (unop n).len) (barRelMap G (unop n).len) p))))))) }

/-! ## Dwyer-Kan hammock localization `L^H : RelCat ⥤ SCat` -/

/-- A vertical column of width `k` in `C`: a sequence of `k + 1` objects and composable vertical
weak equivalences `u(0) ⟶ u(1) ⟶ ⋯ ⟶ u(k)`, encoded as a functor `Fin (k + 1) ⥤ C.Obj` sending
all morphisms into `C.we` (Dwyer-Kan 1980b, Section 2.1). -/
structure VCol (C : RelCat.{u}) (k : ℕ) where
  toFunctor : Fin (k + 1) ⥤ C.Obj
  map_we : ∀ {r s : Fin (k + 1)} (f : r ⟶ s), C.we (toFunctor.map f)

/-- Constant boundary vertical column at `x : C.Obj` with identity vertical morphisms. -/
def VCol.const (C : RelCat.{u}) (k : ℕ) (x : C.Obj) : VCol C k where
  toFunctor := (Functor.const (Fin (k + 1))).obj x
  map_we _ := C.we_id x

/-- Pullback of a vertical column along `θ : [j] ⟶ [k]`. -/
def VCol.pull {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
    (u : VCol C k) : VCol C j where
  toFunctor := θ.toOrderHom.monotone.functor ⋙ u.toFunctor
  map_we f := u.map_we (θ.toOrderHom.monotone.functor.map f)

/-- Image of a vertical column under a relative functor `F : C ⟶ D`. -/
def VCol.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} (u : VCol C k) : VCol D k where
  toFunctor := u.toFunctor ⋙ F.toFunctor
  map_we f := F.map_we (u.map_we f)

/-- A forward commutative horizontal strip between columns `u` and `v`. -/
abbrev FwdStrip {C : RelCat.{u}} {k : ℕ} (u v : VCol C k) : Type u :=
  u.toFunctor ⟶ v.toFunctor

/-- A backward commutative horizontal strip in `C.we` between columns `u` and `v`. -/
structure BwdStrip {C : RelCat.{u}} {k : ℕ} (u v : VCol C k) where
  nat : v.toFunctor ⟶ u.toFunctor
  app_we : ∀ r : Fin (k + 1), C.we (nat.app r)

/-- Identity backward strip on a vertical column `u`. -/
def BwdStrip.id {C : RelCat.{u}} {k : ℕ} (u : VCol C k) : BwdStrip u u where
  nat := 𝟙 u.toFunctor
  app_we r := C.we_id (u.toFunctor.obj r)

/-- Horizontal composition of two adjacent backward strips in `C.we`. -/
def BwdStrip.comp {C : RelCat.{u}} {k : ℕ} {u v w : VCol C k}
    (s₁ : BwdStrip u v) (s₂ : BwdStrip v w) : BwdStrip u w where
  nat := s₂.nat ≫ s₁.nat
  app_we r := C.we_comp (s₂.app_we r) (s₁.app_we r)

/-- Pullback of a backward strip along `θ : [j] ⟶ [k]`. -/
def BwdStrip.pull {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
    {u v : VCol C k} (s : BwdStrip u v) : BwdStrip (u.pull θ) (v.pull θ) where
  nat := Functor.whiskerLeft θ.toOrderHom.monotone.functor s.nat
  app_we r := s.app_we (θ.toOrderHom r)

/-- Image of a backward strip under a relative functor `F : C ⟶ D`. -/
def BwdStrip.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {u v : VCol C k}
    (s : BwdStrip u v) : BwdStrip (u.mapRel F) (v.mapRel F) where
  nat := Functor.whiskerRight s.nat F.toFunctor
  app_we r := F.map_we (s.app_we r)

/-- Unreduced hammock chains of width `k` between vertical columns (Dwyer-Kan 1980b, Sec. 2.1);
hammocks from `x` to `y` have boundary columns `VCol.const C k x` and `VCol.const C k y`. -/
inductive HammockChain (C : RelCat.{u}) (k : ℕ) : VCol C k → VCol C k → Type u where
  | nil (u : VCol C k) : HammockChain C k u u
  | fwd {u v w : VCol C k} (s : FwdStrip u v) (rest : HammockChain C k v w) :
      HammockChain C k u w
  | bwd {u v w : VCol C k} (s : BwdStrip u v) (rest : HammockChain C k v w) :
      HammockChain C k u w

/-- Horizontal concatenation of hammock chains. -/
def HammockChain.append {C : RelCat.{u}} {k : ℕ} {u v w : VCol C k}
    (p : HammockChain C k u v) (q : HammockChain C k v w) : HammockChain C k u w :=
  match p with
  | .nil _ => q
  | .fwd s p' => .fwd s (p'.append q)
  | .bwd s p' => .bwd s (p'.append q)

/-- Dwyer-Kan's hammock reduction steps (Dwyer-Kan 1980b, Section 2.1): omitting any column
containing only identity maps, and composing any two adjacent same-direction columns. -/
inductive HammockStep {C : RelCat.{u}} {k : ℕ} :
    ∀ {u v : VCol C k}, HammockChain C k u v → HammockChain C k u v → Prop where
  | omit_fwd {u v : VCol C k} (p : HammockChain C k u v) :
      HammockStep (.fwd (𝟙 u.toFunctor) p) p
  | omit_bwd {u v : VCol C k} (p : HammockChain C k u v) :
      HammockStep (.bwd (BwdStrip.id u) p) p
  | merge_fwd {t u v w : VCol C k} (s₁ : FwdStrip t u) (s₂ : FwdStrip u v)
      (p : HammockChain C k v w) : HammockStep (.fwd s₁ (.fwd s₂ p)) (.fwd (s₁ ≫ s₂) p)
  | merge_bwd {t u v w : VCol C k} (s₁ : BwdStrip t u) (s₂ : BwdStrip u v)
      (p : HammockChain C k v w) : HammockStep (.bwd s₁ (.bwd s₂ p)) (.bwd (s₁.comp s₂) p)
  | cong_fwd {u v w : VCol C k} (s : FwdStrip u v) {p₁ p₂ : HammockChain C k v w}
      (h : HammockStep p₁ p₂) : HammockStep (.fwd s p₁) (.fwd s p₂)
  | cong_bwd {u v w : VCol C k} (s : BwdStrip u v) {p₁ p₂ : HammockChain C k v w}
      (h : HammockStep p₁ p₂) : HammockStep (.bwd s p₁) (.bwd s p₂)

/-- Pullback of a forward strip along `θ : [j] ⟶ [k]`. -/
def FwdStrip.pull {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
    {u v : VCol C k} (s : FwdStrip u v) : FwdStrip (u.pull θ) (v.pull θ) :=
  Functor.whiskerLeft θ.toOrderHom.monotone.functor s

/-- Image of a forward strip under a relative functor `F : C ⟶ D`. -/
def FwdStrip.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {u v : VCol C k}
    (s : FwdStrip u v) : FwdStrip (u.mapRel F) (v.mapRel F) :=
  Functor.whiskerRight s F.toFunctor

/-- Simplicial pullback of a hammock chain along `θ : [j] ⟶ [k]`. -/
def HammockChain.pull {C : RelCat.{u}} {j k : ℕ}
    (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k) {u v : VCol C k}
    (p : HammockChain C k u v) : HammockChain C j (u.pull θ) (v.pull θ) :=
  HammockChain.rec (fun u => .nil (u.pull θ)) (fun s _ ih => .fwd (FwdStrip.pull θ s) ih)
    (fun s _ ih => .bwd (s.pull θ) ih) p

/-- Functorial action of `F : C ⟶ D` on hammock chains. -/
def HammockChain.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {u v : VCol C k}
    (p : HammockChain C k u v) : HammockChain D k (u.mapRel F) (v.mapRel F) :=
  HammockChain.rec (fun u => .nil (u.mapRel F)) (fun s _ ih => .fwd (FwdStrip.mapRel F s) ih)
    (fun s _ ih => .bwd (s.mapRel F) ih) p

/-- Transport boundary columns of a hammock chain along column equalities. -/
def HammockChain.castEnds {C : RelCat.{u}} {k : ℕ} {u₁ u₂ v₁ v₂ : VCol C k}
    (hu : u₁ = u₂) (hv : v₁ = v₂) (p : HammockChain C k u₁ v₁) : HammockChain C k u₂ v₂ :=
  hu ▸ hv ▸ p

/-- Reduced hammocks of width `k` from `x` to `y` in `C` (Dwyer-Kan 1980b, Section 2.1). -/
def HammockHom (C : RelCat.{u}) (k : ℕ) (x y : C.Obj) : Type u :=
  Quot (@HammockStep.{u} C k (VCol.const C k x) (VCol.const C k y))

/-- Horizontal composition of reduced hammocks (juxtaposition and reduction). -/
def HammockHom.comp {C : RelCat.{u}} {k : ℕ} {x y z : C.Obj} :
    HammockHom C k x y → HammockHom C k y z → HammockHom C k x z :=
  have stepLeft : ∀ {a b c : VCol C k} {p₁ p₂ : HammockChain C k a b},
      HammockStep p₁ p₂ → ∀ q : HammockChain C k b c, HammockStep (p₁.append q) (p₂.append q) :=
    fun {_ _ c _ _} h q =>
      HammockStep.rec
        (motive := fun {_ b} p₁ p₂ _ => ∀ (c : VCol C k) (q : HammockChain C k b c),
          HammockStep (p₁.append q) (p₂.append q))
        (fun p _ q => .omit_fwd (p.append q)) (fun p _ q => .omit_bwd (p.append q))
        (fun s₁ s₂ p _ q => .merge_fwd s₁ s₂ (p.append q))
        (fun s₁ s₂ p _ q => .merge_bwd s₁ s₂ (p.append q))
        (fun {_ _ _} s {_ _} _ ih c q => .cong_fwd s (ih c q))
        (fun {_ _ _} s {_ _} _ ih c q => .cong_bwd s (ih c q))
        h c q
  have stepRight : ∀ {a b c : VCol C k} (p : HammockChain C k a b) {q₁ q₂ : HammockChain C k b c},
      HammockStep q₁ q₂ → HammockStep (p.append q₁) (p.append q₂) :=
    fun {_ _ c} p {q₁ q₂} h =>
      @HammockChain.rec C k
        (fun _ b p => ∀ (c : VCol C k) (q₁ q₂ : HammockChain C k b c),
          HammockStep q₁ q₂ → HammockStep (p.append q₁) (p.append q₂))
        (fun _ _ _ _ h => h)
        (fun s _ ih c q₁ q₂ h => .cong_fwd s (ih c q₁ q₂ h))
        (fun s _ ih c q₁ q₂ h => .cong_bwd s (ih c q₁ q₂ h)) _ _ p c q₁ q₂ h
  Quot.lift
    (fun p => Quot.lift (fun q => Quot.mk _ (p.append q)) fun _ _ hq =>
      Quot.sound (stepRight p hq))
    fun _ _ hp => funext (Quot.ind fun q => Quot.sound (stepLeft hp q))

/-- Simplicial structure map on `HammockHom` along `θ : [j] ⟶ [k]`. -/
def HammockHom.pull {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
    {x y : C.Obj} : HammockHom C k x y → HammockHom C j x y :=
  Quot.lift (fun p => Quot.mk _ (p.pull θ)) fun _ _ h =>
    Quot.sound
      (HammockStep.rec (motive := fun {_ _} p₁ p₂ _ => HammockStep (p₁.pull θ) (p₂.pull θ))
        (fun p => .omit_fwd (p.pull θ))
        (fun p => .omit_bwd (p.pull θ))
        (fun s₁ s₂ p => .merge_fwd (FwdStrip.pull θ s₁) (FwdStrip.pull θ s₂) (p.pull θ))
        (fun s₁ s₂ p => .merge_bwd (s₁.pull θ) (s₂.pull θ) (p.pull θ))
        (fun {_ _ _} s {_ _} _ ih => .cong_fwd (FwdStrip.pull θ s) ih)
        (fun {_ _ _} s {_ _} _ ih => .cong_bwd (s.pull θ) ih) h)

/-- Functorial action of a relative functor `F : C ⟶ D` on `HammockHom`. -/
def HammockHom.mapRel {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {x y : C.Obj} :
    HammockHom C k x y → HammockHom D k (F.toFunctor.obj x) (F.toFunctor.obj y) :=
  have vcolExt : ∀ {u v : VCol D k}, u.toFunctor = v.toFunctor → u = v := fun {u v} h =>
    match u, v, h with
    | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have bwdExt : ∀ {u v : VCol D k} {s₁ s₂ : BwdStrip u v}, s₁.nat = s₂.nat → s₁ = s₂ :=
    fun {_ _ s₁ s₂} h =>
      match s₁, s₂, h with
      | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl
  have vMapConst : ∀ z : C.Obj,
      (VCol.const C k z).mapRel F = VCol.const D k (F.toFunctor.obj z) := fun z =>
    have hf : ((VCol.const C k z).mapRel F).toFunctor =
        (VCol.const D k (F.toFunctor.obj z)).toFunctor :=
      CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
        Eq.trans (F.toFunctor.map_id z)
          (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _)))
    vcolExt hf
  have mapStep : ∀ {u v : VCol C k} {p₁ p₂ : HammockChain C k u v},
      HammockStep p₁ p₂ → HammockStep (p₁.mapRel F) (p₂.mapRel F) := fun {_ _ _ _} h =>
    HammockStep.rec (motive := fun {_ _} p₁ p₂ _ => HammockStep (p₁.mapRel F) (p₂.mapRel F))
      (fun {u _} p =>
        have hs : FwdStrip.mapRel F (𝟙 u.toFunctor) = 𝟙 (u.mapRel F).toFunctor :=
          NatTrans.ext (funext fun r => F.toFunctor.map_id (u.toFunctor.obj r))
        @Eq.subst _ (fun η => HammockStep (.fwd η (p.mapRel F)) (p.mapRel F)) _ _
          hs.symm (HammockStep.omit_fwd (p.mapRel F)))
      (fun {u _} p =>
        have hs : (BwdStrip.id u).mapRel F = BwdStrip.id (u.mapRel F) :=
          bwdExt (NatTrans.ext (funext fun r => F.toFunctor.map_id (u.toFunctor.obj r)))
        show HammockStep (.bwd ((BwdStrip.id u).mapRel F) (p.mapRel F)) (p.mapRel F) from
          hs.symm ▸ HammockStep.omit_bwd (p.mapRel F))
      (fun s₁ s₂ p =>
        have hs : FwdStrip.mapRel F (s₁ ≫ s₂) =
            FwdStrip.mapRel F s₁ ≫ FwdStrip.mapRel F s₂ :=
          NatTrans.ext (funext fun r => F.toFunctor.map_comp (s₁.app r) (s₂.app r))
        show HammockStep (.fwd (FwdStrip.mapRel F s₁) (.fwd (FwdStrip.mapRel F s₂) (p.mapRel F)))
            (.fwd (FwdStrip.mapRel F (s₁ ≫ s₂)) (p.mapRel F)) from
          hs.symm ▸ HammockStep.merge_fwd (FwdStrip.mapRel F s₁) (FwdStrip.mapRel F s₂)
            (p.mapRel F))
      (fun s₁ s₂ p =>
        have hs : (s₁.comp s₂).mapRel F = (s₁.mapRel F).comp (s₂.mapRel F) :=
          bwdExt (NatTrans.ext (funext fun r =>
            F.toFunctor.map_comp (s₂.nat.app r) (s₁.nat.app r)))
        show HammockStep (.bwd (s₁.mapRel F) (.bwd (s₂.mapRel F) (p.mapRel F)))
            (.bwd ((s₁.comp s₂).mapRel F) (p.mapRel F)) from
          hs.symm ▸ HammockStep.merge_bwd (s₁.mapRel F) (s₂.mapRel F) (p.mapRel F))
      (fun {_ _ _} s {_ _} _ ih => .cong_fwd (FwdStrip.mapRel F s) ih)
      (fun {_ _ _} s {_ _} _ ih => .cong_bwd (s.mapRel F) ih) h
  Quot.lift (fun p => Quot.mk _ ((p.mapRel F).castEnds (vMapConst x) (vMapConst y)))
    fun _ _ h => Quot.sound
      (Eq.recOn (vMapConst x) (Eq.recOn (vMapConst y) (mapStep h)))

/-- Dwyer-Kan's hammock localization functor `L^H : RelCat ⥤ SCat`
(Dwyer-Kan 1980b, Section 2.1 and Proposition 2.2). -/
def hammockLocalization : RelCat.{u} ⥤ SCat.{u} :=
  have sfunExt : ∀ {A B : SCat.{u}} {F G : SFunctor A B}, F.obj = G.obj →
      HEq (@SFunctor.map A B F) (@SFunctor.map A B G) → F = G := fun {_ _ F G} ho hm =>
    match F, G, ho, hm with
    | ⟨_, _, _, _⟩, ⟨_, _, _, _⟩, rfl, .refl _ => rfl
  have castHeq : ∀ {C : RelCat.{u}} {k : ℕ} {u₁ u₂ v₁ v₂ : VCol C k} (hu : u₁ = u₂)
      (hv : v₁ = v₂) (p : HammockChain C k u₁ v₁), HEq (p.castEnds hu hv) p :=
    fun hu hv p => Eq.recOn hu (Eq.recOn hv (HEq.refl p))
  have castApp : ∀ {C : RelCat.{u}} {k : ℕ} {u₁ u₂ v₁ v₂ w₁ w₂ : VCol C k}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (hw : w₁ = w₂)
      (p : HammockChain C k u₁ v₁) (q : HammockChain C k v₁ w₁),
      (p.append q).castEnds hu hw = (p.castEnds hu hv).append (q.castEnds hv hw) :=
    fun hu hv hw _ _ => Eq.recOn hu (Eq.recOn hv (Eq.recOn hw rfl))
  have hPullId : ∀ {C : RelCat.{u}} {k : ℕ} {u v : VCol C k} (p : HammockChain C k u v),
      p.pull (𝟙 (SimplexCategory.mk k)) = p := fun {C k _ _} p =>
    @HammockChain.rec C k (fun _ _ p => p.pull (𝟙 (SimplexCategory.mk k)) = p) (fun _ => rfl)
      (fun s _ ih => congrArg (HammockChain.fwd s) ih)
      (fun s _ ih => congrArg (HammockChain.bwd s) ih) _ _ p
  have hPullComp : ∀ {C : RelCat.{u}} {i j k : ℕ}
      (θ₁ : SimplexCategory.mk i ⟶ SimplexCategory.mk j)
      (θ₂ : SimplexCategory.mk j ⟶ SimplexCategory.mk k) {u v : VCol C k}
      (p : HammockChain C k u v), p.pull (θ₁ ≫ θ₂) = (p.pull θ₂).pull θ₁ :=
    fun {C _ _ k} θ₁ θ₂ {_ _} p =>
      @HammockChain.rec C k (fun _ _ p => p.pull (θ₁ ≫ θ₂) = (p.pull θ₂).pull θ₁) (fun _ => rfl)
        (fun _ _ ih => congrArg (HammockChain.fwd _) ih)
        (fun _ _ ih => congrArg (HammockChain.bwd _) ih) _ _ p
  have hPullApp : ∀ {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
      {u v w : VCol C k} (p : HammockChain C k u v) (q : HammockChain C k v w),
      (p.append q).pull θ = (p.pull θ).append (q.pull θ) := fun {C _ k} θ {_ _ w} p q =>
    @HammockChain.rec C k (fun _ v p => ∀ (w : VCol C k) (q : HammockChain C k v w),
        (p.append q).pull θ = (p.pull θ).append (q.pull θ))
      (fun _ _ _ => rfl) (fun _ _ ih w q => congrArg (HammockChain.fwd _) (ih w q))
      (fun _ _ ih w q => congrArg (HammockChain.bwd _) (ih w q)) _ _ p w q
  have hMapPull : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {j k : ℕ}
      (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k) {u v : VCol C k}
      (p : HammockChain C k u v), (p.pull θ).mapRel F = (p.mapRel F).pull θ :=
    fun {C _} F {_ k} θ {_ _} p =>
      @HammockChain.rec C k (fun _ _ p => (p.pull θ).mapRel F = (p.mapRel F).pull θ)
        (fun _ => rfl) (fun _ _ ih => congrArg (HammockChain.fwd _) ih)
        (fun _ _ ih => congrArg (HammockChain.bwd _) ih) _ _ p
  have hMapApp : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {u v w : VCol C k}
      (p : HammockChain C k u v) (q : HammockChain C k v w),
      (p.append q).mapRel F = (p.mapRel F).append (q.mapRel F) := fun {C _} F {k _ _ w} p q =>
    @HammockChain.rec C k (fun _ v p => ∀ (w : VCol C k) (q : HammockChain C k v w),
        (p.append q).mapRel F = (p.mapRel F).append (q.mapRel F))
      (fun _ _ _ => rfl) (fun _ _ ih w q => congrArg (HammockChain.fwd _) (ih w q))
      (fun _ _ ih w q => congrArg (HammockChain.bwd _) (ih w q)) _ _ p w q
  have hAppNil : ∀ {C : RelCat.{u}} {k : ℕ} {u v : VCol C k} (p : HammockChain C k u v),
      p.append (.nil v) = p := fun {C k _ _} p =>
    @HammockChain.rec C k (fun _ v p => p.append (.nil v) = p) (fun _ => rfl)
      (fun s _ ih => congrArg (HammockChain.fwd s) ih)
      (fun s _ ih => congrArg (HammockChain.bwd s) ih) _ _ p
  have hAppAssoc : ∀ {C : RelCat.{u}} {k : ℕ} {t u v w : VCol C k} (p : HammockChain C k t u)
      (q : HammockChain C k u v) (r : HammockChain C k v w),
      (p.append q).append r = p.append (q.append r) := fun {C k _ _ v w} p q r =>
    @HammockChain.rec C k (fun _ u p => ∀ (v w : VCol C k) (q : HammockChain C k u v)
        (r : HammockChain C k v w), (p.append q).append r = p.append (q.append r))
      (fun _ _ _ _ _ => rfl) (fun s _ ih v w q r => congrArg (HammockChain.fwd s) (ih v w q r))
      (fun s _ ih v w q r => congrArg (HammockChain.bwd s) (ih v w q r)) _ _ p v w q r
  have hMapId : ∀ {C : RelCat.{u}} {k : ℕ} {u v : VCol C k} (p : HammockChain C k u v),
      p.mapRel (𝟙 C) = p := fun {C k _ _} p =>
    @HammockChain.rec C k (fun _ _ p => p.mapRel (𝟙 C) = p) (fun _ => rfl)
      (fun s _ ih => congrArg (HammockChain.fwd s) ih)
      (fun s _ ih => congrArg (HammockChain.bwd s) ih) _ _ p
  have hMapComp : ∀ {B C D : RelCat.{u}} (F : B ⟶ C) (G : C ⟶ D) {k : ℕ} {u v : VCol B k}
      (p : HammockChain B k u v), p.mapRel (F ≫ G) = (p.mapRel F).mapRel G :=
    fun {B _ _} F G {k _ _} p =>
      @HammockChain.rec B k (fun _ _ p => p.mapRel (F ≫ G) = (p.mapRel F).mapRel G) (fun _ => rfl)
        (fun _ _ ih => congrArg (HammockChain.fwd _) ih)
        (fun _ _ ih => congrArg (HammockChain.bwd _) ih) _ _ p
  have pullCast : ∀ {C : RelCat.{u}} {j k : ℕ} (θ : SimplexCategory.mk j ⟶ SimplexCategory.mk k)
      {u₁ u₂ v₁ v₂ : VCol C k} (hu : u₁ = u₂) (hv : v₁ = v₂) (p : HammockChain C k u₁ v₁),
      HEq ((p.castEnds hu hv).pull θ) (p.pull θ) :=
    fun {_ _ _} _ {_ _ _ _} hu hv _ => Eq.recOn hu (Eq.recOn hv (HEq.refl _))
  have mapCast : ∀ {C D : RelCat.{u}} (F : C ⟶ D) {k : ℕ} {u₁ u₂ v₁ v₂ : VCol C k}
      (hu : u₁ = u₂) (hv : v₁ = v₂) (p : HammockChain C k u₁ v₁),
      HEq ((p.castEnds hu hv).mapRel F) (p.mapRel F) :=
    fun {_ _} _ {_ _ _ _ _} hu hv _ => Eq.recOn hu (Eq.recOn hv (HEq.refl _))
  { obj := fun C =>
      { Obj := C.Obj
        hom := fun x y =>
          { obj := fun n => HammockHom C (unop n).len x y
            map := fun θ => TypeCat.ofHom (HammockHom.pull (asMkHom θ))
            map_id := fun _ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              congrArg (Quot.mk _) (hPullId p)))
            map_comp := fun θ₁ θ₂ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              congrArg (Quot.mk _) (hPullComp (asMkHom θ₂) (asMkHom θ₁) p))) }
        id := fun x n => Quot.mk _ (.nil (VCol.const C (unop n).len x))
        id_map := fun _ {_ _} _ => rfl
        comp := fun _ => HammockHom.comp
        comp_map := fun {_ _ _ _ _} θ => Quot.ind fun p => Quot.ind fun q =>
          congrArg (Quot.mk _) (hPullApp (asMkHom θ) p q)
        id_comp := fun _ => Quot.ind fun _ => rfl
        comp_id := fun _ => Quot.ind fun p => congrArg (Quot.mk _) (hAppNil p)
        assoc := fun _ => Quot.ind fun p => Quot.ind fun q => Quot.ind fun r =>
          congrArg (Quot.mk _) (hAppAssoc p q r) }
    map := fun {C D} F =>
      { obj := F.toFunctor.obj
        map :=
          { app := fun _ => TypeCat.ofHom (HammockHom.mapRel F)
            naturality := fun _ _ θ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
              congrArg (Quot.mk _) (eq_of_heq
                (HEq.trans (castHeq _ _ _)
                  (HEq.trans (heq_of_eq (hMapPull F (asMkHom θ) p))
                    (pullCast (asMkHom θ) _ _ (p.mapRel F)).symm))))) }
        map_id := fun x n =>
          have hv : (VCol.const C (unop n).len x).mapRel F =
              VCol.const D (unop n).len (F.toFunctor.obj x) :=
            (fun {u v : VCol D (unop n).len} (h : u.toFunctor = v.toFunctor) =>
              show u = v from match u, v, h with | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl)
              (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
                Eq.trans (F.toFunctor.map_id x)
                  (Eq.symm (Eq.trans (Category.id_comp _) (Category.comp_id _))))
          congrArg (Quot.mk _) (eq_of_heq
            (HEq.trans (castHeq _ _ _) (Eq.recOn hv (HEq.refl _))))
        map_comp := fun _ => Quot.ind fun p => Quot.ind fun q =>
          congrArg (Quot.mk _)
            (Eq.trans (congrArg (HammockChain.castEnds _ _) (hMapApp F p q))
              (castApp _ _ _ (p.mapRel F) (q.mapRel F))) }
    map_id := fun _ =>
      sfunExt rfl (heq_of_eq (funext fun _ => funext fun _ =>
        NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
          congrArg (Quot.mk _) (eq_of_heq (HEq.trans (castHeq _ _ _) (heq_of_eq (hMapId p)))))))))
    map_comp := fun F G =>
      sfunExt rfl (heq_of_eq (funext fun _ => funext fun _ =>
        NatTrans.ext (funext fun _ => congrArg TypeCat.ofHom (funext (Quot.ind fun p =>
          congrArg (Quot.mk _) (eq_of_heq
            (HEq.trans (castHeq _ _ _)
              (HEq.trans (heq_of_eq (hMapComp F G p))
                (HEq.trans (mapCast G _ _ (p.mapRel F)).symm (castHeq _ _ _).symm))))))))) }

/-! ## Main problem -/

/-- Is simplicial localization (either Dwyer-Kan's standard simplicial localization `L` or
Dwyer-Kan's hammock localization `L^H`) part of a Quillen equivalence between the Barwick-Kan
model structure on `RelCat` and Bergner's model structure on `SCat`? -/
theorem main :
    IsPartOfQuillenEquivalence barwickKanModel.{u} bergnerModel.{u}
        stdSimplicialLocalization.{u} ∨
      IsPartOfQuillenEquivalence barwickKanModel.{u} bergnerModel.{u}
        hammockLocalization.{u} := by
  sorry

end

end OMA.S_mo_342409
