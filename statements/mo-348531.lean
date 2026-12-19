import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Monad.Algebra

namespace OMA.S_mo_348531

open CategoryTheory CategoryTheory.Limits

/-!
Internal diagrams in a split fibration with Beck-Chevalley coproducts are monadic (mo-348531):
Let B be a category with pullbacks, C an internal category in B with object of objects C0,
object of morphisms C1, source/target d0, d1 : C1 -> C0, identity idM : C0 -> C1, and
composition comp : pullback d1 d0 -> C1 satisfying the internal category axioms.
Let E be a split indexed category (split fibration) over B whose reindexing functors
reidx f : F J => F I admit left adjoints sigma f : F I => F J (sigma f -| reidx f)
satisfying the Beck-Chevalley condition: for every pullback square f >> h = g >> k in B,
the canonical mate bcMate : reidx f >>> sigma g -> sigma h >>> reidx k is an isomorphism.

We construct from first principles:
1. The monad T : Monad (F C.C0) whose underlying functor is E.reidx C.d0 >>> E.sigma C.d1,
   whose unit eta_X is reidx(idM) applied to the adjunction unit u_X : d0^* X -> d1^*(T X),
   and whose multiplication mu_X is constructed via the inverse Beck-Chevalley isomorphism
   for the composable-pairs pullback pullback d1 d0 and reidx(comp) applied to u_X.
2. A category equivalence InternalDiagram C E <=> Monad.Algebra T between internal diagrams
   (objects X in F C.C0 equipped with an action act : d0^* X -> d1^* X satisfying the
   internal unit and composition laws, and internal natural transformations) and the
   Eilenberg-Moore category Monad.Algebra T, commuting with the forgetful functors to F C.C0.
-/

/-- An internal category in a category B with pullbacks. -/
structure InternalCat (B : Type) [Category B] [HasPullbacks B] where
  C₀ : B
  C₁ : B
  d₀ : C₁ ⟶ C₀
  d₁ : C₁ ⟶ C₀
  idM : C₀ ⟶ C₁
  comp : pullback d₁ d₀ ⟶ C₁
  idM_d₀ : idM ≫ d₀ = 𝟙 C₀
  idM_d₁ : idM ≫ d₁ = 𝟙 C₀
  comp_d₀ : comp ≫ d₀ = pullback.fst d₁ d₀ ≫ d₀
  comp_d₁ : comp ≫ d₁ = pullback.snd d₁ d₀ ≫ d₁
  left_unit :
    pullback.lift (d₀ ≫ idM) (𝟙 C₁)
      (by rw [Category.assoc, idM_d₁, Category.comp_id, Category.id_comp]) ≫
      comp = 𝟙 C₁
  right_unit :
    pullback.lift (𝟙 C₁) (d₁ ≫ idM)
      (by rw [Category.id_comp, Category.assoc, idM_d₀, Category.comp_id]) ≫
      comp = 𝟙 C₁
  assoc :
    let p₀ : pullback d₁ d₀ ⟶ C₁ := pullback.fst d₁ d₀
    let p₁ : pullback d₁ d₀ ⟶ C₁ := pullback.snd d₁ d₀
    let q₀ : pullback p₁ p₀ ⟶ pullback d₁ d₀ := pullback.fst p₁ p₀
    let q₁ : pullback p₁ p₀ ⟶ pullback d₁ d₀ := pullback.snd p₁ p₀
    pullback.lift (q₀ ≫ comp) (q₁ ≫ p₁)
      (by rw [Category.assoc, comp_d₁, ← Category.assoc, pullback.condition,
              Category.assoc, pullback.condition, Category.assoc]) ≫ comp =
    pullback.lift (q₀ ≫ p₀) (q₁ ≫ comp)
      (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
              Category.assoc, Category.assoc, comp_d₀]) ≫ comp

/-- Canonical Beck-Chevalley mate reidx f >>> sigma g -> sigma h >>> reidx k for f >> h = g >> k. -/
def bcMateApp {B : Type} [Category B] {F : B → Type} [∀ I, Category (F I)]
    (reidx : ∀ {I J : B}, (I ⟶ J) → F J ⥤ F I)
    (reidx_comp : ∀ {I J K : B} (f : I ⟶ J) (g : J ⟶ K), reidx (f ≫ g) = reidx g ⋙ reidx f)
    (sigma : ∀ {I J : B}, (I ⟶ J) → F I ⥤ F J)
    (adj : ∀ {I J : B} (f : I ⟶ J), sigma f ⊣ reidx f)
    {P A B' C : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C} {k : B' ⟶ C}
    (sq : f ≫ h = g ≫ k) (X : F A) :
    (sigma g).obj ((reidx f).obj X) ⟶ (reidx k).obj ((sigma h).obj X) :=
  ((adj g).homEquiv ((reidx f).obj X) ((reidx k).obj ((sigma h).obj X))).symm
    ((reidx f).map ((adj h).unit.app X) ≫
      eqToHom (by
        change (reidx h ⋙ reidx f).obj ((sigma h).obj X) = (reidx k ⋙ reidx g).obj ((sigma h).obj X)
        rw [← reidx_comp, sq, reidx_comp]))

/-- A split indexed category (split fibration) over B with Beck-Chevalley coproducts. -/
structure SplitFibration (B : Type) [Category B] (F : B → Type) [∀ I, Category (F I)] where
  reidx : ∀ {I J : B}, (I ⟶ J) → F J ⥤ F I
  reidx_id : ∀ I : B, reidx (𝟙 I) = 𝟭 (F I)
  reidx_comp : ∀ {I J K : B} (f : I ⟶ J) (g : J ⟶ K), reidx (f ≫ g) = reidx g ⋙ reidx f
  sigma : ∀ {I J : B}, (I ⟶ J) → F I ⥤ F J
  adj : ∀ {I J : B} (f : I ⟶ J), sigma f ⊣ reidx f
  bc : ∀ {P A B' C : B} {f : P ⟶ A} {g : P ⟶ B'} {h : A ⟶ C} {k : B' ⟶ C}
    (hp : IsPullback f g h k) (X : F A),
    IsIso (bcMateApp reidx reidx_comp sigma adj hp.w X)

/-- An internal diagram on an internal category C in a split fibration E. -/
structure InternalDiagram {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) where
  obj : F C.C₀
  act : (E.reidx C.d₀).obj obj ⟶ (E.reidx C.d₁).obj obj
  unit_law :
    eqToHom (by
      change obj = (E.reidx C.d₀ ⋙ E.reidx C.idM).obj obj
      rw [← E.reidx_comp, C.idM_d₀, E.reidx_id]
      rfl) ≫
    (E.reidx C.idM).map act ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx C.idM).obj obj = obj
      rw [← E.reidx_comp, C.idM_d₁, E.reidx_id]
      rfl) = 𝟙 obj
  comp_law :
    eqToHom (by
      change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj obj =
        (E.reidx C.d₀ ⋙ E.reidx C.comp).obj obj
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
    (E.reidx C.comp).map act ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj obj =
        (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj obj
      rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]) =
    (E.reidx (pullback.fst C.d₁ C.d₀)).map act ≫
    eqToHom (by
      change (E.reidx C.d₁ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj obj =
        (E.reidx C.d₀ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj obj
      rw [← E.reidx_comp, pullback.condition, E.reidx_comp]) ≫
    (E.reidx (pullback.snd C.d₁ C.d₀)).map act

/-- An internal natural transformation between internal diagrams. -/
structure InternalNatTrans {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    {C : InternalCat B} {E : SplitFibration B F}
    (D₁ D₂ : InternalDiagram C E) where
  hom : D₁.obj ⟶ D₂.obj
  naturality : D₁.act ≫ (E.reidx C.d₁).map hom = (E.reidx C.d₀).map hom ≫ D₂.act

/-- Category structure on internal diagrams and internal natural transformations. -/
instance instCategoryInternalDiagram {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) : Category (InternalDiagram C E) where
  Hom := InternalNatTrans
  id D :=
    { hom := 𝟙 D.obj
      naturality := by rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.comp_id, Category.id_comp] }
  comp α β :=
    { hom := α.hom ≫ β.hom
      naturality := by
        rw [Functor.map_comp, ← Category.assoc, α.naturality, Category.assoc, β.naturality,
            ← Category.assoc, Functor.map_comp] }
  id_comp α := by cases α; simp only [Category.id_comp]
  comp_id α := by cases α; simp only [Category.comp_id]
  assoc α β γ := by cases α; cases β; cases γ; simp only [Category.assoc]

/-- Forgetful functor from internal diagrams to the fiber over C0. -/
def forgetInternalDiagram {B : Type} [Category B] [HasPullbacks B]
    {F : B → Type} [∀ I, Category (F I)]
    (C : InternalCat B) (E : SplitFibration B F) :
    InternalDiagram C E ⥤ F C.C₀ where
  obj D := D.obj
  map α := α.hom
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main :
    ∀ (B : Type) [Category B] [HasPullbacks B]
      (F : B → Type) [∀ I, Category (F I)]
      (C : InternalCat B) (E : SplitFibration B F),
      ∃ (T : Monad (F C.C₀)) (hT : T.toFunctor = E.reidx C.d₀ ⋙ E.sigma C.d₁),
        (∀ X : F C.C₀,
          T.η.app X =
            eqToHom (by
              change X = (E.reidx C.d₀ ⋙ E.reidx C.idM).obj X
              rw [← E.reidx_comp, C.idM_d₀, E.reidx_id]
              rfl) ≫
            (E.reidx C.idM).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
            eqToHom (by
              change (E.reidx C.d₁ ⋙ E.reidx C.idM).obj ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X) =
                T.toFunctor.obj X
              rw [hT, ← E.reidx_comp, C.idM_d₁, E.reidx_id]
              rfl)) ∧
        (∀ X : F C.C₀,
          bcMateApp E.reidx E.reidx_comp E.sigma E.adj (IsPullback.of_hasPullback C.d₁ C.d₀).w
            ((E.reidx C.d₀).obj X) ≫
          (E.adj C.d₁).homEquiv ((E.reidx C.d₀).obj ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X))
            ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X)
            (eqToHom (by
              change (E.reidx C.d₀ ⋙ E.sigma C.d₁).obj ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X) =
                T.toFunctor.obj (T.toFunctor.obj X)
              rw [hT]) ≫
             T.μ.app X ≫
             eqToHom (by rw [hT])) =
          ((E.adj (pullback.snd C.d₁ C.d₀)).homEquiv
            ((E.reidx (pullback.fst C.d₁ C.d₀)).obj ((E.reidx C.d₀).obj X))
            ((E.reidx C.d₁).obj ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X))).symm
            (eqToHom (by
              change (E.reidx C.d₀ ⋙ E.reidx (pullback.fst C.d₁ C.d₀)).obj X =
                (E.reidx C.d₀ ⋙ E.reidx C.comp).obj X
              rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₀]) ≫
             (E.reidx C.comp).map ((E.adj C.d₁).unit.app ((E.reidx C.d₀).obj X)) ≫
             eqToHom (by
               change (E.reidx C.d₁ ⋙ E.reidx C.comp).obj ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X) =
                 (E.reidx C.d₁ ⋙ E.reidx (pullback.snd C.d₁ C.d₀)).obj
                   ((E.reidx C.d₀ ⋙ E.sigma C.d₁).obj X)
               rw [← E.reidx_comp, ← E.reidx_comp, C.comp_d₁]))) ∧
        ∃ eqv : InternalDiagram C E ≌ Monad.Algebra T,
          eqv.functor ⋙ Monad.forget T = forgetInternalDiagram C E := by
  sorry

end OMA.S_mo_348531
