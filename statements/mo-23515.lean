import Mathlib

/-!
# Cofinal inclusions of Waldhausen categories

Source: https://mathoverflow.net/questions/23515
Asker: Inna
Credit: @evnsnclr

Does a strictly cofinal Waldhausen subcategory closed under extensions induce a weak
equivalence on the realizations of the nerves of the simplicial categories of weak
equivalences in the S-construction?

The sentence asking whether the inclusion induces a weak equivalence on wS is the
claim formalized here. The subcategory is represented by an injective-on-objects,
faithful exact functor. Weak equivalences are inherited and cofibrations are
reflected when the ambient cofiber has a representative in the subcategory.
Inna explicitly allows a nonfull subcategory and confirms the intended structure
in the discussion at https://mathoverflow.net/questions/23515#comment-48957.

The sentence defining strict cofinality is implemented by asking for a coproduct
of the ambient object and an image object whose vertex is itself an image object.
The opening paragraph calls for closure under extensions. When both ends of an
ambient cofibration sequence are objects of the subcategory, its middle object
must belong to the subcategory.

The Waldhausen axioms are the zero, cofibration and gluing axioms of sections 1.1
and 1.2 of Algebraic K-theory of spaces. The definition of wS uses the diagonal of its
bisimplicial nerve. Diagonal entries of an S-diagram may be any zero objects. Using
all zero objects gives an equivalent category in each simplicial degree to requiring
the chosen zero. Weak equivalence is tested after realization by the map on path
components and the maps on all positively indexed based homotopy groups. The two
simplicial sets are lifted to a common universe for comparison.

Control. For the example, the first comment on the answer confirms that arrows in
B are componentwise pointed maps. With zero through two nonbasepoints per color in
each source and target, a Python enumeration checked 529 such maps, including 64
injections and 16 bijections. It compared componentwise and wedge injectivity and
bijectivity, and checked that the quotient counts for injections are the differences
in the two color counts. The objects with counts (1, 2) and (2, 1) give distinct
color counts and become isomorphic after forgetting the colors.

Not stated here: The request for general information about the K-theory map and
its cofiber is open-ended. The full-subcategory case adds a hypothesis. The
factorization question in the comments asks for a further example. The K-theory
equivalence is the consequence of the wS claim discussed in the question.
-/

namespace OMA.S_mo_23515

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Topology.Homotopy

universe u v uB vB uC vC

structure Waldhausen (C : Type u) [Category.{v} C] where
  zero : C
  isZero : IsZero zero
  cof : MorphismProperty C
  we : MorphismProperty C
  cof_iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → cof f
  we_iso : ∀ {X Y : C} (f : X ⟶ Y), IsIso f → we f
  cof_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), cof f → cof g → cof (f ≫ g)
  we_comp : ∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z), we f → we g → we (f ≫ g)
  cof_from_zero : ∀ X : C, cof (isZero.to_ X)
  pushout_exists : ∀ {A X Y : C} (f : A ⟶ X) (g : A ⟶ Y),
    cof f → HasPushout f g
  cobase_change : ∀ {A X Y P : C} {f : A ⟶ X} {g : A ⟶ Y}
    {l : X ⟶ P} {r : Y ⟶ P}, cof f → IsPushout f g l r → cof r
  gluing : ∀ {A X Y P A' X' Y' P' : C}
    {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P}
    {f' : A' ⟶ X'} {g' : A' ⟶ Y'} {l' : X' ⟶ P'} {r' : Y' ⟶ P'}
    (a : A ⟶ A') (x : X ⟶ X') (y : Y ⟶ Y') (p : P ⟶ P'),
    cof f → cof f' → IsPushout f g l r → IsPushout f' g' l' r' →
    f ≫ x = a ≫ f' → g ≫ y = a ≫ g' → l ≫ p = x ≫ l' → r ≫ p = y ≫ r' →
    we a → we x → we y → we p

variable {B : Type uB} {C : Type uC} [Category.{vB} B] [Category.{vC} C]

structure Exact (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) : Prop where
  zero : ∀ {X : B}, IsZero X → IsZero (F.obj X)
  cof : ∀ {X Y : B} {f : X ⟶ Y}, b.cof f → c.cof (F.map f)
  we : ∀ {X Y : B} {f : X ⟶ Y}, b.we f → c.we (F.map f)
  pushout : ∀ {A X Y P : B} {f : A ⟶ X} {g : A ⟶ Y} {l : X ⟶ P} {r : Y ⟶ P},
    b.cof f → IsPushout f g l r → IsPushout (F.map f) (F.map g) (F.map l) (F.map r)

def CofiberIn (c : Waldhausen C) (F : B ⥤ C) {X Y : C} (f : X ⟶ Y) : Prop :=
  ∃ (Q : B) (q : Y ⟶ F.obj Q),
    IsPushout f (c.isZero.from_ X) q (c.isZero.to_ (F.obj Q))

structure WaldhausenInclusion (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) : Prop
    extends Exact b c F where
  obj_injective : Function.Injective F.obj
  faithful : F.Faithful
  reflects_we : ∀ {X Y : B} {f : X ⟶ Y}, c.we (F.map f) → b.we f
  cof_of_cofiber : ∀ {X Y : B} {f : X ⟶ Y},
    c.cof (F.map f) → CofiberIn c F (F.map f) → b.cof f

def ExtensionClosed (c : Waldhausen C) (F : B ⥤ C) : Prop :=
  ∀ {A Q : B} {X : C} (i : F.obj A ⟶ X) (q : X ⟶ F.obj Q),
    c.cof i → IsPushout i (c.isZero.from_ (F.obj A)) q (c.isZero.to_ (F.obj Q)) →
    ∃ X' : B, F.obj X' = X

def StrictlyCofinal (F : B ⥤ C) : Prop :=
  ∀ X : C, ∃ (Y Z : B) (l : X ⟶ F.obj Z) (r : F.obj Y ⟶ F.obj Z),
    Nonempty (IsColimit (BinaryCofan.mk l r))

abbrev Ordinal (n : SimplexCategory) := Fin (n.len + 1)

/-- The first coordinate indexes subquotients and the second indexes
the chain of objectwise weak equivalences. -/
abbrev DiagramIndex (n : SimplexCategory) := Arrow (Ordinal n) × Ordinal n

def interval {n : SimplexCategory} {i j : Ordinal n} (h : i ≤ j) : Arrow (Ordinal n) :=
  Arrow.mk (homOfLE h)

def atInterval {n : SimplexCategory} {i j : Ordinal n} (h : i ≤ j) (s : Ordinal n) :
    DiagramIndex n := (interval h, s)

def step {n : SimplexCategory} {i j k l s t : Ordinal n} {hij : i ≤ j} {hkl : k ≤ l}
    (hik : i ≤ k) (hjl : j ≤ l) (hst : s ≤ t) :
    atInterval hij s ⟶ atInterval hkl t :=
  ⟨Arrow.homMk (homOfLE hik) (homOfLE hjl) (Subsingleton.elim _ _), homOfLE hst⟩

structure IsWaldhausenDiagram (c : Waldhausen C) {n : SimplexCategory}
    (A : DiagramIndex n ⥤ C) : Prop where
  zero : ∀ (i s : Ordinal n), IsZero (A.obj (atInterval (le_refl i) s))
  cof : ∀ {i j k s : Ordinal n} (hij : i ≤ j) (hjk : j ≤ k),
    c.cof (A.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
  quotient : ∀ {i j k s : Ordinal n} (hij : i ≤ j) (hjk : j ≤ k),
    IsPushout
      (A.map (step (hij := hij) (hkl := hij.trans hjk) le_rfl hjk (le_refl s)))
      (A.map (step (hij := hij) (hkl := le_refl j) hij le_rfl (le_refl s)))
      (A.map (step (hij := hij.trans hjk) (hkl := hjk) hij le_rfl (le_refl s)))
      (A.map (step (hij := le_refl j) (hkl := hjk) le_rfl hjk (le_refl s)))
  vertical : ∀ {i j s t : Ordinal n} (hij : i ≤ j) (hst : s ≤ t),
    c.we (A.map (step (hij := hij) (hkl := hij) le_rfl le_rfl hst))

def ordinalMap {m n : SimplexCategory} (f : m ⟶ n) : Ordinal m ⥤ Ordinal n where
  obj := f.toOrderHom
  map g := homOfLE (f.toOrderHom.monotone (leOfHom g))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

def diagramIndexMap {m n : SimplexCategory} (f : m ⟶ n) : DiagramIndex m ⥤ DiagramIndex n :=
  (ordinalMap f).mapArrow.prod (ordinalMap f)

abbrev restrictDiagram {c : Waldhausen C} {m n : SimplexCategory}
    {A : DiagramIndex n ⥤ C} (h : IsWaldhausenDiagram c A) (f : m ⟶ n) :
    IsWaldhausenDiagram c (diagramIndexMap f ⋙ A) where
  zero i s := h.zero (f.toOrderHom i) (f.toOrderHom s)
  cof hij hjk := h.cof (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk)
  quotient hij hjk := h.quotient (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hjk)
  vertical hij hst := h.vertical (f.toOrderHom.monotone hij) (f.toOrderHom.monotone hst)

def wS (c : Waldhausen C) : SSet.{max uC vC} where
  obj n := {A : DiagramIndex n.unop ⥤ C // IsWaldhausenDiagram c A}
  map f := ↾fun A ↦ ⟨diagramIndexMap f.unop ⋙ A.val, restrictDiagram A.property f.unop⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def wSMap {b : Waldhausen B} {c : Waldhausen C} {F : B ⥤ C}
    (e : Exact b c F) :
    SSet.uliftFunctor.{max uC vC, max uB vB}.obj (wS b) ⟶
      SSet.uliftFunctor.{max uB vB, max uC vC}.obj (wS c) where
  app _ := ↾fun A ↦ ⟨⟨A.down.val ⋙ F,
    { zero := fun i s ↦ e.zero (A.down.property.zero i s)
      cof := fun hij hjk ↦ e.cof (A.down.property.cof hij hjk)
      quotient := fun hij hjk ↦
        e.pushout (A.down.property.cof hij hjk) (A.down.property.quotient hij hjk)
      vertical := fun hij hst ↦ e.we (A.down.property.vertical hij hst) }⟩⟩
  naturality _ _ _ := rfl

def mapComponents {X Y : TopCat} (f : X ⟶ Y) : ZerothHomotopy X → ZerothHomotopy Y :=
  Quotient.map f (fun _ _ ⟨p⟩ ↦ ⟨p.map f.hom.continuous⟩)

def mapGenLoop {X Y : TopCat} (f : X ⟶ Y) {x : X} {n : ℕ}
    (p : GenLoop (Fin n) X x) : GenLoop (Fin n) Y (f x) :=
  ⟨f.hom.comp p.val, fun y hy ↦ congrArg f (p.property y hy)⟩

def mapHomotopyGroup {X Y : TopCat} (f : X ⟶ Y) (x : X) (n : ℕ) :
    HomotopyGroup.Pi n X x → HomotopyGroup.Pi n Y (f x) :=
  Quotient.map (mapGenLoop f) (fun _ _ ⟨H⟩ ↦ ⟨H.compContinuousMap f.hom⟩)

def WeakHomotopyEquivalence {X Y : TopCat} (f : X ⟶ Y) : Prop :=
  Function.Bijective (mapComponents f) ∧
    ∀ (x : X) (n : ℕ), Function.Bijective (mapHomotopyGroup f x (n + 1))

theorem main : ∀ {B : Type uB} {C : Type uC} [Category.{vB} B] [Category.{vC} C]
    (b : Waldhausen B) (c : Waldhausen C) (F : B ⥤ C) (inc : WaldhausenInclusion b c F),
    ExtensionClosed c F → StrictlyCofinal F →
    WeakHomotopyEquivalence (SSet.toTop.map (wSMap inc.toExact)) := by
  sorry

end OMA.S_mo_23515
