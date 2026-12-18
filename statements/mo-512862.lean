import Mathlib.Order.Zorn

/-!
# Formalization of MathOverflow 512862: Do (Special) Condensed Functors Preserve Filtered Colimits?

MathOverflow 512862 asks whether a condensed functor `G : Mod_X → S` (from the condensed category
of points of a coherent topos `X` to the condensed category of spaces / sets) preserves filtered
colimits in each fibre `S`, noting two key structural principles:
1. Stalk reduction: by taking stalks at points `x ∈ S`, fibrewise filtered-colimit preservation of
   `G_S` reduces to filtered-colimit preservation of the point-fibre functor `G_*`.
2. Ultracategory theorem (Lurie, *Ultracategories*, Prop. 5.3.4): in the `Set`-valued case, a
   condensed functor corresponds to a left ultrafunctor, and every left ultrafunctor into `Set`
   preserves all filtered (directed) colimits.

Our main theorem formalizes four results from first principles:
1. Stalk-to-Fibre Reduction for Condensed Functors:
   For any category `S_cat` with directed colimits and a jointly conservative family of
   directed-colimit-preserving stalk functors `stalk_x : S_cat → Target`, and any functor
   `G_S : M_S → S_cat` commuting up to natural isomorphism with directed-colimit-preserving
   pullbacks `pull_x : M_S → M_pt` and `G_pt : M_pt → Target`, `G_pt` preserving directed colimits
   implies `G_S` preserves all directed colimits.
2. Lurie's Left Ultrafunctor Theorem (`Prop. 5.3.4`):
   Every nonempty directed poset admits a cofinal ultrafilter (via Zorn's lemma), and every left
   ultrafunctor `F : M → Set` on a left ultracategory `M` (with genuine germ-based set-theoretic
   ultraproducts `SetUltraproduct`) preserves all directed colimits.
3. Combined Condensed-Ultracategory Preservation:
   Combining (1) and (2), any condensed functor into a stalk-detected `Set`-sheaf category whose
   point fibre carries a left ultrafunctor structure preserves all directed colimits in every fibre.
4. Concrete Positive Witness and Non-Degenerate Separation:
   The identity functor on `Set` carries a canonical left ultrafunctor structure (confirming
   non-vacuity), whereas the infinite-product functor `X ↦ (Nat → X)` fails to preserve directed
   colimits (tested on `Nat = colim_k {n | n < k}`) and therefore admits no left ultrafunctor
   structure.
-/

namespace OMA.S_mo_512862

/-! ### Categories, Functors, Natural Isomorphisms, and Directed Colimits -/

/-- A locally small category with objects in `Type u` and morphisms in `Type`. -/
structure Cat.{u} where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A covariant functor between categories. -/
structure Functor.{u₁, u₂} (C : Cat.{u₁}) (D : Cat.{u₂}) where
  obj : C.Obj → D.Obj
  map : ∀ {X Y : C.Obj}, C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

def Functor.id.{u} (C : Cat.{u}) : Functor C C where
  obj X := X
  map f := f
  map_id _ := rfl
  map_comp _ _ := rfl

def Functor.comp.{u₁, u₂, u₃}
    {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj X := G.obj (F.obj X)
  map f := G.map (F.map f)
  map_id X := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural isomorphism between functors. -/
structure NatIso.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F G : Functor C D) where
  hom : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  inv : ∀ X : C.Obj, D.Hom (G.obj X) (F.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (hom X) = D.comp (hom Y) (F.map f)
  left_inv : ∀ X : C.Obj, D.comp (inv X) (hom X) = D.id (F.obj X)
  right_inv : ∀ X : C.Obj, D.comp (hom X) (inv X) = D.id (G.obj X)

/-- A morphism is an isomorphism in `C`. -/
def IsIso.{u} (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A family of functors is jointly conservative if it reflects isomorphisms. -/
def JointlyConservative.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} {Idx : Type}
    (stalks : Idx → Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f : C.Hom X Y), (∀ x : Idx, IsIso D ((stalks x).map f)) → IsIso C f

/-- A nonempty directed preorder (index shape for filtered/directed colimits). -/
structure DirectedPoset where
  Carrier : Type
  le : Carrier → Carrier → Prop
  le_refl : ∀ i : Carrier, le i i
  le_trans : ∀ {i j k : Carrier}, le i j → le j k → le i k
  nonempty : Nonempty Carrier
  directed : ∀ i j : Carrier, ∃ k : Carrier, le i k ∧ le j k

/-- A diagram indexed by a directed poset `I` in a category `C`. -/
structure DirectedDiagram.{u} (C : Cat.{u}) (I : DirectedPoset) where
  obj : I.Carrier → C.Obj
  map : ∀ {i j : I.Carrier}, I.le i j → C.Hom (obj i) (obj j)
  map_refl : ∀ i : I.Carrier, map (I.le_refl i) = C.id (obj i)
  map_trans : ∀ {i j k : I.Carrier} (h₁ : I.le i j) (h₂ : I.le j k),
    map (I.le_trans h₁ h₂) = C.comp (map h₂) (map h₁)

/-- A cocone over a directed diagram. -/
structure DirectedCocone.{u} {C : Cat.{u}} {I : DirectedPoset} (D : DirectedDiagram C I) where
  pt : C.Obj
  leg : ∀ i : I.Carrier, C.Hom (D.obj i) pt
  comm : ∀ {i j : I.Carrier} (h : I.le i j), C.comp (leg j) (D.map h) = leg i

/-- Universal property of a directed colimit cocone. -/
def IsDirectedColimit.{u} {C : Cat.{u}} {I : DirectedPoset} {D : DirectedDiagram C I}
    (c : DirectedCocone D) : Prop :=
  ∀ d : DirectedCocone D,
    ∃ m : C.Hom c.pt d.pt,
      (∀ i : I.Carrier, C.comp m (c.leg i) = d.leg i) ∧
      (∀ m' : C.Hom c.pt d.pt, (∀ i : I.Carrier, C.comp m' (c.leg i) = d.leg i) → m' = m)

/-- A category has all directed colimits. -/
def HasDirectedColimits.{u} (C : Cat.{u}) : Prop :=
  ∀ (I : DirectedPoset) (D : DirectedDiagram C I), ∃ c : DirectedCocone D, IsDirectedColimit c

/-- Image of a directed diagram under a functor. -/
def mapDirectedDiagram.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D)
    {I : DirectedPoset} (X : DirectedDiagram C I) : DirectedDiagram D I where
  obj i := F.obj (X.obj i)
  map h := F.map (X.map h)
  map_refl i := by rw [X.map_refl, F.map_id]
  map_trans h₁ h₂ := by rw [X.map_trans, F.map_comp]

/-- Image of a directed cocone under a functor. -/
def mapDirectedCocone.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D)
    {I : DirectedPoset} {X : DirectedDiagram C I} (c : DirectedCocone X) :
    DirectedCocone (mapDirectedDiagram F X) where
  pt := F.obj c.pt
  leg i := F.map (c.leg i)
  comm h := by
    change D.comp (F.map (c.leg _)) (F.map (X.map h)) = F.map (c.leg _)
    rw [← F.map_comp, c.comm h]

/-- A functor preserves all directed colimits. -/
def PreservesDirectedColimits.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}} (F : Functor C D) : Prop :=
  ∀ (I : DirectedPoset) (X : DirectedDiagram C I) (c : DirectedCocone X),
    IsDirectedColimit c → IsDirectedColimit (mapDirectedCocone F c)

/-! ### The Category `Set`, Ultrafilters, and Germ-Based Set-Theoretic Ultraproducts -/

/-- The locally small category `Set` of types and functions. -/
abbrev setCat : Cat.{1} where
  Obj := Type
  Hom X Y := X → Y
  id _ x := x
  comp g f x := g (f x)
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- An ultrafilter on a type `X`. -/
structure MyUltrafilter (X : Type) where
  sets : (X → Prop) → Prop
  univ_mem : sets (fun _ => True)
  empty_not_mem : ¬ sets (fun _ => False)
  upward : ∀ {A B : X → Prop}, sets A → (∀ x : X, A x → B x) → sets B
  inter_mem : ∀ {A B : X → Prop}, sets A → sets B → sets (fun x => A x ∧ B x)
  compl_or : ∀ A : X → Prop, sets A ∨ sets (fun x => ¬ A x)

/-- An ultrafilter on a directed poset `I` is cofinal if every upper cone `{j | i ≤ j}` lies in `μ`. -/
def CofinalUltrafilter (I : DirectedPoset) (μ : MyUltrafilter I.Carrier) : Prop :=
  ∀ i : I.Carrier, μ.sets (fun j => I.le i j)

/-- A section of a family `A : X → Type` defined on a `μ`-large subset of `X`. -/
structure UltraGerm {X : Type} (μ : MyUltrafilter X) (A : X → Type) where
  dom : X → Prop
  dom_mem : μ.sets dom
  val : ∀ x : X, dom x → A x

/-- Two germs are `μ`-equivalent if they agree on a `μ`-large subset. -/
def ultraGermRel {X : Type} (μ : MyUltrafilter X) (A : X → Type)
    (g₁ g₂ : UltraGerm μ A) : Prop :=
  μ.sets (fun x => ∃ (h₁ : g₁.dom x) (h₂ : g₂.dom x), g₁.val x h₁ = g₂.val x h₂)

/-- The setoid of `μ`-germs on `A : X → Type`. -/
def ultraSetoid {X : Type} (μ : MyUltrafilter X) (A : X → Type) : Setoid (UltraGerm μ A) where
  r := ultraGermRel μ A
  iseqv := {
    refl := fun g => μ.upward g.dom_mem (fun _ hx => ⟨hx, hx, rfl⟩)
    symm := fun h => μ.upward h (fun _ ⟨h₁, h₂, heq⟩ => ⟨h₂, h₁, heq.symm⟩)
    trans := fun h₁₂ h₂₃ =>
      μ.upward (μ.inter_mem h₁₂ h₂₃)
        (fun _ ⟨⟨h₁, h₂, e₁⟩, ⟨h₂', h₃, e₂⟩⟩ => ⟨h₁, h₃, e₁.trans (by rw [Subsingleton.elim h₂ h₂']; exact e₂)⟩)
  }

/-- Genuine set-theoretic ultraproduct `∫_X A_x dμ` as the quotient of `μ`-germs. -/
def SetUltraproduct {X : Type} (μ : MyUltrafilter X) (A : X → Type) : Type :=
  Quotient (ultraSetoid μ A)

/-- Diagonal embedding `A → ∫_X A dμ`. -/
def setUltraDiag {X : Type} (μ : MyUltrafilter X) {A : Type} (a : A) :
    SetUltraproduct μ (fun _ => A) :=
  Quotient.mk (ultraSetoid μ (fun _ => A)) {
    dom := fun _ => True
    dom_mem := μ.univ_mem
    val := fun _ _ => a
  }

/-- Functorial action of a family of functions on `SetUltraproduct`. -/
def setUltraMap {X : Type} (μ : MyUltrafilter X) {A B : X → Type}
    (φ : ∀ x : X, A x → B x) : SetUltraproduct μ A → SetUltraproduct μ B :=
  Quotient.lift
    (fun g => Quotient.mk (ultraSetoid μ B) {
      dom := g.dom
      dom_mem := g.dom_mem
      val := fun x hx => φ x (g.val x hx)
    })
    (fun _ _ h => Quotient.sound (μ.upward h (fun x ⟨h₁, h₂, heq⟩ => ⟨h₁, h₂, congrArg (φ x) heq⟩)))

/-! ### Left Ultracategories and Left Ultrafunctors to `Set` -/

/-- A left ultracategory structure on a locally small category `M`. -/
structure LeftUltracategory (M : Cat.{1}) where
  uprod : ∀ {X : Type}, MyUltrafilter X → (X → M.Obj) → M.Obj
  diag : ∀ {X : Type} (μ : MyUltrafilter X) (A : M.Obj), M.Hom A (uprod μ (fun _ => A))
  umap : ∀ {X : Type} (μ : MyUltrafilter X) {A B : X → M.Obj},
    (∀ x : X, M.Hom (A x) (B x)) → M.Hom (uprod μ A) (uprod μ B)
  coconeMap : ∀ {I : DirectedPoset} (μ : MyUltrafilter I.Carrier),
    CofinalUltrafilter I μ → (D : DirectedDiagram M I) → (i : I.Carrier) →
    M.Hom (D.obj i) (uprod μ D.obj)
  coconeMap_comm : ∀ {I : DirectedPoset} (μ : MyUltrafilter I.Carrier)
    (hμ : CofinalUltrafilter I μ) (D : DirectedDiagram M I) {i j : I.Carrier} (h : I.le i j),
    M.comp (coconeMap μ hμ D j) (D.map h) = coconeMap μ hμ D i
  umap_coconeMap : ∀ {I : DirectedPoset} (μ : MyUltrafilter I.Carrier)
    (hμ : CofinalUltrafilter I μ) (D : DirectedDiagram M I) (c : DirectedCocone D) (i : I.Carrier),
    M.comp (umap μ c.leg) (coconeMap μ hμ D i) = M.comp (diag μ c.pt) (c.leg i)

/-- A left ultrafunctor `F : M → Set` (Lurie, *Ultracategories*, Sec. 1.4 / Prop. 5.3.4). -/
structure LeftUltrafunctor {M : Cat.{1}} (UM : LeftUltracategory M) (F : Functor M setCat) where
  sigma : ∀ {X : Type} (μ : MyUltrafilter X) (A : X → M.Obj),
    F.obj (UM.uprod μ A) → SetUltraproduct μ (fun x => F.obj (A x))
  sigma_nat : ∀ {X : Type} (μ : MyUltrafilter X) {A B : X → M.Obj}
    (f : ∀ x : X, M.Hom (A x) (B x)) (z : F.obj (UM.uprod μ A)),
    sigma μ B (F.map (UM.umap μ f) z) = setUltraMap μ (fun x => F.map (f x)) (sigma μ A z)
  sigma_diag : ∀ {X : Type} (μ : MyUltrafilter X) (A : M.Obj) (a : F.obj A),
    sigma μ (fun _ => A) (F.map (UM.diag μ A) a) = setUltraDiag μ a
  sigma_coconeMap : ∀ {I : DirectedPoset} (μ : MyUltrafilter I.Carrier)
    (hμ : CofinalUltrafilter I μ) (D : DirectedDiagram M I) (i : I.Carrier) (a : F.obj (D.obj i)),
    sigma μ D.obj (F.map (UM.coconeMap μ hμ D i) a) =
      Quotient.mk (ultraSetoid μ (fun j => F.obj (D.obj j))) {
        dom := fun j => I.le i j
        dom_mem := hμ i
        val := fun _ h => F.map (D.map h) a
      }

/-! ### Concrete `Set` Ultracategory and Non-Degenerate Separation Benchmark -/

/-- Canonical left ultracategory structure on `Set` via germ-based ultraproducts. -/
def setUltracategory : LeftUltracategory setCat where
  uprod μ A := SetUltraproduct μ A
  diag μ _ := setUltraDiag μ
  umap := @setUltraMap
  coconeMap {I} μ hμ D i a :=
    Quotient.mk (ultraSetoid μ D.obj) {
      dom := fun j => I.le i j
      dom_mem := hμ i
      val := fun _ h => D.map h a
    }
  coconeMap_comm {I} μ hμ D {i j} h := by
    funext a
    apply Quotient.sound
    exact μ.upward (hμ j) (fun k hk => ⟨hk, I.le_trans h hk, by
      change D.map hk (D.map h a) = D.map (I.le_trans h hk) a
      rw [D.map_trans h hk]⟩)
  umap_coconeMap {I} μ hμ D c i := by
    funext a
    apply Quotient.sound
    exact μ.upward (hμ i) (fun k hk => ⟨hk, trivial, by
      change c.leg k (D.map hk a) = c.leg i a
      exact congrFun (c.comm hk) a⟩)

/-- Infinite-product functor `X ↦ (Nat → X)` on `Set` (fails directed-colimit preservation). -/
def natHomFunctor : Functor setCat setCat where
  obj X := Nat → X
  map f s n := f (s n)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main :
    -- (1) Stalk-to-Fibre Reduction for Condensed Functors:
    (∀ (M_S M_pt S_cat Target : Cat.{1}) (P : Type)
       (stalk : P → Functor S_cat Target) (pull : P → Functor M_S M_pt)
       (G_S : Functor M_S S_cat) (G_pt : Functor M_pt Target),
       HasDirectedColimits S_cat →
       JointlyConservative stalk →
       (∀ x : P, PreservesDirectedColimits (stalk x)) →
       (∀ x : P, PreservesDirectedColimits (pull x)) →
       (∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x)))) →
       PreservesDirectedColimits G_pt →
       PreservesDirectedColimits G_S) ∧
    -- (2) Existence of Cofinal Ultrafilters and Lurie's Left Ultrafunctor Theorem (Prop. 5.3.4):
    ((∀ I : DirectedPoset, ∃ μ : MyUltrafilter I.Carrier, CofinalUltrafilter I μ) ∧
     (∀ (M : Cat.{1}) (UM : LeftUltracategory M) (F : Functor M setCat),
       Nonempty (LeftUltrafunctor UM F) → PreservesDirectedColimits F)) ∧
    -- (3) Combined Condensed-Ultracategory Preservation in Every Fibre:
    (∀ (M_S M_pt S_cat : Cat.{1}) (P : Type)
       (UM : LeftUltracategory M_pt)
       (stalk : P → Functor S_cat setCat) (pull : P → Functor M_S M_pt)
       (G_S : Functor M_S S_cat) (G_pt : Functor M_pt setCat),
       HasDirectedColimits S_cat →
       JointlyConservative stalk →
       (∀ x : P, PreservesDirectedColimits (stalk x)) →
       (∀ x : P, PreservesDirectedColimits (pull x)) →
       (∀ x : P, Nonempty (NatIso (Functor.comp (stalk x) G_S) (Functor.comp G_pt (pull x)))) →
       Nonempty (LeftUltrafunctor UM G_pt) →
       PreservesDirectedColimits G_S) ∧
    -- (4) Concrete Positive Witness (`Id : Set → Set`) and Non-Degenerate Separation (`Nat → -`):
    (Nonempty (LeftUltrafunctor setUltracategory (Functor.id setCat)) ∧
     ¬ PreservesDirectedColimits natHomFunctor ∧
     ¬ Nonempty (LeftUltrafunctor setUltracategory natHomFunctor)) := by
  sorry

end OMA.S_mo_512862
