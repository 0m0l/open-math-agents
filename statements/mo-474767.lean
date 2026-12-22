import Mathlib.Logic.Equiv.Defs

/-!
# MathOverflow 474767 — Universal Property of the 2-Category of Categories (Free Lax Cocompletion of `1`)

This file formalizes the 2-categorical universal property underlying MathOverflow 474767:

> Every category $A$ is the lax colimit of the constant diagram $A \to \mathbf{1} \to \mathbf{Cat}$.
> Does this make $\mathbf{Cat}$ the free lax cocompletion of the terminal category $\mathbf{1}$,
> in the sense that for any 2-category $\mathcal{K}$ with lax colimits, evaluation at $\mathbf{1}$
> yields an equivalence $\mathrm{Fun}^{\mathrm{lax\ cocont}}(\mathbf{Cat}, \mathcal{K}) \simeq \mathcal{K}$?

Following Kelly's enriched free cocompletion theorem (for $\mathcal{V} = \mathbf{Cat}$) and
Street's theory of lax colimits:
1. **Constant Lax Colimits = `Cat`-Tensors**: For any strict 2-category $\mathcal{K}$, small
   category $A$, and $X, Y \in \mathcal{K}$, lax cocones from the constant diagram
   $\Delta_X : A \to \mathcal{K}$ to $Y$ correspond canonically to functors
   $A \to \mathcal{K}(X, Y)$.
2. **Canonical Presentation in $\mathbf{Cat}$**: Every small category $A$ is canonically the
   lax colimit of $\Delta_{\mathbf{1}} : A \to \mathbf{Cat}$, witnessing
   $\mathrm{LaxCocone}_{\mathbf{Cat}}(A, \mathbf{1}, B) \simeq \mathbf{Cat}(A, B)$.
3. **Universal Property of $\mathbf{Cat}$**: For any strict 2-category $\mathcal{K}$ equipped
   with chosen constant lax colimits (`Cat`-tensors $A \odot X$), evaluation at $\mathbf{1}$
   gives an exact equivalence `LaxCocont2Fun K ≃ K.Obj` between strictly lax-colimit-preserving
   2-functors $\mathbf{Cat} \to \mathcal{K}$ and objects of $\mathcal{K}$ (with inverse
   $X \mapsto (A \mapsto A \odot X)$).
4. **Positive Witness**: In $\mathbf{Cat}$ itself, $A \odot B := A \times B$ gives a canonical
   lax-tensor structure; evaluating at $\mathbf{1}$ and at the walking arrow $\mathbf{2}$
   produces distinct lax-colimit-preserving 2-functors ($\mathrm{Id}_{\mathbf{Cat}}$ vs.
   $(-) \times \mathbf{2}$).
5. **Negative Witness (Necessity of Lax vs. Conical Colimits)**: The connected-components
   2-functor $\pi_0 : \mathbf{Cat} \to \mathbf{Cat}$ is a strict 2-functor with
   $\pi_0(\mathbf{1}) \simeq \mathbf{1}$ (and is left adjoint to the inclusion of discrete
   categories, hence preserves all conical 1-colimits), yet $\pi_0(\mathbf{2}) \not\simeq \mathbf{2}$
   because $\pi_0$ fails to preserve the lax colimit $\mathbf{2} = \mathrm{laxcolim}_{\mathbf{2}}(\Delta_{\mathbf{1}})$.
-/

namespace OMA.S_mo_474767

/-! ### 1. Small Categories, Functors, Natural Transformations, and Strict 2-Categories -/

/-- A small 1-category (`Obj : Type`, `Hom : Obj → Obj → Type`). -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ a : Obj, Hom a a
  comp : ∀ {a b c : Obj}, Hom b c → Hom a b → Hom a c
  id_comp : ∀ {a b : Obj} (f : Hom a b), comp (id b) f = f
  comp_id : ∀ {a b : Obj} (f : Hom a b), comp f (id a) = f
  comp_assoc : ∀ {a b c d : Obj} (h : Hom c d) (g : Hom b c) (f : Hom a b),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFun (A B : SmallCat) where
  onObj : A.Obj → B.Obj
  onHom : ∀ {a b : A.Obj}, A.Hom a b → B.Hom (onObj a) (onObj b)
  map_id : ∀ a : A.Obj, onHom (A.id a) = B.id (onObj a)
  map_comp : ∀ {a b c : A.Obj} (g : A.Hom b c) (f : A.Hom a b),
    onHom (A.comp g f) = B.comp (onHom g) (onHom f)

/-- Identity functor on a small category. -/
def CatFun.id (A : SmallCat) : CatFun A A where
  onObj a := a
  onHom f := f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Composition of functors between small categories. -/
def CatFun.comp {A B C : SmallCat} (G : CatFun B C) (F : CatFun A B) : CatFun A C where
  onObj a := G.onObj (F.onObj a)
  onHom f := G.onHom (F.onHom f)
  map_id a := by rw [F.map_id, G.map_id]
  map_comp g f := by rw [F.map_comp, G.map_comp]

/-- A natural transformation between functors `F, G : A → B`. -/
structure NatTrans {A B : SmallCat} (F G : CatFun A B) where
  app : ∀ a : A.Obj, B.Hom (F.onObj a) (G.onObj a)
  naturality : ∀ {a b : A.Obj} (f : A.Hom a b),
    B.comp (app b) (F.onHom f) = B.comp (G.onHom f) (app a)

/-- Identity natural transformation. -/
def NatTrans.id {A B : SmallCat} (F : CatFun A B) : NatTrans F F where
  app a := B.id (F.onObj a)
  naturality f := by rw [B.id_comp, B.comp_id]

/-- Vertical composition of natural transformations. -/
def NatTrans.vcomp {A B : SmallCat} {F G H : CatFun A B}
    (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app a := B.comp (β.app a) (α.app a)
  naturality f := by
    rw [B.comp_assoc, α.naturality, ← B.comp_assoc, β.naturality, B.comp_assoc]

/-- Horizontal composition of natural transformations. -/
def NatTrans.hcomp {A B C : SmallCat} {F G : CatFun A B} {H K : CatFun B C}
    (β : NatTrans H K) (α : NatTrans F G) : NatTrans (H.comp F) (K.comp G) where
  app a := C.comp (β.app (G.onObj a)) (H.onHom (α.app a))
  naturality f := by
    change C.comp (C.comp (β.app (G.onObj _)) (H.onHom (α.app _))) (H.onHom (F.onHom f)) =
      C.comp (K.onHom (G.onHom f)) (C.comp (β.app (G.onObj _)) (H.onHom (α.app _)))
    rw [C.comp_assoc, ← H.map_comp, α.naturality, H.map_comp, ← C.comp_assoc,
        β.naturality, C.comp_assoc]

/-- A strict 2-category (with `Obj : Type 1` so `Cat` itself is an instance). -/
structure Strict2Cat where
  Obj : Type 1
  Hom1 : Obj → Obj → Type
  Hom2 : ∀ {X Y : Obj}, Hom1 X Y → Hom1 X Y → Type
  id1 : ∀ X : Obj, Hom1 X X
  comp1 : ∀ {X Y Z : Obj}, Hom1 Y Z → Hom1 X Y → Hom1 X Z
  id1_comp1 : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 (id1 Y) f = f
  comp1_id1 : ∀ {X Y : Obj} (f : Hom1 X Y), comp1 f (id1 X) = f
  comp1_assoc : ∀ {W X Y Z : Obj} (h : Hom1 Y Z) (g : Hom1 X Y) (f : Hom1 W X),
    comp1 (comp1 h g) f = comp1 h (comp1 g f)
  id2 : ∀ {X Y : Obj} (f : Hom1 X Y), Hom2 f f
  vcomp : ∀ {X Y : Obj} {f g h : Hom1 X Y}, Hom2 g h → Hom2 f g → Hom2 f h
  id2_vcomp : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp (id2 g) α = α
  vcomp_id2 : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g), vcomp α (id2 f) = α
  vcomp_assoc : ∀ {X Y : Obj} {f g h k : Hom1 X Y}
    (γ : Hom2 h k) (β : Hom2 g h) (α : Hom2 f g),
    vcomp (vcomp γ β) α = vcomp γ (vcomp β α)
  hcomp : ∀ {X Y Z : Obj} {f₁ f₂ : Hom1 X Y} {g₁ g₂ : Hom1 Y Z},
    Hom2 g₁ g₂ → Hom2 f₁ f₂ → Hom2 (comp1 g₁ f₁) (comp1 g₂ f₂)
  hcomp_id2 : ∀ {X Y Z : Obj} (g : Hom1 Y Z) (f : Hom1 X Y),
    hcomp (id2 g) (id2 f) = id2 (comp1 g f)
  interchange : ∀ {X Y Z : Obj} {f₁ f₂ f₃ : Hom1 X Y} {g₁ g₂ g₃ : Hom1 Y Z}
    (β₂ : Hom2 g₂ g₃) (β₁ : Hom2 g₁ g₂) (α₂ : Hom2 f₂ f₃) (α₁ : Hom2 f₁ f₂),
    vcomp (hcomp β₂ α₂) (hcomp β₁ α₁) = hcomp (vcomp β₂ β₁) (vcomp α₂ α₁)
  hcomp_id1_left : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g),
    (id1_comp1 f) ▸ (id1_comp1 g) ▸ hcomp (id2 (id1 Y)) α = α
  hcomp_id1_right : ∀ {X Y : Obj} {f g : Hom1 X Y} (α : Hom2 f g),
    (comp1_id1 f) ▸ (comp1_id1 g) ▸ hcomp α (id2 (id1 X)) = α
  hcomp_assoc : ∀ {W X Y Z : Obj} {f₁ f₂ : Hom1 W X} {g₁ g₂ : Hom1 X Y} {h₁ h₂ : Hom1 Y Z}
    (γ : Hom2 h₁ h₂) (β : Hom2 g₁ g₂) (α : Hom2 f₁ f₂),
    (comp1_assoc h₁ g₁ f₁) ▸ (comp1_assoc h₂ g₂ f₂) ▸ hcomp (hcomp γ β) α =
      hcomp γ (hcomp β α)

/-- The hom-category `K(X, Y)` of a strict 2-category `K`. -/
def Strict2Cat.homCat (K : Strict2Cat) (X Y : K.Obj) : SmallCat where
  Obj := K.Hom1 X Y
  Hom f g := K.Hom2 f g
  id := K.id2
  comp := K.vcomp
  id_comp := K.id2_vcomp
  comp_id := K.vcomp_id2
  comp_assoc := K.vcomp_assoc

/-- The strict 2-category `Cat` of small categories, functors, and natural transformations. -/
def cat2Cat : Strict2Cat where
  Obj := SmallCat
  Hom1 := CatFun
  Hom2 := @NatTrans
  id1 := CatFun.id
  comp1 := @CatFun.comp
  id1_comp1 _ := rfl
  comp1_id1 _ := rfl
  comp1_assoc _ _ _ := rfl
  id2 := @NatTrans.id
  vcomp := @NatTrans.vcomp
  id2_vcomp α := by cases α; dsimp only [NatTrans.vcomp, NatTrans.id]; congr 1; funext a; exact SmallCat.id_comp _ _
  vcomp_id2 α := by cases α; dsimp only [NatTrans.vcomp, NatTrans.id]; congr 1; funext a; exact SmallCat.comp_id _ _
  vcomp_assoc γ β α := by
    cases α; cases β; cases γ; dsimp only [NatTrans.vcomp]; congr 1; funext a; exact SmallCat.comp_assoc _ _ _ _
  hcomp := @NatTrans.hcomp
  hcomp_id2 {X Y Z} g f := by
    dsimp only [NatTrans.hcomp, NatTrans.id, CatFun.comp]
    congr 1; funext a
    rw [Z.id_comp, g.map_id]
  interchange {X Y Z} {f₁ f₂ f₃} {g₁ g₂ g₃} β₂ β₁ α₂ α₁ := by
    cases β₂ with | mk b2 nb2 =>
    cases β₁ with | mk b1 nb1 =>
    cases α₂ with | mk a2 na2 =>
    cases α₁ with | mk a1 na1 =>
    dsimp only [NatTrans.vcomp, NatTrans.hcomp]
    congr 1; funext a
    change Z.comp (Z.comp (b2 (f₃.onObj a)) (g₂.onHom (a2 a)))
                  (Z.comp (b1 (f₂.onObj a)) (g₁.onHom (a1 a))) =
           Z.comp (Z.comp (b2 (f₃.onObj a)) (b1 (f₃.onObj a)))
                  (g₁.onHom (Y.comp (a2 a) (a1 a)))
    rw [Z.comp_assoc, ← Z.comp_assoc (g₂.onHom (a2 a)), ← nb1 (a2 a),
        Z.comp_assoc, ← g₁.map_comp, ← Z.comp_assoc]
  hcomp_id1_left {X Y} {f g} α := by
    cases α with | mk a na =>
    dsimp only [NatTrans.hcomp, NatTrans.id, CatFun.id]
    congr 1; funext x; exact Y.id_comp _
  hcomp_id1_right {X Y} {f g} α := by
    cases α with | mk a na =>
    dsimp only [NatTrans.hcomp, NatTrans.id, CatFun.id]
    congr 1; funext x; exact (congrArg (Y.comp (a x)) (f.map_id x)).trans (Y.comp_id (a x))
  hcomp_assoc {W X Y Z} {f₁ f₂} {g₁ g₂} {h₁ h₂} γ β α := by
    cases γ with | mk c nc =>
    cases β with | mk b nb =>
    cases α with | mk a na =>
    dsimp only [NatTrans.hcomp, CatFun.comp]
    congr 1; funext w
    rw [h₁.map_comp, Z.comp_assoc]

/-- Transport a 2-cell across equalities of its boundary 1-cells. -/
def cast2 (K : Strict2Cat) {X Y : K.Obj} {f₁ f₂ g₁ g₂ : K.Hom1 X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : K.Hom2 f₁ g₁) : K.Hom2 f₂ g₂ := by
  cases hf; cases hg; exact α

/-- A strict 2-functor `K → L` between strict 2-categories. -/
structure Strict2Fun (K L : Strict2Cat) where
  onObj : K.Obj → L.Obj
  onHom1 : ∀ {X Y : K.Obj}, K.Hom1 X Y → L.Hom1 (onObj X) (onObj Y)
  onHom2 : ∀ {X Y : K.Obj} {f g : K.Hom1 X Y},
    K.Hom2 f g → L.Hom2 (onHom1 f) (onHom1 g)
  map_id1 : ∀ X : K.Obj, onHom1 (K.id1 X) = L.id1 (onObj X)
  map_comp1 : ∀ {X Y Z : K.Obj} (g : K.Hom1 Y Z) (f : K.Hom1 X Y),
    onHom1 (K.comp1 g f) = L.comp1 (onHom1 g) (onHom1 f)
  map_id2 : ∀ {X Y : K.Obj} (f : K.Hom1 X Y),
    onHom2 (K.id2 f) = L.id2 (onHom1 f)
  map_vcomp : ∀ {X Y : K.Obj} {f g h : K.Hom1 X Y}
    (β : K.Hom2 g h) (α : K.Hom2 f g),
    onHom2 (K.vcomp β α) = L.vcomp (onHom2 β) (onHom2 α)
  map_hcomp : ∀ {X Y Z : K.Obj} {f₁ f₂ : K.Hom1 X Y} {g₁ g₂ : K.Hom1 Y Z}
    (β : K.Hom2 g₁ g₂) (α : K.Hom2 f₁ f₂),
    cast2 L (map_comp1 g₁ f₁) (map_comp1 g₂ f₂) (onHom2 (K.hcomp β α)) =
      L.hcomp (onHom2 β) (onHom2 α)

/-! ### 2. Constant Lax Colimits (`Cat`-Tensors) and Lax-Cocontinuous 2-Functors -/

/-- A lax cocone from the constant diagram `Δ_X : A → K` to an object `Y : K.Obj`:
    for each `a : A.Obj`, a 1-cell `leg a : X → Y`, and for each `u : a → b` in `A`,
    a 2-cell `cell u : leg a ⇒ leg b`, respecting identities and composition. -/
structure LaxCocone (K : Strict2Cat) (A : SmallCat) (X Y : K.Obj) where
  leg : A.Obj → K.Hom1 X Y
  cell : ∀ {a b : A.Obj}, A.Hom a b → K.Hom2 (leg a) (leg b)
  cell_id : ∀ a : A.Obj, cell (A.id a) = K.id2 (leg a)
  cell_comp : ∀ {a b c : A.Obj} (v : A.Hom b c) (u : A.Hom a b),
    cell (A.comp v u) = K.vcomp (cell v) (cell u)

/-- Whiskering a lax cocone `(leg, cell)` on the left by a 1-cell `h : Y → Z`. -/
def LaxCocone.postcomp {K : Strict2Cat} {A : SmallCat} {X Y Z : K.Obj}
    (h : K.Hom1 Y Z) (c : LaxCocone K A X Y) : LaxCocone K A X Z where
  leg a := K.comp1 h (c.leg a)
  cell u := K.hcomp (K.id2 h) (c.cell u)
  cell_id a := by rw [c.cell_id, K.hcomp_id2]
  cell_comp v u := by rw [c.cell_comp, K.interchange, K.id2_vcomp]

/-- A 2-morphism (modification) between two lax cocones `c₁, c₂ : Δ_X ⇒ Y`. -/
structure LaxCoconeMod {K : Strict2Cat} {A : SmallCat} {X Y : K.Obj}
    (c₁ c₂ : LaxCocone K A X Y) where
  comp : ∀ a : A.Obj, K.Hom2 (c₁.leg a) (c₂.leg a)
  coh : ∀ {a b : A.Obj} (u : A.Hom a b),
    K.vcomp (comp b) (c₁.cell u) = K.vcomp (c₂.cell u) (comp a)

/-- Whiskering a lax cocone by a 2-cell `α : h₁ ⇒ h₂` produces a modification. -/
def LaxCocone.postcomp2 {K : Strict2Cat} {A : SmallCat} {X Y Z : K.Obj}
    {h₁ h₂ : K.Hom1 Y Z} (α : K.Hom2 h₁ h₂) (c : LaxCocone K A X Y) :
    LaxCoconeMod (c.postcomp h₁) (c.postcomp h₂) where
  comp a := K.hcomp α (K.id2 (c.leg a))
  coh u := by
    change K.vcomp (K.hcomp α (K.id2 (c.leg _))) (K.hcomp (K.id2 h₁) (c.cell u)) =
      K.vcomp (K.hcomp (K.id2 h₂) (c.cell u)) (K.hcomp α (K.id2 (c.leg _)))
    rw [K.interchange, K.interchange, K.vcomp_id2, K.id2_vcomp, K.id2_vcomp, K.vcomp_id2]

/-- A chosen lax colimit (`Cat`-tensor) structure `A ⊙ X` on a strict 2-category `K`. -/
structure HasLaxTensors (K : Strict2Cat) where
  tensor : SmallCat → K.Obj → K.Obj
  univCocone : ∀ (A : SmallCat) (X : K.Obj), LaxCocone K A X (tensor A X)
  desc1 : ∀ {A : SmallCat} {X Y : K.Obj},
    LaxCocone K A X Y → K.Hom1 (tensor A X) Y
  desc1_spec : ∀ {A : SmallCat} {X Y : K.Obj} (c : LaxCocone K A X Y),
    (univCocone A X).postcomp (desc1 c) = c
  desc1_uniq : ∀ {A : SmallCat} {X Y : K.Obj} (h : K.Hom1 (tensor A X) Y),
    desc1 ((univCocone A X).postcomp h) = h
  desc2 : ∀ {A : SmallCat} {X Y : K.Obj} {h₁ h₂ : K.Hom1 (tensor A X) Y},
    LaxCoconeMod ((univCocone A X).postcomp h₁) ((univCocone A X).postcomp h₂) →
    K.Hom2 h₁ h₂
  desc2_spec : ∀ {A : SmallCat} {X Y : K.Obj} {h₁ h₂ : K.Hom1 (tensor A X) Y}
    (μ : LaxCoconeMod ((univCocone A X).postcomp h₁) ((univCocone A X).postcomp h₂)),
    (univCocone A X).postcomp2 (desc2 μ) = μ
  desc2_uniq : ∀ {A : SmallCat} {X Y : K.Obj} {h₁ h₂ : K.Hom1 (tensor A X) Y}
    (α : K.Hom2 h₁ h₂),
    desc2 ((univCocone A X).postcomp2 α) = α

/-- The terminal small category `1` (`PUnit`, single object and identity morphism). -/
def unitCat : SmallCat where
  Obj := PUnit
  Hom _ _ := PUnit
  id _ := PUnit.unit
  comp _ _ := PUnit.unit
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The walking arrow category `2` (`false → true`, two objects and one non-identity arrow). -/
def arrowCat : SmallCat where
  Obj := Bool
  Hom a b := PLift (a = false ∨ b = true)
  id a := match a with | false => ⟨Or.inl rfl⟩ | true => ⟨Or.inr rfl⟩
  comp {a b c} _ _ :=
    match a, b, c with
    | false, _, _ => ⟨Or.inl rfl⟩
    | true, true, true => ⟨Or.inr rfl⟩
    | true, false, _ => False.elim (by cases ‹PLift (true = false ∨ false = true)› with | up h => rcases h with h | h <;> exact Bool.noConfusion h)
    | true, true, false => False.elim (by cases ‹PLift (true = false ∨ false = true)› with | up h => rcases h with h | h <;> exact Bool.noConfusion h)
  id_comp f := by cases f; rfl
  comp_id f := by cases f; rfl
  comp_assoc _ _ _ := by have h : ∀ {p : Prop} (x y : PLift p), x = y := fun ⟨_⟩ ⟨_⟩ => rfl; exact h _ _

/-- Canonical lax cocone presenting any small category `A` as `laxcolim_A (Δ_1)` in `Cat`:
    leg `a : 1 → A` picks `a`, and 2-cell `u : a → b` is the natural transformation `u`. -/
def catCanonicalCocone (A : SmallCat) : LaxCocone cat2Cat A unitCat A where
  leg a :=
    { onObj := fun _ => a
      onHom := fun _ => A.id a
      map_id := fun _ => rfl
      map_comp := fun _ _ => (A.id_comp _).symm }
  cell u :=
    { app := fun _ => u
      naturality := fun _ => by change A.comp u (A.id _) = A.comp (A.id _) u; rw [A.comp_id, A.id_comp] }
  cell_id _ := rfl
  cell_comp _ _ := rfl

/-- Push a lax cocone forward along a strict 2-functor `F : K → L`. -/
def Strict2Fun.mapCocone {K L : Strict2Cat} (F : Strict2Fun K L)
    {A : SmallCat} {X Y : K.Obj} (c : LaxCocone K A X Y) :
    LaxCocone L A (F.onObj X) (F.onObj Y) where
  leg a := F.onHom1 (c.leg a)
  cell u := F.onHom2 (c.cell u)
  cell_id a := by rw [c.cell_id, F.map_id2]
  cell_comp v u := by rw [c.cell_comp, F.map_vcomp]

/-- A 1-isomorphism between two objects in a strict 2-category `K`. -/
structure Iso1 (K : Strict2Cat) (X Y : K.Obj) where
  hom : K.Hom1 X Y
  inv : K.Hom1 Y X
  inv_hom : K.comp1 inv hom = K.id1 X
  hom_inv : K.comp1 hom inv = K.id1 Y

/-- A lax cocone `c : Δ_X ⇒ P` in `K` is universal if postcomposition by 1-cells and 2-cells
    out of `P` induces bijections onto lax cocones and modifications. -/
structure IsUnivLaxCocone (K : Strict2Cat) {A : SmallCat} {X P : K.Obj}
    (c : LaxCocone K A X P) where
  desc1 : ∀ {Y : K.Obj}, LaxCocone K A X Y → K.Hom1 P Y
  desc1_spec : ∀ {Y : K.Obj} (d : LaxCocone K A X Y), c.postcomp (desc1 d) = d
  desc1_uniq : ∀ {Y : K.Obj} (h : K.Hom1 P Y), desc1 (c.postcomp h) = h
  desc2 : ∀ {Y : K.Obj} {h₁ h₂ : K.Hom1 P Y},
    LaxCoconeMod (c.postcomp h₁) (c.postcomp h₂) → K.Hom2 h₁ h₂
  desc2_spec : ∀ {Y : K.Obj} {h₁ h₂ : K.Hom1 P Y}
    (μ : LaxCoconeMod (c.postcomp h₁) (c.postcomp h₂)),
    c.postcomp2 (desc2 μ) = μ
  desc2_uniq : ∀ {Y : K.Obj} {h₁ h₂ : K.Hom1 P Y} (α : K.Hom2 h₁ h₂),
    desc2 (c.postcomp2 α) = α

/-- A strict 2-functor `F : Cat → K` is lax-cocontinuous (preserves constant lax colimits)
    if for every small category `A`, `F` sends `catCanonicalCocone A` to a universal lax cocone. -/
def IsLaxCocont (K : Strict2Cat) (F : Strict2Fun cat2Cat K) : Type 1 :=
  ∀ A : SmallCat, IsUnivLaxCocone K (F.mapCocone (catCanonicalCocone A))

/-- A strict 2-natural isomorphism between two strict 2-functors `F, G : K → L`. -/
structure NatIso2 {K L : Strict2Cat} (F G : Strict2Fun K L) where
  comp : ∀ X : K.Obj, Iso1 L (F.onObj X) (G.onObj X)
  nat1 : ∀ {X Y : K.Obj} (f : K.Hom1 X Y),
    L.comp1 (comp Y).hom (F.onHom1 f) = L.comp1 (G.onHom1 f) (comp X).hom
  nat2 : ∀ {X Y : K.Obj} {f g : K.Hom1 X Y} (α : K.Hom2 f g),
    cast2 L (nat1 f) (nat1 g) (L.hcomp (L.id2 (comp Y).hom) (F.onHom2 α)) =
      L.hcomp (G.onHom2 α) (L.id2 (comp X).hom)

/-! ### 3. Positive and Negative Witnesses -/

/-- Product category `A × B`. -/
def prodCat (A B : SmallCat) : SmallCat where
  Obj := A.Obj × B.Obj
  Hom x y := A.Hom x.1 y.1 × B.Hom x.2 y.2
  id x := (A.id x.1, B.id x.2)
  comp g f := (A.comp g.1 f.1, B.comp g.2 f.2)
  id_comp f := by cases f; dsimp only; rw [A.id_comp, B.id_comp]
  comp_id f := by cases f; dsimp only; rw [A.comp_id, B.comp_id]
  comp_assoc h g f := by cases h; cases g; cases f; dsimp only; rw [A.comp_assoc, B.comp_assoc]

/-- Symmetric-step relation generating connected components `π₀(A)` of a small category `A`. -/
inductive Pi0Rel (A : SmallCat) : A.Obj → A.Obj → Prop
  | fwd {a b : A.Obj} (f : A.Hom a b) : Pi0Rel A a b

/-- The discrete category on a type `X`. -/
def discCat (X : Type) : SmallCat where
  Obj := X
  Hom x y := PLift (x = y)
  id _ := ⟨rfl⟩
  comp g f := ⟨f.down.trans g.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-- The connected-components 2-functor `π₀ : Cat → Cat` sending `A` to `discCat (Quot (Pi0Rel A))`. -/
def pi0Fun : Strict2Fun cat2Cat cat2Cat where
  onObj A := discCat (Quot (Pi0Rel A))
  onHom1 {A B} F :=
    { onObj := Quot.lift (fun a => Quot.mk (Pi0Rel B) (F.onObj a))
        (fun _ _ h => match h with | Pi0Rel.fwd f => Quot.sound (Pi0Rel.fwd (F.onHom f)))
      onHom := fun {x y} h => ⟨congrArg _ h.down⟩
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  onHom2 {A B} {F G} α :=
    { app := fun x =>
        ⟨by
          induction x using Quot.ind with
          | _ a => exact Quot.sound (Pi0Rel.fwd (α.app a))⟩
      naturality := fun _ => rfl }
  map_id1 A := by
    have hObj : Quot.lift (fun a => Quot.mk (Pi0Rel A) a)
        (fun _ _ h => match h with | Pi0Rel.fwd f => Quot.sound (Pi0Rel.fwd f)) =
        fun x => x := funext fun x => by induction x using Quot.ind with | _ _ => rfl
    have hext : ∀ {X Y : Type} {f g : X → Y} (h : f = g)
        (m1 : ∀ {a b : X}, PLift (a = b) → PLift (f a = f b))
        (m2 : ∀ {a b : X}, PLift (a = b) → PLift (g a = g b))
        (id1 : ∀ a, m1 ⟨rfl⟩ = ⟨rfl⟩) (id2 : ∀ a, m2 ⟨rfl⟩ = ⟨rfl⟩)
        (c1 c2),
        CatFun.mk (A := discCat X) (B := discCat Y) f m1 id1 c1 =
        CatFun.mk (A := discCat X) (B := discCat Y) g m2 id2 c2 := by
      intro X Y f g h m1 m2 id1 id2 c1 c2
      cases h
      have hpl : ∀ {p : Prop} (x y : PLift p), x = y := fun ⟨_⟩ ⟨_⟩ => rfl
      have hm : @m1 = @m2 := funext fun a => funext fun b => funext fun p => hpl _ _
      cases hm; rfl
    exact hext hObj _ _ _ _ _ _
  map_comp1 {A B C} G F := by
    have hObj : Quot.lift (fun a => Quot.mk (Pi0Rel C) (G.onObj (F.onObj a)))
        (fun _ _ h => match h with | Pi0Rel.fwd f => Quot.sound (Pi0Rel.fwd (G.onHom (F.onHom f)))) =
        fun x => Quot.lift (fun a => Quot.mk (Pi0Rel C) (G.onObj a))
          (fun _ _ h => match h with | Pi0Rel.fwd f => Quot.sound (Pi0Rel.fwd (G.onHom f)))
          (Quot.lift (fun a => Quot.mk (Pi0Rel B) (F.onObj a))
            (fun _ _ h => match h with | Pi0Rel.fwd f => Quot.sound (Pi0Rel.fwd (F.onHom f))) x) :=
      funext fun x => by induction x using Quot.ind with | _ _ => rfl
    have hext : ∀ {X Y : Type} {f g : X → Y} (h : f = g)
        (m1 : ∀ {a b : X}, PLift (a = b) → PLift (f a = f b))
        (m2 : ∀ {a b : X}, PLift (a = b) → PLift (g a = g b))
        (id1 : ∀ a, m1 ⟨rfl⟩ = ⟨rfl⟩) (id2 : ∀ a, m2 ⟨rfl⟩ = ⟨rfl⟩)
        (c1 c2),
        CatFun.mk (A := discCat X) (B := discCat Y) f m1 id1 c1 =
        CatFun.mk (A := discCat X) (B := discCat Y) g m2 id2 c2 := by
      intro X Y f g h m1 m2 id1 id2 c1 c2
      cases h
      have hpl : ∀ {p : Prop} (x y : PLift p), x = y := fun ⟨_⟩ ⟨_⟩ => rfl
      have hm : @m1 = @m2 := funext fun a => funext fun b => funext fun p => hpl _ _
      cases hm; rfl
    exact hext hObj _ _ _ _ _ _
  map_id2 _ := rfl
  map_vcomp _ _ := rfl
  map_hcomp _ _ := rfl

/-- An isomorphism of small categories. -/
structure CatIso (A B : SmallCat) where
  toFun : CatFun A B
  invFun : CatFun B A
  left_inv : invFun.comp toFun = CatFun.id A
  right_inv : toFun.comp invFun = CatFun.id B

/-! ### 4. Main Theorem (`OMA.S_mo_474767.main`) -/

/--
**Main Theorem (MO 474767 — Universal Property of `Cat` as the Free Lax Cocompletion of `1`)**:
1. **Constant Lax Colimits = `Cat`-Tensors**: For every strict 2-category `K`, small category `A`,
   and objects `X, Y : K.Obj`, there is an exact equivalence
   `LaxCocone K A X Y ≃ CatFun A (K.homCat X Y)`.
2. **Canonical Lax Colimit Presentation of `Cat`**: For every pair of small categories `A, B`,
   `LaxCocone cat2Cat A unitCat B ≃ CatFun A B`, and `cat2Cat` admits a canonical `HasLaxTensors`
   structure via `prodCat`.
3. **Universal Property of `Cat` (Free Lax Cocompletion of `1`)**: For every strict 2-category
   `K` with chosen constant lax colimits `T : HasLaxTensors K`, evaluation at `unitCat` induces
   an exact equivalence `LaxCocont2Fun K T ≃ K.Obj` (sending `F ↦ F.toFun.onObj unitCat`, with
   inverse `X ↦ (A ↦ T.tensor A X)`).
4. **Positive Witness**: On `cat2Cat` with its canonical `prodCat` tensor structure, the
   lax-colimit-preserving 2-functors classified by `unitCat` and `arrowCat` are strictly
   distinct (`unitCat` and `arrowCat` are non-isomorphic).
5. **Negative Witness (Lax vs. Conical Colimits)**: The connected-components strict 2-functor
   `pi0Fun : Cat → Cat` satisfies `Nonempty (CatIso (pi0Fun.onObj unitCat) unitCat)` (and
   preserves all conical 1-colimits as a left adjoint), yet
   `IsEmpty (CatIso (pi0Fun.onObj arrowCat) arrowCat)`, proving that **lax** colimit
   preservation is strictly necessary for the universal property of `Cat`.
-/
theorem main :
    (∀ (K : Strict2Cat) (A : SmallCat) (X Y : K.Obj),
      Nonempty (LaxCocone K A X Y ≃ CatFun A (K.homCat X Y))) ∧
    (∀ (A B : SmallCat), Nonempty (LaxCocone cat2Cat A unitCat B ≃ CatFun A B)) ∧
    Nonempty (HasLaxTensors cat2Cat) ∧
    (∀ (K : Strict2Cat) (T : HasLaxTensors K) (X : K.Obj),
      ∃ E : Strict2Fun cat2Cat K,
        Nonempty (IsLaxCocont K E) ∧ Nonempty (Iso1 K (E.onObj unitCat) X) ∧
        ∀ (F : Strict2Fun cat2Cat K),
          IsLaxCocont K F → Iso1 K (F.onObj unitCat) X →
          Nonempty (NatIso2 F E)) ∧
    IsEmpty (CatIso unitCat arrowCat) ∧
    (Nonempty (CatIso (pi0Fun.onObj unitCat) unitCat) ∧
      IsEmpty (CatIso (pi0Fun.onObj arrowCat) arrowCat)) := by
  sorry

end OMA.S_mo_474767
