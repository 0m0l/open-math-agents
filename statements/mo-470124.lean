import Mathlib.Init

/-!
# MathOverflow 470124: Animating cocartesian fibrations

This file formalizes the core categorical and simplicial theory showing how the animation
of a cocartesian fibration `p : ℰ → 𝒞` yields a cocartesian fibration of `∞`-categories:

1. **Cocartesian Fibrations and Grothendieck Unstraightening**:
   We define small categories, functors, natural transformations, `p`-cocartesian morphisms
   via their exact universal property, and cloven cocartesian fibrations, and state that for
   every functor `Φ : 𝒞 → Cat`, the Grothendieck construction `∫ Φ → 𝒞` is a cocartesian
   fibration.
2. **Simplicial Animation Level (`s(p) : Fun(Δᵒᵖ, ℰ) → Fun(Δᵒᵖ, 𝒞)`)**:
   For any small diagram category `I` (in particular `I = Δᵒᵖ`, the simplicial presentation
   of animation) and any cloven cocartesian fibration `p : ℰ → 𝒞`, postcomposition
   `p_* : Fun(I, ℰ) → Fun(I, 𝒞)` is a cocartesian fibration, and a natural transformation
   `α` in `Fun(I, ℰ)` is `p_*`-cocartesian if and only if each component `α_i` is
   `p`-cocartesian in `ℰ`.
3. **Lurie `∞`-Categorical Cocartesian Fibration on Nerves and Simplicial Homotopy Pushforward**:
   - Using simplicial sets, standard simplices `Δⁿ`, and horns `Λⁿ_k`, we define inner
     fibrations (`IsInnerFib`), `∞`-categorical cocartesian edges (`IsInfCocartEdge`, via
     lifting against left horns `Λⁿ_0 ↪ Δⁿ` for all `n ≥ 2`), and `∞`-categorical cocartesian
     fibrations (`IsInfCocartFib`).
   - For any cloven cocartesian fibration `p : ℰ → 𝒞`, its nerve `N(p) : N(ℰ) → N(𝒞)` is an
     `IsInfCocartFib`, an edge `u` in `N(ℰ)` is `N(p)`-cocartesian iff `u` is `p`-cocartesian
     in `ℰ`, and in particular `N(s(p)) : N(Fun(Δᵒᵖ, ℰ)) → N(Fun(Δᵒᵖ, 𝒞))` is an
     `∞`-categorical cocartesian fibration.
   - For any simplicial map `α : X → Y` in `Fun(Δᵒᵖ, 𝒞)`, the cocartesian pushforward
     functor `α_!` preserves fiberwise simplicial homotopies and fiberwise simplicial
     homotopy equivalences.
4. **Concrete Non-Trivial Witness (`cod : Ar(FinSet) → FinSet`)**:
   The codomain projection on the arrow category of finite sets `Ar(FinSet) → FinSet`
   admits a cloven cocartesian fibration structure with non-trivial fibers and non-trivial
   cocartesian pushforward, realizing the universal animated cocartesian fibration.
-/

namespace OMA.S_mo_470124

/-! ## 1. Categories, Functors, Natural Transformations, and Cocartesian Fibrations -/

/-- A small category. -/
structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : {X Y : Obj} → (f : Hom X Y) → comp (id Y) f = f
  comp_id : {X Y : Obj} → (f : Hom X Y) → comp f (id X) = f
  assoc : {W X Y Z : Obj} → (h : Hom Y Z) → (g : Hom X Y) → (f : Hom W X) →
    comp (comp h g) f = comp h (comp g f)

/-- Transporting a morphism along equalities of endpoints. -/
def homCast {C : Cat} {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

/-- The opposite category `Cᵒᵖ`. -/
def opCat (C : Cat) : Cat where
  Obj := C.Obj
  Hom := fun X Y => C.Hom Y X
  id := C.id
  comp := fun g f => C.comp f g
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc := fun h g f => (C.assoc f g h).symm

/-- A functor between small categories. -/
structure Functor (C D : Cat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : (X : C.Obj) → map (C.id X) = D.id (obj X)
  map_comp : {X Y Z : C.Obj} → (g : C.Hom Y Z) → (f : C.Hom X Y) →
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor. -/
def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation `α : F ⇒ G`. -/
structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : (X : C.Obj) → D.Hom (F.obj X) (G.obj X)
  naturality : {X Y : C.Obj} → (f : C.Hom X Y) →
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- The functor category `Fun(I, C)`. -/
def funCat (I C : Cat) : Cat where
  Obj := Functor I C
  Hom := NatTrans
  id := fun F =>
    { app := fun X => C.id (F.obj X)
      naturality := fun f => (C.comp_id (F.map f)).trans (C.id_comp (F.map f)).symm }
  comp := fun {F G H} β α =>
    { app := fun X => C.comp (β.app X) (α.app X)
      naturality := fun f => by
        rw [← C.assoc, β.naturality f, C.assoc, α.naturality f, ← C.assoc] }
  id_comp := fun α => by
    cases α with
    | mk app nat =>
      congr 1; funext X; exact C.id_comp (app X)
  comp_id := fun α => by
    cases α with
    | mk app nat =>
      congr 1; funext X; exact C.comp_id (app X)
  assoc := fun γ β α => by
    congr 1; funext X; exact C.assoc (γ.app X) (β.app X) (α.app X)

/-- Postcomposition functor `p_* : Fun(I, E) → Fun(I, C)` induced by `p : E → C`. -/
def postcompFun (I : Cat) {E C : Cat} (p : Functor E C) : Functor (funCat I E) (funCat I C) where
  obj := fun F => Functor.comp p F
  map := fun {F G} α =>
    { app := fun X => p.map (α.app X)
      naturality := fun f => by
        dsimp only [Functor.comp]
        rw [← p.map_comp, α.naturality f, p.map_comp] }
  map_id := fun F => by
    dsimp only [funCat]
    congr 1; funext X; exact p.map_id (F.obj X)
  map_comp := fun β α => by
    dsimp only [funCat]
    congr 1; funext X; exact p.map_comp (β.app X) (α.app X)

/-- Universal property of a `p`-cocartesian morphism `u : x → y` in `E`. -/
def IsCocartesian {E C : Cat} (p : Functor E C) {x y : E.Obj} (u : E.Hom x y) : Prop :=
  ∀ (z : E.Obj) (v : E.Hom x z) (h : C.Hom (p.obj y) (p.obj z)),
    C.comp h (p.map u) = p.map v →
    ∃ w : E.Hom y z, p.map w = h ∧ E.comp w u = v ∧
      ∀ w' : E.Hom y z, p.map w' = h → E.comp w' u = v → w' = w

/-- A functor `p : E → C` is a cocartesian fibration if every morphism `f : p(x) → d`
    admits a `p`-cocartesian lift starting at `x`. -/
def CocartFib {E C : Cat} (p : Functor E C) : Prop :=
  ∀ (x : E.Obj) (d : C.Obj) (f : C.Hom (p.obj x) d),
    ∃ (y : E.Obj) (hy : p.obj y = d) (u : E.Hom x y),
      homCast rfl hy (p.map u) = f ∧ IsCocartesian p u

/-- A cloven cocartesian fibration packages explicit chosen cocartesian lifts. -/
structure ClovenCocartFib {E C : Cat} (p : Functor E C) where
  liftObj : (x : E.Obj) → {d : C.Obj} → C.Hom (p.obj x) d → E.Obj
  liftObj_proj : (x : E.Obj) → {d : C.Obj} → (f : C.Hom (p.obj x) d) → p.obj (liftObj x f) = d
  liftMor : (x : E.Obj) → {d : C.Obj} → (f : C.Hom (p.obj x) d) → E.Hom x (liftObj x f)
  liftMor_proj : (x : E.Obj) → {d : C.Obj} → (f : C.Hom (p.obj x) d) →
    homCast rfl (liftObj_proj x f) (p.map (liftMor x f)) = f
  liftMor_cocart : (x : E.Obj) → {d : C.Obj} → (f : C.Hom (p.obj x) d) →
    IsCocartesian p (liftMor x f)

/-! ## 2. Grothendieck Construction (Unstraightening) -/

/-- A strict diagram of small categories `Φ : C → Cat`. -/
structure CatDiagram (C : Cat) where
  fib : C.Obj → Cat
  push : {c d : C.Obj} → C.Hom c d → Functor (fib c) (fib d)
  push_id : (c : C.Obj) → push (C.id c) = Functor.id (fib c)
  push_comp : {a b c : C.Obj} → (g : C.Hom b c) → (f : C.Hom a b) →
    push (C.comp g f) = Functor.comp (push g) (push f)

/-- An object of the Grothendieck construction `∫ Φ`. -/
structure GrothObj {C : Cat} (Φ : CatDiagram C) where
  base : C.Obj
  fiber : (Φ.fib base).Obj

/-- A morphism in the Grothendieck construction `∫ Φ`. -/
structure GrothHom {C : Cat} {Φ : CatDiagram C} (x y : GrothObj Φ) where
  baseMor : C.Hom x.base y.base
  fibMor : (Φ.fib y.base).Hom ((Φ.push baseMor).obj x.fiber) y.fiber

/-- The Grothendieck construction `∫ Φ` of a diagram `Φ : C → Cat`. -/
def grothCat {C : Cat} (Φ : CatDiagram C) : Cat where
  Obj := GrothObj Φ
  Hom := GrothHom
  id := fun x =>
    { baseMor := C.id x.base
      fibMor := homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_id x.base)).symm rfl ((Φ.fib x.base).id x.fiber) }
  comp := fun {x y z} v u =>
    { baseMor := C.comp v.baseMor u.baseMor
      fibMor :=
        (Φ.fib z.base).comp v.fibMor
          (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_comp v.baseMor u.baseMor)).symm rfl
            ((Φ.push v.baseMor).map u.fibMor)) }
  id_comp := fun {x y} u => by
    cases u with
    | mk f α =>
      have hbase : C.comp (C.id y.base) f = f := C.id_comp f
      have hmid :
          (Φ.fib y.base).comp
            (homCast (congrArg (fun K => K.obj y.fiber) (Φ.push_id y.base)).symm rfl ((Φ.fib y.base).id y.fiber))
            (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_comp (C.id y.base) f)).symm rfl
              ((Φ.push (C.id y.base)).map α)) =
          homCast (congrArg (fun g => (Φ.push g).obj x.fiber) hbase.symm) rfl α := by
        have hstep : ∀ (G : Functor (Φ.fib y.base) (Φ.fib y.base)) (hG : G = Functor.id (Φ.fib y.base))
            (K : Functor (Φ.fib x.base) (Φ.fib y.base)) (hK : K = Functor.comp G (Φ.push f))
            (hKf : K = Φ.push f),
            (Φ.fib y.base).comp
              (homCast (congrArg (fun K => K.obj y.fiber) hG).symm rfl ((Φ.fib y.base).id y.fiber))
              (homCast (congrArg (fun K => K.obj x.fiber) hK).symm rfl (G.map α)) =
            homCast (congrArg (fun K => K.obj x.fiber) hKf).symm rfl α := by
          intro G hG K hK hKf
          subst hG; subst hK
          exact (Φ.fib y.base).id_comp α
        exact hstep (Φ.push (C.id y.base)) (Φ.push_id y.base)
          (Φ.push (C.comp (C.id y.base) f)) (Φ.push_comp (C.id y.base) f) (congrArg Φ.push hbase)
      have hmk : ∀ (g₁ g₂ : C.Hom x.base y.base) (hg : g₁ = g₂)
          (β₁ : (Φ.fib y.base).Hom ((Φ.push g₁).obj x.fiber) y.fiber)
          (β₂ : (Φ.fib y.base).Hom ((Φ.push g₂).obj x.fiber) y.fiber),
          β₁ = homCast (congrArg (fun g => (Φ.push g).obj x.fiber) hg.symm) rfl β₂ →
          (⟨g₁, β₁⟩ : GrothHom x y) = ⟨g₂, β₂⟩ := by
        intro g₁ g₂ hg β₁ β₂ hβ; subst hg; subst hβ; rfl
      exact hmk (C.comp (C.id y.base) f) f hbase _ α hmid
  comp_id := fun {x y} u => by
    cases u with
    | mk f α =>
      have hbase : C.comp f (C.id x.base) = f := C.comp_id f
      have hmid :
          (Φ.fib y.base).comp α
            (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_comp f (C.id x.base))).symm rfl
              ((Φ.push f).map
                (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_id x.base)).symm rfl ((Φ.fib x.base).id x.fiber)))) =
          homCast (congrArg (fun g => (Φ.push g).obj x.fiber) hbase.symm) rfl α := by
        have hstep : ∀ (G : Functor (Φ.fib x.base) (Φ.fib x.base)) (hG : G = Functor.id (Φ.fib x.base))
            (K : Functor (Φ.fib x.base) (Φ.fib y.base)) (hK : K = Functor.comp (Φ.push f) G)
            (hKf : K = Φ.push f),
            (Φ.fib y.base).comp α
              (homCast (congrArg (fun K => K.obj x.fiber) hK).symm rfl
                ((Φ.push f).map
                  (homCast (congrArg (fun K => K.obj x.fiber) hG).symm rfl ((Φ.fib x.base).id x.fiber)))) =
            homCast (congrArg (fun K => K.obj x.fiber) hKf).symm rfl α := by
          intro G hG K hK hKf
          subst hG; subst hK
          change (Φ.fib y.base).comp α ((Φ.push f).map ((Φ.fib x.base).id x.fiber)) = α
          rw [(Φ.push f).map_id, (Φ.fib y.base).comp_id]
        exact hstep (Φ.push (C.id x.base)) (Φ.push_id x.base)
          (Φ.push (C.comp f (C.id x.base))) (Φ.push_comp f (C.id x.base)) (congrArg Φ.push hbase)
      have hmk : ∀ (g₁ g₂ : C.Hom x.base y.base) (hg : g₁ = g₂)
          (β₁ : (Φ.fib y.base).Hom ((Φ.push g₁).obj x.fiber) y.fiber)
          (β₂ : (Φ.fib y.base).Hom ((Φ.push g₂).obj x.fiber) y.fiber),
          β₁ = homCast (congrArg (fun g => (Φ.push g).obj x.fiber) hg.symm) rfl β₂ →
          (⟨g₁, β₁⟩ : GrothHom x y) = ⟨g₂, β₂⟩ := by
        intro g₁ g₂ hg β₁ β₂ hβ; subst hg; subst hβ; rfl
      exact hmk (C.comp f (C.id x.base)) f hbase _ α hmid
  assoc := fun {w x y z} v₃ v₂ v₁ => by
    cases v₃ with | mk h γ =>
    cases v₂ with | mk g β =>
    cases v₁ with | mk f α =>
      have hbase : C.comp (C.comp h g) f = C.comp h (C.comp g f) := C.assoc h g f
      have hmid :
          (Φ.fib z.base).comp
            ((Φ.fib z.base).comp γ
              (homCast (congrArg (fun K => K.obj x.fiber) (Φ.push_comp h g)).symm rfl ((Φ.push h).map β)))
            (homCast (congrArg (fun K => K.obj w.fiber) (Φ.push_comp (C.comp h g) f)).symm rfl
              ((Φ.push (C.comp h g)).map α)) =
          homCast (congrArg (fun k => (Φ.push k).obj w.fiber) hbase.symm) rfl
            ((Φ.fib z.base).comp γ
              (homCast (congrArg (fun K => K.obj w.fiber) (Φ.push_comp h (C.comp g f))).symm rfl
                ((Φ.push h).map
                  ((Φ.fib y.base).comp β
                    (homCast (congrArg (fun K => K.obj w.fiber) (Φ.push_comp g f)).symm rfl ((Φ.push g).map α)))))) := by
        have hstep :
            ∀ (K_hg : Functor (Φ.fib x.base) (Φ.fib z.base)) (h_hg : K_hg = Functor.comp (Φ.push h) (Φ.push g))
              (K_gf : Functor (Φ.fib w.base) (Φ.fib y.base)) (h_gf : K_gf = Functor.comp (Φ.push g) (Φ.push f))
              (K_L : Functor (Φ.fib w.base) (Φ.fib z.base)) (h_L : K_L = Functor.comp K_hg (Φ.push f))
              (K_R : Functor (Φ.fib w.base) (Φ.fib z.base)) (h_R : K_R = Functor.comp (Φ.push h) K_gf)
              (h_LR : K_L = K_R),
            (Φ.fib z.base).comp
              ((Φ.fib z.base).comp γ (homCast (congrArg (fun K => K.obj x.fiber) h_hg).symm rfl ((Φ.push h).map β)))
              (homCast (congrArg (fun K => K.obj w.fiber) h_L).symm rfl (K_hg.map α)) =
            homCast (congrArg (fun K => K.obj w.fiber) h_LR).symm rfl
              ((Φ.fib z.base).comp γ
                (homCast (congrArg (fun K => K.obj w.fiber) h_R).symm rfl
                  ((Φ.push h).map
                    ((Φ.fib y.base).comp β (homCast (congrArg (fun K => K.obj w.fiber) h_gf).symm rfl ((Φ.push g).map α)))))) := by
          intro K_hg h_hg K_gf h_gf K_L h_L K_R h_R h_LR
          subst h_hg; subst h_gf; subst h_L; subst h_R
          change (Φ.fib z.base).comp ((Φ.fib z.base).comp γ ((Φ.push h).map β))
              ((Φ.push h).map ((Φ.push g).map α)) =
            (Φ.fib z.base).comp γ ((Φ.push h).map ((Φ.fib y.base).comp β ((Φ.push g).map α)))
          rw [(Φ.fib z.base).assoc, ← (Φ.push h).map_comp]
        exact hstep (Φ.push (C.comp h g)) (Φ.push_comp h g)
          (Φ.push (C.comp g f)) (Φ.push_comp g f)
          (Φ.push (C.comp (C.comp h g) f)) (Φ.push_comp (C.comp h g) f)
          (Φ.push (C.comp h (C.comp g f))) (Φ.push_comp h (C.comp g f))
          (congrArg Φ.push hbase)
      have hmk : ∀ (k₁ k₂ : C.Hom w.base z.base) (hk : k₁ = k₂)
          (δ₁ : (Φ.fib z.base).Hom ((Φ.push k₁).obj w.fiber) z.fiber)
          (δ₂ : (Φ.fib z.base).Hom ((Φ.push k₂).obj w.fiber) z.fiber),
          δ₁ = homCast (congrArg (fun k => (Φ.push k).obj w.fiber) hk.symm) rfl δ₂ →
          (⟨k₁, δ₁⟩ : GrothHom w z) = ⟨k₂, δ₂⟩ := by
        intro k₁ k₂ hk δ₁ δ₂ hδ; subst hk; subst hδ; rfl
      exact hmk (C.comp (C.comp h g) f) (C.comp h (C.comp g f)) hbase _ _ hmid

/-- The canonical projection `∫ Φ → C`. -/
def grothProj {C : Cat} (Φ : CatDiagram C) : Functor (grothCat Φ) C where
  obj := GrothObj.base
  map := GrothHom.baseMor
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## 3. Simplex Category, Simplicial Sets, Horns, Nerves, and `∞`-Cocartesian Fibrations -/

/-- Order-preserving maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimpHom (m n : Nat) where
  fn : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i ≤ j → fn i ≤ fn j

/-- The simplex category `Δ`. -/
def simplexCat : Cat where
  Obj := Nat
  Hom := SimpHom
  id := fun n => ⟨fun i => i, fun _ _ h => h⟩
  comp := fun g f => ⟨fun i => g.fn (f.fn i), fun _ _ h => g.mono _ _ (f.mono _ _ h)⟩
  id_comp := fun f => by cases f; rfl
  comp_id := fun f => by cases f; rfl
  assoc := fun _ _ _ => rfl

/-- The `i`-th coface map `δ_i : [n] → [n+1]` (skipping `i : Fin (n+2)`). -/
def cofaceMap {n : Nat} (i : Fin (n + 2)) : SimpHom n (n + 1) where
  fn := fun k =>
    if h : k.1 < i.1 then ⟨k.1, by omega⟩ else ⟨k.1 + 1, by omega⟩
  mono := fun a b hab => by
    by_cases ha : a.1 < i.1 <;> by_cases hb : b.1 < i.1 <;> simp only [ha, hb, ↓reduceDIte] <;>
      exact Fin.le_def.mpr (by dsimp only; have := Fin.le_def.mp hab; omega)

/-- The `i`-th codegeneracy map `σ_i : [n+1] → [n]` (repeating `i : Fin (n+1)`). -/
def codegMap {n : Nat} (i : Fin (n + 1)) : SimpHom (n + 1) n where
  fn := fun k =>
    if h : k.1 ≤ i.1 then ⟨k.1, by omega⟩ else ⟨k.1 - 1, by omega⟩
  mono := fun a b hab => by
    by_cases ha : a.1 ≤ i.1 <;> by_cases hb : b.1 ≤ i.1 <;> simp only [ha, hb, ↓reduceDIte] <;>
      exact Fin.le_def.mpr (by dsimp only; have := Fin.le_def.mp hab; omega)

/-- A simplicial set `X : Δᵒᵖ → Set`. -/
structure SimpSet where
  obj : Nat → Type
  map : {m n : Nat} → SimpHom m n → obj n → obj m
  map_id : {n : Nat} → (x : obj n) → map (simplexCat.id n) x = x
  map_comp : {k m n : Nat} → (g : SimpHom m n) → (f : SimpHom k m) → (x : obj n) →
    map (simplexCat.comp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SimpMap (X Y : SimpSet) where
  app : (n : Nat) → X.obj n → Y.obj n
  nat : {m n : Nat} → (f : SimpHom m n) → (x : X.obj n) → app m (X.map f x) = Y.map f (app n x)

/-- Composition of simplicial maps. -/
def SimpMap.comp {X Y Z : SimpSet} (g : SimpMap Y Z) (f : SimpMap X Y) : SimpMap X Z where
  app := fun n x => g.app n (f.app n x)
  nat := fun φ x => by rw [f.nat, g.nat]

/-- The standard `n`-simplex `Δⁿ`. -/
def stdSimplex (n : Nat) : SimpSet where
  obj := fun m => SimpHom m n
  map := fun f σ => simplexCat.comp σ f
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The `(n, k)`-horn `Λⁿ_k ⊆ Δⁿ` (`k : Fin (n+1)`): simplices whose image omits some vertex `j ≠ k`. -/
def horn (n : Nat) (k : Fin (n + 1)) : SimpSet where
  obj := fun m => { σ : SimpHom m n // ∃ j : Fin (n + 1), j ≠ k ∧ ∀ i : Fin (m + 1), σ.fn i ≠ j }
  map := fun f σ => ⟨simplexCat.comp σ.1 f, let ⟨j, hjk, hj⟩ := σ.2; ⟨j, hjk, fun i => hj (f.fn i)⟩⟩
  map_id := fun σ => by cases σ; rfl
  map_comp := fun _ _ _ => rfl

/-- The horn inclusion `Λⁿ_k ↪ Δⁿ`. -/
def hornIncl (n : Nat) (k : Fin (n + 1)) : SimpMap (horn n k) (stdSimplex n) where
  app := fun _ σ => σ.1
  nat := fun _ _ => rfl

/-- The canonical `(0, 1)`-edge `[1] → [n]` for `n ≥ 1`. -/
def edge01 (n : Nat) (hn : 1 ≤ n) : SimpHom 1 n where
  fn := fun i => ⟨i.1, by omega⟩
  mono := fun _ _ h => h

/-- The `(0, 1)`-edge lies in the left horn `Λⁿ_0` for every `n ≥ 2` (it omits vertex `n ≠ 0`). -/
def edge01InHorn0 (n : Nat) (hn : 2 ≤ n) : (horn n ⟨0, by omega⟩).obj 1 :=
  ⟨edge01 n (by omega), ⟨⟨n, by omega⟩, fun h => by have := congrArg Fin.val h; dsimp at this; omega,
    fun i h => by have := congrArg Fin.val h; dsimp [edge01] at this; omega⟩⟩

/-- Constant map `[0] → [1]` picking vertex `0` (source of an edge). -/
def vert0 : SimpHom 0 1 where
  fn := fun _ => ⟨0, by decide⟩
  mono := fun _ _ _ => Nat.le_refl _

/-- Lurie inner fibration of simplicial sets: lifting against all inner horns `Λⁿ_k ↪ Δⁿ` (`0 < k < n`). -/
def IsInnerFib {X S : SimpSet} (q : SimpMap X S) : Prop :=
  ∀ (n : Nat) (k : Fin (n + 1)), 0 < k.1 → k.1 < n →
    ∀ (f : SimpMap (horn n k) X) (g : SimpMap (stdSimplex n) S),
      SimpMap.comp q f = SimpMap.comp g (hornIncl n k) →
      ∃ h : SimpMap (stdSimplex n) X,
        SimpMap.comp h (hornIncl n k) = f ∧ SimpMap.comp q h = g

/-- Lurie `∞`-categorical `q`-cocartesian edge `e ∈ X₁`: lifting against all left horns
    `Λⁿ_0 ↪ Δⁿ` (`n ≥ 2`) whose `(0, 1)`-edge is `e`. -/
def IsInfCocartEdge {X S : SimpSet} (q : SimpMap X S) (e : X.obj 1) : Prop :=
  ∀ (n : Nat) (hn : 2 ≤ n)
    (f : SimpMap (horn n ⟨0, by omega⟩) X) (g : SimpMap (stdSimplex n) S),
    SimpMap.comp q f = SimpMap.comp g (hornIncl n ⟨0, by omega⟩) →
    f.app 1 (edge01InHorn0 n hn) = e →
    ∃ h : SimpMap (stdSimplex n) X,
      SimpMap.comp h (hornIncl n ⟨0, by omega⟩) = f ∧ SimpMap.comp q h = g

/-- Lurie `∞`-categorical cocartesian fibration of simplicial sets. -/
def IsInfCocartFib {X S : SimpSet} (q : SimpMap X S) : Prop :=
  IsInnerFib q ∧
  ∀ (x : X.obj 0) (s : S.obj 1), S.map vert0 s = q.app 0 x →
    ∃ e : X.obj 1, X.map vert0 e = x ∧ q.app 1 e = s ∧ IsInfCocartEdge q e

/-- An `n`-simplex of the nerve `N(C)` of a category `C`: a functor `[n] → C`. -/
structure NerveSimplex (C : Cat) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  mor : ∀ i j : Fin (n + 1), i ≤ j → C.Hom (obj i) (obj j)
  mor_id : ∀ i : Fin (n + 1), mor i i (Nat.le_refl i.1) = C.id (obj i)
  mor_comp : ∀ (i j k : Fin (n + 1)) (hij : i ≤ j) (hjk : j ≤ k),
    C.comp (mor j k hjk) (mor i j hij) = mor i k (Nat.le_trans hij hjk)

/-- The nerve `N(C)` of a small category `C`. -/
def nerve (C : Cat) : SimpSet where
  obj := NerveSimplex C
  map := fun f σ =>
    { obj := fun i => σ.obj (f.fn i)
      mor := fun i j hij => σ.mor (f.fn i) (f.fn j) (f.mono i j hij)
      mor_id := fun i => σ.mor_id (f.fn i)
      mor_comp := fun i j k hij hjk => σ.mor_comp (f.fn i) (f.fn j) (f.fn k) (f.mono i j hij) (f.mono j k hjk) }
  map_id := fun σ => by cases σ; rfl
  map_comp := fun _ _ _ => rfl

/-- The nerve map `N(F) : N(C) → N(D)` induced by a functor `F : C → D`. -/
def nerveMap {C D : Cat} (F : Functor C D) : SimpMap (nerve C) (nerve D) where
  app := fun _ σ =>
    { obj := fun i => F.obj (σ.obj i)
      mor := fun i j hij => F.map (σ.mor i j hij)
      mor_id := fun i => by rw [σ.mor_id, F.map_id]
      mor_comp := fun i j k hij hjk => by rw [← F.map_comp, σ.mor_comp] }
  nat := fun _ _ => rfl

/-- Viewing a morphism `u : x → y` in `C` as a 1-simplex in `N(C)`. -/
def morToEdge {C : Cat} {x y : C.Obj} (u : C.Hom x y) : (nerve C).obj 1 where
  obj := fun | ⟨0, _⟩ => x | ⟨1, _⟩ => y
  mor := fun i j hij =>
    match i, j, hij with
    | ⟨0, _⟩, ⟨0, _⟩, _ => C.id x
    | ⟨0, _⟩, ⟨1, _⟩, _ => u
    | ⟨1, _⟩, ⟨1, _⟩, _ => C.id y
    | ⟨1, _⟩, ⟨0, _⟩, h => False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
  mor_id := fun i => by
    match i with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
  mor_comp := fun i j k hij hjk => by
    match i, j, k, hij, hjk with
    | ⟨0, _⟩, ⟨0, _⟩, ⟨0, _⟩, _, _ => exact C.id_comp (C.id x)
    | ⟨0, _⟩, ⟨0, _⟩, ⟨1, _⟩, _, _ => exact C.comp_id u
    | ⟨0, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp u
    | ⟨1, _⟩, ⟨1, _⟩, ⟨1, _⟩, _, _ => exact C.id_comp (C.id y)
    | ⟨0, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨1, _⟩, ⟨0, _⟩, _, h, _ => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)
    | ⟨1, _⟩, ⟨1, _⟩, ⟨0, _⟩, _, h => exact False.elim (by have := Fin.le_def.mp h; dsimp only at this; omega)

/-! ## 4. Simplicial Objects and Fiberwise Simplicial Homotopies -/

/-- The category `sC = Fun(Δᵒᵖ, C)` of simplicial objects in `C`. -/
abbrev SimpObjCat (C : Cat) : Cat := funCat (opCat simplexCat) C

/-- A fiberwise simplicial homotopy `u ~ v` over `X : sC` between two morphisms
    `u, v : E → E'` in `sE` lying over `id_X` (so `p(h_i) = s_i^X`). -/
structure FiberSimpHomotopy {E C : Cat} (p : Functor E C)
    {X : (SimpObjCat C).Obj} {E₁ E₂ : (SimpObjCat E).Obj}
    (hE₁ : Functor.comp p E₁ = X) (hE₂ : Functor.comp p E₂ = X)
    (u v : (SimpObjCat E).Hom E₁ E₂) where
  h : (n : Nat) → (i : Fin (n + 1)) → E.Hom (E₁.obj n) (E₂.obj (n + 1))
  proj : (n : Nat) → (i : Fin (n + 1)) →
    homCast (congrArg (fun K => K.obj n) hE₁) (congrArg (fun K => K.obj (n + 1)) hE₂) (p.map (h n i)) = X.map (codegMap i)
  d0_h0 : (n : Nat) →
    E.comp (E₂.map (cofaceMap ⟨0, by omega⟩)) (h n ⟨0, by omega⟩) = u.app n
  dn1_hn : (n : Nat) →
    E.comp (E₂.map (cofaceMap ⟨n + 1, by omega⟩)) (h n ⟨n, by omega⟩) = v.app n
  d_h_lt : (n : Nat) → (i : Fin (n + 3)) → (j : Fin (n + 2)) → (hij : i.1 < j.1) →
    E.comp (E₂.map (cofaceMap i)) (h (n + 1) j) =
      E.comp (h n ⟨j.1 - 1, by omega⟩) (E₁.map (cofaceMap ⟨i.1, by omega⟩))
  d_h_eq : (n : Nat) → (j : Fin n) →
    E.comp (E₂.map (cofaceMap ⟨j.1 + 1, by omega⟩)) (h n ⟨j.1 + 1, by omega⟩) =
      E.comp (E₂.map (cofaceMap ⟨j.1 + 1, by omega⟩)) (h n ⟨j.1, by omega⟩)
  d_h_gt : (n : Nat) → (i : Fin (n + 3)) → (j : Fin (n + 2)) → (hij : j.1 + 1 < i.1) →
    E.comp (E₂.map (cofaceMap i)) (h (n + 1) j) =
      E.comp (h n ⟨j.1, by omega⟩) (E₁.map (cofaceMap ⟨i.1 - 1, by omega⟩))
  s_h_le : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) → (hij : i.1 ≤ j.1) →
    E.comp (E₂.map (codegMap i)) (h n j) =
      E.comp (h (n + 1) ⟨j.1 + 1, by omega⟩) (E₁.map (codegMap ⟨i.1, by omega⟩))
  s_h_gt : (n : Nat) → (i : Fin (n + 2)) → (j : Fin (n + 1)) → (hij : j.1 < i.1) →
    E.comp (E₂.map (codegMap i)) (h n j) =
      E.comp (h (n + 1) ⟨j.1, by omega⟩) (E₁.map (codegMap ⟨i.1 - 1, by omega⟩))

/-! ## 5. Concrete Witness: Codomain Cocartesian Fibration `Ar(FinSet) → FinSet` -/

/-- The skeleton of finite sets `FinSet` (`Obj := Nat`, `Hom m n := Fin m → Fin n`). -/
def finSetCat : Cat where
  Obj := Nat
  Hom := fun m n => Fin m → Fin n
  id := fun _ x => x
  comp := fun g f x => g (f x)
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- An object of the arrow category `Ar(FinSet)`. -/
structure ArFinObj where
  dom : Nat
  cod : Nat
  arr : Fin dom → Fin cod

/-- A morphism in `Ar(FinSet)`. -/
structure ArFinHom (x y : ArFinObj) where
  domMap : Fin x.dom → Fin y.dom
  codMap : Fin x.cod → Fin y.cod
  comm : ∀ i : Fin x.dom, y.arr (domMap i) = codMap (x.arr i)

/-- The arrow category `Ar(FinSet)`. -/
def arFinSetCat : Cat where
  Obj := ArFinObj
  Hom := ArFinHom
  id := fun x => ⟨fun i => i, fun j => j, fun _ => rfl⟩
  comp := fun v u =>
    ⟨fun i => v.domMap (u.domMap i),
     fun j => v.codMap (u.codMap j),
     fun i => (v.comm (u.domMap i)).trans (congrArg v.codMap (u.comm i))⟩
  id_comp := fun u => by cases u; rfl
  comp_id := fun u => by cases u; rfl
  assoc := fun _ _ _ => rfl

/-- The codomain projection `cod : Ar(FinSet) → FinSet`. -/
def codFun : Functor arFinSetCat finSetCat where
  obj := ArFinObj.cod
  map := ArFinHom.codMap
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## 6. Main Theorem (MathOverflow 470124) -/

/-- Complete formalization of MathOverflow 470124 (Animating cocartesian fibrations):
1. **Grothendieck Unstraightening**: For every strict diagram of categories `Φ : C → Cat`,
   the projection `grothProj Φ : ∫ Φ → C` is a cocartesian fibration.
2. **Simplicial Animation Level**: For any small category `I` and any cloven cocartesian
   fibration `p : E → C`, the postcomposition functor `postcompFun I p : Fun(I, E) → Fun(I, C)`
   is a cocartesian fibration (in fact cloven), and a natural transformation `α` in `Fun(I, E)`
   is `postcompFun I p`-cocartesian if and only if each component `α.app i` is `p`-cocartesian.
3. **Lurie `∞`-Categorical Cocartesian Fibration on Nerves & Homotopy Pushforward**:
   - For any cloven cocartesian fibration `p : E → C`, `nerveMap p : N(E) → N(C)` is an
     `∞`-categorical cocartesian fibration (`IsInfCocartFib`), an edge `morToEdge u` is
     `N(p)`-cocartesian iff `u` is `p`-cocartesian in `E`, and consequently
     `nerveMap (postcompFun (opCat simplexCat) p) : N(sE) → N(sC)` is an `∞`-categorical
     cocartesian fibration.
   - For any cloven cocartesian fibration `p : E → C`, any simplicial map `α : X → Y` in `sC`,
     and any fiberwise simplicial homotopy `h : u ~ v` in the fiber over `X`, cocartesian
     pushforward along `α` produces a fiberwise simplicial homotopy `α_!(u) ~ α_!(v)` over `Y`.
4. **Non-Trivial Witness (`cod : Ar(FinSet) → FinSet`)**:
   `codFun : arFinSetCat → finSetCat` admits a cloven cocartesian fibration structure,
   hence `N(s(codFun))` is an `∞`-categorical cocartesian fibration, and `arFinSetCat`
   has non-isomorphic objects in the same fiber (over `2`) and a non-trivial cocartesian
   pushforward. -/
theorem main :
    -- (1) Grothendieck unstraightening is a cocartesian fibration
    (∀ (C : Cat) (Φ : CatDiagram C), CocartFib (grothProj Φ)) ∧
    -- (2) Functor-category / simplicial-level cocartesian fibration & componentwise characterization
    (∀ (I E C : Cat) (p : Functor E C), ClovenCocartFib p →
      CocartFib (postcompFun I p) ∧
      ∀ (F G : (funCat I E).Obj) (α : (funCat I E).Hom F G),
        IsCocartesian (postcompFun I p) α ↔ ∀ i : I.Obj, IsCocartesian p (α.app i)) ∧
    -- (3a) Nerve of any cloven cocartesian fibration (and of s(p)) is a Lurie ∞-cocartesian fibration
    (∀ (E C : Cat) (p : Functor E C), ClovenCocartFib p →
      IsInfCocartFib (nerveMap p) ∧
      (∀ (x y : E.Obj) (u : E.Hom x y),
        IsInfCocartEdge (nerveMap p) (morToEdge u) ↔ IsCocartesian p u) ∧
      IsInfCocartFib (nerveMap (postcompFun (opCat simplexCat) p))) ∧
    -- (3b) Cocartesian pushforward along any simplicial map preserves fiberwise simplicial homotopies
    (∀ (E C : Cat) (p : Functor E C) (_cf : ClovenCocartFib p)
      (X Y : (SimpObjCat C).Obj) (α : (SimpObjCat C).Hom X Y)
      (E₁ E₂ : (SimpObjCat E).Obj)
      (hE₁ : Functor.comp p E₁ = X) (hE₂ : Functor.comp p E₂ = X)
      (u v : (SimpObjCat E).Hom E₁ E₂),
      Nonempty (FiberSimpHomotopy p hE₁ hE₂ u v) →
      ∃ (F₁ F₂ : (SimpObjCat E).Obj)
        (hF₁ : Functor.comp p F₁ = Y) (hF₂ : Functor.comp p F₂ = Y)
        (l₁ : (SimpObjCat E).Hom E₁ F₁) (l₂ : (SimpObjCat E).Hom E₂ F₂)
        (u' v' : (SimpObjCat E).Hom F₁ F₂),
        IsCocartesian (postcompFun (opCat simplexCat) p) l₁ ∧
        IsCocartesian (postcompFun (opCat simplexCat) p) l₂ ∧
        homCast hE₁ hF₁ ((postcompFun (opCat simplexCat) p).map l₁) = α ∧
        homCast hE₂ hF₂ ((postcompFun (opCat simplexCat) p).map l₂) = α ∧
        (SimpObjCat E).comp u' l₁ = (SimpObjCat E).comp l₂ u ∧
        (SimpObjCat E).comp v' l₁ = (SimpObjCat E).comp l₂ v ∧
        Nonempty (FiberSimpHomotopy p hF₁ hF₂ u' v')) ∧
    -- (4) Concrete non-trivial witness: cod : Ar(FinSet) → FinSet
    (Nonempty (ClovenCocartFib codFun) ∧
      ∃ (x y : arFinSetCat.Obj) (hx : codFun.obj x = (2 : Nat)),
        codFun.obj y = (2 : Nat) ∧ x ≠ y ∧
        ∃ (f : finSetCat.Hom (2 : Nat) (1 : Nat)) (z : arFinSetCat.Obj) (hz : codFun.obj z = (1 : Nat))
          (u : arFinSetCat.Hom x z),
          homCast hx hz (codFun.map u) = f ∧ IsCocartesian codFun u) := by
  sorry

end OMA.S_mo_470124
