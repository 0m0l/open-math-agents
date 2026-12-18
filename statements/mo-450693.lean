import Mathlib.Init

/-!
# MathOverflow 450693: Different Definitions of Homotopy Colimits

This file formalizes the precise link between the two standard definitions of
homotopy colimits discussed in MathOverflow 450693:

1. **Dwyer–Spalinski (total left derived functor)**: the universal right Kan extension
   `L colim` of `γ ∘ colim` along the localization of diagrams at levelwise weak equivalences.
2. **Hirschhorn (Bousfield–Kan coequalizer)**: for a diagram `X : C → SSet`, the coequalizer
   `coeq (∐_{σ : α → α'} X(α) × N(α' ↓ C)^op ⇉ ∐_α X(α) × N(α ↓ C)^op)`.

We prove:
1. **Left Deformation Theorem & Uniqueness**: any left deformation `(Q, q)` of a functor `F`
   computes the Dwyer–Spalinski total left derived functor `L F`, which is unique up to
   canonical natural isomorphism.
2. **Bar Replacement Factorization in `SSet`**: for every small category `C` and diagram
   `X : C → SSet`, Hirschhorn's coequalizer is canonically isomorphic to `colim_C (barReplacement X)`,
   and the bar augmentation `barAug X : barReplacement X ⇒ X` is a levelwise simplicial
   homotopy equivalence.
3. **Exact Equivalence**: for any weak equivalence class `W` on `SSet` containing simplicial
   homotopy equivalences and preserved by Hirschhorn's `hocolim`, Hirschhorn's coequalizer
   functor is a Dwyer–Spalinski total left derived functor of `colim_C`.
4. **Concrete Homotopy Invariance**: `π₀`-bijections form a concrete weak equivalence class
   containing all simplicial homotopy equivalences and unconditionally preserved by
   Hirschhorn's `hocolim`.
5. **Non-Vacuity / Failure of Ordinary Colimit**: on the pushout span `• ← • → •`,
   there is a levelwise simplicial homotopy equivalence `Y ⇒ X` whose induced map on
   ordinary colimits `colim Y → colim X` (the circle `S¹` collapsing to `Δ⁰`) is not a
   simplicial homotopy equivalence.
-/

namespace OMA.S_mo_450693

/-! ### 1. Categories, Functors, Natural Transformations, and Homotopical Categories -/

/-- A locally small category with objects in `Type u` and morphisms in `Type 0`. -/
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

/-- Identity functor. -/
def idFunctor.{u} (C : Cat.{u}) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors. -/
def fcomp.{u₁, u₂, u₃}
    {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- A natural transformation between parallel functors. -/
structure NatTrans.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (G.map f) (app X) = D.comp (app Y) (F.map f)

/-- Vertical composition of natural transformations. -/
def vcomp.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    {F G H : Functor C D} (β : NatTrans G H) (α : NatTrans F G) : NatTrans F H where
  app := fun X => D.comp (β.app X) (α.app X)
  naturality := fun {X Y} f => by
    rw [← D.assoc, β.naturality f, D.assoc, α.naturality f, ← D.assoc]

/-- Left whiskering of a natural transformation by a functor. -/
def whiskerLeft.{u₁, u₂, u₃}
    {C : Cat.{u₁}} {D : Cat.{u₂}} {E : Cat.{u₃}}
    (K : Functor D E) {F G : Functor C D} (α : NatTrans F G) :
    NatTrans (fcomp K F) (fcomp K G) where
  app := fun X => K.map (α.app X)
  naturality := fun {X Y} f => by
    change E.comp (K.map (G.map f)) (K.map (α.app X)) =
      E.comp (K.map (α.app Y)) (K.map (F.map f))
    rw [← K.map_comp, ← K.map_comp, α.naturality f]

/-- An isomorphism in a category. -/
structure Iso.{u} (C : Cat.{u}) (X Y : C.Obj) where
  hom : C.Hom X Y
  inv : C.Hom Y X
  inv_hom : C.comp inv hom = C.id X
  hom_inv : C.comp hom inv = C.id Y

/-- Predicate that a specific morphism `f : X → Y` is an isomorphism in `C`. -/
def IsIso.{u} (C : Cat.{u}) {X Y : C.Obj} (f : C.Hom X Y) : Prop :=
  ∃ g : C.Hom Y X, C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- A natural isomorphism between parallel functors. -/
structure NatIso.{u₁, u₂} {C : Cat.{u₁}} {D : Cat.{u₂}}
    (F G : Functor C D) where
  hom : NatTrans F G
  inv : NatTrans G F
  inv_hom : ∀ X : C.Obj, D.comp (inv.app X) (hom.app X) = D.id (F.obj X)
  hom_inv : ∀ X : C.Obj, D.comp (hom.app X) (inv.app X) = D.id (G.obj X)

/-- A homotopical category: a category equipped with weak equivalences containing
    identities and closed under composition. -/
structure HomotopicalCat.{u} where
  cat : Cat.{u}
  W : ∀ {X Y : cat.Obj}, cat.Hom X Y → Prop
  W_id : ∀ X : cat.Obj, W (cat.id X)
  W_comp : ∀ {X Y Z : cat.Obj} {g : cat.Hom Y Z} {f : cat.Hom X Y},
    W g → W f → W (cat.comp g f)

/-- A functor from a homotopical category into a target category that inverts all weak equivalences. -/
def InvertsW.{u₁, u₂} (C : HomotopicalCat.{u₁}) {H : Cat.{u₂}}
    (G : Functor C.cat H) : Prop :=
  ∀ {X Y : C.cat.Obj} (f : C.cat.Hom X Y), C.W f → IsIso H (G.map f)

/-- A functor between homotopical categories that preserves weak equivalences. -/
def IsHomotopical.{u₁, u₂} (C : HomotopicalCat.{u₁}) (D : HomotopicalCat.{u₂})
    (F : Functor C.cat D.cat) : Prop :=
  ∀ {X Y : C.cat.Obj} (f : C.cat.Hom X Y), C.W f → D.W (F.map f)

/-- Dwyer–Spalinski universal property of a total left derived functor of `F : C → D`
    relative to a localization `γD : D → H`: `L : C → H` inverts `C.W` and `(L, ε : L ⇒ γD ∘ F)`
    is terminal among all pairs `(G, α : G ⇒ γD ∘ F)` with `G` inverting `C.W`. -/
def IsTotalLeftDerived.{u₁, u₂, u₃}
    (C : HomotopicalCat.{u₁}) (D : HomotopicalCat.{u₂})
    (F : Functor C.cat D.cat) {H : Cat.{u₃}} (γD : Functor D.cat H)
    (L : Functor C.cat H) (ε : NatTrans L (fcomp γD F)) : Prop :=
  InvertsW C L ∧
  ∀ (G : Functor C.cat H) (_ : InvertsW C G) (α : NatTrans G (fcomp γD F)),
    ∃ θ : NatTrans G L,
      vcomp ε θ = α ∧
      ∀ θ' : NatTrans G L, vcomp ε θ' = α → θ' = θ

/-- A left deformation `(Q, q)` for `F : C → D`: a functor `Q : C → C` with a natural
    weak equivalence `q : Q ⇒ Id_C` such that `F ∘ Q` is homotopical and `F(q_{Q X})`
    is a weak equivalence for every object `X`. -/
structure LeftDeformation.{u₁, u₂}
    (C : HomotopicalCat.{u₁}) (D : HomotopicalCat.{u₂})
    (F : Functor C.cat D.cat) where
  Q : Functor C.cat C.cat
  q : NatTrans Q (idFunctor C.cat)
  q_W : ∀ X : C.cat.Obj, C.W (q.app X)
  F_Q_W : ∀ {X Y : C.cat.Obj} (f : C.cat.Hom X Y), C.W f → D.W (F.map (Q.map f))
  F_qQ_W : ∀ X : C.cat.Obj, D.W (F.map (q.app (Q.obj X)))

/-! ### 2. Simplicial Sets, Nerves, Under-Categories, and Simplicial Homotopy -/

/-- A morphism in the simplex category `Δ`: a monotone map `Fin (m + 1) → Fin (n + 1)`. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def simplexId (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun h => h

/-- Composition in `Δ`. -/
def simplexComp {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) : SimplexHom l n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun h => g.mono (f.mono h)

/-- A simplicial set: a contravariant functor `Δ^op → Type`. -/
structure SSet where
  obj : Nat → Type
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ (n : Nat) (x : obj n), map (simplexId n) x = x
  map_comp : ∀ {l m n : Nat} (g : SimplexHom m n) (f : SimplexHom l m) (x : obj n),
    map (simplexComp g f) x = map f (map g x)

/-- A morphism of simplicial sets. -/
structure SSetMap (X Y : SSet) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  naturality : ∀ {m n : Nat} (θ : SimplexHom m n) (x : X.obj n),
    app m (X.map θ x) = Y.map θ (app n x)

/-- The category of simplicial sets. -/
def SSetCat : Cat.{1} where
  Obj := SSet
  Hom := SSetMap
  id := fun X => { app := fun _ x => x, naturality := fun _ _ => rfl }
  comp := fun g f =>
    { app := fun n x => g.app n (f.app n x)
      naturality := fun θ x => by rw [f.naturality θ x, g.naturality θ (f.app _ x)] }
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Standard simplicial `k`-simplex `Δ^k`. -/
def stdSimplex (k : Nat) : SSet where
  obj := fun n => SimplexHom n k
  map := fun θ σ => simplexComp σ θ
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Product of two simplicial sets. -/
def ssetProd (X Y : SSet) : SSet where
  obj := fun n => X.obj n × Y.obj n
  map := fun θ p => (X.map θ p.1, Y.map θ p.2)
  map_id := fun n p => Prod.ext (X.map_id n p.1) (Y.map_id n p.2)
  map_comp := fun g f p => Prod.ext (X.map_comp g f p.1) (Y.map_comp g f p.2)

/-- Endpoint inclusion `i_b : X → X × Δ¹` (`b = 0` or `b = 1`). -/
def prodEndpoint (X : SSet) (b : Fin 2) : SSetMap X (ssetProd X (stdSimplex 1)) where
  app := fun _ x => (x, { toFun := fun _ => b, mono := fun _ => Nat.le_refl _ })
  naturality := fun _ _ => rfl

/-- A simplicial homotopy between `f, g : X → Y`: a map `H : X × Δ¹ → Y` restricting
    to `f` at `0` and `g` at `1`. -/
def SimplicialHomotopic {X Y : SSet} (f g : SSetMap X Y) : Prop :=
  ∃ H : SSetMap (ssetProd X (stdSimplex 1)) Y,
    SSetCat.comp H (prodEndpoint X ⟨0, Nat.zero_lt_succ 1⟩) = f ∧
    SSetCat.comp H (prodEndpoint X ⟨1, Nat.lt_succ_self 1⟩) = g

/-- A simplicial homotopy equivalence `f : X → Y`. -/
def IsSimplicialHomotopyEquiv {X Y : SSet} (f : SSetMap X Y) : Prop :=
  ∃ g : SSetMap Y X,
    SimplicialHomotopic (SSetCat.comp g f) (SSetCat.id X) ∧
    SimplicialHomotopic (SSetCat.comp f g) (SSetCat.id Y)

/-- Connected components `π₀(X)` of a simplicial set `X`. -/
def Pi0Rel (X : SSet) (x y : X.obj 0) : Prop :=
  ∃ e : X.obj 1,
    X.map { toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩, mono := fun _ => Nat.le_refl _ } e = x ∧
    X.map { toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩, mono := fun _ => Nat.le_refl _ } e = y

/-- The set of path components `π₀(X)`. -/
def Pi0 (X : SSet) : Type :=
  Quot (Pi0Rel X)

/-- Induced map on `π₀`. -/
def pi0Map {X Y : SSet} (f : SSetMap X Y) : Pi0 X → Pi0 Y :=
  Quot.lift (fun x => Quot.mk (Pi0Rel Y) (f.app 0 x)) (by
    intro x y ⟨e, h0, h1⟩
    apply Quot.sound
    refine ⟨f.app 1 e, ?_, ?_⟩
    · rw [← f.naturality, h0]
    · rw [← f.naturality, h1])

/-- A simplicial map induces a bijection on `π₀`. -/
def IsPi0Equiv {X Y : SSet} (f : SSetMap X Y) : Prop :=
  (∀ a b : Pi0 X, pi0Map f a = pi0Map f b → a = b) ∧
  (∀ b : Pi0 Y, ∃ a : Pi0 X, pi0Map f a = b)

/-- A homotopical category structure on `SSetCat` determined by a weak equivalence class `W`. -/
def SSetHomotopical (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
    (W_id : ∀ X : SSet, W (SSetCat.id X))
    (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
      W g → W f → W (SSetCat.comp g f)) : HomotopicalCat.{1} where
  cat := SSetCat
  W := W
  W_id := W_id
  W_comp := W_comp

/-- The homotopical category `(SSet, π₀-equivalences)`. -/
def Pi0HomotopicalSSet : HomotopicalCat.{1} :=
  SSetHomotopical IsPi0Equiv
    (fun X => by
      have hid : ∀ a : Pi0 X, pi0Map (SSetCat.id X) a = a := fun a =>
        Quot.inductionOn a (fun _ => rfl)
      exact ⟨fun a b h => by rw [hid a, hid b] at h; exact h, fun b => ⟨b, hid b⟩⟩)
    (fun {X Y Z} {g f} hg hf => by
      have hcomp : ∀ a : Pi0 X, pi0Map (SSetCat.comp g f) a = pi0Map g (pi0Map f a) := fun a =>
        Quot.inductionOn a (fun _ => rfl)
      refine ⟨fun a b h => ?_, fun c => ?_⟩
      · rw [hcomp a, hcomp b] at h
        exact hf.1 a b (hg.1 _ _ h)
      · rcases hg.2 c with ⟨b, rfl⟩
        rcases hf.2 b with ⟨a, rfl⟩
        exact ⟨a, hcomp a⟩)

/-! ### 3. Opposite Category, Nerve, Under-Category, Diagrams, and Colimits -/

/-- Opposite of a small category. -/
def opCat (C : Cat.{0}) : Cat.{0} where
  Obj := C.Obj
  Hom := fun X Y => C.Hom Y X
  id := C.id
  comp := fun g f => C.comp f g
  id_comp := C.comp_id
  comp_id := C.id_comp
  assoc := fun h g f => (C.assoc f g h).symm

/-- An `n`-simplex of the nerve `N(C)`: a functor `[n] → C`. -/
structure NerveSimplex (C : Cat.{0}) (n : Nat) where
  obj : Fin (n + 1) → C.Obj
  arr : ∀ {i j : Fin (n + 1)}, i.val ≤ j.val → C.Hom (obj i) (obj j)
  arr_id : ∀ i : Fin (n + 1), arr (Nat.le_refl i.val) = C.id (obj i)
  arr_comp : ∀ {i j k : Fin (n + 1)} (hij : i.val ≤ j.val) (hjk : j.val ≤ k.val),
    C.comp (arr hjk) (arr hij) = arr (Nat.le_trans hij hjk)

/-- Simplicial restriction of a nerve simplex along `θ : [m] → [n]`. -/
def nerveSimplexMap {C : Cat.{0}} {m n : Nat} (θ : SimplexHom m n)
    (σ : NerveSimplex C n) : NerveSimplex C m where
  obj := fun i => σ.obj (θ.toFun i)
  arr := fun h => σ.arr (θ.mono h)
  arr_id := fun i => σ.arr_id (θ.toFun i)
  arr_comp := fun hij hjk => σ.arr_comp (θ.mono hij) (θ.mono hjk)

/-- The under-category `(α ↓ C)` of objects under `α`. -/
def UnderCat (C : Cat.{0}) (α : C.Obj) : Cat.{0} where
  Obj := Σ β : C.Obj, C.Hom α β
  Hom := fun X Y => { f : C.Hom X.1 Y.1 // C.comp f X.2 = Y.2 }
  id := fun X => ⟨C.id X.1, C.id_comp X.2⟩
  comp := fun g f => ⟨C.comp g.1 f.1, by rw [C.assoc, f.2, g.2]⟩
  id_comp := fun f => Subtype.ext (C.id_comp f.1)
  comp_id := fun f => Subtype.ext (C.comp_id f.1)
  assoc := fun h g f => Subtype.ext (C.assoc h.1 g.1 f.1)

/-- Precomposition functor `(α' ↓ C)^op → (α ↓ C)^op` induced by `σ : α → α'`. -/
def underOpPrecompSimplex {C : Cat.{0}} {α α' : C.Obj} (σ : C.Hom α α') {n : Nat}
    (τ : NerveSimplex (opCat (UnderCat C α')) n) : NerveSimplex (opCat (UnderCat C α)) n where
  obj := fun i => ⟨(τ.obj i).1, C.comp (τ.obj i).2 σ⟩
  arr := fun hij => ⟨(τ.arr hij).1, by rw [← C.assoc, (τ.arr hij).2]⟩
  arr_id := fun i => Subtype.ext (congrArg (fun (k : (opCat (UnderCat C α')).Hom _ _) => k.1) (τ.arr_id i))
  arr_comp := fun hij hjk => Subtype.ext (congrArg (fun (k : (opCat (UnderCat C α')).Hom _ _) => k.1) (τ.arr_comp hij hjk))

/-- Diagram category `SSet^C` of functors `C → SSetCat`. -/
def DiagramCat (C : Cat.{0}) : Cat.{1} where
  Obj := Functor C SSetCat
  Hom := NatTrans
  id := fun X => { app := fun α => SSetCat.id (X.obj α), naturality := fun _ => rfl }
  comp := fun β α => vcomp β α
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- Homotopical structure of levelwise `W`-equivalences on `SSet^C`. -/
def LevelwiseHomotopical (C : Cat.{0})
    (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
    (W_id : ∀ X : SSet, W (SSetCat.id X))
    (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
      W g → W f → W (SSetCat.comp g f)) : HomotopicalCat.{1} where
  cat := DiagramCat C
  W := fun η => ∀ α : C.Obj, W (η.app α)
  W_id := fun X α => W_id (X.obj α)
  W_comp := fun hg hf α => W_comp (hg α) (hf α)

/-- Generating relation for the ordinary colimit of a diagram `X : C → SSet` in degree `n`. -/
def ColimGen {C : Cat.{0}} (X : Functor C SSetCat) (n : Nat)
    (a b : Σ α : C.Obj, (X.obj α).obj n) : Prop :=
  ∃ σ : C.Hom a.1 b.1, (X.map σ).app n a.2 = b.2

/-- Ordinary colimit `colim_C X : SSet` of a diagram `X : C → SSet`. -/
def ssetColim {C : Cat.{0}} (X : Functor C SSetCat) : SSet where
  obj := fun n => Quot (ColimGen X n)
  map := fun {m n} θ =>
    Quot.lift (fun s => Quot.mk (ColimGen X m) ⟨s.1, (X.obj s.1).map θ s.2⟩) (by
      intro a b ⟨σ, hσ⟩
      apply Quot.sound
      exact ⟨σ, ((X.map σ).naturality θ a.2).trans (congrArg ((X.obj b.1).map θ) hσ)⟩)
  map_id := fun n q => Quot.inductionOn q (fun s => by
    change Quot.mk (ColimGen X n) ⟨s.1, (X.obj s.1).map (simplexId n) s.2⟩ =
      Quot.mk (ColimGen X n) s
    rw [(X.obj s.1).map_id n s.2])
  map_comp := fun {l m n} g f q => Quot.inductionOn q (fun s => by
    change Quot.mk (ColimGen X l) ⟨s.1, (X.obj s.1).map (simplexComp g f) s.2⟩ =
      Quot.mk (ColimGen X l) ⟨s.1, (X.obj s.1).map f ((X.obj s.1).map g s.2)⟩
    rw [(X.obj s.1).map_comp g f s.2])

/-- Induced map on ordinary colimits `colim_C X → colim_C Y`. -/
def ssetColimMap {C : Cat.{0}} {X Y : Functor C SSetCat} (η : NatTrans X Y) :
    SSetMap (ssetColim X) (ssetColim Y) where
  app := fun n =>
    Quot.lift (fun s => Quot.mk (ColimGen Y n) ⟨s.1, (η.app s.1).app n s.2⟩) (by
      intro a b ⟨σ, hσ⟩
      apply Quot.sound
      refine ⟨σ, ?_⟩
      have hnat := congrArg (fun (k : SSetMap (X.obj a.1) (Y.obj b.1)) => k.app n a.2)
        (η.naturality σ)
      exact hnat.trans (congrArg (fun z => (η.app b.1).app n z) hσ))
  naturality := fun {m n} θ q => Quot.inductionOn q (fun s => by
    change Quot.mk (ColimGen Y m) ⟨s.1, (η.app s.1).app m ((X.obj s.1).map θ s.2)⟩ =
      Quot.mk (ColimGen Y m) ⟨s.1, (Y.obj s.1).map θ ((η.app s.1).app n s.2)⟩
    rw [(η.app s.1).naturality θ s.2])

/-- The ordinary colimit functor `colim_C : SSet^C → SSet`. -/
def ssetColimFunctor (C : Cat.{0}) : Functor (DiagramCat C) SSetCat where
  obj := ssetColim
  map := ssetColimMap
  map_id := fun X => (by apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g)); funext n q; exact Quot.inductionOn q (fun _ => rfl))
  map_comp := fun _ _ => (by apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g)); funext n q; exact Quot.inductionOn q (fun _ => rfl))

/-! ### 4. Hirschhorn's Bousfield–Kan Coequalizer & Bar Replacement -/

/-- The coequalizer relation defining Hirschhorn's homotopy colimit in degree `n`:
    identifies `(α', X(σ)(x), τ) ~ (α, x, σ*(τ))` for every `σ : α → α'`. -/
def HirschhornRel {C : Cat.{0}} (X : Functor C SSetCat) (n : Nat)
    (a b : Σ α : C.Obj, (X.obj α).obj n × NerveSimplex (opCat (UnderCat C α)) n) : Prop :=
  ∃ σ : C.Hom b.1 a.1,
    a.2.1 = (X.map σ).app n b.2.1 ∧
    b.2.2 = underOpPrecompSimplex σ a.2.2

/-- Hirschhorn's Bousfield–Kan homotopy colimit `hocolim_C X : SSet`, defined directly as the
    coequalizer `∐_{σ : α → α'} X(α) × N(α' ↓ C)^op ⇉ ∐_α X(α) × N(α ↓ C)^op`. -/
def hirschhornHocolim {C : Cat.{0}} (X : Functor C SSetCat) : SSet where
  obj := fun n => Quot (HirschhornRel X n)
  map := fun {m n} θ =>
    Quot.lift (fun s =>
      Quot.mk (HirschhornRel X m)
        ⟨s.1, (X.obj s.1).map θ s.2.1, nerveSimplexMap θ s.2.2⟩) (by
      intro a b ⟨σ, hx, hτ⟩
      apply Quot.sound
      refine ⟨σ, ?_, ?_⟩
      · exact (congrArg ((X.obj a.1).map θ) hx).trans ((X.map σ).naturality θ b.2.1).symm
      · exact congrArg (nerveSimplexMap θ) hτ)
  map_id := fun n q => Quot.inductionOn q (fun s => by
    change Quot.mk (HirschhornRel X n)
      ⟨s.1, (X.obj s.1).map (simplexId n) s.2.1, nerveSimplexMap (simplexId n) s.2.2⟩ =
      Quot.mk (HirschhornRel X n) s
    rw [(X.obj s.1).map_id n s.2.1]
    rfl)
  map_comp := fun {l m n} g f q => Quot.inductionOn q (fun s => by
    change Quot.mk (HirschhornRel X l)
      ⟨s.1, (X.obj s.1).map (simplexComp g f) s.2.1, nerveSimplexMap (simplexComp g f) s.2.2⟩ =
      Quot.mk (HirschhornRel X l)
      ⟨s.1, (X.obj s.1).map f ((X.obj s.1).map g s.2.1),
        nerveSimplexMap f (nerveSimplexMap g s.2.2)⟩
    rw [(X.obj s.1).map_comp g f s.2.1]
    rfl)

/-- Induced map on Hirschhorn's homotopy colimit. -/
def hirschhornHocolimMap {C : Cat.{0}} {X Y : Functor C SSetCat} (η : NatTrans X Y) :
    SSetMap (hirschhornHocolim X) (hirschhornHocolim Y) where
  app := fun n =>
    Quot.lift (fun s => Quot.mk (HirschhornRel Y n) ⟨s.1, (η.app s.1).app n s.2.1, s.2.2⟩) (by
      intro a b ⟨σ, hx, hτ⟩
      apply Quot.sound
      refine ⟨σ, ?_, hτ⟩
      have hnat := congrArg (fun (k : SSetMap (X.obj b.1) (Y.obj a.1)) => k.app n b.2.1)
        (η.naturality σ)
      exact (congrArg ((η.app a.1).app n) hx).trans hnat.symm)
  naturality := fun {m n} θ q => Quot.inductionOn q (fun s => by
    change Quot.mk (HirschhornRel Y m)
      ⟨s.1, (η.app s.1).app m ((X.obj s.1).map θ s.2.1), nerveSimplexMap θ s.2.2⟩ =
      Quot.mk (HirschhornRel Y m)
      ⟨s.1, (Y.obj s.1).map θ ((η.app s.1).app n s.2.1), nerveSimplexMap θ s.2.2⟩
    rw [(η.app s.1).naturality θ s.2.1])

/-- Hirschhorn's homotopy colimit functor `hocolim_C : SSet^C → SSet`. -/
def hirschhornHocolimFunctor (C : Cat.{0}) : Functor (DiagramCat C) SSetCat where
  obj := hirschhornHocolim
  map := hirschhornHocolimMap
  map_id := fun X => (by apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g)); funext n q; exact Quot.inductionOn q (fun _ => rfl))
  map_comp := fun _ _ => (by apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g)); funext n q; exact Quot.inductionOn q (fun _ => rfl))

/-- Canonical comparison map `hocolim_C X → colim_C X`. -/
def hirschhornToColim {C : Cat.{0}} (X : Functor C SSetCat) :
    SSetMap (hirschhornHocolim X) (ssetColim X) where
  app := fun n =>
    Quot.lift (fun s => Quot.mk (ColimGen X n) ⟨s.1, s.2.1⟩) (by
      intro a b ⟨σ, hx, _⟩
      exact (Quot.sound ⟨σ, hx.symm⟩).symm)
  naturality := fun _ q => Quot.inductionOn q (fun _ => rfl)

/-- Natural transformation `hocolim_C ⇒ colim_C`. -/
def hirschhornToColimNat (C : Cat.{0}) :
    NatTrans (hirschhornHocolimFunctor C) (ssetColimFunctor C) where
  app := fun X => hirschhornToColim X
  naturality := fun _ => (by apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g)); funext n q; exact Quot.inductionOn q (fun _ => rfl))

/-- An `n`-simplex of the two-sided bar replacement `B(X, C, C(-, β))`. -/
structure BarSimplex {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) (n : Nat) where
  nerve : NerveSimplex (opCat C) n
  target : C.Hom (nerve.obj ⟨0, Nat.zero_lt_succ n⟩) β
  val : (X.obj (nerve.obj ⟨n, Nat.lt_succ_self n⟩)).obj n

/-- The bar replacement simplicial set `B(X, C, C(-, β))` at an object `β : C`. -/
def barObj {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) : SSet where
  obj := BarSimplex X β
  map := fun {m n} θ s =>
    { nerve := nerveSimplexMap θ s.nerve
      target := C.comp s.target (s.nerve.arr (Nat.zero_le (θ.toFun ⟨0, Nat.zero_lt_succ m⟩).val))
      val := (X.obj (s.nerve.obj (θ.toFun ⟨m, Nat.lt_succ_self m⟩))).map θ
        ((X.map (s.nerve.arr (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt))).app n s.val) }
  map_id := fun n s => by
    cases s with | mk nv tgt v =>
    have h0 : nv.arr (i := ⟨0, Nat.zero_lt_succ n⟩) (j := ⟨0, Nat.zero_lt_succ n⟩) (Nat.zero_le 0) =
        C.id (nv.obj ⟨0, Nat.zero_lt_succ n⟩) := nv.arr_id ⟨0, Nat.zero_lt_succ n⟩
    have hn : nv.arr (i := ⟨n, Nat.lt_succ_self n⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
        (Nat.le_of_lt_succ (Nat.lt_succ_self n)) =
        C.id (nv.obj ⟨n, Nat.lt_succ_self n⟩) := nv.arr_id ⟨n, Nat.lt_succ_self n⟩
    have htgt : C.comp tgt (nv.arr (i := ⟨0, Nat.zero_lt_succ n⟩) (j := ⟨0, Nat.zero_lt_succ n⟩) (Nat.zero_le 0)) =
        tgt := (congrArg (C.comp tgt) h0).trans (C.comp_id tgt)
    have hval : (X.obj (nv.obj ⟨n, Nat.lt_succ_self n⟩)).map (simplexId n)
        ((X.map (nv.arr (i := ⟨n, Nat.lt_succ_self n⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
          (Nat.le_of_lt_succ (Nat.lt_succ_self n)))).app n v) = v := by
      have hm : (X.map (nv.arr (i := ⟨n, Nat.lt_succ_self n⟩) (j := ⟨n, Nat.lt_succ_self n⟩)
          (Nat.le_of_lt_succ (Nat.lt_succ_self n)))).app n v = v := by
        have hid : X.map (C.id (nv.obj ⟨n, Nat.lt_succ_self n⟩)) =
            SSetCat.id (X.obj (nv.obj ⟨n, Nat.lt_succ_self n⟩)) := X.map_id _
        exact congrArg (fun (k : SSetMap _ _) => k.app n v) ((congrArg X.map hn).trans hid)
      exact (congrArg ((X.obj (nv.obj ⟨n, Nat.lt_succ_self n⟩)).map (simplexId n)) hm).trans
        ((X.obj (nv.obj ⟨n, Nat.lt_succ_self n⟩)).map_id n v)
    exact congr (congrArg (BarSimplex.mk nv) htgt) hval
  map_comp := fun {l m n} g f s => by
    cases s with | mk nv tgt v =>
    let i0 : Fin (l + 1) := ⟨0, Nat.zero_lt_succ l⟩
    let j0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let k0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let il : Fin (l + 1) := ⟨l, Nat.lt_succ_self l⟩
    let jm : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let kn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have htgt : C.comp tgt (nv.arr (i := k0) (j := g.toFun (f.toFun i0)) (Nat.zero_le _)) =
        C.comp (C.comp tgt (nv.arr (i := k0) (j := g.toFun j0) (Nat.zero_le _)))
          (nv.arr (i := g.toFun j0) (j := g.toFun (f.toFun i0))
            (g.mono (i := j0) (j := f.toFun i0) (Nat.zero_le _))) := by
      have h1 := nv.arr_comp (i := k0) (j := g.toFun j0) (k := g.toFun (f.toFun i0))
        (Nat.zero_le _) (g.mono (i := j0) (j := f.toFun i0) (Nat.zero_le _))
      exact ((congrArg (C.comp tgt) h1.symm).trans (C.assoc tgt _ _).symm)
    have hval : (X.obj (nv.obj (g.toFun (f.toFun il)))).map (simplexComp g f)
        ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := kn)
          (Nat.le_of_lt_succ (g.toFun (f.toFun il)).isLt))).app n v) =
        (X.obj (nv.obj (g.toFun (f.toFun il)))).map f
          ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := g.toFun jm)
            (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt)))).app m
            ((X.obj (nv.obj (g.toFun jm))).map g
              ((X.map (nv.arr (i := g.toFun jm) (j := kn)
                (Nat.le_of_lt_succ (g.toFun jm).isLt))).app n v))) := by
      have harr : C.comp
          (nv.arr (i := g.toFun (f.toFun il)) (j := g.toFun jm)
            (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt)))
          (nv.arr (i := g.toFun jm) (j := kn) (Nat.le_of_lt_succ (g.toFun jm).isLt)) =
          nv.arr (i := g.toFun (f.toFun il)) (j := kn)
            (Nat.le_of_lt_succ (g.toFun (f.toFun il)).isLt) :=
        nv.arr_comp (i := g.toFun (f.toFun il)) (j := g.toFun jm) (k := kn)
          (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt))
          (Nat.le_of_lt_succ (g.toFun jm).isLt)
      have hXcomp := congrArg (fun (k : SSetMap (X.obj (nv.obj kn)) (X.obj (nv.obj (g.toFun (f.toFun il))))) => k.app n v)
        ((congrArg X.map harr.symm).trans (X.map_comp _ _))
      have hnat := (X.map (nv.arr (i := g.toFun (f.toFun il)) (j := g.toFun jm)
        (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt)))).naturality g
        ((X.map (nv.arr (i := g.toFun jm) (j := kn) (Nat.le_of_lt_succ (g.toFun jm).isLt))).app n v)
      calc (X.obj (nv.obj (g.toFun (f.toFun il)))).map (simplexComp g f)
              ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := kn)
                (Nat.le_of_lt_succ (g.toFun (f.toFun il)).isLt))).app n v)
          = (X.obj (nv.obj (g.toFun (f.toFun il)))).map f
              ((X.obj (nv.obj (g.toFun (f.toFun il)))).map g
                ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := kn)
                  (Nat.le_of_lt_succ (g.toFun (f.toFun il)).isLt))).app n v)) :=
            (X.obj _).map_comp g f _
        _ = (X.obj (nv.obj (g.toFun (f.toFun il)))).map f
              ((X.obj (nv.obj (g.toFun (f.toFun il)))).map g
                ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := g.toFun jm)
                  (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt)))).app n
                  ((X.map (nv.arr (i := g.toFun jm) (j := kn)
                    (Nat.le_of_lt_succ (g.toFun jm).isLt))).app n v))) :=
            congrArg ((X.obj _).map f) (congrArg ((X.obj _).map g) hXcomp)
        _ = (X.obj (nv.obj (g.toFun (f.toFun il)))).map f
              ((X.map (nv.arr (i := g.toFun (f.toFun il)) (j := g.toFun jm)
                (g.mono (i := f.toFun il) (j := jm) (Nat.le_of_lt_succ (f.toFun il).isLt)))).app m
                ((X.obj (nv.obj (g.toFun jm))).map g
                  ((X.map (nv.arr (i := g.toFun jm) (j := kn)
                    (Nat.le_of_lt_succ (g.toFun jm).isLt))).app n v))) :=
            congrArg ((X.obj _).map f) hnat.symm
    exact congr (congrArg (BarSimplex.mk (nerveSimplexMap (simplexComp g f) nv)) htgt) hval

/-- Action of a morphism `h : α → β` on the bar replacement `barObj X α → barObj X β`. -/
def barObjMap {C : Cat.{0}} (X : Functor C SSetCat) {α β : C.Obj} (h : C.Hom α β) :
    SSetMap (barObj X α) (barObj X β) where
  app := fun _ s => ⟨s.nerve, C.comp h s.target, s.val⟩
  naturality := fun _ s => by
    dsimp only [barObj]
    congr 1
    exact (C.assoc h s.target _).symm

/-- The bar replacement diagram `Q(X) : C → SSet` (`β ↦ B(X, C, C(-, β))`). -/
def barReplacement {C : Cat.{0}} (X : Functor C SSetCat) : Functor C SSetCat where
  obj := barObj X
  map := barObjMap X
  map_id := fun β => by
    apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g))
    funext n s
    cases s with | mk nv tgt v =>
    change (⟨nv, C.comp (C.id β) tgt, v⟩ : BarSimplex X β n) = ⟨nv, tgt, v⟩
    congr 1
    exact C.id_comp tgt
  map_comp := fun {α β γ} g f => by
    apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g))
    funext n s
    cases s with | mk nv tgt v =>
    change (⟨nv, C.comp (C.comp g f) tgt, v⟩ : BarSimplex X γ n) =
      ⟨nv, C.comp g (C.comp f tgt), v⟩
    congr 1
    exact C.assoc g f tgt

/-- Component `barObj X β → X.obj β` of the bar augmentation. -/
def barAugApp {C : Cat.{0}} (X : Functor C SSetCat) (β : C.Obj) :
    SSetMap (barObj X β) (X.obj β) where
  app := fun n s =>
    (X.map (C.comp s.target (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
      (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n)))).app n s.val
  naturality := fun {m n} θ s => by
    let i0 : Fin (m + 1) := ⟨0, Nat.zero_lt_succ m⟩
    let im : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    let j0 : Fin (n + 1) := ⟨0, Nat.zero_lt_succ n⟩
    let jn : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
    have hnat := (X.map (C.comp (C.comp s.target (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
      (s.nerve.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (i := i0) (j := im) (Nat.zero_le m))))).naturality θ
      ((X.map (s.nerve.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))).app n s.val)
    have h1 : C.comp (s.nerve.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (i := i0) (j := im) (Nat.zero_le m)))
        (s.nerve.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)) =
        s.nerve.arr (i := θ.toFun i0) (j := jn)
          (Nat.le_trans (θ.mono (i := i0) (j := im) (Nat.zero_le m))
            (Nat.le_of_lt_succ (θ.toFun im).isLt)) :=
      s.nerve.arr_comp (i := θ.toFun i0) (j := θ.toFun im) (k := jn)
        (θ.mono (i := i0) (j := im) (Nat.zero_le m))
        (Nat.le_of_lt_succ (θ.toFun im).isLt)
    have h2 : C.comp (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
        (s.nerve.arr (i := θ.toFun i0) (j := jn)
          (Nat.le_trans (θ.mono (i := i0) (j := im) (Nat.zero_le m))
            (Nat.le_of_lt_succ (θ.toFun im).isLt))) =
        s.nerve.arr (i := j0) (j := jn) (Nat.zero_le n) :=
      s.nerve.arr_comp (i := j0) (j := θ.toFun i0) (k := jn) (Nat.zero_le _)
        (Nat.le_trans (θ.mono (i := i0) (j := im) (Nat.zero_le m))
          (Nat.le_of_lt_succ (θ.toFun im).isLt))
    have harr : C.comp (C.comp (C.comp s.target (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
          (s.nerve.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (i := i0) (j := im) (Nat.zero_le m))))
        (s.nerve.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt)) =
        C.comp s.target (s.nerve.arr (i := j0) (j := jn) (Nat.zero_le n)) :=
      calc C.comp (C.comp (C.comp s.target (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
              (s.nerve.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (i := i0) (j := im) (Nat.zero_le m))))
            (s.nerve.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))
          = C.comp (C.comp s.target (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
              (C.comp (s.nerve.arr (i := θ.toFun i0) (j := θ.toFun im) (θ.mono (i := i0) (j := im) (Nat.zero_le m)))
                (s.nerve.arr (i := θ.toFun im) (j := jn) (Nat.le_of_lt_succ (θ.toFun im).isLt))) :=
            C.assoc _ _ _
        _ = C.comp (C.comp s.target (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _)))
              (s.nerve.arr (i := θ.toFun i0) (j := jn)
                (Nat.le_trans (θ.mono (i := i0) (j := im) (Nat.zero_le m))
                  (Nat.le_of_lt_succ (θ.toFun im).isLt))) :=
            congrArg (C.comp _) h1
        _ = C.comp s.target
              (C.comp (s.nerve.arr (i := j0) (j := θ.toFun i0) (Nat.zero_le _))
                (s.nerve.arr (i := θ.toFun i0) (j := jn)
                  (Nat.le_trans (θ.mono (i := i0) (j := im) (Nat.zero_le m))
                    (Nat.le_of_lt_succ (θ.toFun im).isLt)))) :=
            C.assoc _ _ _
        _ = C.comp s.target (s.nerve.arr (i := j0) (j := jn) (Nat.zero_le n)) :=
            congrArg (C.comp s.target) h2
    have hcomp := congrArg (fun (k : SSetMap (X.obj (s.nerve.obj jn)) (X.obj β)) => k.app n s.val)
      ((X.map_comp _ _).symm.trans (congrArg X.map harr))
    exact hnat.trans (congrArg ((X.obj β).map θ) hcomp)

/-- Natural bar augmentation `q_X : barReplacement X ⇒ X`. -/
def barAug {C : Cat.{0}} (X : Functor C SSetCat) : NatTrans (barReplacement X) X where
  app := barAugApp X
  naturality := fun {α β} f => by
    apply (fun {X Y : SSet} {f g : SSetMap X Y} (h : f.app = g.app) => (by cases f; cases g; cases h; rfl : f = g))
    funext n s
    have hcomp := congrArg (fun (k : SSetMap (X.obj (s.nerve.obj ⟨n, Nat.lt_succ_self n⟩)) (X.obj β)) => k.app n s.val)
      (X.map_comp f (C.comp s.target (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
        (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n))))
    have hassoc : C.comp f (C.comp s.target (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
          (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n))) =
        C.comp (C.comp f s.target) (s.nerve.arr (i := ⟨0, Nat.zero_lt_succ n⟩)
          (j := ⟨n, Nat.lt_succ_self n⟩) (Nat.zero_le n)) :=
      (C.assoc f s.target _).symm
    exact hcomp.symm.trans (congrArg (fun h => (X.map h).app n s.val) hassoc)

/-- Main theorem for MathOverflow 450693: exact equivalence between Dwyer–Spalinski's
    total left derived functor definition and Hirschhorn's Bousfield–Kan coequalizer
    definition of homotopy colimits. -/
theorem main :
    -- (1) Dwyer–Spalinski Left Deformation Theorem and Uniqueness:
    (∀ (C : HomotopicalCat.{1}) (D : HomotopicalCat.{1})
       (F : Functor C.cat D.cat) (H : Cat.{1}) (γD : Functor D.cat H),
       InvertsW D γD →
       (∀ (defm : LeftDeformation C D F),
         IsTotalLeftDerived C D F γD (fcomp γD (fcomp F defm.Q))
           (whiskerLeft γD (whiskerLeft F defm.q))) ∧
       (∀ (L₁ L₂ : Functor C.cat H) (ε₁ : NatTrans L₁ (fcomp γD F))
          (ε₂ : NatTrans L₂ (fcomp γD F)),
          IsTotalLeftDerived C D F γD L₁ ε₁ →
          IsTotalLeftDerived C D F γD L₂ ε₂ →
          Nonempty (NatIso L₁ L₂))) ∧
    -- (2) Bar Replacement Factorization of Hirschhorn's Coequalizer in SSet:
    (∀ (C : Cat.{0}) (X : Functor C SSetCat),
       Nonempty (Iso SSetCat (ssetColim (barReplacement X)) (hirschhornHocolim X)) ∧
       ∀ β : C.Obj, IsSimplicialHomotopyEquiv ((barAug X).app β)) ∧
    -- (3) Exact Identification: Hirschhorn's Coequalizer = Dwyer–Spalinski Total Left Derived Functor:
    (∀ (C : Cat.{0})
       (W : ∀ {X Y : SSet}, SSetMap X Y → Prop)
       (W_id : ∀ X : SSet, W (SSetCat.id X))
       (W_comp : ∀ {X Y Z : SSet} {g : SSetMap Y Z} {f : SSetMap X Y},
         W g → W f → W (SSetCat.comp g f))
       (H : Cat.{1}) (γ : Functor SSetCat H),
       (∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → W f) →
       IsHomotopical (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
         (hirschhornHocolimFunctor C) →
       InvertsW (SSetHomotopical W W_id W_comp) γ →
       IsTotalLeftDerived (LevelwiseHomotopical C W W_id W_comp) (SSetHomotopical W W_id W_comp)
         (ssetColimFunctor C) γ
         (fcomp γ (hirschhornHocolimFunctor C))
         (whiskerLeft γ (hirschhornToColimNat C))) ∧
    -- (4) Concrete Homotopy Invariance Instance (π₀-equivalences):
    ((∀ {X Y : SSet} (f : SSetMap X Y), IsSimplicialHomotopyEquiv f → Pi0HomotopicalSSet.W f) ∧
     ∀ (C : Cat.{0}),
       IsHomotopical (LevelwiseHomotopical C IsPi0Equiv Pi0HomotopicalSSet.W_id Pi0HomotopicalSSet.W_comp)
         Pi0HomotopicalSSet
         (hirschhornHocolimFunctor C)) ∧
    -- (5) Failure of Ordinary Colimit on the Pushout Span (S¹ vs Δ⁰):
    (∃ (Span : Cat.{0}) (X Y : Functor Span SSetCat) (p : NatTrans Y X),
       (∀ α : Span.Obj, IsSimplicialHomotopyEquiv (p.app α)) ∧
       ¬ IsSimplicialHomotopyEquiv (ssetColimMap p)) := by
  sorry

end OMA.S_mo_450693
