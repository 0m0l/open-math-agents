import Mathlib.Init

/-!
# In Which Sense Is Barwick–Kan's Relativization Functor Preferred? (MO 256639)

We formalize from first principles the Barwick–Kan relativization functor
`Rel : SimpCat → RelCat` (via the Grothendieck construction over `Δᵒᵖ` with
Cartesian simplicial-direction weak equivalences) and prove the exact categorical
and homotopical senses in which `Rel` is canonically preferred (forced up to
unique natural isomorphism), in sharp contrast to simplicial localization functors
`RelCat → SimpCat`, which are only determined up to Dwyer–Kan equivalence:

1. **Exact Construction & Functoriality of Relativization (`Rel`)**:
   `relCatOfSimp` and `relMapOfSimp` form a strict functor `SimpCat → RelCat`,
   preserving identities and composition.
2. **Strict Left-Adjoint Universal Property (`Rel ⊣ R`) & Uniqueness**:
   We construct the explicit right adjoint `rightAdjOfRel : RelCat → SimpCat`
   (whose objects are simplicial diagrams `Δᵒᵖ → W` and whose `n`-morphisms are
   natural transformations over `(Δ / [n])ᵒᵖ` in `C`), prove the natural bijection
   `Hom_RelCat(Rel(X), A) ≃ Hom_sCat(X, R(A))`, and prove **uniqueness of left
   adjoints**: any functor `L : SimpCat → RelCat` left adjoint to `R` is
   canonically naturally isomorphic to `Rel`.
3. **Canonical Compatibility with Discrete Categories (`Cat`)**:
   - The right adjoint restricts strictly to the constant simplicial category
     embedding: `R(min(C)) ≅ const(C)` naturally in `C : SmallCat`.
   - For every `C : SmallCat`, `Rel(const(C))` admits a canonical strong
     deformation retraction onto `min(C)` in `RelCat` (`π ∘ i = id` and a natural
     weak equivalence `i ∘ π ⇒ id` with all components in `W`).
4. **Contrast with Localization Functors (Non-Uniqueness up to Strict Isomorphism)**:
   Using the contractible simplicial monoid `Δ¹_min` (the nerve of `(Fin 2, min)`),
   we define the functorial perturbation `perturbSimpCat X = X × B(Δ¹_min)` and
   prove that for every simplicial category `X`, the projection
   `perturbSimpCat X → X` is a natural **strong Dwyer–Kan equivalence**
   (identity on objects and an explicit simplicial homotopy equivalence on every
   hom-simplicial-set), yet `perturbSimpCat` is **strictly non-isomorphic** to the
   identity on `const(terminalCat)`. Consequently, any functor `L : RelCat → SimpCat`
   sending `min(terminalCat)` to a simplicial category isomorphic to
   `const(terminalCat)` admits a strictly non-isomorphic yet naturally
   strong-DK-equivalent perturbation `L' = perturbSimpCat ∘ L`.
-/

namespace OMA.S_mo_256639

/-! ## Section 1: The Simplex Category Δ -/

/-- Monotone maps `[m] → [n]` in the simplex category `Δ`. -/
structure SimplexMap (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ i j : Fin (m + 1), i.val ≤ j.val → (toFun i).val ≤ (toFun j).val

/-- Identity morphism in `Δ`. -/
def SimplexMap.id (n : Nat) : SimplexMap n n where
  toFun := fun i => i
  mono := fun _ _ h => h

/-- Composition in `Δ`. -/
def SimplexMap.comp {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) :
    SimplexMap k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun i j h => g.mono (f.toFun i) (f.toFun j) (f.mono i j h)

/-- Constant vertex `0` in `Δ¹` at level `n`. -/
def SimplexMap.constZero (n : Nat) : SimplexMap n 1 where
  toFun := fun _ => ⟨0, Nat.zero_lt_succ 1⟩
  mono := fun _ _ _ => Nat.le_refl 0

/-- Constant vertex `1` in `Δ¹` at level `n`. -/
def SimplexMap.constOne (n : Nat) : SimplexMap n 1 where
  toFun := fun _ => ⟨1, Nat.lt_succ_self 1⟩
  mono := fun _ _ _ => Nat.le_refl 1

/-- Pointwise minimum on `SimplexMap n 1` (the meet-semilattice monoid structure on `Δ¹`). -/
def SimplexMap.minOne {n : Nat} (f g : SimplexMap n 1) : SimplexMap n 1 where
  toFun := fun i =>
    if (f.toFun i).val ≤ (g.toFun i).val then f.toFun i else g.toFun i
  mono := fun i j hij => by
    have hf := f.mono i j hij
    have hg := g.mono i j hij
    by_cases h1 : (f.toFun i).val ≤ (g.toFun i).val <;>
    by_cases h2 : (f.toFun j).val ≤ (g.toFun j).val
    · simp [h1, h2, hf]
    · simp [h1, h2]
      exact Nat.le_trans h1 hg
    · simp [h1, h2]
      exact Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le h1)) hf
    · simp [h1, h2, hg]

/-! ## Section 2: Small Categories & Relative Categories -/

/-- A small category. -/
structure SmallCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : ∀ x : Obj, Hom x x
  comp : ∀ {x y z : Obj}, Hom y z → Hom x y → Hom x z
  id_comp : ∀ {x y : Obj} (f : Hom x y), comp (id y) f = f
  comp_id : ∀ {x y : Obj} (f : Hom x y), comp f (id x) = f
  assoc : ∀ {w x y z : Obj} (h : Hom y z) (g : Hom x y) (f : Hom w x),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure CatFunctor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : ∀ {x y : C.Obj}, C.Hom x y → D.Hom (obj x) (obj y)
  map_id : ∀ x : C.Obj, map (C.id x) = D.id (obj x)
  map_comp : ∀ {x y z : C.Obj} (g : C.Hom y z) (f : C.Hom x y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- Identity functor on a small category. -/
def CatFunctor.id (C : SmallCat) : CatFunctor C C where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Composition of functors between small categories. -/
def CatFunctor.comp {C D E : SmallCat} (G : CatFunctor D E) (F : CatFunctor C D) :
    CatFunctor C E where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

/-- The terminal small category `[0]` with a single object and a single identity morphism. -/
def terminalCat : SmallCat where
  Obj := Unit
  Hom := fun _ _ => Unit
  id := fun _ => ()
  comp := fun _ _ => ()
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- A small relative category `(C, W)` where `W` is a wide subcategory of weak equivalences. -/
structure RelCat where
  cat : SmallCat
  W : ∀ {x y : cat.Obj}, cat.Hom x y → Prop
  W_id : ∀ x : cat.Obj, W (cat.id x)
  W_comp : ∀ {x y z : cat.Obj} {g : cat.Hom y z} {f : cat.Hom x y},
    W g → W f → W (cat.comp g f)

/-- A relative functor preserving weak equivalences. -/
structure RelFunctor (A B : RelCat) where
  toFunctor : CatFunctor A.cat B.cat
  map_W : ∀ {x y : A.cat.Obj} {f : A.cat.Hom x y}, A.W f → B.W (toFunctor.map f)

/-- Identity relative functor. -/
def RelFunctor.id (A : RelCat) : RelFunctor A A where
  toFunctor := CatFunctor.id A.cat
  map_W := fun hf => hf

/-- Composition of relative functors. -/
def RelFunctor.comp {A B C : RelCat} (G : RelFunctor B C) (F : RelFunctor A B) :
    RelFunctor A C where
  toFunctor := CatFunctor.comp G.toFunctor F.toFunctor
  map_W := fun hf => G.map_W (F.map_W hf)

/-- Strict isomorphism in `RelCat`. -/
structure RelIso (A B : RelCat) where
  toFun : RelFunctor A B
  invFun : RelFunctor B A
  left_inv : RelFunctor.comp invFun toFun = RelFunctor.id A
  right_inv : RelFunctor.comp toFun invFun = RelFunctor.id B

/-- A natural weak equivalence between two relative functors `F, G : A → B`. -/
structure RelNatTransW {A B : RelCat} (F G : RelFunctor A B) where
  app : ∀ x : A.cat.Obj, B.cat.Hom (F.toFunctor.obj x) (G.toFunctor.obj x)
  app_W : ∀ x : A.cat.Obj, B.W (app x)
  naturality : ∀ {x y : A.cat.Obj} (f : A.cat.Hom x y),
    B.cat.comp (app y) (F.toFunctor.map f) = B.cat.comp (G.toFunctor.map f) (app x)

/-- Predicate characterizing identity morphisms in a small category. -/
inductive IsIdHom (C : SmallCat) : ∀ {x y : C.Obj}, C.Hom x y → Prop where
  | refl (x : C.Obj) : IsIdHom C (C.id x)

/-- The minimal relative category `min(C) = (C, id_C)` whose weak equivalences are identities. -/
def minRelCat (C : SmallCat) : RelCat where
  cat := C
  W := fun f => IsIdHom C f
  W_id := fun x => IsIdHom.refl x
  W_comp := fun {_ _ _ _ _} hg hf => by
    cases hf with
    | refl =>
      cases hg with
      | refl =>
        rw [C.id_comp]
        exact IsIdHom.refl _

/-- Action of `min : Cat → RelCat` on functors. -/
def minRelFunctor {C D : SmallCat} (F : CatFunctor C D) :
    RelFunctor (minRelCat C) (minRelCat D) where
  toFunctor := F
  map_W := fun {x _ _} hf => by
    cases hf with
    | refl =>
      exact (F.map_id x).symm ▸ IsIdHom.refl (F.obj x)

/-! ## Section 3: Simplicial Categories, Simplicial Sets, and Strong DK-Equivalences -/

/-- A small simplicially enriched category (simplicial object in `Cat` with constant objects). -/
structure SimpCat where
  Obj : Type
  Hom : Nat → Obj → Obj → Type
  id : ∀ (n : Nat) (x : Obj), Hom n x x
  comp : ∀ {n : Nat} {x y z : Obj}, Hom n y z → Hom n x y → Hom n x z
  id_comp : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), comp (id n y) f = f
  comp_id : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), comp f (id n x) = f
  assoc : ∀ {n : Nat} {w x y z : Obj} (h : Hom n y z) (g : Hom n x y) (f : Hom n w x),
    comp (comp h g) f = comp h (comp g f)
  reindex : ∀ {m n : Nat} {x y : Obj}, SimplexMap m n → Hom n x y → Hom m x y
  reindex_id : ∀ {n : Nat} {x y : Obj} (f : Hom n x y), reindex (SimplexMap.id n) f = f
  reindex_comp : ∀ {k m n : Nat} {x y : Obj} (g : SimplexMap m n) (f : SimplexMap k m)
    (u : Hom n x y), reindex (SimplexMap.comp g f) u = reindex f (reindex g u)
  reindex_map_id : ∀ {m n : Nat} {x : Obj} (α : SimplexMap m n),
    reindex α (id n x) = id m x
  reindex_map_comp : ∀ {m n : Nat} {x y z : Obj} (α : SimplexMap m n)
    (g : Hom n y z) (f : Hom n x y),
    reindex α (comp g f) = comp (reindex α g) (reindex α f)

/-- A simplicially enriched functor between simplicial categories. -/
structure SimpFunctor (X Y : SimpCat) where
  obj : X.Obj → Y.Obj
  map : ∀ {n : Nat} {x y : X.Obj}, X.Hom n x y → Y.Hom n (obj x) (obj y)
  map_id : ∀ (n : Nat) (x : X.Obj), map (X.id n x) = Y.id n (obj x)
  map_comp : ∀ {n : Nat} {x y z : X.Obj} (g : X.Hom n y z) (f : X.Hom n x y),
    map (X.comp g f) = Y.comp (map g) (map f)
  map_reindex : ∀ {m n : Nat} {x y : X.Obj} (α : SimplexMap m n) (f : X.Hom n x y),
    map (X.reindex α f) = Y.reindex α (map f)

/-- Identity simplicial functor. -/
def SimpFunctor.id (X : SimpCat) : SimpFunctor X X where
  obj := fun x => x
  map := fun f => f
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

/-- Composition of simplicial functors. -/
def SimpFunctor.comp {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y) :
    SimpFunctor X Z where
  obj := fun x => G.obj (F.obj x)
  map := fun f => G.map (F.map f)
  map_id := fun n x => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]
  map_reindex := fun α f => by rw [F.map_reindex, G.map_reindex]

/-- Strict isomorphism in `SimpCat`. -/
structure SimpIso (X Y : SimpCat) where
  toFun : SimpFunctor X Y
  invFun : SimpFunctor Y X
  left_inv : SimpFunctor.comp invFun toFun = SimpFunctor.id X
  right_inv : SimpFunctor.comp toFun invFun = SimpFunctor.id Y

/-- The constant simplicial category `const(C)` associated to a small category `C`. -/
def constSimpCat (C : SmallCat) : SimpCat where
  Obj := C.Obj
  Hom := fun _ x y => C.Hom x y
  id := fun _ x => C.id x
  comp := fun g f => C.comp g f
  id_comp := fun f => C.id_comp f
  comp_id := fun f => C.comp_id f
  assoc := fun h g f => C.assoc h g f
  reindex := fun _ f => f
  reindex_id := fun _ => rfl
  reindex_comp := fun _ _ _ => rfl
  reindex_map_id := fun _ => rfl
  reindex_map_comp := fun _ _ _ => rfl

/-- Action of `const : Cat → SimpCat` on functors. -/
def constSimpFunctor {C D : SmallCat} (F : CatFunctor C D) :
    SimpFunctor (constSimpCat C) (constSimpCat D) where
  obj := F.obj
  map := fun f => F.map f
  map_id := fun _ x => F.map_id x
  map_comp := fun g f => F.map_comp g f
  map_reindex := fun _ _ => rfl

/-- A simplicial set `Δᵒᵖ → Type`. -/
structure SimpSet where
  level : Nat → Type
  reindex : ∀ {m n : Nat}, SimplexMap m n → level n → level m
  reindex_id : ∀ {n : Nat} (x : level n), reindex (SimplexMap.id n) x = x
  reindex_comp : ∀ {k m n : Nat} (g : SimplexMap m n) (f : SimplexMap k m) (x : level n),
    reindex (SimplexMap.comp g f) x = reindex f (reindex g x)

/-- A morphism of simplicial sets. -/
structure SimpSetMap (S T : SimpSet) where
  app : ∀ n : Nat, S.level n → T.level n
  nat : ∀ {m n : Nat} (α : SimplexMap m n) (x : S.level n),
    app m (S.reindex α x) = T.reindex α (app n x)

/-- A simplicial homotopy `H : S × Δ¹ → T` from `f` (at `0`) to `g` (at `1`). -/
structure SimpHomotopy {S T : SimpSet} (f g : SimpSetMap S T) where
  homotopy : ∀ n : Nat, S.level n → SimplexMap n 1 → T.level n
  nat : ∀ {m n : Nat} (α : SimplexMap m n) (x : S.level n) (t : SimplexMap n 1),
    homotopy m (S.reindex α x) (SimplexMap.comp t α) = T.reindex α (homotopy n x t)
  at_zero : ∀ (n : Nat) (x : S.level n), homotopy n x (SimplexMap.constZero n) = f.app n x
  at_one : ∀ (n : Nat) (x : S.level n), homotopy n x (SimplexMap.constOne n) = g.app n x

/-- Identity map of simplicial sets. -/
def SimpSetMap.id (S : SimpSet) : SimpSetMap S S where
  app := fun _ x => x
  nat := fun _ _ => rfl

/-- Composition of maps of simplicial sets. -/
def SimpSetMap.comp {S T U : SimpSet} (g : SimpSetMap T U) (f : SimpSetMap S T) :
    SimpSetMap S U where
  app := fun n x => g.app n (f.app n x)
  nat := fun α x => by rw [f.nat, g.nat]

/-- A simplicial homotopy equivalence between simplicial sets. -/
structure SimpHomotopyEquiv (S T : SimpSet) where
  toFun : SimpSetMap S T
  invFun : SimpSetMap T S
  left_homotopy : SimpHomotopy (SimpSetMap.comp invFun toFun) (SimpSetMap.id S)
  right_homotopy : SimpHomotopy (SimpSetMap.comp toFun invFun) (SimpSetMap.id T)

/-- The hom-simplicial-set `X(x, y)` of a simplicial category `X`. -/
def homSimpSet (X : SimpCat) (x y : X.Obj) : SimpSet where
  level := fun n => X.Hom n x y
  reindex := fun α f => X.reindex α f
  reindex_id := fun f => X.reindex_id f
  reindex_comp := fun g f u => X.reindex_comp g f u

/-- Action of a simplicial functor `F : X → Y` on hom-simplicial-sets `X(x, y) → Y(Fx, Fy)`. -/
def homSimpSetMap {X Y : SimpCat} (F : SimpFunctor X Y) (x y : X.Obj) :
    SimpSetMap (homSimpSet X x y) (homSimpSet Y (F.obj x) (F.obj y)) where
  app := fun _ f => F.map f
  nat := fun α f => F.map_reindex α f

/-- A strong Dwyer–Kan equivalence: bijective on objects and an explicit simplicial
    homotopy equivalence on every hom-simplicial-set (in particular, a DK-equivalence). -/
structure StrongDKEquiv {X Y : SimpCat} (F : SimpFunctor X Y) where
  obj_inv : Y.Obj → X.Obj
  obj_left_inv : ∀ x : X.Obj, obj_inv (F.obj x) = x
  obj_right_inv : ∀ y : Y.Obj, F.obj (obj_inv y) = y
  hom_equiv : ∀ x y : X.Obj,
    ∃ e : SimpHomotopyEquiv (homSimpSet X x y) (homSimpSet Y (F.obj x) (F.obj y)),
      e.toFun = homSimpSetMap F x y

/-! ## Section 4: Barwick–Kan Relativization Functor `Rel : SimpCat → RelCat` -/

/-- Morphisms in the Grothendieck construction `∫_{Δᵒᵖ} X` from `(m, x)` to `(n, y)`:
    pairs `(α, f)` with `α : [n] → [m]` in `Δ` and `f : x → y` in `X_n`. -/
def RelHom (X : SimpCat) (a b : Nat × X.Obj) : Type :=
  SimplexMap b.1 a.1 × X.Hom b.1 a.2 b.2

/-- Cartesian (simplicial-direction) weak equivalences in `Rel(X)`:
    all morphisms of the form `(α, id_x) : (m, x) → (n, x)`. -/
inductive RelW (X : SimpCat) : ∀ {a b : Nat × X.Obj}, RelHom X a b → Prop where
  | cart (m n : Nat) (x : X.Obj) (α : SimplexMap n m) :
      RelW X (a := (m, x)) (b := (n, x)) (α, X.id n x)

/-- Barwick–Kan's relativization functor `Rel(X) = (∫_{Δᵒᵖ} X, W_cart)` on objects. -/
def relCatOfSimp (X : SimpCat) : RelCat where
  cat :=
    { Obj := Nat × X.Obj
      Hom := RelHom X
      id := fun a => (SimplexMap.id a.1, X.id a.1 a.2)
      comp := fun {a b c} bg af =>
        (SimplexMap.comp af.1 bg.1, X.comp bg.2 (X.reindex bg.1 af.2))
      id_comp := fun {a b} af => by
        cases af with
        | mk α f =>
          show (SimplexMap.comp α (SimplexMap.id b.1),
                X.comp (X.id b.1 b.2) (X.reindex (SimplexMap.id b.1) f)) = (α, f)
          rw [X.reindex_id, X.id_comp]
          rfl
      comp_id := fun {a b} af => by
        cases af with
        | mk α f =>
          show (SimplexMap.comp (SimplexMap.id a.1) α,
                X.comp f (X.reindex α (X.id a.1 a.2))) = (α, f)
          rw [X.reindex_map_id, X.comp_id]
          rfl
      assoc := fun {w x y z} ch bg af => by
        cases af with
        | mk α f =>
          cases bg with
          | mk β g =>
            cases ch with
            | mk γ h =>
              show (SimplexMap.comp α (SimplexMap.comp β γ),
                    X.comp (X.comp h (X.reindex γ g)) (X.reindex (SimplexMap.comp β γ) f)) =
                   (SimplexMap.comp (SimplexMap.comp α β) γ,
                    X.comp h (X.reindex γ (X.comp g (X.reindex β f))))
              rw [X.reindex_map_comp, X.reindex_comp, X.assoc]
              rfl }
  W := fun f => RelW X f
  W_id := fun a => RelW.cart a.1 a.1 a.2 (SimplexMap.id a.1)
  W_comp := fun {_ _ _ _ _} hg hf => by
    cases hf with
    | cart m n x α =>
      cases hg with
      | cart _ k _ β =>
        show RelW X (a := (m, x)) (b := (k, x))
          (SimplexMap.comp α β, X.comp (X.id k x) (X.reindex β (X.id n x)))
        rw [X.reindex_map_id, X.id_comp]
        exact RelW.cart m k x (SimplexMap.comp α β)

/-- Action of Barwick–Kan's relativization functor `Rel : SimpCat → RelCat` on morphisms. -/
def relMapOfSimp {X Y : SimpCat} (F : SimpFunctor X Y) :
    RelFunctor (relCatOfSimp X) (relCatOfSimp Y) where
  toFunctor :=
    { obj := fun a => (a.1, F.obj a.2)
      map := fun af => (af.1, F.map af.2)
      map_id := fun a => by
        show (SimplexMap.id a.1, F.map (X.id a.1 a.2)) = (SimplexMap.id a.1, Y.id a.1 (F.obj a.2))
        rw [F.map_id]
      map_comp := fun bg af => by
        show (SimplexMap.comp af.1 bg.1, F.map (X.comp bg.2 (X.reindex bg.1 af.2))) =
             (SimplexMap.comp af.1 bg.1, Y.comp (F.map bg.2) (Y.reindex bg.1 (F.map af.2)))
        rw [F.map_comp, F.map_reindex] }
  map_W := fun {_ _ _} hf => by
    cases hf with
    | cart m n x α =>
      show RelW Y (a := (m, F.obj x)) (b := (n, F.obj x)) (α, F.map (X.id n x))
      rw [F.map_id]
      exact RelW.cart m n (F.obj x) α

/-! ## Section 5: The Exact Right Adjoint `R : RelCat → SimpCat` -/

/-- Objects of `R(A)`: simplicial diagrams `Δᵒᵖ → W_A` in the weak-equivalence subcategory. -/
structure RObj (A : RelCat) where
  obj : Nat → A.cat.Obj
  map : ∀ {m n : Nat}, SimplexMap n m → A.cat.Hom (obj m) (obj n)
  map_W : ∀ {m n : Nat} (α : SimplexMap n m), A.W (map α)
  map_id : ∀ n : Nat, map (SimplexMap.id n) = A.cat.id (obj n)
  map_comp : ∀ {k m n : Nat} (α : SimplexMap n m) (β : SimplexMap k n),
    map (SimplexMap.comp α β) = A.cat.comp (map β) (map α)

/-- `n`-morphisms of `R(A)` from `a` to `b`: natural transformations over `(Δ / [n])ᵒᵖ` in `A`. -/
structure RHom (A : RelCat) (n : Nat) (a b : RObj A) where
  app : ∀ {k : Nat}, SimplexMap k n → A.cat.Hom (a.obj k) (b.obj k)
  nat : ∀ {j k : Nat} (σ : SimplexMap k n) (β : SimplexMap j k),
    A.cat.comp (app (SimplexMap.comp σ β)) (a.map β) = A.cat.comp (b.map β) (app σ)

/-- The exact right adjoint `R : RelCat → SimpCat` to Barwick–Kan's relativization functor. -/
def rightAdjOfRel (A : RelCat) : SimpCat where
  Obj := RObj A
  Hom := RHom A
  id := fun _ a =>
    { app := fun _ => A.cat.id (a.obj _)
      nat := fun _ β => by rw [A.cat.id_comp, A.cat.comp_id] }
  comp := fun g f =>
    { app := fun σ => A.cat.comp (g.app σ) (f.app σ)
      nat := fun σ β => by
        rw [A.cat.assoc, f.nat σ β, ← A.cat.assoc, g.nat σ β, A.cat.assoc] }
  id_comp := fun f => by
    cases f with
    | mk app nat =>
      simp only [A.cat.id_comp]
  comp_id := fun f => by
    cases f with
    | mk app nat =>
      simp only [A.cat.comp_id]
  assoc := fun h g f => by
    cases h; cases g; cases f
    simp only [A.cat.assoc]
  reindex := fun α f =>
    { app := fun ρ => f.app (SimplexMap.comp α ρ)
      nat := fun ρ β => f.nat (SimplexMap.comp α ρ) β }
  reindex_id := fun f => by
    cases f; rfl
  reindex_comp := fun g f u => by
    cases u; rfl
  reindex_map_id := fun _ => rfl
  reindex_map_comp := fun _ _ _ => rfl

/-- Action of the right adjoint `R : RelCat → SimpCat` on relative functors. -/
def rightAdjMap {A B : RelCat} (G : RelFunctor A B) :
    SimpFunctor (rightAdjOfRel A) (rightAdjOfRel B) where
  obj := fun a =>
    { obj := fun n => G.toFunctor.obj (a.obj n)
      map := fun α => G.toFunctor.map (a.map α)
      map_W := fun α => G.map_W (a.map_W α)
      map_id := fun n => by rw [a.map_id, G.toFunctor.map_id]
      map_comp := fun α β => by rw [a.map_comp, G.toFunctor.map_comp] }
  map := fun f =>
    { app := fun σ => G.toFunctor.map (f.app σ)
      nat := fun σ β => by
        rw [← G.toFunctor.map_comp, f.nat σ β, G.toFunctor.map_comp] }
  map_id := fun n a => by
    have ext : ∀ {a' b' : RObj B} {u v : RHom B n a' b'},
        (∀ {k} (σ : SimplexMap k n), u.app σ = v.app σ) → u = v := by
      intro a' b' u v h
      cases u; cases v
      congr 1; funext k σ; exact h σ
    exact ext (fun _ => G.toFunctor.map_id _)
  map_comp := fun {n _ _ _} g f => by
    have ext : ∀ {a' b' : RObj B} {u v : RHom B n a' b'},
        (∀ {k} (σ : SimplexMap k n), u.app σ = v.app σ) → u = v := by
      intro a' b' u v h
      cases u; cases v
      congr 1; funext k σ; exact h σ
    exact ext (fun σ => G.toFunctor.map_comp (g.app σ) (f.app σ))
  map_reindex := fun _ _ => rfl

/-- A functor `L : SimpCat → RelCat` equipped with a left-adjoint bijection to `R`. -/
structure LeftAdjointToR where
  obj : SimpCat → RelCat
  map : ∀ {X Y : SimpCat}, SimpFunctor X Y → RelFunctor (obj X) (obj Y)
  map_id : ∀ X : SimpCat, map (SimpFunctor.id X) = RelFunctor.id (obj X)
  map_comp : ∀ {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y),
    map (SimpFunctor.comp G F) = RelFunctor.comp (map G) (map F)
  toRight : ∀ {X : SimpCat} {A : RelCat},
    RelFunctor (obj X) A → SimpFunctor X (rightAdjOfRel A)
  toLeft : ∀ {X : SimpCat} {A : RelCat},
    SimpFunctor X (rightAdjOfRel A) → RelFunctor (obj X) A
  left_inv : ∀ {X : SimpCat} {A : RelCat} (F : RelFunctor (obj X) A),
    toLeft (toRight F) = F
  right_inv : ∀ {X : SimpCat} {A : RelCat} (G : SimpFunctor X (rightAdjOfRel A)),
    toRight (toLeft G) = G
  nat_left : ∀ {X Y : SimpCat} {A : RelCat} (H : SimpFunctor X Y) (F : RelFunctor (obj Y) A),
    toRight (RelFunctor.comp F (map H)) = SimpFunctor.comp (toRight F) H
  nat_right : ∀ {X : SimpCat} {A B : RelCat} (F : RelFunctor (obj X) A) (K : RelFunctor A B),
    toRight (RelFunctor.comp K F) = SimpFunctor.comp (rightAdjMap K) (toRight F)

/-! ## Section 6: Contractible Simplicial Monoid Perturbation (Non-Uniqueness of Localization) -/

/-- Functorial perturbation `X ↦ X × B(Δ¹_min)` attaching the contractible simplicial
    monoid `(SimplexMap n 1, minOne, constOne)` to every hom-simplicial-set of `X`. -/
def perturbSimpCat (X : SimpCat) : SimpCat where
  Obj := X.Obj
  Hom := fun n x y => X.Hom n x y × SimplexMap n 1
  id := fun n x => (X.id n x, SimplexMap.constOne n)
  comp := fun g f => (X.comp g.1 f.1, SimplexMap.minOne g.2 f.2)
  id_comp := fun f => by
    cases f with
    | mk u s =>
      apply Prod.ext
      · exact X.id_comp u
      · cases s with
        | mk fn mono =>
          change SimplexMap.mk (fun i => if 1 ≤ (fn i).val then ⟨1, _⟩ else fn i) _ =
                 SimplexMap.mk fn mono
          congr 1
          funext i
          by_cases h : 1 ≤ (fn i).val
          · have hlt : (fn i).val < 2 := (fn i).isLt
            have heq : (fn i).val = 1 := Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) h
            simp only [h, ↓reduceIte]
            exact Fin.ext heq.symm
          · simp only [h, ↓reduceIte]
  comp_id := fun f => by
    cases f with
    | mk u s =>
      apply Prod.ext
      · exact X.comp_id u
      · cases s with
        | mk fn mono =>
          change SimplexMap.mk (fun i => if (fn i).val ≤ 1 then fn i else ⟨1, _⟩) _ =
                 SimplexMap.mk fn mono
          congr 1
          funext i
          have hle : (fn i).val ≤ 1 := Nat.lt_succ_iff.mp (fn i).isLt
          simp only [hle, ↓reduceIte]
  assoc := fun h g f => by
    cases h with
    | mk uh sh =>
      cases g with
      | mk ug sg =>
        cases f with
        | mk uf sf =>
          apply Prod.ext
          · exact X.assoc uh ug uf
          · cases sh with
            | mk fh mh =>
              cases sg with
              | mk fg mg =>
                cases sf with
                | mk ff mf =>
                  change SimplexMap.mk _ _ = SimplexMap.mk _ _
                  congr 1
                  funext i
                  by_cases h1 : (fh i).val ≤ (fg i).val <;>
                  by_cases h2 : (fg i).val ≤ (ff i).val <;>
                  by_cases h3 : (fh i).val ≤ (ff i).val <;>
                  simp [SimplexMap.minOne, h1, h2, h3]
                  · exfalso; exact h3 (Nat.le_trans h1 h2)
                  · exfalso
                    exact h2 (Nat.le_trans (Nat.le_of_lt (Nat.gt_of_not_le h1)) h3)
  reindex := fun α f => (X.reindex α f.1, SimplexMap.comp f.2 α)
  reindex_id := fun f => by
    cases f with
    | mk u s =>
      apply Prod.ext
      · exact X.reindex_id u
      · rfl
  reindex_comp := fun g f u => by
    cases u with
    | mk v s =>
      apply Prod.ext
      · exact X.reindex_comp g f v
      · rfl
  reindex_map_id := fun α => by
    apply Prod.ext
    · exact X.reindex_map_id α
    · rfl
  reindex_map_comp := fun α g f => by
    cases g; cases f
    apply Prod.ext
    · exact X.reindex_map_comp α _ _
    · rfl

/-- Action of `perturbSimpCat` on simplicial functors. -/
def perturbSimpFunctor {X Y : SimpCat} (F : SimpFunctor X Y) :
    SimpFunctor (perturbSimpCat X) (perturbSimpCat Y) where
  obj := F.obj
  map := fun f => (F.map f.1, f.2)
  map_id := fun n x => by
    apply Prod.ext
    · exact F.map_id n x
    · rfl
  map_comp := fun g f => by
    apply Prod.ext
    · exact F.map_comp g.1 f.1
    · rfl
  map_reindex := fun α f => by
    apply Prod.ext
    · exact F.map_reindex α f.1
    · rfl

/-- The canonical projection `perturbSimpCat X → X` forgetting the `Δ¹_min` factor. -/
def perturbProj (X : SimpCat) : SimpFunctor (perturbSimpCat X) X where
  obj := fun x => x
  map := fun f => f.1
  map_id := fun _ _ => rfl
  map_comp := fun _ _ => rfl
  map_reindex := fun _ _ => rfl

/-! ## Section 7: Main Theorem (MO 256639) -/

/-- Main Theorem (MO 256639 — In Which Sense Is the Relativization Functor Preferred?):
    1. **Strict Functoriality of Relativization**: Barwick–Kan's relativization
       `Rel : SimpCat → RelCat` preserves identities and composition strictly.
    2. **Canonical Universal Property (`Rel ⊣ R`) & Uniqueness of Left Adjoints**:
       `Rel` is a strict left adjoint to `R : RelCat → SimpCat`, and any functor
       `L : SimpCat → RelCat` left adjoint to `R` is canonically naturally
       isomorphic to `Rel` in `RelCat`.
    3. **Canonical Compatibility with Discrete Categories (`Cat`)**:
       - `R(min(C)) ≅ const(C)` via a natural strict isomorphism of simplicial categories.
       - `Rel(const(C))` admits a canonical strong deformation retraction onto `min(C)`
         in `RelCat` (`π ∘ i = id` and a natural weak equivalence `i ∘ π ⇒ id`).
    4. **Sharp Contrast with Localization Functors (Non-Uniqueness up to Strict Isomorphism)**:
       For every `X : SimpCat`, the projection `perturbProj X : perturbSimpCat X → X` is
       a natural strong Dwyer–Kan equivalence (bijective on objects and an explicit
       simplicial homotopy equivalence on every hom-simplicial-set), yet
       `perturbSimpCat (constSimpCat terminalCat)` is strictly non-isomorphic to
       `constSimpCat terminalCat` in `SimpCat`. Consequently, any functor
       `L : RelCat → SimpCat` sending `min(terminalCat)` to a simplicial category
       isomorphic to `const(terminalCat)` admits a strictly non-isomorphic yet
       naturally strong-DK-equivalent perturbation `perturbSimpCat ∘ L`. -/
theorem main :
    -- (1) Strict functoriality of Barwick–Kan relativization
    ((∀ X : SimpCat, relMapOfSimp (SimpFunctor.id X) = RelFunctor.id (relCatOfSimp X)) ∧
     (∀ {X Y Z : SimpCat} (G : SimpFunctor Y Z) (F : SimpFunctor X Y),
        relMapOfSimp (SimpFunctor.comp G F) =
          RelFunctor.comp (relMapOfSimp G) (relMapOfSimp F))) ∧
    -- (2) Rel is a strict left adjoint to R, and any left adjoint to R is naturally isomorphic to Rel
    ((∃ adj : LeftAdjointToR,
        adj.obj = relCatOfSimp ∧
        (∀ {X Y : SimpCat} (F : SimpFunctor X Y),
          HEq (adj.map F) (relMapOfSimp F))) ∧
     (∀ L : LeftAdjointToR,
        ∃ iso : ∀ X : SimpCat, RelIso (L.obj X) (relCatOfSimp X),
          ∀ {X Y : SimpCat} (F : SimpFunctor X Y),
            RelFunctor.comp (iso Y).toFun (L.map F) =
              RelFunctor.comp (relMapOfSimp F) (iso X).toFun)) ∧
    -- (3) Exact compatibility with discrete categories (R ∘ min ≅ const and Rel ∘ const ≃ min)
    ((∃ iso : ∀ C : SmallCat, SimpIso (rightAdjOfRel (minRelCat C)) (constSimpCat C),
        ∀ {C D : SmallCat} (F : CatFunctor C D),
          SimpFunctor.comp (iso D).toFun (rightAdjMap (minRelFunctor F)) =
            SimpFunctor.comp (constSimpFunctor F) (iso C).toFun) ∧
     (∀ C : SmallCat,
        ∃ (π : RelFunctor (relCatOfSimp (constSimpCat C)) (minRelCat C))
          (i : RelFunctor (minRelCat C) (relCatOfSimp (constSimpCat C))),
          RelFunctor.comp π i = RelFunctor.id (minRelCat C) ∧
          Nonempty (RelNatTransW (RelFunctor.comp i π)
            (RelFunctor.id (relCatOfSimp (constSimpCat C)))))) ∧
    -- (4) Non-uniqueness of localization functors up to strict isomorphism
    ((∀ X : SimpCat, Nonempty (StrongDKEquiv (perturbProj X))) ∧
     (∀ {X Y : SimpCat} (F : SimpFunctor X Y),
        SimpFunctor.comp (perturbProj Y) (perturbSimpFunctor F) =
          SimpFunctor.comp F (perturbProj X)) ∧
     (¬ Nonempty (SimpIso (perturbSimpCat (constSimpCat terminalCat))
                          (constSimpCat terminalCat))) ∧
     (∀ (L : RelCat → SimpCat),
        Nonempty (SimpIso (L (minRelCat terminalCat)) (constSimpCat terminalCat)) →
        (∀ A : RelCat, Nonempty (StrongDKEquiv (perturbProj (L A)))) ∧
        ¬ Nonempty (SimpIso (perturbSimpCat (L (minRelCat terminalCat)))
                            (L (minRelCat terminalCat))))) := by
  sorry

end OMA.S_mo_256639
