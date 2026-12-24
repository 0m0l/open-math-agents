import Mathlib.Init

/-!
# Barwick–Schommer-Pries Notation 6.5 & Lemma 6.7 (`mo-507760`)

In Notation 6.5 of Barwick and Schommer-Pries, *On the Unicity of the Homotopy Theory
of Higher Categories*, the set `S_00` of morphisms in `PSh(Upsilon_n)` contains the
equal-dimension pasting maps
  `nu(C_m) ∪^{nu(C_i)} nu(C_m) -> nu(C_m ∪^{C_i} C_m)`  (0 <= i < m <= n).
In Lemma 6.7, one needs the general pasting maps
  `nu(C_j) ∪^{nu(C_i)} nu(C_k) -> nu(C_j ∪^{C_i} C_k)`  (0 <= i < j, k <= n)
(for instance `nu(C_1) ∪^{nu(C_0)} nu(C_2) -> nu(C_1 ∪^{C_0} C_2)`) to be isomorphisms
in the localization `C := S_00^{-1} PSh(Upsilon_n)`.

We formalize from first principles:
1. Locally small categories, presheaves, pointwise presheaf pushouts, `S`-local
   presheaves, and `S`-local equivalences (isomorphisms in `S^{-1} PSh(I)`).
2. Abstract `n`-dimensional globular cell systems `(G, Upsilon_n, nu, C_0..C_n)` with
   standard boundary inclusions, globe retractions `C_a -> C_b -> C_a` under `C_i`,
   and cell pushouts `C_j ∪^{C_i} C_k` in `G`.
3. Locally posetal strict 2-categories (`PosetCat`, modelling gaunt 2-categories
   `Gaunt_2`) and the concrete globes `C_0, C_1, C_2`.
4. The main theorem showing that:
   - Every general pasting map `phi_{i,j,k}` (`0 <= i < j, k <= n`) is already an
     `S_00`-local equivalence whenever `S_00` contains the equal-dimension family `B_n`,
     without enlarging `B_n`.
   - Enlarging `B_n` to the general family `B_n^gen` yields the exact same class of
     local presheaves (hence the exact same localization).
   - There exists a genuine gaunt 2-category (`PosetCat`) realization for `n = 2` in
     which `phi_{0,1,2} : nu(C_1) ∪^{nu(C_0)} nu(C_2) -> nu(C_1 ∪^{C_0} C_2)` is
     strictly NOT a presheaf isomorphism (not surjective on `C_1`-points), yet IS an
     `S_00`-local equivalence for every `S_00` containing `B_2`.
-/

namespace OMA.S_mo_507760

universe u

/-! ### 1. Categories, Presheaves, Pushouts, and Bousfield Localization -/

/-- A locally small category (objects in `Type u`, hom-sets in `Type`). -/
structure Cat where
  Obj : Type u
  Hom : Obj → Obj → Type
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom X Y → Hom Y Z → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id X) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id Y) = f
  comp_assoc : ∀ {W X Y Z : Obj} (f : Hom W X) (g : Hom X Y) (h : Hom Y Z),
    comp (comp f g) h = comp f (comp g h)

structure Presheaf (I : Cat.{0}) where
  obj : I.Obj → Type
  map : {a b : I.Obj} → I.Hom a b → obj b → obj a
  map_id : ∀ (a : I.Obj) (x : obj a), map (I.id a) x = x
  map_comp : ∀ {a b c : I.Obj} (f : I.Hom a b) (g : I.Hom b c) (x : obj c),
    map (I.comp f g) x = map f (map g x)

structure PShNat {I : Cat.{0}} (F G : Presheaf I) where
  app : (a : I.Obj) → F.obj a → G.obj a
  natural : ∀ {a b : I.Obj} (f : I.Hom a b) (x : F.obj b),
    app a (F.map f x) = G.map f (app b x)

def pshNatComp {I : Cat.{0}} {F G H : Presheaf I}
    (α : PShNat F G) (β : PShNat G H) : PShNat F H where
  app a x := β.app a (α.app a x)
  natural f x := by rw [α.natural, β.natural]

/-- Relation generating the pointwise pushout `X ∪^Z Y` at index `a`. -/
inductive PushoutRel {I : Cat.{0}} {Z X Y : Presheaf I}
    (u : PShNat Z X) (v : PShNat Z Y) (a : I.Obj) :
    Sum (X.obj a) (Y.obj a) → Sum (X.obj a) (Y.obj a) → Prop where
  | glue (z : Z.obj a) : PushoutRel u v a (Sum.inl (u.app a z)) (Sum.inr (v.app a z))

/-- Pointwise pushout presheaf `X ∪^Z Y` in `PSh(I)`. -/
def pshPushout {I : Cat.{0}} {Z X Y : Presheaf I}
    (u : PShNat Z X) (v : PShNat Z Y) : Presheaf I where
  obj a := Quot (PushoutRel u v a)
  map {a b} f :=
    Quot.lift
      (fun s => match s with
        | Sum.inl x => Quot.mk _ (Sum.inl (X.map f x))
        | Sum.inr y => Quot.mk _ (Sum.inr (Y.map f y)))
      (fun s₁ s₂ h => by
        cases h with
        | glue z =>
          show Quot.mk _ (Sum.inl (X.map f (u.app b z))) =
            Quot.mk _ (Sum.inr (Y.map f (v.app b z)))
          rw [← u.natural f z, ← v.natural f z]
          exact Quot.sound (PushoutRel.glue (Z.map f z)))
  map_id a q := by
    induction q using Quot.ind with
    | _ s =>
      cases s with
      | inl x => exact congrArg (fun t => Quot.mk _ (Sum.inl t)) (X.map_id a x)
      | inr y => exact congrArg (fun t => Quot.mk _ (Sum.inr t)) (Y.map_id a y)
  map_comp f g q := by
    induction q using Quot.ind with
    | _ s =>
      cases s with
      | inl x => exact congrArg (fun t => Quot.mk _ (Sum.inl t)) (X.map_comp f g x)
      | inr y => exact congrArg (fun t => Quot.mk _ (Sum.inr t)) (Y.map_comp f g y)

/-- Universal mediator out of a presheaf pushout `X ∪^Z Y -> W`. -/
def pshPushoutDesc {I : Cat.{0}} {Z X Y W : Presheaf I}
    {u : PShNat Z X} {v : PShNat Z Y}
    (p : PShNat X W) (q : PShNat Y W)
    (hcomm : ∀ (a : I.Obj) (z : Z.obj a), p.app a (u.app a z) = q.app a (v.app a z)) :
    PShNat (pshPushout u v) W where
  app a :=
    Quot.lift
      (fun s => match s with
        | Sum.inl x => p.app a x
        | Sum.inr y => q.app a y)
      (fun s₁ s₂ h => by
        cases h with
        | glue z => exact hcomm a z)
  natural {a b} f qt := by
    induction qt using Quot.ind with
    | _ s =>
      cases s with
      | inl x => exact p.natural f x
      | inr y => exact q.natural f y

/-- A morphism in `PSh(I)` packaged with its endpoints. -/
structure PShMor (I : Cat.{0}) where
  dom : Presheaf I
  cod : Presheaf I
  hom : PShNat dom cod

def IsBijective {α β : Type} (f : α → β) : Prop :=
  (∀ x y : α, f x = f y → x = y) ∧ (∀ y : β, ∃ x : α, f x = y)

/-- A presheaf `F` is `S`-local if every morphism in `S` induces a bijection on Hom into `F`. -/
def IsLocal {I : Cat.{0}} (S : PShMor I → Prop) (F : Presheaf I) : Prop :=
  ∀ m : PShMor I, S m → IsBijective (fun (g : PShNat m.cod F) => pshNatComp m.hom g)

/-- A presheaf morphism `u : A -> B` is an `S`-local equivalence (an isomorphism in
    `S^{-1} PSh(I)`) if it induces a bijection on Hom into every `S`-local presheaf. -/
def IsLocalEquiv {I : Cat.{0}} (S : PShMor I → Prop) {A B : Presheaf I}
    (u : PShNat A B) : Prop :=
  ∀ F : Presheaf I, IsLocal S F → IsBijective (fun (g : PShNat B F) => pshNatComp u g)

/-- Surjectivity of a presheaf morphism at a single index object `a`. -/
def IsSurjAt {I : Cat.{0}} {A B : Presheaf I} (u : PShNat A B) (a : I.Obj) : Prop :=
  ∀ y : B.obj a, ∃ x : A.obj a, u.app a x = y

/-! ### 2. Abstract Nerve Functor, Pushout Squares, and Globular Cell Systems -/

/-- A nerve functor `nu : G -> PSh(I)` on a locally small category `G`. -/
structure NerveFunctor (G : Cat.{u}) (I : Cat.{0}) where
  obj : G.Obj → Presheaf I
  map : {X Y : G.Obj} → G.Hom X Y → PShNat (obj X) (obj Y)
  map_id : ∀ (X : G.Obj) (a : I.Obj) (x : (obj X).obj a),
    (map (G.id X)).app a x = x
  map_comp : ∀ {X Y Z : G.Obj} (f : G.Hom X Y) (g : G.Hom Y Z) (a : I.Obj) (x : (obj X).obj a),
    (map (G.comp f g)).app a x = (map g).app a ((map f).app a x)

/-- A pushout square in `G`: `Z -> X` and `Z -> Y` glued into `P`. -/
structure PushoutIn (G : Cat.{u}) {Z X Y : G.Obj} (u : G.Hom Z X) (v : G.Hom Z Y) where
  apex : G.Obj
  inl : G.Hom X apex
  inr : G.Hom Y apex
  comm : G.comp u inl = G.comp v inr
  desc : ∀ {W : G.Obj} (p : G.Hom X W) (q : G.Hom Y W),
    G.comp u p = G.comp v q → G.Hom apex W
  desc_inl : ∀ {W : G.Obj} (p : G.Hom X W) (q : G.Hom Y W) (h : G.comp u p = G.comp v q),
    G.comp inl (desc p q h) = p
  desc_inr : ∀ {W : G.Obj} (p : G.Hom X W) (q : G.Hom Y W) (h : G.comp u p = G.comp v q),
    G.comp inr (desc p q h) = q
  desc_uniq : ∀ {W : G.Obj} (p : G.Hom X W) (q : G.Hom Y W) (h : G.comp u p = G.comp v q)
    (k : G.Hom apex W), G.comp inl k = p → G.comp inr k = q → k = desc p q h

/-- Canonical pushout comparison morphism `nu(X) ∪^{nu(Z)} nu(Y) -> nu(P)` in `PSh(I)`. -/
def pushoutComparison {G : Cat.{u}} {I : Cat.{0}} (nu : NerveFunctor G I)
    {Z X Y : G.Obj} {u : G.Hom Z X} {v : G.Hom Z Y} (P : PushoutIn G u v) :
    PShNat (pshPushout (nu.map u) (nu.map v)) (nu.obj P.apex) :=
  pshPushoutDesc (nu.map P.inl) (nu.map P.inr) (fun a z => by
    rw [← nu.map_comp u P.inl a z, ← nu.map_comp v P.inr a z, P.comm])

/-- An `n`-dimensional globular cell system `(G, Upsilon_n, nu, C_0..C_n)` equipped with
    source/target boundary inclusions `C_i -> C_k`, standard globe retractions
    `C_a -> C_b -> C_a` compatible with lower boundaries, and cell pushouts
    `C_j ∪^{C_i} C_k` in `G` for all `0 <= i < j, k <= n`. -/
structure GlobularCellSystem (n : Nat) where
  G : Cat.{u}
  Upsilon : Cat.{0}
  nu : NerveFunctor G Upsilon
  cell : Fin (n + 1) → G.Obj
  srcIncl : ∀ (i k : Fin (n + 1)), i.1 < k.1 → G.Hom (cell i) (cell k)
  tgtIncl : ∀ (i k : Fin (n + 1)), i.1 < k.1 → G.Hom (cell i) (cell k)
  embed : ∀ (a b : Fin (n + 1)), a.1 ≤ b.1 → G.Hom (cell a) (cell b)
  retract : ∀ (a b : Fin (n + 1)), a.1 ≤ b.1 → G.Hom (cell b) (cell a)
  retract_embed : ∀ (a b : Fin (n + 1)) (hab : a.1 ≤ b.1),
    G.comp (embed a b hab) (retract a b hab) = G.id (cell a)
  embed_src : ∀ (i a b : Fin (n + 1)) (hia : i.1 < a.1) (hab : a.1 ≤ b.1),
    G.comp (srcIncl i a hia) (embed a b hab) = srcIncl i b (Nat.lt_of_lt_of_le hia hab)
  embed_tgt : ∀ (i a b : Fin (n + 1)) (hia : i.1 < a.1) (hab : a.1 ≤ b.1),
    G.comp (tgtIncl i a hia) (embed a b hab) = tgtIncl i b (Nat.lt_of_lt_of_le hia hab)
  retract_src : ∀ (i a b : Fin (n + 1)) (hia : i.1 < a.1) (hab : a.1 ≤ b.1),
    G.comp (srcIncl i b (Nat.lt_of_lt_of_le hia hab)) (retract a b hab) = srcIncl i a hia
  retract_tgt : ∀ (i a b : Fin (n + 1)) (hia : i.1 < a.1) (hab : a.1 ≤ b.1),
    G.comp (tgtIncl i b (Nat.lt_of_lt_of_le hia hab)) (retract a b hab) = tgtIncl i a hia
  cellPushout : ∀ (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1),
    PushoutIn G (tgtIncl i j hij) (srcIncl i k hik)

/-- The canonical pasting comparison map `nu(C_j) ∪^{nu(C_i)} nu(C_k) -> nu(C_j ∪^{C_i} C_k)`. -/
def pastingMap {n : Nat} (S : GlobularCellSystem.{u} n)
    (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1) :
    PShMor S.Upsilon :=
  { dom := pshPushout (S.nu.map (S.tgtIncl i j hij)) (S.nu.map (S.srcIncl i k hik))
    cod := S.nu.obj (S.cellPushout i j k hij hik).apex
    hom := pushoutComparison S.nu (S.cellPushout i j k hij hik) }

/-- The equal-dimension pasting family `B_n` from Barwick–Schommer-Pries Notation 6.5:
    only `j = k` (`0 <= i < m <= n`). -/
def EqualDimPasting {n : Nat} (S : GlobularCellSystem.{u} n) : PShMor S.Upsilon → Prop :=
  fun f => ∃ (i m : Fin (n + 1)) (him : i.1 < m.1), f = pastingMap S i m m him him

/-- The enlarged general pasting family `B_n^gen` for all `0 <= i < j, k <= n`. -/
def GeneralPasting {n : Nat} (S : GlobularCellSystem.{u} n) : PShMor S.Upsilon → Prop :=
  fun f => ∃ (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1),
    f = pastingMap S i j k hij hik

/-! ### 3. Locally Posetal Strict 2-Categories (`Gaunt_2`) -/

/-- A locally posetal strict 2-category (every hom-category is a poset, hence gaunt). -/
structure PosetCat where
  Obj : Type
  Hom : Obj → Obj → Type
  id1 : (x : Obj) → Hom x x
  comp1 : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  id1_comp1 : ∀ {x y : Obj} (f : Hom x y), comp1 (id1 x) f = f
  comp1_id1 : ∀ {x y : Obj} (f : Hom x y), comp1 f (id1 y) = f
  comp1_assoc : ∀ {w x y z : Obj} (f : Hom w x) (g : Hom x y) (h : Hom y z),
    comp1 (comp1 f g) h = comp1 f (comp1 g h)
  le2 : {x y : Obj} → Hom x y → Hom x y → Prop
  le2_refl : ∀ {x y : Obj} (f : Hom x y), le2 f f
  le2_trans : ∀ {x y : Obj} {f g h : Hom x y}, le2 f g → le2 g h → le2 f h
  le2_antisymm : ∀ {x y : Obj} {f g : Hom x y}, le2 f g → le2 g f → f = g
  comp1_mono : ∀ {x y z : Obj} {f f' : Hom x y} {g g' : Hom y z},
    le2 f f' → le2 g g' → le2 (comp1 f g) (comp1 f' g')

structure PosetFunctor (A B : PosetCat) where
  obj : A.Obj → B.Obj
  map1 : {x y : A.Obj} → A.Hom x y → B.Hom (obj x) (obj y)
  map1_id : ∀ x : A.Obj, map1 (A.id1 x) = B.id1 (obj x)
  map1_comp : ∀ {x y z : A.Obj} (f : A.Hom x y) (g : A.Hom y z),
    map1 (A.comp1 f g) = B.comp1 (map1 f) (map1 g)
  map2 : ∀ {x y : A.Obj} {f g : A.Hom x y}, A.le2 f g → B.le2 (map1 f) (map1 g)

def posetCatCat : Cat.{1} where
  Obj := PosetCat
  Hom := PosetFunctor
  id A :=
    { obj := fun x => x
      map1 := fun f => f
      map1_id := fun _ => rfl
      map1_comp := fun _ _ => rfl
      map2 := fun h => h }
  comp F G :=
    { obj := fun x => G.obj (F.obj x)
      map1 := fun f => G.map1 (F.map1 f)
      map1_id := fun x => by rw [F.map1_id, G.map1_id]
      map1_comp := fun f g => by rw [F.map1_comp, G.map1_comp]
      map2 := fun h => G.map2 (F.map2 h) }
  id_comp _ := rfl
  comp_id _ := rfl
  comp_assoc _ _ _ := rfl

/-! ### 4. Main Theorem (`mo-507760`) -/

theorem main :
    -- (1) For every `n`-dimensional globular cell system and every `S_00` containing the
    --     equal-dimension pasting family `B_n`, EVERY general pasting map `phi_{i,j,k}`
    --     (`0 <= i < j, k <= n`) is already an `S_00`-local equivalence (no enlargement needed).
    (∀ (n : Nat) (S : GlobularCellSystem.{u} n) (S00 : PShMor S.Upsilon → Prop),
      (∀ f, EqualDimPasting S f → S00 f) →
      ∀ (i j k : Fin (n + 1)) (hij : i.1 < j.1) (hik : i.1 < k.1),
        IsLocalEquiv S00 (pastingMap S i j k hij hik).hom) ∧
    -- (2) Enlarging `B_n` to `B_n^gen` does not change the class of local presheaves
    --     (hence produces the exact same localization `S_00^{-1} PSh(Upsilon_n)`).
    (∀ (n : Nat) (S : GlobularCellSystem.{u} n) (A : PShMor S.Upsilon → Prop)
        (F : Presheaf S.Upsilon),
      IsLocal (fun f => A f ∨ EqualDimPasting S f) F ↔
      IsLocal (fun f => A f ∨ GeneralPasting S f) F) ∧
    -- (3) Non-trivial gaunt 2-category (`PosetCat`) realization for `n = 2`:
    --     there exists a `GlobularCellSystem 2` with ambient category `posetCatCat`
    --     such that `phi_{0,1,2} : nu(C_1) ∪^{nu(C_0)} nu(C_2) -> nu(C_1 ∪^{C_0} C_2)` is
    --     strictly NOT surjective on `C_1`-points (hence NOT a presheaf isomorphism),
    --     yet IS an `S_00`-local equivalence for every `S_00` containing `B_2`.
    (∃ (S : GlobularCellSystem.{1} 2) (c1 : S.Upsilon.Obj),
      S.G = posetCatCat ∧
      ¬ IsSurjAt
          (pastingMap S ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
            Nat.zero_lt_one Nat.zero_lt_two).hom c1 ∧
      ∀ (S00 : PShMor S.Upsilon → Prop),
        (∀ f, EqualDimPasting S f → S00 f) →
        IsLocalEquiv S00
          (pastingMap S ⟨0, Nat.zero_lt_succ 2⟩ ⟨1, by decide⟩ ⟨2, by decide⟩
            Nat.zero_lt_one Nat.zero_lt_two).hom) := by
  sorry

end OMA.S_mo_507760
