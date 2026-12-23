import Mathlib.Init

/-!
# Is there a schema category for hyperstructures? (MathOverflow 244470)

We formalize a complete categorical answer to MathOverflow 244470, showing that the small
category `FinPosCat` of finite posets and order-preserving maps serves as a universal geometric
schema category unifying classical higher-categorical shape categories and finite Baas
hyperstructures, with downward-closed sub-poset gluing realizing categorical pushouts:

1. **Embeddings of Classical Geometric Shape Categories into `FinPosCat`**:
   - The simplex category `SimplexCat` ($\Delta$) embeds fully and faithfully into `FinPosCat`.
   - The globe category `GlobeCat` ($\mathbb{G}$, with globular identities) embeds faithfully
     into `FinPosCat` via $(2n+1)$-element globular face posets.
   - The cube category `CubeCat` ($\square$) embeds fully and faithfully into `FinPosCat` via
     Boolean cubes $[1]^n$.
   - The rooted tree poset category `TreeCat` ($\Omega_{\mathrm{pos}}$) embeds fully and
     faithfully into `FinPosCat`.

2. **Gluing Along Downward-Closed Sub-Posets (Universal Pushouts in `FinPosCat`)**:
   - Given any two finite posets `P, Q` and downward-closed order-reflecting embeddings
     `i : DownClosedEmb A P` and `j : DownClosedEmb A Q`, there exists a glued finite poset
     `R` with downward-closed legs `P ↪ R` and `Q ↪ R` forming a categorical pushout in
     `FinPosCat` that separates `P \ A` from `Q \ A`.
   - Conversely, dropping order-reflection/downward-closure breaks faithful gluing: there exist
     injective monotone maps `i : A → P` and `j : A → Q` such that every cocone `(Z, u, v)`
     in `FinPosCat` collapses distinct elements of `P`.

3. **Finite Baas Hyperstructures and the Yoneda Embedding on `FinPosCat`**:
   - Every finite stratified `BaasHyperstructure` (cells with integer levels and strictly
     level-increasing bond incidence) canonically induces a finite incidence poset
     `incidencePoset H : FinPos` via finite reflexive-transitive closure.
   - Presheaves on `FinPosCat` (`FinPosPresheaf`, modeling hyperstructural cell complexes)
     satisfy the Yoneda lemma, so `FinPosCat` embeds fully and faithfully into presheaves.

4. **Strict Generality over $\Delta$, $\mathbb{G}$, and $\square$**:
   - The 4-element 3-ary Baas bond poset `baasTriadPoset` ($\{a, b, c < t\}$) arises as the
     incidence poset of a 2-level `BaasHyperstructure`, yet is not isomorphic in `FinPosCat`
     to any simplex `deltaToFinPos.obj n`, any globe `globeToFinPos.obj n`, or any cube
     `cubeToFinPos.obj n`.
-/

namespace OMA.S_mo_244470

/-! ## Section 1: Small Categories, Functors, Faithfulness, Fullness, and Pushouts -/

/-- A small 1-category (objects and morphisms in `Type 0`). -/
structure SmallCat where
  Obj : Type 0
  Hom : Obj → Obj → Type 0
  id : (X : Obj) → Hom X X
  comp : {X Y Z : Obj} → Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp (comp h g) f = comp h (comp g f)

/-- A functor between small categories. -/
structure Functor (C D : SmallCat) where
  obj : C.Obj → D.Obj
  map : {X Y : C.Obj} → C.Hom X Y → D.Hom (obj X) (obj Y)
  map_id : ∀ X : C.Obj, map (C.id X) = D.id (obj X)
  map_comp : ∀ {X Y Z : C.Obj} (g : C.Hom Y Z) (f : C.Hom X Y),
    map (C.comp g f) = D.comp (map g) (map f)

/-- A functor is faithful if it is injective on every hom-set. -/
def IsFaithful {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (f g : C.Hom X Y), F.map f = F.map g → f = g

/-- A functor is full if it is surjective on every hom-set. -/
def IsFull {C D : SmallCat} (F : Functor C D) : Prop :=
  ∀ {X Y : C.Obj} (h : D.Hom (F.obj X) (F.obj Y)), ∃ f : C.Hom X Y, F.map f = h

/-- Two objects in a small category are isomorphic. -/
def IsIsoObj {C : SmallCat} (X Y : C.Obj) : Prop :=
  ∃ (f : C.Hom X Y) (g : C.Hom Y X), C.comp g f = C.id X ∧ C.comp f g = C.id Y

/-- Universal property of a categorical pushout of `i : A → P` and `j : A → Q` in `C`. -/
def IsPushout {C : SmallCat} {A P Q R : C.Obj}
    (i : C.Hom A P) (j : C.Hom A Q) (inl : C.Hom P R) (inr : C.Hom Q R) : Prop :=
  C.comp inl i = C.comp inr j ∧
  ∀ (Z : C.Obj) (u : C.Hom P Z) (v : C.Hom Q Z),
    C.comp u i = C.comp v j →
    ∃ (w : C.Hom R Z),
      C.comp w inl = u ∧ C.comp w inr = v ∧
      ∀ (w' : C.Hom R Z), C.comp w' inl = u → C.comp w' inr = v → w' = w

/-! ## Section 2: The Small Schema Category `FinPosCat` of Finite Posets -/

/-- A concrete finite poset on `Fin card` with decidable Boolean partial order `le`. -/
structure FinPos where
  card : Nat
  le : Fin card → Fin card → Bool
  le_refl : ∀ x : Fin card, le x x = true
  le_antisymm : ∀ x y : Fin card, le x y = true → le y x = true → x = y
  le_trans : ∀ x y z : Fin card, le x y = true → le y z = true → le x z = true

/-- An order-preserving map between finite posets. -/
structure PosetHom (P Q : FinPos) where
  toFun : Fin P.card → Fin Q.card
  monotone : ∀ x y : Fin P.card, P.le x y = true → Q.le (toFun x) (toFun y) = true

/-- The small category `FinPosCat` of finite posets and order-preserving maps. -/
def FinPosCat : SmallCat where
  Obj := FinPos
  Hom := PosetHom
  id := fun _ => ⟨fun x => x, fun _ _ h => h⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x), fun x y h => g.monotone _ _ (f.monotone x y h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- A downward-closed order-reflecting embedding `A ↪ P` of finite posets (a sieve inclusion). -/
structure DownClosedEmb (A P : FinPos) where
  toHom : PosetHom A P
  injective : ∀ a₁ a₂ : Fin A.card, toHom.toFun a₁ = toHom.toFun a₂ → a₁ = a₂
  reflects : ∀ a₁ a₂ : Fin A.card, P.le (toHom.toFun a₁) (toHom.toFun a₂) = true →
    A.le a₁ a₂ = true
  downClosed : ∀ (a : Fin A.card) (x : Fin P.card), P.le x (toHom.toFun a) = true →
    ∃ a' : Fin A.card, toHom.toFun a' = x

/-! ## Section 3: Classical Geometric Shape Categories ($\Delta$, $\mathbb{G}$, $\square$, $\Omega_{\mathrm{pos}}$) -/

/-- The finite linear order `[n] = {0 ≤ 1 ≤ ... ≤ n}` as a `FinPos`. -/
def simplexPoset (n : Nat) : FinPos where
  card := n + 1
  le := fun x y => decide (x.val ≤ y.val)
  le_refl := fun x => decide_eq_true (Nat.le_refl x.val)
  le_antisymm := fun _ _ h1 h2 =>
    Fin.ext (Nat.le_antisymm (of_decide_eq_true h1) (of_decide_eq_true h2))
  le_trans := fun _ _ _ h1 h2 =>
    decide_eq_true (Nat.le_trans (of_decide_eq_true h1) (of_decide_eq_true h2))

/-- The simplex category $\Delta$: objects `n : Nat` (`[n]`), morphisms monotone maps. -/
def SimplexCat : SmallCat where
  Obj := Nat
  Hom := fun m n => PosetHom (simplexPoset m) (simplexPoset n)
  id := fun _ => ⟨fun x => x, fun _ _ h => h⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x), fun x y h => g.monotone _ _ (f.monotone x y h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The canonical embedding `Δ ↪ FinPosCat`. -/
def deltaToFinPos : Functor SimplexCat FinPosCat where
  obj := simplexPoset
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- Morphisms in the globe category $\mathbb{G}$: either identity (`m = n`) or a source/target
    face map (`m < n` with hemisphere `Bool`: `false` = source, `true` = target). -/
inductive GlobeHom : Nat → Nat → Type 0
  | id (n : Nat) : GlobeHom n n
  | face {m n : Nat} (h : m < n) (side : Bool) : GlobeHom m n

/-- Composition in $\mathbb{G}$, encoding the covariant globular identities
    `σ₁ ∘ σ₀ = τ₁ ∘ σ₀` and `σ₁ ∘ τ₀ = τ₁ ∘ τ₀` (the inner hemisphere determines the composite). -/
def globeComp : {k m n : Nat} → GlobeHom m n → GlobeHom k m → GlobeHom k n
  | _, _, _, GlobeHom.id _, f => f
  | _, _, _, GlobeHom.face h s, GlobeHom.id _ => GlobeHom.face h s
  | _, _, _, GlobeHom.face h2 _, GlobeHom.face h1 s1 => GlobeHom.face (Nat.lt_trans h1 h2) s1

/-- The globe category $\mathbb{G}$. -/
def GlobeCat : SmallCat where
  Obj := Nat
  Hom := GlobeHom
  id := GlobeHom.id
  comp := globeComp
  id_comp := fun {m n} f => by cases f <;> rfl
  comp_id := fun {m n} f => by cases f <;> rfl
  assoc := fun {k l m n} h g f => by cases h <;> cases g <;> cases f <;> rfl

/-- The $(2n+1)$-element globular face poset $G_n$: elements `0, ..., 2n` where `2k` and `2k+1`
    (for `k < n`) are the source and target `k`-cells, and `2n` is the unique top `n`-cell.
    Strictly ordered by dimension `x.val / 2 < y.val / 2` (or equality `x = y`). -/
def globePoset (n : Nat) : FinPos where
  card := 2 * n + 1
  le := fun x y => decide (x.val = y.val ∨ x.val / 2 < y.val / 2)
  le_refl := fun _ => decide_eq_true (Or.inl rfl)
  le_antisymm := fun x y h1 h2 => by
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    cases h1' with
    | inl he => exact Fin.ext he
    | inr hlt1 =>
      cases h2' with
      | inl he => exact Fin.ext he.symm
      | inr hlt2 => exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt1 hlt2))
  le_trans := fun x y z h1 h2 => by
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    apply decide_eq_true
    cases h1' with
    | inl hxy => rw [hxy]; exact h2'
    | inr hxy =>
      cases h2' with
      | inl hyz => rw [← hyz]; exact Or.inr hxy
      | inr hyz => exact Or.inr (Nat.lt_trans hxy hyz)

/-- Action of a globular morphism `GlobeHom m n` on globular face posets:
    for `m < n`, `side = false` embeds the top cell `2m` to `2m` (source `m`-cell),
    and `side = true` embeds `2m` to `2m + 1` (target `m`-cell), fixing all lower cells `k < 2m`. -/
def globeMapFin {m n : Nat} (f : GlobeHom m n) : PosetHom (globePoset m) (globePoset n) :=
  match f with
  | GlobeHom.id _ => ⟨fun x => x, fun _ _ h => h⟩
  | GlobeHom.face (m := m) (n := n) h side =>
    { toFun := fun x =>
        if hx : x.val < 2 * m then
          ⟨x.val, by dsimp [globePoset]; omega⟩
        else
          ⟨2 * m + (if side then 1 else 0), by dsimp [globePoset]; cases side <;> dsimp <;> omega⟩
      monotone := fun x y hxy => by
        have hxy' := of_decide_eq_true hxy
        have hxlt : x.val < 2 * m + 1 := x.isLt
        have hylt : y.val < 2 * m + 1 := y.isLt
        apply decide_eq_true
        by_cases hx : x.val < 2 * m <;> by_cases hy : y.val < 2 * m
        · simp only [hx, hy, dite_true]; exact hxy'
        · simp only [hx, hy, dite_true, dite_false]
          right
          cases side <;> dsimp <;> omega
        · cases hxy' with
          | inl he => omega
          | inr hlt => omega
        · simp only [hx, hy, dite_false]
          left; trivial }

/-- The faithful embedding `G ↪ FinPosCat`. -/
def globeToFinPos : Functor GlobeCat FinPosCat where
  obj := globePoset
  map := globeMapFin
  map_id := fun _ => rfl
  map_comp := fun g f => by
    have haux : ∀ {k m n : Nat} (g : GlobeHom m n) (f : GlobeHom k m),
        globeMapFin (globeComp g f) = FinPosCat.comp (globeMapFin g) (globeMapFin f) := by
      intro k m n g f
      cases g with
      | id => rfl
      | face h2 s2 =>
        cases f with
        | id => rfl
        | face h1 s1 =>
          have hfun : ∀ {P Q : FinPos} {u v : PosetHom P Q}, u.toFun = v.toFun → u = v := by
            intro P Q u v h; cases u; cases v; cases h; rfl
          apply hfun
          funext x
          apply Fin.ext
          dsimp [globeComp, globeMapFin, FinPosCat]
          by_cases hx : x.val < 2 * k
          · have hx2 : x.val < 2 * m := by omega
            simp only [hx, hx2, dite_true]
          · have hlt2 : 2 * k + (if s1 then 1 else 0) < 2 * m := by
              cases s1 <;> dsimp <;> omega
            simp only [hx, hlt2, dite_false, dite_true]
    exact haux g f

/-- Bitwise partial order on `Fin (2 ^ n)`: `x ≤ y` iff every bit of `x` is `≤` the bit of `y`,
    realizing the Boolean `n`-cube `[1]^n`. -/
def bitLe : Nat → Nat → Nat → Bool
  | 0, _, _ => true
  | k + 1, a, b => (if a % 2 = 1 && b % 2 = 0 then false else true) && bitLe k (a / 2) (b / 2)

/-- The `n`-cube poset `[1]^n` on `Fin (2 ^ n)`. -/
def cubePoset (n : Nat) : FinPos where
  card := 2 ^ n
  le := fun x y => bitLe n x.val y.val
  le_refl := fun x => by
    have h : ∀ k a, bitLe k a a = true := by
      intro k; induction k with
      | zero => intro _; rfl
      | succ k ih =>
        intro a; dsimp [bitLe]
        have hbit : (if a % 2 = 1 && a % 2 = 0 then false else true) = true := by
          have : a % 2 = 0 ∨ a % 2 = 1 := by omega
          cases this with | inl h0 => simp [h0] | inr h1 => simp [h1]
        rw [hbit, ih (a / 2)]; rfl
    exact h n x.val
  le_antisymm := fun x y h1 h2 => by
    have h : ∀ k a b, a < 2 ^ k → b < 2 ^ k → bitLe k a b = true → bitLe k b a = true → a = b := by
      intro k; induction k with
      | zero => intro a b ha hb _ _; omega
      | succ k ih =>
        intro a b ha hb hab hba
        dsimp [bitLe] at hab hba
        have ha' : a / 2 < 2 ^ k := by omega
        have hb' : b / 2 < 2 ^ k := by omega
        have h1' : (if a % 2 = 1 && b % 2 = 0 then false else true) = true ∧
            bitLe k (a / 2) (b / 2) = true := Bool.and_eq_true_iff.mp hab
        have h2' : (if b % 2 = 1 && a % 2 = 0 then false else true) = true ∧
            bitLe k (b / 2) (a / 2) = true := Bool.and_eq_true_iff.mp hba
        have hdiv : a / 2 = b / 2 := ih (a / 2) (b / 2) ha' hb' h1'.2 h2'.2
        have hmod : a % 2 = b % 2 := by
          have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
          cases ha2 with
          | inl ha0 =>
            cases hb2 with
            | inl hb0 => omega
            | inr hb1 =>
              have := h2'.1; simp [ha0, hb1] at this
          | inr ha1 =>
            cases hb2 with
            | inl hb0 =>
              have := h1'.1; simp [ha1, hb0] at this
            | inr hb1 => omega
        omega
    exact Fin.ext (h n x.val y.val x.isLt y.isLt h1 h2)
  le_trans := fun x y z h1 h2 => by
    have h : ∀ k a b c, bitLe k a b = true → bitLe k b c = true → bitLe k a c = true := by
      intro k; induction k with
      | zero => intro _ _ _ _ _; rfl
      | succ k ih =>
        intro a b c hab hbc
        dsimp [bitLe] at hab hbc ⊢
        have h1' := Bool.and_eq_true_iff.mp hab
        have h2' := Bool.and_eq_true_iff.mp hbc
        rw [ih (a / 2) (b / 2) (c / 2) h1'.2 h2'.2]
        have ha2 : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb2 : b % 2 = 0 ∨ b % 2 = 1 := by omega
        have hc2 : c % 2 = 0 ∨ c % 2 = 1 := by omega
        cases ha2 with
        | inl ha0 => simp [ha0]
        | inr ha1 =>
          cases hc2 with
          | inr hc1 => simp [ha1, hc1]
          | inl hc0 =>
            cases hb2 with
            | inl hb0 => have := h1'.1; simp [ha1, hb0] at this
            | inr hb1 => have := h2'.1; simp [hb1, hc0] at this
    exact h n x.val y.val z.val h1 h2

/-- The cube category $\square$: objects `n : Nat`, morphisms order-preserving maps `[1]^m → [1]^n`. -/
def CubeCat : SmallCat where
  Obj := Nat
  Hom := fun m n => PosetHom (cubePoset m) (cubePoset n)
  id := fun _ => ⟨fun x => x, fun _ _ h => h⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x), fun x y h => g.monotone _ _ (f.monotone x y h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The canonical embedding `□ ↪ FinPosCat`. -/
def cubeToFinPos : Functor CubeCat FinPosCat where
  obj := cubePoset
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-- A finite rooted tree poset: a finite poset with a unique root minimum element where
    every pair of ancestors of any node is comparable. -/
structure RootedTreePoset where
  toPoset : FinPos
  root : Fin toPoset.card
  root_min : ∀ x : Fin toPoset.card, toPoset.le root x = true
  ancestors_linear : ∀ x y z : Fin toPoset.card,
    toPoset.le x z = true → toPoset.le y z = true →
    toPoset.le x y = true ∨ toPoset.le y x = true

/-- The category `TreeCat` ($\Omega_{\mathrm{pos}}$) of finite rooted tree posets and
    order-preserving maps. -/
def TreeCat : SmallCat where
  Obj := RootedTreePoset
  Hom := fun T₁ T₂ => PosetHom T₁.toPoset T₂.toPoset
  id := fun _ => ⟨fun x => x, fun _ _ h => h⟩
  comp := fun g f =>
    ⟨fun x => g.toFun (f.toFun x), fun x y h => g.monotone _ _ (f.monotone x y h)⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl

/-- The canonical embedding `TreeCat ↪ FinPosCat`. -/
def treeToFinPos : Functor TreeCat FinPosCat where
  obj := RootedTreePoset.toPoset
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

/-! ## Section 4: Finite Baas Hyperstructures and Incidence Posets -/

/-- A finite stratified Baas hyperstructure: `card` cells/bonds partitioned into levels
    `level : Fin card → Nat`, with a bond-incidence relation `inc x y = true` (cell `x` is
    bound into higher-level bond `y`) that strictly increases level. -/
structure BaasHyperstructure where
  card : Nat
  level : Fin card → Nat
  inc : Fin card → Fin card → Bool
  inc_level : ∀ x y : Fin card, inc x y = true → level x < level y

/-- Finite `k`-step reachability along a Boolean relation `r` on `Fin n`. -/
def reachStep {n : Nat} (r : Fin n → Fin n → Bool) : Nat → Fin n → Fin n → Bool
  | 0, x, y => decide (x = y)
  | k + 1, x, y =>
    reachStep r k x y ||
      (List.finRange n).any (fun z => reachStep r k x z && r z y)

/-- Maximum level occurring in a `BaasHyperstructure`. -/
def maxLevel (H : BaasHyperstructure) : Nat :=
  (List.finRange H.card).foldl (fun acc x => Nat.max acc (H.level x)) 0

/-- The canonical finite incidence poset induced by a `BaasHyperstructure`:
    `x ≤ y` iff there is a directed chain of bond incidences from `x` to `y`
    (reflexive-transitive closure computed in `maxLevel H` steps). -/
def incidencePoset (H : BaasHyperstructure) : FinPos where
  card := H.card
  le := reachStep H.inc (maxLevel H)
  le_refl := fun x => by
    have h : ∀ k, reachStep H.inc k x x = true := by
      intro k; induction k with
      | zero => exact decide_eq_true rfl
      | succ k ih => dsimp [reachStep]; rw [ih]; rfl
    exact h (maxLevel H)
  le_antisymm := fun x y h1 h2 => by
    have hlev : ∀ k a b, reachStep H.inc k a b = true → a = b ∨ H.level a < H.level b := by
      intro k; induction k with
      | zero => intro a b h; exact Or.inl (of_decide_eq_true h)
      | succ k ih =>
        intro a b h
        dsimp [reachStep] at h
        cases Bool.or_eq_true_iff.mp h with
        | inl hk => exact ih a b hk
        | inr hany =>
          obtain ⟨z, _, hz⟩ := List.any_eq_true.mp hany
          have hz' := Bool.and_eq_true_iff.mp hz
          have hzb : H.level z < H.level b := H.inc_level z b hz'.2
          cases ih a z hz'.1 with
          | inl haz => rw [haz]; exact Or.inr hzb
          | inr haz => exact Or.inr (Nat.lt_trans haz hzb)
    cases hlev (maxLevel H) x y h1 with
    | inl hxy => exact hxy
    | inr hlt1 =>
      cases hlev (maxLevel H) y x h2 with
      | inl hyx => exact hyx.symm
      | inr hlt2 => exact False.elim (Nat.lt_irrefl _ (Nat.lt_trans hlt1 hlt2))
  le_trans := fun x y z h1 h2 => by
    have hmono : ∀ {k₁ k₂ a b}, k₁ ≤ k₂ →
        reachStep H.inc k₁ a b = true → reachStep H.inc k₂ a b = true := by
      intro k₁ k₂ a b hle
      induction hle with
      | refl => exact fun h => h
      | step _ ih =>
        intro h
        dsimp [reachStep]
        rw [ih h]; rfl
    have hadd : ∀ {k₁ k₂ a b c},
        reachStep H.inc k₁ a b = true → reachStep H.inc k₂ b c = true →
        reachStep H.inc (k₁ + k₂) a c = true := by
      intro k₁ k₂
      induction k₂ with
      | zero =>
        intro a b c hab hbc
        have hEq : b = c := of_decide_eq_true hbc
        rw [← hEq]; exact hab
      | succ k₂ ih =>
        intro a b c hab hbc
        dsimp [reachStep] at hbc
        cases Bool.or_eq_true_iff.mp hbc with
        | inl hk => exact hmono (Nat.le_succ _) (ih hab hk)
        | inr hany =>
          obtain ⟨w, hwmem, hw⟩ := List.any_eq_true.mp hany
          have hw' := Bool.and_eq_true_iff.mp hw
          have haw : reachStep H.inc (k₁ + k₂) a w = true := ih hab hw'.1
          dsimp [reachStep]
          apply Bool.or_eq_true_iff.mpr
          right
          exact List.any_eq_true.mpr ⟨w, hwmem, Bool.and_eq_true_iff.mpr ⟨haw, hw'.2⟩⟩
    have hlev : ∀ k a b, reachStep H.inc k a b = true → a = b ∨ H.level a < H.level b := by
      intro k; induction k with
      | zero => intro a b h; exact Or.inl (of_decide_eq_true h)
      | succ k ih =>
        intro a b h
        dsimp [reachStep] at h
        cases Bool.or_eq_true_iff.mp h with
        | inl hk => exact ih a b hk
        | inr hany =>
          obtain ⟨w, _, hw⟩ := List.any_eq_true.mp hany
          have hw' := Bool.and_eq_true_iff.mp hw
          have hwb : H.level w < H.level b := H.inc_level w b hw'.2
          cases ih a w hw'.1 with
          | inl haw => rw [haw]; exact Or.inr hwb
          | inr haw => exact Or.inr (Nat.lt_trans haw hwb)
    have hbound : ∀ k a b, reachStep H.inc k a b = true →
        reachStep H.inc (H.level b - H.level a) a b = true := by
      intro k; induction k with
      | zero =>
        intro a b h
        have hab : a = b := of_decide_eq_true h
        rw [hab, Nat.sub_self]; exact decide_eq_true rfl
      | succ k ih =>
        intro a b h
        dsimp [reachStep] at h
        cases Bool.or_eq_true_iff.mp h with
        | inl hk => exact ih a b hk
        | inr hany =>
          obtain ⟨w, hwmem, hw⟩ := List.any_eq_true.mp hany
          have hw' := Bool.and_eq_true_iff.mp hw
          have haw : reachStep H.inc (H.level w - H.level a) a w = true := ih a w hw'.1
          have hwb : H.level w < H.level b := H.inc_level w b hw'.2
          have hle_aw : H.level a ≤ H.level w := by
            cases hlev k a w hw'.1 with
            | inl hEq => rw [hEq]; exact Nat.le_refl _
            | inr hlt => exact Nat.le_of_lt hlt
          have hstep : reachStep H.inc ((H.level w - H.level a) + 1) a b = true := by
            dsimp [reachStep]
            apply Bool.or_eq_true_iff.mpr
            right
            exact List.any_eq_true.mpr ⟨w, hwmem, Bool.and_eq_true_iff.mpr ⟨haw, hw'.2⟩⟩
          exact hmono (by omega) hstep
    have hmax : ∀ (l : List (Fin H.card)) (init : Nat) (w : Fin H.card),
        w ∈ l → H.level w ≤ l.foldl (fun acc u => Nat.max acc (H.level u)) init := by
      intro l; induction l with
      | nil => intro _ _ hw; cases hw
      | cons hd tl ih =>
        intro init w hw
        have hfold_ge : ∀ (xs : List (Fin H.card)) (a : Nat),
            a ≤ xs.foldl (fun acc u => Nat.max acc (H.level u)) a := by
          intro xs; induction xs with
          | nil => intro a; exact Nat.le_refl a
          | cons y ys ihy =>
            intro a
            exact Nat.le_trans (Nat.le_max_left a (H.level y)) (ihy (Nat.max a (H.level y)))
        cases hw with
        | head =>
          exact Nat.le_trans (Nat.le_max_right init _) (hfold_ge tl _)
        | tail _ hmem =>
          exact ih (Nat.max init (H.level hd)) w hmem
    have hxz : reachStep H.inc (maxLevel H + maxLevel H) x z = true := hadd h1 h2
    have hxz_bd : reachStep H.inc (H.level z - H.level x) x z = true := hbound _ x z hxz
    have hz_le : H.level z ≤ maxLevel H := hmax (List.finRange H.card) 0 z (List.mem_finRange z)
    exact hmono (Nat.le_trans (Nat.sub_le _ _) hz_le) hxz_bd

/-! ## Section 5: Presheaves on `FinPosCat` and the Yoneda Embedding -/

/-- A presheaf `FinPosCat^op → Set` (a hyperstructural cell complex over `FinPosCat`). -/
structure FinPosPresheaf where
  obj : FinPos → Type 0
  map : {P Q : FinPos} → PosetHom P Q → obj Q → obj P
  map_id : ∀ (P : FinPos) (x : obj P), map (FinPosCat.id P) x = x
  map_comp : ∀ {P Q R : FinPos} (g : PosetHom Q R) (f : PosetHom P Q) (z : obj R),
    map (FinPosCat.comp g f) z = map f (map g z)

/-- A natural transformation of presheaves on `FinPosCat`. -/
structure FinPosPShHom (F G : FinPosPresheaf) where
  app : (P : FinPos) → F.obj P → G.obj P
  nat : ∀ {P Q : FinPos} (f : PosetHom P Q) (y : F.obj Q),
    app P (F.map f y) = G.map f (app Q y)

/-- The representable presheaf `yonedaFinPos P = Hom(-, P)` on `FinPosCat`. -/
def yonedaFinPos (P : FinPos) : FinPosPresheaf where
  obj := fun Q => PosetHom Q P
  map := fun f g => FinPosCat.comp g f
  map_id := fun _ _ => rfl
  map_comp := fun _ _ _ => rfl

/-- The 4-element 3-ary Baas bond poset `{a, b, c < t}`: three pairwise incomparable base
    elements `0, 1, 2` bound into a single top bond `3`. -/
def baasTriadPoset : FinPos where
  card := 4
  le := fun x y => decide (x.val = y.val ∨ y.val = 3)
  le_refl := fun _ => decide_eq_true (Or.inl rfl)
  le_antisymm := fun x y h1 h2 => by
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    cases h1' with
    | inl h => exact Fin.ext h
    | inr hy =>
      cases h2' with
      | inl h => exact Fin.ext h.symm
      | inr hx => exact Fin.ext (hx.trans hy.symm)
  le_trans := fun x y z h1 h2 => by
    have h1' := of_decide_eq_true h1
    have h2' := of_decide_eq_true h2
    apply decide_eq_true
    cases h2' with
    | inr hz => exact Or.inr hz
    | inl hyz => rw [← hyz]; exact h1'

/-! ## Section 6: Main Theorem -/

/-- **Main Theorem (MathOverflow 244470 — Schema Category for Baas Hyperstructures)**:
    1. `FinPosCat` embeds all classical shape categories: `SimplexCat` ($\Delta$), `CubeCat`
       ($\square$), and `TreeCat` ($\Omega_{\mathrm{pos}}$) embed fully and faithfully, and
       `GlobeCat` ($\mathbb{G}$) embeds faithfully.
    2. Gluing along downward-closed sub-posets (`DownClosedEmb`) always produces a categorical
       pushout in `FinPosCat` with downward-closed legs separating `P \ A` from `Q \ A`;
       conversely, dropping downward-closure / order-reflection allows injective monotone spans
       whose every cocone in `FinPosCat` collapses distinct elements.
    3. Every finite `BaasHyperstructure` canonically yields a finite `incidencePoset` in
       `FinPosCat`, and presheaves on `FinPosCat` satisfy the Yoneda lemma (full faithfulness
       of `yonedaFinPos`).
    4. `FinPosCat` strictly generalizes $\Delta$, $\mathbb{G}$, and $\square$: the 4-element
       3-ary Baas bond poset `baasTriadPoset` is realized as `incidencePoset H` for a finite
       `BaasHyperstructure`, yet is not isomorphic in `FinPosCat` to any simplex, globe, or cube. -/
theorem main :
    ((IsFull deltaToFinPos ∧ IsFaithful deltaToFinPos) ∧
      IsFaithful globeToFinPos ∧
      (IsFull cubeToFinPos ∧ IsFaithful cubeToFinPos) ∧
      (IsFull treeToFinPos ∧ IsFaithful treeToFinPos)) ∧
    ((∀ (A P Q : FinPos) (i : DownClosedEmb A P) (j : DownClosedEmb A Q),
        ∃ (R : FinPos) (inl : DownClosedEmb P R) (inr : DownClosedEmb Q R),
          IsPushout (C := FinPosCat) i.toHom j.toHom inl.toHom inr.toHom ∧
          ∀ (p : Fin P.card) (q : Fin Q.card),
            (∀ a : Fin A.card, i.toHom.toFun a ≠ p) →
            (∀ a : Fin A.card, j.toHom.toFun a ≠ q) →
            R.le (inl.toHom.toFun p) (inr.toHom.toFun q) = false ∧
            R.le (inr.toHom.toFun q) (inl.toHom.toFun p) = false) ∧
      (∃ (A P Q : FinPos) (i : PosetHom A P) (j : PosetHom A Q),
        (∀ a₁ a₂, i.toFun a₁ = i.toFun a₂ → a₁ = a₂) ∧
        (∀ a₁ a₂, j.toFun a₁ = j.toFun a₂ → a₁ = a₂) ∧
        ∀ (Z : FinPos) (u : PosetHom P Z) (v : PosetHom Q Z),
          FinPosCat.comp u i = FinPosCat.comp v j →
          ∃ p₁ p₂ : Fin P.card, p₁ ≠ p₂ ∧ u.toFun p₁ = u.toFun p₂)) ∧
    ((∀ (P : FinPos) (F : FinPosPresheaf),
        ∃ (toVal : FinPosPShHom (yonedaFinPos P) F → F.obj P)
          (ofVal : F.obj P → FinPosPShHom (yonedaFinPos P) F),
          (∀ α, ofVal (toVal α) = α) ∧ (∀ x, toVal (ofVal x) = x)) ∧
      (∃ H : BaasHyperstructure, IsIsoObj (C := FinPosCat) (incidencePoset H) baasTriadPoset)) ∧
    ((∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (deltaToFinPos.obj n)) ∧
      (∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (globeToFinPos.obj n)) ∧
      (∀ n : Nat, ¬ IsIsoObj (C := FinPosCat) baasTriadPoset (cubeToFinPos.obj n))) := by
  sorry

end OMA.S_mo_244470
