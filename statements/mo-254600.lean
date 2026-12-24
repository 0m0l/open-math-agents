import Mathlib.Logic.Equiv.Defs

/-!
# Formalization of MathOverflow 254600

Original question (mo-254600):
"The realization of the simplicial object A[A|X_bullet|B]

Let A be a category. Let Delta[n] be the representable presheaf Delta(-, [n]).
What is the colimit
  int^{n in Delta} Delta[n] x coprod_{X_0, ..., X_n} A(A, X_0) x A(X_0, X_1) x ... x A(X_n, B)
What if A is simplicial and each A(X, Y) is a simplicial set, and the operation above lives
in sSet? Are there explicit descriptions of this object?"

We formalize the complete answer in sSet with four conjuncts:
1. For any small category A and objects A0, B0, the two-sided bar simplicial set
   B(A, A0, B0) (whose n-simplices are chains A0 -> X_0 -> ... -> X_n -> B0 with
   simplicial structure `barMap` given by composition and identity insertion) is the
   universal coend `int^{n in Delta} Delta[n] x B_n` in `sSet`, and admits a strong
   deformation retraction onto `ConstSSet (A.Hom A0 B0)` with retraction `barTotalComp`.
2. For any simplicial category A (enriched in `sSet`) and objects A0, B0, the bisimplicial
   bar object B(A, A0, B0) (horizontal action `barMap` in `A.levelCat k`, vertical action
   `simpBarVMap`) has its universal coend `int^{n in Delta} Delta[n] x B_n` in `sSet`
   realized by the diagonal simplicial set `B.diag`, which admits a strong deformation
   retraction onto the hom simplicial set `A.Hom A0 B0` with retraction `barTotalComp`.
3. Non-degenerate ordinary-category witness (`BoolCat`): for the walking arrow category
   `false -> true`, the bar simplicial set `B` deformation retracts onto
   `ConstSSet (BoolCat.Hom false true)` yet is NOT strictly isomorphic to it (having two
   distinct 0-simplices factoring through `false` and `true`).
4. Non-degenerate simplicial-category witness (`ArrowSimpCat`): for the simplicial category
   with `Hom(false, true) = Delta[1]`, the diagonal bar coend deformation retracts onto
   `Delta[1]` (which is genuinely non-discrete, with a non-degenerate identity 1-simplex)
   and is NOT strictly isomorphic to `Delta[1]`.
-/

namespace OMA.S_mo_254600

universe u

-- ============================================================================
-- 1. Simplex Category Delta and Simplicial Sets sSet
-- ============================================================================

/-- Order-preserving maps `[m] -> [n]` in the simplex category Delta. -/
structure SimplexHom (m n : Nat) where
  toFun : Fin (m + 1) → Fin (n + 1)
  mono : ∀ {i j : Fin (m + 1)}, i ≤ j → toFun i ≤ toFun j

def SimplexHom.id (n : Nat) : SimplexHom n n where
  toFun := fun i => i
  mono := fun h => h

def SimplexHom.comp {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) : SimplexHom k n where
  toFun := fun i => g.toFun (f.toFun i)
  mono := fun h => g.mono (f.mono h)

def SimplexHom.const (m n : Nat) (x : Fin (n + 1)) : SimplexHom m n where
  toFun := fun _ => x
  mono := fun _ => Nat.le_refl _

/-- Simplicial sets (presheaves `Delta^op -> Type u`). -/
structure SSet where
  obj : Nat → Type u
  map : ∀ {m n : Nat}, SimplexHom m n → obj n → obj m
  map_id : ∀ {n : Nat} (x : obj n), map (SimplexHom.id n) x = x
  map_comp : ∀ {k m n : Nat} (g : SimplexHom m n) (f : SimplexHom k m) (x : obj n),
    map (SimplexHom.comp g f) x = map f (map g x)

/-- Morphisms of simplicial sets. -/
structure SSetHom (X Y : SSet.{u}) where
  app : ∀ n : Nat, X.obj n → Y.obj n
  nat : ∀ {m n : Nat} (θ : SimplexHom m n) (x : X.obj n),
    app m (X.map θ x) = Y.map θ (app n x)

def SSetHom.id (X : SSet.{u}) : SSetHom X X where
  app := fun _ x => x
  nat := fun _ _ => rfl

def SSetHom.comp {X Y Z : SSet.{u}} (g : SSetHom Y Z) (f : SSetHom X Y) : SSetHom X Z where
  app := fun n x => g.app n (f.app n x)
  nat := fun θ x => by rw [f.nat, g.nat]

/-- The representable standard n-simplex `Delta[n] = Delta(-, [n])`. -/
def StdSimplex (n : Nat) : SSet.{0} where
  obj := fun k => SimplexHom k n
  map := fun θ σ => SimplexHom.comp σ θ
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Universe-lifted standard n-simplex `Delta[n]` in `Type u`. -/
def StdSimplexU (n : Nat) : SSet.{u} where
  obj := fun k => ULift.{u} (SimplexHom k n)
  map := fun θ σ => ULift.up (SimplexHom.comp σ.down θ)
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Constant (discrete) simplicial set on a type `S`. -/
def ConstSSet (S : Type u) : SSet.{u} where
  obj := fun _ => S
  map := fun _ x => x
  map_id := fun _ => rfl
  map_comp := fun _ _ _ => rfl

/-- Binary product of simplicial sets. -/
def SSetProd (X Y : SSet.{u}) : SSet.{u} where
  obj := fun n => X.obj n × Y.obj n
  map := fun θ p => (X.map θ p.1, Y.map θ p.2)
  map_id := fun p => Prod.ext (X.map_id p.1) (Y.map_id p.2)
  map_comp := fun g f p => Prod.ext (X.map_comp g f p.1) (Y.map_comp g f p.2)

/-- Strict isomorphism of simplicial sets. -/
structure SSetIso (X Y : SSet.{u}) where
  hom : SSetHom X Y
  inv : SSetHom Y X
  hom_inv : ∀ n (y : Y.obj n), hom.app n (inv.app n y) = y
  inv_hom : ∀ n (x : X.obj n), inv.app n (hom.app n x) = x

/-- Simplicial homotopy `H : X x Delta[1] -> Y` from `f` (at vertex 0) to `g` (at vertex 1). -/
structure SimplicialHomotopy {X Y : SSet.{u}} (f g : SSetHom X Y) where
  H : SSetHom (SSetProd X (StdSimplexU.{u} 1)) Y
  at_zero : ∀ n (x : X.obj n),
    H.app n (x, ULift.up (SimplexHom.const n 1 ⟨0, by decide⟩)) = f.app n x
  at_one : ∀ n (x : X.obj n),
    H.app n (x, ULift.up (SimplexHom.const n 1 ⟨1, by decide⟩)) = g.app n x

/-- A strong deformation retraction of `X` onto `Y` in `sSet`. -/
structure SimplicialDeformationRetract (X Y : SSet.{u}) where
  retract : SSetHom X Y
  sectionMap : SSetHom Y X
  retract_section : ∀ n (y : Y.obj n), retract.app n (sectionMap.app n y) = y
  homotopy : SimplicialHomotopy (SSetHom.comp sectionMap retract) (SSetHom.id X)

-- ============================================================================
-- 2. Bisimplicial Sets and the Coend Universal Property in sSet
-- ============================================================================

/-- A bisimplicial set `X : Delta^op -> sSet` (horizontal index `n`, vertical index `k`). -/
structure BisimplicialSet where
  obj : Nat → Nat → Type u
  hmap : ∀ {m n k : Nat}, SimplexHom m n → obj n k → obj m k
  vmap : ∀ {n l k : Nat}, SimplexHom l k → obj n k → obj n l
  hmap_id : ∀ {n k : Nat} (x : obj n k), hmap (SimplexHom.id n) x = x
  hmap_comp : ∀ {j m n k : Nat} (g : SimplexHom m n) (f : SimplexHom j m) (x : obj n k),
    hmap (SimplexHom.comp g f) x = hmap f (hmap g x)
  vmap_id : ∀ {n k : Nat} (x : obj n k), vmap (SimplexHom.id k) x = x
  vmap_comp : ∀ {n j l k : Nat} (g : SimplexHom l k) (f : SimplexHom j l) (x : obj n k),
    vmap (SimplexHom.comp g f) x = vmap f (vmap g x)
  hv_comm : ∀ {m n l k : Nat} (θ : SimplexHom m n) (φ : SimplexHom l k) (x : obj n k),
    hmap θ (vmap φ x) = vmap φ (hmap θ x)

/-- The `n`-th simplicial set `X_{n, bullet}` of a bisimplicial set. -/
def BisimplicialSet.slice (X : BisimplicialSet.{u}) (n : Nat) : SSet.{u} where
  obj := fun k => X.obj n k
  map := fun φ x => X.vmap φ x
  map_id := fun x => X.vmap_id x
  map_comp := fun g f x => X.vmap_comp g f x

/-- The diagonal simplicial set `diag(X)_k = X_{k, k}`. -/
def BisimplicialSet.diag (X : BisimplicialSet.{u}) : SSet.{u} where
  obj := fun k => X.obj k k
  map := fun θ x => X.vmap θ (X.hmap θ x)
  map_id := fun x => by rw [X.hmap_id, X.vmap_id]
  map_comp := fun g f x => by
    rw [X.hmap_comp, X.vmap_comp, X.hv_comm]

/-- A cowedge from the bifunctor `(m, n) |-> Delta[m] x X_n` to `Z` in `sSet`. -/
structure CoendCowedge (X : BisimplicialSet.{u}) (Z : SSet.{u}) where
  leg : ∀ n : Nat, SSetHom (SSetProd (StdSimplexU.{u} n) (X.slice n)) Z
  dinat : ∀ {m n k : Nat} (θ : SimplexHom m n) (σ : SimplexHom k m) (x : X.obj n k),
    (leg n).app k (ULift.up (SimplexHom.comp θ σ), x) =
      (leg m).app k (ULift.up σ, X.hmap θ x)

/-- Universal property of a coend `C = int^{n in Delta} Delta[n] x X_n` in `sSet`. -/
structure IsCoend (X : BisimplicialSet.{u}) (C : SSet.{u}) where
  cowedge : CoendCowedge X C
  desc : ∀ {Z : SSet.{u}}, CoendCowedge X Z → SSetHom C Z
  desc_leg : ∀ {Z : SSet.{u}} (ω : CoendCowedge X Z) (n k : Nat)
    (σ : SimplexHom k n) (x : X.obj n k),
    (desc ω).app k ((cowedge.leg n).app k (ULift.up σ, x)) = (ω.leg n).app k (ULift.up σ, x)
  uniq : ∀ {Z : SSet.{u}} (ω : CoendCowedge X Z) (u : SSetHom C Z),
    (∀ (n k : Nat) (σ : SimplexHom k n) (x : X.obj n k),
      u.app k ((cowedge.leg n).app k (ULift.up σ, x)) = (ω.leg n).app k (ULift.up σ, x)) →
    ∀ k (c : C.obj k), u.app k c = (desc ω).app k c

/-- Embed a simplicial set `X` as a bisimplicial set constant in the vertical direction. -/
def discreteVertical (X : SSet.{u}) : BisimplicialSet.{u} where
  obj := fun n _ => X.obj n
  hmap := fun θ x => X.map θ x
  vmap := fun _ x => x
  hmap_id := fun x => X.map_id x
  hmap_comp := fun g f x => X.map_comp g f x
  vmap_id := fun _ => rfl
  vmap_comp := fun _ _ _ => rfl
  hv_comm := fun _ _ _ => rfl

-- ============================================================================
-- 3. Small Categories, Simplicial Categories, and Two-Sided Bar Objects
-- ============================================================================

/-- A small category `A`. -/
structure SmallCat where
  Obj : Type u
  Hom : Obj → Obj → Type u
  id : ∀ X : Obj, Hom X X
  comp : ∀ {X Y Z : Obj}, Hom Y Z → Hom X Y → Hom X Z
  id_comp : ∀ {X Y : Obj} (f : Hom X Y), comp (id Y) f = f
  comp_id : ∀ {X Y : Obj} (f : Hom X Y), comp f (id X) = f
  comp_assoc : ∀ {W X Y Z : Obj} (h : Hom Y Z) (g : Hom X Y) (f : Hom W X),
    comp h (comp g f) = comp (comp h g) f

/-- An n-simplex of the two-sided bar construction `A[A0 | X_0, ..., X_n | B0]`:
    a chain `A0 -> X_0 -> X_1 -> ... -> X_n -> B0`. -/
structure BarSimplex (A : SmallCat.{u}) (A0 B0 : A.Obj) (n : Nat) where
  objs : Fin (n + 1) → A.Obj
  head : A.Hom A0 (objs ⟨0, Nat.zero_lt_succ n⟩)
  step : ∀ i : Fin n, A.Hom (objs i.castSucc) (objs i.succ)
  tail : A.Hom (objs ⟨n, Nat.lt_succ_self n⟩) B0

/-- Compose `d` consecutive steps of a bar simplex starting at index `i`. -/
def barChainComp {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) :
    ∀ (d : Nat) (i : Nat) (h : i + d ≤ n),
      A.Hom (s.objs ⟨i, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right i d) h)⟩)
            (s.objs ⟨i + d, Nat.lt_succ_of_le h⟩)
  | 0, i, _ => A.id (s.objs ⟨i, _⟩)
  | d + 1, i, h =>
    have hprev : i + d < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self (i + d)) h
    have hstep := s.step ⟨i + d, hprev⟩
    A.comp hstep (barChainComp s d i (Nat.le_of_lt hprev))

/-- Compose along any interval `a <= b` in `Fin (n + 1)`. -/
def barSeg {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) (a b : Fin (n + 1)) (hab : a.val ≤ b.val) :
    A.Hom (s.objs a) (s.objs b) :=
  have hsum : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hle : a.val + (b.val - a.val) ≤ n := by rw [hsum]; exact Nat.le_of_lt_succ b.isLt
  have hfin : (⟨a.val + (b.val - a.val), Nat.lt_succ_of_le hle⟩ : Fin (n + 1)) = b :=
    Fin.ext hsum
  hfin ▸ barChainComp s (b.val - a.val) a.val hle

/-- The standard simplicial operator action on `BarSimplex` (faces compose, degeneracies insert `id`). -/
def barMap {A : SmallCat.{u}} {A0 B0 : A.Obj} {m n : Nat}
    (θ : SimplexHom m n) (s : BarSimplex A A0 B0 n) : BarSimplex A A0 B0 m where
  objs := fun i => s.objs (θ.toFun i)
  head := A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ (θ.toFun ⟨0, Nat.zero_lt_succ m⟩) (Nat.zero_le _)) s.head
  step := fun i =>
    barSeg s (θ.toFun i.castSucc) (θ.toFun i.succ) (θ.mono (Nat.le_succ i.val))
  tail := A.comp s.tail
    (barSeg s (θ.toFun ⟨m, Nat.lt_succ_self m⟩) ⟨n, Nat.lt_succ_self n⟩
      (Nat.le_of_lt_succ (θ.toFun ⟨m, Nat.lt_succ_self m⟩).isLt))

/-- Total composition of a bar simplex `A0 -> X_0 -> ... -> X_n -> B0` to a morphism `A0 -> B0`. -/
def barTotalComp {A : SmallCat.{u}} {A0 B0 : A.Obj} {n : Nat}
    (s : BarSimplex A A0 B0 n) : A.Hom A0 B0 :=
  A.comp s.tail (A.comp (barSeg s ⟨0, Nat.zero_lt_succ n⟩ ⟨n, Nat.lt_succ_self n⟩ (Nat.zero_le n)) s.head)

/-- A simplicial category (category enriched in `sSet`). -/
structure SimplicialCat where
  Obj : Type u
  Hom : Obj → Obj → SSet.{u}
  id : ∀ (X : Obj) (k : Nat), (Hom X X).obj k
  id_nat : ∀ {X : Obj} {l k : Nat} (φ : SimplexHom l k),
    (Hom X X).map φ (id X k) = id X l
  comp : ∀ {X Y Z : Obj} (k : Nat), (Hom Y Z).obj k → (Hom X Y).obj k → (Hom X Z).obj k
  comp_nat : ∀ {X Y Z : Obj} {l k : Nat} (φ : SimplexHom l k)
    (g : (Hom Y Z).obj k) (f : (Hom X Y).obj k),
    (Hom X Z).map φ (comp k g f) = comp l ((Hom Y Z).map φ g) ((Hom X Y).map φ f)
  id_comp : ∀ {X Y : Obj} (k : Nat) (f : (Hom X Y).obj k), comp k (id Y k) f = f
  comp_id : ∀ {X Y : Obj} (k : Nat) (f : (Hom X Y).obj k), comp k f (id X k) = f
  comp_assoc : ∀ {W X Y Z : Obj} (k : Nat)
    (h : (Hom Y Z).obj k) (g : (Hom X Y).obj k) (f : (Hom W X).obj k),
    comp k h (comp k g f) = comp k (comp k h g) f

/-- The ordinary category of k-simplices of a simplicial category `A`. -/
def SimplicialCat.levelCat (A : SimplicialCat.{u}) (k : Nat) : SmallCat.{u} where
  Obj := A.Obj
  Hom := fun X Y => (A.Hom X Y).obj k
  id := fun X => A.id X k
  comp := fun g f => A.comp k g f
  id_comp := fun f => A.id_comp k f
  comp_id := fun f => A.comp_id k f
  comp_assoc := fun h g f => A.comp_assoc k h g f

/-- Vertical simplicial action on bar simplices of a simplicial category. -/
def simpBarVMap {A : SimplicialCat.{u}} {A0 B0 : A.Obj} {n l k : Nat}
    (φ : SimplexHom l k) (s : BarSimplex (A.levelCat k) A0 B0 n) :
    BarSimplex (A.levelCat l) A0 B0 n where
  objs := s.objs
  head := (A.Hom A0 (s.objs ⟨0, Nat.zero_lt_succ n⟩)).map φ s.head
  step := fun i => (A.Hom (s.objs i.castSucc) (s.objs i.succ)).map φ (s.step i)
  tail := (A.Hom (s.objs ⟨n, Nat.lt_succ_self n⟩) B0).map φ s.tail

-- ============================================================================
-- 4. Concrete Witness Categories (Ordinary and Simplicial)
-- ============================================================================

/-- Walking arrow category `BoolCat` (`false -> true`). -/
def BoolCat : SmallCat.{0} where
  Obj := Bool
  Hom := fun a b => PLift (a = false ∨ b = true)
  id := fun a => ⟨by cases a <;> simp⟩
  comp := fun {X Y Z} g f => ⟨by
    cases X <;> cases Y <;> cases Z
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inl rfl
    · rcases f.down with h | h <;> cases h
    · exact Or.inr rfl
    · rcases g.down with h | h <;> cases h
    · exact Or.inr rfl⟩
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  comp_assoc := fun _ _ _ => rfl

/-- Simplicial category `ArrowSimpCat` on `Bool` with `Hom(false, true) = Delta[1]`. -/
def ArrowSimpHom : Bool → Bool → SSet.{0}
  | false, false => ConstSSet PUnit
  | true, true => ConstSSet PUnit
  | false, true => StdSimplex 1
  | true, false => ConstSSet PEmpty

def ArrowSimpCat : SimplicialCat.{0} where
  Obj := Bool
  Hom := ArrowSimpHom
  id := fun X _ => match X with
    | false => PUnit.unit
    | true => PUnit.unit
  id_nat := fun {X} _ _ _ => by cases X <;> rfl
  comp := fun {X Y Z} _ g f => match X, Y, Z with
    | false, false, false => PUnit.unit
    | false, false, true => g
    | false, true, true => f
    | true, true, true => PUnit.unit
    | false, true, false => nomatch g
    | true, false, false => nomatch f
    | true, false, true => nomatch f
    | true, true, false => nomatch g
  comp_nat := fun {X Y Z} _ _ _ g f => by
    cases X <;> cases Y <;> cases Z <;> first | rfl | exact PEmpty.elim g | exact PEmpty.elim f
  id_comp := fun {X Y} _ f => by
    cases X <;> cases Y <;> first | rfl | exact PEmpty.elim f
  comp_id := fun {X Y} _ f => by
    cases X <;> cases Y <;> first | rfl | exact PEmpty.elim f
  comp_assoc := fun {W X Y Z} _ h g f => by
    cases W <;> cases X <;> cases Y <;> cases Z <;>
      first | rfl | exact PEmpty.elim f | exact PEmpty.elim g | exact PEmpty.elim h

-- ============================================================================
-- 5. Main Theorem (mo-254600)
-- ============================================================================

/--
Main theorem answering MathOverflow 254600:

1. **Ordinary category case**: For every small category `A` and objects `A0, B0`,
   there exists a simplicial set `B` equipped with levelwise equivalences
   `e n : B.obj n ≃ BarSimplex A A0 B0 n` intertwining `B.map` with `barMap`,
   such that `B` is the universal coend `int^{n in Delta} Delta[n] x B_n` in `sSet`,
   and admits a strong deformation retraction onto `ConstSSet (A.Hom A0 B0)` whose
   retraction is total composition `barTotalComp`.

2. **Simplicial category case**: For every simplicial category `A` and objects `A0, B0`,
   there exists a bisimplicial set `B` equipped with equivalences
   `e n k : B.obj n k ≃ BarSimplex (A.levelCat k) A0 B0 n` intertwining `B.hmap` with
   `barMap` and `B.vmap` with `simpBarVMap`, such that the diagonal `B.diag` is the
   universal coend `int^{n in Delta} Delta[n] x B_n` in `sSet`, and `B.diag` admits a
   strong deformation retraction onto `A.Hom A0 B0` whose retraction at level `k` is
   `barTotalComp` in `A.levelCat k`.

3. **Non-degenerate ordinary witness (`BoolCat`)**: On `BoolCat` from `false` to `true`,
   the bar simplicial set `B` has two distinct 0-simplices (factorizations through `false`
   and through `true`), so `B` is NOT strictly isomorphic to `ConstSSet (BoolCat.Hom false true)`
   even though it deformation retracts onto it.

4. **Non-degenerate simplicial witness (`ArrowSimpCat`)**: On `ArrowSimpCat` from `false`
   to `true`, the hom simplicial set `ArrowSimpCat.Hom false true = Delta[1]` is genuinely
   non-discrete (its identity 1-simplex is distinct from both degenerate 1-simplices), and
   the diagonal bar coend is NOT strictly isomorphic to `Delta[1]`.
-/
theorem main :
    (∀ (A : SmallCat.{u}) (A0 B0 : A.Obj),
      ∃ (B : SSet.{u}) (e : ∀ n, B.obj n ≃ BarSimplex A A0 B0 n),
        (∀ {m n} (θ : SimplexHom m n) (x : B.obj n), e m (B.map θ x) = barMap θ (e n x)) ∧
        Nonempty (IsCoend (discreteVertical B) B) ∧
        ∃ dr : SimplicialDeformationRetract B (ConstSSet (A.Hom A0 B0)),
          ∀ n (x : B.obj n), dr.retract.app n x = barTotalComp (e n x)) ∧
    (∀ (A : SimplicialCat.{u}) (A0 B0 : A.Obj),
      ∃ (B : BisimplicialSet.{u}) (e : ∀ n k, B.obj n k ≃ BarSimplex (A.levelCat k) A0 B0 n),
        (∀ {m n k} (θ : SimplexHom m n) (x : B.obj n k), e m k (B.hmap θ x) = barMap θ (e n k x)) ∧
        (∀ {n l k} (φ : SimplexHom l k) (x : B.obj n k), e n l (B.vmap φ x) = simpBarVMap φ (e n k x)) ∧
        Nonempty (IsCoend B B.diag) ∧
        ∃ dr : SimplicialDeformationRetract B.diag (A.Hom A0 B0),
          ∀ k (x : B.diag.obj k), dr.retract.app k x = barTotalComp (e k k x)) ∧
    (∃ (B : SSet.{0}) (e : ∀ n, B.obj n ≃ BarSimplex BoolCat false true n),
      (∀ {m n} (θ : SimplexHom m n) (x : B.obj n), e m (B.map θ x) = barMap θ (e n x)) ∧
      Nonempty (IsCoend (discreteVertical B) B) ∧
      Nonempty (SimplicialDeformationRetract B (ConstSSet (BoolCat.Hom false true))) ∧
      (∃ x y : B.obj 0, x ≠ y) ∧
      IsEmpty (SSetIso B (ConstSSet (BoolCat.Hom false true)))) ∧
    (∃ (B : BisimplicialSet.{0}) (e : ∀ n k, B.obj n k ≃ BarSimplex (ArrowSimpCat.levelCat k) false true n),
      (∀ {m n k} (θ : SimplexHom m n) (x : B.obj n k), e m k (B.hmap θ x) = barMap θ (e n k x)) ∧
      (∀ {n l k} (φ : SimplexHom l k) (x : B.obj n k), e n l (B.vmap φ x) = simpBarVMap φ (e n k x)) ∧
      Nonempty (IsCoend B B.diag) ∧
      Nonempty (SimplicialDeformationRetract B.diag (ArrowSimpCat.Hom false true)) ∧
      (SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨0, by decide⟩ ∧
       SimplexHom.id 1 ≠ SimplexHom.const 1 1 ⟨1, by decide⟩) ∧
      IsEmpty (SSetIso B.diag (ArrowSimpCat.Hom false true))) := by
  sorry

end OMA.S_mo_254600
