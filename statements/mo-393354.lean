import Mathlib.Logic.Basic

/-!
# MathOverflow 393354: Persistent Homotopy Groups

We formalize the complete answer to MathOverflow 393354 (*Persistent homotopy groups*), which asks
whether the barcode decomposition theorem for persistent homology extends to filtrations of abelian
groups and persistent homotopy groups `π_k(X_r)` (`k ≥ 2`, and `k = 1`):

1. **Positive Theorem (Gabriel / Crawley-Boevey Barcode Decomposition & Uniqueness over any field)**:
   For any field `K` (`SimpleField K`) and any finite filtration length `m`, every finite-dimensional
   persistence module `M : VecPers F m` decomposes as a finite direct sum of interval modules
   `barcodePers F m B`, and the multiplicity `B.count I` of every interval `I = [b, d]` is uniquely
   determined up to persistence isomorphism.
2. **Negative Theorem for Persistent Abelian Groups (integral `H_k` and higher `π_k`, `k ≥ 2`)**:
   Over `ℤ` (the category of abelian groups, where `π_k(X_r)` for `k ≥ 2` and integral homology live),
   barcode decomposition fails already at filtration length `m = 2`:
   - For every `p ≥ 2`, the torsion-free persistence module `ℤ --(×p)--> ℤ` (realized topologically
     by `π_k(S^k) --(deg p)--> π_k(S^k)` for all `k ≥ 2`) is indecomposable, is not an interval
     module, and is not isomorphic to any finite direct sum of interval modules.
   - The finite abelian persistence module `ℤ/2ℤ --(×2)--> ℤ/4ℤ` is likewise indecomposable, is not
     an interval module, and is not isomorphic to any finite direct sum of interval modules.
3. **Rationalization Recovery (`π_k ⊗ ℚ`)**:
   For every `p ≥ 2`, rationalizing `ℤ --(×p)--> ℤ` to `ℚ --(×p)--> ℚ` recovers an isomorphism with
   the single interval bar `I_{[0, 1]}(ℚ)`.
4. **Non-Abelian Obstruction (`π_1`, `k = 1`)**:
   For persistent fundamental groups (`GrpPers`), the 2-step filtration `C_2 ↪ S_3` is non-abelian,
   indecomposable as a direct product of group persistence modules, and not an interval module.
-/

namespace OMA.S_mo_393354

/-! ### 1. Self-contained Field and Vector-Space Persistence Modules -/

/-- Self-contained field with decidable equality. -/
structure SimpleField (K : Type) where
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  decEq : DecidableEq K
  add_assoc : ∀ a b c : K, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : K, add a b = add b a
  zero_add : ∀ a : K, add zero a = a
  neg_add_cancel : ∀ a : K, add (neg a) a = zero
  mul_assoc : ∀ a b c : K, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : K, mul a b = mul b a
  one_mul : ∀ a : K, mul one a = a
  mul_add : ∀ a b c : K, mul a (add b c) = add (mul a b) (mul a c)
  inv_mul_cancel : ∀ a : K, a ≠ zero → mul (inv a) a = one
  zero_ne_one : zero ≠ one

/-- The field of rational numbers `ℚ` as a `SimpleField`. -/
def ratField : SimpleField Rat where
  zero := 0
  one := 1
  add := Rat.add
  neg := Rat.neg
  mul := Rat.mul
  inv := Rat.inv
  decEq := inferInstance
  add_assoc := Rat.add_assoc
  add_comm := Rat.add_comm
  zero_add := Rat.zero_add
  neg_add_cancel := Rat.neg_add_cancel
  mul_assoc := Rat.mul_assoc
  mul_comm := Rat.mul_comm
  one_mul := Rat.one_mul
  mul_add := Rat.mul_add
  inv_mul_cancel := Rat.inv_mul_cancel
  zero_ne_one := by decide

/-- Linear map between finite-dimensional coordinate vector spaces `K^{d₁} → K^{d₂}`. -/
structure LinMap {K : Type} (F : SimpleField K) (d₁ d₂ : Nat) where
  toFun : (Fin d₁ → K) → (Fin d₂ → K)
  map_add : ∀ (u v : Fin d₁ → K) (j : Fin d₂),
    toFun (fun i => F.add (u i) (v i)) j = F.add (toFun u j) (toFun v j)
  map_smul : ∀ (c : K) (u : Fin d₁ → K) (j : Fin d₂),
    toFun (fun i => F.mul c (u i)) j = F.mul c (toFun u j)

/-- Linear isomorphism `K^{d₁} ≃ K^{d₂}`. -/
structure LinIso {K : Type} (F : SimpleField K) (d₁ d₂ : Nat) where
  toMap : LinMap F d₁ d₂
  invMap : LinMap F d₂ d₁
  left_inv : ∀ u : Fin d₁ → K, invMap.toFun (toMap.toFun u) = u
  right_inv : ∀ v : Fin d₂ → K, toMap.toFun (invMap.toFun v) = v

/-- Finite-dimensional persistence module of length `m` over a field `K`. -/
structure VecPers {K : Type} (F : SimpleField K) (m : Nat) where
  dim : Fin m → Nat
  trans : ∀ (i : Nat) (hi : i + 1 < m),
    LinMap F (dim ⟨i, Nat.lt_of_succ_lt hi⟩) (dim ⟨i + 1, hi⟩)

/-- Isomorphism of finite-dimensional persistence modules over `K`. -/
structure VecPersIso {K : Type} {F : SimpleField K} {m : Nat} (M N : VecPers F m) where
  iso : ∀ i : Fin m, LinIso F (M.dim i) (N.dim i)
  comm : ∀ (i : Nat) (hi : i + 1 < m) (u : Fin (M.dim ⟨i, Nat.lt_of_succ_lt hi⟩) → K),
    (iso ⟨i + 1, hi⟩).toMap.toFun ((M.trans i hi).toFun u) =
      (N.trans i hi).toFun ((iso ⟨i, Nat.lt_of_succ_lt hi⟩).toMap.toFun u)

/-- A closed discrete interval `[birth, death]` inside `{0, ..., m - 1}`. -/
structure Interval (m : Nat) where
  birth : Nat
  death : Nat
  hle : birth ≤ death
  hlt : death < m
  deriving DecidableEq

/-- Boolean indicator testing whether index `i` lies in the interval `I`. -/
def Interval.contains {m : Nat} (I : Interval m) (i : Fin m) : Bool :=
  decide (I.birth ≤ i.val ∧ i.val ≤ I.death)

/-- List of bar positions in `B` that are active at index `i`. -/
def activeBarIndices {m : Nat} (B : List (Interval m)) (i : Fin m) : List (Fin B.length) :=
  (List.finRange B.length).filter (fun idx => (B.get idx).contains i)

/-- Position of `x` inside a list `l`, if present. -/
def findPosFin {α : Type} [DecidableEq α] : (l : List α) → α → Option (Fin l.length)
  | [], _ => none
  | a :: as, x =>
      if a = x then some ⟨0, Nat.zero_lt_succ _⟩
      else (findPosFin as x).map (fun p => ⟨p.val + 1, Nat.succ_lt_succ p.isLt⟩)

/-- Direct sum of interval modules corresponding to a barcode `B : List (Interval m)`. -/
def barcodePers {K : Type} (F : SimpleField K) (m : Nat) (B : List (Interval m)) :
    VecPers F m where
  dim := fun i => (activeBarIndices B i).length
  trans := fun i hi =>
    let l₁ := activeBarIndices B ⟨i, Nat.lt_of_succ_lt hi⟩
    let l₂ := activeBarIndices B ⟨i + 1, hi⟩
    { toFun := fun v q =>
        match findPosFin l₁ (l₂.get q) with
        | some p => v p
        | none => F.zero
      map_add := fun u v q => by
        dsimp only
        cases findPosFin l₁ (l₂.get q) with
        | some p => rfl
        | none => exact (F.zero_add F.zero).symm
      map_smul := fun c u q => by
        dsimp only
        cases findPosFin l₁ (l₂.get q) with
        | some p => rfl
        | none =>
            have h0 : F.mul c F.zero = F.zero := by
              have h1 : F.add (F.mul c F.zero) (F.mul c F.zero) = F.mul c F.zero := by
                rw [← F.mul_add, F.zero_add]
              have h2 := congrArg (F.add (F.neg (F.mul c F.zero))) h1
              rw [← F.add_assoc, F.neg_add_cancel, F.zero_add] at h2
              exact h2
            exact h0.symm }

/-- Rationalized persistence module `ℚ --(×p)--> ℚ` of length 2. -/
def ratMulNatPers (p : Nat) : VecPers ratField 2 where
  dim := fun _ => 1
  trans := fun i hi =>
    { toFun := fun u _ => (p : Rat) * u ⟨0, Nat.zero_lt_one⟩
      map_add := fun u v _ => Rat.mul_add (p : Rat) _ _
      map_smul := fun c u _ => by
        show (p : Rat) * (c * u ⟨0, Nat.zero_lt_one⟩) = c * ((p : Rat) * u ⟨0, Nat.zero_lt_one⟩)
        rw [← Rat.mul_assoc, Rat.mul_comm (p : Rat) c, Rat.mul_assoc] }

/-! ### 2. Persistence Modules of Abelian Groups (`H_k(-; ℤ)` and `π_k` for `k ≥ 2`) -/

/-- Self-contained abelian group structure. -/
structure SimpleAbGroup (G : Type) where
  zero : G
  add : G → G → G
  neg : G → G
  add_assoc : ∀ a b c : G, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : G, add a b = add b a
  zero_add : ∀ a : G, add zero a = a
  neg_add_cancel : ∀ a : G, add (neg a) a = zero

/-- Homomorphism of `SimpleAbGroup`s. -/
structure AbHom {G H : Type} (sG : SimpleAbGroup G) (sH : SimpleAbGroup H) where
  toFun : G → H
  map_add : ∀ a b : G, toFun (sG.add a b) = sH.add (toFun a) (toFun b)

/-- Isomorphism of `SimpleAbGroup`s. -/
structure AbIso {G H : Type} (sG : SimpleAbGroup G) (sH : SimpleAbGroup H) where
  toHom : AbHom sG sH
  invHom : AbHom sH sG
  left_inv : ∀ a : G, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b : H, toHom.toFun (invHom.toFun b) = b

/-- Triviality predicate for an abelian group. -/
def IsTrivialAb {G : Type} (sG : SimpleAbGroup G) : Prop :=
  ∀ x : G, x = sG.zero

/-- Persistence module of abelian groups of length `m`. -/
structure AbPers (m : Nat) where
  carrier : Fin m → Type
  ab : ∀ i : Fin m, SimpleAbGroup (carrier i)
  trans : ∀ (i : Nat) (hi : i + 1 < m),
    AbHom (ab ⟨i, Nat.lt_of_succ_lt hi⟩) (ab ⟨i + 1, hi⟩)

/-- Isomorphism of abelian group persistence modules. -/
structure AbPersIso {m : Nat} (M N : AbPers m) where
  iso : ∀ i : Fin m, AbIso (M.ab i) (N.ab i)
  comm : ∀ (i : Nat) (hi : i + 1 < m) (x : M.carrier ⟨i, Nat.lt_of_succ_lt hi⟩),
    (iso ⟨i + 1, hi⟩).toHom.toFun ((M.trans i hi).toFun x) =
      (N.trans i hi).toFun ((iso ⟨i, Nat.lt_of_succ_lt hi⟩).toHom.toFun x)

/-- Triviality predicate for an abelian group persistence module. -/
def AbPers.isTrivial {m : Nat} (M : AbPers m) : Prop :=
  ∀ i : Fin m, IsTrivialAb (M.ab i)

/-- Product (direct sum) of two `SimpleAbGroup`s. -/
def prodAbGroup {G H : Type} (sG : SimpleAbGroup G) (sH : SimpleAbGroup H) :
    SimpleAbGroup (G × H) where
  zero := (sG.zero, sH.zero)
  add := fun a b => (sG.add a.1 b.1, sH.add a.2 b.2)
  neg := fun a => (sG.neg a.1, sH.neg a.2)
  add_assoc := fun a b c => Prod.ext (sG.add_assoc a.1 b.1 c.1) (sH.add_assoc a.2 b.2 c.2)
  add_comm := fun a b => Prod.ext (sG.add_comm a.1 b.1) (sH.add_comm a.2 b.2)
  zero_add := fun a => Prod.ext (sG.zero_add a.1) (sH.zero_add a.2)
  neg_add_cancel := fun a => Prod.ext (sG.neg_add_cancel a.1) (sH.neg_add_cancel a.2)

/-- Trivial abelian group `PUnit`. -/
def trivialAbGroup : SimpleAbGroup PUnit where
  zero := PUnit.unit
  add := fun _ _ => PUnit.unit
  neg := fun _ => PUnit.unit
  add_assoc := fun _ _ _ => rfl
  add_comm := fun _ _ => rfl
  zero_add := fun _ => rfl
  neg_add_cancel := fun _ => rfl

/-- Zero abelian persistence module of length `m`. -/
def AbPers.zero (m : Nat) : AbPers m where
  carrier := fun _ => PUnit
  ab := fun _ => trivialAbGroup
  trans := fun _ _ => { toFun := fun _ => PUnit.unit, map_add := fun _ _ => rfl }

/-- Direct sum of two abelian group persistence modules. -/
def AbPers.directSum {m : Nat} (M N : AbPers m) : AbPers m where
  carrier := fun i => M.carrier i × N.carrier i
  ab := fun i => prodAbGroup (M.ab i) (N.ab i)
  trans := fun i hi =>
    { toFun := fun x => ((M.trans i hi).toFun x.1, (N.trans i hi).toFun x.2)
      map_add := fun a b =>
        Prod.ext ((M.trans i hi).map_add a.1 b.1) ((N.trans i hi).map_add a.2 b.2) }

/-- Finite direct sum of a list of abelian group persistence modules. -/
def AbPers.directSumList {m : Nat} : List (AbPers m) → AbPers m
  | [] => AbPers.zero m
  | M :: Ms => AbPers.directSum M (AbPers.directSumList Ms)

/-- Indecomposability of an abelian group persistence module. -/
def IsIndecomposableAb {m : Nat} (M : AbPers m) : Prop :=
  ¬ M.isTrivial ∧
    ∀ P Q : AbPers m, Nonempty (AbPersIso M (AbPers.directSum P Q)) →
      P.isTrivial ∨ Q.isTrivial

/-- An abelian group persistence module is an interval module if it is trivial outside some interval
`[b, d]` and all transition maps inside `[b, d]` are group isomorphisms. -/
def IsIntervalAb {m : Nat} (M : AbPers m) : Prop :=
  ∃ I : Interval m,
    (∀ i : Fin m, I.contains i = false → IsTrivialAb (M.ab i)) ∧
    (∀ (i : Nat) (hi : i + 1 < m), I.birth ≤ i → i + 1 ≤ I.death →
      (∀ x y, (M.trans i hi).toFun x = (M.trans i hi).toFun y → x = y) ∧
      (∀ y, ∃ x, (M.trans i hi).toFun x = y))

/-- Additive group `ℤ`. -/
def intAbGroup : SimpleAbGroup Int where
  zero := 0
  add := Int.add
  neg := Int.neg
  add_assoc := Int.add_assoc
  add_comm := Int.add_comm
  zero_add := Int.zero_add
  neg_add_cancel := Int.add_left_neg

/-- Cyclic additive group `ℤ / kℤ` (`k > 0`). -/
def zmodAbGroup (k : Nat) (hk : 0 < k) : SimpleAbGroup (Fin k) where
  zero := ⟨0, hk⟩
  add := fun a b => ⟨(a.val + b.val) % k, Nat.mod_lt _ hk⟩
  neg := fun a => ⟨(k - a.val) % k, Nat.mod_lt _ hk⟩
  add_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  neg_add_cancel := fun a => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- The 2-step abelian persistence module `ℤ --(×p)--> ℤ`. -/
def mulNatPers (p : Nat) : AbPers 2 where
  carrier := fun _ => Int
  ab := fun _ => intAbGroup
  trans := fun _ _ =>
    { toFun := fun x => (p : Int) * x
      map_add := fun a b => Int.mul_add (p : Int) a b }

/-- The 2-step finite abelian persistence module `ℤ/2ℤ --(x ↦ 2x)--> ℤ/4ℤ`. -/
def z2ToZ4Pers : AbPers 2 where
  carrier := fun i => match i.val with | 0 => Fin 2 | _ => Fin 4
  ab := fun i => match i with
    | ⟨0, _⟩ => zmodAbGroup 2 (by decide)
    | ⟨_ + 1, _⟩ => zmodAbGroup 4 (by decide)
  trans := fun i hi => match i, hi with
    | 0, _ =>
      { toFun := fun x => ⟨(2 * x.val) % 4, Nat.mod_lt _ (by decide)⟩
        map_add := fun a b => by
          apply Fin.ext
          change (2 * ((a.val + b.val) % 2)) % 4 = ((2 * a.val % 4) + (2 * b.val % 4)) % 4
          omega }
    | _ + 1, hi => nomatch (Nat.not_lt_of_ge (Nat.le_refl 2) (Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hi))

/-! ### 3. Persistence Modules of General (Non-Abelian) Groups (`π_1`) -/

/-- Self-contained group structure (not necessarily abelian). -/
structure SimpleGroup (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  inv_mul_cancel : ∀ a : G, mul (inv a) a = one
  mul_inv_cancel : ∀ a : G, mul a (inv a) = one

/-- Homomorphism of `SimpleGroup`s. -/
structure GrpHom {G H : Type} (sG : SimpleGroup G) (sH : SimpleGroup H) where
  toFun : G → H
  map_mul : ∀ a b : G, toFun (sG.mul a b) = sH.mul (toFun a) (toFun b)

/-- Isomorphism of `SimpleGroup`s. -/
structure GrpIso {G H : Type} (sG : SimpleGroup G) (sH : SimpleGroup H) where
  toHom : GrpHom sG sH
  invHom : GrpHom sH sG
  left_inv : ∀ a : G, invHom.toFun (toHom.toFun a) = a
  right_inv : ∀ b : H, toHom.toFun (invHom.toFun b) = b

/-- Triviality predicate for a group. -/
def IsTrivialGrp {G : Type} (sG : SimpleGroup G) : Prop :=
  ∀ x : G, x = sG.one

/-- Persistence module of (possibly non-abelian) groups of length `m`. -/
structure GrpPers (m : Nat) where
  carrier : Fin m → Type
  grp : ∀ i : Fin m, SimpleGroup (carrier i)
  trans : ∀ (i : Nat) (hi : i + 1 < m),
    GrpHom (grp ⟨i, Nat.lt_of_succ_lt hi⟩) (grp ⟨i + 1, hi⟩)

/-- Isomorphism of group persistence modules. -/
structure GrpPersIso {m : Nat} (M N : GrpPers m) where
  iso : ∀ i : Fin m, GrpIso (M.grp i) (N.grp i)
  comm : ∀ (i : Nat) (hi : i + 1 < m) (x : M.carrier ⟨i, Nat.lt_of_succ_lt hi⟩),
    (iso ⟨i + 1, hi⟩).toHom.toFun ((M.trans i hi).toFun x) =
      (N.trans i hi).toFun ((iso ⟨i, Nat.lt_of_succ_lt hi⟩).toHom.toFun x)

/-- Triviality predicate for a group persistence module. -/
def GrpPers.isTrivial {m : Nat} (M : GrpPers m) : Prop :=
  ∀ i : Fin m, IsTrivialGrp (M.grp i)

/-- Direct product of two `SimpleGroup`s. -/
def prodGroup {G H : Type} (sG : SimpleGroup G) (sH : SimpleGroup H) : SimpleGroup (G × H) where
  one := (sG.one, sH.one)
  mul := fun a b => (sG.mul a.1 b.1, sH.mul a.2 b.2)
  inv := fun a => (sG.inv a.1, sH.inv a.2)
  mul_assoc := fun a b c => Prod.ext (sG.mul_assoc a.1 b.1 c.1) (sH.mul_assoc a.2 b.2 c.2)
  one_mul := fun a => Prod.ext (sG.one_mul a.1) (sH.one_mul a.2)
  mul_one := fun a => Prod.ext (sG.mul_one a.1) (sH.mul_one a.2)
  inv_mul_cancel := fun a => Prod.ext (sG.inv_mul_cancel a.1) (sH.inv_mul_cancel a.2)
  mul_inv_cancel := fun a => Prod.ext (sG.mul_inv_cancel a.1) (sH.mul_inv_cancel a.2)

/-- Direct product of two group persistence modules. -/
def GrpPers.directProd {m : Nat} (M N : GrpPers m) : GrpPers m where
  carrier := fun i => M.carrier i × N.carrier i
  grp := fun i => prodGroup (M.grp i) (N.grp i)
  trans := fun i hi =>
    { toFun := fun x => ((M.trans i hi).toFun x.1, (N.trans i hi).toFun x.2)
      map_mul := fun a b =>
        Prod.ext ((M.trans i hi).map_mul a.1 b.1) ((N.trans i hi).map_mul a.2 b.2) }

/-- Indecomposability of a group persistence module under direct products. -/
def IsIndecomposableGrp {m : Nat} (M : GrpPers m) : Prop :=
  ¬ M.isTrivial ∧
    ∀ P Q : GrpPers m, Nonempty (GrpPersIso M (GrpPers.directProd P Q)) →
      P.isTrivial ∨ Q.isTrivial

/-- A group persistence module is an interval module if it is trivial outside some interval
`[b, d]` and all transitions inside `[b, d]` are group isomorphisms. -/
def IsIntervalGrp {m : Nat} (M : GrpPers m) : Prop :=
  ∃ I : Interval m,
    (∀ i : Fin m, I.contains i = false → IsTrivialGrp (M.grp i)) ∧
    (∀ (i : Nat) (hi : i + 1 < m), I.birth ≤ i → i + 1 ≤ I.death →
      (∀ x y, (M.trans i hi).toFun x = (M.trans i hi).toFun y → x = y) ∧
      (∀ y, ∃ x, (M.trans i hi).toFun x = y))

/-- Cyclic group `C_2` on `Bool` (with `false` = identity, `xor` = multiplication). -/
def c2Group : SimpleGroup Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := Bool.xor_assoc
  one_mul := Bool.false_xor
  mul_one := Bool.xor_false
  inv_mul_cancel := Bool.xor_self
  mul_inv_cancel := Bool.xor_self

/-- Three-element rotation subgroup of `S_3`. -/
inductive Rot3 : Type where
  | r0 | r1 | r2
  deriving DecidableEq

/-- Addition in `ℤ/3ℤ`. -/
def rot3Add : Rot3 → Rot3 → Rot3
  | .r0, x => x
  | x, .r0 => x
  | .r1, .r1 => .r2
  | .r1, .r2 => .r0
  | .r2, .r1 => .r0
  | .r2, .r2 => .r1

/-- Negation in `ℤ/3ℤ`. -/
def rot3Neg : Rot3 → Rot3
  | .r0 => .r0
  | .r1 => .r2
  | .r2 => .r1

/-- Elements of the symmetric group `S_3 ≅ ℤ/3ℤ ⋊ C_2`. -/
structure S3 : Type where
  rot : Rot3
  refl : Bool
  deriving DecidableEq

/-- Multiplication in `S_3`. -/
def s3Mul (a b : S3) : S3 :=
  ⟨rot3Add a.rot (if a.refl then rot3Neg b.rot else b.rot), xor a.refl b.refl⟩

/-- Inverse in `S_3`. -/
def s3Inv (a : S3) : S3 :=
  ⟨if a.refl then a.rot else rot3Neg a.rot, a.refl⟩

/-- The symmetric group `S_3` as a `SimpleGroup`. -/
def s3Group : SimpleGroup S3 where
  one := ⟨.r0, false⟩
  mul := s3Mul
  inv := s3Inv
  mul_assoc := fun a b c => by
    rcases a with ⟨ra, sa⟩; rcases b with ⟨rb, sb⟩; rcases c with ⟨rc, sc⟩
    cases ra <;> cases sa <;> cases rb <;> cases sb <;> cases rc <;> cases sc <;> rfl
  one_mul := fun a => by rcases a with ⟨r, s⟩; cases r <;> cases s <;> rfl
  mul_one := fun a => by rcases a with ⟨r, s⟩; cases r <;> cases s <;> rfl
  inv_mul_cancel := fun a => by rcases a with ⟨r, s⟩; cases r <;> cases s <;> rfl
  mul_inv_cancel := fun a => by rcases a with ⟨r, s⟩; cases r <;> cases s <;> rfl

/-- The 2-step non-abelian group persistence module `C_2 ↪ S_3`. -/
def c2ToS3Pers : GrpPers 2 where
  carrier := fun i => match i.val with | 0 => Bool | _ => S3
  grp := fun i => match i with
    | ⟨0, _⟩ => c2Group
    | ⟨_ + 1, _⟩ => s3Group
  trans := fun i hi => match i, hi with
    | 0, _ =>
      { toFun := fun b => ⟨.r0, b⟩
        map_mul := fun a b => by cases a <;> cases b <;> rfl }
    | _ + 1, hi => nomatch (Nat.not_lt_of_ge (Nat.le_refl 2) (Nat.lt_of_le_of_lt (Nat.le_add_left 2 _) hi))

/-! ### 4. Main Theorem -/

/-- Complete answer to MathOverflow 393354 (*Persistent homotopy groups*):
1. Over any field `K`, every finite-dimensional persistence module of length `m` decomposes into a
   finite direct sum of interval modules (`barcodePers`), and the barcode multiplicities are unique.
2. Over `ℤ` (persistent abelian groups, e.g. integral `H_k` and higher `π_k` for `k ≥ 2`), barcode
   decomposition fails: both `ℤ --(×p)--> ℤ` (for every `p ≥ 2`) and the finite persistence module
   `ℤ/2ℤ --(×2)--> ℤ/4ℤ` are indecomposable, non-interval, and not isomorphic to any finite direct
   sum of interval modules.
3. Rationalizing `ℤ --(×p)--> ℤ` to `ℚ --(×p)--> ℚ` recovers an isomorphism with the single bar
   `I_{[0, 1]}(ℚ)`.
4. For `π_1` (`k = 1`), the non-abelian group persistence module `C_2 ↪ S_3` is non-abelian,
   indecomposable under direct products, and not an interval module. -/
theorem main :
    (∀ {K : Type} (F : SimpleField K) (m : Nat) (M : VecPers F m),
      ∃ B : List (Interval m), Nonempty (VecPersIso M (barcodePers F m B))) ∧
    (∀ {K : Type} (F : SimpleField K) (m : Nat) (B₁ B₂ : List (Interval m)),
      Nonempty (VecPersIso (barcodePers F m B₁) (barcodePers F m B₂)) →
      ∀ I : Interval m, B₁.count I = B₂.count I) ∧
    (∀ p : Nat, 2 ≤ p →
      IsIndecomposableAb (mulNatPers p) ∧
      ¬ IsIntervalAb (mulNatPers p) ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso (mulNatPers p) (AbPers.directSumList L))) ∧
    (IsIndecomposableAb z2ToZ4Pers ∧
      ¬ IsIntervalAb z2ToZ4Pers ∧
      ∀ L : List (AbPers 2), (∀ M ∈ L, IsIntervalAb M) →
        ¬ Nonempty (AbPersIso z2ToZ4Pers (AbPers.directSumList L))) ∧
    (∀ p : Nat, 2 ≤ p →
      Nonempty (VecPersIso (ratMulNatPers p)
        (barcodePers ratField 2 [⟨0, 1, Nat.zero_le 1, by decide⟩]))) ∧
    ((∃ a b : S3, s3Group.mul a b ≠ s3Group.mul b a) ∧
      IsIndecomposableGrp c2ToS3Pers ∧
      ¬ IsIntervalGrp c2ToS3Pers) := by
  sorry

end OMA.S_mo_393354
