import Mathlib.Logic.Equiv.Defs

/-!
# Problem mo-87539: A natural mod-n representation of the automorphisms of an elliptic curve

Let `E` be an elliptic curve over a field of characteristic `p`, and let `n ≥ 2` be coprime to `p`,
so that the `n`-torsion subgroup `E[n]` is isomorphic to `(ℤ/nℤ)²`. A level-`n` structure on `E[n]`
is an isomorphism `α : (ℤ/nℤ)² ≃ E[n]`. The group `GL₂(ℤ/nℤ)` acts on level-`n` structures by
pre-composition (making them a `GL₂(ℤ/nℤ)`-torsor), while `Aut(E)` acts by post-composition,
yielding a canonical representation `ρ_α : Aut(E) → GL₂(ℤ/nℤ)` determined up to conjugacy.

This statement formalizes:
1. The `(Aut(E), GL₂(ℤ/nℤ))`-bitorsor structure on level-`n` structures, the canonical
   homomorphism `ρ_α : Aut(E) → GL₂(ℤ/nℤ)`, and its conjugacy under change of level structure.
2. The universal inversion automorphism `[-1] ∈ μ₂`, its image `-I₂ ∈ SL₂(ℤ/nℤ)` independent of `α`,
   and the exact faithfulness dichotomy (`ρ_α([-1]) ≠ I₂ ↔ n ≥ 3`).
3. Explicit mod-`n` representations for all tame CM automorphism groups `μ₄` (`j = 1728`, matrix
   `J₄ = [[0, -1], [1, 0]]`) and `μ₆` (`j = 0`, matrix `J₆ = [[0, 1], [-1, 1]]`), their `SL₂`
   determinants, traces, exact orders, and the exact faithfulness dichotomy (`injective ↔ n ≥ 3`).
4. Explicit wild characteristic `p = 3, n = 2` representation of `Dic₃` (order 12) onto `GL₂(ℤ/2ℤ)`
   (order 6): group homomorphism, surjectivity, and exact kernel `{±1}` of order 2.
5. Explicit wild characteristic `p = 2, n = 3` representation of `BinTet = Q₈ ⋊ ℤ/3ℤ` (order 24)
   into `GL₂(ℤ/3ℤ)`: group homomorphism, exact isomorphism onto `SL₂(ℤ/3ℤ)` (order 24), and
   strict properness in `GL₂(ℤ/3ℤ)`.
-/

namespace OMA.S_mo_87539

/-! ## Modular arithmetic on `Fin n` and `2 × 2` matrices over `ℤ/nℤ` -/

def zZero (n : Nat) (hn : 2 ≤ n) : Fin n :=
  ⟨0, Nat.lt_of_lt_of_le (by decide) hn⟩

def zOne (n : Nat) (hn : 2 ≤ n) : Fin n :=
  ⟨1, Nat.lt_of_lt_of_le (by decide) hn⟩

def zAdd {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.val + b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def zNeg {n : Nat} (a : Fin n) : Fin n :=
  ⟨(n - a.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

def zSub {n : Nat} (a b : Fin n) : Fin n :=
  zAdd a (zNeg b)

def zMul {n : Nat} (a b : Fin n) : Fin n :=
  ⟨(a.val * b.val) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le a.val) a.isLt)⟩

abbrev Vec2 (n : Nat) := Fin n × Fin n

def vZero (n : Nat) (hn : 2 ≤ n) : Vec2 n :=
  (zZero n hn, zZero n hn)

def vAdd {n : Nat} (u v : Vec2 n) : Vec2 n :=
  (zAdd u.1 v.1, zAdd u.2 v.2)

def vNeg {n : Nat} (u : Vec2 n) : Vec2 n :=
  (zNeg u.1, zNeg u.2)

def e1 (n : Nat) (hn : 2 ≤ n) : Vec2 n :=
  (zOne n hn, zZero n hn)

def e2 (n : Nat) (hn : 2 ≤ n) : Vec2 n :=
  (zZero n hn, zOne n hn)

structure Mat2 (n : Nat) where
  a : Fin n
  b : Fin n
  c : Fin n
  d : Fin n
  deriving DecidableEq

def matId (n : Nat) (hn : 2 ≤ n) : Mat2 n :=
  ⟨zOne n hn, zZero n hn, zZero n hn, zOne n hn⟩

def matNegId (n : Nat) (hn : 2 ≤ n) : Mat2 n :=
  ⟨zNeg (zOne n hn), zZero n hn, zZero n hn, zNeg (zOne n hn)⟩

def matMul {n : Nat} (M N : Mat2 n) : Mat2 n :=
  ⟨zAdd (zMul M.a N.a) (zMul M.b N.c),
   zAdd (zMul M.a N.b) (zMul M.b N.d),
   zAdd (zMul M.c N.a) (zMul M.d N.c),
   zAdd (zMul M.c N.b) (zMul M.d N.d)⟩

def matDet {n : Nat} (M : Mat2 n) : Fin n :=
  zSub (zMul M.a M.d) (zMul M.b M.c)

def matTr {n : Nat} (M : Mat2 n) : Fin n :=
  zAdd M.a M.d

def matApply {n : Nat} (M : Mat2 n) (v : Vec2 n) : Vec2 n :=
  (zAdd (zMul M.a v.1) (zMul M.b v.2),
   zAdd (zMul M.c v.1) (zMul M.d v.2))

def matPow (n : Nat) (hn : 2 ≤ n) (M : Mat2 n) : Nat → Mat2 n
  | 0 => matId n hn
  | k + 1 => matMul (matPow n hn M k) M

structure GL2 (n : Nat) (hn : 2 ≤ n) where
  mat : Mat2 n
  inv : Mat2 n
  mul_inv : matMul mat inv = matId n hn
  inv_mul : matMul inv mat = matId n hn

def IsSL2 {n : Nat} (hn : 2 ≤ n) (M : Mat2 n) : Prop :=
  matDet M = zOne n hn

/-! ## Abelian `n`-torsion group `E[n]`, its automorphisms, and level-`n` structures -/

def iterAdd {α : Type} (zero : α) (add : α → α → α) : Nat → α → α
  | 0, _ => zero
  | k + 1, x => add (iterAdd zero add k x) x

structure TorsionGroup (n : Nat) where
  Carrier : Type
  zero : Carrier
  add : Carrier → Carrier → Carrier
  neg : Carrier → Carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  zero_add : ∀ x, add zero x = x
  add_left_neg : ∀ x, add (neg x) x = zero
  n_torsion : ∀ x, iterAdd zero add n x = zero

structure AutGroup {n : Nat} (E : TorsionGroup n) where
  toEquiv : E.Carrier ≃ E.Carrier
  map_zero : toEquiv E.zero = E.zero
  map_add : ∀ x y, toEquiv (E.add x y) = E.add (toEquiv x) (toEquiv y)
  map_neg : ∀ x, toEquiv (E.neg x) = E.neg (toEquiv x)

def autId {n : Nat} (E : TorsionGroup n) : AutGroup E where
  toEquiv := Equiv.refl E.Carrier
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

def autComp {n : Nat} {E : TorsionGroup n} (g h : AutGroup E) : AutGroup E where
  toEquiv := h.toEquiv.trans g.toEquiv
  map_zero := by change g.toEquiv (h.toEquiv E.zero) = E.zero; rw [h.map_zero, g.map_zero]
  map_add x y := by
    change g.toEquiv (h.toEquiv (E.add x y)) = E.add (g.toEquiv (h.toEquiv x)) (g.toEquiv (h.toEquiv y))
    rw [h.map_add, g.map_add]
  map_neg x := by
    change g.toEquiv (h.toEquiv (E.neg x)) = E.neg (g.toEquiv (h.toEquiv x))
    rw [h.map_neg, g.map_neg]

def autPow {n : Nat} {E : TorsionGroup n} (g : AutGroup E) : Nat → AutGroup E
  | 0 => autId E
  | k + 1 => autComp (autPow g k) g

def autNeg {n : Nat} (E : TorsionGroup n) : AutGroup E where
  toEquiv :=
    { toFun := E.neg
      invFun := E.neg
      left_inv := fun x => by
        have h1 := E.add_left_neg (E.neg x)
        have h2 := E.add_left_neg x
        have h3 : E.add (E.add (E.neg (E.neg x)) (E.neg x)) x = E.add E.zero x :=
          congrArg (fun z => E.add z x) h1
        rw [E.add_assoc, h2, E.add_comm (E.neg (E.neg x)) E.zero, E.zero_add, E.zero_add] at h3
        exact h3
      right_inv := fun x => by
        have h1 := E.add_left_neg (E.neg x)
        have h2 := E.add_left_neg x
        have h3 : E.add (E.add (E.neg (E.neg x)) (E.neg x)) x = E.add E.zero x :=
          congrArg (fun z => E.add z x) h1
        rw [E.add_assoc, h2, E.add_comm (E.neg (E.neg x)) E.zero, E.zero_add, E.zero_add] at h3
        exact h3 }
  map_zero := by
    have h := E.add_left_neg E.zero
    rw [E.add_comm, E.zero_add] at h
    exact h
  map_add x y := by
    have hsum : E.add (E.add (E.neg x) (E.neg y)) (E.add x y) = E.zero := by
      rw [E.add_assoc, ← E.add_assoc (E.neg y), E.add_comm (E.neg y) x, E.add_assoc x,
        E.add_left_neg, E.add_comm x E.zero, E.zero_add, E.add_left_neg]
    have hinv : E.add (E.neg (E.add x y)) (E.add x y) = E.zero := E.add_left_neg (E.add x y)
    have h1 : E.add (E.neg (E.add x y)) (E.add (E.add x y) (E.add (E.neg x) (E.neg y))) =
        E.add (E.neg (E.add x y)) E.zero := by
      rw [E.add_comm (E.add x y), hsum]
    rw [← E.add_assoc, hinv, E.zero_add, E.add_comm (E.neg (E.add x y)) E.zero, E.zero_add] at h1
    exact h1.symm
  map_neg _ := rfl

structure LevelStruct (n : Nat) (hn : 2 ≤ n) (E : TorsionGroup n) where
  toEquiv : Vec2 n ≃ E.Carrier
  map_zero : toEquiv (vZero n hn) = E.zero
  map_add : ∀ u v, toEquiv (vAdd u v) = E.add (toEquiv u) (toEquiv v)

def postComp {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (g : AutGroup E) (α : LevelStruct n hn E) : LevelStruct n hn E where
  toEquiv := α.toEquiv.trans g.toEquiv
  map_zero := by change g.toEquiv (α.toEquiv (vZero n hn)) = E.zero; rw [α.map_zero, g.map_zero]
  map_add u v := by
    change g.toEquiv (α.toEquiv (vAdd u v)) = E.add (g.toEquiv (α.toEquiv u)) (g.toEquiv (α.toEquiv v))
    rw [α.map_add, g.map_add]

/-- Canonical matrix of `α₀⁻¹ ∘ α₁` in the standard basis `(e₁, e₂)` of `(ℤ/nℤ)²`. -/
def levelRatio {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α₀ α₁ : LevelStruct n hn E) : Mat2 n :=
  let c1 := α₀.toEquiv.symm (α₁.toEquiv (e1 n hn))
  let c2 := α₀.toEquiv.symm (α₁.toEquiv (e2 n hn))
  ⟨c1.1, c2.1, c1.2, c2.2⟩

/-- Canonical mod-`n` representation `ρ_{α₀} : Aut(E) → Mat₂(ℤ/nℤ)` induced by `α₀`. -/
def modNRep {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α₀ : LevelStruct n hn E) (g : AutGroup E) : Mat2 n :=
  levelRatio α₀ (postComp g α₀)

/-- Pre-composition action of `M ∈ GL₂(ℤ/nℤ)` on level-`n` structures (defined via `matApply`). -/
def PreCompAction {n : Nat} {hn : 2 ≤ n} {E : TorsionGroup n}
    (α : LevelStruct n hn E) (M : Mat2 n) (β : LevelStruct n hn E) : Prop :=
  ∀ v : Vec2 n, β.toEquiv v = α.toEquiv (matApply M v)

/-! ## Concrete standard `n`-torsion module `(ℤ/nℤ)²` and tame CM automorphisms `μ₄`, `μ₆` -/

def stdTorsion (n : Nat) (hn : 2 ≤ n) : TorsionGroup n where
  Carrier := Vec2 n
  zero := vZero n hn
  add := vAdd
  neg := vNeg
  add_assoc u v w :=
    have h : ∀ a b c : Fin n, zAdd (zAdd a b) c = zAdd a (zAdd b c) := fun a b c =>
      Fin.ext (by
        change ((a.val + b.val) % n + c.val) % n = (a.val + (b.val + c.val) % n) % n
        rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc])
    Prod.ext (h u.1 v.1 w.1) (h u.2 v.2 w.2)
  add_comm u v :=
    have h : ∀ a b : Fin n, zAdd a b = zAdd b a := fun a b =>
      Fin.ext (by change (a.val + b.val) % n = (b.val + a.val) % n; rw [Nat.add_comm])
    Prod.ext (h u.1 v.1) (h u.2 v.2)
  zero_add u :=
    have h : ∀ a : Fin n, zAdd (zZero n hn) a = a := fun a =>
      Fin.ext (by change (0 + a.val) % n = a.val; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt])
    Prod.ext (h u.1) (h u.2)
  add_left_neg u :=
    have h : ∀ a : Fin n, zAdd (zNeg a) a = zZero n hn := fun a =>
      Fin.ext (by
        change ((n - a.val) % n + a.val) % n = 0
        rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self])
    Prod.ext (h u.1) (h u.2)
  n_torsion u := by
    have hiter : ∀ (k : Nat) (a : Fin n),
        iterAdd (zZero n hn) zAdd k a =
          ⟨(k * a.val) % n, Nat.mod_lt _ (Nat.lt_of_lt_of_le (by decide) hn)⟩ := by
      intro k a
      induction k with
      | zero => exact Fin.ext (by change 0 = (0 * a.val) % n; rw [Nat.zero_mul, Nat.zero_mod])
      | succ k ih =>
          exact Fin.ext (by
            change ((iterAdd (zZero n hn) zAdd k a).val + a.val) % n = ((k + 1) * a.val) % n
            rw [ih, Nat.mod_add_mod, Nat.succ_mul])
    have hpair : ∀ k, iterAdd (vZero n hn) vAdd k u =
        (iterAdd (zZero n hn) zAdd k u.1, iterAdd (zZero n hn) zAdd k u.2) := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
          change vAdd (iterAdd (vZero n hn) vAdd k u) u = _
          rw [ih]; rfl
    rw [hpair n, hiter n u.1, hiter n u.2]
    exact Prod.ext (Fin.ext (Nat.mul_mod_right n u.1.val)) (Fin.ext (Nat.mul_mod_right n u.2.val))

def stdLevel (n : Nat) (hn : 2 ≤ n) : LevelStruct n hn (stdTorsion n hn) where
  toEquiv := Equiv.refl (Vec2 n)
  map_zero := rfl
  map_add _ _ := rfl

/-- Matrix `J₄ = [[0, -1], [1, 0]]` for multiplication by `i ∈ μ₄` on `ℤ[i]/nℤ[i]` (`j = 1728`). -/
def matJ4 (n : Nat) (hn : 2 ≤ n) : Mat2 n :=
  ⟨zZero n hn, zNeg (zOne n hn), zOne n hn, zZero n hn⟩

/-- Order-4 CM automorphism `(a, b) ↦ (-b, a)` of `(ℤ/nℤ)²` (`j = 1728`, `Aut = μ₄`). -/
def autJ4 (n : Nat) (hn : 2 ≤ n) : AutGroup (stdTorsion n hn) where
  toEquiv :=
    { toFun := fun v => (zNeg v.2, v.1)
      invFun := fun v => (v.2, zNeg v.1)
      left_inv := fun v => Prod.ext rfl (by
        have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
        apply Fin.ext
        change (n - (n - v.2.val) % n) % n = v.2.val
        cases hv : v.2.val with
        | zero => rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        | succ k =>
            have hlt : n - (k + 1) < n := Nat.sub_lt hpos (Nat.succ_pos k)
            have hle : k + 1 ≤ n := by rw [← hv]; exact Nat.le_of_lt v.2.isLt
            rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self hle, ← hv, Nat.mod_eq_of_lt v.2.isLt])
      right_inv := fun v => Prod.ext (by
        have hpos : 0 < n := Nat.lt_of_lt_of_le (by decide) hn
        apply Fin.ext
        change (n - (n - v.1.val) % n) % n = v.1.val
        cases hv : v.1.val with
        | zero => rw [Nat.sub_zero, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        | succ k =>
            have hlt : n - (k + 1) < n := Nat.sub_lt hpos (Nat.succ_pos k)
            have hle : k + 1 ≤ n := by rw [← hv]; exact Nat.le_of_lt v.1.isLt
            rw [Nat.mod_eq_of_lt hlt, Nat.sub_sub_self hle, ← hv, Nat.mod_eq_of_lt v.1.isLt]) rfl }
  map_zero := Prod.ext (Fin.ext (by change (n - 0) % n = 0; rw [Nat.sub_zero, Nat.mod_self])) rfl
  map_add u v := Prod.ext (by
    have h := (autNeg (stdTorsion n hn)).map_add u v
    exact congrArg Prod.snd h) rfl
  map_neg _ := Prod.ext rfl rfl

/-- Matrix `J₆ = [[0, 1], [-1, 1]]` for multiplication by `-ζ₃ ∈ μ₆` on `ℤ[ζ₃]/nℤ[ζ₃]` (`j = 0`). -/
def matJ6 (n : Nat) (hn : 2 ≤ n) : Mat2 n :=
  ⟨zZero n hn, zOne n hn, zNeg (zOne n hn), zOne n hn⟩

/-- Order-6 CM automorphism `(a, b) ↦ (b, -a + b)` of `(ℤ/nℤ)²` (`j = 0`, `Aut = μ₆`). -/
def autJ6 (n : Nat) (hn : 2 ≤ n) : AutGroup (stdTorsion n hn) where
  toEquiv :=
    { toFun := fun v => (v.2, zAdd (zNeg v.1) v.2)
      invFun := fun v => (zAdd v.1 (zNeg v.2), v.1)
      left_inv := fun ⟨a, b⟩ => Prod.ext (by
        let E := stdTorsion n hn
        have hna : zNeg (zAdd (zNeg a) b) = zAdd (zNeg (zNeg a)) (zNeg b) :=
          congrArg Prod.fst ((autNeg E).map_add (zNeg a, zNeg a) (b, b))
        have hnn : zNeg (zNeg a) = a := congrArg Prod.fst ((autNeg E).toEquiv.left_inv (a, a))
        have hassoc : ∀ x y z : Fin n, zAdd (zAdd x y) z = zAdd x (zAdd y z) :=
          fun x y z => congrArg Prod.fst (E.add_assoc (x, x) (y, y) (z, z))
        have hcomm : ∀ x y : Fin n, zAdd x y = zAdd y x :=
          fun x y => congrArg Prod.fst (E.add_comm (x, x) (y, y))
        have hza : ∀ x : Fin n, zAdd (zZero n hn) x = x :=
          fun x => congrArg Prod.fst (E.zero_add (x, x))
        have hln : ∀ x : Fin n, zAdd (zNeg x) x = zZero n hn :=
          fun x => congrArg Prod.fst (E.add_left_neg (x, x))
        change zAdd b (zNeg (zAdd (zNeg a) b)) = a
        rw [hna, hnn, hcomm a (zNeg b), ← hassoc, hcomm b (zNeg b), hln, hza]) rfl
      right_inv := fun ⟨a, b⟩ => Prod.ext rfl (by
        let E := stdTorsion n hn
        have hna : zNeg (zAdd a (zNeg b)) = zAdd (zNeg a) (zNeg (zNeg b)) :=
          congrArg Prod.fst ((autNeg E).map_add (a, a) (zNeg b, zNeg b))
        have hnn : zNeg (zNeg b) = b := congrArg Prod.fst ((autNeg E).toEquiv.left_inv (b, b))
        have hassoc : ∀ x y z : Fin n, zAdd (zAdd x y) z = zAdd x (zAdd y z) :=
          fun x y z => congrArg Prod.fst (E.add_assoc (x, x) (y, y) (z, z))
        have hcomm : ∀ x y : Fin n, zAdd x y = zAdd y x :=
          fun x y => congrArg Prod.fst (E.add_comm (x, x) (y, y))
        have hza : ∀ x : Fin n, zAdd (zZero n hn) x = x :=
          fun x => congrArg Prod.fst (E.zero_add (x, x))
        have hln : ∀ x : Fin n, zAdd (zNeg x) x = zZero n hn :=
          fun x => congrArg Prod.fst (E.add_left_neg (x, x))
        change zAdd (zNeg (zAdd a (zNeg b))) a = b
        rw [hna, hnn, hassoc, hcomm b a, ← hassoc, hln, hza]) }
  map_zero := Prod.ext rfl (by
    have h : zNeg (zZero n hn) = zZero n hn := congrArg Prod.fst ((autNeg (stdTorsion n hn)).map_zero)
    have h0 : zAdd (zZero n hn) (zZero n hn) = zZero n hn :=
      congrArg Prod.fst ((stdTorsion n hn).zero_add (vZero n hn))
    change zAdd (zNeg (zZero n hn)) (zZero n hn) = zZero n hn
    rw [h, h0])
  map_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => Prod.ext rfl (by
    let E := stdTorsion n hn
    have hna : zNeg (zAdd a1 a2) = zAdd (zNeg a1) (zNeg a2) :=
      congrArg Prod.fst ((autNeg E).map_add (a1, a1) (a2, a2))
    have hassoc : ∀ x y z : Fin n, zAdd (zAdd x y) z = zAdd x (zAdd y z) :=
      fun x y z => congrArg Prod.fst (E.add_assoc (x, x) (y, y) (z, z))
    have hcomm : ∀ x y : Fin n, zAdd x y = zAdd y x :=
      fun x y => congrArg Prod.fst (E.add_comm (x, x) (y, y))
    change zAdd (zNeg (zAdd a1 a2)) (zAdd b1 b2) = zAdd (zAdd (zNeg a1) b1) (zAdd (zNeg a2) b2)
    rw [hna, hassoc, ← hassoc (zNeg a2) b1, hcomm (zNeg a2) b1, hassoc b1, ← hassoc])
  map_neg := fun ⟨a, b⟩ => Prod.ext rfl (by
    have h : zNeg (zAdd (zNeg a) b) = zAdd (zNeg (zNeg a)) (zNeg b) :=
      congrArg Prod.fst ((autNeg (stdTorsion n hn)).map_add (zNeg a, zNeg a) (b, b))
    exact h.symm)

/-! ## Concrete wild characteristic automorphism groups: `Dic₃` (`p = 3, n = 2`) and `BinTet` (`p = 2, n = 3`) -/

/-- Dicyclic group `Dic₃ = ℤ/3ℤ ⋊ ℤ/4ℤ` of order 12, `Aut(E)` for `j = 0` in characteristic 3. -/
abbrev Dic3 := Fin 3 × Fin 4

def dicOne : Dic3 := (⟨0, by decide⟩, ⟨0, by decide⟩)

def dicMul (g h : Dic3) : Dic3 :=
  let signA : Fin 3 := if g.2.val % 2 = 0 then h.1 else zNeg h.1
  (zAdd g.1 signA, zAdd g.2 h.2)

def autDicS : AutGroup (stdTorsion 2 (by decide)) where
  toEquiv :=
    { toFun := fun v => (v.2, zAdd v.1 v.2)
      invFun := fun v => (zAdd v.1 v.2, v.1)
      left_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [zAdd]
      right_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ => dsimp only [zAdd] }
  map_zero := rfl
  map_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    let E := stdTorsion 2 (by decide)
    have hassoc := fun a b c => congrArg Prod.fst (E.add_assoc (a, a) (b, b) (c, c))
    have hcomm := fun a b => congrArg Prod.fst (E.add_comm (a, a) (b, b))
    dsimp only [E, stdTorsion, vAdd] at hassoc hcomm
    change (zAdd b1 b2, zAdd (zAdd a1 a2) (zAdd b1 b2)) = (zAdd b1 b2, zAdd (zAdd a1 b1) (zAdd a2 b2))
    exact Prod.ext rfl (by rw [hassoc, ← hassoc a2 b1, hcomm a2 b1, hassoc b1, ← hassoc])
  map_neg := fun ⟨a, b⟩ => by
    have h := congrArg Prod.fst ((autNeg (stdTorsion 2 (by decide))).map_add (a, a) (b, b))
    exact Prod.ext rfl h.symm

def autDicT : AutGroup (stdTorsion 2 (by decide)) where
  toEquiv :=
    { toFun := fun v => (v.2, v.1)
      invFun := fun v => (v.2, v.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  map_zero := rfl
  map_add _ _ := rfl
  map_neg _ := rfl

/-- Action of `Dic₃` on `E[2] = (ℤ/2ℤ)²` (`σ ↦ [[0,1],[1,1]]`, `τ ↦ [[0,1],[1,0]]`, `τ² = -1`). -/
def dicAut (g : Dic3) : AutGroup (stdTorsion 2 (by decide)) :=
  autComp (autPow autDicS g.1.val) (autPow autDicT g.2.val)

/-- Quaternion group `Q₈` of order 8. -/
inductive Q8 where
  | p1 | m1 | pi | mi | pj | mj | pk | mk
  deriving DecidableEq

def q8Mul : Q8 → Q8 → Q8
  | .p1, x => x
  | x, .p1 => x
  | .m1, .m1 => .p1 | .m1, .pi => .mi | .m1, .mi => .pi
  | .m1, .pj => .mj | .m1, .mj => .pj | .m1, .pk => .mk | .m1, .mk => .pk
  | .pi, .m1 => .mi | .pi, .pi => .m1 | .pi, .mi => .p1
  | .pi, .pj => .pk | .pi, .mj => .mk | .pi, .pk => .mj | .pi, .mk => .pj
  | .mi, .m1 => .pi | .mi, .pi => .p1 | .mi, .mi => .m1
  | .mi, .pj => .mk | .mi, .mj => .pk | .mi, .pk => .pj | .mi, .mk => .mj
  | .pj, .m1 => .mj | .pj, .pi => .mk | .pj, .mi => .pk
  | .pj, .pj => .m1 | .pj, .mj => .p1 | .pj, .pk => .pi | .pj, .mk => .mi
  | .mj, .m1 => .pj | .mj, .pi => .pk | .mj, .mi => .mk
  | .mj, .pj => .p1 | .mj, .mj => .m1 | .mj, .pk => .mi | .mj, .mk => .pi
  | .pk, .m1 => .mk | .pk, .pi => .pj | .pk, .mi => .mj
  | .pk, .pj => .mi | .pk, .mj => .pi | .pk, .pk => .m1 | .pk, .mk => .p1
  | .mk, .m1 => .pk | .mk, .pi => .mj | .mk, .mi => .pj
  | .mk, .pj => .pi | .mk, .mj => .mi | .mk, .pk => .p1 | .mk, .mk => .m1

def q8Cycle : Q8 → Q8
  | .p1 => .p1 | .m1 => .m1
  | .pi => .pj | .mi => .mj
  | .pj => .pk | .mj => .mk
  | .pk => .pi | .mk => .mi

def q8Act : Fin 3 → Q8 → Q8
  | ⟨0, _⟩, x => x
  | ⟨1, _⟩, x => q8Cycle x
  | ⟨2, _⟩, x => q8Cycle (q8Cycle x)

/-- Binary tetrahedral group `2T = Q₈ ⋊ ℤ/3ℤ` of order 24, `Aut(E)` for `j = 0` in char 2. -/
abbrev BinTet := Q8 × Fin 3

def btOne : BinTet := (.p1, ⟨0, by decide⟩)

def btMul (g h : BinTet) : BinTet :=
  (q8Mul g.1 (q8Act g.2 h.1), zAdd g.2 h.2)

def autBtI : AutGroup (stdTorsion 3 (by decide)) := autJ4 3 (by decide)

def autBtJ : AutGroup (stdTorsion 3 (by decide)) where
  toEquiv :=
    { toFun := fun v => (zAdd v.1 v.2, zAdd v.1 (zNeg v.2))
      invFun := fun v => (zAdd (zNeg v.1) (zNeg v.2), zAdd (zNeg v.1) v.2)
      left_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [zAdd, zNeg]
      right_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [zAdd, zNeg] }
  map_zero := rfl
  map_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    let E := stdTorsion 3 (by decide)
    have hna : zNeg (zAdd b1 b2) = zAdd (zNeg b1) (zNeg b2) :=
      congrArg Prod.fst ((autNeg E).map_add (b1, b1) (b2, b2))
    have hassoc : ∀ x y z : Fin 3, zAdd (zAdd x y) z = zAdd x (zAdd y z) :=
      fun x y z => congrArg Prod.fst (E.add_assoc (x, x) (y, y) (z, z))
    have hcomm : ∀ x y : Fin 3, zAdd x y = zAdd y x :=
      fun x y => congrArg Prod.fst (E.add_comm (x, x) (y, y))
    change (zAdd (zAdd a1 a2) (zAdd b1 b2), zAdd (zAdd a1 a2) (zNeg (zAdd b1 b2))) =
      (zAdd (zAdd a1 b1) (zAdd a2 b2), zAdd (zAdd a1 (zNeg b1)) (zAdd a2 (zNeg b2)))
    apply Prod.ext
    · dsimp only; rw [hassoc, ← hassoc a2 b1, hcomm a2 b1, hassoc b1, ← hassoc]
    · dsimp only; rw [hna, hassoc, ← hassoc a2 (zNeg b1), hcomm a2 (zNeg b1), hassoc (zNeg b1), ← hassoc]
  map_neg := fun ⟨a, b⟩ => by
    let E := stdTorsion 3 (by decide)
    have h1 := congrArg Prod.fst ((autNeg E).map_add (a, a) (b, b))
    have h2 := congrArg Prod.fst ((autNeg E).map_add (a, a) (zNeg b, zNeg b))
    exact Prod.ext h1.symm h2.symm

def autBtT : AutGroup (stdTorsion 3 (by decide)) where
  toEquiv :=
    { toFun := fun v => (zAdd v.1 v.2, v.2)
      invFun := fun v => (zAdd v.1 (zNeg v.2), v.2)
      left_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [zAdd, zNeg]
      right_inv := fun ⟨a, b⟩ => by
        match a, b with
        | ⟨0, _⟩, ⟨0, _⟩ | ⟨0, _⟩, ⟨1, _⟩ | ⟨0, _⟩, ⟨2, _⟩
        | ⟨1, _⟩, ⟨0, _⟩ | ⟨1, _⟩, ⟨1, _⟩ | ⟨1, _⟩, ⟨2, _⟩
        | ⟨2, _⟩, ⟨0, _⟩ | ⟨2, _⟩, ⟨1, _⟩ | ⟨2, _⟩, ⟨2, _⟩ => dsimp only [zAdd, zNeg] }
  map_zero := rfl
  map_add := fun ⟨a1, b1⟩ ⟨a2, b2⟩ => by
    let E := stdTorsion 3 (by decide)
    have hassoc := fun a b c => congrArg Prod.fst (E.add_assoc (a, a) (b, b) (c, c))
    have hcomm := fun a b => congrArg Prod.fst (E.add_comm (a, a) (b, b))
    dsimp only [E, stdTorsion, vAdd] at hassoc hcomm
    change (zAdd (zAdd a1 a2) (zAdd b1 b2), zAdd b1 b2) = (zAdd (zAdd a1 b1) (zAdd a2 b2), zAdd b1 b2)
    exact Prod.ext (by rw [hassoc, ← hassoc a2 b1, hcomm a2 b1, hassoc b1, ← hassoc]) rfl
  map_neg := fun ⟨a, b⟩ => by
    have h := congrArg Prod.fst ((autNeg (stdTorsion 3 (by decide))).map_add (a, a) (b, b))
    exact Prod.ext h.symm rfl

def q8Aut : Q8 → AutGroup (stdTorsion 3 (by decide))
  | .p1 => autId _
  | .m1 => autNeg _
  | .pi => autBtI
  | .mi => autComp (autNeg _) autBtI
  | .pj => autBtJ
  | .mj => autComp (autNeg _) autBtJ
  | .pk => autComp autBtI autBtJ
  | .mk => autComp (autNeg _) (autComp autBtI autBtJ)

/-- Action of `BinTet = Q₈ ⋊ ℤ/3ℤ` on `E[3] = (ℤ/3ℤ)²`. -/
def btAut (g : BinTet) : AutGroup (stdTorsion 3 (by decide)) :=
  autComp (q8Aut g.1) (autPow autBtT g.2.val)

/-! ## Main Theorem -/

/--
Complete explicit characterization of the canonical mod-`n` representation
`ρ_α : Aut(E) → GL₂(ℤ/nℤ)` of elliptic curve automorphisms on `E[n]`:
1. Bitorsor structure on level-`n` structures, homomorphism property of `modNRep`, and
   conjugacy `ρ_{α · M}(g) = M⁻¹ ρ_α(g) M` under change of level-`n` structure.
2. Universal inversion `[-1] ∈ μ₂`: `ρ_α([-1]) = -I₂ ∈ SL₂(ℤ/nℤ)` (independent of `α`),
   with exact faithfulness dichotomy `ρ_α([-1]) ≠ I₂ ↔ n ≥ 3`.
3. Explicit tame CM representations `μ₄` (`J₄ = [[0,-1],[1,0]]`) and `μ₆` (`J₆ = [[0,1],[-1,1]]`),
   their `SL₂` invariants, exact orders, and faithfulness dichotomy `injective ↔ n ≥ 3`.
4. Wild `p = 3, n = 2` representation of `Dic₃` (order 12) onto `GL₂(ℤ/2ℤ)` (order 6):
   surjective homomorphism with exact kernel `{±1}` of size 2.
5. Wild `p = 2, n = 3` representation of `BinTet = Q₈ ⋊ ℤ/3ℤ` (order 24) into `GL₂(ℤ/3ℤ)`:
   injective homomorphism bijecting onto `SL₂(ℤ/3ℤ)` (strictly proper in `GL₂(ℤ/3ℤ)`).
-/
theorem main :
    -- Part 1: (Aut(E), GL₂(ℤ/nℤ))-bitorsor, homomorphism, and conjugacy under level-structure change
    (∀ (n : Nat) (hn : 2 ≤ n) (E : TorsionGroup n) (α₀ α₁ : LevelStruct n hn E),
      PreCompAction α₀ (levelRatio α₀ α₁) α₁ ∧
      matMul (levelRatio α₀ α₁) (levelRatio α₁ α₀) = matId n hn ∧
      matMul (levelRatio α₁ α₀) (levelRatio α₀ α₁) = matId n hn ∧
      (∀ (M : GL2 n hn) (β : LevelStruct n hn E),
        PreCompAction α₀ M.mat β → levelRatio α₀ β = M.mat) ∧
      (∀ (g h : AutGroup E),
        modNRep α₀ (autId E) = matId n hn ∧
        modNRep α₀ (autComp g h) = matMul (modNRep α₀ g) (modNRep α₀ h)) ∧
      (∀ (M : GL2 n hn) (β : LevelStruct n hn E) (g : AutGroup E),
        PreCompAction α₀ M.mat β →
        PreCompAction (postComp g α₀) M.mat (postComp g β) ∧
        modNRep β g = matMul M.inv (matMul (modNRep α₀ g) M.mat))) ∧
    -- Part 2: Universal inversion [-1] ∈ μ₂ and exact faithfulness dichotomy
    (∀ (n : Nat) (hn : 2 ≤ n) (E : TorsionGroup n) (α₀ : LevelStruct n hn E),
      modNRep α₀ (autNeg E) = matNegId n hn ∧
      IsSL2 hn (modNRep α₀ (autNeg E)) ∧
      matMul (matNegId n hn) (matNegId n hn) = matId n hn ∧
      (modNRep α₀ (autNeg E) ≠ matId n hn ↔ 3 ≤ n)) ∧
    -- Part 3: Explicit tame CM representations μ₄ (j = 1728) and μ₆ (j = 0)
    (∀ (n : Nat) (hn : 2 ≤ n),
      modNRep (stdLevel n hn) (autJ4 n hn) = matJ4 n hn ∧
      IsSL2 hn (matJ4 n hn) ∧
      matTr (matJ4 n hn) = zZero n hn ∧
      matPow n hn (matJ4 n hn) 2 = matNegId n hn ∧
      matPow n hn (matJ4 n hn) 4 = matId n hn ∧
      ((∀ a b : Fin 4,
          modNRep (stdLevel n hn) (autPow (autJ4 n hn) a.val) =
          modNRep (stdLevel n hn) (autPow (autJ4 n hn) b.val) → a = b) ↔ 3 ≤ n) ∧
      modNRep (stdLevel n hn) (autJ6 n hn) = matJ6 n hn ∧
      IsSL2 hn (matJ6 n hn) ∧
      matTr (matJ6 n hn) = zOne n hn ∧
      matPow n hn (matJ6 n hn) 3 = matNegId n hn ∧
      matPow n hn (matJ6 n hn) 6 = matId n hn ∧
      ((∀ a b : Fin 6,
          modNRep (stdLevel n hn) (autPow (autJ6 n hn) a.val) =
          modNRep (stdLevel n hn) (autPow (autJ6 n hn) b.val) → a = b) ↔ 3 ≤ n)) ∧
    -- Part 4: Wild p = 3, n = 2 (Dic₃ of order 12 ↠ GL₂(ℤ/2ℤ) of order 6, kernel {±1})
    (let ρ₂ : Dic3 → Mat2 2 := fun g => modNRep (stdLevel 2 (by decide)) (dicAut g)
     (∀ g h : Dic3, ρ₂ (dicMul g h) = matMul (ρ₂ g) (ρ₂ h)) ∧
     (∀ M : GL2 2 (by decide), ∃ g : Dic3, ρ₂ g = M.mat) ∧
     (∀ g : Dic3, ρ₂ g = matId 2 (by decide) ↔
       g = (⟨0, by decide⟩, ⟨0, by decide⟩) ∨ g = (⟨0, by decide⟩, ⟨2, by decide⟩))) ∧
    -- Part 5: Wild p = 2, n = 3 (BinTet = Q₈ ⋊ ℤ/3ℤ of order 24 ≃* SL₂(ℤ/3ℤ) < GL₂(ℤ/3ℤ))
    (let ρ₃ : BinTet → Mat2 3 := fun g => modNRep (stdLevel 3 (by decide)) (btAut g)
     (∀ g h : BinTet, ρ₃ (btMul g h) = matMul (ρ₃ g) (ρ₃ h)) ∧
     (∀ g : BinTet, IsSL2 (by decide) (ρ₃ g)) ∧
     (∀ g h : BinTet, ρ₃ g = ρ₃ h → g = h) ∧
     (∀ M : Mat2 3, IsSL2 (by decide) M → ∃ g : BinTet, ρ₃ g = M) ∧
     (∃ M : GL2 3 (by decide), ∀ g : BinTet, ρ₃ g ≠ M.mat)) := by
  sorry

end OMA.S_mo_87539
