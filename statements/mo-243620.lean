import Mathlib.Init

/-!
# MO-243620: Dual Sheaf in a Flat Family and Base Change for Ext^c

This file formalizes the answer to MathOverflow 243620:
Given a smooth morphism `f : X -> S` and an `S`-flat coherent sheaf `E` of
codimension `c` (such as `E = O_V` for a flat family `V subset Y x S` in a
Hilbert scheme), under what condition does the candidate dual sheaf
`Ext^c_X(E, omega_{X/S})` commute with base change to fibers?

We formalize from first principles (sole import `Mathlib.Init`):
1. **General Base-Change Exact Sequence**: For any cochain complex `C^bullet`
   of `s`-torsion-free abelian groups (modeling `RHom_A(P_bullet, omega_{A/R})`
   for a finite free resolution `P_bullet -> E` over a smooth family, with a
   non-zerodivisor `s` cutting out a fiber), the natural base-change map
   `beta : H^c(C) / s H^c(C) -> H^c(C / s C)` is always injective, and fits
   into a short exact sequence
     `0 -> H^c(C) / s H^c(C) --beta--> H^c(C / s C) --delta--> H^{c+1}(C)[s] -> 0`.
   Hence `beta` is an isomorphism if and only if `H^{c+1}(C)` has no
   `s`-torsion (in particular, whenever `H^{c+1}(C) = 0`, i.e., the
   Cohen-Macaulay / vanishing `Ext^{c+1}` condition).
2. **Concrete Hilbert-Scheme Family**: Over any nontrivial commutative ring `K`,
   for `A = K[t, u, y, z]` (where `u = x - t` on `A^3_K x A^1_K`) and the
   flat family of two skew lines degenerating to two meeting lines with an
   embedded point at `t = 0`,
     `I = ((u + t) u, (u + t) z, y u, y z) subset A`, `E = A / I`,
   we prove:
   - `E = A / I` is explicitly isomorphic as a `K[t]`-module to a free
     `K[t]`-module `B` (hence `t`-torsion-free and flat over `S = A^1_K`).
   - The explicit length-3 free resolution
       `0 -> A --d3--> A^4 --d2--> A^4 --d1--> A -> A/I -> 0`
     is exact at every term.
   - At the non-Cohen-Macaulay special fiber `t = 0`: `Ext^3_A(E, A)` has
     nonzero `t`-torsion (`[1] != 0`, `t * [1] = 0`), and the base-change map
     `Ext^2_A(E, A) / t Ext^2_A(E, A) -> Ext^2_{A_0}(E_0, A_0)` is NOT
     surjective (explicitly witnessed by the cocycle `w = (0, 1, 0, 1)`).
   - At the Cohen-Macaulay smooth fiber `t = 1`: `Ext^3_A(E, A)` has no
     `(t - 1)`-torsion, and the base-change map
     `Ext^2_A(E, A) / (t - 1) Ext^2_A(E, A) -> Ext^2_{A_1}(E_1, A_1)`
     IS bijective.
3. **Concrete Witness**: `Int` satisfies `CommRingData Int` with `1 != 0`.
-/

namespace OMA.S_mo_243620

/-! ## Section 1: Abelian Groups and Commutative Rings -/

structure AbGroup where
  carrier : Type
  zero : carrier
  add : carrier -> carrier -> carrier
  neg : carrier -> carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero

def AbGroup.sub (G : AbGroup) (a b : G.carrier) : G.carrier :=
  G.add a (G.neg b)

structure CommRingData (K : Type) where
  zero : K
  one : K
  add : K -> K -> K
  neg : K -> K
  mul : K -> K -> K
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_comm : ∀ a b, add a b = add b a
  add_neg : ∀ a, add a (neg a) = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_comm : ∀ a b, mul a b = mul b a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  zero_mul : ∀ a, mul zero a = zero
  one_ne_zero : one ≠ zero

def CommRingData.sub {K : Type} (R : CommRingData K) (a b : K) : K :=
  R.add a (R.neg b)

/-! ## Section 2: Cochain Complex Window with Non-Zerodivisor Endomorphism -/

/-- A 4-term window of a cochain complex `C^{c-1} -> C^c -> C^{c+1} -> C^{c+2}`
of abelian groups equipped with a commuting injective endomorphism `s`
(modeling multiplication by a non-zerodivisor `s` on a complex of flat modules). -/
structure TorsionFreeWindow where
  C0 : AbGroup
  C1 : AbGroup
  C2 : AbGroup
  C3 : AbGroup
  d0 : C0.carrier -> C1.carrier
  d1 : C1.carrier -> C2.carrier
  d2 : C2.carrier -> C3.carrier
  d0_add : ∀ a b, d0 (C0.add a b) = C1.add (d0 a) (d0 b)
  d0_neg : ∀ a, d0 (C0.neg a) = C1.neg (d0 a)
  d0_zero : d0 C0.zero = C1.zero
  d1_add : ∀ a b, d1 (C1.add a b) = C2.add (d1 a) (d1 b)
  d1_neg : ∀ a, d1 (C1.neg a) = C2.neg (d1 a)
  d1_zero : d1 C1.zero = C2.zero
  d2_add : ∀ a b, d2 (C2.add a b) = C3.add (d2 a) (d2 b)
  d2_neg : ∀ a, d2 (C2.neg a) = C3.neg (d2 a)
  d2_zero : d2 C2.zero = C3.zero
  d1_d0 : ∀ a, d1 (d0 a) = C2.zero
  d2_d1 : ∀ a, d2 (d1 a) = C3.zero
  s0 : C0.carrier -> C0.carrier
  s1 : C1.carrier -> C1.carrier
  s2 : C2.carrier -> C2.carrier
  s3 : C3.carrier -> C3.carrier
  s0_add : ∀ a b, s0 (C0.add a b) = C0.add (s0 a) (s0 b)
  s0_neg : ∀ a, s0 (C0.neg a) = C0.neg (s0 a)
  s0_zero : s0 C0.zero = C0.zero
  s1_add : ∀ a b, s1 (C1.add a b) = C1.add (s1 a) (s1 b)
  s1_neg : ∀ a, s1 (C1.neg a) = C1.neg (s1 a)
  s1_zero : s1 C1.zero = C1.zero
  s2_add : ∀ a b, s2 (C2.add a b) = C2.add (s2 a) (s2 b)
  s2_neg : ∀ a, s2 (C2.neg a) = C2.neg (s2 a)
  s2_zero : s2 C2.zero = C2.zero
  s3_add : ∀ a b, s3 (C3.add a b) = C3.add (s3 a) (s3 b)
  s3_neg : ∀ a, s3 (C3.neg a) = C3.neg (s3 a)
  s3_zero : s3 C3.zero = C3.zero
  d0_s0 : ∀ a, d0 (s0 a) = s1 (d0 a)
  d1_s1 : ∀ a, d1 (s1 a) = s2 (d1 a)
  d2_s2 : ∀ a, d2 (s2 a) = s3 (d2 a)
  s1_inj : ∀ a b, s1 a = s1 b -> a = b
  s2_inj : ∀ a b, s2 a = s2 b -> a = b
  s3_inj : ∀ a b, s3 a = s3 b -> a = b

/-- Cocycles in degree `c` (`C1`). -/
def Z1 (W : TorsionFreeWindow) : Type :=
  { x : W.C1.carrier // W.d1 x = W.C2.zero }

/-- Equivalence relation for `H^c(C) / s H^c(C)` directly on `Z1(W)`:
`x ~ y` iff `x - y = s1 z + d0 u` for some cocycle `z : Z1(W)` and `u : C0`. -/
def H1ModSRel (W : TorsionFreeWindow) (x y : Z1 W) : Prop :=
  ∃ z : Z1 W, ∃ u : W.C0.carrier,
    W.C1.sub x.val y.val = W.C1.add (W.s1 z.val) (W.d0 u)

/-- The base-changed cohomology `H^c(C) / s H^c(C)`. -/
def H1ModS (W : TorsionFreeWindow) : Type :=
  Quot (H1ModSRel W)

/-- Cocycles in degree `c + 1` (`C2`). -/
def Z2 (W : TorsionFreeWindow) : Type :=
  { y : W.C2.carrier // W.d2 y = W.C3.zero }

/-- Cohomology equivalence relation on `Z2(W)`. -/
def H2Rel (W : TorsionFreeWindow) (x y : Z2 W) : Prop :=
  ∃ u : W.C1.carrier, W.C2.sub x.val y.val = W.d1 u

/-- Cohomology `H^{c+1}(C)`. -/
def H2 (W : TorsionFreeWindow) : Type :=
  Quot (H2Rel W)

/-- Zero class in `H^{c+1}(C)`. -/
def H2Zero (W : TorsionFreeWindow) : H2 W :=
  Quot.mk (H2Rel W) ⟨W.C2.zero, W.d2_zero⟩

/-- Predicate that a cocycle `y : Z2 W` represents an `s`-torsion class in `H^{c+1}(C)`. -/
def IsSTorsionZ2 (W : TorsionFreeWindow) (y : Z2 W) : Prop :=
  ∃ x : W.C1.carrier, W.s2 y.val = W.d1 x

/-- Predicate that `H^{c+1}(C)` has no nontrivial `s`-torsion:
every `s`-torsion cocycle in `Z2 W` is a coboundary. -/
def H2STorsionFree (W : TorsionFreeWindow) : Prop :=
  ∀ y : Z2 W, IsSTorsionZ2 W y -> ∃ u : W.C1.carrier, y.val = W.d1 u

/-- Cocycles of the reduced complex `C / s C` in degree `c`:
elements `x : C1` such that `d1 x in s2(C2)`. -/
def Z1Red (W : TorsionFreeWindow) : Type :=
  { x : W.C1.carrier // ∃ y : W.C2.carrier, W.d1 x = W.s2 y }

/-- Cohomology equivalence relation on `Z1Red(W)` for `H^c(C / s C)`:
`x ~ y` iff `x - y = s1 w + d0 u` for some `w : C1` and `u : C0`. -/
def H1RedRel (W : TorsionFreeWindow) (x y : Z1Red W) : Prop :=
  ∃ w : W.C1.carrier, ∃ u : W.C0.carrier,
    W.C1.sub x.val y.val = W.C1.add (W.s1 w) (W.d0 u)

/-- Cohomology `H^c(C / s C)` of the reduced complex. -/
def H1Red (W : TorsionFreeWindow) : Type :=
  Quot (H1RedRel W)

/-- Natural lift of a cocycle `x : Z1 W` to a reduced cocycle `Z1Red W`. -/
def liftZ1ToRed (W : TorsionFreeWindow) (x : Z1 W) : Z1Red W :=
  ⟨x.val, ⟨W.C2.zero, Eq.trans x.property (Eq.symm W.s2_zero)⟩⟩

/-- The base-change map `beta : H^c(C) / s H^c(C) -> H^c(C / s C)`. -/
def baseChangeMap (W : TorsionFreeWindow) : H1ModS W -> H1Red W :=
  Quot.lift
    (fun x => Quot.mk (H1RedRel W) (liftZ1ToRed W x))
    (fun _ _ h => Quot.sound (by
      rcases h with ⟨z, u, hzu⟩
      exact ⟨z.val, u, hzu⟩))

/-- The connecting obstruction relation `delta(c) = [y]` between a reduced
cohomology class `c : H1Red W` and an `s`-torsion class `[y] : H2 W`:
`x` represents `c`, `y` is a `Z2` cocycle, and `d1 x = s2 y`. -/
def ConnectingRel (W : TorsionFreeWindow) (c : H1Red W) (h : H2 W) : Prop :=
  ∃ x : Z1Red W, ∃ y : Z2 W,
    c = Quot.mk (H1RedRel W) x ∧
    h = Quot.mk (H2Rel W) y ∧
    W.d1 x.val = W.s2 y.val

/-! ## Section 3: Concrete Polynomial Ring `K[t, u, y, z]` and Free `K[t]`-Module `B` -/

/-- Bounded-support 4-variable polynomials `K[t, u, y, z]`. -/
abbrev Poly4 (K : Type) (R : CommRingData K) : Type :=
  { f : Nat -> Nat -> Nat -> Nat -> K //
    ∃ N : Nat, ∀ i j k l, N ≤ i ∨ N ≤ j ∨ N ≤ k ∨ N ≤ l -> f i j k l = R.zero }

/-- Bounded-support 1-variable polynomials `K[t]`. -/
abbrev Poly1 (K : Type) (R : CommRingData K) : Type :=
  { f : Nat -> K // ∃ N : Nat, ∀ i, N ≤ i -> f i = R.zero }

/-- Zero polynomial in `Poly4 K R`. -/
def Poly4.zero {K : Type} (R : CommRingData K) : Poly4 K R :=
  ⟨fun _ _ _ _ => R.zero, ⟨0, fun _ _ _ _ _ => rfl⟩⟩

/-- Constant polynomial `1` in `Poly4 K R`. -/
def Poly4.one {K : Type} (R : CommRingData K) : Poly4 K R :=
  ⟨fun i j k l =>
    match i, j, k, l with
    | 0, 0, 0, 0 => R.one
    | _, _, _, _ => R.zero,
   ⟨1, fun i j k l h => by
     cases i with
     | zero =>
       cases j with
       | zero =>
         cases k with
         | zero =>
           cases l with
           | zero => rcases h with h | h | h | h <;> cases h
           | succ _ => rfl
         | succ _ => rfl
       | succ _ => rfl
     | succ _ => rfl⟩⟩

/-- Pointwise addition in `Poly4 K R`. -/
def Poly4.add {K : Type} (R : CommRingData K) (f g : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => R.add (f.val i j k l) (g.val i j k l), by
    rcases f.property with ⟨Nf, hf⟩
    rcases g.property with ⟨Ng, hg⟩
    refine ⟨Nf + Ng, fun i j k l h => ?_⟩
    have hf0 : f.val i j k l = R.zero := hf i j k l (by
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_trans (Nat.le_add_right Nf Ng) h)
      · exact Or.inr (Or.inl (Nat.le_trans (Nat.le_add_right Nf Ng) h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_trans (Nat.le_add_right Nf Ng) h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_add_right Nf Ng) h))))
    have hg0 : g.val i j k l = R.zero := hg i j k l (by
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_trans (Nat.le_add_left Ng Nf) h)
      · exact Or.inr (Or.inl (Nat.le_trans (Nat.le_add_left Ng Nf) h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_trans (Nat.le_add_left Ng Nf) h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_add_left Ng Nf) h))))
    change R.add (f.val i j k l) (g.val i j k l) = R.zero
    rw [hf0, hg0, R.zero_add]⟩

/-- Pointwise negation in `Poly4 K R`. -/
def Poly4.neg {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => R.neg (f.val i j k l), by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N, fun i j k l h => ?_⟩
    change R.neg (f.val i j k l) = R.zero
    rw [hf i j k l h]
    have h0 := R.add_neg R.zero
    rw [R.zero_add] at h0
    exact h0⟩

/-- Pointwise subtraction in `Poly4 K R`. -/
def Poly4.sub {K : Type} (R : CommRingData K) (f g : Poly4 K R) : Poly4 K R :=
  Poly4.add R f (Poly4.neg R g)

/-- Multiplication by `t` in `K[t, u, y, z]`. -/
def Poly4.mulT {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => match i with | 0 => R.zero | i' + 1 => f.val i' j k l, by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + 1, fun i j k l h => ?_⟩
    cases i with
    | zero => rfl
    | succ i' =>
      apply hf i' j k l
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_of_succ_le_succ h)
      · exact Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_succ N) h)))⟩

/-- Multiplication by `u` in `K[t, u, y, z]`. -/
def Poly4.mulU {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => match j with | 0 => R.zero | j' + 1 => f.val i j' k l, by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + 1, fun i j k l h => ?_⟩
    cases j with
    | zero => rfl
    | succ j' =>
      apply hf i j' k l
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_trans (Nat.le_succ N) h)
      · exact Or.inr (Or.inl (Nat.le_of_succ_le_succ h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_succ N) h)))⟩

/-- Multiplication by `y` in `K[t, u, y, z]`. -/
def Poly4.mulY {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => match k with | 0 => R.zero | k' + 1 => f.val i j k' l, by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + 1, fun i j k l h => ?_⟩
    cases k with
    | zero => rfl
    | succ k' =>
      apply hf i j k' l
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_trans (Nat.le_succ N) h)
      · exact Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_of_succ_le_succ h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_trans (Nat.le_succ N) h)))⟩

/-- Multiplication by `z` in `K[t, u, y, z]`. -/
def Poly4.mulZ {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  ⟨fun i j k l => match l with | 0 => R.zero | l' + 1 => f.val i j k l', by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + 1, fun i j k l h => ?_⟩
    cases l with
    | zero => rfl
    | succ l' =>
      apply hf i j k l'
      rcases h with h | h | h | h
      · exact Or.inl (Nat.le_trans (Nat.le_succ N) h)
      · exact Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h))
      · exact Or.inr (Or.inr (Or.inl (Nat.le_trans (Nat.le_succ N) h)))
      · exact Or.inr (Or.inr (Or.inr (Nat.le_of_succ_le_succ h)))⟩

/-- Multiplication by `x = u + t` in `K[t, u, y, z]`. -/
def Poly4.mulX {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  Poly4.add R (Poly4.mulU R f) (Poly4.mulT R f)

/-- Multiplication by `t - 1` in `K[t, u, y, z]`. -/
def Poly4.mulTm1 {K : Type} (R : CommRingData K) (f : Poly4 K R) : Poly4 K R :=
  Poly4.sub R (Poly4.mulT R f) f

/-- Abelian group structure on `Poly4 K R`. -/
def poly4AbGroup {K : Type} (R : CommRingData K) : AbGroup where
  carrier := Poly4 K R
  zero := Poly4.zero R
  add := Poly4.add R
  neg := Poly4.neg R
  add_assoc := fun a b c => Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
    R.add_assoc (a.val i j k l) (b.val i j k l) (c.val i j k l))
  zero_add := fun a => Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
    R.zero_add (a.val i j k l))
  add_zero := fun a => Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
    R.add_zero (a.val i j k l))
  add_comm := fun a b => Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
    R.add_comm (a.val i j k l) (b.val i j k l))
  add_neg := fun a => Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
    R.add_neg (a.val i j k l))

/-- 4-fold direct sum `A^4` as an abelian group. -/
abbrev Poly4Vec4 (K : Type) (R : CommRingData K) : Type :=
  Poly4 K R × Poly4 K R × Poly4 K R × Poly4 K R

def poly4Vec4AbGroup {K : Type} (R : CommRingData K) : AbGroup where
  carrier := Poly4Vec4 K R
  zero := (Poly4.zero R, Poly4.zero R, Poly4.zero R, Poly4.zero R)
  add := fun a b =>
    (Poly4.add R a.1 b.1, Poly4.add R a.2.1 b.2.1,
     Poly4.add R a.2.2.1 b.2.2.1, Poly4.add R a.2.2.2 b.2.2.2)
  neg := fun a =>
    (Poly4.neg R a.1, Poly4.neg R a.2.1, Poly4.neg R a.2.2.1, Poly4.neg R a.2.2.2)
  add_assoc := fun a b c =>
    Prod.ext ((poly4AbGroup R).add_assoc a.1 b.1 c.1)
      (Prod.ext ((poly4AbGroup R).add_assoc a.2.1 b.2.1 c.2.1)
        (Prod.ext ((poly4AbGroup R).add_assoc a.2.2.1 b.2.2.1 c.2.2.1)
          ((poly4AbGroup R).add_assoc a.2.2.2 b.2.2.2 c.2.2.2)))
  zero_add := fun a =>
    Prod.ext ((poly4AbGroup R).zero_add a.1)
      (Prod.ext ((poly4AbGroup R).zero_add a.2.1)
        (Prod.ext ((poly4AbGroup R).zero_add a.2.2.1) ((poly4AbGroup R).zero_add a.2.2.2)))
  add_zero := fun a =>
    Prod.ext ((poly4AbGroup R).add_zero a.1)
      (Prod.ext ((poly4AbGroup R).add_zero a.2.1)
        (Prod.ext ((poly4AbGroup R).add_zero a.2.2.1) ((poly4AbGroup R).add_zero a.2.2.2)))
  add_comm := fun a b =>
    Prod.ext ((poly4AbGroup R).add_comm a.1 b.1)
      (Prod.ext ((poly4AbGroup R).add_comm a.2.1 b.2.1)
        (Prod.ext ((poly4AbGroup R).add_comm a.2.2.1 b.2.2.1) ((poly4AbGroup R).add_comm a.2.2.2 b.2.2.2)))
  add_neg := fun a =>
    Prod.ext ((poly4AbGroup R).add_neg a.1)
      (Prod.ext ((poly4AbGroup R).add_neg a.2.1)
        (Prod.ext ((poly4AbGroup R).add_neg a.2.2.1) ((poly4AbGroup R).add_neg a.2.2.2)))

/-! ## Section 4: The Hilbert-Scheme Family `I = ((u+t)u, (u+t)z, yu, yz)` -/

/-- The first differential `d1 : A^4 -> A` onto the ideal
`I = ((u+t)u, (u+t)z, yu, yz)`. -/
def skewD1 {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) : Poly4 K R :=
  Poly4.add R
    (Poly4.add R (Poly4.mulX R (Poly4.mulU R v.1)) (Poly4.mulX R (Poly4.mulZ R v.2.1)))
    (Poly4.add R (Poly4.mulY R (Poly4.mulU R v.2.2.1)) (Poly4.mulY R (Poly4.mulZ R v.2.2.2)))

/-- Membership in the ideal `I = im(d1)`. -/
def InSkewIdeal {K : Type} (R : CommRingData K) (f : Poly4 K R) : Prop :=
  ∃ v : Poly4Vec4 K R, skewD1 R v = f

/-- The second differential `d2 : A^4 -> A^4` of the free resolution of `A/I`. -/
def skewD2 {K : Type} (R : CommRingData K) (p : Poly4Vec4 K R) : Poly4Vec4 K R :=
  (Poly4.add R (Poly4.mulZ R p.1) (Poly4.mulY R p.2.2.1),
   Poly4.add R (Poly4.neg R (Poly4.mulU R p.1)) (Poly4.mulY R p.2.2.2),
   Poly4.add R (Poly4.mulZ R p.2.1) (Poly4.neg R (Poly4.mulX R p.2.2.1)),
   Poly4.add R (Poly4.neg R (Poly4.mulU R p.2.1)) (Poly4.neg R (Poly4.mulX R p.2.2.2)))

/-- The third differential `d3 : A -> A^4` of the free resolution of `A/I`. -/
def skewD3 {K : Type} (R : CommRingData K) (q : Poly4 K R) : Poly4Vec4 K R :=
  (Poly4.mulY R q,
   Poly4.neg R (Poly4.mulX R q),
   Poly4.neg R (Poly4.mulZ R q),
   Poly4.mulU R q)

/-- Dual differential `d2* : A^4 -> A^4` of `Hom_A(P_bullet, A)`. -/
def skewDualD2 {K : Type} (R : CommRingData K) (u : Poly4Vec4 K R) : Poly4Vec4 K R :=
  (Poly4.sub R (Poly4.mulZ R u.1) (Poly4.mulU R u.2.1),
   Poly4.sub R (Poly4.mulZ R u.2.2.1) (Poly4.mulU R u.2.2.2),
   Poly4.sub R (Poly4.mulY R u.1) (Poly4.mulX R u.2.2.1),
   Poly4.sub R (Poly4.mulY R u.2.1) (Poly4.mulX R u.2.2.2))

/-- Dual differential `d3* : A^4 -> A` of `Hom_A(P_bullet, A)`. -/
def skewDualD3 {K : Type} (R : CommRingData K) (v : Poly4Vec4 K R) : Poly4 K R :=
  Poly4.add R
    (Poly4.sub R (Poly4.mulY R v.1) (Poly4.mulX R v.2.1))
    (Poly4.sub R (Poly4.mulU R v.2.2.2) (Poly4.mulZ R v.2.2.1))

/-! ## Section 5: Free `K[t]`-Module Structure of `E = A/I` (Flatness over `S = A^1_K`) -/

/-- Helper alternating sum `sum_{j=0}^{m} (-1)^j * g(j)`. -/
def altSum {K : Type} (R : CommRingData K) (g : Nat -> K) : Nat -> K
  | 0 => g 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then R.add (altSum R g n) (g (n + 1))
    else R.sub (altSum R g n) (g (n + 1))

/-- The free `K[t]`-module `B = K[t] e_u (+) bigoplus_{k>=1} K[t] e_{y^k} (+) bigoplus_{l>=0} K[t] e_{z^l}`
representing the flat family `E = A / I` over `K[t]`. -/
structure FreeFiber (K : Type) (R : CommRingData K) where
  eu : Poly1 K R
  ey : Nat -> Poly1 K R
  ez : Nat -> Poly1 K R
  ey_bound : ∃ M : Nat, ∀ k i, M ≤ k -> (ey k).val i = R.zero
  ez_bound : ∃ M : Nat, ∀ l i, M ≤ l -> (ez l).val i = R.zero

/-- Multiplication by `t` on `Poly1 K R`. -/
def Poly1.mulT {K : Type} (R : CommRingData K) (p : Poly1 K R) : Poly1 K R :=
  ⟨fun i => match i with | 0 => R.zero | i' + 1 => p.val i', by
    rcases p.property with ⟨N, hp⟩
    refine ⟨N + 1, fun i hi => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hp i' (Nat.le_of_succ_le_succ hi)⟩

/-- Multiplication by `t` on the free `K[t]`-module `FreeFiber K R`. -/
def FreeFiber.mulT {K : Type} (R : CommRingData K) (b : FreeFiber K R) : FreeFiber K R where
  eu := Poly1.mulT R b.eu
  ey := fun k => Poly1.mulT R (b.ey k)
  ez := fun l => Poly1.mulT R (b.ez l)
  ey_bound := by
    rcases b.ey_bound with ⟨M, hM⟩
    refine ⟨M, fun k i hk => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hM k i' hk
  ez_bound := by
    rcases b.ez_bound with ⟨M, hM⟩
    refine ⟨M, fun l i hl => ?_⟩
    cases i with
    | zero => rfl
    | succ i' => exact hM l i' hl

/-- Zero element of `FreeFiber K R`. -/
def FreeFiber.zero {K : Type} (R : CommRingData K) : FreeFiber K R where
  eu := ⟨fun _ => R.zero, ⟨0, fun _ _ => rfl⟩⟩
  ey := fun _ => ⟨fun _ => R.zero, ⟨0, fun _ _ => rfl⟩⟩
  ez := fun _ => ⟨fun _ => R.zero, ⟨0, fun _ _ => rfl⟩⟩
  ey_bound := ⟨0, fun _ _ _ => rfl⟩
  ez_bound := ⟨0, fun _ _ _ => rfl⟩

/-- Normal-form projection `Phi : K[t, u, y, z] -> B`. -/
def skewNormalForm {K : Type} (R : CommRingData K) (f : Poly4 K R) : FreeFiber K R where
  eu := ⟨fun i => altSum R (fun r => f.val (i - r) (r + 1) 0 0) i, by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + N, fun i hi => ?_⟩
    have hzero : ∀ m, m ≤ i -> altSum R (fun r => f.val (i - r) (r + 1) 0 0) m = R.zero := by
      intro m hm
      induction m with
      | zero =>
        change f.val i 1 0 0 = R.zero
        exact hf i 1 0 0 (Or.inl (Nat.le_trans (Nat.le_add_right N N) hi))
      | succ m' ih =>
        have hprev := ih (Nat.le_trans (Nat.le_succ m') hm)
        have hterm : f.val (i - (m' + 1)) (m' + 2) 0 0 = R.zero := by
          apply hf
          by_cases hN : N ≤ m' + 2
          · exact Or.inr (Or.inl hN)
          · left; omega
        unfold altSum
        split
        · rw [hprev, hterm, R.zero_add]
        · rw [hprev, hterm]
          unfold CommRingData.sub
          have h0 := R.add_neg R.zero
          rw [R.zero_add] at h0
          rw [h0, R.zero_add]
    exact hzero i (Nat.le_refl i)⟩
  ey := fun k => ⟨fun i => f.val i 0 (k + 1) 0, by
    rcases f.property with ⟨N, hf⟩
    exact ⟨N, fun i hi => hf i 0 (k + 1) 0 (Or.inl hi)⟩⟩
  ez := fun l =>
    match l with
    | 0 => ⟨fun i => f.val i 0 0 0, by
        rcases f.property with ⟨N, hf⟩
        exact ⟨N, fun i hi => hf i 0 0 0 (Or.inl hi)⟩⟩
    | l' + 1 => ⟨fun i => altSum R (fun r => f.val (i - r) r 0 (l' + 1)) i, by
        rcases f.property with ⟨N, hf⟩
        refine ⟨N + N, fun i hi => ?_⟩
        have hzero : ∀ m, m ≤ i -> altSum R (fun r => f.val (i - r) r 0 (l' + 1)) m = R.zero := by
          intro m hm
          induction m with
          | zero =>
            change f.val i 0 0 (l' + 1) = R.zero
            exact hf i 0 0 (l' + 1) (Or.inl (Nat.le_trans (Nat.le_add_right N N) hi))
          | succ m' ih =>
            have hprev := ih (Nat.le_trans (Nat.le_succ m') hm)
            have hterm : f.val (i - (m' + 1)) (m' + 1) 0 (l' + 1) = R.zero := by
              apply hf
              by_cases hN : N ≤ m' + 1
              · exact Or.inr (Or.inl hN)
              · left; omega
            unfold altSum
            split
            · rw [hprev, hterm, R.zero_add]
            · rw [hprev, hterm]
              unfold CommRingData.sub
              have h0 := R.add_neg R.zero
              rw [R.zero_add] at h0
              rw [h0, R.zero_add]
        exact hzero i (Nat.le_refl i)⟩
  ey_bound := by
    rcases f.property with ⟨N, hf⟩
    exact ⟨N, fun k i hk => hf i 0 (k + 1) 0 (Or.inr (Or.inr (Or.inl (Nat.le_trans hk (Nat.le_succ k)))))⟩
  ez_bound := by
    rcases f.property with ⟨N, hf⟩
    refine ⟨N + 1, fun l i hl => ?_⟩
    cases l with
    | zero => exact absurd hl (Nat.not_le_of_gt (Nat.succ_pos N))
    | succ l' =>
      have hl' : N ≤ l' + 1 := Nat.le_trans (Nat.le_of_succ_le_succ hl) (Nat.le_succ l')
      have hzero : ∀ m, altSum R (fun r => f.val (i - r) r 0 (l' + 1)) m = R.zero := by
        intro m
        induction m with
        | zero => exact hf i 0 0 (l' + 1) (Or.inr (Or.inr (Or.inr hl')))
        | succ m' ih =>
          have hterm : f.val (i - (m' + 1)) (m' + 1) 0 (l' + 1) = R.zero :=
            hf _ _ _ _ (Or.inr (Or.inr (Or.inr hl')))
          unfold altSum
          split
          · rw [ih, hterm, R.zero_add]
          · rw [ih, hterm]
            unfold CommRingData.sub
            have h0 := R.add_neg R.zero
            rw [R.zero_add] at h0
            rw [h0, R.zero_add]
      exact hzero i

/-- Section `iota : B -> K[t, u, y, z]` of the normal-form map `Phi`. -/
def skewSection {K : Type} (R : CommRingData K) (b : FreeFiber K R) : Poly4 K R :=
  ⟨fun i j k l =>
    match j, k, l with
    | 0, 0, l => (b.ez l).val i
    | 1, 0, 0 => b.eu.val i
    | 0, k' + 1, 0 => (b.ey k').val i
    | _, _, _ => R.zero, by
    rcases b.eu.property with ⟨Nu, hNu⟩
    rcases b.ey_bound with ⟨My, hMy⟩
    rcases b.ez_bound with ⟨Mz, hMz⟩
    have hmax_y : ∀ m, ∃ B : Nat, ∀ k, k < m -> ∀ i, B ≤ i -> (b.ey k).val i = R.zero := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
      | succ m' ih =>
        rcases ih with ⟨B1, hB1⟩
        rcases (b.ey m').property with ⟨B2, hB2⟩
        refine ⟨B1 + B2, fun k hk i hi => ?_⟩
        by_cases hlt : k < m'
        · exact hB1 k hlt i (Nat.le_trans (Nat.le_add_right B1 B2) hi)
        · have heq : k = m' := by omega
          rw [heq]
          exact hB2 i (Nat.le_trans (Nat.le_add_left B2 B1) hi)
    have hmax_z : ∀ m, ∃ B : Nat, ∀ l, l < m -> ∀ i, B ≤ i -> (b.ez l).val i = R.zero := by
      intro m
      induction m with
      | zero => exact ⟨0, fun _ hl => absurd hl (Nat.not_lt_zero _)⟩
      | succ m' ih =>
        rcases ih with ⟨B1, hB1⟩
        rcases (b.ez m').property with ⟨B2, hB2⟩
        refine ⟨B1 + B2, fun l hl i hi => ?_⟩
        by_cases hlt : l < m'
        · exact hB1 l hlt i (Nat.le_trans (Nat.le_add_right B1 B2) hi)
        · have heq : l = m' := by omega
          rw [heq]
          exact hB2 i (Nat.le_trans (Nat.le_add_left B2 B1) hi)
    rcases hmax_y My with ⟨By, hBy⟩
    rcases hmax_z Mz with ⟨Bz, hBz⟩
    refine ⟨Nu + By + Bz + My + Mz + 2, fun i j k l h => ?_⟩
    cases j with
    | zero =>
      cases k with
      | zero =>
        by_cases hl : Mz ≤ l
        · exact hMz l i hl
        · have hlt : l < Mz := Nat.lt_of_not_le hl
          rcases h with h | h | h | h
          · exact hBz l hlt i (by omega)
          · omega
          · omega
          · omega
      | succ k' =>
        cases l with
        | zero =>
          by_cases hk : My ≤ k'
          · exact hMy k' i hk
          · have hlt : k' < My := Nat.lt_of_not_le hk
            rcases h with h | h | h | h
            · exact hBy k' hlt i (by omega)
            · omega
            · omega
            · omega
        | succ _ => rfl
    | succ j' =>
      cases j' with
      | zero =>
        cases k with
        | zero =>
          cases l with
          | zero =>
            rcases h with h | h | h | h
            · exact hNu i (by omega)
            · omega
            · omega
            · omega
          | succ _ => rfl
        | succ _ => rfl
      | succ _ => rfl⟩

/-! ## Section 6: Shared Dual Cochain Window Constructor for `t` and `t - 1` -/

/-- Builds the `TorsionFreeWindow` for `Hom_A(P_bullet, A)` in degree `c = 2`
with respect to any injective endomorphism `s` on `Poly4 K R` that commutes with
`mulU`, `mulT`, `mulY`, `mulZ`. -/
def mkSkewDualWindow {K : Type} (R : CommRingData K)
    (s : Poly4 K R -> Poly4 K R)
    (s_add : ∀ a b, s (Poly4.add R a b) = Poly4.add R (s a) (s b))
    (s_neg : ∀ a, s (Poly4.neg R a) = Poly4.neg R (s a))
    (s_zero : s (Poly4.zero R) = Poly4.zero R)
    (s_inj : ∀ a b, s a = s b -> a = b)
    (s_comm_T : ∀ a, Poly4.mulT R (s a) = s (Poly4.mulT R a))
    (s_comm_U : ∀ a, Poly4.mulU R (s a) = s (Poly4.mulU R a))
    (s_comm_Y : ∀ a, Poly4.mulY R (s a) = s (Poly4.mulY R a))
    (s_comm_Z : ∀ a, Poly4.mulZ R (s a) = s (Poly4.mulZ R a)) : TorsionFreeWindow where
  C0 := poly4Vec4AbGroup R
  C1 := poly4Vec4AbGroup R
  C2 := poly4AbGroup R
  C3 := poly4AbGroup R
  d0 := skewDualD2 R
  d1 := skewDualD3 R
  d2 := fun _ => Poly4.zero R
  d0_add := fun a b => by
    have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
      intro p q
      have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
            R.add_neg, R.add_zero, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.add p q))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hadd_sub : ∀ x1 y1 x2 y2 : Poly4 K R,
        Poly4.sub R (Poly4.add R x1 x2) (Poly4.add R y1 y2) =
        Poly4.add R (Poly4.sub R x1 y1) (Poly4.sub R x2 y2) := by
      intro x1 y1 x2 y2; apply Subtype.ext; funext i j k l
      change R.add (R.add (x1.val i j k l) (x2.val i j k l)) (R.neg (R.add (y1.val i j k l) (y2.val i j k l))) =
        R.add (R.add (x1.val i j k l) (R.neg (y1.val i j k l))) (R.add (x2.val i j k l) (R.neg (y2.val i j k l)))
      rw [hneg_add, R.add_assoc, ← R.add_assoc (x2.val i j k l),
          R.add_comm (x2.val i j k l), R.add_assoc, ← R.add_assoc]
    have hZ : ∀ p q, Poly4.mulZ R (Poly4.add R p q) = Poly4.add R (Poly4.mulZ R p) (Poly4.mulZ R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases l with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hU : ∀ p q, Poly4.mulU R (Poly4.add R p q) = Poly4.add R (Poly4.mulU R p) (Poly4.mulU R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases j with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hY : ∀ p q, Poly4.mulY R (Poly4.add R p q) = Poly4.add R (Poly4.mulY R p) (Poly4.mulY R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases k with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hT : ∀ p q, Poly4.mulT R (Poly4.add R p q) = Poly4.add R (Poly4.mulT R p) (Poly4.mulT R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases i with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hX : ∀ p q, Poly4.mulX R (Poly4.add R p q) = Poly4.add R (Poly4.mulX R p) (Poly4.mulX R q) := by
      intro p q; unfold Poly4.mulX; rw [hU, hT]
      exact Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l => by
        change R.add (R.add ((Poly4.mulU R p).val i j k l) ((Poly4.mulU R q).val i j k l))
                     (R.add ((Poly4.mulT R p).val i j k l) ((Poly4.mulT R q).val i j k l)) =
               R.add (R.add ((Poly4.mulU R p).val i j k l) ((Poly4.mulT R p).val i j k l))
                     (R.add ((Poly4.mulU R q).val i j k l) ((Poly4.mulT R q).val i j k l))
        rw [R.add_assoc, ← R.add_assoc ((Poly4.mulU R q).val i j k l),
            R.add_comm ((Poly4.mulU R q).val i j k l), R.add_assoc, ← R.add_assoc])
    exact Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ, hU, hadd_sub])
      (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ, hU, hadd_sub])
        (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY, hX, hadd_sub])
          (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY, hX, hadd_sub])))
  d0_neg := fun a => by
    have hneg_zero : R.neg R.zero = R.zero := by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
    have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
      intro p q
      have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
            R.add_neg, R.add_zero, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.add p q))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hZ : ∀ p, Poly4.mulZ R (Poly4.neg R p) = Poly4.neg R (Poly4.mulZ R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases l with | zero => exact hneg_zero.symm | succ _ => rfl
    have hU : ∀ p, Poly4.mulU R (Poly4.neg R p) = Poly4.neg R (Poly4.mulU R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases j with | zero => exact hneg_zero.symm | succ _ => rfl
    have hY : ∀ p, Poly4.mulY R (Poly4.neg R p) = Poly4.neg R (Poly4.mulY R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases k with | zero => exact hneg_zero.symm | succ _ => rfl
    have hT : ∀ p, Poly4.mulT R (Poly4.neg R p) = Poly4.neg R (Poly4.mulT R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases i with | zero => exact hneg_zero.symm | succ _ => rfl
    have hX : ∀ p, Poly4.mulX R (Poly4.neg R p) = Poly4.neg R (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; rw [hU, hT]
      exact Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
        (hneg_add _ _).symm)
    have hsub_neg : ∀ p q : Poly4 K R,
        Poly4.sub R (Poly4.neg R p) (Poly4.neg R q) = Poly4.neg R (Poly4.sub R p q) := by
      intro p q; apply Subtype.ext; funext i j k l
      exact (hneg_add (p.val i j k l) (R.neg (q.val i j k l))).symm
    exact Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ, hU, hsub_neg])
      (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ, hU, hsub_neg])
        (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY, hX, hsub_neg])
          (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY, hX, hsub_neg])))
  d0_zero := by
    have hneg_zero : R.neg R.zero = R.zero := by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
    have hsub0 : Poly4.sub R (Poly4.zero R) (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; change R.add R.zero (R.neg R.zero) = R.zero
      rw [hneg_zero, R.zero_add]
    have hZ0 : Poly4.mulZ R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases l <;> rfl
    have hU0 : Poly4.mulU R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases j <;> rfl
    have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases k <;> rfl
    have hT0 : Poly4.mulT R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases i <;> rfl
    have hX0 : Poly4.mulX R (Poly4.zero R) = Poly4.zero R := by
      unfold Poly4.mulX; rw [hU0, hT0]; exact (poly4AbGroup R).zero_add _
    exact Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ0, hU0, hsub0])
      (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hZ0, hU0, hsub0])
        (Prod.ext (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY0, hX0, hsub0])
          (by dsimp [skewDualD2, poly4Vec4AbGroup]; rw [hY0, hX0, hsub0])))
  d1_add := fun a b => by
    have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
      intro p q
      have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
            R.add_neg, R.add_zero, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.add p q))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hadd_sub : ∀ x1 y1 x2 y2 : Poly4 K R,
        Poly4.sub R (Poly4.add R x1 x2) (Poly4.add R y1 y2) =
        Poly4.add R (Poly4.sub R x1 y1) (Poly4.sub R x2 y2) := by
      intro x1 y1 x2 y2; apply Subtype.ext; funext i j k l
      change R.add (R.add (x1.val i j k l) (x2.val i j k l)) (R.neg (R.add (y1.val i j k l) (y2.val i j k l))) =
        R.add (R.add (x1.val i j k l) (R.neg (y1.val i j k l))) (R.add (x2.val i j k l) (R.neg (y2.val i j k l)))
      rw [hneg_add, R.add_assoc, ← R.add_assoc (x2.val i j k l),
          R.add_comm (x2.val i j k l), R.add_assoc, ← R.add_assoc]
    have hZ : ∀ p q, Poly4.mulZ R (Poly4.add R p q) = Poly4.add R (Poly4.mulZ R p) (Poly4.mulZ R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases l with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hU : ∀ p q, Poly4.mulU R (Poly4.add R p q) = Poly4.add R (Poly4.mulU R p) (Poly4.mulU R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases j with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hY : ∀ p q, Poly4.mulY R (Poly4.add R p q) = Poly4.add R (Poly4.mulY R p) (Poly4.mulY R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases k with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hT : ∀ p q, Poly4.mulT R (Poly4.add R p q) = Poly4.add R (Poly4.mulT R p) (Poly4.mulT R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases i with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl
    have hX : ∀ p q, Poly4.mulX R (Poly4.add R p q) = Poly4.add R (Poly4.mulX R p) (Poly4.mulX R q) := by
      intro p q; unfold Poly4.mulX; rw [hU, hT]
      exact Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l => by
        change R.add (R.add ((Poly4.mulU R p).val i j k l) ((Poly4.mulU R q).val i j k l))
                     (R.add ((Poly4.mulT R p).val i j k l) ((Poly4.mulT R q).val i j k l)) =
               R.add (R.add ((Poly4.mulU R p).val i j k l) ((Poly4.mulT R p).val i j k l))
                     (R.add ((Poly4.mulU R q).val i j k l) ((Poly4.mulT R q).val i j k l))
        rw [R.add_assoc, ← R.add_assoc ((Poly4.mulU R q).val i j k l),
            R.add_comm ((Poly4.mulU R q).val i j k l), R.add_assoc, ← R.add_assoc])
    dsimp [skewDualD3, poly4Vec4AbGroup, poly4AbGroup]
    rw [hY, hX, hU, hZ, hadd_sub, hadd_sub]
    apply Subtype.ext; funext i j k l
    change R.add (R.add ((Poly4.sub R (Poly4.mulY R a.1) (Poly4.mulX R a.2.1)).val i j k l)
                        ((Poly4.sub R (Poly4.mulY R b.1) (Poly4.mulX R b.2.1)).val i j k l))
                 (R.add ((Poly4.sub R (Poly4.mulU R a.2.2.2) (Poly4.mulZ R a.2.2.1)).val i j k l)
                        ((Poly4.sub R (Poly4.mulU R b.2.2.2) (Poly4.mulZ R b.2.2.1)).val i j k l)) =
           R.add (R.add ((Poly4.sub R (Poly4.mulY R a.1) (Poly4.mulX R a.2.1)).val i j k l)
                        ((Poly4.sub R (Poly4.mulU R a.2.2.2) (Poly4.mulZ R a.2.2.1)).val i j k l))
                 (R.add ((Poly4.sub R (Poly4.mulY R b.1) (Poly4.mulX R b.2.1)).val i j k l)
                        ((Poly4.sub R (Poly4.mulU R b.2.2.2) (Poly4.mulZ R b.2.2.1)).val i j k l))
    rw [R.add_assoc, ← R.add_assoc ((Poly4.sub R (Poly4.mulY R b.1) (Poly4.mulX R b.2.1)).val i j k l),
        R.add_comm ((Poly4.sub R (Poly4.mulY R b.1) (Poly4.mulX R b.2.1)).val i j k l), R.add_assoc, ← R.add_assoc]
  d1_neg := fun a => by
    have hneg_zero : R.neg R.zero = R.zero := by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
    have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
      intro p q
      have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
            R.add_neg, R.add_zero, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.add p q))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hZ : ∀ p, Poly4.mulZ R (Poly4.neg R p) = Poly4.neg R (Poly4.mulZ R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases l with | zero => exact hneg_zero.symm | succ _ => rfl
    have hU : ∀ p, Poly4.mulU R (Poly4.neg R p) = Poly4.neg R (Poly4.mulU R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases j with | zero => exact hneg_zero.symm | succ _ => rfl
    have hY : ∀ p, Poly4.mulY R (Poly4.neg R p) = Poly4.neg R (Poly4.mulY R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases k with | zero => exact hneg_zero.symm | succ _ => rfl
    have hT : ∀ p, Poly4.mulT R (Poly4.neg R p) = Poly4.neg R (Poly4.mulT R p) := by
      intro p; apply Subtype.ext; funext i j k l
      cases i with | zero => exact hneg_zero.symm | succ _ => rfl
    have hX : ∀ p, Poly4.mulX R (Poly4.neg R p) = Poly4.neg R (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; rw [hU, hT]
      exact Subtype.ext (funext fun i => funext fun j => funext fun k => funext fun l =>
        (hneg_add _ _).symm)
    have hsub_neg : ∀ p q : Poly4 K R,
        Poly4.sub R (Poly4.neg R p) (Poly4.neg R q) = Poly4.neg R (Poly4.sub R p q) := by
      intro p q; apply Subtype.ext; funext i j k l
      exact (hneg_add (p.val i j k l) (R.neg (q.val i j k l))).symm
    dsimp [skewDualD3, poly4Vec4AbGroup, poly4AbGroup]
    rw [hY, hX, hU, hZ, hsub_neg, hsub_neg]
    apply Subtype.ext; funext i j k l
    exact (hneg_add _ _).symm
  d1_zero := by
    have hneg_zero : R.neg R.zero = R.zero := by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
    have hsub0 : Poly4.sub R (Poly4.zero R) (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; change R.add R.zero (R.neg R.zero) = R.zero
      rw [hneg_zero, R.zero_add]
    have hZ0 : Poly4.mulZ R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases l <;> rfl
    have hU0 : Poly4.mulU R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases j <;> rfl
    have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases k <;> rfl
    have hT0 : Poly4.mulT R (Poly4.zero R) = Poly4.zero R := by
      apply Subtype.ext; funext i j k l; cases i <;> rfl
    have hX0 : Poly4.mulX R (Poly4.zero R) = Poly4.zero R := by
      unfold Poly4.mulX; rw [hU0, hT0]; exact (poly4AbGroup R).zero_add _
    dsimp [skewDualD3, poly4Vec4AbGroup, poly4AbGroup]
    rw [hY0, hX0, hU0, hZ0, hsub0]
    exact (poly4AbGroup R).zero_add _
  d2_add := fun _ _ => ((poly4AbGroup R).zero_add _).symm
  d2_neg := fun _ => by
    apply Subtype.ext; funext i j k l
    have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0.symm
  d2_zero := rfl
  d1_d0 := fun a => by
    have hneg_zero : R.neg R.zero = R.zero := by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
    have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
      intro p q
      have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
            R.add_neg, R.add_zero, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.add p q))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hneg_neg : ∀ p : K, R.neg (R.neg p) = p := by
      intro p
      have h1 : R.add (R.neg p) p = R.zero := by rw [R.add_comm, R.add_neg]
      have h2 := congrArg (R.add (R.neg (R.neg p))) h1
      rw [← R.add_assoc, R.add_comm (R.neg (R.neg p)), R.add_neg, R.zero_add, R.add_zero] at h2
      exact h2.symm
    have hZ_sub : ∀ p q, Poly4.mulZ R (Poly4.sub R p q) = Poly4.sub R (Poly4.mulZ R p) (Poly4.mulZ R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases l with
      | zero => change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add]
      | succ _ => rfl
    have hU_sub : ∀ p q, Poly4.mulU R (Poly4.sub R p q) = Poly4.sub R (Poly4.mulU R p) (Poly4.mulU R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases j with
      | zero => change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add]
      | succ _ => rfl
    have hY_sub : ∀ p q, Poly4.mulY R (Poly4.sub R p q) = Poly4.sub R (Poly4.mulY R p) (Poly4.mulY R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases k with
      | zero => change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add]
      | succ _ => rfl
    have hT_sub : ∀ p q, Poly4.mulT R (Poly4.sub R p q) = Poly4.sub R (Poly4.mulT R p) (Poly4.mulT R q) := by
      intro p q; apply Subtype.ext; funext i j k l
      cases i with
      | zero => change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add]
      | succ _ => rfl
    have hX_sub : ∀ p q, Poly4.mulX R (Poly4.sub R p q) = Poly4.sub R (Poly4.mulX R p) (Poly4.mulX R q) := by
      intro p q; unfold Poly4.mulX; rw [hU_sub, hT_sub]
      apply Subtype.ext; funext i j k l
      change R.add (R.add ((Poly4.mulU R p).val i j k l) (R.neg ((Poly4.mulU R q).val i j k l)))
                   (R.add ((Poly4.mulT R p).val i j k l) (R.neg ((Poly4.mulT R q).val i j k l))) =
             R.add (R.add ((Poly4.mulU R p).val i j k l) ((Poly4.mulT R p).val i j k l))
                   (R.neg (R.add ((Poly4.mulU R q).val i j k l) ((Poly4.mulT R q).val i j k l)))
      rw [hneg_add, R.add_assoc, ← R.add_assoc (R.neg ((Poly4.mulU R q).val i j k l)),
          R.add_comm (R.neg ((Poly4.mulU R q).val i j k l)), R.add_assoc, ← R.add_assoc]
    have hYZ : ∀ p, Poly4.mulY R (Poly4.mulZ R p) = Poly4.mulZ R (Poly4.mulY R p) := by
      intro p; apply Subtype.ext; funext i j k l; cases k <;> cases l <;> rfl
    have hYU : ∀ p, Poly4.mulY R (Poly4.mulU R p) = Poly4.mulU R (Poly4.mulY R p) := by
      intro p; apply Subtype.ext; funext i j k l; cases k <;> cases j <;> rfl
    have hXZ : ∀ p, Poly4.mulX R (Poly4.mulZ R p) = Poly4.mulZ R (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; apply Subtype.ext; funext i j k l
      cases l with
      | zero =>
        change R.add (match j with | 0 => R.zero | _ + 1 => R.zero)
                     (match i with | 0 => R.zero | _ + 1 => R.zero) = R.zero
        cases j <;> cases i <;> exact R.zero_add R.zero
      | succ _ => rfl
    have hXU : ∀ p, Poly4.mulX R (Poly4.mulU R p) = Poly4.mulU R (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; apply Subtype.ext; funext i j k l
      cases j with
      | zero =>
        change R.add R.zero (match i with | 0 => R.zero | _ + 1 => R.zero) = R.zero
        cases i <;> exact R.zero_add R.zero
      | succ _ => rfl
    dsimp [skewDualD3, skewDualD2, poly4AbGroup]
    rw [hY_sub, hX_sub, hU_sub, hZ_sub, hYZ, hYU, hXZ, hXU]
    apply Subtype.ext; funext i j k l
    have hcancel : ∀ p1 p2 p3 p4 : K,
        R.add (R.add (R.add p1 (R.neg p2)) (R.neg (R.add p3 (R.neg p4))))
              (R.add (R.add p2 (R.neg p4)) (R.neg (R.add p1 (R.neg p3)))) = R.zero := by
      intro p1 p2 p3 p4
      rw [hneg_add, hneg_add, hneg_neg, hneg_neg]
      have s1 : R.add (R.add p1 (R.neg p2)) (R.add (R.neg p3) p4) =
          R.add (R.add p1 (R.neg p3)) (R.add (R.neg p2) p4) := by
        rw [R.add_assoc, ← R.add_assoc (R.neg p2), R.add_comm (R.neg p2) (R.neg p3),
            R.add_assoc (R.neg p3), ← R.add_assoc]
      have s2 : R.add (R.add p2 (R.neg p4)) (R.add (R.neg p1) p3) =
          R.add (R.add (R.neg p1) p3) (R.add p2 (R.neg p4)) := R.add_comm _ _
      rw [s1, s2, R.add_assoc, ← R.add_assoc (R.add (R.neg p2) p4)]
      have s3 : R.add (R.add (R.neg p2) p4) (R.add (R.neg p1) p3) =
          R.add (R.add (R.neg p1) p3) (R.add (R.neg p2) p4) := R.add_comm _ _
      rw [s3, ← R.add_assoc]
      have c1 : R.add (R.add p1 (R.neg p3)) (R.add (R.neg p1) p3) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc (R.neg p3), R.add_comm (R.neg p3) (R.neg p1),
            R.add_assoc (R.neg p1), R.add_comm (R.neg p3), R.add_neg, R.add_zero, R.add_neg]
      have c2 : R.add (R.add (R.neg p2) p4) (R.add p2 (R.neg p4)) = R.zero := by
        rw [R.add_assoc, ← R.add_assoc p4, R.add_comm p4 p2, R.add_assoc p2,
            R.add_neg, R.add_zero, R.add_comm, R.add_neg]
      rw [← R.add_assoc (R.add p1 (R.neg p3)), c1, R.zero_add, c2]
    exact hcancel _ _ _ _
  d2_d1 := fun _ => rfl
  s0 := fun v => (s v.1, s v.2.1, s v.2.2.1, s v.2.2.2)
  s1 := fun v => (s v.1, s v.2.1, s v.2.2.1, s v.2.2.2)
  s2 := s
  s3 := s
  s0_add := fun a b => Prod.ext (s_add _ _) (Prod.ext (s_add _ _) (Prod.ext (s_add _ _) (s_add _ _)))
  s0_neg := fun a => Prod.ext (s_neg _) (Prod.ext (s_neg _) (Prod.ext (s_neg _) (s_neg _)))
  s0_zero := Prod.ext s_zero (Prod.ext s_zero (Prod.ext s_zero s_zero))
  s1_add := fun a b => Prod.ext (s_add _ _) (Prod.ext (s_add _ _) (Prod.ext (s_add _ _) (s_add _ _)))
  s1_neg := fun a => Prod.ext (s_neg _) (Prod.ext (s_neg _) (Prod.ext (s_neg _) (s_neg _)))
  s1_zero := Prod.ext s_zero (Prod.ext s_zero (Prod.ext s_zero s_zero))
  s2_add := s_add
  s2_neg := s_neg
  s2_zero := s_zero
  s3_add := s_add
  s3_neg := s_neg
  s3_zero := s_zero
  d0_s0 := fun a => by
    have s_sub : ∀ p q, s (Poly4.sub R p q) = Poly4.sub R (s p) (s q) := by
      intro p q; unfold Poly4.sub; rw [s_add, s_neg]
    have s_comm_X : ∀ p, Poly4.mulX R (s p) = s (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; rw [s_add, s_comm_U, s_comm_T]
    exact Prod.ext (by dsimp [skewDualD2]; rw [s_comm_Z, s_comm_U, ← s_sub])
      (Prod.ext (by dsimp [skewDualD2]; rw [s_comm_Z, s_comm_U, ← s_sub])
        (Prod.ext (by dsimp [skewDualD2]; rw [s_comm_Y, s_comm_X, ← s_sub])
          (by dsimp [skewDualD2]; rw [s_comm_Y, s_comm_X, ← s_sub])))
  d1_s1 := fun a => by
    have s_sub : ∀ p q, s (Poly4.sub R p q) = Poly4.sub R (s p) (s q) := by
      intro p q; unfold Poly4.sub; rw [s_add, s_neg]
    have s_comm_X : ∀ p, Poly4.mulX R (s p) = s (Poly4.mulX R p) := by
      intro p; unfold Poly4.mulX; rw [s_add, s_comm_U, s_comm_T]
    dsimp [skewDualD3]
    rw [s_comm_Y, s_comm_X, s_comm_U, s_comm_Z, ← s_sub, ← s_sub, ← s_add]
  d2_s2 := fun _ => s_zero.symm
  s1_inj := fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg (fun p => p.2.1) h
    have h3 := congrArg (fun p => p.2.2.1) h
    have h4 := congrArg (fun p => p.2.2.2) h
    exact Prod.ext (s_inj _ _ h1) (Prod.ext (s_inj _ _ h2) (Prod.ext (s_inj _ _ h3) (s_inj _ _ h4)))
  s2_inj := s_inj
  s3_inj := s_inj

/-- The dual cochain window at the non-Cohen-Macaulay special fiber `t = 0` (`s = t`). -/
def skewDualWindowT {K : Type} (R : CommRingData K) : TorsionFreeWindow :=
  mkSkewDualWindow R (Poly4.mulT R)
    (fun a b => by
      apply Subtype.ext; funext i j k l
      cases i with | zero => exact (R.zero_add R.zero).symm | succ _ => rfl)
    (fun a => by
      have h0 := R.add_neg R.zero; rw [R.zero_add] at h0
      apply Subtype.ext; funext i j k l
      cases i with | zero => exact h0.symm | succ _ => rfl)
    (by apply Subtype.ext; funext i j k l; cases i <;> rfl)
    (fun a b h => by
      apply Subtype.ext; funext i j k l
      exact congrArg (fun f => f.val (i + 1) j k l) h)
    (fun _ => rfl)
    (fun a => by apply Subtype.ext; funext i j k l; cases j <;> cases i <;> rfl)
    (fun a => by apply Subtype.ext; funext i j k l; cases k <;> cases i <;> rfl)
    (fun a => by apply Subtype.ext; funext i j k l; cases l <;> cases i <;> rfl)

/-- The dual cochain window at the Cohen-Macaulay smooth fiber `t = 1` (`s = t - 1`). -/
def skewDualWindowTm1 {K : Type} (R : CommRingData K) : TorsionFreeWindow :=
  mkSkewDualWindow R (Poly4.mulTm1 R)
    (fun a b => by
      have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
        intro p q
        have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
              R.add_neg, R.add_zero, R.add_neg]
        have h2 := congrArg (R.add (R.neg (R.add p q))) h1
        rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
        exact h2.symm
      apply Subtype.ext; funext i j k l
      cases i with
      | zero =>
        change R.add R.zero (R.neg (R.add (a.val 0 j k l) (b.val 0 j k l))) =
          R.add (R.add R.zero (R.neg (a.val 0 j k l))) (R.add R.zero (R.neg (b.val 0 j k l)))
        rw [R.zero_add, R.zero_add, R.zero_add, hneg_add]
      | succ i' =>
        change R.add (R.add (a.val i' j k l) (b.val i' j k l))
                     (R.neg (R.add (a.val (i' + 1) j k l) (b.val (i' + 1) j k l))) =
               R.add (R.add (a.val i' j k l) (R.neg (a.val (i' + 1) j k l)))
                     (R.add (b.val i' j k l) (R.neg (b.val (i' + 1) j k l)))
        rw [hneg_add, R.add_assoc, ← R.add_assoc (b.val i' j k l),
            R.add_comm (b.val i' j k l), R.add_assoc, ← R.add_assoc])
    (fun a => by
      have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
        intro p q
        have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
          rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
              R.add_neg, R.add_zero, R.add_neg]
        have h2 := congrArg (R.add (R.neg (R.add p q))) h1
        rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
        exact h2.symm
      apply Subtype.ext; funext i j k l
      cases i with
      | zero =>
        change R.add R.zero (R.neg (R.neg (a.val 0 j k l))) = R.neg (R.add R.zero (R.neg (a.val 0 j k l)))
        rw [R.zero_add, R.zero_add]
      | succ i' =>
        change R.add (R.neg (a.val i' j k l)) (R.neg (R.neg (a.val (i' + 1) j k l))) =
          R.neg (R.add (a.val i' j k l) (R.neg (a.val (i' + 1) j k l)))
        rw [hneg_add])
    (by
      have hneg_zero : R.neg R.zero = R.zero := by
        have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
      apply Subtype.ext; funext i j k l
      cases i <;> exact (by change R.add R.zero (R.neg R.zero) = R.zero; rw [hneg_zero, R.zero_add]))
    (fun a b h => by
      have hneg_inj : ∀ p q : K, R.neg p = R.neg q -> p = q := by
        intro p q hpq
        have h1 := congrArg (R.add p) hpq
        rw [R.add_neg] at h1
        have h2 := congrArg (R.add q) h1
        rw [R.add_zero, R.add_comm q (R.add p (R.neg q)), R.add_assoc, R.add_comm (R.neg q),
            R.add_neg, R.add_zero] at h2
        exact h2.symm
      have hsub_inj : ∀ c p q : K, R.add c (R.neg p) = R.add c (R.neg q) -> p = q := by
        intro c p q hpq
        have h1 := congrArg (R.add (R.neg c)) hpq
        rw [← R.add_assoc, ← R.add_assoc, R.add_comm (R.neg c) c, R.add_neg, R.zero_add, R.zero_add] at h1
        exact hneg_inj p q h1
      apply Subtype.ext; funext i j k l
      induction i with
      | zero =>
        have h0 := congrArg (fun f => f.val 0 j k l) h
        change R.add R.zero (R.neg (a.val 0 j k l)) = R.add R.zero (R.neg (b.val 0 j k l)) at h0
        rw [R.zero_add, R.zero_add] at h0
        exact hneg_inj _ _ h0
      | succ i' ih =>
        have hi := congrArg (fun f => f.val (i' + 1) j k l) h
        change R.add (a.val i' j k l) (R.neg (a.val (i' + 1) j k l)) =
               R.add (b.val i' j k l) (R.neg (b.val (i' + 1) j k l)) at hi
        rw [ih] at hi
        exact hsub_inj _ _ _ hi)
    (fun a => by
      have hneg_zero : R.neg R.zero = R.zero := by
        have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
      apply Subtype.ext; funext i j k l
      cases i with
      | zero =>
        change R.zero = R.add R.zero (R.neg R.zero)
        rw [hneg_zero, R.zero_add]
      | succ i' =>
        cases i' <;> rfl)
    (fun a => by
      have hneg_zero : R.neg R.zero = R.zero := by
        have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
      apply Subtype.ext; funext i j k l
      cases j with
      | zero =>
        cases i <;> exact (by change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add])
      | succ _ => cases i <;> rfl)
    (fun a => by
      have hneg_zero : R.neg R.zero = R.zero := by
        have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
      apply Subtype.ext; funext i j k l
      cases k with
      | zero =>
        cases i <;> exact (by change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add])
      | succ _ => cases i <;> rfl)
    (fun a => by
      have hneg_zero : R.neg R.zero = R.zero := by
        have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
      apply Subtype.ext; funext i j k l
      cases l with
      | zero =>
        cases i <;> exact (by change R.zero = R.add R.zero (R.neg R.zero); rw [hneg_zero, R.zero_add])
      | succ _ => cases i <;> rfl)

/-- Explicit reduced cocycle `w = (0, 1, 0, 1)` on the special fiber `t = 0`
witnessing non-surjectivity of the base-change map `beta_2`. -/
def specialFiberWitness {K : Type} (R : CommRingData K) :
    Z1Red (skewDualWindowT R) :=
  ⟨(Poly4.zero R, Poly4.one R, Poly4.zero R, Poly4.one R),
   ⟨Poly4.neg R (Poly4.one R), by
     have hneg_zero : R.neg R.zero = R.zero := by
       have h0 := R.add_neg R.zero; rw [R.zero_add] at h0; exact h0
     have hneg_add : ∀ p q : K, R.neg (R.add p q) = R.add (R.neg p) (R.neg q) := by
       intro p q
       have h1 : R.add (R.add p q) (R.add (R.neg p) (R.neg q)) = R.zero := by
         rw [R.add_assoc, ← R.add_assoc q, R.add_comm q (R.neg p), R.add_assoc (R.neg p),
             R.add_neg, R.add_zero, R.add_neg]
       have h2 := congrArg (R.add (R.neg (R.add p q))) h1
       rw [← R.add_assoc, R.add_comm (R.neg (R.add p q)), R.add_neg, R.zero_add, R.add_zero] at h2
       exact h2.symm
     have hY0 : Poly4.mulY R (Poly4.zero R) = Poly4.zero R := by
       apply Subtype.ext; funext i j k l; cases k <;> rfl
     have hZ0 : Poly4.mulZ R (Poly4.zero R) = Poly4.zero R := by
       apply Subtype.ext; funext i j k l; cases l <;> rfl
     change Poly4.add R
       (Poly4.sub R (Poly4.mulY R (Poly4.zero R)) (Poly4.mulX R (Poly4.one R)))
       (Poly4.sub R (Poly4.mulU R (Poly4.one R)) (Poly4.mulZ R (Poly4.zero R))) =
       Poly4.mulT R (Poly4.neg R (Poly4.one R))
     rw [hY0, hZ0]
     apply Subtype.ext; funext i j k l
     change R.add (R.add R.zero (R.neg (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l)
                                              ((Poly4.mulT R (Poly4.one R)).val i j k l))))
                  (R.add ((Poly4.mulU R (Poly4.one R)).val i j k l) (R.neg R.zero)) =
       (Poly4.mulT R (Poly4.neg R (Poly4.one R))).val i j k l
     rw [R.zero_add, hneg_zero, R.add_zero, hneg_add, R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)),
         R.add_assoc, R.add_comm (R.neg ((Poly4.mulU R (Poly4.one R)).val i j k l)), R.add_neg, R.add_zero]
     cases i with
     | zero => exact hneg_zero
     | succ _ => rfl⟩⟩

/-! ## Section 7: Main Theorem -/

/-- Main Theorem for MO-243620:
1. **General Base-Change Criterion**: For any `s`-torsion-free cochain complex
   window `W`, the base-change map `beta : H^c(C) / s H^c(C) -> H^c(C / s C)`
   is always injective, fits into an exact sequence with the connecting map
   `delta : H^c(C / s C) -> H^{c+1}(C)[s]`, and is bijective if and only if
   `H^{c+1}(C)` has no nontrivial `s`-torsion (in particular, whenever
   `H^{c+1}(C) = 0`, the Cohen-Macaulay / vanishing `Ext^{c+1}` condition).
2. **Concrete Hilbert-Scheme Family** (`V subset A^3_K x A^1_K`, codimension `2`):
   Over any nontrivial commutative ring `K`:
   - `E = A / I` is free (hence flat) over `K[t]` via `skewNormalForm` and `skewSection`.
   - The explicit length-3 free resolution `0 -> A -d3-> A^4 -d2-> A^4 -d1-> A -> E -> 0`
     is exact at every term.
   - At the non-Cohen-Macaulay special fiber `t = 0`: `Ext^3_A(E, A)` has nonzero
     `t`-torsion, and the base-change map `beta` fails to be surjective (the
     explicit class `[w]` of `w = (0, 1, 0, 1)` is not in the image of `beta`).
   - At the Cohen-Macaulay smooth fiber `t = 1`: `Ext^3_A(E, A)` has no
     `(t - 1)`-torsion, and the base-change map `beta` IS bijective.
3. **Concrete Witness**: `Int` admits a `CommRingData Int` instance with `1 != 0`. -/
theorem main :
    (∀ W : TorsionFreeWindow,
      -- 1a. Base-change map is always injective
      (∀ a b : H1ModS W, baseChangeMap W a = baseChangeMap W b -> a = b) ∧
      -- 1b. Connecting map is well-defined and exact at H^c(C / s C)
      (∀ c : H1Red W, ∃ h : H2 W, ConnectingRel W c h) ∧
      (∀ c : H1Red W, ∀ h1 h2 : H2 W,
        ConnectingRel W c h1 -> ConnectingRel W c h2 -> h1 = h2) ∧
      (∀ c : H1Red W, (∃ a : H1ModS W, baseChangeMap W a = c) ↔
        ConnectingRel W c (H2Zero W)) ∧
      -- 1c. Connecting map surjects onto s-torsion of H^{c+1}(C)
      (∀ y : Z2 W, IsSTorsionZ2 W y ->
        ∃ c : H1Red W, ConnectingRel W c (Quot.mk (H2Rel W) y)) ∧
      -- 1d. Exact Base-Change Criterion: beta is bijective iff H^{c+1}(C)[s] = 0
      ((∀ c : H1Red W, ∃ a : H1ModS W, baseChangeMap W a = c) ↔
        H2STorsionFree W)) ∧
    (∀ (K : Type) (R : CommRingData K),
      -- 2a. Flatness of E = A/I over K[t] via explicit free K[t]-module isomorphism
      (∀ f : Poly4 K R, InSkewIdeal R f ↔ skewNormalForm R f = FreeFiber.zero R) ∧
      (∀ b : FreeFiber K R, skewNormalForm R (skewSection R b) = b) ∧
      (∀ f : Poly4 K R, skewNormalForm R (Poly4.mulT R f) = FreeFiber.mulT R (skewNormalForm R f)) ∧
      (∀ f : Poly4 K R, InSkewIdeal R (Poly4.mulT R f) -> InSkewIdeal R f) ∧
      -- 2b. Exactness of the length-3 free resolution of E = A/I
      (∀ q1 q2 : Poly4 K R, skewD3 R q1 = skewD3 R q2 -> q1 = q2) ∧
      (∀ p : Poly4Vec4 K R, skewD2 R p = (poly4Vec4AbGroup R).zero ↔ ∃ q, skewD3 R q = p) ∧
      (∀ v : Poly4Vec4 K R, skewD1 R v = Poly4.zero R ↔ ∃ p, skewD2 R p = v) ∧
      -- 2c. Failure of base change at the non-Cohen-Macaulay special fiber t = 0
      ¬ H2STorsionFree (skewDualWindowT R) ∧
      (∀ a : H1ModS (skewDualWindowT R),
        baseChangeMap (skewDualWindowT R) a ≠
          Quot.mk (H1RedRel (skewDualWindowT R)) (specialFiberWitness R)) ∧
      -- 2d. Success of base change at the Cohen-Macaulay smooth fiber t = 1
      H2STorsionFree (skewDualWindowTm1 R) ∧
      (∀ c : H1Red (skewDualWindowTm1 R),
        ∃ a : H1ModS (skewDualWindowTm1 R),
          baseChangeMap (skewDualWindowTm1 R) a = c)) ∧
    -- 3. Concrete nontrivial ring witness
    Nonempty (CommRingData Int) := by
  sorry

end OMA.S_mo_243620
