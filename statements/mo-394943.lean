import Mathlib.Init

/-!
# MathOverflow 394943: Relation between Tor_{C*(BG; K)}(K, K) and K^G

Formalization of the canonical Eilenberg-Moore comparison map
  beta : Tor^0_{C*(BG; K)}(K, K) -> K^G
for derived p-complete abelian groups G = Z/p^n Z and G = Z_p over a field K:
  (1) Universal injectivity: for every group G and every field K, the canonical map
      beta : Tor^0_{C*(BG; K)}(K, K) -> K^G is injective.
  (2) Finite p-group G = Z/p^n Z in characteristic p (char(K) = p):
      beta is an isomorphism (bijection) Tor^0_{C*(B(Z/p^n Z); K)}(K, K) -> K^{Z/p^n Z},
      realized via explicit binomial bar cocycles of length < p^n.
  (3) Finite p-group G = Z/p^n Z in characteristic != p (p * 1_K != 0):
      the image of beta consists solely of constant functions, so beta is not surjective
      for any n >= 1.
  (4) Constructive p-adic integers G = Z_p in characteristic p (char(K) = p):
      the image of beta is precisely the subalgebra of locally constant functions
      C_lc(Z_p, K) = colim_n K^{Z/p^n Z}, which is strictly smaller than K^{Z_p}
      (so beta is injective but not surjective).

All definitions and theorems are built completely from first principles (only Mathlib.Init).
-/

namespace OMA.S_mo_394943

/-! ### Section 1: Primality -/

def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

/-! ### Section 2: Fields and Group Objects -/

structure FieldObj where
  K : Type
  zero : K
  one : K
  add : K → K → K
  neg : K → K
  mul : K → K → K
  inv : K → K
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  add_comm : ∀ a b, add a b = add b a
  zero_add : ∀ a, add zero a = a
  add_left_neg : ∀ a, add (neg a) a = zero
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b, mul a b = mul b a
  one_mul : ∀ a, mul one a = a
  left_distrib : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one

def fieldSub (F : FieldObj) (a b : F.K) : F.K :=
  F.add a (F.neg b)

def fieldNatCast (F : FieldObj) : Nat → F.K
  | 0 => F.zero
  | k + 1 => F.add (fieldNatCast F k) F.one

def fieldSum (F : FieldObj) : (n : Nat) → (Fin n → F.K) → F.K
  | 0, _ => F.zero
  | n + 1, f => F.add (fieldSum F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

def fieldProd (F : FieldObj) : (n : Nat) → (Fin n → F.K) → F.K
  | 0, _ => F.one
  | n + 1, f => F.mul (fieldProd F n (fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩))
                      (f ⟨n, Nat.lt_succ_self n⟩)

structure GroupObj where
  G : Type
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a, mul one a = a
  mul_one : ∀ a, mul a one = a
  mul_left_inv : ∀ a, mul (inv a) a = one

/-! ### Section 3: Concrete Groups Z/p^n Z and Z_p -/

/-- The finite cyclic p-group Z / p^n Z (with n >= 1, so p^n > 0). -/
def zModGroup (p n : Nat) (hp : 2 ≤ p) : GroupObj where
  G := Fin (p ^ n)
  one := ⟨0, Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
  mul := fun a b =>
    ⟨(a.val + b.val) % (p ^ n),
     Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
  inv := fun a =>
    ⟨(p ^ n - a.val) % (p ^ n),
     Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
  mul_assoc := by
    intro a b c; apply Fin.ext
    show ((a.val + b.val) % p ^ n + c.val) % p ^ n = (a.val + (b.val + c.val) % p ^ n) % p ^ n
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := by
    intro a; apply Fin.ext
    show (0 + a.val) % p ^ n = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one := by
    intro a; apply Fin.ext
    show (a.val + 0) % p ^ n = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  mul_left_inv := by
    intro a; apply Fin.ext
    show ((p ^ n - a.val) % p ^ n + a.val) % p ^ n = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]

/-- Constructive p-adic integers Z_p = lim_n Z / p^{n+1} Z. -/
structure PadicInt (p : Nat) where
  coeff : ∀ n : Nat, Fin (p ^ (n + 1))
  compat : ∀ n : Nat, (coeff (n + 1)).val % (p ^ (n + 1)) = (coeff n).val

/-- Additive group structure on Z_p. -/
def padicGroup (p : Nat) (hp : 2 ≤ p) : GroupObj where
  G := PadicInt p
  one := {
    coeff := fun n => ⟨0, Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)⟩
    compat := fun n => Nat.zero_mod (p ^ (n + 1))
  }
  mul := fun x y => {
    coeff := fun n =>
      ⟨((x.coeff n).val + (y.coeff n).val) % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show (((x.coeff (n + 1)).val + (y.coeff (n + 1)).val) % p ^ (n + 2)) % p ^ (n + 1) =
        ((x.coeff n).val + (y.coeff n).val) % p ^ (n + 1)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, x.compat n, y.compat n]
  }
  inv := fun x => {
    coeff := fun n =>
      ⟨(p ^ (n + 1) - (x.coeff n).val) % (p ^ (n + 1)),
       Nat.mod_lt _ (Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp))⟩
    compat := fun n => by
      show ((p ^ (n + 2) - (x.coeff (n + 1)).val) % p ^ (n + 2)) % p ^ (n + 1) =
        (p ^ (n + 1) - (x.coeff n).val) % p ^ (n + 1)
      have hpos : 0 < p ^ (n + 1) := Nat.pow_pos (Nat.lt_of_lt_of_le (by decide : 0 < 2) hp)
      have hdvd : p ^ (n + 1) ∣ p ^ (n + 2) := ⟨p, by rw [Nat.pow_succ]⟩
      rw [Nat.mod_mod_of_dvd _ hdvd]
      let M := p ^ (n + 1)
      let A := (x.coeff (n + 1)).val
      let B := (x.coeff n).val
      change (p ^ (n + 2) - A) % M = (M - B) % M
      have hA_lt : A < M * p := by
        show (x.coeff (n + 1)).val < p ^ (n + 1) * p
        rw [← Nat.pow_succ]; exact (x.coeff (n + 1)).isLt
      have hB_lt : B < M := (x.coeff n).isLt
      have hAB : A % M = B := x.compat n
      have hq_lt : A / M < p := by
        rw [Nat.div_lt_iff_lt_mul hpos, Nat.mul_comm]; exact hA_lt
      have hA_eq : M * (A / M) + B = A := by
        rw [← hAB]; exact Nat.div_add_mod A M
      have hpow : p ^ (n + 2) = M * p := Nat.pow_succ p (n + 1)
      have hsum : (p ^ (n + 2) - A) + B = M * (p - A / M) := by
        rw [hpow, Nat.mul_sub_left_distrib]
        have hle1 : M * (A / M) ≤ M * p := Nat.mul_le_mul_left M (Nat.le_of_lt hq_lt)
        omega
      by_cases hB0 : B = 0
      · rw [hB0, Nat.sub_zero, Nat.mod_self]
        rw [hB0, Nat.add_zero] at hsum
        rw [hsum, Nat.mul_mod_right]
      · have hBpos : 0 < B := Nat.pos_of_ne_zero hB0
        have hlt : M - B < M := Nat.sub_lt hpos hBpos
        rw [Nat.mod_eq_of_lt hlt]
        have hdiff : p ^ (n + 2) - A = M * (p - A / M - 1) + (M - B) := by
          have h1 : 1 ≤ p - A / M := by omega
          have hmul1 : M * (p - A / M) = M * (p - A / M - 1) + M := by
            conv => lhs; rw [show p - A / M = (p - A / M - 1) + 1 by omega]
            rw [Nat.mul_add, Nat.mul_one]
          omega
        rw [hdiff, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
  }
  mul_assoc := by
    intro a b c; cases a; cases b; cases c
    congr; funext n; apply Fin.ext
    show (((_ + _) % _) + _) % _ = (_ + ((_ + _) % _)) % _
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show (0 + (coeff n).val) % _ = (coeff n).val
    rw [Nat.zero_add, Nat.mod_eq_of_lt (coeff n).isLt]
  mul_one := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show ((coeff n).val + 0) % _ = (coeff n).val
    rw [Nat.add_zero, Nat.mod_eq_of_lt (coeff n).isLt]
  mul_left_inv := by
    intro a; cases a with | mk coeff compat =>
    congr; funext n; apply Fin.ext
    show ((p ^ (n + 1) - (coeff n).val) % p ^ (n + 1) + (coeff n).val) % p ^ (n + 1) = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt (coeff n).isLt), Nat.mod_self]

/-- Locally constant functions on Z_p: constant on cosets of p^{n+1} Z_p for some n. -/
def IsLocallyConstant (p : Nat) (F : FieldObj) (φ : PadicInt p → F.K) : Prop :=
  ∃ n : Nat, ∀ x y : PadicInt p, x.coeff n = y.coeff n → φ x = φ y

/-! ### Section 4: Normalized Group Cochains C*(BG; K) and Bar Construction B(K, C*(BG; K), K) -/

/-- A function f : G^m -> K is a finite-rank tensor in (Cbar^1(BG; K))^{otimes m}
    if it is a finite sum of pure tensors of normalized 1-cochains f_{i,j} : G -> K
    (satisfying f_{i,j}(1) = 0). -/
def IsFiniteRankTensor (G : GroupObj) (F : FieldObj) (m : Nat) (f : (Fin m → G.G) → F.K) : Prop :=
  ∃ (r : Nat) (c : Fin r → F.K) (factors : Fin r → Fin m → G.G → F.K),
    (∀ i j, factors i j G.one = F.zero) ∧
    (∀ v : Fin m → G.G,
      f v = fieldSum F r (fun i => F.mul (c i) (fieldProd F m (fun j => factors i j (v j)))))

/-- Replace the j-th entry of a tuple v : Fin m -> G by a new element x. -/
def tupleUpdate {α : Type} {m : Nat} (v : Fin m → α) (j : Fin m) (x : α) : Fin m → α :=
  fun i => if i = j then x else v i

/-- Split the j-th entry of a tuple v : Fin m -> G into two adjacent entries (x, y),
    producing a tuple in Fin (m + 1) -> G. -/
def tupleSplit {α : Type} {m : Nat} (v : Fin m → α) (j : Fin m) (x y : α) : Fin (m + 1) → α :=
  fun i =>
    if hlt : i.val < j.val then
      v ⟨i.val, Nat.lt_trans hlt j.isLt⟩
    else if i.val = j.val then
      x
    else if i.val = j.val + 1 then
      y
    else
      v ⟨i.val - 1, by omega⟩

/-- Total-degree-0 elements of the normalized bar construction B(K, C*(BG; K), K):
    B^0 = direct_sum_{m >= 0} (Cbar^1(BG; K))^{otimes m},
    represented by their evaluation maps coords m : (Fin m -> G) -> K of finite bar length
    and finite tensor rank. -/
structure BarZero (G : GroupObj) (F : FieldObj) where
  bound : Nat
  coords : ∀ m : Nat, (Fin m → G.G) → F.K
  finite_rank : ∀ m : Nat, IsFiniteRankTensor G F m (coords m)
  vanish_above : ∀ m : Nat, bound < m → ∀ v : Fin m → G.G, coords m v = F.zero

/-- Normalized bar cocycle condition D(z) = 0 in B^1(K, C*(BG; K), K).
    In each bar length m >= 1 and slot j : Fin m, the internal group coboundary
      (d_j Phi_m)(..., x, y, ...) = Phi_m(..., y, ...) - Phi_m(..., x*y, ...) + Phi_m(..., x, ...)
    cancels the external cup-product multiplication (mu_j Phi_{m+1})(..., x, y, ...) = Phi_{m+1}(..., x, y, ...). -/
def IsBarZeroCocycle {G : GroupObj} {F : FieldObj} (z : BarZero G F) : Prop :=
  ∀ (m : Nat) (j : Fin m) (v : Fin m → G.G) (x y : G.G),
    z.coords (m + 1) (tupleSplit v j x y) =
      fieldSub F
        (fieldSub F (z.coords m (tupleUpdate v j (G.mul x y)))
                    (z.coords m (tupleUpdate v j x)))
        (z.coords m (tupleUpdate v j y))

/-- The canonical Eilenberg-Moore comparison map
      beta : Tor^0_{C*(BG; K)}(K, K) = ker(D : B^0 -> B^1) -> K^G,
    sending a bar 0-cocycle z = (Phi_0, Phi_1, Phi_2, ...) to g |-> Phi_0() + Phi_1(g). -/
def betaMap {G : GroupObj} {F : FieldObj} (z : BarZero G F) (g : G.G) : F.K :=
  F.add (z.coords 0 Fin.elim0) (z.coords 1 (fun _ => g))

/-! ### Section 5: Main Theorem (MathOverflow 394943) -/

theorem main :
    -- (0) Non-vacuity: concrete prime witnesses p = 2, 3, 5, and for every prime p
    --     there exist fields of characteristic p and of characteristic 0 (p * 1 != 0)
    (IsPrime 2 ∧ IsPrime 3 ∧ IsPrime 5) ∧
    (∀ (p : Nat), IsPrime p →
      (∃ F : FieldObj, fieldNatCast F p = F.zero) ∧
      (∃ F : FieldObj, fieldNatCast F p ≠ F.zero)) ∧
    -- (1) Universal injectivity of beta : Tor^0_{C*(BG; K)}(K, K) -> K^G
    --     for EVERY group G and EVERY field K
    (∀ (G : GroupObj) (F : FieldObj) (z1 z2 : BarZero G F),
      IsBarZeroCocycle z1 → IsBarZeroCocycle z2 →
      (∀ g : G.G, betaMap z1 g = betaMap z2 g) →
      ∀ (m : Nat) (v : Fin m → G.G), z1.coords m v = z2.coords m v) ∧
    -- (2) Finite p-group G = Z/p^n Z in characteristic p:
    --     beta is an isomorphism (surjective + injective by (1)) onto K^{Z/p^n Z}
    (∀ (p : Nat) (hp : IsPrime p) (n : Nat) (_hn : 1 ≤ n) (F : FieldObj),
      fieldNatCast F p = F.zero →
      ∀ φ : (zModGroup p n hp.1).G → F.K,
        ∃ z : BarZero (zModGroup p n hp.1) F,
          IsBarZeroCocycle z ∧ ∀ g, betaMap z g = φ g) ∧
    -- (3) Finite p-group G = Z/p^n Z in characteristic != p:
    --     every class in im(beta) is constant, so beta is NOT surjective
    (∀ (p : Nat) (hp : IsPrime p) (n : Nat) (_hn : 1 ≤ n) (F : FieldObj),
      fieldNatCast F p ≠ F.zero →
      (∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
        ∀ g, betaMap z g = betaMap z (zModGroup p n hp.1).one) ∧
      (∃ φ : (zModGroup p n hp.1).G → F.K,
        ∀ z : BarZero (zModGroup p n hp.1) F, IsBarZeroCocycle z →
          ¬ (∀ g, betaMap z g = φ g))) ∧
    -- (4) Derived p-complete group G = Z_p in characteristic p:
    --     im(beta) is EXACTLY the locally constant functions C_lc(Z_p, K),
    --     which is strictly contained in K^{Z_p} (beta is injective but NOT surjective)
    (∀ (p : Nat) (hp : IsPrime p) (F : FieldObj),
      fieldNatCast F p = F.zero →
      (∀ φ : PadicInt p → F.K,
        (∃ z : BarZero (padicGroup p hp.1) F,
          IsBarZeroCocycle z ∧ ∀ x, betaMap z x = φ x) ↔
        IsLocallyConstant p F φ) ∧
      (∃ φ : PadicInt p → F.K,
        ∀ z : BarZero (padicGroup p hp.1) F, IsBarZeroCocycle z →
          ¬ (∀ x, betaMap z x = φ x))) := by
  sorry

end OMA.S_mo_394943
