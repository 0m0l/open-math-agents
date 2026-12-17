import OMAStatements.S_mo_366955

namespace OMA.MO366955Proof

open OMA.S_mo_366955

/-!
## Part 1: The 13-dimensional monomial algebra `Alg13 k`

Quiver: two vertices `0, 1`, arrows `a1, a2 : 0 → 1` and `b1, b2 : 1 → 0`.
Relations: `a1*b1 = 0`, `a1*b2 = 0`, `a2*b1 = 0`, `b2*a2 = 0`.
Basis (13 paths):
`e0, e1` (len 0), `a1, a2, b1, b2` (len 1), `b1a1, b2a1, b1a2, a2b2` (len 2),
`a2b2a1, b1a2b2` (len 3), `b1a2b2a1` (len 4).
-/

inductive Basis13 : Type
  | e0 | e1 | a1 | a2 | b1 | b2 | b1a1 | b2a1 | b1a2 | a2b2 | a2b2a1 | b1a2b2 | b1a2b2a1
  deriving DecidableEq

namespace Basis13

def toFin : Basis13 → Fin 13
  | e0 => 0
  | e1 => 1
  | a1 => 2
  | a2 => 3
  | b1 => 4
  | b2 => 5
  | b1a1 => 6
  | b2a1 => 7
  | b1a2 => 8
  | a2b2 => 9
  | a2b2a1 => 10
  | b1a2b2 => 11
  | b1a2b2a1 => 12

def ofFin : Fin 13 → Basis13
  | ⟨0, _⟩ => e0
  | ⟨1, _⟩ => e1
  | ⟨2, _⟩ => a1
  | ⟨3, _⟩ => a2
  | ⟨4, _⟩ => b1
  | ⟨5, _⟩ => b2
  | ⟨6, _⟩ => b1a1
  | ⟨7, _⟩ => b2a1
  | ⟨8, _⟩ => b1a2
  | ⟨9, _⟩ => a2b2
  | ⟨10, _⟩ => a2b2a1
  | ⟨11, _⟩ => b1a2b2
  | ⟨12, _⟩ => b1a2b2a1

def equivFin : Basis13 ≃ Fin 13 where
  toFun := toFin
  invFun := ofFin
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

instance : Fintype Basis13 := Fintype.ofEquiv (Fin 13) equivFin.symm

def src : Basis13 → Fin 2
  | e0 | a1 | a2 | b1a1 | b2a1 | b1a2 | a2b2a1 | b1a2b2a1 => 0
  | e1 | b1 | b2 | a2b2 | b1a2b2 => 1

def dst : Basis13 → Fin 2
  | e0 | b1 | b2 | b1a1 | b2a1 | b1a2 | b1a2b2 | b1a2b2a1 => 0
  | e1 | a1 | a2 | a2b2 | a2b2a1 => 1

def deg : Basis13 → ℕ
  | e0 | e1 => 0
  | a1 | a2 | b1 | b2 => 1
  | b1a1 | b2a1 | b1a2 | a2b2 => 2
  | a2b2a1 | b1a2b2 => 3
  | b1a2b2a1 => 4

def mul : Basis13 → Basis13 → Option Basis13
  | e0, y => if dst y = 0 then some y else none
  | e1, y => if dst y = 1 then some y else none
  | x, e0 => if src x = 0 then some x else none
  | x, e1 => if src x = 1 then some x else none
  | a2, b2 => some a2b2
  | a2, b2a1 => some a2b2a1
  | b1, a1 => some b1a1
  | b1, a2 => some b1a2
  | b1, a2b2 => some b1a2b2
  | b1, a2b2a1 => some b1a2b2a1
  | b2, a1 => some b2a1
  | b1a2, b2 => some b1a2b2
  | b1a2, b2a1 => some b1a2b2a1
  | a2b2, a1 => some a2b2a1
  | b1a2b2, a1 => some b1a2b2a1
  | _, _ => none

def tau : Basis13 → Basis13
  | e0 => e0
  | e1 => e1
  | a1 => b1
  | a2 => b2
  | b1 => a1
  | b2 => a2
  | b1a1 => b1a1
  | b2a1 => b1a2
  | b1a2 => b2a1
  | a2b2 => a2b2
  | a2b2a1 => b1a2b2
  | b1a2b2 => a2b2a1
  | b1a2b2a1 => b1a2b2a1

theorem mul_assoc (x y z : Basis13) :
    (mul x y).bind (fun xy => mul xy z) = (mul y z).bind (fun yz => mul x yz) := by
  revert x y z
  decide

theorem mul_deg {x y z : Basis13} (h : mul x y = some z) : deg z = deg x + deg y := by
  revert x y z h
  decide

theorem deg_le_four (x : Basis13) : deg x ≤ 4 := by
  revert x
  decide

theorem tau_involutive (x : Basis13) : tau (tau x) = x := by
  revert x
  decide

theorem tau_anti (x y : Basis13) : (mul x y).map tau = mul (tau y) (tau x) := by
  revert x y
  decide

theorem mul_eq_e0_iff (x y : Basis13) : mul x y = some e0 ↔ x = e0 ∧ y = e0 := by
  revert x y
  decide

theorem mul_eq_e1_iff (x y : Basis13) : mul x y = some e1 ↔ x = e1 ∧ y = e1 := by
  revert x y
  decide

theorem mul_e0_left_iff (q w : Basis13) : mul e0 q = some w ↔ q = w ∧ dst w = 0 := by
  revert q w
  decide

theorem mul_e1_left_iff (q w : Basis13) : mul e1 q = some w ↔ q = w ∧ dst w = 1 := by
  revert q w
  decide

theorem mul_e0_right_iff (p w : Basis13) : mul p e0 = some w ↔ p = w ∧ src w = 0 := by
  revert p w
  decide

theorem mul_e1_right_iff (p w : Basis13) : mul p e1 = some w ↔ p = w ∧ src w = 1 := by
  revert p w
  decide

theorem deg_eq_zero_iff (x : Basis13) : deg x = 0 ↔ x = e0 ∨ x = e1 := by
  revert x
  decide

theorem mul_b1_eq (x : Basis13) : mul x b1 = if x = e0 then some b1 else none := by
  revert x
  decide

end Basis13

structure Alg13 (k : Type) where
  coeff : Basis13 → k

lemma Alg13.ext {k : Type} {x y : Alg13 k} (h : ∀ b, x.coeff b = y.coeff b) : x = y := by
  cases x; cases y; congr; exact funext h

namespace Alg13

section RingStructure

variable {k : Type} [CommRing k]

def basisVec (b : Basis13) : Alg13 k :=
  ⟨fun x => if x = b then 1 else 0⟩

instance : Zero (Alg13 k) := ⟨⟨fun _ => 0⟩⟩
instance : Add (Alg13 k) := ⟨fun x y => ⟨fun b => x.coeff b + y.coeff b⟩⟩
instance : Neg (Alg13 k) := ⟨fun x => ⟨fun b => -x.coeff b⟩⟩
instance : Sub (Alg13 k) := ⟨fun x y => ⟨fun b => x.coeff b - y.coeff b⟩⟩
instance : SMul ℕ (Alg13 k) := ⟨fun n x => ⟨fun b => n • x.coeff b⟩⟩
instance : SMul k (Alg13 k) := ⟨fun c x => ⟨fun b => c * x.coeff b⟩⟩

instance : AddCommGroup (Alg13 k) where
  add_assoc a b c := by apply Alg13.ext; intro x; exact add_assoc _ _ _
  zero_add a := by apply Alg13.ext; intro x; exact zero_add _
  add_zero a := by apply Alg13.ext; intro x; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply Alg13.ext; intro x; exact zero_nsmul _
  nsmul_succ n a := by apply Alg13.ext; intro x; exact succ_nsmul _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply Alg13.ext; intro x; exact neg_add_cancel _
  add_comm a b := by apply Alg13.ext; intro x; exact add_comm _ _
  sub_eq_add_neg a b := by apply Alg13.ext; intro x; exact sub_eq_add_neg _ _

instance : Module k (Alg13 k) where
  one_smul a := by apply Alg13.ext; intro x; exact one_mul _
  mul_smul r s a := by apply Alg13.ext; intro x; exact mul_assoc _ _ _
  smul_zero r := by apply Alg13.ext; intro x; exact mul_zero _
  smul_add r a b := by apply Alg13.ext; intro x; exact mul_add _ _ _
  add_smul r s a := by apply Alg13.ext; intro x; exact add_mul _ _ _
  zero_smul a := by apply Alg13.ext; intro x; exact zero_mul _

def oneVal : Alg13 k := basisVec .e0 + basisVec .e1

def mulVal (x y : Alg13 k) : Alg13 k :=
  ⟨fun z => ∑ p : Basis13, ∑ q : Basis13,
    if Basis13.mul p q = some z then x.coeff p * y.coeff q else 0⟩

instance : One (Alg13 k) := ⟨oneVal⟩
instance : Mul (Alg13 k) := ⟨mulVal⟩

@[simp] lemma zero_coeff (b : Basis13) : (0 : Alg13 k).coeff b = 0 := rfl
@[simp] lemma add_coeff (x y : Alg13 k) (b : Basis13) : (x + y).coeff b = x.coeff b + y.coeff b := rfl
@[simp] lemma neg_coeff (x : Alg13 k) (b : Basis13) : (-x).coeff b = -x.coeff b := rfl
@[simp] lemma sub_coeff (x y : Alg13 k) (b : Basis13) : (x - y).coeff b = x.coeff b - y.coeff b := rfl
@[simp] lemma smul_coeff (c : k) (x : Alg13 k) (b : Basis13) : (c • x).coeff b = c * x.coeff b := rfl
@[simp] lemma basisVec_coeff (a b : Basis13) :
    (basisVec a : Alg13 k).coeff b = if b = a then 1 else 0 := rfl

lemma one_eq : (1 : Alg13 k) = basisVec .e0 + basisVec .e1 := rfl

lemma one_coeff (b : Basis13) :
    (1 : Alg13 k).coeff b = (if b = .e0 then 1 else 0) + (if b = .e1 then 1 else 0) := rfl

lemma mul_coeff (x y : Alg13 k) (z : Basis13) :
    (x * y).coeff z = ∑ p : Basis13, ∑ q : Basis13,
      if Basis13.mul p q = some z then x.coeff p * y.coeff q else 0 := rfl

private lemma mul_assoc_aux (x y z : Alg13 k) : (x * y) * z = x * (y * z) := by
  apply Alg13.ext; intro w
  have hlhs : ((x * y) * z).coeff w =
      ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13,
        if (Basis13.mul p q).bind (fun pq => Basis13.mul pq r) = some w
        then x.coeff p * y.coeff q * z.coeff r else 0 := by
    simp only [mul_coeff]
    calc
      ∑ pq : Basis13, ∑ r : Basis13,
          (if Basis13.mul pq r = some w then
            (∑ p : Basis13, ∑ q : Basis13,
              if Basis13.mul p q = some pq then x.coeff p * y.coeff q else 0) * z.coeff r
          else 0)
        = ∑ pq : Basis13, ∑ r : Basis13, ∑ p : Basis13, ∑ q : Basis13,
            if Basis13.mul pq r = some w ∧ Basis13.mul p q = some pq
            then x.coeff p * y.coeff q * z.coeff r else 0 := by
              congr 1; ext pq; congr 1; ext r
              by_cases h1 : Basis13.mul pq r = some w
              · simp only [h1, ↓reduceIte, true_and, Finset.sum_mul]
                congr 1; ext p; congr 1; ext q
                by_cases h2 : Basis13.mul p q = some pq <;> simp [h2]
              · simp [h1]
      _ = ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13, ∑ pq : Basis13,
            if Basis13.mul pq r = some w ∧ Basis13.mul p q = some pq
            then x.coeff p * y.coeff q * z.coeff r else 0 := by
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              congr 1; ext p
              rw [Finset.sum_comm]
              conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
              rw [Finset.sum_comm]
              congr 1; ext q; rw [Finset.sum_comm]
      _ = ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13,
            if (Basis13.mul p q).bind (fun pq => Basis13.mul pq r) = some w
            then x.coeff p * y.coeff q * z.coeff r else 0 := by
              congr 1; ext p; congr 1; ext q; congr 1; ext r
              cases hpq : Basis13.mul p q with
              | none => simp
              | some u =>
                simp only [Option.bind_some]
                rw [Finset.sum_eq_single u]
                · simp
                · intro pq _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ u) h
  have hrhs : (x * (y * z)).coeff w =
      ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13,
        if (Basis13.mul q r).bind (fun qr => Basis13.mul p qr) = some w
        then x.coeff p * (y.coeff q * z.coeff r) else 0 := by
    simp only [mul_coeff]
    calc
      ∑ p : Basis13, ∑ qr : Basis13,
          (if Basis13.mul p qr = some w then
            x.coeff p * (∑ q : Basis13, ∑ r : Basis13,
              if Basis13.mul q r = some qr then y.coeff q * z.coeff r else 0)
          else 0)
        = ∑ p : Basis13, ∑ qr : Basis13, ∑ q : Basis13, ∑ r : Basis13,
            if Basis13.mul p qr = some w ∧ Basis13.mul q r = some qr
            then x.coeff p * (y.coeff q * z.coeff r) else 0 := by
              congr 1; ext p; congr 1; ext qr
              by_cases h1 : Basis13.mul p qr = some w
              · simp only [h1, ↓reduceIte, true_and, Finset.mul_sum]
                congr 1; ext q; congr 1; ext r
                by_cases h2 : Basis13.mul q r = some qr <;> simp [h2]
              · simp [h1]
      _ = ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13, ∑ qr : Basis13,
            if Basis13.mul p qr = some w ∧ Basis13.mul q r = some qr
            then x.coeff p * (y.coeff q * z.coeff r) else 0 := by
              congr 1; ext p
              rw [Finset.sum_comm]
              congr 1; ext q; rw [Finset.sum_comm]
      _ = ∑ p : Basis13, ∑ q : Basis13, ∑ r : Basis13,
            if (Basis13.mul q r).bind (fun qr => Basis13.mul p qr) = some w
            then x.coeff p * (y.coeff q * z.coeff r) else 0 := by
              congr 1; ext p; congr 1; ext q; congr 1; ext r
              cases hqr : Basis13.mul q r with
              | none => simp
              | some u =>
                simp only [Option.bind_some]
                rw [Finset.sum_eq_single u]
                · simp
                · intro qr _ hne; simp [hne.symm]
                · intro h; exact absurd (Finset.mem_univ u) h
  rw [hlhs, hrhs]
  congr 1; ext p; congr 1; ext q; congr 1; ext r
  rw [Basis13.mul_assoc, mul_assoc]

@[simp] lemma e0_mul_coeff (x : Alg13 k) (w : Basis13) :
    (basisVec .e0 * x).coeff w = if Basis13.dst w = 0 then x.coeff w else 0 := by
  rw [mul_coeff]
  rw [Finset.sum_eq_single Basis13.e0]
  · simp only [Basis13.mul_e0_left_iff, basisVec_coeff, ↓reduceIte, one_mul]
    by_cases hw : Basis13.dst w = 0
    · simp [hw]
    · simp [hw]
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
  · intro h; exact absurd (Finset.mem_univ Basis13.e0) h

@[simp] lemma e1_mul_coeff (x : Alg13 k) (w : Basis13) :
    (basisVec .e1 * x).coeff w = if Basis13.dst w = 1 then x.coeff w else 0 := by
  rw [mul_coeff]
  rw [Finset.sum_eq_single Basis13.e1]
  · simp only [Basis13.mul_e1_left_iff, basisVec_coeff, ↓reduceIte, one_mul]
    by_cases hw : Basis13.dst w = 1
    · simp [hw]
    · simp [hw]
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
  · intro h; exact absurd (Finset.mem_univ Basis13.e1) h

@[simp] lemma mul_e0_coeff (x : Alg13 k) (w : Basis13) :
    (x * basisVec .e0).coeff w = if Basis13.src w = 0 then x.coeff w else 0 := by
  rw [mul_coeff]
  have : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then x.coeff p * (basisVec .e0 : Alg13 k).coeff q else 0) =
      if p = w ∧ Basis13.src w = 0 then x.coeff w else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.e0]
    · simp only [Basis13.mul_e0_right_iff, basisVec_coeff, ↓reduceIte, mul_one]
      by_cases h : p = w ∧ Basis13.src w = 0
      · rcases h with ⟨rfl, hs⟩; simp [hs]
      · simp [h]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.e0) h
  simp_rw [this]
  by_cases hw : Basis13.src w = 0 <;> simp [hw]

@[simp] lemma mul_e1_coeff (x : Alg13 k) (w : Basis13) :
    (x * basisVec .e1).coeff w = if Basis13.src w = 1 then x.coeff w else 0 := by
  rw [mul_coeff]
  have : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then x.coeff p * (basisVec .e1 : Alg13 k).coeff q else 0) =
      if p = w ∧ Basis13.src w = 1 then x.coeff w else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.e1]
    · simp only [Basis13.mul_e1_right_iff, basisVec_coeff, ↓reduceIte, mul_one]
      by_cases h : p = w ∧ Basis13.src w = 1
      · rcases h with ⟨rfl, hs⟩; simp [hs]
      · simp [h]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.e1) h
  simp_rw [this]
  by_cases hw : Basis13.src w = 1 <;> simp [hw]

private lemma left_distrib_aux (a b c : Alg13 k) : a * (b + c) = a * b + a * c := by
  apply Alg13.ext; intro w; simp only [mul_coeff, add_coeff, mul_add]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext p; congr 1; ext q; split_ifs <;> simp

private lemma right_distrib_aux (a b c : Alg13 k) : (a + b) * c = a * c + b * c := by
  apply Alg13.ext; intro w; simp only [mul_coeff, add_coeff, add_mul]
  simp only [← Finset.sum_add_distrib]
  congr 1; ext p; congr 1; ext q; split_ifs <;> simp

private lemma one_mul_aux (x : Alg13 k) : 1 * x = x := by
  rw [one_eq, right_distrib_aux]
  apply Alg13.ext; intro w
  simp only [add_coeff, e0_mul_coeff, e1_mul_coeff]
  cases w <;> simp [Basis13.dst]

private lemma mul_one_aux (x : Alg13 k) : x * 1 = x := by
  rw [one_eq, left_distrib_aux]
  apply Alg13.ext; intro w
  simp only [add_coeff, mul_e0_coeff, mul_e1_coeff]
  cases w <;> simp [Basis13.src]

instance : Ring (Alg13 k) where
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  left_distrib := left_distrib_aux
  right_distrib := right_distrib_aux
  zero_mul a := by apply Alg13.ext; intro w; simp [mul_coeff]
  mul_zero a := by apply Alg13.ext; intro w; simp [mul_coeff]

instance : Algebra k (Alg13 k) :=
  Algebra.ofModule
    (fun c x y => by
      apply Alg13.ext; intro w; simp only [mul_coeff, smul_coeff, Finset.mul_sum]
      congr 1; ext p; congr 1; ext q; split_ifs <;> ring)
    (fun c x y => by
      apply Alg13.ext; intro w; simp only [mul_coeff, smul_coeff, Finset.mul_sum]
      congr 1; ext p; congr 1; ext q; split_ifs <;> ring)

def toFunLinearEquiv : Alg13 k ≃ₗ[k] (Basis13 → k) where
  toFun := Alg13.coeff
  invFun := Alg13.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma finite_alg13 : Module.Finite k (Alg13 k) :=
  Module.Finite.equiv toFunLinearEquiv.symm

@[simp] lemma mul_basisVec_basisVec (a b : Basis13) :
    (basisVec a : Alg13 k) * basisVec b =
      match Basis13.mul a b with
      | some c => basisVec c
      | none => 0 := by
  apply Alg13.ext; intro w
  rw [mul_coeff]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · cases Basis13.mul a b with
      | none => simp
      | some c => by_cases hcw : w = c <;> simp [hcw, eq_comm]
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ b) h
  · intro p _ hp; apply Finset.sum_eq_zero; intro q _; simp [hp]
  · intro h; exact absurd (Finset.mem_univ a) h

@[simp] lemma mul_coeff_e0 (x y : Alg13 k) :
    (x * y).coeff .e0 = x.coeff .e0 * y.coeff .e0 := by
  rw [mul_coeff]
  simp_rw [Basis13.mul_eq_e0_iff]
  rw [Finset.sum_eq_single Basis13.e0]
  · rw [Finset.sum_eq_single Basis13.e0]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.e0) h
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ Basis13.e0) h

@[simp] lemma mul_coeff_e1 (x y : Alg13 k) :
    (x * y).coeff .e1 = x.coeff .e1 * y.coeff .e1 := by
  rw [mul_coeff]
  simp_rw [Basis13.mul_eq_e1_iff]
  rw [Finset.sum_eq_single Basis13.e1]
  · rw [Finset.sum_eq_single Basis13.e1]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.e1) h
  · intro p _ hp; simp [hp]
  · intro h; exact absurd (Finset.mem_univ Basis13.e1) h

@[simp] lemma mul_b1_eq_smul (a : Alg13 k) :
    a * basisVec .b1 = a.coeff .e0 • basisVec .b1 := by
  apply Alg13.ext; intro w
  rw [mul_coeff]
  have : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then a.coeff p * (basisVec .b1 : Alg13 k).coeff q else 0) =
      if p = .e0 ∧ w = .b1 then a.coeff .e0 else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.b1]
    · rw [Basis13.mul_b1_eq]
      split_ifs <;> simp_all
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.b1) h
  simp_rw [this]
  by_cases hw : w = .b1
  · subst hw; simp
  · simp [hw]

/-!
## Part 2: Radical filtration and simple-preserving duality
-/

def radPow (d : ℕ) : Ideal (Alg13 k) where
  carrier := {x : Alg13 k | ∀ b : Basis13, Basis13.deg b < d → x.coeff b = 0}
  add_mem' hx hy b hb := by simp [hx b hb, hy b hb]
  zero_mem' b _ := rfl
  smul_mem' a x hx b hb := by
    change (a * x).coeff b = 0
    rw [mul_coeff]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    split_ifs with h
    · have hd := Basis13.mul_deg h
      have hq : Basis13.deg q < d := by omega
      rw [hx q hq, mul_zero]
    · rfl

lemma radPow_isTwoSided (d : ℕ) : (radPow (k := k) d).IsTwoSided where
  mul_mem_of_left b {_} ha w hw := by
    rw [mul_coeff]
    apply Finset.sum_eq_zero; intro p _
    apply Finset.sum_eq_zero; intro q _
    split_ifs with h
    · have hd := Basis13.mul_deg h
      have hp : Basis13.deg p < d := by omega
      rw [ha p hp, zero_mul]
    · rfl

lemma radPow_mul_le (d₁ d₂ : ℕ) :
    radPow (k := k) d₁ * radPow d₂ ≤ radPow (d₁ + d₂) := by
  rw [Submodule.mul_le]
  intro x hx y hy w hw
  rw [mul_coeff]
  apply Finset.sum_eq_zero; intro p _
  apply Finset.sum_eq_zero; intro q _
  split_ifs with h
  · have hd := Basis13.mul_deg h
    by_cases hp : Basis13.deg p < d₁
    · rw [hx p hp, zero_mul]
    · have hq : Basis13.deg q < d₂ := by omega
      rw [hy q hq, mul_zero]
  · rfl

lemma radPow_five_eq_bot : radPow (k := k) 5 = ⊥ := by
  ext x
  simp only [Submodule.mem_bot]
  constructor
  · intro hx
    apply Alg13.ext; intro b
    exact hx b (Nat.lt_succ_of_le (Basis13.deg_le_four b))
  · rintro rfl b _
    rfl

lemma radPow_zero_eq_top : radPow (k := k) 0 = ⊤ := by
  ext x
  simp [radPow]

lemma radPow_antitone {d₁ d₂ : ℕ} (h : d₁ ≤ d₂) : radPow (k := k) d₂ ≤ radPow d₁ :=
  fun _ hx b hb => hx b (lt_of_lt_of_le hb h)

lemma mem_radPow_one_iff (x : Alg13 k) :
    x ∈ radPow 1 ↔ x.coeff .e0 = 0 ∧ x.coeff .e1 = 0 := by
  constructor
  · intro hx
    exact ⟨hx .e0 (by decide), hx .e1 (by decide)⟩
  · rintro ⟨h0, h1⟩ b hb
    have hdeg : Basis13.deg b = 0 := by omega
    rcases (Basis13.deg_eq_zero_iff b).mp hdeg with rfl | rfl <;> assumption

lemma pow_mem_radPow {x : Alg13 k} (hx : x ∈ radPow 1) : ∀ n : ℕ, x ^ n ∈ radPow n
  | 0 => by rw [pow_zero, radPow_zero_eq_top]; trivial
  | n + 1 => by
    rw [pow_succ]
    exact radPow_mul_le n 1 (Submodule.mul_mem_mul (pow_mem_radPow hx n) hx)

lemma pow_five_eq_zero_of_mem_rad {x : Alg13 k} (hx : x ∈ radPow 1) : x ^ 5 = 0 := by
  have h := pow_mem_radPow hx 5
  rw [radPow_five_eq_bot] at h
  exact h

def tauAlgEquiv : Alg13 k ≃ₐ[k] (Alg13 k)ᵐᵒᵖ where
  toFun x := MulOpposite.op ⟨fun b => x.coeff (Basis13.tau b)⟩
  invFun y := ⟨fun b => y.unop.coeff (Basis13.tau b)⟩
  left_inv x := by apply Alg13.ext; intro b; simp [Basis13.tau_involutive]
  right_inv y := by
    apply MulOpposite.unop_injective
    apply Alg13.ext; intro b; simp [Basis13.tau_involutive]
  map_mul' x y := by
    apply MulOpposite.unop_injective
    apply Alg13.ext; intro w
    change (x * y).coeff (Basis13.tau w) =
      (⟨fun b => y.coeff (Basis13.tau b)⟩ * ⟨fun b => x.coeff (Basis13.tau b)⟩ : Alg13 k).coeff w
    simp only [mul_coeff]
    let htauEquiv : Basis13 ≃ Basis13 :=
      ⟨Basis13.tau, Basis13.tau, Basis13.tau_involutive, Basis13.tau_involutive⟩
    calc
      ∑ p : Basis13, ∑ q : Basis13,
          (if Basis13.mul p q = some (Basis13.tau w) then x.coeff p * y.coeff q else 0)
        = ∑ q : Basis13, ∑ p : Basis13,
            (if Basis13.mul p q = some (Basis13.tau w) then y.coeff q * x.coeff p else 0) := by
              rw [Finset.sum_comm]
              congr 1; ext q; congr 1; ext p; split_ifs <;> ring
      _ = ∑ q' : Basis13, ∑ p' : Basis13,
            (if Basis13.mul (Basis13.tau p') (Basis13.tau q') = some (Basis13.tau w)
             then y.coeff (Basis13.tau q') * x.coeff (Basis13.tau p') else 0) := by
              refine Fintype.sum_equiv htauEquiv.symm _ _ fun q => ?_
              refine Fintype.sum_equiv htauEquiv.symm _ _ fun p => ?_
              simp [htauEquiv, Basis13.tau_involutive]
      _ = ∑ q' : Basis13, ∑ p' : Basis13,
            (if Basis13.mul q' p' = some w
             then y.coeff (Basis13.tau q') * x.coeff (Basis13.tau p') else 0) := by
              congr 1; ext q'; congr 1; ext p'
              have hiff : Basis13.mul (Basis13.tau p') (Basis13.tau q') = some (Basis13.tau w) ↔
                  Basis13.mul q' p' = some w := by
                rw [← Basis13.tau_anti]
                cases Basis13.mul q' p' with
                | none => simp
                | some u =>
                  simp only [Option.map_some, Option.some.injEq]
                  constructor
                  · intro h; simpa [Basis13.tau_involutive] using congrArg Basis13.tau h
                  · intro h; rw [h]
              simp [hiff]
  map_add' _ _ := rfl
  commutes' c := by
    apply MulOpposite.unop_injective
    apply Alg13.ext; intro b
    change (c • (1 : Alg13 k)).coeff (Basis13.tau b) = (c • (1 : Alg13 k)).coeff b
    cases b <;> simp [one_coeff, Basis13.tau]

end RingStructure

section FieldProperties

variable {k : Type} [Field k]

private lemma idempotent_eq_zero_of_mem_rad {x : Alg13 k}
    (hidem : IsIdempotentElem x) (hrad : x ∈ radPow 1) : x = 0 := by
  have hpow : ∀ n : ℕ, 1 ≤ n → x ^ n = x := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero => simp
      | succ m' => rw [pow_succ, ih (by omega), hidem]
  rw [← hpow 5 (by omega)]
  exact pow_five_eq_zero_of_mem_rad hrad

lemma isPrimitiveIdempotent_e0 : IsPrimitiveIdempotent (basisVec .e0 : Alg13 k) := by
  refine ⟨by simp [IsIdempotentElem, Basis13.mul, Basis13.dst], ?_, ?_⟩
  · intro h
    have := congrArg (fun a : Alg13 k => a.coeff .e0) h
    simp at this
  · intro x y hx hy hxy hyx heq
    have hx_e0 : x * basisVec .e0 = x := by
      calc x * basisVec .e0 = x * (x + y) := by rw [heq]
        _ = x * x + x * y := mul_add _ _ _
        _ = x := by rw [hx, hxy, add_zero]
    have hx_e1 : x.coeff .e1 = 0 := by
      have := congrArg (fun a : Alg13 k => a.coeff .e1) hx_e0
      simpa [Basis13.src] using this.symm
    have hc : x.coeff .e0 * x.coeff .e0 = x.coeff .e0 := by
      have := congrArg (fun a : Alg13 k => a.coeff .e0) hx
      simpa using this
    have hc01 : x.coeff .e0 = 0 ∨ x.coeff .e0 = 1 := by
      have : x.coeff .e0 * (x.coeff .e0 - 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hc01 with h0 | h1
    · left
      exact idempotent_eq_zero_of_mem_rad hx ((mem_radPow_one_iff x).mpr ⟨h0, hx_e1⟩)
    · right
      have hy0 : y.coeff .e0 = 0 := by
        have := congrArg (fun a : Alg13 k => a.coeff .e0) heq
        simpa [h1] using this.symm
      have hy1 : y.coeff .e1 = 0 := by
        have := congrArg (fun a : Alg13 k => a.coeff .e1) heq
        simpa [hx_e1] using this.symm
      exact idempotent_eq_zero_of_mem_rad hy ((mem_radPow_one_iff y).mpr ⟨hy0, hy1⟩)

lemma isPrimitiveIdempotent_e1 : IsPrimitiveIdempotent (basisVec .e1 : Alg13 k) := by
  refine ⟨by simp [IsIdempotentElem, Basis13.mul, Basis13.dst], ?_, ?_⟩
  · intro h
    have := congrArg (fun a : Alg13 k => a.coeff .e1) h
    simp at this
  · intro x y hx hy hxy hyx heq
    have hx_e1 : x * basisVec .e1 = x := by
      calc x * basisVec .e1 = x * (x + y) := by rw [heq]
        _ = x * x + x * y := mul_add _ _ _
        _ = x := by rw [hx, hxy, add_zero]
    have hx_e0 : x.coeff .e0 = 0 := by
      have := congrArg (fun a : Alg13 k => a.coeff .e0) hx_e1
      simpa [Basis13.src] using this.symm
    have hc : x.coeff .e1 * x.coeff .e1 = x.coeff .e1 := by
      have := congrArg (fun a : Alg13 k => a.coeff .e1) hx
      simpa using this
    have hc01 : x.coeff .e1 = 0 ∨ x.coeff .e1 = 1 := by
      have : x.coeff .e1 * (x.coeff .e1 - 1) = 0 := by linear_combination hc
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases hc01 with h0 | h1
    · left
      exact idempotent_eq_zero_of_mem_rad hx ((mem_radPow_one_iff x).mpr ⟨hx_e0, h0⟩)
    · right
      have hy0 : y.coeff .e0 = 0 := by
        have := congrArg (fun a : Alg13 k => a.coeff .e0) heq
        simpa [hx_e0] using this.symm
      have hy1 : y.coeff .e1 = 0 := by
        have := congrArg (fun a : Alg13 k => a.coeff .e1) heq
        simpa [h1] using this.symm
      exact idempotent_eq_zero_of_mem_rad hy ((mem_radPow_one_iff y).mpr ⟨hy0, hy1⟩)

lemma hasSimplePreservingDuality_alg13 : HasSimplePreservingDuality k (Alg13 k) := by
  refine ⟨tauAlgEquiv, 2, ![basisVec .e0, basisVec .e1], ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Alg13.ext; intro b
    change x.coeff (Basis13.tau (Basis13.tau b)) = x.coeff b
    rw [Basis13.tau_involutive]
  · intro i
    fin_cases i
    · exact isPrimitiveIdempotent_e0
    · exact isPrimitiveIdempotent_e1
  · intro i j hij
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · simp [Basis13.mul, Basis13.dst]
    · simp [Basis13.mul, Basis13.dst]
    · exact absurd rfl hij
  · simp [Fin.sum_univ_two]
    rfl
  · intro i
    fin_cases i
    · apply MulOpposite.unop_injective
      apply Alg13.ext; intro b; cases b <;> simp [tauAlgEquiv, Basis13.tau]
    · apply MulOpposite.unop_injective
      apply Alg13.ext; intro b; cases b <;> simp [tauAlgEquiv, Basis13.tau]

/-!
## Part 3: `Alg13 k` is not quasi-hereditary
-/

lemma radPow_one_le_jacobson : radPow (k := k) 1 ≤ Ring.jacobson (Alg13 k) := by
  rw [Ring.jacobson_eq_sInf_isMaximal]
  refine le_sInf fun M hM => ?_
  intro r hr
  by_contra hrM
  have hlt : M < M ⊔ Ideal.span {r} := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro heq
    have hmem : r ∈ M ⊔ Ideal.span {r} := Submodule.mem_sup_right (Ideal.subset_span rfl)
    rw [← heq] at hmem
    exact hrM hmem
  have hsup : M ⊔ Ideal.span {r} = ⊤ := hM.1.2 (M ⊔ Ideal.span {r}) hlt
  have h1 : (1 : Alg13 k) ∈ M ⊔ Ideal.span {r} := by rw [hsup]; trivial
  rcases Submodule.mem_sup.mp h1 with ⟨m, hm, s, hs, hms⟩
  rcases Submodule.mem_span_singleton.mp hs with ⟨a, rfl⟩
  have hu : a * r ∈ radPow 1 := (radPow 1).mul_mem_left a hr
  set u := a * r
  have hu5 : u ^ 5 = 0 := pow_five_eq_zero_of_mem_rad hu
  have hmul : (1 + u + u ^ 2 + u ^ 3 + u ^ 4) * m = 1 := by
    have hm_eq : m = 1 - u := eq_sub_of_add_eq hms
    rw [hm_eq]
    have hgeom : (1 + u + u ^ 2 + u ^ 3 + u ^ 4) * (1 - u) = 1 - u ^ 5 := by
      noncomm_ring
    rw [hgeom, hu5, sub_zero]
  have h1M : (1 : Alg13 k) ∈ M := hmul ▸ M.mul_mem_left _ hm
  exact hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1M)

private lemma idempotent_geom_inv {e t : Alg13 k}
    (he : e * e = e) (ht_left : e * t = t) (ht_right : t * e = t) (ht5 : t ^ 5 = 0) :
    (e + t + t ^ 2 + t ^ 3 + t ^ 4) * (e - t) = e := by
  have h2 : t ^ 2 * e = t ^ 2 := by rw [pow_two, mul_assoc, ht_right]
  have h3 : t ^ 3 * e = t ^ 3 := by rw [pow_succ, mul_assoc, ht_right]
  have h4 : t ^ 4 * e = t ^ 4 := by rw [pow_succ, mul_assoc, ht_right]
  have hp2 : t * t = t ^ 2 := (pow_two t).symm
  have hp3 : t ^ 2 * t = t ^ 3 := (pow_succ t 2).symm
  have hp4 : t ^ 3 * t = t ^ 4 := (pow_succ t 3).symm
  have hp5 : t ^ 4 * t = t ^ 5 := (pow_succ t 4).symm
  calc
    (e + t + t ^ 2 + t ^ 3 + t ^ 4) * (e - t)
      = (e * e - e * t) + (t * e - t * t) + (t ^ 2 * e - t ^ 2 * t) +
        (t ^ 3 * e - t ^ 3 * t) + (t ^ 4 * e - t ^ 4 * t) := by noncomm_ring
    _ = (e - t) + (t - t ^ 2) + (t ^ 2 - t ^ 3) + (t ^ 3 - t ^ 4) + (t ^ 4 - t ^ 5) := by
          rw [he, ht_left, ht_right, h2, h3, h4, hp2, hp3, hp4, hp5]
    _ = e - t ^ 5 := by abel
    _ = e := by rw [ht5, sub_zero]

lemma no_nonzero_heredity_ideal (J : Ideal (Alg13 k)) (hJ2 : J.IsTwoSided)
    (hne : J ≠ ⊥) (hidem : J * J = J) (hjrj : J * Ring.jacobson (Alg13 k) * J = ⊥) : False := by
  have hnotle : ¬ J ≤ radPow 1 := by
    intro hle
    have mul_le_mul' : ∀ {I₁ I₂ K₁ K₂ : Ideal (Alg13 k)}, I₁ ≤ K₁ → I₂ ≤ K₂ → I₁ * I₂ ≤ K₁ * K₂ :=
      fun h₁ h₂ => Submodule.mul_le.mpr fun a ha b hb => Submodule.mul_mem_mul (h₁ ha) (h₂ hb)
    have h2 : J ≤ radPow 2 := by
      calc J = J * J := hidem.symm
        _ ≤ radPow 1 * radPow 1 := mul_le_mul' hle hle
        _ ≤ radPow 2 := radPow_mul_le 1 1
    have h4 : J ≤ radPow 4 := by
      calc J = J * J := hidem.symm
        _ ≤ radPow 2 * radPow 2 := mul_le_mul' h2 h2
        _ ≤ radPow 4 := radPow_mul_le 2 2
    have h5 : J ≤ radPow 5 := by
      calc J = J * J := hidem.symm
        _ ≤ radPow 4 * radPow 1 := mul_le_mul' h4 hle
        _ ≤ radPow 5 := radPow_mul_le 4 1
    rw [radPow_five_eq_bot] at h5
    exact hne (le_bot_iff.mp h5)
  have hex : ∃ x ∈ J, x ∉ radPow 1 := by
    by_contra h
    push Not at h
    exact hnotle h
  rcases hex with ⟨x, hxJ, hxnotrad⟩
  have hne01 : x.coeff .e0 ≠ 0 ∨ x.coeff .e1 ≠ 0 := by
    by_contra h
    push Not at h
    exact hxnotrad ((mem_radPow_one_iff x).mpr h)
  have hjrj_pt : ∀ a ∈ J, ∀ r ∈ Ring.jacobson (Alg13 k), ∀ b ∈ J, a * r * b = 0 := by
    intro a ha r hr b hb
    have hmem : a * r * b ∈ J * Ring.jacobson (Alg13 k) * J :=
      Submodule.mul_mem_mul (Submodule.mul_mem_mul ha hr) hb
    rw [hjrj] at hmem
    exact hmem
  rcases hne01 with hc0 | hc1
  · set c := x.coeff .e0
    set e := (basisVec .e0 : Alg13 k)
    have he : e * e = e := by simp [e, Basis13.mul, Basis13.dst]
    have huJ : e * x * e ∈ J := hJ2.mul_mem_of_left e (J.mul_mem_left e hxJ)
    set u := e * x * e
    set r := u - c • e
    have hr_rad : r ∈ radPow 1 := by
      rw [mem_radPow_one_iff]
      constructor
      · simp [r, u, e, c, Basis13.src, Basis13.dst]
      · simp [r, u, e, Basis13.src]
    have hr_left : e * r = r := by
      apply Alg13.ext; intro w
      simp only [r, u, e, sub_coeff, smul_coeff, e0_mul_coeff, mul_e0_coeff, basisVec_coeff]
      cases w <;> simp [Basis13.src, Basis13.dst]
    have hr_right : r * e = r := by
      apply Alg13.ext; intro w
      simp only [r, u, e, sub_coeff, smul_coeff, mul_e0_coeff, e0_mul_coeff, basisVec_coeff]
      cases w <;> simp [Basis13.src, Basis13.dst]
    set t := -(c⁻¹ • r)
    have ht_rad : t ∈ radPow 1 :=
      (radPow 1).neg_mem (Algebra.smul_def c⁻¹ r ▸ (radPow 1).mul_mem_left _ hr_rad)
    have ht_left : e * t = t := by simp [t, mul_neg, Algebra.mul_smul_comm, hr_left]
    have ht_right : t * e = t := by simp [t, neg_mul, Algebra.smul_mul_assoc, hr_right]
    have hu_eq : u = c • (e - t) := by
      simp [t, r, smul_add, smul_smul, mul_inv_cancel₀ hc0]
    have heJ : e ∈ J := by
      set v := c⁻¹ • (e + t + t ^ 2 + t ^ 3 + t ^ 4)
      have hvu : v * u = e := by
        rw [hu_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hc0, one_smul]
        exact idempotent_geom_inv he ht_left ht_right (pow_five_eq_zero_of_mem_rad ht_rad)
      exact hvu ▸ J.mul_mem_left v huJ
    have hb1a1_rad : (basisVec .b1a1 : Alg13 k) ∈ Ring.jacobson (Alg13 k) :=
      radPow_one_le_jacobson ((mem_radPow_one_iff _).mpr ⟨by simp, by simp⟩)
    have hzero := hjrj_pt e heJ (basisVec .b1a1) hb1a1_rad e heJ
    have hcoeff := congrArg (fun a : Alg13 k => a.coeff .b1a1) hzero
    simp [e, Basis13.mul, Basis13.src, Basis13.dst] at hcoeff
  · set c := x.coeff .e1
    set e := (basisVec .e1 : Alg13 k)
    have he : e * e = e := by simp [e, Basis13.mul, Basis13.dst]
    have huJ : e * x * e ∈ J := hJ2.mul_mem_of_left e (J.mul_mem_left e hxJ)
    set u := e * x * e
    set r := u - c • e
    have hr_rad : r ∈ radPow 1 := by
      rw [mem_radPow_one_iff]
      constructor
      · simp [r, u, e, Basis13.src]
      · simp [r, u, e, c, Basis13.src, Basis13.dst]
    have hr_left : e * r = r := by
      apply Alg13.ext; intro w
      simp only [r, u, e, sub_coeff, smul_coeff, e1_mul_coeff, mul_e1_coeff, basisVec_coeff]
      cases w <;> simp [Basis13.src, Basis13.dst]
    have hr_right : r * e = r := by
      apply Alg13.ext; intro w
      simp only [r, u, e, sub_coeff, smul_coeff, mul_e1_coeff, e1_mul_coeff, basisVec_coeff]
      cases w <;> simp [Basis13.src, Basis13.dst]
    set t := -(c⁻¹ • r)
    have ht_rad : t ∈ radPow 1 :=
      (radPow 1).neg_mem (Algebra.smul_def c⁻¹ r ▸ (radPow 1).mul_mem_left _ hr_rad)
    have ht_left : e * t = t := by simp [t, mul_neg, Algebra.mul_smul_comm, hr_left]
    have ht_right : t * e = t := by simp [t, neg_mul, Algebra.smul_mul_assoc, hr_right]
    have hu_eq : u = c • (e - t) := by
      simp [t, r, smul_add, smul_smul, mul_inv_cancel₀ hc1]
    have heJ : e ∈ J := by
      set v := c⁻¹ • (e + t + t ^ 2 + t ^ 3 + t ^ 4)
      have hvu : v * u = e := by
        rw [hu_eq, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
          inv_mul_cancel₀ hc1, one_smul]
        exact idempotent_geom_inv he ht_left ht_right (pow_five_eq_zero_of_mem_rad ht_rad)
      exact hvu ▸ J.mul_mem_left v huJ
    have ha2b2_rad : (basisVec .a2b2 : Alg13 k) ∈ Ring.jacobson (Alg13 k) :=
      radPow_one_le_jacobson ((mem_radPow_one_iff _).mpr ⟨by simp, by simp⟩)
    have hzero := hjrj_pt e heJ (basisVec .a2b2) ha2b2_rad e heJ
    have hcoeff := congrArg (fun a : Alg13 k => a.coeff .a2b2) hzero
    simp [e, Basis13.mul, Basis13.src, Basis13.dst] at hcoeff

private lemma exists_first_ne_bot {A : Type*} [Ring A] [Nontrivial A]
    (m : ℕ) (J : Fin (m + 1) → Ideal A) (h0 : J 0 = ⊥) (hm : J (Fin.last m) = ⊤) :
    ∃ i : Fin m, J i.castSucc = ⊥ ∧ J i.succ ≠ ⊥ := by
  induction m with
  | zero =>
    have : (⊥ : Ideal A) = ⊤ := by
      rw [← h0, ← hm]; rfl
    exact absurd this bot_ne_top
  | succ m ih =>
    by_cases h1 : J ⟨1, by omega⟩ = ⊥
    · let J' : Fin (m + 1) → Ideal A := fun j => J j.succ
      have h0' : J' 0 = ⊥ := h1
      have hm' : J' (Fin.last m) = ⊤ := hm
      rcases ih J' h0' hm' with ⟨i, hi0, hi1⟩
      exact ⟨i.succ, hi0, hi1⟩
    · exact ⟨0, h0, h1⟩

private lemma heredity_of_map_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (e : A ≃+* B) (I : Ideal A) (hI : I.IsTwoSided)
    (hH : IsHeredityIdeal (Ideal.map e.toRingHom I)) :
    I * I = I ∧ I * Ring.jacobson A * I = ⊥ := by
  have hmap_mem : ∀ (K : Ideal A) (x : A), e x ∈ Ideal.map e.toRingHom K ↔ x ∈ K := by
    intro K x
    constructor
    · intro hx
      have hle : Ideal.map e.toRingHom K ≤ Ideal.comap e.symm.toRingHom K := by
        rw [Ideal.map_le_iff_le_comap]
        intro y hy
        change e.symm (e y) ∈ K
        simpa using hy
      have hx' := hle hx
      change e.symm (e x) ∈ K at hx'
      simpa using hx'
    · exact fun hx => Ideal.mem_map_of_mem e.toRingHom hx
  constructor
  · apply le_antisymm
    · rw [Submodule.mul_le]
      intro a ha b _
      exact hI.mul_mem_of_left b ha
    · intro x hx
      have hex : e x ∈ Ideal.map e.toRingHom I := Ideal.mem_map_of_mem e.toRingHom hx
      rw [← hH.2.1] at hex
      have hmul_le : Ideal.map e.toRingHom I * Ideal.map e.toRingHom I ≤
          Ideal.map e.toRingHom (I * I) := by
        rw [Submodule.mul_le]
        intro u hu v hv
        rcases e.surjective u with ⟨a, rfl⟩
        rcases e.surjective v with ⟨b, rfl⟩
        rw [hmap_mem] at hu hv
        rw [← map_mul]
        exact Ideal.mem_map_of_mem e.toRingHom (Submodule.mul_mem_mul hu hv)
      exact (hmap_mem (I * I) x).mp (hmul_le hex)
  · rw [eq_bot_iff, Submodule.mul_le]
    intro ab hab c hc
    have hsurj : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
    exact Submodule.mul_induction_on hab
      (fun a ha r hr => by
        have hqa : e a ∈ Ideal.map e.toRingHom I := Ideal.mem_map_of_mem e.toRingHom ha
        have hqc : e c ∈ Ideal.map e.toRingHom I := Ideal.mem_map_of_mem e.toRingHom hc
        have hqr : e r ∈ Ring.jacobson B :=
          Ring.map_jacobson_le (f := e.toRingHom) ⟨r, hr, rfl⟩
        have hprod : e a * e r * e c ∈
            Ideal.map e.toRingHom I * Ring.jacobson B * Ideal.map e.toRingHom I :=
          Submodule.mul_mem_mul (Submodule.mul_mem_mul hqa hqr) hqc
        rw [hH.2.2.1] at hprod
        have hq0 : e (a * r * c) = 0 := by simpa [map_mul] using hprod
        exact e.injective (hq0.trans (map_zero e).symm))
      (fun x y ihx ihy => by
        rw [add_mul]
        exact add_mem ihx ihy)

lemma not_isQuasiHereditary_alg13 : ¬ IsQuasiHereditary (Alg13 k) := by
  intro ⟨m, J, hJ, h0, hm, _, hhered⟩
  have : Nontrivial (Alg13 k) := ⟨⟨1, 0, fun h => by
    have := congrArg (fun a : Alg13 k => a.coeff .e0) h
    simp [one_coeff] at this⟩⟩
  rcases exists_first_ne_bot m J h0 hm with ⟨i, hi_bot, hi_ne⟩
  have hH := hhered i
  have htwo : (J i.castSucc).IsTwoSided := hJ i.castSucc
  have hq_bij : Function.Bijective (Ideal.Quotient.mk (J i.castSucc)) := by
    refine ⟨?_, Ideal.Quotient.mk_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro a ha
    have hmem : a ∈ J i.castSucc := (Ideal.Quotient.eq_zero_iff_mem).mp ha
    rw [hi_bot] at hmem
    exact hmem
  let e := RingEquiv.ofBijective (Ideal.Quotient.mk (J i.castSucc)) hq_bij
  have ⟨hJ_idem, hJ_jrj⟩ := heredity_of_map_ringEquiv e (J i.succ) (hJ i.succ) hH
  exact no_nonzero_heredity_ideal (J i.succ) (hJ i.succ) hi_ne hJ_idem hJ_jrj

/-!
## Part 4: Finite global dimension (`gldim (Alg13 k) ≤ 4`)
-/

section GlobalDimension

open CategoryTheory

private lemma mul_a1_coeff_table (p w : Basis13) :
    Basis13.mul p .a1 = some w ↔
      (p = .e1 ∧ w = .a1) ∨
      (p = .b1 ∧ w = .b1a1) ∨
      (p = .b2 ∧ w = .b2a1) ∨
      (p = .a2b2 ∧ w = .a2b2a1) ∨
      (p = .b1a2b2 ∧ w = .b1a2b2a1) := by
  revert p w
  decide

private lemma mul_a2_coeff_table (p w : Basis13) :
    Basis13.mul p .a2 = some w ↔
      (p = .e1 ∧ w = .a2) ∨
      (p = .b1 ∧ w = .b1a2) := by
  revert p w
  decide

private lemma mul_b2_coeff_table (p w : Basis13) :
    Basis13.mul p .b2 = some w ↔
      (p = .e0 ∧ w = .b2) ∨
      (p = .a2 ∧ w = .a2b2) ∨
      (p = .b1a2 ∧ w = .b1a2b2) := by
  revert p w
  decide

private lemma mul_a1_coeff (x : Alg13 k) (w : Basis13) :
    (x * basisVec .a1).coeff w =
      match w with
      | .a1 => x.coeff .e1
      | .b1a1 => x.coeff .b1
      | .b2a1 => x.coeff .b2
      | .a2b2a1 => x.coeff .a2b2
      | .b1a2b2a1 => x.coeff .b1a2b2
      | _ => 0 := by
  rw [mul_coeff]
  have h1 : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then x.coeff p * (basisVec .a1 : Alg13 k).coeff q else 0) =
      if Basis13.mul p .a1 = some w then x.coeff p else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.a1]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.a1) h
  simp_rw [h1, mul_a1_coeff_table]
  cases w <;> simp

private lemma mul_a2_coeff (x : Alg13 k) (w : Basis13) :
    (x * basisVec .a2).coeff w =
      match w with
      | .a2 => x.coeff .e1
      | .b1a2 => x.coeff .b1
      | _ => 0 := by
  rw [mul_coeff]
  have h1 : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then x.coeff p * (basisVec .a2 : Alg13 k).coeff q else 0) =
      if Basis13.mul p .a2 = some w then x.coeff p else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.a2]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.a2) h
  simp_rw [h1, mul_a2_coeff_table]
  cases w <;> simp

private lemma mul_b2_coeff (x : Alg13 k) (w : Basis13) :
    (x * basisVec .b2).coeff w =
      match w with
      | .b2 => x.coeff .e0
      | .a2b2 => x.coeff .a2
      | .b1a2b2 => x.coeff .b1a2
      | _ => 0 := by
  rw [mul_coeff]
  have h1 : ∀ p : Basis13,
      (∑ q : Basis13, if Basis13.mul p q = some w then x.coeff p * (basisVec .b2 : Alg13 k).coeff q else 0) =
      if Basis13.mul p .b2 = some w then x.coeff p else 0 := by
    intro p
    rw [Finset.sum_eq_single Basis13.b2]
    · simp
    · intro q _ hq; simp [hq]
    · intro h; exact absurd (Finset.mem_univ Basis13.b2) h
  simp_rw [h1, mul_b2_coeff_table]
  cases w <;> simp

private def mulRight (u : Alg13 k) : Alg13 k →ₗ[Alg13 k] Alg13 k where
  toFun x := x * u
  map_add' _ _ := add_mul _ _ _
  map_smul' a x := mul_assoc a x u

@[simp] private lemma mulRight_apply (u x : Alg13 k) : mulRight u x = x * u := rfl

private def P0 (k : Type) [Field k] : Submodule (Alg13 k) (Alg13 k) where
  carrier := {x : Alg13 k | x * basisVec .e0 = x}
  add_mem' hx hy := by show ( _ + _ ) * _ = _; rw [add_mul, hx, hy]
  zero_mem' := zero_mul _
  smul_mem' a x hx := by show a * x * basisVec .e0 = a * x; rw [mul_assoc, hx]

private def P1 (k : Type) [Field k] : Submodule (Alg13 k) (Alg13 k) where
  carrier := {x : Alg13 k | x * basisVec .e1 = x}
  add_mem' hx hy := by show ( _ + _ ) * _ = _; rw [add_mul, hx, hy]
  zero_mem' := zero_mul _
  smul_mem' a x hx := by show a * x * basisVec .e1 = a * x; rw [mul_assoc, hx]

private def Lb2 (k : Type) [Field k] : Submodule (Alg13 k) (Alg13 k) :=
  LinearMap.range (mulRight (k := k) (basisVec .b2))

private def La2 (k : Type) [Field k] : Submodule (Alg13 k) (Alg13 k) :=
  LinearMap.range (mulRight (k := k) (basisVec .a2))

private structure S0 (k : Type) where
  val : k

private lemma S0.ext {k : Type} {x y : S0 k} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private structure S1 (k : Type) where
  val : k

private lemma S1.ext {k : Type} {x y : S1 k} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private instance : Zero (S0 k) := ⟨⟨0⟩⟩
private instance : Add (S0 k) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance : Neg (S0 k) := ⟨fun a => ⟨-a.val⟩⟩
private instance : Sub (S0 k) := ⟨fun a b => ⟨a.val - b.val⟩⟩
private instance : SMul ℕ (S0 k) := ⟨fun n a => ⟨n • a.val⟩⟩

private instance : AddCommGroup (S0 k) where
  add_assoc a b c := by apply S0.ext; exact add_assoc _ _ _
  zero_add a := by apply S0.ext; exact zero_add _
  add_zero a := by apply S0.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply S0.ext; exact zero_nsmul _
  nsmul_succ n a := by apply S0.ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by apply S0.ext; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply S0.ext; exact neg_add_cancel _
  add_comm a b := by apply S0.ext; exact add_comm _ _

private instance : Zero (S1 k) := ⟨⟨0⟩⟩
private instance : Add (S1 k) := ⟨fun a b => ⟨a.val + b.val⟩⟩
private instance : Neg (S1 k) := ⟨fun a => ⟨-a.val⟩⟩
private instance : Sub (S1 k) := ⟨fun a b => ⟨a.val - b.val⟩⟩
private instance : SMul ℕ (S1 k) := ⟨fun n a => ⟨n • a.val⟩⟩

private instance : AddCommGroup (S1 k) where
  add_assoc a b c := by apply S1.ext; exact add_assoc _ _ _
  zero_add a := by apply S1.ext; exact zero_add _
  add_zero a := by apply S1.ext; exact add_zero _
  nsmul := (· • ·)
  nsmul_zero a := by apply S1.ext; exact zero_nsmul _
  nsmul_succ n a := by apply S1.ext; exact succ_nsmul _ _
  sub_eq_add_neg a b := by apply S1.ext; exact sub_eq_add_neg _ _
  zsmul := zsmulRec
  neg_add_cancel a := by apply S1.ext; exact neg_add_cancel _
  add_comm a b := by apply S1.ext; exact add_comm _ _

private instance : Module (Alg13 k) (S0 k) where
  smul a s := ⟨a.coeff .e0 * s.val⟩
  one_smul s := by apply S0.ext; change (1 : Alg13 k).coeff .e0 * s.val = s.val; simp [one_coeff]
  mul_smul a b s := by apply S0.ext; change (a * b).coeff .e0 * s.val = a.coeff .e0 * (b.coeff .e0 * s.val); rw [mul_coeff_e0, mul_assoc]
  smul_zero a := by apply S0.ext; exact mul_zero _
  smul_add a s t := by apply S0.ext; exact mul_add _ _ _
  add_smul a b s := by apply S0.ext; exact add_mul _ _ _
  zero_smul s := by apply S0.ext; exact zero_mul _

private instance : Module (Alg13 k) (S1 k) where
  smul a s := ⟨a.coeff .e1 * s.val⟩
  one_smul s := by apply S1.ext; change (1 : Alg13 k).coeff .e1 * s.val = s.val; simp [one_coeff]
  mul_smul a b s := by apply S1.ext; change (a * b).coeff .e1 * s.val = a.coeff .e1 * (b.coeff .e1 * s.val); rw [mul_coeff_e1, mul_assoc]
  smul_zero a := by apply S1.ext; exact mul_zero _
  smul_add a s t := by apply S1.ext; exact mul_add _ _ _
  add_smul a b s := by apply S1.ext; exact add_mul _ _ _
  zero_smul s := by apply S1.ext; exact zero_mul _

private lemma shortExact_of_linearMaps {A : Type} [Ring A]
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g) :
    (ShortComplex.moduleCatMk f g (by
      ext x
      have hx : f x ∈ LinearMap.ker g := hex ▸ LinearMap.mem_range_self f x
      exact LinearMap.mem_ker.mp hx)).ShortExact :=
  { exact := (ShortComplex.moduleCat_exact_iff_range_eq_ker _).mpr hex
    mono_f := (ModuleCat.mono_iff_injective (ModuleCat.ofHom f)).mpr hf
    epi_g := (ModuleCat.epi_iff_surjective (ModuleCat.ofHom g)).mpr hg }

private lemma hasProjectiveDimensionLT_of_linearMaps {A : Type} [Ring A]
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (n : ℕ)
    (hX : HasProjectiveDimensionLT (ModuleCat.of A X) n)
    (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A Z) (n + 1) :=
  (shortExact_of_linearMaps f g hf hg hex).hasProjectiveDimensionLT_X₃ n hX hY

private lemma hasProjectiveDimensionLT_mid_of_linearMaps {A : Type} [Ring A]
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (n : ℕ)
    (hX : HasProjectiveDimensionLT (ModuleCat.of A X) n)
    (hZ : HasProjectiveDimensionLT (ModuleCat.of A Z) n) :
    HasProjectiveDimensionLT (ModuleCat.of A Y) n :=
  (shortExact_of_linearMaps f g hf hg hex).hasProjectiveDimensionLT_X₂ n hX hZ

private lemma hasProjectiveDimensionLT_prod {A : Type} [Ring A]
    {X Y : Type} [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y]
    (n : ℕ)
    (hX : HasProjectiveDimensionLT (ModuleCat.of A X) n)
    (hY : HasProjectiveDimensionLT (ModuleCat.of A Y) n) :
    HasProjectiveDimensionLT (ModuleCat.of A (X × Y)) n := by
  refine hasProjectiveDimensionLT_mid_of_linearMaps (LinearMap.inl A X Y) (LinearMap.snd A X Y)
    (fun a b h => congrArg Prod.fst h) (fun y => ⟨(0, y), rfl⟩) ?_ n hX hY
  ext ⟨x, y⟩
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.inl_apply, LinearMap.snd_apply]
  constructor
  · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm
  · intro hy; exact ⟨x, Prod.ext rfl hy.symm⟩

private lemma hasProjectiveDimensionLT_finsupp_of_shortExact {A : Type} [Ring A]
    {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]
    [Module A X] [Module A Y] [Module A Z]
    (f : X →ₗ[A] Y) (g : Y →ₗ[A] Z)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : LinearMap.range f = LinearMap.ker g)
    (I : Type) (n : ℕ)
    (hX : HasProjectiveDimensionLT (ModuleCat.of A (I →₀ X)) n)
    (hY : HasProjectiveDimensionLT (ModuleCat.of A (I →₀ Y)) (n + 1)) :
    HasProjectiveDimensionLT (ModuleCat.of A (I →₀ Z)) (n + 1) := by
  classical
  let f' : (I →₀ X) →ₗ[A] (I →₀ Y) := Finsupp.mapRange.linearMap f
  let g' : (I →₀ Y) →ₗ[A] (I →₀ Z) := Finsupp.mapRange.linearMap g
  refine hasProjectiveDimensionLT_of_linearMaps f' g' ?_ ?_ ?_ n hX hY
  · intro u v huv
    ext i
    exact hf (Finsupp.ext_iff.mp huv i)
  · intro z
    let inv : Z → Y := fun w => if w = 0 then 0 else Classical.choose (hg w)
    have hinv0 : inv 0 = 0 := if_pos rfl
    refine ⟨z.mapRange inv hinv0, ?_⟩
    ext i
    change g (inv (z i)) = z i
    dsimp only [inv]
    split_ifs with hz
    · rw [hz, map_zero]
    · exact Classical.choose_spec (hg (z i))
  · ext y
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨x, rfl⟩
      ext i
      change g (f (x i)) = 0
      exact LinearMap.mem_ker.mp (hex ▸ LinearMap.mem_range_self f (x i))
    · intro hgy
      have hmem : ∀ i, ∃ x : X, f x = y i := by
        intro i
        have hi : g (y i) = 0 := Finsupp.ext_iff.mp hgy i
        exact LinearMap.mem_range.mp (hex.symm ▸ LinearMap.mem_ker.mpr hi)
      let φ : I → X := fun i => if y i = 0 then 0 else Classical.choose (hmem i)
      have hsupp : Function.support φ ⊆ y.support := by
        intro i hi
        simp only [Function.mem_support, ne_eq] at hi
        simp only [Finset.mem_coe, Finsupp.mem_support_iff, ne_eq]
        intro hy0
        exact hi (if_pos hy0)
      refine ⟨Finsupp.ofSupportFinite φ (y.support.finite_toSet.subset hsupp), ?_⟩
      ext i
      change f (φ i) = y i
      dsimp only [φ]
      split_ifs with hy0
      · rw [hy0, map_zero]
      · exact Classical.choose_spec (hmem i)

private noncomputable def finsuppProdEquiv {A : Type} [Ring A]
    (I X Y : Type) [AddCommGroup X] [AddCommGroup Y] [Module A X] [Module A Y] :
    (I →₀ (X × Y)) ≃ₗ[A] (I →₀ X) × (I →₀ Y) where
  toFun v := (Finsupp.mapRange.linearMap (LinearMap.fst A X Y) v,
    Finsupp.mapRange.linearMap (LinearMap.snd A X Y) v)
  invFun p := Finsupp.mapRange.linearMap (LinearMap.inl A X Y) p.1 +
    Finsupp.mapRange.linearMap (LinearMap.inr A X Y) p.2
  left_inv v := by
    ext i <;> simp
  right_inv p := by
    rcases p with ⟨u, w⟩
    ext i <;> simp
  map_add' u v := by
    ext i <;> simp
  map_smul' a v := by
    ext i <;> simp

private lemma hasProjectiveDimensionLT_finsupp_P0 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ P0 k)) 1 := by
  have hfree : Module.Projective (Alg13 k) (I →₀ Alg13 k) := Module.Projective.of_free
  have hproj : Projective (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)) :=
    (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)).projective_of_categoryTheory_projective
  let iMap : P0 k →ₗ[Alg13 k] Alg13 k := (P0 k).subtype
  let rMap : Alg13 k →ₗ[Alg13 k] P0 k :=
    { toFun := fun x => ⟨x * basisVec .e0, by
        show x * basisVec .e0 * basisVec .e0 = x * basisVec .e0
        rw [mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x _) }
  let ret : Retract (ModuleCat.of (Alg13 k) (I →₀ P0 k)) (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)) :=
    { i := ModuleCat.ofHom (Finsupp.mapRange.linearMap iMap)
      r := ModuleCat.ofHom (Finsupp.mapRange.linearMap rMap)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro v
        apply Finsupp.ext; intro j
        change rMap (iMap (v j)) = v j
        exact Subtype.ext (v j).2 }
  exact ret.hasProjectiveDimensionLT 1

private lemma hasProjectiveDimensionLT_finsupp_P1 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ P1 k)) 1 := by
  have hfree : Module.Projective (Alg13 k) (I →₀ Alg13 k) := Module.Projective.of_free
  have hproj : Projective (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)) :=
    (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)).projective_of_categoryTheory_projective
  let iMap : P1 k →ₗ[Alg13 k] Alg13 k := (P1 k).subtype
  let rMap : Alg13 k →ₗ[Alg13 k] P1 k :=
    { toFun := fun x => ⟨x * basisVec .e1, by
        show x * basisVec .e1 * basisVec .e1 = x * basisVec .e1
        rw [mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩
      map_add' := fun x y => Subtype.ext (add_mul x y _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x _) }
  let ret : Retract (ModuleCat.of (Alg13 k) (I →₀ P1 k)) (ModuleCat.of (Alg13 k) (I →₀ Alg13 k)) :=
    { i := ModuleCat.ofHom (Finsupp.mapRange.linearMap iMap)
      r := ModuleCat.ofHom (Finsupp.mapRange.linearMap rMap)
      retract := by
        apply ModuleCat.hom_ext
        apply LinearMap.ext; intro v
        apply Finsupp.ext; intro j
        change rMap (iMap (v j)) = v j
        exact Subtype.ext (v j).2 }
  exact ret.hasProjectiveDimensionLT 1

private lemma hasProjectiveDimensionLT_finsupp_Lb2 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ Lb2 k)) 2 := by
  let f1 : P1 k →ₗ[Alg13 k] P0 k :=
    { toFun := fun x => ⟨x.1 * basisVec .a1, by
        show x.1 * basisVec .a1 * basisVec .e0 = x.1 * basisVec .a1
        rw [mul_assoc]; simp [Basis13.mul, Basis13.src]⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
  let g1 : P0 k →ₗ[Alg13 k] Lb2 k :=
    { toFun := fun x => ⟨x.1 * basisVec .b2, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
  have hf1 : Function.Injective f1 := by
    intro x y hxy
    have hval : x.1 * basisVec .a1 = y.1 * basisVec .a1 := congrArg Subtype.val hxy
    apply Subtype.ext; apply Alg13.ext; intro w
    have hx := congrArg (fun a : Alg13 k => a.coeff w) x.2
    have hy := congrArg (fun a : Alg13 k => a.coeff w) y.2
    cases w with
    | e1 =>
      have h := congrArg (fun a : Alg13 k => a.coeff .a1) hval
      simpa [mul_a1_coeff] using h
    | b1 =>
      have h := congrArg (fun a : Alg13 k => a.coeff .b1a1) hval
      simpa [mul_a1_coeff] using h
    | b2 =>
      have h := congrArg (fun a : Alg13 k => a.coeff .b2a1) hval
      simpa [mul_a1_coeff] using h
    | a2b2 =>
      have h := congrArg (fun a : Alg13 k => a.coeff .a2b2a1) hval
      simpa [mul_a1_coeff] using h
    | b1a2b2 =>
      have h := congrArg (fun a : Alg13 k => a.coeff .b1a2b2a1) hval
      simpa [mul_a1_coeff] using h
    | _ =>
      simp [Basis13.src] at hx hy
      rw [← hx, ← hy]
  have hg1 : Function.Surjective g1 := by
    rintro ⟨y, x, rfl⟩
    refine ⟨⟨x * basisVec .e0, by
      show x * basisVec .e0 * basisVec .e0 = x * basisVec .e0
      rw [mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩, ?_⟩
    apply Subtype.ext; apply Alg13.ext; intro w
    change (x * basisVec .e0 * basisVec .b2).coeff w = (x * basisVec .b2).coeff w
    rw [mul_assoc]
    simp [Basis13.mul, Basis13.dst]
  have hex1 : LinearMap.range f1 = LinearMap.ker g1 := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨u, rfl⟩
      apply Subtype.ext; apply Alg13.ext; intro w
      change (u.1 * basisVec .a1 * basisVec .b2).coeff w = 0
      rw [mul_assoc]
      simp [Basis13.mul]
    · intro hx0
      have hxval : x.1 * basisVec .b2 = 0 := congrArg Subtype.val hx0
      have he0 : x.1.coeff .e0 = 0 := by
        have h := congrArg (fun a : Alg13 k => a.coeff .b2) hxval
        simpa [mul_b2_coeff] using h
      have ha2 : x.1.coeff .a2 = 0 := by
        have h := congrArg (fun a : Alg13 k => a.coeff .a2b2) hxval
        simpa [mul_b2_coeff] using h
      have hb1a2 : x.1.coeff .b1a2 = 0 := by
        have h := congrArg (fun a : Alg13 k => a.coeff .b1a2b2) hxval
        simpa [mul_b2_coeff] using h
      let uVal : Alg13 k := ⟨fun b =>
        match b with
        | .e1 => x.1.coeff .a1
        | .b1 => x.1.coeff .b1a1
        | .b2 => x.1.coeff .b2a1
        | .a2b2 => x.1.coeff .a2b2a1
        | .b1a2b2 => x.1.coeff .b1a2b2a1
        | _ => 0⟩
      have huMem : uVal ∈ P1 k := by
        show uVal * basisVec .e1 = uVal
        apply Alg13.ext; intro w; cases w <;> simp [uVal, Basis13.src]
      refine ⟨⟨uVal, huMem⟩, ?_⟩
      apply Subtype.ext; apply Alg13.ext; intro w
      have hxw := congrArg (fun a : Alg13 k => a.coeff w) x.2
      cases w <;> simp [f1, mul_a1_coeff, uVal, he0, ha2, hb1a2, Basis13.src] at hxw ⊢ <;>
        exact hxw
  have hP1 := hasProjectiveDimensionLT_finsupp_P1 (k := k) I
  have hP0_1 := hasProjectiveDimensionLT_finsupp_P0 (k := k) I
  have hP0 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ P0 k)) 1 2 (by omega)
  exact hasProjectiveDimensionLT_finsupp_of_shortExact f1 g1 hf1 hg1 hex1 I 1 hP1 hP0

private lemma hasProjectiveDimensionLT_finsupp_La2 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ La2 k)) 3 := by
  let f2 : Lb2 k →ₗ[Alg13 k] P1 k :=
    { toFun := fun x => ⟨x.1, by
        rcases x.2 with ⟨y, hy⟩
        show x.1 * basisVec .e1 = x.1
        rw [← hy]
        change y * basisVec .b2 * basisVec .e1 = y * basisVec .b2
        rw [mul_assoc]; simp [Basis13.mul, Basis13.src]⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let g2 : P1 k →ₗ[Alg13 k] La2 k :=
    { toFun := fun x => ⟨x.1 * basisVec .a2, ⟨x.1, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 _)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 _) }
  have hf2 : Function.Injective f2 := fun _ _ h => Subtype.ext (congrArg (fun z : P1 k => z.1) h)
  have hg2 : Function.Surjective g2 := by
    rintro ⟨y, x, rfl⟩
    refine ⟨⟨x * basisVec .e1, by
      show x * basisVec .e1 * basisVec .e1 = x * basisVec .e1
      rw [mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩, ?_⟩
    apply Subtype.ext; apply Alg13.ext; intro w
    change (x * basisVec .e1 * basisVec .a2).coeff w = (x * basisVec .a2).coeff w
    rw [mul_assoc]
    simp [Basis13.mul, Basis13.dst]
  have hex2 : LinearMap.range f2 = LinearMap.ker g2 := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨_, y, rfl⟩, hfx⟩
      have hxval : y * basisVec .b2 = x.1 := congrArg Subtype.val hfx
      apply Subtype.ext; apply Alg13.ext; intro w
      change (x.1 * basisVec .a2).coeff w = 0
      rw [← hxval, mul_assoc]
      simp [Basis13.mul]
    · intro hx0
      have hxval : x.1 * basisVec .a2 = 0 := congrArg Subtype.val hx0
      have he1 : x.1.coeff .e1 = 0 := by
        have h := congrArg (fun a : Alg13 k => a.coeff .a2) hxval
        simpa [mul_a2_coeff] using h
      have hb1 : x.1.coeff .b1 = 0 := by
        have h := congrArg (fun a : Alg13 k => a.coeff .b1a2) hxval
        simpa [mul_a2_coeff] using h
      let yVal : Alg13 k := ⟨fun b =>
        match b with
        | .e0 => x.1.coeff .b2
        | .a2 => x.1.coeff .a2b2
        | .b1a2 => x.1.coeff .b1a2b2
        | _ => 0⟩
      have hy : yVal * basisVec .b2 = x.1 := by
        apply Alg13.ext; intro w
        have hxw := congrArg (fun a : Alg13 k => a.coeff w) x.2
        cases w <;> simp [mul_b2_coeff, yVal, he1, hb1, Basis13.src] at hxw ⊢ <;> exact hxw
      exact ⟨⟨x.1, ⟨yVal, hy⟩⟩, rfl⟩
  have hLb2 := hasProjectiveDimensionLT_finsupp_Lb2 (k := k) I
  have hP1_1 := hasProjectiveDimensionLT_finsupp_P1 (k := k) I
  have hP1 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ P1 k)) 1 3 (by omega)
  exact hasProjectiveDimensionLT_finsupp_of_shortExact f2 g2 hf2 hg2 hex2 I 2 hLb2 hP1

private lemma hasProjectiveDimensionLT_finsupp_S0 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ S0 k)) 4 := by
  let f3 : (P1 k × La2 k) →ₗ[Alg13 k] P0 k :=
    { toFun := fun p => ⟨p.1.1 * basisVec .a1 + p.2.1, by
        rcases p.2.2 with ⟨y, hy⟩
        show (p.1.1 * basisVec .a1 + p.2.1) * basisVec .e0 = p.1.1 * basisVec .a1 + p.2.1
        rw [add_mul, mul_assoc, ← hy]
        change p.1.1 * (basisVec .a1 * basisVec .e0) + y * basisVec .a2 * basisVec .e0 =
          p.1.1 * basisVec .a1 + y * basisVec .a2
        rw [mul_assoc]; simp [Basis13.mul, Basis13.src]⟩
      map_add' := fun p q => Subtype.ext (by
        show (p.1.1 + q.1.1) * basisVec .a1 + (p.2.1 + q.2.1) =
          (p.1.1 * basisVec .a1 + p.2.1) + (q.1.1 * basisVec .a1 + q.2.1)
        rw [add_mul]; abel)
      map_smul' := fun a p => Subtype.ext (by
        show (a * p.1.1) * basisVec .a1 + a * p.2.1 = a * (p.1.1 * basisVec .a1 + p.2.1)
        rw [mul_add, mul_assoc]) }
  let g3 : P0 k →ₗ[Alg13 k] S0 k :=
    { toFun := fun x => ⟨x.1.coeff .e0⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by apply S0.ext; exact mul_coeff_e0 a x.1 }
  have hf3 : Function.Injective f3 := by
    intro p q hpq
    have hval : p.1.1 * basisVec .a1 + p.2.1 = q.1.1 * basisVec .a1 + q.2.1 :=
      congrArg Subtype.val hpq
    rcases p.2.2 with ⟨yp, hyp⟩
    rcases q.2.2 with ⟨yq, hyq⟩
    have hp1 : p.1 = q.1 := by
      apply Subtype.ext; apply Alg13.ext; intro w
      have hpw := congrArg (fun a : Alg13 k => a.coeff w) p.1.2
      have hqw := congrArg (fun a : Alg13 k => a.coeff w) q.1.2
      cases w with
      | e1 =>
        have h := congrArg (fun a : Alg13 k => a.coeff .a1) hval
        simpa [mul_a1_coeff, ← hyp, ← hyq, mul_a2_coeff] using h
      | b1 =>
        have h := congrArg (fun a : Alg13 k => a.coeff .b1a1) hval
        simpa [mul_a1_coeff, ← hyp, ← hyq, mul_a2_coeff] using h
      | b2 =>
        have h := congrArg (fun a : Alg13 k => a.coeff .b2a1) hval
        simpa [mul_a1_coeff, ← hyp, ← hyq, mul_a2_coeff] using h
      | a2b2 =>
        have h := congrArg (fun a : Alg13 k => a.coeff .a2b2a1) hval
        simpa [mul_a1_coeff, ← hyp, ← hyq, mul_a2_coeff] using h
      | b1a2b2 =>
        have h := congrArg (fun a : Alg13 k => a.coeff .b1a2b2a1) hval
        simpa [mul_a1_coeff, ← hyp, ← hyq, mul_a2_coeff] using h
      | _ =>
        simp [Basis13.src] at hpw hqw
        rw [← hpw, ← hqw]
    have hp2 : p.2 = q.2 := by
      apply Subtype.ext; apply Alg13.ext; intro w
      have hval' : p.2.1 = q.2.1 := by
        rw [hp1] at hval
        exact add_left_cancel hval
      exact congrArg (fun a : Alg13 k => a.coeff w) hval'
    exact Prod.ext hp1 hp2
  have hg3 : Function.Surjective g3 := by
    intro s
    refine ⟨⟨s.val • basisVec .e0, by
      show (s.val • basisVec .e0) * basisVec .e0 = s.val • basisVec .e0
      rw [Algebra.smul_mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩, ?_⟩
    apply S0.ext; simp [g3]
  have hex3 : LinearMap.range f3 = LinearMap.ker g3 := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨u, ⟨v, y, hy⟩⟩, rfl⟩
      apply S0.ext
      change (u.1 * basisVec .a1 + v).coeff .e0 = 0
      rw [← hy]; simp [mul_a1_coeff, mul_a2_coeff]
    · intro hx0
      have he0 : x.1.coeff .e0 = 0 := congrArg S0.val hx0
      let uVal : Alg13 k := ⟨fun b =>
        match b with
        | .e1 => x.1.coeff .a1
        | .b1 => x.1.coeff .b1a1
        | .b2 => x.1.coeff .b2a1
        | .a2b2 => x.1.coeff .a2b2a1
        | .b1a2b2 => x.1.coeff .b1a2b2a1
        | _ => 0⟩
      have huMem : uVal ∈ P1 k := by
        show uVal * basisVec .e1 = uVal
        apply Alg13.ext; intro w; cases w <;> simp [uVal, Basis13.src]
      let yVal : Alg13 k := ⟨fun b =>
        match b with
        | .e1 => x.1.coeff .a2
        | .b1 => x.1.coeff .b1a2
        | _ => 0⟩
      refine ⟨(⟨uVal, huMem⟩, ⟨yVal * basisVec .a2, ⟨yVal, rfl⟩⟩), ?_⟩
      apply Subtype.ext; apply Alg13.ext; intro w
      have hxw := congrArg (fun a : Alg13 k => a.coeff w) x.2
      cases w <;> simp [f3, mul_a1_coeff, mul_a2_coeff, uVal, yVal, he0, Basis13.src] at hxw ⊢ <;>
        exact hxw
  have hP1_1 := hasProjectiveDimensionLT_finsupp_P1 (k := k) I
  have hP1 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ P1 k)) 1 3 (by omega)
  have hLa2 := hasProjectiveDimensionLT_finsupp_La2 (k := k) I
  have hProd : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ (P1 k × La2 k))) 3 := by
    have h := hasProjectiveDimensionLT_prod 3 hP1 hLa2
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of (Alg13 k) ((I →₀ P1 k) × (I →₀ La2 k)))
      (finsuppProdEquiv (A := Alg13 k) I (P1 k) (La2 k)).symm 2
  have hP0_1 := hasProjectiveDimensionLT_finsupp_P0 (k := k) I
  have hP0 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ P0 k)) 1 4 (by omega)
  exact hasProjectiveDimensionLT_finsupp_of_shortExact f3 g3 hf3 hg3 hex3 I 3 hProd hP0

private lemma hasProjectiveDimensionLT_finsupp_S1 (I : Type) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ S1 k)) 5 := by
  let f4 : (S0 k × Lb2 k) →ₗ[Alg13 k] P1 k :=
    { toFun := fun p => ⟨p.1.val • basisVec .b1 + p.2.1, by
        rcases p.2.2 with ⟨y, hy⟩
        show (p.1.val • basisVec .b1 + p.2.1) * basisVec .e1 = p.1.val • basisVec .b1 + p.2.1
        rw [add_mul, Algebra.smul_mul_assoc, ← hy]
        change p.1.val • (basisVec .b1 * basisVec .e1) + y * basisVec .b2 * basisVec .e1 =
          p.1.val • basisVec .b1 + y * basisVec .b2
        rw [mul_assoc]; simp [Basis13.mul, Basis13.src]⟩
      map_add' := fun p q => Subtype.ext (by
        show (p.1.val + q.1.val) • basisVec .b1 + (p.2.1 + q.2.1) =
          (p.1.val • basisVec .b1 + p.2.1) + (q.1.val • basisVec .b1 + q.2.1)
        rw [add_smul]; abel)
      map_smul' := fun a p => Subtype.ext (by
        show (a.coeff .e0 * p.1.val) • basisVec .b1 + a * p.2.1 =
          a * (p.1.val • basisVec .b1 + p.2.1)
        rw [mul_add, Algebra.mul_smul_comm, mul_b1_eq_smul, smul_smul, mul_comm]) }
  let g4 : P1 k →ₗ[Alg13 k] S1 k :=
    { toFun := fun x => ⟨x.1.coeff .e1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun a x => by apply S1.ext; exact mul_coeff_e1 a x.1 }
  have hf4 : Function.Injective f4 := by
    intro p q hpq
    have hval : p.1.val • basisVec .b1 + p.2.1 = q.1.val • basisVec .b1 + q.2.1 :=
      congrArg Subtype.val hpq
    rcases p.2.2 with ⟨yp, hyp⟩
    rcases q.2.2 with ⟨yq, hyq⟩
    have hp1 : p.1 = q.1 := by
      apply S0.ext
      have h := congrArg (fun a : Alg13 k => a.coeff .b1) hval
      simpa [← hyp, ← hyq, mul_b2_coeff] using h
    have hp2 : p.2 = q.2 := by
      apply Subtype.ext; apply Alg13.ext; intro w
      have hval' : p.2.1 = q.2.1 := by
        rw [hp1] at hval
        exact add_left_cancel hval
      exact congrArg (fun a : Alg13 k => a.coeff w) hval'
    exact Prod.ext hp1 hp2
  have hg4 : Function.Surjective g4 := by
    intro s
    refine ⟨⟨s.val • basisVec .e1, by
      show (s.val • basisVec .e1) * basisVec .e1 = s.val • basisVec .e1
      rw [Algebra.smul_mul_assoc]; simp [Basis13.mul, Basis13.dst]⟩, ?_⟩
    apply S1.ext; simp [g4]
  have hex4 : LinearMap.range f4 = LinearMap.ker g4 := by
    ext x
    simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨⟨s, ⟨v, y, hy⟩⟩, rfl⟩
      apply S1.ext
      change (s.val • basisVec .b1 + v).coeff .e1 = 0
      rw [← hy]; simp [mul_b2_coeff]
    · intro hx0
      have he1 : x.1.coeff .e1 = 0 := congrArg S1.val hx0
      let yVal : Alg13 k := ⟨fun b =>
        match b with
        | .e0 => x.1.coeff .b2
        | .a2 => x.1.coeff .a2b2
        | .b1a2 => x.1.coeff .b1a2b2
        | _ => 0⟩
      refine ⟨(⟨x.1.coeff .b1⟩, ⟨yVal * basisVec .b2, ⟨yVal, rfl⟩⟩), ?_⟩
      apply Subtype.ext; apply Alg13.ext; intro w
      have hxw := congrArg (fun a : Alg13 k => a.coeff w) x.2
      cases w <;> simp [f4, mul_b2_coeff, yVal, he1, Basis13.src] at hxw ⊢ <;> exact hxw
  have hS0 := hasProjectiveDimensionLT_finsupp_S0 (k := k) I
  have hLb2_2 := hasProjectiveDimensionLT_finsupp_Lb2 (k := k) I
  have hLb2 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ Lb2 k)) 2 4 (by omega)
  have hProd : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (I →₀ (S0 k × Lb2 k))) 4 := by
    have h := hasProjectiveDimensionLT_prod 4 hS0 hLb2
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of (Alg13 k) ((I →₀ S0 k) × (I →₀ Lb2 k)))
      (finsuppProdEquiv (A := Alg13 k) I (S0 k) (Lb2 k)).symm 3
  have hP1_1 := hasProjectiveDimensionLT_finsupp_P1 (k := k) I
  have hP1 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I →₀ P1 k)) 1 5 (by omega)
  exact hasProjectiveDimensionLT_finsupp_of_shortExact f4 g4 hf4 hg4 hex4 I 4 hProd hP1

private lemma hasProjectiveDimensionLT_of_rad_annihilates
    {Q : Type} [AddCommGroup Q] [Module (Alg13 k) Q]
    (hQ : ∀ r ∈ radPow (k := k) 1, ∀ x : Q, r • x = 0) :
    HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) Q) 5 := by
  have hact : ∀ (a : Alg13 k) (x : Q),
      a • x = (a.coeff .e0 • (basisVec .e0 : Alg13 k)) • x +
              (a.coeff .e1 • (basisVec .e1 : Alg13 k)) • x := by
    intro a x
    have hrad : a - (a.coeff .e0 • (basisVec .e0 : Alg13 k) +
        a.coeff .e1 • (basisVec .e1 : Alg13 k)) ∈ radPow (k := k) 1 := by
      rw [mem_radPow_one_iff]; simp
    have h0 := hQ _ hrad x
    rw [sub_smul, sub_eq_zero, add_smul] at h0
    exact h0
  let Q0 : Submodule (Alg13 k) Q :=
    { carrier := {x : Q | (basisVec .e0 : Alg13 k) • x = x}
      add_mem' := fun {x y} hx hy => by
        show (basisVec .e0 : Alg13 k) • (x + y) = x + y
        rw [smul_add, hx, hy]
      zero_mem' := smul_zero _
      smul_mem' := fun a x hx => by
        show (basisVec .e0 : Alg13 k) • (a • x) = a • x
        rw [hact a x, smul_add, ← mul_smul, ← mul_smul,
          Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        have h00 : (basisVec .e0 : Alg13 k) * basisVec .e0 = basisVec .e0 := by
          simp [Basis13.mul, Basis13.dst]
        have h01 : (basisVec .e0 : Alg13 k) * basisVec .e1 = 0 := by
          simp [Basis13.mul, Basis13.dst]
        have he1x : (basisVec .e1 : Alg13 k) • x = 0 := by
          rw [← hx, ← mul_smul]
          have h10 : (basisVec .e1 : Alg13 k) * basisVec .e0 = 0 := by
            simp [Basis13.mul, Basis13.dst]
          rw [h10, zero_smul]
        rw [h00, h01, smul_zero, zero_smul, add_zero]
        simp_rw [Algebra.smul_def, mul_smul]
        rw [he1x, smul_zero, add_zero] }
  let Q1 : Submodule (Alg13 k) Q :=
    { carrier := {x : Q | (basisVec .e1 : Alg13 k) • x = x}
      add_mem' := fun {x y} hx hy => by
        show (basisVec .e1 : Alg13 k) • (x + y) = x + y
        rw [smul_add, hx, hy]
      zero_mem' := smul_zero _
      smul_mem' := fun a x hx => by
        show (basisVec .e1 : Alg13 k) • (a • x) = a • x
        rw [hact a x, smul_add, ← mul_smul, ← mul_smul,
          Algebra.mul_smul_comm, Algebra.mul_smul_comm]
        have h11 : (basisVec .e1 : Alg13 k) * basisVec .e1 = basisVec .e1 := by
          simp [Basis13.mul, Basis13.dst]
        have h10 : (basisVec .e1 : Alg13 k) * basisVec .e0 = 0 := by
          simp [Basis13.mul, Basis13.dst]
        have he0x : (basisVec .e0 : Alg13 k) • x = 0 := by
          rw [← hx, ← mul_smul]
          have h01 : (basisVec .e0 : Alg13 k) * basisVec .e1 = 0 := by
            simp [Basis13.mul, Basis13.dst]
          rw [h01, zero_smul]
        rw [h10, h11, smul_zero, zero_smul, zero_add]
        simp_rw [Algebra.smul_def, mul_smul]
        rw [he0x, smul_zero, zero_add] }
  have hQ0_smul : ∀ (a : Alg13 k) (x : Q0),
      a • x = (algebraMap k (Alg13 k) (a.coeff .e0)) • x := by
    intro a x
    apply Subtype.ext
    change a • x.1 = (a.coeff .e0 • (1 : Alg13 k)) • x.1
    rw [hact a x.1]
    have he1x : (basisVec .e1 : Alg13 k) • x.1 = 0 := by
      rw [← x.2, ← mul_smul]
      have h10 : (basisVec .e1 : Alg13 k) * basisVec .e0 = 0 := by
        simp [Basis13.mul, Basis13.dst]
      rw [h10, zero_smul]
    simp_rw [Algebra.smul_def, mul_smul]
    rw [he1x, smul_zero, add_zero, x.2, one_smul]
  have hQ1_smul : ∀ (a : Alg13 k) (x : Q1),
      a • x = (algebraMap k (Alg13 k) (a.coeff .e1)) • x := by
    intro a x
    apply Subtype.ext
    change a • x.1 = (a.coeff .e1 • (1 : Alg13 k)) • x.1
    rw [hact a x.1]
    have he0x : (basisVec .e0 : Alg13 k) • x.1 = 0 := by
      rw [← x.2, ← mul_smul]
      have h01 : (basisVec .e0 : Alg13 k) * basisVec .e1 = 0 := by
        simp [Basis13.mul, Basis13.dst]
      rw [h01, zero_smul]
    simp_rw [Algebra.smul_def, mul_smul]
    rw [he0x, smul_zero, zero_add, x.2, one_smul]
  have hQ_equiv : Q ≃ₗ[Alg13 k] (Q0 × Q1) :=
    { toFun := fun x =>
        (⟨(basisVec .e0 : Alg13 k) • x, by
            show (basisVec .e0 : Alg13 k) • ((basisVec .e0 : Alg13 k) • x) = _
            rw [← mul_smul]; simp [Basis13.mul, Basis13.dst]⟩,
         ⟨(basisVec .e1 : Alg13 k) • x, by
            show (basisVec .e1 : Alg13 k) • ((basisVec .e1 : Alg13 k) • x) = _
            rw [← mul_smul]; simp [Basis13.mul, Basis13.dst]⟩)
      invFun := fun p => p.1.1 + p.2.1
      left_inv := fun x => by
        change (basisVec .e0 : Alg13 k) • x + (basisVec .e1 : Alg13 k) • x = x
        rw [← add_smul, ← one_eq, one_smul]
      right_inv := fun ⟨x, y⟩ => by
        have h10 : (basisVec .e1 : Alg13 k) * basisVec .e0 = 0 := by simp [Basis13.mul, Basis13.dst]
        have h01 : (basisVec .e0 : Alg13 k) * basisVec .e1 = 0 := by simp [Basis13.mul, Basis13.dst]
        apply Prod.ext <;> ext
        · change (basisVec .e0 : Alg13 k) • (x.1 + y.1) = x.1
          rw [smul_add, x.2, ← y.2, ← mul_smul, h01, zero_smul, add_zero]
        · change (basisVec .e1 : Alg13 k) • (x.1 + y.1) = y.1
          rw [smul_add, y.2, ← x.2, ← mul_smul, h10, zero_smul, zero_add]
      map_add' := fun x y => by apply Prod.ext <;> ext <;> exact smul_add _ _ _
      map_smul' := fun a x => by
        have h00 : (basisVec .e0 : Alg13 k) * basisVec .e0 = basisVec .e0 := by simp [Basis13.mul, Basis13.dst]
        have h11 : (basisVec .e1 : Alg13 k) * basisVec .e1 = basisVec .e1 := by simp [Basis13.mul, Basis13.dst]
        have h01 : (basisVec .e0 : Alg13 k) * basisVec .e1 = 0 := by simp [Basis13.mul, Basis13.dst]
        have h10 : (basisVec .e1 : Alg13 k) * basisVec .e0 = 0 := by simp [Basis13.mul, Basis13.dst]
        apply Prod.ext <;> ext
        · change (basisVec .e0 : Alg13 k) • (a • x) = a • ((basisVec .e0 : Alg13 k) • x)
          rw [hact a x, hact a ((basisVec .e0 : Alg13 k) • x), smul_add,
            ← mul_smul, ← mul_smul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
            h00, h01, smul_zero, zero_smul, add_zero,
            ← mul_smul, ← mul_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            h00, h10, smul_zero, zero_smul, add_zero]
        · change (basisVec .e1 : Alg13 k) • (a • x) = a • ((basisVec .e1 : Alg13 k) • x)
          rw [hact a x, hact a ((basisVec .e1 : Alg13 k) • x), smul_add,
            ← mul_smul, ← mul_smul, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
            h10, h11, smul_zero, zero_smul, zero_add,
            ← mul_smul, ← mul_smul, Algebra.smul_mul_assoc, Algebra.smul_mul_assoc,
            h01, h11, smul_zero, zero_smul, zero_add] }
  let : Module k Q0 := Module.compHom Q0 (algebraMap k (Alg13 k))
  let : Module k Q1 := Module.compHom Q1 (algebraMap k (Alg13 k))
  let b0 := Module.Free.chooseBasis k Q0
  let b1 := Module.Free.chooseBasis k Q1
  let I0 := Module.Free.ChooseBasisIndex k Q0
  let I1 := Module.Free.ChooseBasisIndex k Q1
  let eQ0 : Q0 ≃ₗ[Alg13 k] (I0 →₀ S0 k) :=
    { toFun := fun x => (b0.repr x).mapRange S0.mk rfl
      invFun := fun v => b0.repr.symm (v.mapRange S0.val rfl)
      left_inv := fun x => by
        dsimp only
        have h : ((b0.repr x).mapRange S0.mk rfl).mapRange S0.val rfl = b0.repr x := by
          apply Finsupp.ext; intro i; rfl
        rw [h]; exact b0.repr.symm_apply_apply x
      right_inv := fun v => by
        dsimp only
        rw [b0.repr.apply_symm_apply]
        apply Finsupp.ext; intro i; rfl
      map_add' := fun x y => by
        apply Finsupp.ext; intro i
        apply S0.ext
        change b0.repr (x + y) i = b0.repr x i + b0.repr y i
        rw [map_add, Finsupp.add_apply]
      map_smul' := fun a x => by
        apply Finsupp.ext; intro i
        apply S0.ext
        change b0.repr (a • x) i = a.coeff .e0 * b0.repr x i
        rw [hQ0_smul a x]
        have hsmul : b0.repr ((algebraMap k (Alg13 k) (a.coeff .e0)) • x) =
            a.coeff .e0 • b0.repr x := b0.repr.map_smul (a.coeff .e0) x
        rw [hsmul, Finsupp.smul_apply, smul_eq_mul] }
  let eQ1 : Q1 ≃ₗ[Alg13 k] (I1 →₀ S1 k) :=
    { toFun := fun x => (b1.repr x).mapRange S1.mk rfl
      invFun := fun v => b1.repr.symm (v.mapRange S1.val rfl)
      left_inv := fun x => by
        dsimp only
        have h : ((b1.repr x).mapRange S1.mk rfl).mapRange S1.val rfl = b1.repr x := by
          apply Finsupp.ext; intro i; rfl
        rw [h]; exact b1.repr.symm_apply_apply x
      right_inv := fun v => by
        dsimp only
        rw [b1.repr.apply_symm_apply]
        apply Finsupp.ext; intro i; rfl
      map_add' := fun x y => by
        apply Finsupp.ext; intro i
        apply S1.ext
        change b1.repr (x + y) i = b1.repr x i + b1.repr y i
        rw [map_add, Finsupp.add_apply]
      map_smul' := fun a x => by
        apply Finsupp.ext; intro i
        apply S1.ext
        change b1.repr (a • x) i = a.coeff .e1 * b1.repr x i
        rw [hQ1_smul a x]
        have hsmul : b1.repr ((algebraMap k (Alg13 k) (a.coeff .e1)) • x) =
            a.coeff .e1 • b1.repr x := b1.repr.map_smul (a.coeff .e1) x
        rw [hsmul, Finsupp.smul_apply, smul_eq_mul] }
  have hPD0 : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) Q0) 5 := by
    have h0_4 := hasProjectiveDimensionLT_finsupp_S0 (k := k) I0
    have h0 := hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (I0 →₀ S0 k)) 4 5 (by omega)
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of (Alg13 k) (I0 →₀ S0 k)) eQ0.symm 4
  have hPD1 : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) Q1) 5 := by
    have h1 := hasProjectiveDimensionLT_finsupp_S1 (k := k) I1
    exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
      (M := ModuleCat.of (Alg13 k) (I1 →₀ S1 k)) eQ1.symm 4
  have hPDProd := hasProjectiveDimensionLT_prod 5 hPD0 hPD1
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of (Alg13 k) (Q0 × Q1)) hQ_equiv.symm 4

lemma hasFiniteGlobalDimension_alg13 : HasFiniteGlobalDimension (Alg13 k) := by
  refine ⟨4, fun M => ?_⟩
  let N : ℕ → Submodule (Alg13 k) M := fun r => radPow (k := k) r • (⊤ : Submodule (Alg13 k) M)
  have hN_anti : ∀ r, N (r + 1) ≤ N r := fun r =>
    Submodule.smul_mono_left (radPow_antitone (Nat.le_succ r))
  have hstep : ∀ r, HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (N (r + 1))) 5 →
      HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (N r)) 5 := by
    intro r hsucc
    let K : Submodule (Alg13 k) (N r) := (N (r + 1)).comap (N r).subtype
    let f : N (r + 1) →ₗ[Alg13 k] N r := Submodule.inclusion (hN_anti r)
    let g : N r →ₗ[Alg13 k] (N r ⧸ K) := K.mkQ
    have hf : Function.Injective f := Submodule.inclusion_injective (hN_anti r)
    have hg : Function.Surjective g := Submodule.mkQ_surjective K
    have hex : LinearMap.range f = LinearMap.ker g := by
      ext x
      simp only [LinearMap.mem_range, LinearMap.mem_ker, g, Submodule.mkQ_apply,
        Submodule.Quotient.mk_eq_zero]
      constructor
      · rintro ⟨y, rfl⟩; exact y.2
      · intro hx; exact ⟨⟨x.1, hx⟩, rfl⟩
    have hQ : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (N r ⧸ K)) 5 := by
      apply hasProjectiveDimensionLT_of_rad_annihilates
      intro a ha q
      rcases Submodule.Quotient.mk_surjective K q with ⟨x, rfl⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      show a • x.1 ∈ N (r + 1)
      have h1 : a • x.1 ∈ radPow (k := k) 1 • N r := Submodule.smul_mem_smul ha x.2
      have h2 : radPow (k := k) 1 • N r ≤ N (r + 1) := by
        rw [Submodule.smul_le]
        intro c hc y hy
        refine Submodule.smul_induction_on hy ?_ ?_
        · intro b hb m _
          rw [← mul_smul]
          have hcb : c * b ∈ radPow (k := k) (r + 1) := by
            have := radPow_mul_le (k := k) 1 r (Submodule.mul_mem_mul hc hb)
            simpa [Nat.add_comm] using this
          exact Submodule.smul_mem_smul hcb trivial
        · intro u v ihu ihv
          rw [smul_add]
          exact add_mem ihu ihv
      exact h2 h1
    exact hasProjectiveDimensionLT_mid_of_linearMaps f g hf hg hex 5 hsucc hQ
  have h5 : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (N 5)) 5 := by
    have hbot : N 5 = ⊥ := by
      show radPow (k := k) 5 • (⊤ : Submodule (Alg13 k) M) = ⊥
      rw [radPow_five_eq_bot, Submodule.bot_smul]
    have hzero : Limits.IsZero (ModuleCat.of (Alg13 k) (N 5)) := by
      rw [ModuleCat.isZero_iff_subsingleton]
      exact ⟨fun x y => by
        apply Subtype.ext
        have hx : (x : M) = 0 := hbot.le x.2
        have hy : (y : M) = 0 := hbot.le y.2
        rw [hx, hy]⟩
    have hzeroPD := hzero.hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of (Alg13 k) (N 5)) 0 5 (by omega)
  have h0 : HasProjectiveDimensionLT (ModuleCat.of (Alg13 k) (N 0)) 5 :=
    hstep 0 (hstep 1 (hstep 2 (hstep 3 (hstep 4 h5))))
  have htop : N 0 = ⊤ := by
    show radPow (k := k) 0 • (⊤ : Submodule (Alg13 k) M) = ⊤
    rw [radPow_zero_eq_top]
    exact eq_top_iff.mpr fun x _ => by
      have hmem := Submodule.smul_mem_smul
        (show (1 : Alg13 k) ∈ (⊤ : Ideal (Alg13 k)) from trivial)
        (show x ∈ (⊤ : Submodule (Alg13 k) M) from trivial)
      rw [one_smul] at hmem
      exact hmem
  let eTop : N 0 ≃ₗ[Alg13 k] M := (LinearEquiv.ofEq (N 0) ⊤ htop).trans Submodule.topEquiv
  exact ModuleCat.hasProjectiveDimensionLE_of_linearEquiv
    (M := ModuleCat.of (Alg13 k) (N 0)) eTop 4

end GlobalDimension

end FieldProperties

end Alg13

end OMA.MO366955Proof

theorem OMA.solution : type_of% @OMA.S_mo_366955.main := by
  intro k _
  exact ⟨OMA.MO366955Proof.Alg13 k, inferInstance, inferInstance,
    OMA.MO366955Proof.Alg13.finite_alg13,
    OMA.MO366955Proof.Alg13.hasSimplePreservingDuality_alg13,
    OMA.MO366955Proof.Alg13.hasFiniteGlobalDimension_alg13,
    OMA.MO366955Proof.Alg13.not_isQuasiHereditary_alg13⟩

