import OMAStatements.S_mo_313105
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

open OMA.S_mo_313105

namespace OMA.P_mo_313105

section FinSumHelpers

lemma finSumLt_eq_sum {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumLt n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp [finSumLt]
  | succ n ih =>
    rw [finSumLt, ih, Finset.sum_range_succ]

lemma finSumBelow_eq_finSumLt {R : Type*} [CommRing R] (n : Nat) (f : Nat → R) :
    finSumBelow n (fun j _ => f j) = finSumLt n f := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [finSumBelow, finSumLt, ih]

lemma finSumLt_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (n : Nat) (f : Nat → R) :
    φ (finSumLt n f) = finSumLt n (fun i => φ (f i)) := by
  rw [finSumLt_eq_sum, finSumLt_eq_sum, map_sum]

end FinSumHelpers

section PS

structure PS (R : Type*) where
  coeff : Nat → R

namespace PS

variable {R : Type*} [CommRing R]

lemma ext {f g : PS R} (h : ∀ n, f.coeff n = g.coeff n) : f = g := by
  cases f; cases g; congr; funext n; exact h n

def zero : PS R := ⟨fun _ => 0⟩
def one : PS R := ⟨fun n => if n = 0 then 1 else 0⟩
def add (f g : PS R) : PS R := ⟨fun n => f.coeff n + g.coeff n⟩
def neg (f : PS R) : PS R := ⟨fun n => -f.coeff n⟩
def sub (f g : PS R) : PS R := ⟨fun n => f.coeff n - g.coeff n⟩
def mul (f g : PS R) : PS R :=
  ⟨fun n => finSumLt (n + 1) (fun i => f.coeff i * g.coeff (n - i))⟩

instance : Zero (PS R) := ⟨zero⟩
instance : One (PS R) := ⟨one⟩
instance : Add (PS R) := ⟨add⟩
instance : Neg (PS R) := ⟨neg⟩
instance : Sub (PS R) := ⟨sub⟩
instance : Mul (PS R) := ⟨mul⟩

@[simp] lemma zero_coeff (n : Nat) : (0 : PS R).coeff n = 0 := rfl
@[simp] lemma one_coeff (n : Nat) : (1 : PS R).coeff n = if n = 0 then 1 else 0 := rfl
@[simp] lemma add_coeff (f g : PS R) (n : Nat) : (f + g).coeff n = f.coeff n + g.coeff n := rfl
@[simp] lemma neg_coeff (f : PS R) (n : Nat) : (-f).coeff n = -f.coeff n := rfl
@[simp] lemma sub_coeff (f g : PS R) (n : Nat) : (f - g).coeff n = f.coeff n - g.coeff n := rfl
lemma mul_coeff (f g : PS R) (n : Nat) :
    (f * g).coeff n = finSumLt (n + 1) (fun i => f.coeff i * g.coeff (n - i)) := rfl

lemma mul_coeff_sum (f g : PS R) (n : Nat) :
    (f * g).coeff n = ∑ i ∈ Finset.range (n + 1), f.coeff i * g.coeff (n - i) :=
  finSumLt_eq_sum _ _

private lemma mul_comm_aux (f g : PS R) : f * g = g * f := by
  apply ext; intro n
  rw [mul_coeff_sum, mul_coeff_sum]
  refine Finset.sum_bij (fun i _ => n - i) ?_ ?_ ?_ ?_
  · intro i hi; simp only [Finset.mem_range] at hi ⊢; omega
  · intro i1 hi1 i2 hi2 heq; simp only [Finset.mem_range] at hi1 hi2; omega
  · intro j hj
    simp only [Finset.mem_range] at hj
    exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i hi
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h2 : n - (n - i) = i := by omega
    rw [h2, mul_comm]

private lemma mul_assoc_aux (f g h : PS R) : f * g * h = f * (g * h) := by
  apply ext; intro n
  rw [mul_coeff_sum, mul_coeff_sum]
  simp only [mul_coeff_sum, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    congr 1; omega
  · intro q hq
    rcases q with ⟨a, b⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
  · intro p hp
    rcases p with ⟨a, b⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp
    have hsub : n - a = n - b - (a - b) := by omega
    dsimp only
    rw [hsub, mul_assoc]

private lemma one_mul_aux (f : PS R) : 1 * f = f := by
  apply ext; intro n
  rw [mul_coeff_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

private lemma left_distrib_aux (f g h : PS R) : f * (g + h) = f * g + f * h := by
  apply ext; intro n
  simp only [add_coeff, mul_coeff_sum, mul_add, Finset.sum_add_distrib]

instance : CommRing (PS R) where
  add := (· + ·)
  add_assoc a b c := by apply ext; intro n; exact add_assoc _ _ _
  zero := 0
  zero_add a := by apply ext; intro n; exact zero_add _
  add_zero a := by apply ext; intro n; exact add_zero _
  nsmul := nsmulRec
  neg := Neg.neg
  zsmul := zsmulRec
  neg_add_cancel a := by apply ext; intro n; exact neg_add_cancel _
  sub := (· - ·)
  sub_eq_add_neg a b := by apply ext; intro n; exact sub_eq_add_neg _ _
  add_comm a b := by apply ext; intro n; exact add_comm _ _
  mul := (· * ·)
  mul_assoc := mul_assoc_aux
  one := 1
  one_mul := one_mul_aux
  mul_one a := by rw [mul_comm_aux, one_mul_aux]
  left_distrib := left_distrib_aux
  right_distrib a b c := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux a c, mul_comm_aux b c]
  zero_mul a := by
    apply ext; intro n
    simp [mul_coeff_sum]
  mul_zero a := by rw [mul_comm_aux]; apply ext; intro n; simp [mul_coeff_sum]
  mul_comm := mul_comm_aux

lemma finSumLt_coeff (n : Nat) (f : Nat → PS R) (k : Nat) :
    (finSumLt n f).coeff k = finSumLt n (fun i => (f i).coeff k) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [finSumLt, ih]

lemma sum_coeff {ι : Type*} (s : Finset ι) (f : ι → PS R) (k : Nat) :
    (∑ i ∈ s, f i).coeff k = ∑ i ∈ s, (f i).coeff k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

def C (r : R) : PS R := ⟨fun n => if n = 0 then r else 0⟩
def X : PS R := ⟨fun n => if n = 1 then 1 else 0⟩

@[simp] lemma C_coeff (r : R) (n : Nat) : (C r).coeff n = if n = 0 then r else 0 := rfl
@[simp] lemma X_coeff (n : Nat) : (X : PS R).coeff n = if n = 1 then 1 else 0 := rfl

lemma C_zero : C (0 : R) = 0 := by apply ext; intro n; simp
lemma C_one : C (1 : R) = 1 := by apply ext; intro n; simp
lemma C_add (r s : R) : C (r + s) = C r + C s := by
  apply ext; intro n; by_cases h : n = 0 <;> simp [h]
lemma C_neg (r : R) : C (-r) = -C r := by
  apply ext; intro n; by_cases h : n = 0 <;> simp [h]
lemma C_sub (r s : R) : C (r - s) = C r - C s := by
  apply ext; intro n; by_cases h : n = 0 <;> simp [h]
lemma C_mul_coeff (r : R) (f : PS R) (n : Nat) : (C r * f).coeff n = r * f.coeff n := by
  rw [mul_coeff_sum, Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h
lemma C_mul (r s : R) : C (r * s) = C r * C s := by
  apply ext; intro n; rw [C_mul_coeff]; by_cases h : n = 0 <;> simp [h]

def C_hom : R →+* PS R where
  toFun := C
  map_one' := C_one
  map_mul' := C_mul
  map_zero' := C_zero
  map_add' := C_add

lemma C_pow (r : R) (n : Nat) : (C r) ^ n = C (r ^ n) :=
  (map_pow C_hom r n).symm

lemma neg_one_pow_eq_C (a : Nat) : (-1 : PS R) ^ a = C ((-1 : R) ^ a) := by
  rw [← C_one, ← C_neg, C_pow]

lemma X_mul_coeff_zero (f : PS R) : (X * f).coeff 0 = 0 := by
  simp [mul_coeff_sum]

lemma X_mul_coeff_succ (f : PS R) (n : Nat) : (X * f).coeff (n + 1) = f.coeff n := by
  rw [mul_coeff_sum, Finset.sum_eq_single 1]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma X_pow_coeff (k n : Nat) : ((X : PS R) ^ k).coeff n = if n = k then 1 else 0 := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_coeff_sum]
    cases n with
    | zero => simp
    | succ n =>
      rw [Finset.sum_eq_single 1]
      · simp [ih]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma X_pow_mul_coeff (k : Nat) (f : PS R) (n : Nat) :
    ((X : PS R) ^ k * f).coeff n = if k ≤ n then f.coeff (n - k) else 0 := by
  rw [mul_coeff_sum]
  by_cases hkn : k ≤ n
  · rw [if_pos hkn, Finset.sum_eq_single k]
    · simp [X_pow_coeff]
    · intro i _ hi; simp [X_pow_coeff, hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [if_neg hkn]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik : i ≠ k := by omega
    simp [X_pow_coeff, hik]

lemma coeff_zero_mul (f g : PS R) : (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  simp [mul_coeff_sum]

lemma coeff_zero_pow (f : PS R) (n : Nat) : (f ^ n).coeff 0 = (f.coeff 0) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, pow_succ, coeff_zero_mul, ih]

lemma nzd_of_coeff_zero_nzd {a b : PS R}
    (ha : ∀ x : R, a.coeff 0 * x = 0 → x = 0) (h : a * b = 0) : b = 0 := by
  apply ext; intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have h0 : (a * b).coeff n = 0 := by rw [h]; rfl
    rw [mul_coeff_sum] at h0
    have hsplit : ∑ i ∈ Finset.range (n + 1), a.coeff i * b.coeff (n - i) =
        a.coeff 0 * b.coeff n := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro i hi hne
        have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hlt : n - i < n := by omega
        rw [ih (n - i) hlt, zero_coeff, mul_zero]
      · intro hmem; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) hmem
    rw [hsplit] at h0
    exact ha _ h0

lemma nzd_of_coeff_zero_one {a b : PS R} (ha : a.coeff 0 = 1) (h : a * b = 0) : b = 0 :=
  nzd_of_coeff_zero_nzd (fun x hx => by rw [ha, one_mul] at hx; exact hx) h

lemma nzd_X {b : PS R} (h : (X : PS R) * b = 0) : b = 0 := by
  apply ext; intro n
  have h0 : ((X : PS R) * b).coeff (n + 1) = 0 := by rw [h]; rfl
  rw [X_mul_coeff_succ] at h0
  exact h0

lemma eq_of_sq_eq {a b : PS R}
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (ha : a.coeff 0 = 1) (hb : b.coeff 0 = 1) (hsq : a ^ 2 = b ^ 2) : a = b := by
  have hprod : (a + b) * (a - b) = 0 := by
    have : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
    rw [this, hsq, sub_self]
  have h0 : (a + b).coeff 0 = 2 := by
    rw [add_coeff, ha, hb]; norm_num
  have hsub : a - b = 0 :=
    nzd_of_coeff_zero_nzd (fun x hx => h2 x (by rwa [h0] at hx)) hprod
  exact sub_eq_zero.mp hsub

def negX (f : PS R) : PS R := ⟨fun n => (-1 : R) ^ n * f.coeff n⟩

@[simp] lemma negX_coeff (f : PS R) (n : Nat) :
    (negX f).coeff n = (-1 : R) ^ n * f.coeff n := rfl

lemma negX_add (f g : PS R) : negX (f + g) = negX f + negX g := by
  apply ext; intro n; simp [mul_add]

lemma negX_neg (f : PS R) : negX (-f) = -negX f := by
  apply ext; intro n; simp

lemma negX_sub (f g : PS R) : negX (f - g) = negX f - negX g := by
  apply ext; intro n; simp [mul_sub]

lemma negX_mul (f g : PS R) : negX (f * g) = negX f * negX g := by
  apply ext; intro n
  simp only [negX_coeff, mul_coeff_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hpow : (-1 : R) ^ n = (-1 : R) ^ i * (-1 : R) ^ (n - i) := by
    rw [← pow_add, Nat.add_sub_of_le hin]
  rw [hpow]; ring

lemma negX_C (r : R) : negX (C r) = C r := by
  apply ext; intro n; by_cases h : n = 0 <;> simp [h]

lemma negX_X : negX (X : PS R) = -X := by
  apply ext; intro n; by_cases h : n = 1 <;> simp [h]

lemma negX_negX (f : PS R) : negX (negX f) = f := by
  apply ext; intro n
  simp only [negX_coeff, ← mul_assoc, ← pow_add]
  have h : (-1 : R) ^ (n + n) = 1 := by
    rw [← two_mul, pow_mul]; norm_num
  rw [h, one_mul]

def map {S : Type*} [CommRing S] (φ : R →+* S) : PS R →+* PS S where
  toFun f := ⟨fun n => φ (f.coeff n)⟩
  map_one' := by apply ext; intro n; by_cases h : n = 0 <;> simp [h]
  map_mul' f g := by
    apply ext; intro n
    dsimp only
    simp only [mul_coeff_sum, map_sum, map_mul]
  map_zero' := by apply ext; intro n; simp
  map_add' f g := by apply ext; intro n; simp

@[simp] lemma map_coeff {S : Type*} [CommRing S] (φ : R →+* S) (f : PS R) (n : Nat) :
    (map φ f).coeff n = φ (f.coeff n) := rfl

lemma map_C {S : Type*} [CommRing S] (φ : R →+* S) (r : R) :
    map φ (C r) = C (φ r) := by
  apply ext; intro n; by_cases h : n = 0 <;> simp [h]

lemma map_X {S : Type*} [CommRing S] (φ : R →+* S) :
    map φ (X : PS R) = X := by
  apply ext; intro n; by_cases h : n = 1 <;> simp [h]

end PS
end PS

section Bridges

abbrev PS2 (R : Type*) := PS (PS R)
abbrev PS3 (R : Type*) := PS (PS (PS R))
abbrev PS4 (R : Type*) := PS (PS (PS (PS R)))

variable {R : Type*} [CommRing R]

def toPS2 (F : FPS2 R) : PS2 R := ⟨fun a => ⟨fun b => F a b⟩⟩
def toPS3 (F : FPS3 R) : PS3 R := ⟨fun a => ⟨fun b => ⟨fun c => F a b c⟩⟩⟩
def toPS4 (F : FPS4 R) : PS4 R := ⟨fun a => ⟨fun b => ⟨fun c => ⟨fun d => F a b c d⟩⟩⟩⟩

@[simp] lemma toPS2_coeff (F : FPS2 R) (a b : Nat) : ((toPS2 F).coeff a).coeff b = F a b := rfl
@[simp] lemma toPS3_coeff (F : FPS3 R) (a b c : Nat) :
    (((toPS3 F).coeff a).coeff b).coeff c = F a b c := rfl
@[simp] lemma toPS4_coeff (F : FPS4 R) (a b c d : Nat) :
    ((((toPS4 F).coeff a).coeff b).coeff c).coeff d = F a b c d := rfl

lemma toPS2_injective {F G : FPS2 R} (h : toPS2 F = toPS2 G) : F = G := by
  funext a b
  exact congrArg (fun P => (P.coeff a).coeff b) h

lemma toPS3_injective {F G : FPS3 R} (h : toPS3 F = toPS3 G) : F = G := by
  funext a b c
  exact congrArg (fun P => ((P.coeff a).coeff b).coeff c) h

lemma toPS4_injective {F G : FPS4 R} (h : toPS4 F = toPS4 G) : F = G := by
  funext a b c d
  exact congrArg (fun P => (((P.coeff a).coeff b).coeff c).coeff d) h

lemma toPS2_mul (f g : FPS2 R) : toPS2 (fps2Mul f g) = toPS2 f * toPS2 g := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [toPS2_coeff, fps2Mul, PS.mul_coeff, PS.finSumLt_coeff]

lemma toPS3_one : toPS3 (fps3One : FPS3 R) = 1 := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [toPS3_coeff, fps3One, PS.one_coeff]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

lemma toPS3_mul (f g : FPS3 R) : toPS3 (fps3Mul f g) = toPS3 f * toPS3 g := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [toPS3_coeff, fps3Mul, PS.mul_coeff, PS.finSumLt_coeff]

lemma toPS3_pow (f : FPS3 R) (n : Nat) : toPS3 (fps3Pow f n) = (toPS3 f) ^ n := by
  induction n with
  | zero => exact toPS3_one
  | succ n ih => rw [fps3Pow, toPS3_mul, ih, pow_succ]

lemma toPS4_zero : toPS4 (fun _ _ _ _ => (0 : R)) = 0 := rfl

lemma toPS4_add (f g : FPS4 R) : toPS4 (fps4Add f g) = toPS4 f + toPS4 g := rfl

lemma toPS4_sub (f g : FPS4 R) : toPS4 (fps4Sub f g) = toPS4 f - toPS4 g := rfl

lemma toPS4_mul (f g : FPS4 R) : toPS4 (fps4Mul f g) = toPS4 f * toPS4 g := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [toPS4_coeff, fps4Mul, PS.mul_coeff, PS.finSumLt_coeff]

-- Coordinate elements and lifts
def c2 (r : R) : PS2 R := PS.C (PS.C r)
def x2 : PS2 R := PS.X
def y2 : PS2 R := PS.C PS.X

def c3 (r : R) : PS3 R := PS.C (PS.C (PS.C r))
def x3 : PS3 R := PS.X
def y3 : PS3 R := PS.C PS.X
def z3 : PS3 R := PS.C (PS.C PS.X)

def c4 (r : R) : PS4 R := PS.C (PS.C (PS.C (PS.C r)))
def t1 : PS4 R := PS.X
def t2 : PS4 R := PS.C PS.X
def t3 : PS4 R := PS.C (PS.C PS.X)
def t4 : PS4 R := PS.C (PS.C (PS.C PS.X))

def liftX2 (f : PS R) : PS2 R := PS.map PS.C_hom f
def liftY2 (f : PS R) : PS2 R := PS.C f

lemma liftX2_coeff (f : PS R) (a b : Nat) :
    ((liftX2 f).coeff a).coeff b = if b = 0 then f.coeff a else 0 := rfl

lemma liftY2_coeff (f : PS R) (a b : Nat) :
    ((liftY2 f).coeff a).coeff b = if a = 0 then f.coeff b else 0 := by
  by_cases ha : a = 0 <;> simp [liftY2, ha]

def liftX3 (f : PS R) : PS3 R := PS.map (PS.C_hom.comp PS.C_hom) f
def liftY3 (f : PS R) : PS3 R := PS.C (PS.map PS.C_hom f)
def liftZ3 (f : PS R) : PS3 R := PS.C (PS.C f)

def liftT1 (f : PS R) : PS4 R := PS.map (PS.C_hom.comp (PS.C_hom.comp PS.C_hom)) f
def liftT2 (f : PS R) : PS4 R := PS.C (PS.map (PS.C_hom.comp PS.C_hom) f)
def liftT3 (f : PS R) : PS4 R := PS.C (PS.C (PS.map PS.C_hom f))
def liftT4 (f : PS R) : PS4 R := PS.C (PS.C (PS.C f))

lemma toPS3_fps3X : toPS3 (fps3X : FPS3 R) = x3 := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [toPS3_coeff, fps3X, x3, PS.X_coeff]
  by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]

lemma toPS3_fps3Z : toPS3 (fps3Z : FPS3 R) = z3 := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [toPS3_coeff, fps3Z, z3, PS.C_coeff]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 1 <;> simp [ha, hb, hc]

lemma nzd_PS2_of_c00_nzd {a b : PS2 R}
    (ha : ∀ x : R, ((a.coeff 0).coeff 0) * x = 0 → x = 0) (h : a * b = 0) : b = 0 :=
  PS.nzd_of_coeff_zero_nzd (fun _ hx => PS.nzd_of_coeff_zero_nzd ha hx) h

lemma nzd_PS3_of_c000_nzd {a b : PS3 R}
    (ha : ∀ x : R, (((a.coeff 0).coeff 0).coeff 0) * x = 0 → x = 0) (h : a * b = 0) : b = 0 :=
  PS.nzd_of_coeff_zero_nzd (fun _ hx => nzd_PS2_of_c00_nzd ha hx) h

lemma nzd_PS4_of_c0000_nzd {a b : PS4 R}
    (ha : ∀ x : R, ((((a.coeff 0).coeff 0).coeff 0).coeff 0) * x = 0 → x = 0) (h : a * b = 0) :
    b = 0 :=
  PS.nzd_of_coeff_zero_nzd (fun _ hx => nzd_PS3_of_c000_nzd ha hx) h

lemma nzd_PS2_of_c00_one {a b : PS2 R} (ha : (a.coeff 0).coeff 0 = 1) (h : a * b = 0) : b = 0 :=
  nzd_PS2_of_c00_nzd (fun x hx => by rw [ha, one_mul] at hx; exact hx) h

lemma nzd_PS3_of_c000_one {a b : PS3 R} (ha : ((a.coeff 0).coeff 0).coeff 0 = 1) (h : a * b = 0) :
    b = 0 :=
  nzd_PS3_of_c000_nzd (fun x hx => by rw [ha, one_mul] at hx; exact hx) h

lemma nzd_PS4_of_c0000_one {a b : PS4 R}
    (ha : (((a.coeff 0).coeff 0).coeff 0).coeff 0 = 1) (h : a * b = 0) : b = 0 :=
  nzd_PS4_of_c0000_nzd (fun x hx => by rw [ha, one_mul] at hx; exact hx) h

lemma eq_of_sq_eq_PS3 {a b : PS3 R}
    (h2 : ∀ x : R, (2 : R) * x = 0 → x = 0)
    (ha : ((a.coeff 0).coeff 0).coeff 0 = 1) (hb : ((b.coeff 0).coeff 0).coeff 0 = 1)
    (hsq : a ^ 2 = b ^ 2) : a = b := by
  have hprod : (a + b) * (a - b) = 0 := by
    have : (a + b) * (a - b) = a ^ 2 - b ^ 2 := by ring
    rw [this, hsq, sub_self]
  have h0 : (((a + b).coeff 0).coeff 0).coeff 0 = 2 := by
    simp only [PS.add_coeff, ha, hb]; norm_num
  have hsub : a - b = 0 :=
    nzd_PS3_of_c000_nzd (fun x hx => h2 x (by rwa [h0] at hx)) hprod
  exact sub_eq_zero.mp hsub

lemma two_nzd_of_unit {u : R} (hu : 2 * u = 1) : ∀ x : R, (2 : R) * x = 0 → x = 0 := by
  intro x hx
  calc x = 1 * x := (one_mul x).symm
    _ = (2 * u) * x := by rw [hu]
    _ = u * (2 * x) := by ring
    _ = u * 0 := by rw [hx]
    _ = 0 := mul_zero u

end Bridges

section EulerSqrt

variable {R : Type*} [CommRing R]

def eulerSqrtPS (u δ ε : R) : PS R := ⟨eulerSqrt u δ ε⟩

lemma eulerSqrtEven_sq_coeff (u δ ε : R) (hu : 2 * u = 1) (m : Nat) :
    finSumLt (m + 1) (fun j => eulerSqrtEven u δ ε j * eulerSqrtEven u δ ε (m - j)) =
      eulerRadCoeff δ ε m := by
  cases m with
  | zero =>
    simp [finSumLt, eulerSqrtEven, eulerRadCoeff]
  | succ m =>
    rw [finSumLt_eq_sum]
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.sub_self, Nat.sub_zero]
    have h0 : eulerSqrtEven u δ ε 0 = 1 := by rw [eulerSqrtEven]
    have hsucc : eulerSqrtEven u δ ε (m + 1) =
        u * (eulerRadCoeff δ ε (m + 1) -
          finSumBelow m (fun j _ => eulerSqrtEven u δ ε (j + 1) * eulerSqrtEven u δ ε (m - j))) := by
      rw [eulerSqrtEven]
    have hsub : ∀ k ∈ Finset.range m, m + 1 - (k + 1) = m - k := fun k _ => by omega
    have hmid : ∑ k ∈ Finset.range m,
        eulerSqrtEven u δ ε (k + 1) * eulerSqrtEven u δ ε (m + 1 - (k + 1)) =
        finSumBelow m (fun j _ => eulerSqrtEven u δ ε (j + 1) * eulerSqrtEven u δ ε (m - j)) := by
      rw [finSumBelow_eq_finSumLt, finSumLt_eq_sum]
      exact Finset.sum_congr rfl (fun k hk => by rw [hsub k hk])
    rw [hmid, h0, hsucc]
    set S := finSumBelow m (fun j _ => eulerSqrtEven u δ ε (j + 1) * eulerSqrtEven u δ ε (m - j))
    set c := eulerRadCoeff δ ε (m + 1)
    calc S + 1 * (u * (c - S)) + u * (c - S) * 1
        = S + (2 * u) * (c - S) := by ring
      _ = S + 1 * (c - S) := by rw [hu]
      _ = c := by ring

lemma eulerSqrtPS_sq (u δ ε : R) (hu : 2 * u = 1) :
    (eulerSqrtPS u δ ε) ^ 2 =
      1 - PS.C (2 * δ) * PS.X ^ 2 + PS.C ε * PS.X ^ 4 := by
  apply PS.ext; intro n
  rw [sq, PS.mul_coeff_sum]
  have hrhs : (1 - PS.C (2 * δ) * PS.X ^ 2 + PS.C ε * PS.X ^ 4 : PS R).coeff n =
      if n % 2 = 0 then eulerRadCoeff δ ε (n / 2) else 0 := by
    simp only [PS.add_coeff, PS.sub_coeff, PS.one_coeff, PS.C_mul_coeff, PS.X_pow_coeff]
    rcases n with _ | _ | _ | _ | _ | n <;> simp [eulerRadCoeff]
    · intro _
      match hq : (n + 5) / 2 with
      | 0 | 1 | 2 => omega
      | k + 3 => rfl
  rw [hrhs]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have hn2 : n = 2 * (n / 2) := by omega
    rw [← eulerSqrtEven_sq_coeff u δ ε hu (n / 2), finSumLt_eq_sum]
    have hsplit : ∑ i ∈ Finset.range (n + 1),
        (eulerSqrtPS u δ ε).coeff i * (eulerSqrtPS u δ ε).coeff (n - i) =
        ∑ i ∈ Finset.range (n + 1),
          if i % 2 = 0 then eulerSqrtEven u δ ε (i / 2) * eulerSqrtEven u δ ε ((n - i) / 2)
          else 0 := by
      apply Finset.sum_congr rfl
      intro i hi
      simp only [eulerSqrtPS, eulerSqrt]
      by_cases hi2 : i % 2 = 0
      · have hni : (n - i) % 2 = 0 := by omega
        simp [hi2, hni]
      · simp [hi2]
    rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_bij (fun i _ => i / 2) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
      omega
    · intro i1 hi1 i2 hi2 heq
      simp only [Finset.mem_filter, Finset.mem_range] at hi1 hi2
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * j, ?_, by omega⟩
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      have : (n - i) / 2 = n / 2 - i / 2 := by omega
      rw [this]
  · rw [if_neg hn]
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    simp only [eulerSqrtPS, eulerSqrt]
    by_cases hi2 : i % 2 = 0
    · have hni : (n - i) % 2 ≠ 0 := by omega
      simp [hi2, hni]
    · simp [hi2]

lemma eulerSqrtPS_negX (u δ ε : R) :
    PS.negX (eulerSqrtPS u δ ε) = eulerSqrtPS u δ ε := by
  apply PS.ext; intro n
  simp only [PS.negX_coeff, eulerSqrtPS, eulerSqrt]
  by_cases hn : n % 2 = 0
  · rw [if_pos hn]
    have hpow : (-1 : R) ^ n = 1 := by
      have : n = 2 * (n / 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hpow, one_mul]
  · simp [hn]

lemma eulerSqrt_0 (u δ ε : R) : eulerSqrt u δ ε 0 = 1 := by
  simp [eulerSqrt, eulerSqrtEven]

lemma eulerSqrt_1 (u δ ε : R) : eulerSqrt u δ ε 1 = 0 := by
  simp [eulerSqrt]

lemma eulerSqrt_2 (u δ ε : R) (hu : 2 * u = 1) : eulerSqrt u δ ε 2 = -δ := by
  simp only [eulerSqrt, show 2 % 2 = 0 by decide, ↓reduceIte, show 2 / 2 = 1 by decide,
    eulerSqrtEven, eulerRadCoeff, finSumBelow, sub_zero]
  calc u * -(2 * δ) = -(2 * u) * δ := by ring
    _ = -1 * δ := by rw [hu]
    _ = -δ := by ring

lemma eulerSqrt_4 (u δ ε : R) (hu : 2 * u = 1) : 2 * eulerSqrt u δ ε 4 = ε - δ ^ 2 := by
  simp only [eulerSqrt, show 4 % 2 = 0 by decide, ↓reduceIte, show 4 / 2 = 2 by decide,
    eulerSqrtEven, eulerRadCoeff, finSumBelow, zero_add]
  have h1 : u * (-(2 * δ) - 0) = -δ := by linear_combination -δ * hu
  rw [h1]
  linear_combination (ε - δ ^ 2) * hu

end EulerSqrt

section EulerFGLProps

variable {R : Type*} [CommRing R]

lemma eulerFGL_geom_mul (ε : R) :
    (1 - c2 ε * x2 ^ 2 * y2 ^ 2) *
      toPS2 (fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0) = 1 := by
  set G : PS2 R := toPS2 (fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0)
  have hterm : c2 ε * x2 ^ 2 * y2 ^ 2 * G =
      toPS2 (fun a b => if 2 ≤ a ∧ 2 ≤ b ∧ a - 2 = b - 2 ∧ (a - 2) % 2 = 0 then
        ε * ε ^ ((a - 2) / 2) else 0) := by
    apply PS.ext; intro a; apply PS.ext; intro b
    have h1 : (c2 ε * x2 ^ 2 * y2 ^ 2 * G) =
        PS.C (PS.C ε * PS.X ^ 2) * (PS.X ^ 2 * G) := by
      simp only [c2, x2, y2, PS.C_mul, PS.C_pow]; ring
    rw [h1, PS.C_mul_coeff, PS.X_pow_mul_coeff]
    by_cases ha : 2 ≤ a
    · rw [if_pos ha, mul_assoc, PS.C_mul_coeff, PS.X_pow_mul_coeff]
      by_cases hb : 2 ≤ b
      · rw [if_pos hb]
        simp only [G, toPS2_coeff, ha, hb, true_and]
        split_ifs <;> ring
      · rw [if_neg hb]; simp [ha, hb]
    · rw [if_neg ha]; simp [ha]
  rw [sub_mul, one_mul, hterm]
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [PS.sub_coeff, PS.one_coeff, G, toPS2_coeff]
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · subst hb0; simp
    · simp [hb0, Ne.symm hb0]
  · by_cases ha1 : a = 1
    · subst ha1; simp
    · have ha2 : 2 ≤ a := by omega
      by_cases hab : a = b ∧ a % 2 = 0
      · rcases hab with ⟨rfl, hmod⟩
        have hmod2 : (a - 2) % 2 = 0 := by omega
        have hpow : a / 2 = (a - 2) / 2 + 1 := by omega
        simp only [ha0, ↓reduceIte, ha2, hmod, hmod2, and_self, PS.zero_coeff]
        rw [hpow, pow_succ']; ring
      · have hnot : ¬ (2 ≤ a ∧ 2 ≤ b ∧ a - 2 = b - 2 ∧ (a - 2) % 2 = 0) := by omega
        simp [ha0, hab, hnot]

lemma eulerFGL_num_eq (u δ ε : R) :
    toPS2 (fun a b =>
      (if a = 1 then eulerSqrt u δ ε b else 0) +
      (if b = 1 then eulerSqrt u δ ε a else 0)) =
      x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε) := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [toPS2_coeff, PS.add_coeff, x2, y2, liftX2, liftY2, PS.C_mul_coeff]
  cases a with
  | zero =>
    simp only [PS.X_mul_coeff_zero, PS.zero_coeff, zero_add]
    cases b with
    | zero => simp [PS.X_mul_coeff_zero]
    | succ b =>
      rw [PS.X_mul_coeff_succ]
      simp [PS.C_hom, eulerSqrtPS]
  | succ a =>
    rw [PS.X_mul_coeff_succ]
    simp only [PS.C_coeff, eulerSqrtPS]
    cases b with
    | zero => by_cases ha : a = 0 <;> simp [ha, PS.X_mul_coeff_zero]
    | succ b =>
      rw [PS.X_mul_coeff_succ]
      by_cases ha : a = 0 <;> simp [ha, PS.C_hom]

lemma eulerFGL_mul_den (u δ ε : R) :
    (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * toPS2 (eulerFGL u δ ε) =
      x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε) := by
  rw [eulerFGL, toPS2_mul, eulerFGL_num_eq]
  calc (1 - c2 ε * x2 ^ 2 * y2 ^ 2) *
        ((x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε)) *
          toPS2 (fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0))
      = (x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε)) *
          ((1 - c2 ε * x2 ^ 2 * y2 ^ 2) *
            toPS2 (fun a b => if a = b ∧ a % 2 = 0 then ε ^ (a / 2) else 0)) := by ring
    _ = (x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε)) * 1 := by
          rw [eulerFGL_geom_mul]
    _ = _ := mul_one _

lemma eulerFGL_unit_left (u δ ε : R) (a : Nat) :
    eulerFGL u δ ε a 0 = if a = 1 then 1 else 0 := by
  simp only [eulerFGL, fps2Mul, finSumLt_eq_sum]
  rw [Finset.sum_eq_single a]
  · simp [eulerSqrt_0]
  · intro i hi hne
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : a - i ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self a)) h

lemma eulerFGL_comm (u δ ε : R) (a b : Nat) :
    eulerFGL u δ ε a b = eulerFGL u δ ε b a := by
  simp only [eulerFGL, fps2Mul, finSumLt_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro j _
  apply Finset.sum_congr rfl; intro i _
  have h1 : (if a - i = b - j ∧ (a - i) % 2 = 0 then ε ^ ((a - i) / 2) else 0) =
      (if b - j = a - i ∧ (b - j) % 2 = 0 then ε ^ ((b - j) / 2) else 0) := by
    by_cases h : a - i = b - j
    · rw [h]
    · have h' : b - j ≠ a - i := Ne.symm h
      simp [h, h']
  rw [h1, add_comm]

lemma eulerFGL_unit_right (u δ ε : R) (b : Nat) :
    eulerFGL u δ ε 0 b = if b = 1 then 1 else 0 := by
  rw [eulerFGL_comm, eulerFGL_unit_left]

lemma eulerFGL_1_2 (u δ ε : R) (hu : 2 * u = 1) : eulerFGL u δ ε 1 2 = -δ := by
  simp only [eulerFGL, fps2Mul, finSumLt]
  simp [eulerSqrt_1, eulerSqrt_2 u δ ε hu]

lemma eulerFGL_2_3 (u δ ε : R) : eulerFGL u δ ε 2 3 = ε := by
  have h0 : eulerSqrtEven u δ ε 0 = 1 := by rw [eulerSqrtEven]
  simp only [eulerFGL, fps2Mul, finSumLt]
  simp [eulerSqrt, h0]

lemma eulerFGL_1_4 (u δ ε : R) (hu : 2 * u = 1) : 2 * eulerFGL u δ ε 1 4 = ε - δ ^ 2 := by
  have h : eulerFGL u δ ε 1 4 = eulerSqrt u δ ε 4 := by
    simp only [eulerFGL, fps2Mul, finSumLt]
    simp [eulerSqrt]
  rw [h]
  exact eulerSqrt_4 u δ ε hu

-- Diagonal evaluation x -> t, y -> -t as a ring hom PS2 R ->+* PS R
def evalDiagNeg : PS2 R →+* PS R where
  toFun F := ⟨fun n => finSumLt (n + 1) (fun i => (-1 : R) ^ (n - i) * (F.coeff i).coeff (n - i))⟩
  map_one' := by
    apply PS.ext; intro n
    dsimp only
    rw [finSumLt_eq_sum]
    cases n with
    | zero => simp
    | succ n =>
      simp only [PS.one_coeff, Nat.succ_ne_zero, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0; simp
      · simp [hi0]
  map_mul' F G := by
    apply PS.ext; intro n
    change finSumLt (n + 1) (fun i => (-1 : R) ^ (n - i) * ((F * G).coeff i).coeff (n - i)) =
      ((⟨fun k => finSumLt (k + 1) (fun i => (-1 : R) ^ (k - i) * (F.coeff i).coeff (k - i))⟩ : PS R) *
        ⟨fun k => finSumLt (k + 1) (fun i => (-1 : R) ^ (k - i) * (G.coeff i).coeff (k - i))⟩).coeff n
    simp only [PS.mul_coeff_sum, finSumLt_eq_sum, PS.sum_coeff]
    have hL : ∑ i ∈ Finset.range (n + 1),
        (-1 : R) ^ (n - i) *
          (∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (n - i + 1),
            (F.coeff p).coeff q * (G.coeff (i - p)).coeff (n - i - q)) =
        ∑ i ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (i + 1), ∑ q ∈ Finset.range (n - i + 1),
          (-1 : R) ^ (n - i) * ((F.coeff p).coeff q * (G.coeff (i - p)).coeff (n - i - q)) := by
      simp only [Finset.mul_sum]
    rw [hL]
    have hR : ∑ k ∈ Finset.range (n + 1),
        (∑ p ∈ Finset.range (k + 1), (-1 : R) ^ (k - p) * (F.coeff p).coeff (k - p)) *
        (∑ r ∈ Finset.range (n - k + 1), (-1 : R) ^ (n - k - r) * (G.coeff r).coeff (n - k - r)) =
        ∑ k ∈ Finset.range (n + 1), ∑ p ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
          ((-1 : R) ^ (k - p) * (F.coeff p).coeff (k - p)) *
          ((-1 : R) ^ (n - k - r) * (G.coeff r).coeff (n - k - r)) := by
      simp only [Finset.sum_mul]
      simp only [Finset.mul_sum]
    rw [hR]
    simp_rw [Finset.sum_sigma']
    refine Finset.sum_bij
      (fun t _ => ⟨t.2.1 + t.2.2, ⟨t.2.1, t.1 - t.2.1⟩⟩) ?_ ?_ ?_ ?_
    · intro t ht
      rcases t with ⟨i, ⟨p, q⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at ht ⊢
      omega
    · intro t1 ht1 t2 ht2 heq
      rcases t1 with ⟨i1, ⟨p1, q1⟩⟩
      rcases t2 with ⟨i2, ⟨p2, q2⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at ht1 ht2
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨h1, rfl, h3⟩
      have hi : i1 = i2 := by omega
      have hq : q1 = q2 := by omega
      subst hi; subst hq; rfl
    · intro s hs
      rcases s with ⟨k, ⟨p, r⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at hs
      refine ⟨⟨p + r, ⟨p, k - p⟩⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_range]; omega
      · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
        exact ⟨by omega, by omega⟩
    · intro t ht
      rcases t with ⟨i, ⟨p, q⟩⟩
      simp only [Finset.mem_sigma, Finset.mem_range] at ht
      have h1 : p + q - p = q := by omega
      have h2 : n - (p + q) - (i - p) = n - i - q := by omega
      dsimp only
      rw [h1, h2]
      have hpow : (-1 : R) ^ (n - i) = (-1 : R) ^ q * (-1 : R) ^ (n - i - q) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [hpow]; ring
  map_zero' := by
    apply PS.ext; intro n; simp [finSumLt_eq_sum]
  map_add' F G := by
    apply PS.ext; intro n
    simp only [PS.add_coeff, finSumLt_eq_sum, mul_add, Finset.sum_add_distrib]

lemma evalDiagNeg_x2 : evalDiagNeg (x2 : PS2 R) = PS.X := by
  apply PS.ext; intro n
  simp only [evalDiagNeg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    finSumLt_eq_sum, x2, PS.X_coeff]
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_eq_single 1]
    · by_cases hn : n = 0
      · subst hn; simp
      · simp [hn]
    · intro i _ hi; simp [hi]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma evalDiagNeg_y2 : evalDiagNeg (y2 : PS2 R) = -PS.X := by
  apply PS.ext; intro n
  simp only [evalDiagNeg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    finSumLt_eq_sum, y2, PS.C_coeff, PS.neg_coeff, PS.X_coeff]
  rw [Finset.sum_eq_single 0]
  · by_cases hn : n = 1
    · subst hn; simp
    · simp [hn]
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma evalDiagNeg_liftX2 (f : PS R) : evalDiagNeg (liftX2 f) = f := by
  apply PS.ext; intro n
  simp only [evalDiagNeg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    finSumLt_eq_sum, liftX2_coeff]
  rw [Finset.sum_eq_single n]
  · simp
  · intro i hi hne
    have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have : n - i ≠ 0 := by omega
    simp [this]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h

lemma evalDiagNeg_liftY2 (f : PS R) : evalDiagNeg (liftY2 f) = PS.negX f := by
  apply PS.ext; intro n
  simp only [evalDiagNeg, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    finSumLt_eq_sum, liftY2_coeff, PS.negX_coeff]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi; simp [hi]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h

lemma eulerFGL_isOdd (u δ ε : R) : IsOddFGL (eulerFGL u δ ε) := by
  have h := congrArg evalDiagNeg (eulerFGL_mul_den u δ ε)
  rw [map_mul, map_add, map_mul, map_mul, evalDiagNeg_x2, evalDiagNeg_y2,
    evalDiagNeg_liftX2, evalDiagNeg_liftY2, eulerSqrtPS_negX] at h
  have hzero : PS.X * eulerSqrtPS u δ ε + -PS.X * eulerSqrtPS u δ ε = 0 := by ring
  rw [hzero] at h
  have hden0 : (evalDiagNeg (1 - c2 ε * x2 ^ 2 * y2 ^ 2)).coeff 0 = 1 := by
    simp [evalDiagNeg, finSumLt, c2, x2, y2, PS.coeff_zero_mul, PS.coeff_zero_pow]
  have hev : evalDiagNeg (toPS2 (eulerFGL u δ ε)) = 0 :=
    PS.nzd_of_coeff_zero_one hden0 h
  intro n
  exact congrArg (fun P => P.coeff n) hev

end EulerFGLProps

section FPS3CompRingHom

variable {R : Type*} [CommRing R]

lemma fps3Pow_zero_of_lt {f : FPS3 R} (hf : f 0 0 0 = 0) :
    ∀ m a b c, a + b + c < m → fps3Pow f m a b c = 0 := by
  intro m
  induction m with
  | zero => intro a b c h; omega
  | succ m ih =>
    intro a b c h
    simp only [fps3Pow, fps3Mul, finSumLt_eq_sum]
    apply Finset.sum_eq_zero; intro i hi
    apply Finset.sum_eq_zero; intro j hj
    apply Finset.sum_eq_zero; intro k hk
    have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hk' : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases h0 : a - i = 0 ∧ b - j = 0 ∧ c - k = 0
    · rcases h0 with ⟨h1, h2, h3⟩
      rw [h1, h2, h3, hf, mul_zero]
    · have hlt : i + j + k < m := by omega
      rw [ih i j k hlt, zero_mul]

lemma fps3Mul_pow_zero_of_lt {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0)
    {m n a b c : Nat} (hlt : a + b + c < m + n) :
    fps3Mul (fps3Pow G m) (fps3Pow H n) a b c = 0 := by
  simp only [fps3Mul, finSumLt_eq_sum]
  apply Finset.sum_eq_zero; intro i hi
  apply Finset.sum_eq_zero; intro j hj
  apply Finset.sum_eq_zero; intro k hk
  have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hk' : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  by_cases hm : i + j + k < m
  · rw [fps3Pow_zero_of_lt hG m i j k hm, zero_mul]
  · have hn : (a - i) + (b - j) + (c - k) < n := by omega
    rw [fps3Pow_zero_of_lt hH n (a - i) (b - j) (c - k) hn, mul_zero]

lemma fps3Comp_eq_square_sum {F : FPS2 R} {G H : FPS3 R}
    (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) (a b c N : Nat) (hN : a + b + c ≤ N) :
    fps3Comp F G H a b c =
      ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        F m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c := by
  simp only [fps3Comp, finSumLt_eq_sum]
  have hinner : ∀ m ∈ Finset.range (a + b + c + 1),
      ∑ n ∈ Finset.range (a + b + c + 1 - m), F m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c =
      ∑ n ∈ Finset.range (N + 1), F m n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c := by
    intro m hm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro n _ hn
    simp only [Finset.mem_range] at hm hn
    rw [fps3Mul_pow_zero_of_lt hG hH (by omega), mul_zero]
  rw [Finset.sum_congr rfl hinner]
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro m _ hm
  simp only [Finset.mem_range] at hm
  apply Finset.sum_eq_zero
  intro n _
  rw [fps3Mul_pow_zero_of_lt hG hH (by omega), mul_zero]

lemma sum_triangle_eq {R : Type*} [CommRing R] (N : Nat) (f : Nat → Nat → R) :
    ∑ m ∈ Finset.range (N + 1), ∑ m1 ∈ Finset.range (m + 1), f m1 (m - m1) =
    ∑ m1 ∈ Finset.range (N + 1), ∑ m2 ∈ Finset.range (N + 1 - m1), f m1 m2 := by
  rw [Finset.sum_sigma' (f := fun m m1 => f m1 (m - m1)),
    Finset.sum_sigma' (f := fun m1 m2 => f m1 m2)]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_range] at hp ⊢
    omega
  · intro p1 hp1 p2 hp2 heq
    rcases p1 with ⟨a1, b1⟩
    rcases p2 with ⟨a2, b2⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hp1 hp2
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hsub⟩
    congr 1; omega
  · intro q hq
    rcases q with ⟨a, b⟩
    simp only [Finset.mem_sigma, Finset.mem_range] at hq
    refine ⟨⟨a + b, a⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_range]; omega
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]; omega
  · intro p _; rfl

def ps3Comp {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) : PS2 R →+* PS3 R where
  toFun F := toPS3 (fps3Comp (fun a b => (F.coeff a).coeff b) G H)
  map_one' := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    rw [toPS3_coeff, fps3Comp_eq_square_sum hG hH a b c (a + b + c) le_rfl]
    rw [Finset.sum_eq_single 0]
    · rw [Finset.sum_eq_single 0]
      · simp only [PS.one_coeff, ↓reduceIte, one_mul, fps3Pow]
        have h1 : fps3Mul (fps3One : FPS3 R) fps3One = fps3One := by
          apply toPS3_injective; rw [toPS3_mul, toPS3_one, one_mul]
        rw [h1]
        exact congrArg (fun P => ((P.coeff a).coeff b).coeff c) (toPS3_one (R := R))
      · intro n _ hn; simp [hn]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
    · intro m _ hm
      apply Finset.sum_eq_zero; intro n _; simp [hm]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  map_mul' F1 F2 := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    set N := a + b + c
    rw [toPS3_coeff, fps3Comp_eq_square_sum hG hH a b c N le_rfl]
    rw [← toPS3_mul, toPS3_coeff]
    have hR : fps3Mul (fps3Comp (fun m n => (F1.coeff m).coeff n) G H)
        (fps3Comp (fun m n => (F2.coeff m).coeff n) G H) a b c =
        ∑ m1 ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (N + 1),
          ∑ m2 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
            (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
              fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c := by
      simp only [fps3Mul, finSumLt_eq_sum]
      have hsub : ∀ i ∈ Finset.range (a + 1), ∀ j ∈ Finset.range (b + 1),
          ∀ k ∈ Finset.range (c + 1),
          fps3Comp (fun m n => (F1.coeff m).coeff n) G H i j k *
            fps3Comp (fun m n => (F2.coeff m).coeff n) G H (a - i) (b - j) (c - k) =
          ∑ m1 ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (N + 1),
            ∑ m2 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
              (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
                (fps3Mul (fps3Pow G m1) (fps3Pow H n1) i j k *
                  fps3Mul (fps3Pow G m2) (fps3Pow H n2) (a - i) (b - j) (c - k)) := by
        intro i hi j hj k hk
        have hi' : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hj' : j ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        have hk' : k ≤ c := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        rw [fps3Comp_eq_square_sum hG hH i j k N (by omega),
          fps3Comp_eq_square_sum hG hH (a - i) (b - j) (c - k) N (by omega)]
        simp only [Finset.sum_mul]
        simp only [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro m1 _
        apply Finset.sum_congr rfl; intro n1 _
        apply Finset.sum_congr rfl; intro m2 _
        apply Finset.sum_congr rfl; intro n2 _
        ring
      have h1 : ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
          fps3Comp (fun m n => (F1.coeff m).coeff n) G H i j k *
            fps3Comp (fun m n => (F2.coeff m).coeff n) G H (a - i) (b - j) (c - k) =
          ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
            ∑ m1 ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (N + 1),
              ∑ m2 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
                (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
                  (fps3Mul (fps3Pow G m1) (fps3Pow H n1) i j k *
                    fps3Mul (fps3Pow G m2) (fps3Pow H n2) (a - i) (b - j) (c - k)) :=
        Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj =>
          Finset.sum_congr rfl (fun k hk => hsub i hi j hj k hk)))
      rw [h1]
      trans ∑ m1 ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (N + 1),
          ∑ m2 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1),
            ∑ i ∈ Finset.range (a + 1), ∑ j ∈ Finset.range (b + 1), ∑ k ∈ Finset.range (c + 1),
              (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
                (fps3Mul (fps3Pow G m1) (fps3Pow H n1) i j k *
                  fps3Mul (fps3Pow G m2) (fps3Pow H n2) (a - i) (b - j) (c - k))
      · simp only [Finset.sum_comm (s := Finset.range (c + 1))]
        simp only [Finset.sum_comm (s := Finset.range (b + 1))]
        simp only [Finset.sum_comm (s := Finset.range (a + 1))]
      · apply Finset.sum_congr rfl; intro m1 _
        apply Finset.sum_congr rfl; intro n1 _
        apply Finset.sum_congr rfl; intro m2 _
        apply Finset.sum_congr rfl; intro n2 _
        simp only [← Finset.mul_sum]
        congr 1
        have hmul : fps3Mul (fps3Mul (fps3Pow G m1) (fps3Pow H n1))
            (fps3Mul (fps3Pow G m2) (fps3Pow H n2)) =
            fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) := by
          apply toPS3_injective
          simp only [toPS3_mul, toPS3_pow, pow_add]
          ring
        have hcoeff := congrArg (fun P => P a b c) hmul
        simpa only [fps3Mul, finSumLt_eq_sum] using hcoeff
    rw [hR]
    have hL : ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
        ((F1 * F2).coeff m).coeff n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c =
        ∑ m1 ∈ Finset.range (N + 1), ∑ m2 ∈ Finset.range (N + 1 - m1),
          ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1 - n1),
            (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
              fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c := by
      calc ∑ m ∈ Finset.range (N + 1), ∑ n ∈ Finset.range (N + 1),
            ((F1 * F2).coeff m).coeff n * fps3Mul (fps3Pow G m) (fps3Pow H n) a b c
          = ∑ m ∈ Finset.range (N + 1), ∑ m1 ∈ Finset.range (m + 1),
              ∑ n ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (n + 1),
                (F1.coeff m1).coeff n1 * (F2.coeff (m - m1)).coeff (n - n1) *
                  fps3Mul (fps3Pow G m) (fps3Pow H n) a b c := by
            apply Finset.sum_congr rfl; intro m _
            trans ∑ n ∈ Finset.range (N + 1), ∑ m1 ∈ Finset.range (m + 1),
                ∑ n1 ∈ Finset.range (n + 1),
                  (F1.coeff m1).coeff n1 * (F2.coeff (m - m1)).coeff (n - n1) *
                    fps3Mul (fps3Pow G m) (fps3Pow H n) a b c
            · apply Finset.sum_congr rfl; intro n _
              simp only [PS.mul_coeff_sum, PS.sum_coeff, Finset.sum_mul]
            · exact Finset.sum_comm
        _ = ∑ m1 ∈ Finset.range (N + 1), ∑ m2 ∈ Finset.range (N + 1 - m1),
              ∑ n ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (n + 1),
                (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff (n - n1) *
                  fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H n) a b c := by
            have := sum_triangle_eq N (fun m1 m2 =>
              ∑ n ∈ Finset.range (N + 1), ∑ n1 ∈ Finset.range (n + 1),
                (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff (n - n1) *
                  fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H n) a b c)
            rw [← this]
            apply Finset.sum_congr rfl; intro m _
            apply Finset.sum_congr rfl; intro m1 hm1
            have hm1' : m1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm1)
            rw [Nat.add_sub_of_le hm1']
        _ = ∑ m1 ∈ Finset.range (N + 1), ∑ m2 ∈ Finset.range (N + 1 - m1),
              ∑ n1 ∈ Finset.range (N + 1), ∑ n2 ∈ Finset.range (N + 1 - n1),
                (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
                  fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c := by
            apply Finset.sum_congr rfl; intro m1 _
            apply Finset.sum_congr rfl; intro m2 _
            have := sum_triangle_eq N (fun n1 n2 =>
              (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
                fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c)
            rw [← this]
            apply Finset.sum_congr rfl; intro n _
            apply Finset.sum_congr rfl; intro n1 hn1
            have hn1' : n1 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn1)
            rw [Nat.add_sub_of_le hn1']
    rw [hL]
    apply Finset.sum_congr rfl; intro m1 hm1
    rw [Finset.sum_comm (s := Finset.range (N + 1)) (t := Finset.range (N + 1))]
    -- Wait: on RHS we have sum n1, sum m2, sum n2; swap n1 and m2 on RHS
    trans ∑ m2 ∈ Finset.range (N + 1 - m1), ∑ n1 ∈ Finset.range (N + 1),
        ∑ n2 ∈ Finset.range (N + 1),
          (F1.coeff m1).coeff n1 * (F2.coeff m2).coeff n2 *
            fps3Mul (fps3Pow G (m1 + m2)) (fps3Pow H (n1 + n2)) a b c
    · apply Finset.sum_congr rfl; intro m2 _
      apply Finset.sum_congr rfl; intro n1 hn1
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro n2 hn2 hn2'
      simp only [Finset.mem_range] at hn1 hn2 hn2'
      rw [fps3Mul_pow_zero_of_lt hG hH (by omega), mul_zero]
    · apply Finset.sum_subset (Finset.range_mono (by omega))
      intro m2 hm2 hm2'
      simp only [Finset.mem_range] at hm1 hm2 hm2'
      apply Finset.sum_eq_zero; intro n1 _
      apply Finset.sum_eq_zero; intro n2 _
      rw [fps3Mul_pow_zero_of_lt hG hH (by omega), mul_zero]
  map_zero' := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp [fps3Comp, finSumLt_eq_sum]
  map_add' F1 F2 := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [toPS3_coeff, fps3Comp, finSumLt_eq_sum, PS.add_coeff, add_mul,
      Finset.sum_add_distrib]

lemma ps3Comp_c2 {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) (r : R) :
    ps3Comp hG hH (c2 r) = c3 r := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff]
  rw [fps3Comp_eq_square_sum hG hH a b c (a + b + c) le_rfl]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 0]
    · simp only [c2, PS.C_coeff, ↓reduceIte, fps3Pow]
      have h1 : fps3Mul (fps3One : FPS3 R) fps3One = fps3One := by
        apply toPS3_injective; rw [toPS3_mul, toPS3_one, one_mul]
      rw [h1, fps3One]
      simp only [c3, PS.C_coeff]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
    · intro n _ hn; simp [c2, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  · intro m _ hm
    apply Finset.sum_eq_zero; intro n _; simp [c2, hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

lemma ps3Comp_x2 {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) :
    ps3Comp hG hH x2 = toPS3 G := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff]
  rw [fps3Comp_eq_square_sum hG hH a b c (a + b + c + 1) (by omega)]
  rw [Finset.sum_eq_single 1]
  · rw [Finset.sum_eq_single 0]
    · simp only [x2, PS.X_coeff, PS.one_coeff, ↓reduceIte, one_mul]
      have h1 : fps3Mul (fps3Pow G 1) (fps3Pow H 0) = G := by
        apply toPS3_injective; rw [toPS3_mul, toPS3_pow, toPS3_pow]; simp
      rw [h1]
    · intro n _ hn; simp [x2, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro m _ hm
    apply Finset.sum_eq_zero; intro n _; simp [x2, hm]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma ps3Comp_y2 {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) :
    ps3Comp hG hH y2 = toPS3 H := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff]
  rw [fps3Comp_eq_square_sum hG hH a b c (a + b + c + 1) (by omega)]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single 1]
    · simp only [y2, PS.C_coeff, PS.X_coeff, ↓reduceIte, one_mul]
      have h1 : fps3Mul (fps3Pow G 0) (fps3Pow H 1) = H := by
        apply toPS3_injective; rw [toPS3_mul, toPS3_pow, toPS3_pow]; simp
      rw [h1]
    · intro n _ hn; simp [y2, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro m _ hm
    apply Finset.sum_eq_zero; intro n _; simp [y2, hm]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma ps3Comp_liftX2_coeff0 {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) (s : PS R) :
    (((ps3Comp hG hH (liftX2 s)).coeff 0).coeff 0).coeff 0 = s.coeff 0 := by
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff,
    fps3Comp, finSumLt, zero_add, liftX2_coeff, ↓reduceIte, fps3Pow, fps3Mul, fps3One]
  simp

lemma ps3Comp_liftY2_coeff0 {G H : FPS3 R} (hG : G 0 0 0 = 0) (hH : H 0 0 0 = 0) (s : PS R) :
    (((ps3Comp hG hH (liftY2 s)).coeff 0).coeff 0).coeff 0 = s.coeff 0 := by
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff,
    fps3Comp, finSumLt, zero_add, liftY2_coeff, ↓reduceIte, fps3Pow, fps3Mul, fps3One]
  simp

lemma ps3Comp_liftX2_fps3X {H : FPS3 R} (hH : H 0 0 0 = 0) (s : PS R) :
    ps3Comp (G := fps3X) (by simp [fps3X]) hH (liftX2 s) = liftX3 s := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff]
  rw [fps3Comp_eq_square_sum (by simp [fps3X]) hH a b c (a + b + c) le_rfl]
  have hpowX : ∀ m, fps3Mul (fps3Pow (fps3X : FPS3 R) m) (fps3Pow H 0) =
      fun a b c => if a = m ∧ b = 0 ∧ c = 0 then 1 else 0 := by
    intro m
    apply toPS3_injective
    rw [toPS3_mul, toPS3_pow, toPS3_pow, pow_zero, mul_one, toPS3_fps3X]
    apply PS.ext; intro i; apply PS.ext; intro j; apply PS.ext; intro k
    simp only [toPS3_coeff, x3, PS.X_pow_coeff]
    by_cases hi : i = m
    · subst hi; simp only [↓reduceIte, true_and, PS.one_coeff]
      by_cases hj : j = 0 <;> by_cases hk : k = 0 <;> simp [hj, hk]
    · simp [hi]
  have hinner : ∀ m ∈ Finset.range (a + b + c + 1),
      ∑ n ∈ Finset.range (a + b + c + 1),
        ((liftX2 s).coeff m).coeff n * fps3Mul (fps3Pow (fps3X : FPS3 R) m) (fps3Pow H n) a b c =
      s.coeff m * (if a = m ∧ b = 0 ∧ c = 0 then 1 else 0) := by
    intro m _
    rw [Finset.sum_eq_single 0]
    · simp only [liftX2_coeff, ↓reduceIte, hpowX]
    · intro n _ hn; simp [liftX2_coeff, hn]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h
  rw [Finset.sum_congr rfl hinner]
  rw [Finset.sum_eq_single a]
  · simp only [liftX3, PS.map_coeff, RingHom.coe_comp, Function.comp_apply, PS.C_hom,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
    by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc]
  · intro m _ hm; simp [Ne.symm hm]
  · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h

lemma ps3Comp_liftY2_fps3Z {G : FPS3 R} (hG : G 0 0 0 = 0) (s : PS R) :
    ps3Comp hG (H := fps3Z) (by simp [fps3Z]) (liftY2 s) = liftZ3 s := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
  simp only [ps3Comp, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, toPS3_coeff]
  rw [fps3Comp_eq_square_sum hG (by simp [fps3Z]) a b c (a + b + c) le_rfl]
  have hpowZ : ∀ n, fps3Mul (fps3Pow G 0) (fps3Pow (fps3Z : FPS3 R) n) =
      fun a b c => if a = 0 ∧ b = 0 ∧ c = n then 1 else 0 := by
    intro n
    apply toPS3_injective
    rw [toPS3_mul, toPS3_pow, toPS3_pow, pow_zero, one_mul, toPS3_fps3Z]
    have hz : (z3 : PS3 R) ^ n = PS.C (PS.C (PS.X ^ n)) := by
      induction n with
      | zero => simp [PS.C_one]
      | succ n ih => rw [pow_succ, pow_succ, ih, z3, ← PS.C_mul, ← PS.C_mul]
    rw [hz]
    apply PS.ext; intro i; apply PS.ext; intro j; apply PS.ext; intro k
    simp only [toPS3_coeff, PS.C_coeff]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> by_cases hk : k = n <;>
      simp [hi, hj, hk, PS.X_pow_coeff]
  rw [Finset.sum_eq_single 0]
  · rw [Finset.sum_eq_single c]
    · simp only [liftY2_coeff, ↓reduceIte, hpowZ, liftZ3, PS.C_coeff]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
    · intro n _ hn
      simp only [liftY2_coeff, ↓reduceIte, hpowZ, Ne.symm hn, and_false, ↓reduceIte, mul_zero]
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · intro m _ hm
    apply Finset.sum_eq_zero; intro n _; simp [liftY2_coeff, hm]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

end FPS3CompRingHom

section EulerAssocAndCP3

variable {R : Type*} [CommRing R]

lemma eulerFGL_ofXY_mul_den (u δ ε : R) :
    (1 - c3 ε * x3 ^ 2 * y3 ^ 2) * toPS3 (fps3OfXY (eulerFGL u δ ε)) =
      x3 * liftY3 (eulerSqrtPS u δ ε) + y3 * liftX3 (eulerSqrtPS u δ ε) := by
  have hmap := congrArg (PS.map (PS.map PS.C_hom)) (eulerFGL_mul_den u δ ε)
  have hLHS : PS.map (PS.map PS.C_hom) (toPS2 (eulerFGL u δ ε)) =
      toPS3 (fps3OfXY (eulerFGL u δ ε)) := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [PS.map_coeff, toPS2_coeff, toPS3_coeff, fps3OfXY, PS.C_hom,
      RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
  have hc2 : PS.map (PS.map PS.C_hom) (c2 ε) = c3 ε := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [PS.map_coeff, c2, c3, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
      PS.C_coeff]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [ha, hb, hc]
  have hx2 : PS.map (PS.map PS.C_hom) (x2 : PS2 R) = x3 := by
    rw [x2, x3, PS.map_X]
  have hy2 : PS.map (PS.map PS.C_hom) (y2 : PS2 R) = y3 := by
    rw [y2, y3, PS.map_C, PS.map_X]
  have hlx : PS.map (PS.map PS.C_hom) (liftX2 (eulerSqrtPS u δ ε)) =
      liftX3 (eulerSqrtPS u δ ε) := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [PS.map_coeff, liftX2_coeff, liftX3, PS.C_hom, RingHom.coe_comp,
      Function.comp_apply, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
    by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc]
  have hly : PS.map (PS.map PS.C_hom) (liftY2 (eulerSqrtPS u δ ε)) =
      liftY3 (eulerSqrtPS u δ ε) := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [PS.map_coeff, liftY2_coeff, liftY3, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
      OneHom.coe_mk, PS.C_coeff]
    by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc]
  simpa only [map_mul, map_sub, map_add, map_one, map_pow, hLHS, hc2, hx2, hy2, hlx, hly] using hmap

lemma eulerFGL_ofYZ_mul_den (u δ ε : R) :
    (1 - c3 ε * y3 ^ 2 * z3 ^ 2) * toPS3 (fps3OfYZ (eulerFGL u δ ε)) =
      y3 * liftZ3 (eulerSqrtPS u δ ε) + z3 * liftY3 (eulerSqrtPS u δ ε) := by
  have hmap := congrArg (PS.C_hom (R := PS2 R)) (eulerFGL_mul_den u δ ε)
  have hLHS : PS.C_hom (toPS2 (eulerFGL u δ ε)) = toPS3 (fps3OfYZ (eulerFGL u δ ε)) := by
    apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
    simp only [PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff,
      toPS3_coeff, fps3OfYZ]
    by_cases ha : a = 0 <;> simp [ha]
  have hc2 : PS.C_hom (c2 ε) = c3 ε := rfl
  have hx2 : PS.C_hom (x2 : PS2 R) = y3 := rfl
  have hy2 : PS.C_hom (y2 : PS2 R) = z3 := rfl
  have hlx : PS.C_hom (liftX2 (eulerSqrtPS u δ ε)) = liftY3 (eulerSqrtPS u δ ε) := rfl
  have hly : PS.C_hom (liftY2 (eulerSqrtPS u δ ε)) = liftZ3 (eulerSqrtPS u δ ε) := rfl
  simpa only [map_mul, map_sub, map_add, map_one, map_pow, hLHS, hc2, hx2, hy2, hlx, hly] using hmap

lemma liftX3_sq (u δ ε : R) (hu : 2 * u = 1) :
    (liftX3 (eulerSqrtPS u δ ε)) ^ 2 = 1 - c3 (2 * δ) * x3 ^ 2 + c3 ε * x3 ^ 4 := by
  have h := congrArg (PS.map (PS.C_hom.comp PS.C_hom)) (eulerSqrtPS_sq u δ ε hu)
  have hC : ∀ r : R, PS.map (PS.C_hom.comp PS.C_hom) (PS.C r) = c3 r := fun r => by
    rw [PS.map_C]; rfl
  simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, PS.map_X] at h
  exact h

lemma liftY3_sq (u δ ε : R) (hu : 2 * u = 1) :
    (liftY3 (eulerSqrtPS u δ ε)) ^ 2 = 1 - c3 (2 * δ) * y3 ^ 2 + c3 ε * y3 ^ 4 := by
  have h := congrArg (PS.C_hom.comp (PS.map PS.C_hom)) (eulerSqrtPS_sq u δ ε hu)
  have hC : ∀ r : R, (PS.C_hom.comp (PS.map PS.C_hom)) (PS.C r) = c3 r := fun r => by
    change PS.C (PS.map PS.C_hom (PS.C r)) = c3 r; rw [PS.map_C]; rfl
  have hX : (PS.C_hom.comp (PS.map PS.C_hom)) (PS.X : PS R) = y3 := by
    change PS.C (PS.map PS.C_hom PS.X) = y3; rw [PS.map_X]; rfl
  simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, hX] at h
  exact h

lemma liftZ3_sq (u δ ε : R) (hu : 2 * u = 1) :
    (liftZ3 (eulerSqrtPS u δ ε)) ^ 2 = 1 - c3 (2 * δ) * z3 ^ 2 + c3 ε * z3 ^ 4 := by
  have h := congrArg (PS.C_hom.comp PS.C_hom) (eulerSqrtPS_sq u δ ε hu)
  have hC : ∀ r : R, (PS.C_hom.comp PS.C_hom) (PS.C r) = c3 r := fun r => rfl
  have hX : (PS.C_hom.comp PS.C_hom) (PS.X : PS R) = z3 := rfl
  simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, hX] at h
  exact h

private lemma poly_id_sF_sq {A : Type*} [CommRing A]
    (x y d e sx sy : A)
    (hsx : sx ^ 2 = 1 - 2 * d * x ^ 2 + e * x ^ 4)
    (hsy : sy ^ 2 = 1 - 2 * d * y ^ 2 + e * y ^ 4) :
    (sx * sy * (1 + e * x ^ 2 * y ^ 2) - 2 * d * x * y * (1 + e * x ^ 2 * y ^ 2) +
      2 * e * x * y * (x ^ 2 + y ^ 2)) ^ 2 =
    (1 - e * x ^ 2 * y ^ 2) ^ 4 -
      2 * d * (x * sy + y * sx) ^ 2 * (1 - e * x ^ 2 * y ^ 2) ^ 2 +
      e * (x * sy + y * sx) ^ 4 := by
  linear_combination
    (2 * d * e ^ 2 * x ^ 4 * y ^ 6 - 2 * d * e * x ^ 2 * y ^ 4 + 2 * d * y ^ 2 +
      e ^ 2 * sy ^ 2 * x ^ 4 * y ^ 4 - e ^ 2 * x ^ 4 * y ^ 4 - e * sx ^ 2 * y ^ 4 -
      4 * e * sx * sy * x * y ^ 3 - 4 * e * sy ^ 2 * x ^ 2 * y ^ 2 - e * y ^ 4 + sy ^ 2) * hsx +
    (6 * d * e * x ^ 4 * y ^ 2 + e ^ 3 * x ^ 8 * y ^ 4 - 4 * e ^ 2 * x ^ 6 * y ^ 2 -
      4 * e * sx * sy * x ^ 3 * y - e * sy ^ 2 * x ^ 4 - 4 * e * x ^ 2 * y ^ 2 + 1) * hsy

private lemma poly_id_assoc {A : Type*} [CommRing A]
    (x y z d e sx sy sz : A)
    (hsx : sx ^ 2 = 1 - 2 * d * x ^ 2 + e * x ^ 4)
    (hsy : sy ^ 2 = 1 - 2 * d * y ^ 2 + e * y ^ 4)
    (hsz : sz ^ 2 = 1 - 2 * d * z ^ 2 + e * z ^ 4) :
    ((x * sy + y * sx) * (1 - e * x ^ 2 * y ^ 2) * sz +
      z * (sx * sy * (1 + e * x ^ 2 * y ^ 2) - 2 * d * x * y * (1 + e * x ^ 2 * y ^ 2) +
        2 * e * x * y * (x ^ 2 + y ^ 2))) *
      ((1 - e * y ^ 2 * z ^ 2) ^ 2 - e * x ^ 2 * (y * sz + z * sy) ^ 2) =
    (x * (sy * sz * (1 + e * y ^ 2 * z ^ 2) - 2 * d * y * z * (1 + e * y ^ 2 * z ^ 2) +
        2 * e * y * z * (y ^ 2 + z ^ 2)) +
      (y * sz + z * sy) * (1 - e * y ^ 2 * z ^ 2) * sx) *
      ((1 - e * x ^ 2 * y ^ 2) ^ 2 - e * (x * sy + y * sx) ^ 2 * z ^ 2) := by
  linear_combination
    (-2 * d * e ^ 2 * x * y ^ 5 * z ^ 5 - 2 * d * e * x * y ^ 3 * z ^ 3 -
      2 * e ^ 2 * sy ^ 2 * x * y ^ 3 * z ^ 5 - e ^ 2 * sy * sz * x * y ^ 4 * z ^ 4 +
      2 * e ^ 2 * x * y ^ 5 * z ^ 3 + 2 * e ^ 2 * x * y ^ 3 * z ^ 5 +
      2 * e * sy ^ 2 * x * y * z ^ 3 + 3 * e * sy * sz * x * y ^ 2 * z ^ 2 +
      sx * (-e ^ 2 * sy * y ^ 4 * z ^ 5 - e ^ 2 * sz * y ^ 5 * z ^ 4 +
        e * sy * y ^ 2 * z ^ 3 + e * sz * y ^ 3 * z ^ 2)) * hsx +
    (2 * d * e ^ 2 * x ^ 5 * y ^ 3 * z ^ 3 + 2 * d * e ^ 2 * x ^ 3 * y ^ 3 * z ^ 5 -
      4 * d * e * x ^ 3 * y * z ^ 3 - 2 * e ^ 3 * x ^ 5 * y ^ 3 * z ^ 5 -
      e ^ 2 * sx * sz * x ^ 4 * y ^ 3 * z ^ 2 + e ^ 2 * sx * sz * x ^ 2 * y ^ 3 * z ^ 4 +
      2 * e ^ 2 * sz ^ 2 * x ^ 5 * y ^ 3 * z + 2 * e ^ 2 * x ^ 3 * y * z ^ 5 -
      2 * e ^ 2 * x * y ^ 3 * z ^ 5 - 2 * e * sz ^ 2 * x ^ 3 * y * z +
      2 * e * x * y * z ^ 3 +
      sy * (-e ^ 2 * sx * x ^ 4 * y ^ 2 * z ^ 3 - e ^ 2 * sx * x ^ 2 * y ^ 2 * z ^ 5 +
        e ^ 2 * sz * x ^ 5 * y ^ 2 * z ^ 2 + e ^ 2 * sz * x ^ 3 * y ^ 2 * z ^ 4)) * hsy +
    (-2 * d * e ^ 2 * x ^ 5 * y ^ 5 * z + 6 * d * e * x ^ 3 * y ^ 3 * z +
      2 * e ^ 3 * x ^ 5 * y ^ 7 * z + e ^ 2 * sx * sy * x ^ 4 * y ^ 4 * z -
      4 * e ^ 2 * x ^ 3 * y ^ 5 * z - 3 * e * sx * sy * x ^ 2 * y ^ 2 * z -
      2 * e * x ^ 3 * y * z +
      sz * (e ^ 2 * sx * x ^ 4 * y ^ 5 + e ^ 2 * sy * x ^ 5 * y ^ 4 -
        e * sx * x ^ 2 * y ^ 3 - e * sy * x ^ 3 * y ^ 2)) * hsz

lemma eulerFGL_assoc (u δ ε : R) (hu : 2 * u = 1) :
    fps3Comp (eulerFGL u δ ε) (fps3OfXY (eulerFGL u δ ε)) fps3Z =
      fps3Comp (eulerFGL u δ ε) fps3X (fps3OfYZ (eulerFGL u δ ε)) := by
  set F := eulerFGL u δ ε
  set s := eulerSqrtPS u δ ε
  have hF0 : F 0 0 = 0 := by simp [F, eulerFGL_unit_left]
  have hGxy0 : fps3OfXY F 0 0 0 = 0 := by simp [fps3OfXY, hF0]
  have hGyz0 : fps3OfYZ F 0 0 0 = 0 := by simp [fps3OfYZ, hF0]
  have hX0 : (fps3X : FPS3 R) 0 0 0 = 0 := by simp [fps3X]
  have hZ0 : (fps3Z : FPS3 R) 0 0 0 = 0 := by simp [fps3Z]
  set Gxy := toPS3 (fps3OfXY F)
  set Gyz := toPS3 (fps3OfYZ F)
  set sx := liftX3 s
  set sy := liftY3 s
  set sz := liftZ3 s
  set d := c3 δ
  set e := c3 ε
  have hc3_2d : c3 (2 * δ) = 2 * d := by
    simp only [c3, d, show (2 : R) * δ = δ + δ by ring, PS.C_add]; ring
  have hsx : sx ^ 2 = 1 - 2 * d * x3 ^ 2 + e * x3 ^ 4 := by
    rw [← hc3_2d]; exact liftX3_sq u δ ε hu
  have hsy : sy ^ 2 = 1 - 2 * d * y3 ^ 2 + e * y3 ^ 4 := by
    rw [← hc3_2d]; exact liftY3_sq u δ ε hu
  have hsz : sz ^ 2 = 1 - 2 * d * z3 ^ 2 + e * z3 ^ 4 := by
    rw [← hc3_2d]; exact liftZ3_sq u δ ε hu
  -- Identify s(Gxy)
  set sGxy := ps3Comp hGxy0 hZ0 (liftX2 s)
  have hsGxy_sq : sGxy ^ 2 = 1 - 2 * d * Gxy ^ 2 + e * Gxy ^ 4 := by
    have h0 := congrArg (PS.map PS.C_hom) (eulerSqrtPS_sq u δ ε hu)
    have hC2 : ∀ r : R, PS.map PS.C_hom (PS.C r) = c2 r := fun r => by rw [PS.map_C]; rfl
    simp only [map_pow, map_add, map_sub, map_mul, map_one, hC2, PS.map_X] at h0
    change (liftX2 s) ^ 2 = 1 - c2 (2 * δ) * x2 ^ 2 + c2 ε * x2 ^ 4 at h0
    have h1 := congrArg (ps3Comp hGxy0 hZ0) h0
    simp only [map_pow, map_add, map_sub, map_mul, map_one,
      ps3Comp_c2, ps3Comp_x2, hc3_2d] at h1
    exact h1
  set Dxy := 1 - e * x3 ^ 2 * y3 ^ 2
  set Nxy := x3 * sy + y3 * sx
  set Sxy := sx * sy * (1 + e * x3 ^ 2 * y3 ^ 2) - 2 * d * x3 * y3 * (1 + e * x3 ^ 2 * y3 ^ 2) +
    2 * e * x3 * y3 * (x3 ^ 2 + y3 ^ 2)
  have hGxy_eq : Dxy * Gxy = Nxy := eulerFGL_ofXY_mul_den u δ ε
  have hDxy2_sGxy : Dxy ^ 2 * sGxy = Sxy := by
    apply eq_of_sq_eq_PS3 (two_nzd_of_unit hu)
    · rw [PS.coeff_zero_mul, PS.coeff_zero_mul, PS.coeff_zero_mul]
      have hD0 : ((Dxy.coeff 0).coeff 0).coeff 0 = 1 := by
        have hx0 : (((x3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [x3]
        have hy0 : (((y3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [y3]
        simp only [Dxy, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow, PS.one_coeff,
          ↓reduceIte, hx0, hy0]
        ring
      have hs0 : ((sGxy.coeff 0).coeff 0).coeff 0 = 1 := by
        rw [ps3Comp_liftX2_coeff0]; exact eulerSqrt_0 u δ ε
      have hD20 : (((Dxy ^ 2).coeff 0).coeff 0).coeff 0 = 1 := by
        rw [sq, PS.coeff_zero_mul, PS.coeff_zero_mul, PS.coeff_zero_mul, hD0, one_mul]
      rw [hD20, hs0, one_mul]
    · have hsx0 : ((sx.coeff 0).coeff 0).coeff 0 = 1 := by
        simp [sx, liftX3, s, eulerSqrtPS, eulerSqrt_0, PS.C_hom]
      have hsy0 : ((sy.coeff 0).coeff 0).coeff 0 = 1 := by
        simp [sy, liftY3, s, eulerSqrtPS, eulerSqrt_0, PS.C_hom]
      have hx0 : (((x3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [x3]
      have hy0 : (((y3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [y3]
      simp only [Sxy, PS.add_coeff, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow,
        PS.one_coeff, ↓reduceIte, hsx0, hsy0, hx0, hy0]
      ring
    · calc (Dxy ^ 2 * sGxy) ^ 2
          = Dxy ^ 4 * sGxy ^ 2 := by ring
        _ = Dxy ^ 4 * (1 - 2 * d * Gxy ^ 2 + e * Gxy ^ 4) := by rw [hsGxy_sq]
        _ = Dxy ^ 4 - 2 * d * (Dxy * Gxy) ^ 2 * Dxy ^ 2 + e * (Dxy * Gxy) ^ 4 := by ring
        _ = Dxy ^ 4 - 2 * d * Nxy ^ 2 * Dxy ^ 2 + e * Nxy ^ 4 := by rw [hGxy_eq]
        _ = Sxy ^ 2 := (poly_id_sF_sq x3 y3 d e sx sy hsx hsy).symm
  -- Identify s(Gyz)
  set sGyz := ps3Comp hX0 hGyz0 (liftY2 s)
  have hsGyz_sq : sGyz ^ 2 = 1 - 2 * d * Gyz ^ 2 + e * Gyz ^ 4 := by
    have h0 := congrArg (PS.C_hom (R := PS R)) (eulerSqrtPS_sq u δ ε hu)
    simp only [map_pow, map_add, map_sub, map_mul, map_one] at h0
    change (liftY2 s) ^ 2 = 1 - c2 (2 * δ) * y2 ^ 2 + c2 ε * y2 ^ 4 at h0
    have h1 := congrArg (ps3Comp hX0 hGyz0) h0
    simp only [map_pow, map_add, map_sub, map_mul, map_one,
      ps3Comp_c2, ps3Comp_y2, hc3_2d] at h1
    exact h1
  set Dyz := 1 - e * y3 ^ 2 * z3 ^ 2
  set Nyz := y3 * sz + z3 * sy
  set Syz := sy * sz * (1 + e * y3 ^ 2 * z3 ^ 2) - 2 * d * y3 * z3 * (1 + e * y3 ^ 2 * z3 ^ 2) +
    2 * e * y3 * z3 * (y3 ^ 2 + z3 ^ 2)
  have hGyz_eq : Dyz * Gyz = Nyz := eulerFGL_ofYZ_mul_den u δ ε
  have hDyz2_sGyz : Dyz ^ 2 * sGyz = Syz := by
    apply eq_of_sq_eq_PS3 (two_nzd_of_unit hu)
    · rw [PS.coeff_zero_mul, PS.coeff_zero_mul, PS.coeff_zero_mul]
      have hD0 : ((Dyz.coeff 0).coeff 0).coeff 0 = 1 := by
        have hy0 : (((y3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [y3]
        have hz0 : (((z3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [z3]
        simp only [Dyz, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow, PS.one_coeff,
          ↓reduceIte, hy0, hz0]
        ring
      have hs0 : ((sGyz.coeff 0).coeff 0).coeff 0 = 1 := by
        rw [ps3Comp_liftY2_coeff0]; exact eulerSqrt_0 u δ ε
      have hD20 : (((Dyz ^ 2).coeff 0).coeff 0).coeff 0 = 1 := by
        rw [sq, PS.coeff_zero_mul, PS.coeff_zero_mul, PS.coeff_zero_mul, hD0, one_mul]
      rw [hD20, hs0, one_mul]
    · have hsy0 : ((sy.coeff 0).coeff 0).coeff 0 = 1 := by
        simp [sy, liftY3, s, eulerSqrtPS, eulerSqrt_0, PS.C_hom]
      have hsz0 : ((sz.coeff 0).coeff 0).coeff 0 = 1 := by
        simp [sz, liftZ3, s, eulerSqrtPS, eulerSqrt_0]
      have hy0 : (((y3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [y3]
      have hz0 : (((z3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [z3]
      simp only [Syz, PS.add_coeff, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow,
        PS.one_coeff, ↓reduceIte, hsy0, hsz0, hy0, hz0]
      ring
    · calc (Dyz ^ 2 * sGyz) ^ 2
          = Dyz ^ 4 * sGyz ^ 2 := by ring
        _ = Dyz ^ 4 * (1 - 2 * d * Gyz ^ 2 + e * Gyz ^ 4) := by rw [hsGyz_sq]
        _ = Dyz ^ 4 - 2 * d * (Dyz * Gyz) ^ 2 * Dyz ^ 2 + e * (Dyz * Gyz) ^ 4 := by ring
        _ = Dyz ^ 4 - 2 * d * Nyz ^ 2 * Dyz ^ 2 + e * Nyz ^ 4 := by rw [hGyz_eq]
        _ = Syz ^ 2 := (poly_id_sF_sq y3 z3 d e sy sz hsy hsz).symm
  -- Apply ps3Comp to eulerFGL_mul_den for LHS and RHS
  set LHS := ps3Comp hGxy0 hZ0 (toPS2 F)
  set RHS := ps3Comp hX0 hGyz0 (toPS2 F)
  have hLHS_rel : (1 - e * Gxy ^ 2 * z3 ^ 2) * LHS = Gxy * sz + z3 * sGxy := by
    have h := congrArg (ps3Comp hGxy0 hZ0) (eulerFGL_mul_den u δ ε)
    simp only [map_mul, map_sub, map_add, map_one, map_pow, ps3Comp_c2, ps3Comp_x2, ps3Comp_y2,
      toPS3_fps3Z, ps3Comp_liftY2_fps3Z] at h
    exact h
  have hRHS_rel : (1 - e * x3 ^ 2 * Gyz ^ 2) * RHS = x3 * sGyz + Gyz * sx := by
    have h := congrArg (ps3Comp hX0 hGyz0) (eulerFGL_mul_den u δ ε)
    simp only [map_mul, map_sub, map_add, map_one, map_pow, ps3Comp_c2, ps3Comp_x2, ps3Comp_y2,
      toPS3_fps3X, ps3Comp_liftX2_fps3X] at h
    exact h
  set L_den := Dxy ^ 2 - e * Nxy ^ 2 * z3 ^ 2
  set L_num := Nxy * Dxy * sz + z3 * Sxy
  set R_den := Dyz ^ 2 - e * x3 ^ 2 * Nyz ^ 2
  set R_num := x3 * Syz + Nyz * Dyz * sx
  have hL : L_den * LHS = L_num := by
    calc L_den * LHS
        = (Dxy ^ 2 - e * (Dxy * Gxy) ^ 2 * z3 ^ 2) * LHS := by rw [hGxy_eq]
      _ = Dxy ^ 2 * ((1 - e * Gxy ^ 2 * z3 ^ 2) * LHS) := by ring
      _ = Dxy ^ 2 * (Gxy * sz + z3 * sGxy) := by rw [hLHS_rel]
      _ = (Dxy * Gxy) * Dxy * sz + z3 * (Dxy ^ 2 * sGxy) := by ring
      _ = L_num := by rw [hGxy_eq, hDxy2_sGxy]
  have hR : R_den * RHS = R_num := by
    calc R_den * RHS
        = (Dyz ^ 2 - e * x3 ^ 2 * (Dyz * Gyz) ^ 2) * RHS := by rw [hGyz_eq]
      _ = Dyz ^ 2 * ((1 - e * x3 ^ 2 * Gyz ^ 2) * RHS) := by ring
      _ = Dyz ^ 2 * (x3 * sGyz + Gyz * sx) := by rw [hRHS_rel]
      _ = x3 * (Dyz ^ 2 * sGyz) + (Dyz * Gyz) * Dyz * sx := by ring
      _ = R_num := by rw [hGyz_eq, hDyz2_sGyz]
  have hdiff : (L_den * R_den) * (LHS - RHS) = 0 := by
    calc (L_den * R_den) * (LHS - RHS)
        = R_den * (L_den * LHS) - L_den * (R_den * RHS) := by ring
      _ = R_den * L_num - L_den * R_num := by rw [hL, hR]
      _ = 0 := by
        have hpoly := poly_id_assoc x3 y3 z3 d e sx sy sz hsx hsy hsz
        linear_combination hpoly
  have hden0 : (((L_den * R_den).coeff 0).coeff 0).coeff 0 = 1 := by
    have hx0 : (((x3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [x3]
    have hy0 : (((y3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [y3]
    have hz0 : (((z3 : PS3 R).coeff 0).coeff 0).coeff 0 = 0 := by simp [z3]
    simp only [L_den, R_den, Dxy, Dyz, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow,
      PS.one_coeff, ↓reduceIte, hx0, hy0, hz0]
    ring
  have hsub0 : LHS - RHS = 0 := nzd_PS3_of_c000_one hden0 hdiff
  exact toPS3_injective (sub_eq_zero.mp hsub0)

-- Part 1: VanishesOnCP3Bundles for eulerFGL
private lemma poly_id_cp3 {A : Type*} [CommRing A]
    (t1 t2 t3 t4 d e s1 s2 s3 s4 : A)
    (hs1 : s1 ^ 2 = 1 - 2 * d * t1 ^ 2 + e * t1 ^ 4)
    (hs2 : s2 ^ 2 = 1 - 2 * d * t2 ^ 2 + e * t2 ^ 4)
    (hs3 : s3 ^ 2 = 1 - 2 * d * t3 ^ 2 + e * t3 ^ 4)
    (hs4 : s4 ^ 2 = 1 - 2 * d * t4 ^ 2 + e * t4 ^ 4) :
    (t3 * s2 - t2 * s3) * (t4 * s2 - t2 * s4) * (t4 * s3 - t3 * s4) *
        (1 - e * t1 ^ 2 * t2 ^ 2) * (1 - e * t1 ^ 2 * t3 ^ 2) * (1 - e * t1 ^ 2 * t4 ^ 2) -
    (t3 * s1 - t1 * s3) * (t4 * s1 - t1 * s4) * (t4 * s3 - t3 * s4) *
        (1 - e * t1 ^ 2 * t2 ^ 2) * (1 - e * t2 ^ 2 * t3 ^ 2) * (1 - e * t2 ^ 2 * t4 ^ 2) +
    (t2 * s1 - t1 * s2) * (t4 * s1 - t1 * s4) * (t4 * s2 - t2 * s4) *
        (1 - e * t1 ^ 2 * t3 ^ 2) * (1 - e * t2 ^ 2 * t3 ^ 2) * (1 - e * t3 ^ 2 * t4 ^ 2) -
    (t2 * s1 - t1 * s2) * (t3 * s1 - t1 * s3) * (t3 * s2 - t2 * s3) *
        (1 - e * t1 ^ 2 * t4 ^ 2) * (1 - e * t2 ^ 2 * t4 ^ 2) * (1 - e * t3 ^ 2 * t4 ^ 2) = 0 := by
  linear_combination
    (-(e * t1 * t2 * t3 * t4 - 1) * (e * t1 * t2 * t3 * t4 + 1) *
      (e * s2 * t2 * t3 ^ 4 * t4 ^ 2 - e * s2 * t2 * t3 ^ 2 * t4 ^ 4 -
        e * s3 * t2 ^ 4 * t3 * t4 ^ 2 + e * s3 * t2 ^ 2 * t3 * t4 ^ 4 +
        e * s4 * t2 ^ 4 * t3 ^ 2 * t4 - e * s4 * t2 ^ 2 * t3 ^ 4 * t4 -
        s2 * t2 * t3 ^ 2 + s2 * t2 * t4 ^ 2 + s3 * t2 ^ 2 * t3 - s3 * t3 * t4 ^ 2 -
        s4 * t2 ^ 2 * t4 + s4 * t3 ^ 2 * t4)) * hs1 +
    ((e * t1 * t2 * t3 * t4 - 1) * (e * t1 * t2 * t3 * t4 + 1) *
      (e * s1 * t1 * t3 ^ 4 * t4 ^ 2 - e * s1 * t1 * t3 ^ 2 * t4 ^ 4 -
        e * s3 * t1 ^ 4 * t3 * t4 ^ 2 + e * s3 * t1 ^ 2 * t3 * t4 ^ 4 +
        e * s4 * t1 ^ 4 * t3 ^ 2 * t4 - e * s4 * t1 ^ 2 * t3 ^ 4 * t4 -
        s1 * t1 * t3 ^ 2 + s1 * t1 * t4 ^ 2 + s3 * t1 ^ 2 * t3 - s3 * t3 * t4 ^ 2 -
        s4 * t1 ^ 2 * t4 + s4 * t3 ^ 2 * t4)) * hs2 +
    (-(e * t1 * t2 * t3 * t4 - 1) * (e * t1 * t2 * t3 * t4 + 1) *
      (e * s1 * t1 * t2 ^ 4 * t4 ^ 2 - e * s1 * t1 * t2 ^ 2 * t4 ^ 4 -
        e * s2 * t1 ^ 4 * t2 * t4 ^ 2 + e * s2 * t1 ^ 2 * t2 * t4 ^ 4 +
        e * s4 * t1 ^ 4 * t2 ^ 2 * t4 - e * s4 * t1 ^ 2 * t2 ^ 4 * t4 -
        s1 * t1 * t2 ^ 2 + s1 * t1 * t4 ^ 2 + s2 * t1 ^ 2 * t2 - s2 * t2 * t4 ^ 2 -
        s4 * t1 ^ 2 * t4 + s4 * t2 ^ 2 * t4)) * hs3 +
    ((e * t1 * t2 * t3 * t4 - 1) * (e * t1 * t2 * t3 * t4 + 1) *
      (e * s1 * t1 * t2 ^ 4 * t3 ^ 2 - e * s1 * t1 * t2 ^ 2 * t3 ^ 4 -
        e * s2 * t1 ^ 4 * t2 * t3 ^ 2 + e * s2 * t1 ^ 2 * t2 * t3 ^ 4 +
        e * s3 * t1 ^ 4 * t2 ^ 2 * t3 - e * s3 * t1 ^ 2 * t2 ^ 4 * t3 -
        s1 * t1 * t2 ^ 2 + s1 * t1 * t3 ^ 2 + s2 * t1 ^ 2 * t2 - s2 * t2 * t3 ^ 2 -
        s3 * t1 ^ 2 * t3 + s3 * t2 ^ 2 * t3)) * hs4

-- Helper: (1 - e * x^2 * y^2) * F(y, -x) = y * s(x) - x * s(y) in PS2 R
def diff2 (F : FPS2 R) : PS2 R :=
  toPS2 (fun a b => (-1 : R) ^ a * F b a)

lemma eulerFGL_diff2_mul_den (u δ ε : R) :
    (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * diff2 (eulerFGL u δ ε) =
      y2 * liftX2 (eulerSqrtPS u δ ε) - x2 * liftY2 (eulerSqrtPS u δ ε) := by
  have hswap : toPS2 (fun a b => eulerFGL u δ ε b a) = toPS2 (eulerFGL u δ ε) := by
    apply PS.ext; intro a; apply PS.ext; intro b
    exact eulerFGL_comm u δ ε b a
  have hneg := congrArg PS.negX (eulerFGL_mul_den u δ ε)
  have hneg_F : PS.negX (toPS2 (eulerFGL u δ ε)) = diff2 (eulerFGL u δ ε) := by
    apply PS.ext; intro a; apply PS.ext; intro b
    simp only [PS.negX_coeff, toPS2_coeff, diff2]
    have hpow : ((-1 : PS R) ^ a * (toPS2 (eulerFGL u δ ε)).coeff a).coeff b =
        (-1 : R) ^ a * eulerFGL u δ ε a b := by
      rw [PS.neg_one_pow_eq_C, PS.C_mul_coeff]; rfl
    rw [hpow, eulerFGL_comm]
  have hneg_den : PS.negX (1 - c2 ε * x2 ^ 2 * y2 ^ 2) = 1 - c2 ε * x2 ^ 2 * y2 ^ 2 := by
    have h1 : PS.negX (1 : PS2 R) = 1 := by rw [← PS.C_one, PS.negX_C, PS.C_one]
    have h2 : PS.negX (c2 ε) = c2 ε := PS.negX_C _
    have h3 : PS.negX (x2 : PS2 R) = -x2 := PS.negX_X
    have h4 : PS.negX (y2 : PS2 R) = y2 := PS.negX_C _
    simp only [PS.negX_sub, PS.negX_mul, sq, h1, h2, h3, h4]
    ring
  have hneg_lx : PS.negX (liftX2 (eulerSqrtPS u δ ε)) = liftX2 (eulerSqrtPS u δ ε) := by
    apply PS.ext; intro a; apply PS.ext; intro b
    have hpow : ((-1 : PS R) ^ a * (liftX2 (eulerSqrtPS u δ ε)).coeff a).coeff b =
        (-1 : R) ^ a * ((liftX2 (eulerSqrtPS u δ ε)).coeff a).coeff b := by
      rw [PS.neg_one_pow_eq_C, PS.C_mul_coeff]
    rw [PS.negX_coeff, hpow, liftX2_coeff]
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte]
      exact congrArg (fun P => P.coeff a) (eulerSqrtPS_negX u δ ε)
    · simp [hb]
  have hneg_ly : PS.negX (liftY2 (eulerSqrtPS u δ ε)) = liftY2 (eulerSqrtPS u δ ε) :=
    PS.negX_C _
  have hneg_x2 : PS.negX (x2 : PS2 R) = -x2 := PS.negX_X
  have hneg_y2 : PS.negX (y2 : PS2 R) = y2 := PS.negX_C _
  rw [PS.negX_mul, hneg_den, hneg_F, PS.negX_add, PS.negX_mul, PS.negX_mul,
    hneg_x2, hneg_y2, hneg_lx, hneg_ly] at hneg
  calc (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * diff2 (eulerFGL u δ ε)
      = -x2 * liftY2 (eulerSqrtPS u δ ε) + y2 * liftX2 (eulerSqrtPS u δ ε) := hneg
    _ = y2 * liftX2 (eulerSqrtPS u δ ε) - x2 * liftY2 (eulerSqrtPS u δ ε) := by ring

-- Embed PS2 into PS4 along any pair of variables (i < j)
def emb12 : PS2 R →+* PS4 R := PS.map (PS.map (PS.C_hom.comp PS.C_hom))
def emb13 : PS2 R →+* PS4 R := PS.map (PS.C_hom.comp (PS.map PS.C_hom))
def emb14 : PS2 R →+* PS4 R := PS.map (PS.C_hom.comp PS.C_hom)
def emb23 : PS2 R →+* PS4 R := PS.C_hom.comp (PS.map (PS.map PS.C_hom))
def emb24 : PS2 R →+* PS4 R := PS.C_hom.comp (PS.map PS.C_hom)
def emb34 : PS2 R →+* PS4 R := PS.C_hom.comp PS.C_hom

lemma emb12_diff2 (F : FPS2 R) : emb12 (diff2 F) = toPS4 (fps4Diff12 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb12, diff2, PS.map_coeff, toPS2_coeff, toPS4_coeff, fps4Diff12,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp [hc, hd]

lemma emb13_diff2 (F : FPS2 R) : emb13 (diff2 F) = toPS4 (fps4Diff13 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb13, diff2, PS.map_coeff, toPS4_coeff, fps4Diff13,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases hb : b = 0 <;> by_cases hd : d = 0 <;> simp [hb, hd]

lemma emb14_diff2 (F : FPS2 R) : emb14 (diff2 F) = toPS4 (fps4Diff14 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb14, diff2, PS.map_coeff, toPS4_coeff, fps4Diff14,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc]

lemma emb23_diff2 (F : FPS2 R) : emb23 (diff2 F) = toPS4 (fps4Diff23 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb23, diff2, toPS4_coeff, fps4Diff23,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases ha : a = 0 <;> by_cases hd : d = 0 <;> simp [ha, hd]

lemma emb24_diff2 (F : FPS2 R) : emb24 (diff2 F) = toPS4 (fps4Diff24 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb24, diff2, toPS4_coeff, fps4Diff24,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc]

lemma emb34_diff2 (F : FPS2 R) : emb34 (diff2 F) = toPS4 (fps4Diff34 F) := by
  apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  simp only [emb34, diff2, toPS4_coeff, fps4Diff34,
    RingHom.coe_comp, Function.comp_apply, PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, PS.C_coeff]
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

set_option maxHeartbeats 400000 in
lemma eulerFGL_vanishesOnCP3Bundles (u δ ε : R) (hu : 2 * u = 1) :
    VanishesOnCP3Bundles (eulerFGL u δ ε) := by
  set F := eulerFGL u δ ε
  set s := eulerSqrtPS u δ ε
  set s1 := liftT1 s
  set s2 := liftT2 s
  set s3 := liftT3 s
  set s4 := liftT4 s
  set d := c4 δ
  set e := c4 ε
  have hc4_2d : c4 (2 * δ) = 2 * d := by
    simp only [c4, d, show (2 : R) * δ = δ + δ by ring, PS.C_add]; ring
  have hs1 : s1 ^ 2 = 1 - 2 * d * t1 ^ 2 + e * t1 ^ 4 := by
    have h := congrArg (PS.map (PS.C_hom.comp (PS.C_hom.comp PS.C_hom))) (eulerSqrtPS_sq u δ ε hu)
    have hC : ∀ r : R, PS.map (PS.C_hom.comp (PS.C_hom.comp PS.C_hom)) (PS.C r) = c4 r :=
      fun r => by rw [PS.map_C]; rfl
    simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, PS.map_X, hc4_2d] at h
    exact h
  have hs2 : s2 ^ 2 = 1 - 2 * d * t2 ^ 2 + e * t2 ^ 4 := by
    have h := congrArg (PS.C_hom.comp (PS.map (PS.C_hom.comp PS.C_hom))) (eulerSqrtPS_sq u δ ε hu)
    have hC : ∀ r : R, (PS.C_hom.comp (PS.map (PS.C_hom.comp PS.C_hom))) (PS.C r) = c4 r :=
      fun r => by change PS.C (PS.map (PS.C_hom.comp PS.C_hom) (PS.C r)) = c4 r; rw [PS.map_C]; rfl
    have hX : (PS.C_hom.comp (PS.map (PS.C_hom.comp PS.C_hom))) (PS.X : PS R) = t2 := by
      change PS.C (PS.map (PS.C_hom.comp PS.C_hom) PS.X) = t2; rw [PS.map_X]; rfl
    simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, hX, hc4_2d] at h
    exact h
  have hs3 : s3 ^ 2 = 1 - 2 * d * t3 ^ 2 + e * t3 ^ 4 := by
    have h := congrArg (PS.C_hom.comp (PS.C_hom.comp (PS.map PS.C_hom))) (eulerSqrtPS_sq u δ ε hu)
    have hC : ∀ r : R, (PS.C_hom.comp (PS.C_hom.comp (PS.map PS.C_hom))) (PS.C r) = c4 r :=
      fun r => by change PS.C (PS.C (PS.map PS.C_hom (PS.C r))) = c4 r; rw [PS.map_C]; rfl
    have hX : (PS.C_hom.comp (PS.C_hom.comp (PS.map PS.C_hom))) (PS.X : PS R) = t3 := by
      change PS.C (PS.C (PS.map PS.C_hom PS.X)) = t3; rw [PS.map_X]; rfl
    simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, hX, hc4_2d] at h
    exact h
  have hs4 : s4 ^ 2 = 1 - 2 * d * t4 ^ 2 + e * t4 ^ 4 := by
    have h := congrArg (PS.C_hom.comp (PS.C_hom.comp PS.C_hom)) (eulerSqrtPS_sq u δ ε hu)
    have hC : ∀ r : R, (PS.C_hom.comp (PS.C_hom.comp PS.C_hom)) (PS.C r) = c4 r := fun r => rfl
    have hX : (PS.C_hom.comp (PS.C_hom.comp PS.C_hom)) (PS.X : PS R) = t4 := rfl
    simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, hX, hc4_2d] at h
    exact h
  set d12 := toPS4 (fps4Diff12 F)
  set d13 := toPS4 (fps4Diff13 F)
  set d14 := toPS4 (fps4Diff14 F)
  set d23 := toPS4 (fps4Diff23 F)
  set d24 := toPS4 (fps4Diff24 F)
  set d34 := toPS4 (fps4Diff34 F)
  have hdiff2 : (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * diff2 F = y2 * liftX2 s - x2 * liftY2 s :=
    eulerFGL_diff2_mul_den u δ ε
  have h12 : (1 - e * t1 ^ 2 * t2 ^ 2) * d12 = t2 * s1 - t1 * s2 := by
    have h := congrArg emb12 hdiff2
    have hC : emb12 (c2 ε) = e := by rw [emb12, c2, PS.map_C, PS.map_C]; rfl
    have hx : emb12 (x2 : PS2 R) = t1 := by rw [emb12, x2, t1, PS.map_X]
    have hy : emb12 (y2 : PS2 R) = t2 := by rw [emb12, y2, t2, PS.map_C, PS.map_X]
    have hlx : emb12 (liftX2 s) = s1 := by
      apply PS.ext; intro a
      change PS.map (PS.C_hom.comp PS.C_hom) (PS.C (s.coeff a)) = PS.C (PS.C (PS.C (s.coeff a)))
      rw [PS.map_C]; rfl
    have hly : emb12 (liftY2 s) = s2 := by rw [emb12, liftY2, PS.map_C]; rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb12_diff2] at h
    exact h
  have h13 : (1 - e * t1 ^ 2 * t3 ^ 2) * d13 = t3 * s1 - t1 * s3 := by
    have h := congrArg emb13 hdiff2
    have hC : emb13 (c2 ε) = e := by
      rw [emb13, c2, PS.map_C]
      change PS.C (PS.C (PS.map PS.C_hom (PS.C ε))) = e
      rw [PS.map_C]; rfl
    have hx : emb13 (x2 : PS2 R) = t1 := by rw [emb13, x2, t1, PS.map_X]
    have hy : emb13 (y2 : PS2 R) = t3 := by
      rw [emb13, y2, PS.map_C]
      change PS.C (PS.C (PS.map PS.C_hom PS.X)) = t3
      rw [PS.map_X]; rfl
    have hlx : emb13 (liftX2 s) = s1 := by
      apply PS.ext; intro a
      change PS.C (PS.map PS.C_hom (PS.C (s.coeff a))) = PS.C (PS.C (PS.C (s.coeff a)))
      rw [PS.map_C]; rfl
    have hly : emb13 (liftY2 s) = s3 := by rw [emb13, liftY2, PS.map_C]; rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb13_diff2] at h
    exact h
  have h14 : (1 - e * t1 ^ 2 * t4 ^ 2) * d14 = t4 * s1 - t1 * s4 := by
    have h := congrArg emb14 hdiff2
    have hC : emb14 (c2 ε) = e := by rw [emb14, c2, PS.map_C]; rfl
    have hx : emb14 (x2 : PS2 R) = t1 := by rw [emb14, x2, t1, PS.map_X]
    have hy : emb14 (y2 : PS2 R) = t4 := by rw [emb14, y2, PS.map_C]; rfl
    have hlx : emb14 (liftX2 s) = s1 := by apply PS.ext; intro a; rfl
    have hly : emb14 (liftY2 s) = s4 := by rw [emb14, liftY2, PS.map_C]; rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb14_diff2] at h
    exact h
  have h23 : (1 - e * t2 ^ 2 * t3 ^ 2) * d23 = t3 * s2 - t2 * s3 := by
    have h := congrArg emb23 hdiff2
    have hC : emb23 (c2 ε) = e := by
      change PS.C (PS.map (PS.map PS.C_hom) (PS.C (PS.C ε))) = e
      rw [PS.map_C, PS.map_C]; rfl
    have hx : emb23 (x2 : PS2 R) = t2 := by
      change PS.C (PS.map (PS.map PS.C_hom) PS.X) = t2
      rw [PS.map_X]; rfl
    have hy : emb23 (y2 : PS2 R) = t3 := by
      change PS.C (PS.map (PS.map PS.C_hom) (PS.C PS.X)) = t3
      rw [PS.map_C, PS.map_X]; rfl
    have hlx : emb23 (liftX2 s) = s2 := by
      change PS.C (PS.map (PS.map PS.C_hom) (PS.map PS.C_hom s)) =
        PS.C (PS.map (PS.C_hom.comp PS.C_hom) s)
      congr 1; apply PS.ext; intro a
      change PS.map PS.C_hom (PS.C (s.coeff a)) = PS.C (PS.C (s.coeff a))
      rw [PS.map_C]; rfl
    have hly : emb23 (liftY2 s) = s3 := by
      change PS.C (PS.map (PS.map PS.C_hom) (PS.C s)) = s3
      rw [PS.map_C]; rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb23_diff2] at h
    exact h
  have h24 : (1 - e * t2 ^ 2 * t4 ^ 2) * d24 = t4 * s2 - t2 * s4 := by
    have h := congrArg emb24 hdiff2
    have hC : emb24 (c2 ε) = e := by
      change PS.C (PS.map PS.C_hom (PS.C (PS.C ε))) = e
      rw [PS.map_C]; rfl
    have hx : emb24 (x2 : PS2 R) = t2 := by
      change PS.C (PS.map PS.C_hom PS.X) = t2
      rw [PS.map_X]; rfl
    have hy : emb24 (y2 : PS2 R) = t4 := by
      change PS.C (PS.map PS.C_hom (PS.C PS.X)) = t4
      rw [PS.map_C]; rfl
    have hlx : emb24 (liftX2 s) = s2 := rfl
    have hly : emb24 (liftY2 s) = s4 := by
      change PS.C (PS.map PS.C_hom (PS.C s)) = s4
      rw [PS.map_C]; rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb24_diff2] at h
    exact h
  have h34 : (1 - e * t3 ^ 2 * t4 ^ 2) * d34 = t4 * s3 - t3 * s4 := by
    have h := congrArg emb34 hdiff2
    have hC : emb34 (c2 ε) = e := rfl
    have hx : emb34 (x2 : PS2 R) = t3 := rfl
    have hy : emb34 (y2 : PS2 R) = t4 := rfl
    have hlx : emb34 (liftX2 s) = s3 := rfl
    have hly : emb34 (liftY2 s) = s4 := rfl
    simp only [map_mul, map_sub, map_one, map_pow, hC, hx, hy, hlx, hly, emb34_diff2] at h
    exact h
  set D := (1 - e * t1 ^ 2 * t2 ^ 2) * (1 - e * t1 ^ 2 * t3 ^ 2) * (1 - e * t1 ^ 2 * t4 ^ 2) *
    (1 - e * t2 ^ 2 * t3 ^ 2) * (1 - e * t2 ^ 2 * t4 ^ 2) * (1 - e * t3 ^ 2 * t4 ^ 2)
  set expr := d23 * d24 * d34 - d13 * d14 * d34 + d12 * d14 * d24 - d12 * d13 * d23
  have hDexpr : D * expr = 0 := by
    calc D * expr
        = ((1 - e * t2 ^ 2 * t3 ^ 2) * d23) * ((1 - e * t2 ^ 2 * t4 ^ 2) * d24) *
            ((1 - e * t3 ^ 2 * t4 ^ 2) * d34) *
            (1 - e * t1 ^ 2 * t2 ^ 2) * (1 - e * t1 ^ 2 * t3 ^ 2) * (1 - e * t1 ^ 2 * t4 ^ 2) -
          ((1 - e * t1 ^ 2 * t3 ^ 2) * d13) * ((1 - e * t1 ^ 2 * t4 ^ 2) * d14) *
            ((1 - e * t3 ^ 2 * t4 ^ 2) * d34) *
            (1 - e * t1 ^ 2 * t2 ^ 2) * (1 - e * t2 ^ 2 * t3 ^ 2) * (1 - e * t2 ^ 2 * t4 ^ 2) +
          ((1 - e * t1 ^ 2 * t2 ^ 2) * d12) * ((1 - e * t1 ^ 2 * t4 ^ 2) * d14) *
            ((1 - e * t2 ^ 2 * t4 ^ 2) * d24) *
            (1 - e * t1 ^ 2 * t3 ^ 2) * (1 - e * t2 ^ 2 * t3 ^ 2) * (1 - e * t3 ^ 2 * t4 ^ 2) -
          ((1 - e * t1 ^ 2 * t2 ^ 2) * d12) * ((1 - e * t1 ^ 2 * t3 ^ 2) * d13) *
            ((1 - e * t2 ^ 2 * t3 ^ 2) * d23) *
            (1 - e * t1 ^ 2 * t4 ^ 2) * (1 - e * t2 ^ 2 * t4 ^ 2) * (1 - e * t3 ^ 2 * t4 ^ 2) := by
          ring
      _ = 0 := by
          rw [h12, h13, h14, h23, h24, h34]
          exact poly_id_cp3 t1 t2 t3 t4 d e s1 s2 s3 s4 hs1 hs2 hs3 hs4
  have hD0 : ((((D.coeff 0).coeff 0).coeff 0).coeff 0) = 1 := by
    have ht1 : ((((t1 : PS4 R).coeff 0).coeff 0).coeff 0).coeff 0 = 0 := by simp [t1]
    have ht2 : ((((t2 : PS4 R).coeff 0).coeff 0).coeff 0).coeff 0 = 0 := by simp [t2]
    have ht3 : ((((t3 : PS4 R).coeff 0).coeff 0).coeff 0).coeff 0 = 0 := by simp [t3]
    have ht4 : ((((t4 : PS4 R).coeff 0).coeff 0).coeff 0).coeff 0 = 0 := by simp [t4]
    simp only [D, PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow, PS.one_coeff, ↓reduceIte,
      ht1, ht2, ht3, ht4]
    ring
  have hexpr0 : expr = 0 := nzd_PS4_of_c0000_one hD0 hDexpr
  apply toPS4_injective
  simpa only [VanishesOnCP3Bundles, toPS4_sub, toPS4_add, toPS4_mul, toPS4_zero] using hexpr0

end EulerAssocAndCP3

section Converse

variable {R : Type*} [CommRing R]

-- Extract t1 = 0 from PS4 R ->+* PS3 R
def evalT1Zero : PS4 R →+* PS3 R where
  toFun P := P.coeff 0
  map_one' := rfl
  map_mul' f g := PS.coeff_zero_mul f g
  map_zero' := rfl
  map_add' _ _ := rfl

lemma evalT1Zero_diff12 {F : FPS2 R} (hF : IsFormalGroupLaw F) :
    evalT1Zero (toPS4 (fps4Diff12 F)) = x3 := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff12 F 0 b c d = (((x3 : PS3 R).coeff b).coeff c).coeff d
  by_cases hb : b = 1 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;>
    simp [fps4Diff12, x3, hb, hc, hd, hF.unit_left]

lemma evalT1Zero_diff13 {F : FPS2 R} (hF : IsFormalGroupLaw F) :
    evalT1Zero (toPS4 (fps4Diff13 F)) = y3 := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff13 F 0 b c d = (((y3 : PS3 R).coeff b).coeff c).coeff d
  by_cases hb : b = 0 <;> by_cases hc : c = 1 <;> by_cases hd : d = 0 <;>
    simp [fps4Diff13, y3, hb, hc, hd, hF.unit_left]

lemma evalT1Zero_diff14 {F : FPS2 R} (hF : IsFormalGroupLaw F) :
    evalT1Zero (toPS4 (fps4Diff14 F)) = z3 := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff14 F 0 b c d = (((z3 : PS3 R).coeff b).coeff c).coeff d
  by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 1 <;>
    simp [fps4Diff14, z3, hb, hc, hd, hF.unit_left]

def d3XY (F : FPS2 R) : PS3 R := PS.map (PS.map PS.C_hom) (diff2 F)
def d3XZ (F : FPS2 R) : PS3 R := PS.map PS.C_hom (diff2 F)
def d3YZ (F : FPS2 R) : PS3 R := PS.C (diff2 F)

lemma evalT1Zero_diff23 (F : FPS2 R) :
    evalT1Zero (toPS4 (fps4Diff23 F)) = d3XY F := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff23 F 0 b c d = (((d3XY F).coeff b).coeff c).coeff d
  by_cases hd : d = 0 <;> simp [fps4Diff23, d3XY, diff2, PS.C_hom, hd]

lemma evalT1Zero_diff24 (F : FPS2 R) :
    evalT1Zero (toPS4 (fps4Diff24 F)) = d3XZ F := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff24 F 0 b c d = (((d3XZ F).coeff b).coeff c).coeff d
  by_cases hc : c = 0 <;> simp [fps4Diff24, d3XZ, diff2, PS.C_hom, hc]

lemma evalT1Zero_diff34 (F : FPS2 R) :
    evalT1Zero (toPS4 (fps4Diff34 F)) = d3YZ F := by
  apply PS.ext; intro b; apply PS.ext; intro c; apply PS.ext; intro d
  change fps4Diff34 F 0 b c d = (((d3YZ F).coeff b).coeff c).coeff d
  by_cases hb : b = 0 <;> simp [fps4Diff34, d3YZ, diff2, hb]

lemma cp3_t1_zero {F : FPS2 R} (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    d3XY F * d3XZ F * d3YZ F - y3 * z3 * d3YZ F + x3 * z3 * d3XZ F - x3 * y3 * d3XY F = 0 := by
  have h4 : toPS4 (fps4Diff23 F) * toPS4 (fps4Diff24 F) * toPS4 (fps4Diff34 F) -
      toPS4 (fps4Diff13 F) * toPS4 (fps4Diff14 F) * toPS4 (fps4Diff34 F) +
      toPS4 (fps4Diff12 F) * toPS4 (fps4Diff14 F) * toPS4 (fps4Diff24 F) -
      toPS4 (fps4Diff12 F) * toPS4 (fps4Diff13 F) * toPS4 (fps4Diff23 F) = 0 := by
    have h := congrArg toPS4 hCP3
    simpa only [toPS4_sub, toPS4_add, toPS4_mul, toPS4_zero] using h
  have h3 := congrArg evalT1Zero h4
  simpa only [map_sub, map_add, map_mul, map_zero,
    evalT1Zero_diff12 hF, evalT1Zero_diff13 hF, evalT1Zero_diff14 hF,
    evalT1Zero_diff23, evalT1Zero_diff24, evalT1Zero_diff34] using h3

-- Extract coefficient of z^k from PS3 R as an element of PS2 R
def coeffZ (P : PS3 R) (k : Nat) : PS2 R :=
  ⟨fun a => ⟨fun b => ((P.coeff a).coeff b).coeff k⟩⟩

lemma coeffZ_zero_mul (P Q : PS3 R) : coeffZ (P * Q) 0 = coeffZ P 0 * coeffZ Q 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, PS.mul_coeff_sum, PS.sum_coeff, zero_add, Finset.range_one,
    Finset.sum_singleton, Nat.sub_zero]

lemma coeffZ_one_mul (P Q : PS3 R) :
    coeffZ (P * Q) 1 = coeffZ P 0 * coeffZ Q 1 + coeffZ P 1 * coeffZ Q 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, PS.add_coeff, PS.mul_coeff_sum, PS.sum_coeff]
  have h1 : ∀ i j,
      ∑ k ∈ Finset.range 2,
        ((P.coeff i).coeff j).coeff k * ((Q.coeff (a - i)).coeff (b - j)).coeff (1 - k) =
      ((P.coeff i).coeff j).coeff 0 * ((Q.coeff (a - i)).coeff (b - j)).coeff 1 +
      ((P.coeff i).coeff j).coeff 1 * ((Q.coeff (a - i)).coeff (b - j)).coeff 0 := by
    intro i j; simp [Finset.sum_range_succ]
  simp only [h1, Finset.sum_add_distrib]

lemma coeffZ_add (P Q : PS3 R) (k : Nat) : coeffZ (P + Q) k = coeffZ P k + coeffZ Q k := rfl
lemma coeffZ_sub (P Q : PS3 R) (k : Nat) : coeffZ (P - Q) k = coeffZ P k - coeffZ Q k := rfl
lemma coeffZ_zero (k : Nat) : coeffZ (0 : PS3 R) k = 0 := rfl

lemma coeffZ_d3XY_0 (F : FPS2 R) : coeffZ (d3XY F) 0 = diff2 F := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp [coeffZ, d3XY, PS.C_hom]

lemma coeffZ_d3XY_1 (F : FPS2 R) : coeffZ (d3XY F) 1 = 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp [coeffZ, d3XY, PS.C_hom]

lemma coeffZ_d3XZ_0 {F : FPS2 R} (hF : IsFormalGroupLaw F) : coeffZ (d3XZ F) 0 = -x2 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, d3XZ, diff2, PS.map_coeff, PS.C_hom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff, PS.neg_coeff, x2]
  by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> simp [ha, hb, hF.unit_right]

lemma coeffZ_d3YZ_0 {F : FPS2 R} (hF : IsFormalGroupLaw F) : coeffZ (d3YZ F) 0 = -y2 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, d3YZ, diff2, PS.C_coeff, PS.neg_coeff, y2]
  by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> simp [ha, hb, hF.unit_right]

def linearSeries (F : FPS2 R) : PS R := ⟨fun k => F 1 k⟩

lemma coeffZ_d3XZ_1 (F : FPS2 R) : coeffZ (d3XZ F) 1 = liftX2 (PS.negX (linearSeries F)) := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, d3XZ, diff2, PS.map_coeff, PS.C_hom, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff, liftX2_coeff, PS.negX_coeff, linearSeries]
  by_cases hb : b = 0 <;> simp [hb]

lemma coeffZ_d3YZ_1 (F : FPS2 R) : coeffZ (d3YZ F) 1 = liftY2 (PS.negX (linearSeries F)) := by
  apply PS.ext; intro a; apply PS.ext; intro b
  simp only [coeffZ, d3YZ, diff2, PS.C_coeff, liftY2_coeff, PS.negX_coeff, linearSeries]
  by_cases ha : a = 0 <;> simp [ha]

lemma coeffZ_x3_0 : coeffZ (x3 : PS3 R) 0 = x2 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> simp [coeffZ, x3, x2, ha, hb]

lemma coeffZ_x3_1 : coeffZ (x3 : PS3 R) 1 = 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> simp [coeffZ, x3, ha, hb]

lemma coeffZ_y3_0 : coeffZ (y3 : PS3 R) 0 = y2 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> simp [coeffZ, y3, y2, ha, hb]

lemma coeffZ_y3_1 : coeffZ (y3 : PS3 R) 1 = 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> simp [coeffZ, y3, ha, hb]

lemma coeffZ_z3_0 : coeffZ (z3 : PS3 R) 0 = 0 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [coeffZ, z3, ha, hb]

lemma coeffZ_z3_1 : coeffZ (z3 : PS3 R) 1 = 1 := by
  apply PS.ext; intro a; apply PS.ext; intro b
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [coeffZ, z3, ha, hb]

lemma cp3_diff2_eq {F : FPS2 R} (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    diff2 F * (x2 * liftY2 (PS.negX (linearSeries F)) + y2 * liftX2 (PS.negX (linearSeries F))) =
      y2 ^ 2 - x2 ^ 2 := by
  have h1 := congrArg (fun P => coeffZ P 1) (cp3_t1_zero hF hCP3)
  simp only [coeffZ_sub, coeffZ_add, coeffZ_one_mul, coeffZ_zero_mul, coeffZ_zero,
    coeffZ_d3XY_0, coeffZ_d3XY_1, coeffZ_d3XZ_0 hF, coeffZ_d3XZ_1,
    coeffZ_d3YZ_0 hF, coeffZ_d3YZ_1,
    coeffZ_x3_0, coeffZ_x3_1, coeffZ_y3_0, coeffZ_y3_1, coeffZ_z3_0, coeffZ_z3_1] at h1
  linear_combination -h1

-- Swapping x and y in PS2 R
def swap2 : PS2 R →+* PS2 R where
  toFun P := ⟨fun a => ⟨fun b => (P.coeff b).coeff a⟩⟩
  map_one' := by
    apply PS.ext; intro a; apply PS.ext; intro b
    simp only [PS.one_coeff]
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]
  map_mul' P Q := by
    apply PS.ext; intro a; apply PS.ext; intro b
    simp only [PS.mul_coeff_sum, PS.sum_coeff]
    exact Finset.sum_comm
  map_zero' := rfl
  map_add' _ _ := rfl

lemma linearSeries_even {u : R} (hu : 2 * u = 1) {F : FPS2 R}
    (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    PS.negX (linearSeries F) = linearSeries F := by
  set g := linearSeries F
  have h := cp3_diff2_eq hF hCP3
  have hneg := congrArg PS.negX h
  have hneg_d : PS.negX (diff2 F) = toPS2 F := by
    apply PS.ext; intro a; apply PS.ext; intro b
    have hpow : ((-1 : PS R) ^ a * (diff2 F).coeff a).coeff b =
        (-1 : R) ^ a * ((diff2 F).coeff a).coeff b := by
      rw [PS.neg_one_pow_eq_C, PS.C_mul_coeff]
    rw [PS.negX_coeff, hpow, diff2, toPS2_coeff, ← mul_assoc, ← pow_add]
    have h1 : (-1 : R) ^ (a + a) = 1 := by rw [← two_mul, pow_mul]; norm_num
    rw [h1, one_mul, hF.comm]; rfl
  have hneg_lx : PS.negX (liftX2 (PS.negX g)) = liftX2 g := by
    apply PS.ext; intro a; apply PS.ext; intro b
    have hpow : ((-1 : PS R) ^ a * (liftX2 (PS.negX g)).coeff a).coeff b =
        (-1 : R) ^ a * ((liftX2 (PS.negX g)).coeff a).coeff b := by
      rw [PS.neg_one_pow_eq_C, PS.C_mul_coeff]
    rw [PS.negX_coeff, hpow, liftX2_coeff, liftX2_coeff]
    by_cases hb : b = 0
    · subst hb; simp only [↓reduceIte, PS.negX_coeff, ← mul_assoc, ← pow_add]
      have h1 : (-1 : R) ^ (a + a) = 1 := by rw [← two_mul, pow_mul]; norm_num
      rw [h1, one_mul]
    · simp [hb]
  have hneg_ly : PS.negX (liftY2 (PS.negX g)) = liftY2 (PS.negX g) := PS.negX_C _
  have hneg_x2 : PS.negX (x2 : PS2 R) = -x2 := PS.negX_X
  have hneg_y2 : PS.negX (y2 : PS2 R) = y2 := PS.negX_C _
  rw [PS.negX_mul, PS.negX_add, PS.negX_mul, PS.negX_mul, PS.negX_sub,
    sq, sq, PS.negX_mul, PS.negX_mul, hneg_d, hneg_lx, hneg_ly, hneg_x2, hneg_y2] at hneg
  have hF1 : toPS2 F * (-x2 * liftY2 (PS.negX g) + y2 * liftX2 g) = y2 ^ 2 - x2 ^ 2 := by
    simpa only [sq, neg_mul, mul_neg, neg_neg] using hneg
  have hswap_F : swap2 (toPS2 F) = toPS2 F := by
    apply PS.ext; intro a; apply PS.ext; intro b
    exact hF.comm b a
  have hswap_x2 : swap2 (x2 : PS2 R) = y2 := by
    apply PS.ext; intro a; apply PS.ext; intro b
    change ((x2 : PS2 R).coeff b).coeff a = ((y2 : PS2 R).coeff a).coeff b
    by_cases ha : a = 0 <;> by_cases hb : b = 1 <;> simp [x2, y2, ha, hb]
  have hswap_y2 : swap2 (y2 : PS2 R) = x2 := by
    apply PS.ext; intro a; apply PS.ext; intro b
    change ((y2 : PS2 R).coeff b).coeff a = ((x2 : PS2 R).coeff a).coeff b
    by_cases ha : a = 1 <;> by_cases hb : b = 0 <;> simp [x2, y2, ha, hb]
  have hswap_lx : ∀ f : PS R, swap2 (liftX2 f) = liftY2 f := fun f => by
    apply PS.ext; intro a; apply PS.ext; intro b
    change ((liftX2 f).coeff b).coeff a = ((liftY2 f).coeff a).coeff b
    rw [liftX2_coeff, liftY2_coeff]
  have hswap_ly : ∀ f : PS R, swap2 (liftY2 f) = liftX2 f := fun f => by
    apply PS.ext; intro a; apply PS.ext; intro b
    change ((liftY2 f).coeff b).coeff a = ((liftX2 f).coeff a).coeff b
    rw [liftY2_coeff, liftX2_coeff]
  have hF2 : toPS2 F * (-y2 * liftX2 (PS.negX g) + x2 * liftY2 g) = x2 ^ 2 - y2 ^ 2 := by
    have hs := congrArg swap2 hF1
    simpa only [map_mul, map_add, map_sub, map_neg, map_pow, hswap_F, hswap_x2, hswap_y2,
      hswap_lx, hswap_ly] using hs
  have hsum : toPS2 F * (x2 * liftY2 (g - PS.negX g) + y2 * liftX2 (g - PS.negX g)) = 0 := by
    have hadd : liftY2 (g - PS.negX g) = liftY2 g - liftY2 (PS.negX g) := by
      simp [liftY2, PS.C_sub]
    have hadd2 : liftX2 (g - PS.negX g) = liftX2 g - liftX2 (PS.negX g) := by
      simp [liftX2, map_sub]
    rw [hadd, hadd2]
    linear_combination hF1 + hF2
  have hF0 : (toPS2 F).coeff 0 = PS.X := by
    apply PS.ext; intro b
    simp [toPS2_coeff, hF.unit_right]
  have hcancel : x2 * liftY2 (g - PS.negX g) + y2 * liftX2 (g - PS.negX g) = 0 :=
    PS.nzd_of_coeff_zero_nzd (fun P hP => PS.nzd_X (by rwa [hF0] at hP)) hsum
  apply PS.ext; intro n
  have h2 := two_nzd_of_unit hu
  by_cases hn : n % 2 = 0
  · simp only [PS.negX_coeff]
    have hpow : (-1 : R) ^ n = 1 := by
      have : n = 2 * (n / 2) := by omega
      rw [this, pow_mul]; norm_num
    rw [hpow, one_mul]
  · have hodd : (-1 : R) ^ n = -1 := by
      have : n = 2 * (n / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    have hc1n := congrArg (fun P => (P.coeff 1).coeff n) hcancel
    simp only [PS.add_coeff, PS.zero_coeff, x2, y2, PS.X_mul_coeff_succ, PS.C_mul_coeff] at hc1n
    cases n with
    | zero => omega
    | succ m =>
      rw [PS.X_mul_coeff_succ] at hc1n
      simp only [liftY2_coeff, liftX2_coeff, ↓reduceIte, PS.sub_coeff, PS.negX_coeff] at hc1n
      cases m with
      | zero =>
        simp only [↓reduceIte, pow_one, neg_one_mul, sub_neg_eq_add] at hc1n
        have h4 : (2 : R) * (2 * g.coeff 1) = 0 := by linear_combination hc1n
        have hg1 : g.coeff 1 = 0 := h2 _ (h2 _ h4)
        simp [hg1]
      | succ m =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero] at hc1n
        rw [hodd] at hc1n
        have h2g : (2 : R) * g.coeff (m + 2) = 0 := by linear_combination hc1n
        have hgn : g.coeff (m + 2) = 0 := h2 _ h2g
        simp [PS.negX_coeff, hgn]

lemma cp3_diff2_eq_even {u : R} (hu : 2 * u = 1) {F : FPS2 R}
    (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    diff2 F * (x2 * liftY2 (linearSeries F) + y2 * liftX2 (linearSeries F)) = y2 ^ 2 - x2 ^ 2 := by
  have h := cp3_diff2_eq hF hCP3
  rwa [linearSeries_even hu hF hCP3] at h

lemma linearSeries_sq_quartic {u : R} (hu : 2 * u = 1) {F : FPS2 R}
    (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    (linearSeries F) ^ 2 =
      1 - PS.C (2 * (-(linearSeries F).coeff 2)) * PS.X ^ 2 +
        PS.C (((linearSeries F) ^ 2).coeff 4) * PS.X ^ 4 := by
  set g := linearSeries F
  have h2d := cp3_diff2_eq_even hu hF hCP3
  set gx := liftX3 g
  set gy := liftY3 g
  set gz := liftZ3 g
  set Dxy := x3 * gy + y3 * gx
  set Dxz := x3 * gz + z3 * gx
  set Dyz := y3 * gz + z3 * gy
  have hxy : d3XY F * Dxy = y3 ^ 2 - x3 ^ 2 := by
    have h := congrArg (PS.map (PS.map PS.C_hom)) h2d
    have hx : PS.map (PS.map PS.C_hom) (x2 : PS2 R) = x3 := by rw [x2, x3, PS.map_X]
    have hy : PS.map (PS.map PS.C_hom) (y2 : PS2 R) = y3 := by rw [y2, y3, PS.map_C, PS.map_X]
    have hlx : PS.map (PS.map PS.C_hom) (liftX2 g) = gx := by
      apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
      simp only [PS.map_coeff, liftX2_coeff, gx, liftX3, RingHom.coe_comp, Function.comp_apply,
        PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc]
    have hly : PS.map (PS.map PS.C_hom) (liftY2 g) = gy := by
      apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
      simp only [PS.map_coeff, liftY2_coeff, gy, liftY3, PS.C_hom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
      by_cases ha : a = 0 <;> by_cases hc : c = 0 <;> simp [ha, hc]
    rw [map_mul, map_add, map_mul, map_mul, map_sub, map_pow, map_pow, hx, hy, hlx, hly] at h
    exact h
  have hxz : d3XZ F * Dxz = z3 ^ 2 - x3 ^ 2 := by
    have h := congrArg (PS.map PS.C_hom) h2d
    have hx : PS.map PS.C_hom (x2 : PS2 R) = x3 := by rw [x2, x3, PS.map_X]
    have hy : PS.map PS.C_hom (y2 : PS2 R) = z3 := by rw [y2, z3, PS.map_C]; rfl
    have hlx : PS.map PS.C_hom (liftX2 g) = gx := by
      apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
      simp only [PS.map_coeff, gx, liftX3, RingHom.coe_comp, Function.comp_apply,
        PS.C_hom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
      by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> simp [hb, hc, liftX2_coeff]
    have hly : PS.map PS.C_hom (liftY2 g) = gz := by
      apply PS.ext; intro a; apply PS.ext; intro b; apply PS.ext; intro c
      simp only [PS.map_coeff, gz, liftZ3, PS.C_hom, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, PS.C_coeff]
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, liftY2_coeff]
    rw [map_mul, map_add, map_mul, map_mul, map_sub, map_pow, map_pow, hx, hy, hlx, hly] at h
    exact h
  have hyz : d3YZ F * Dyz = z3 ^ 2 - y3 ^ 2 := by
    have h := congrArg (PS.C_hom (R := PS2 R)) h2d
    rw [map_mul, map_add, map_mul, map_mul, map_sub, map_pow, map_pow] at h
    exact h
  have h3 := congrArg (fun P => Dxy * Dxz * Dyz * P) (cp3_t1_zero hF hCP3)
  rw [mul_zero] at h3
  have hquartic :
      (gx ^ 2 - 1) * y3 ^ 2 * z3 ^ 2 * (y3 ^ 2 - z3 ^ 2) -
      (gy ^ 2 - 1) * x3 ^ 2 * z3 ^ 2 * (x3 ^ 2 - z3 ^ 2) +
      (gz ^ 2 - 1) * x3 ^ 2 * y3 ^ 2 * (x3 ^ 2 - y3 ^ 2) = 0 := by
    have h3' :
        (d3XY F * Dxy) * (d3XZ F * Dxz) * (d3YZ F * Dyz) -
        y3 * z3 * (d3YZ F * Dyz) * Dxy * Dxz +
        x3 * z3 * (d3XZ F * Dxz) * Dxy * Dyz -
        x3 * y3 * (d3XY F * Dxy) * Dxz * Dyz = 0 := by
      linear_combination h3
    rw [hxy, hxz, hyz] at h3'
    linear_combination h3'
  -- Extract coefficient of x^a y^4 z^2 for a >= 5
  have hcoeff_ge5 : ∀ a, 5 ≤ a → (g ^ 2).coeff a = 0 := by
    intro a ha
    have hc := congrArg (fun P => ((P.coeff a).coeff 4).coeff 2) hquartic
    simp only [PS.add_coeff, PS.sub_coeff, PS.zero_coeff] at hc
    -- Term 1: ((gx^2 - 1) * y3^2 * z3^2 * (y3^2 - z3^2)) at (a, 4, 2) = (g^2).coeff a
    have ht1 : ((((gx ^ 2 - 1) * y3 ^ 2 * z3 ^ 2 * (y3 ^ 2 - z3 ^ 2)).coeff a).coeff 4).coeff 2 =
        (g ^ 2).coeff a := by
      have hgx2 : gx ^ 2 - 1 = liftX3 (g ^ 2 - 1) := by
        simp only [gx, liftX3, map_sub, map_pow, map_one]
      rw [hgx2]
      have hprod : liftX3 (g ^ 2 - 1) * y3 ^ 2 * z3 ^ 2 * (y3 ^ 2 - z3 ^ 2) =
          PS.C (PS.X ^ 4 * PS.C (PS.X ^ 2) - PS.X ^ 2 * PS.C (PS.X ^ 4)) * liftX3 (g ^ 2 - 1) := by
        have hy4 : (y3 : PS3 R) ^ 4 = PS.C (PS.X ^ 4) := by simp [y3, PS.C_pow]
        have hy2 : (y3 : PS3 R) ^ 2 = PS.C (PS.X ^ 2) := by simp [y3, PS.C_pow]
        have hz4 : (z3 : PS3 R) ^ 4 = PS.C (PS.C (PS.X ^ 4)) := by simp [z3, PS.C_pow]
        have hz2 : (z3 : PS3 R) ^ 2 = PS.C (PS.C (PS.X ^ 2)) := by simp [z3, PS.C_pow]
        have h1 : liftX3 (g ^ 2 - 1) * y3 ^ 2 * z3 ^ 2 * (y3 ^ 2 - z3 ^ 2) =
            liftX3 (g ^ 2 - 1) * y3 ^ 4 * z3 ^ 2 - liftX3 (g ^ 2 - 1) * y3 ^ 2 * z3 ^ 4 := by ring
        rw [h1, hy4, hy2, hz4, hz2]
        simp only [PS.C_sub, PS.C_mul]; ring
      rw [hprod, PS.C_mul_coeff]
      have hlx : (liftX3 (g ^ 2 - 1)).coeff a = PS.C (PS.C ((g ^ 2 - 1).coeff a)) := rfl
      rw [hlx, mul_comm, PS.C_mul_coeff, PS.C_mul_coeff]
      simp only [PS.sub_coeff, PS.X_pow_mul_coeff, show 4 ≤ 4 by decide, show 2 ≤ 4 by decide,
        show (2 : Nat) ≠ 0 by decide, ↓reduceIte, show 4 - 4 = 0 by decide,
        show 4 - 2 = 2 by decide, PS.C_coeff, PS.one_coeff, show a ≠ 0 by omega, sub_zero,
        PS.X_pow_coeff]
      ring
    -- Term 2: ((gy^2 - 1) * x3^2 * z3^2 * (x3^2 - z3^2)) at (a, 4, 2) = 0 since a >= 5
    have ht2 : ((((gy ^ 2 - 1) * x3 ^ 2 * z3 ^ 2 * (x3 ^ 2 - z3 ^ 2)).coeff a).coeff 4).coeff 2 =
        0 := by
      have hrew : (gy ^ 2 - 1) * x3 ^ 2 * z3 ^ 2 * (x3 ^ 2 - z3 ^ 2) =
          PS.X ^ 4 * (PS.C (PS.map PS.C_hom (g ^ 2 - 1) * PS.C (PS.X ^ 2))) -
          PS.X ^ 2 * (PS.C (PS.map PS.C_hom (g ^ 2 - 1) * PS.C (PS.X ^ 4))) := by
        have hgy2 : gy ^ 2 - 1 = PS.C (PS.map PS.C_hom (g ^ 2 - 1)) := by
          simp only [gy, liftY3, map_sub, map_pow, map_one, PS.C_sub, PS.C_one, PS.C_pow]
        rw [hgy2]
        have h4 : (PS.C (PS.C (PS.X ^ 2)) : PS3 R) ^ 2 = PS.C (PS.C (PS.X ^ 4)) := by
          rw [PS.C_pow, PS.C_pow, ← pow_mul]
        simp only [x3, z3, PS.C_mul, PS.C_pow]
        rw [← h4]; ring
      rw [hrew, PS.sub_coeff, PS.X_pow_mul_coeff, PS.X_pow_mul_coeff]
      simp only [show 4 ≤ a by omega, show 2 ≤ a by omega, ↓reduceIte, PS.C_coeff,
        show a - 4 ≠ 0 by omega, show a - 2 ≠ 0 by omega, sub_self, PS.zero_coeff]
    -- Term 3: ((gz^2 - 1) * x3^2 * y3^2 * (x3^2 - y3^2)) at (a, 4, 2) = 0 since a >= 5
    have ht3 : ((((gz ^ 2 - 1) * x3 ^ 2 * y3 ^ 2 * (x3 ^ 2 - y3 ^ 2)).coeff a).coeff 4).coeff 2 =
        0 := by
      have hrew : (gz ^ 2 - 1) * x3 ^ 2 * y3 ^ 2 * (x3 ^ 2 - y3 ^ 2) =
          PS.X ^ 4 * (PS.C (PS.X ^ 2 * PS.C (g ^ 2 - 1))) -
          PS.X ^ 2 * (PS.C (PS.X ^ 4 * PS.C (g ^ 2 - 1))) := by
        have hgz2 : gz ^ 2 - 1 = PS.C (PS.C (g ^ 2 - 1)) := by
          simp only [gz, liftZ3, PS.C_sub, PS.C_mul, PS.C_one, sq]
        rw [hgz2]
        have h4 : (PS.C (PS.X ^ 2) : PS3 R) ^ 2 = PS.C (PS.X ^ 4) := by
          rw [PS.C_pow, ← pow_mul]
        simp only [x3, y3, PS.C_mul, PS.C_pow]
        rw [← h4]; ring
      rw [hrew, PS.sub_coeff, PS.X_pow_mul_coeff, PS.X_pow_mul_coeff]
      simp only [show 4 ≤ a by omega, show 2 ≤ a by omega, ↓reduceIte, PS.C_coeff,
        show a - 4 ≠ 0 by omega, show a - 2 ≠ 0 by omega, sub_self, PS.zero_coeff]
    rw [ht1, ht2, ht3] at hc
    simpa using hc
  have hg_even : PS.negX g = g := linearSeries_even hu hF hCP3
  have hg_odd : ∀ k, k % 2 = 1 → g.coeff k = 0 := by
    intro k hk
    have h := congrArg (fun P => P.coeff k) hg_even
    simp only [PS.negX_coeff] at h
    have hpow : (-1 : R) ^ k = -1 := by
      have : k = 2 * (k / 2) + 1 := by omega
      rw [this, pow_succ, pow_mul]; norm_num
    rw [hpow] at h
    exact two_nzd_of_unit hu _ (by linear_combination -h)
  have hg0 : g.coeff 0 = 1 := by
    simp [g, linearSeries, hF.unit_left]
  have hg1 : g.coeff 1 = 0 := hg_odd 1 rfl
  have hg3 : g.coeff 3 = 0 := hg_odd 3 rfl
  apply PS.ext; intro n
  simp only [PS.add_coeff, PS.sub_coeff, PS.one_coeff, PS.C_mul_coeff, PS.X_pow_coeff]
  match n with
  | 0 =>
    simp [sq, PS.mul_coeff_sum, hg0]
  | 1 =>
    simp [sq, PS.mul_coeff_sum, Finset.sum_range_succ, hg0, hg1]
  | 2 =>
    simp [sq, PS.mul_coeff_sum, Finset.sum_range_succ, hg0, hg1]
    ring
  | 3 =>
    simp [sq, PS.mul_coeff_sum, Finset.sum_range_succ, hg0, hg1, hg3]
  | 4 =>
    simp
  | n + 5 =>
    simp [hcoeff_ge5 (n + 5) (by omega)]

lemma converse_unique {u : R} (hu : 2 * u = 1) (F : FPS2 R)
    (hF : IsFormalGroupLaw F) (hCP3 : VanishesOnCP3Bundles F) :
    ∃ δ ε : R, F = eulerFGL u δ ε ∧
      ∀ δ' ε' : R, F = eulerFGL u δ' ε' → δ' = δ ∧ ε' = ε := by
  set g := linearSeries F
  set δ := -g.coeff 2
  set ε := (g ^ 2).coeff 4
  have hg_sq : g ^ 2 = (eulerSqrtPS u δ ε) ^ 2 := by
    rw [linearSeries_sq_quartic hu hF hCP3, eulerSqrtPS_sq u δ ε hu]
  have hg_eq : g = eulerSqrtPS u δ ε := by
    apply PS.eq_of_sq_eq (two_nzd_of_unit hu)
    · simp [g, linearSeries, hF.unit_left]
    · exact eulerSqrt_0 u δ ε
    · exact hg_sq
  -- Both diff2 F and diff2 (eulerFGL u δ ε) satisfy diff2 * (x2 * liftY2 g + y2 * liftX2 g) = y2^2 - x2^2
  have h1 : diff2 F * (x2 * liftY2 g + y2 * liftX2 g) = y2 ^ 2 - x2 ^ 2 :=
    cp3_diff2_eq_even hu hF hCP3
  have h2 : diff2 (eulerFGL u δ ε) * (x2 * liftY2 g + y2 * liftX2 g) = y2 ^ 2 - x2 ^ 2 := by
    have hden : (1 - c2 ε * x2 ^ 2 * y2 ^ 2) *
        (diff2 (eulerFGL u δ ε) * (x2 * liftY2 g + y2 * liftX2 g) - (y2 ^ 2 - x2 ^ 2)) = 0 := by
      have hmul := eulerFGL_diff2_mul_den u δ ε
      rw [← hg_eq] at hmul
      have hlx_sq : (liftX2 g) ^ 2 = 1 - c2 (2 * δ) * x2 ^ 2 + c2 ε * x2 ^ 4 := by
        have h := congrArg (PS.map PS.C_hom) (eulerSqrtPS_sq u δ ε hu)
        rw [← hg_eq] at h
        have hC : ∀ r : R, PS.map PS.C_hom (PS.C r) = c2 r := fun r => by rw [PS.map_C]; rfl
        simp only [map_pow, map_add, map_sub, map_mul, map_one, hC, PS.map_X] at h
        exact h
      have hly_sq : (liftY2 g) ^ 2 = 1 - c2 (2 * δ) * y2 ^ 2 + c2 ε * y2 ^ 4 := by
        have h := congrArg (PS.C_hom (R := PS R)) (eulerSqrtPS_sq u δ ε hu)
        rw [← hg_eq] at h
        simp only [map_pow, map_add, map_sub, map_mul, map_one] at h
        exact h
      calc (1 - c2 ε * x2 ^ 2 * y2 ^ 2) *
            (diff2 (eulerFGL u δ ε) * (x2 * liftY2 g + y2 * liftX2 g) - (y2 ^ 2 - x2 ^ 2))
          = ((1 - c2 ε * x2 ^ 2 * y2 ^ 2) * diff2 (eulerFGL u δ ε)) *
              (x2 * liftY2 g + y2 * liftX2 g) -
            (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * (y2 ^ 2 - x2 ^ 2) := by ring
        _ = (y2 * liftX2 g - x2 * liftY2 g) * (x2 * liftY2 g + y2 * liftX2 g) -
            (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * (y2 ^ 2 - x2 ^ 2) := by rw [hmul]
        _ = y2 ^ 2 * (liftX2 g) ^ 2 - x2 ^ 2 * (liftY2 g) ^ 2 -
            (1 - c2 ε * x2 ^ 2 * y2 ^ 2) * (y2 ^ 2 - x2 ^ 2) := by ring
        _ = 0 := by rw [hlx_sq, hly_sq]; ring
    have hden0 : ((1 - c2 ε * x2 ^ 2 * y2 ^ 2).coeff 0).coeff 0 = 1 := by
      have hx0 : ((x2 : PS2 R).coeff 0).coeff 0 = 0 := by simp [x2]
      have hy0 : ((y2 : PS2 R).coeff 0).coeff 0 = 0 := by simp [y2]
      simp only [PS.sub_coeff, PS.coeff_zero_mul, PS.coeff_zero_pow, PS.one_coeff, ↓reduceIte,
        hx0, hy0]
      ring
    exact sub_eq_zero.mp (nzd_PS2_of_c00_one hden0 hden)
  have hdiff : (x2 * liftY2 g + y2 * liftX2 g) * (diff2 F - diff2 (eulerFGL u δ ε)) = 0 := by
    linear_combination h1 - h2
  have hD0 : (x2 * liftY2 g + y2 * liftX2 g).coeff 0 = PS.X := by
    apply PS.ext; intro b
    simp only [PS.add_coeff, x2, y2, PS.X_mul_coeff_zero, PS.C_mul_coeff, zero_add]
    cases b with
    | zero => simp [PS.X_mul_coeff_zero]
    | succ b =>
      rw [PS.X_mul_coeff_succ]
      simp [liftX2_coeff, g, linearSeries, hF.unit_left]
  have hdiff_eq : diff2 F = diff2 (eulerFGL u δ ε) :=
    sub_eq_zero.mp (PS.nzd_of_coeff_zero_nzd (fun P hP => PS.nzd_X (by rwa [hD0] at hP)) hdiff)
  have hFeq : F = eulerFGL u δ ε := by
    funext b a
    have hba := congrArg (fun P => (P.coeff a).coeff b) hdiff_eq
    simp only [diff2, toPS2_coeff] at hba
    have hmul := congrArg (fun r => (-1 : R) ^ a * r) hba
    simp only [← mul_assoc, ← pow_add] at hmul
    have hpow : (-1 : R) ^ (a + a) = 1 := by rw [← two_mul, pow_mul]; norm_num
    simpa only [hpow, one_mul] using hmul
  refine ⟨δ, ε, hFeq, ?_⟩
  intro δ' ε' hF'
  have h12 : -δ' = -δ := by
    calc -δ' = eulerFGL u δ' ε' 1 2 := (eulerFGL_1_2 u δ' ε' hu).symm
      _ = F 1 2 := by rw [← hF']
      _ = eulerFGL u δ ε 1 2 := by rw [hFeq]
      _ = -δ := eulerFGL_1_2 u δ ε hu
  have h23 : ε' = ε := by
    calc ε' = eulerFGL u δ' ε' 2 3 := (eulerFGL_2_3 u δ' ε').symm
      _ = F 2 3 := by rw [← hF']
      _ = eulerFGL u δ ε 2 3 := by rw [hFeq]
      _ = ε := eulerFGL_2_3 u δ ε
  exact ⟨neg_inj.mp h12, h23⟩

end Converse

section Sharpness

-- Mapping FPS2, FPS3, FPS4 along a ring homomorphism
def mapFPS2 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : FPS2 R) : FPS2 S :=
  fun a b => φ (F a b)

def mapFPS3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : FPS3 R) : FPS3 S :=
  fun a b c => φ (F a b c)

def mapFPS4 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (F : FPS4 R) : FPS4 S :=
  fun a b c d => φ (F a b c d)

lemma mapFPS3_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : FPS3 R) :
    mapFPS3 φ (fps3Mul f g) = fps3Mul (mapFPS3 φ f) (mapFPS3 φ g) := by
  funext a b c
  simp only [mapFPS3, fps3Mul, finSumLt_map, map_mul]

lemma mapFPS3_one {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    mapFPS3 φ (fps3One : FPS3 R) = fps3One := by
  funext a b c
  simp only [mapFPS3, fps3One]
  split_ifs <;> simp

lemma mapFPS3_pow {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : FPS3 R) (n : Nat) :
    mapFPS3 φ (fps3Pow f n) = fps3Pow (mapFPS3 φ f) n := by
  induction n with
  | zero => exact mapFPS3_one φ
  | succ n ih => rw [fps3Pow, fps3Pow, mapFPS3_mul, ih]

lemma mapFPS3_comp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (F : FPS2 R) (G H : FPS3 R) :
    mapFPS3 φ (fps3Comp F G H) = fps3Comp (mapFPS2 φ F) (mapFPS3 φ G) (mapFPS3 φ H) := by
  funext a b c
  simp only [mapFPS3, fps3Comp, finSumLt_map, map_mul]
  congr 1; funext m; congr 1; funext n
  have h := congrArg (fun P => P a b c) (mapFPS3_mul φ (fps3Pow G m) (fps3Pow H n))
  simp only [mapFPS3, mapFPS3_pow] at h
  rw [h]; rfl

lemma mapFPS2_isFGL {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {F : FPS2 R} (hF : IsFormalGroupLaw F) : IsFormalGroupLaw (mapFPS2 φ F) where
  unit_left a := by simp only [mapFPS2, hF.unit_left]; split_ifs <;> simp
  unit_right b := by simp only [mapFPS2, hF.unit_right]; split_ifs <;> simp
  comm a b := by simp only [mapFPS2, hF.comm]
  assoc := by
    have hX : mapFPS3 φ (fps3X : FPS3 R) = fps3X := by
      funext a b c; simp only [mapFPS3, fps3X]; split_ifs <;> simp
    have hZ : mapFPS3 φ (fps3Z : FPS3 R) = fps3Z := by
      funext a b c; simp only [mapFPS3, fps3Z]; split_ifs <;> simp
    have hXY : mapFPS3 φ (fps3OfXY F) = fps3OfXY (mapFPS2 φ F) := by
      funext a b c; simp only [mapFPS3, mapFPS2, fps3OfXY]; split_ifs <;> simp
    have hYZ : mapFPS3 φ (fps3OfYZ F) = fps3OfYZ (mapFPS2 φ F) := by
      funext a b c; simp only [mapFPS3, mapFPS2, fps3OfYZ]; split_ifs <;> simp
    rw [← hXY, ← hZ, ← hX, ← hYZ, ← mapFPS3_comp, ← mapFPS3_comp, hF.assoc]

lemma mapFPS4_mul {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f g : FPS4 R) :
    mapFPS4 φ (fps4Mul f g) = fps4Mul (mapFPS4 φ f) (mapFPS4 φ g) := by
  funext a b c d
  simp only [mapFPS4, fps4Mul, finSumLt_map, map_mul]

lemma mapFPS2_vanishesOnCP3 {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {F : FPS2 R} (hCP3 : VanishesOnCP3Bundles F) : VanishesOnCP3Bundles (mapFPS2 φ F) := by
  have hd12 : mapFPS4 φ (fps4Diff12 F) = fps4Diff12 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff12]; split_ifs <;> simp
  have hd13 : mapFPS4 φ (fps4Diff13 F) = fps4Diff13 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff13]; split_ifs <;> simp
  have hd14 : mapFPS4 φ (fps4Diff14 F) = fps4Diff14 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff14]; split_ifs <;> simp
  have hd23 : mapFPS4 φ (fps4Diff23 F) = fps4Diff23 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff23]; split_ifs <;> simp
  have hd24 : mapFPS4 φ (fps4Diff24 F) = fps4Diff24 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff24]; split_ifs <;> simp
  have hd34 : mapFPS4 φ (fps4Diff34 F) = fps4Diff34 (mapFPS2 φ F) := by
    funext a b c d; simp only [mapFPS4, mapFPS2, fps4Diff34]; split_ifs <;> simp
  have h := congrArg (mapFPS4 φ) hCP3
  have hadd : ∀ f g : FPS4 R, mapFPS4 φ (fps4Add f g) = fps4Add (mapFPS4 φ f) (mapFPS4 φ g) :=
    fun _ _ => by funext a b c d; simp [mapFPS4, fps4Add]
  have hsub : ∀ f g : FPS4 R, mapFPS4 φ (fps4Sub f g) = fps4Sub (mapFPS4 φ f) (mapFPS4 φ g) :=
    fun _ _ => by funext a b c d; simp [mapFPS4, fps4Sub]
  have hzero : mapFPS4 φ (fun _ _ _ _ => (0 : R)) = fun _ _ _ _ => 0 := by
    funext a b c d; simp [mapFPS4]
  simpa only [VanishesOnCP3Bundles, hsub, hadd, mapFPS4_mul, hd12, hd13, hd14, hd23, hd24, hd34,
    hzero] using h

lemma no_int_fgl :
    ¬ ∃ F : FPS2 Int, IsFormalGroupLaw F ∧ VanishesOnCP3Bundles F ∧
      F 1 2 = 0 ∧ F 2 3 = 1 := by
  rintro ⟨F, hF, hCP3, h12, h23⟩
  let φ : Int →+* Rat := Int.castRingHom Rat
  have hFQ : IsFormalGroupLaw (mapFPS2 φ F) := mapFPS2_isFGL φ hF
  have hCP3Q : VanishesOnCP3Bundles (mapFPS2 φ F) := mapFPS2_vanishesOnCP3 φ hCP3
  have hu : (2 : Rat) * (1 / 2 : Rat) = 1 := by norm_num
  rcases converse_unique hu (mapFPS2 φ F) hFQ hCP3Q with ⟨δ, ε, hEq, _⟩
  have hδ : δ = 0 := by
    have h1 := eulerFGL_1_2 (1 / 2 : Rat) δ ε hu
    rw [← hEq] at h1
    have h2 : mapFPS2 φ F 1 2 = 0 := by simp [mapFPS2, φ, h12]
    rw [h2] at h1
    exact neg_eq_zero.mp h1.symm
  have hε : ε = 1 := by
    have h1 := eulerFGL_2_3 (1 / 2 : Rat) δ ε
    rw [← hEq] at h1
    have h2 : mapFPS2 φ F 2 3 = 1 := by simp [mapFPS2, φ, h23]
    rw [h2] at h1
    exact h1.symm
  have h14 : 2 * (F 1 4 : Rat) = 1 := by
    have h1 := eulerFGL_1_4 (1 / 2 : Rat) δ ε hu
    rw [← hEq, hδ, hε] at h1
    simpa [mapFPS2, φ] using h1
  have h14_int : (2 * F 1 4 : Int) = 1 := by
    apply Int.cast_injective (α := Rat)
    push_cast
    exact h14
  omega

lemma exists_char3_ring :
    ∃ (R : Type) (_ : CommRing R) (u : R),
      (2 : R) * u = 1 ∧ (3 : R) = 0 ∧ (1 : R) ≠ 0 :=
  ⟨ZMod 3, inferInstance, 2, by decide, by decide, by decide⟩

end Sharpness

end OMA.P_mo_313105

theorem OMA.solution : type_of% @OMA.S_mo_313105.main := by
  refine ⟨?_, ?_, OMA.P_mo_313105.no_int_fgl, OMA.P_mo_313105.exists_char3_ring⟩
  · intro R _ u δ ε hu
    refine ⟨?_, OMA.P_mo_313105.eulerFGL_isOdd u δ ε,
      OMA.P_mo_313105.eulerFGL_vanishesOnCP3Bundles u δ ε hu,
      OMA.P_mo_313105.eulerFGL_1_2 u δ ε hu,
      OMA.P_mo_313105.eulerFGL_2_3 u δ ε,
      OMA.P_mo_313105.eulerFGL_1_4 u δ ε hu⟩
    exact {
      unit_left := OMA.P_mo_313105.eulerFGL_unit_left u δ ε
      unit_right := OMA.P_mo_313105.eulerFGL_unit_right u δ ε
      comm := OMA.P_mo_313105.eulerFGL_comm u δ ε
      assoc := OMA.P_mo_313105.eulerFGL_assoc u δ ε hu
    }
  · intro R _ u hu F hF hCP3
    exact OMA.P_mo_313105.converse_unique hu F hF hCP3
