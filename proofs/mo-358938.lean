import OMAStatements.S_mo_358938
import Mathlib

open OMA.S_mo_358938 Finset
namespace Shk

lemma sums {G : Type} [AddCommGroup G] (n : ℕ) (f : ℕ → G) :
    sumNat n f = ∑ i ∈ range n, f i := by
  induction n <;> simp_all [sumNat, sum_range_succ]

section
variable {A : Type} [Ring A]

def plus (x : HH0 A) : HH0 A → HH0 A :=
  Quot.lift (fun a : A => Quot.lift (fun b : A => hh0Mk (a+b))
    (by
      rintro b c ⟨l,h⟩
      apply Quot.sound
      exact ⟨l, by rw [← h, add_sub_add_left_eq_sub]⟩) : A → HH0 A → HH0 A)
    (by
      rintro a b ⟨l,h⟩
      funext y
      induction y using Quot.ind with
      | _ c =>
        apply Quot.sound
        exact ⟨l, by rw [← h, add_sub_add_right_eq_sub]⟩) x

lemma swap (a b : A) : hh0Mk (a*b) = hh0Mk (b*a) :=
  Quot.sound ⟨[(a,b)], by simp [commSum]⟩

lemma sumEq (n : ℕ) (f g : ℕ → A) (h : ∀ i, hh0Mk (f i) = hh0Mk (g i)) :
    hh0Mk (sumNat n f) = hh0Mk (sumNat n g) := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg₂ plus ih (h n)

lemma traceEq {G : Type} [AddCommGroup G] (t : A → G)
    (ha : ∀ a b, t (a+b) = t a + t b) (hm : ∀ a b, t (a*b) = t (b*a))
    (a b : A) (h : HH0Rel A a b) : t a = t b := by
  let T : A →+ G := AddMonoidHom.mk' t ha
  obtain ⟨l,hl⟩ := h
  change T a = T b
  rw [← sub_eq_zero, ← map_sub, hl]
  clear hl
  induction l with
  | nil => simp [commSum]
  | cons x l ih =>
    obtain ⟨x,y⟩ := x
    rw [commSum, map_add, map_sub, ih, show T (x*y) = T (y*x) from hm x y]
    simp

lemma negEq (a b : A) (h : HH0Rel A a b) : hh0Mk (-a) = hh0Mk (-b) := by
  apply Eq.symm
  apply Quot.sound
  obtain ⟨l,hl⟩ := h
  exact ⟨l, by rw [← hl]; abel⟩

end

variable {R : Type} [CommRing R] {n : ℕ}

lemma castN (m : ℕ) : natCastR R m = (m : R) := by
  induction m <;> simp_all [natCastR]

lemma power (x : R) (m : ℕ) : powR x m = x^m := by
  induction m <;> simp_all [powR, pow_succ]

lemma fac (m : ℕ) : factNat m = m.factorial := by
  induction m <;> simp_all [factNat, Nat.factorial]

lemma bin (m j : ℕ) : chooseNat m j = m.choose j := by
  induction m generalizing j <;> cases j <;> simp_all [chooseNat, Nat.choose]

lemma dual (a : TruncPoly R n) (p : Fin (n+1)) :
    mukaiDual a p = (-1 : R)^p.val * a p := by
  simp [mukaiDual, neg_one_pow_eq_ite, Nat.even_iff, ite_mul]

open PowerSeries

noncomputable def cut (n : ℕ) (f : PowerSeries R) : TruncPoly R n :=
  fun p => coeff p.val f

def liftP (a : TruncPoly R n) : PowerSeries R :=
  PowerSeries.mk fun i => if h : i < n+1 then a ⟨i,h⟩ else 0

lemma back (a : TruncPoly R n) : cut n (liftP a) = a := by
  funext p
  simp only [cut, liftP, coeff_mk, dif_pos p.isLt]

lemma prodCut (f g : PowerSeries R) :
    truncMul (cut n f) (cut n g) = cut n (f*g) := by
  funext p
  simp only [truncMul, sums, cut, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro i hi
  rw [dif_pos (Nat.le_of_lt_succ (mem_range.mp hi))]

lemma unitCut : cut n (1 : PowerSeries R) = truncOne := by
  funext p
  exact coeff_one _

lemma powCut (f : PowerSeries R) (m : ℕ) :
    truncPow (cut n f) m = cut n (f^m) := by
  induction m with
  | zero => rw [truncPow, pow_zero, unitCut]
  | succ m ih => rw [truncPow, ih, prodCut, pow_succ]

lemma dualProd (a b : TruncPoly R n) :
    mukaiDual (truncMul a b) = truncMul (mukaiDual a) (mukaiDual b) := by
  funext p
  rw [dual]
  simp only [truncMul, sums, mul_sum]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [dif_pos h, dual]
  rw [show (-1:R)^p.val = (-1:R)^i * (-1:R)^(p.val-i) by
    rw [← pow_add, Nat.add_sub_of_le h]]
  ring

def E (v : ℕ → R) (x : R) : PowerSeries R :=
  PowerSeries.mk fun i => x^i * v i

lemma cutE (v : ℕ → R) (x : R) : cut n (E v x) = chO v x := by
  funext p
  simp [cut, E, chO, power]

lemma tensor (v : ℕ → R) (hv : ∀ i, i ≤ n → natCastR R (factNat i) * v i = 1)
    (x y : R) : truncMul (chO (n := n) v x) (chO v y) = chO v (x+y) := by
  simp only [castN, fac] at hv
  funext p
  simp only [truncMul, sums, chO, power, add_pow, sum_mul]
  apply sum_congr rfl
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [dif_pos h]
  have hp := hv p.val (by omega)
  rw [← Nat.choose_mul_factorial_mul_factorial h, Nat.cast_mul, Nat.cast_mul] at hp
  calc
    _ = x^i * v i * (y^(p.val-i) * v (p.val-i)) *
        ((p.val.choose i : R) * i.factorial * (p.val-i).factorial * v p.val) := by rw [hp, mul_one]
    _ = x^i * y^(p.val-i) * (p.val.choose i : R) * v p.val *
        (i.factorial * v i) * ((p.val-i).factorial * v (p.val-i)) := by ring
    _ = _ := by rw [hv i (by omega), hv _ (by omega), mul_one, mul_one]

lemma dualCh (v : ℕ → R) (x : R) :
    mukaiDual (chO (n := n) v x) = chO v (-x) := by
  funext p
  rw [dual]
  change (-1:R)^p.val * (powR x p.val * v p.val) = powR (-x) p.val * v p.val
  rw [power, power, neg_pow x, mul_assoc]

lemma kos (v : ℕ → R) (hv : ∀ i, i ≤ n → natCastR R (factNat i) * v i = 1)
    (k : R) (p : Fin (n+1)) :
    sumNat (n+2) (fun j => (if j % 2 = 0 then (1:R) else -1) *
      natCastR R (chooseNat (n+1) j) * chO v (k - natCastR R j) p) = 0 := by
  have h0 : v 0 = 1 := by simpa [factNat, castN] using hv 0 (Nat.zero_le n)
  have he (j : ℕ) : cut n (E v k * E v (-1)^j) = chO v (k - (j:R)) := by
    induction j with
    | zero => simp [cutE]
    | succ j ih =>
      rw [pow_succ, ← mul_assoc, ← prodCut, ih, cutE, tensor v hv, Nat.cast_succ]
      congr 1
      ring
  have hd : (X : PowerSeries R) ∣ -E v (-1) + 1 := by
    rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply]
    simp [E, h0]
  have hz : coeff p.val (E v k * (-E v (-1) + 1)^(n+1)) = 0 :=
    X_pow_dvd_iff.mp (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hd (n+1)) (E v k)) _ p.isLt
  rw [add_pow, mul_sum, map_sum] at hz
  rw [sums, ← hz]
  apply sum_congr rfl
  intro j _
  rw [castN, castN, bin, ← he, show (if j % 2 = 0 then (1:R) else -1) = (-1:R)^j by
    simp [neg_one_pow_eq_ite, Nat.even_iff]]
  rw [one_pow, mul_one, neg_pow (E v (-1)),
    show (-1 : PowerSeries R)^j = C ((-1:R)^j) by simp,
    show (((n+1).choose j : ℕ) : PowerSeries R) = C ((n+1).choose j : R) by simp]
  unfold cut
  rw [show E v k * (C ((-1:R)^j) * E v (-1)^j * C ((n+1).choose j : R)) =
    E v k * E v (-1)^j * C ((-1:R)^j) * C ((n+1).choose j : R) by ring,
    coeff_mul_C, coeff_mul_C]
  ring

end Shk

open Shk PowerSeries

set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_358938.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A inst
    refine ⟨plus, hh0Mk 0, Quot.lift (fun a : A => hh0Mk (-a)) negEq,
      ?_, ?_, ?_, swap, ?_, ?_, ?_⟩
    · intro x y z
      induction x using Quot.ind with | _ a =>
       induction y using Quot.ind with | _ b =>
        induction z using Quot.ind with | _ c =>
         exact congrArg hh0Mk (add_assoc a b c)
    · intro x y
      induction x using Quot.ind with | _ a =>
       induction y using Quot.ind with | _ b =>
        exact congrArg hh0Mk (add_comm a b)
    · intro x
      induction x using Quot.ind with | _ a =>
        exact ⟨congrArg hh0Mk (zero_add a), congrArg hh0Mk (neg_add_cancel a)⟩
    · intro G ig t ha hm
      refine ⟨Quot.lift t (traceEq t ha hm), fun a => rfl, ?_⟩
      intro f hf q
      induction q using Quot.ind with | _ a => exact hf a
    · intro r s U V
      unfold eulerClassMat matMul
      refine (sumEq r _ (fun i => sumNat s (fun j => V j i * U i j))
        (fun i => sumEq s _ _ (fun j => swap _ _))).trans ?_
      simp only [sums]
      rw [sum_comm]
    · intro r s P Q
      change hh0Mk _ = hh0Mk (sumNat r (fun i => P i i) + sumNat s (fun i => Q i i))
      simp only [sums, sum_range_add]
      apply congrArg hh0Mk
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp [matBlockDiag, mem_range.mp hi]
      · apply sum_congr rfl
        intro i hi
        simp [matBlockDiag]
  · intro R inst n
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, dualProd⟩
    · intro a b c
      rw [← back a, ← back b, ← back c, prodCut, prodCut, prodCut, prodCut, mul_assoc]
    · intro a b
      rw [← back a, ← back b, prodCut, prodCut, mul_comm]
    · intro a
      rw [← back a, ← unitCut, prodCut, one_mul]
    · intro a b c
      funext p
      simp only [truncAdd, truncMul, sums, ← sum_add_distrib]
      apply sum_congr rfl
      intro i hi
      simp only [dif_pos (Nat.le_of_lt_succ (mem_range.mp hi)), mul_add]
    · have hx : (hClass : TruncPoly R n) = cut n X := by
        funext p
        simp [cut, coeff_X, hClass]
      rw [hx, powCut]
      funext p
      simp [cut, coeff_X_pow, truncZero, p.isLt.ne]
    · intro a
      funext p
      unfold mukaiDual
      split <;> simp
  · intro R inst n v hv
    exact ⟨tensor v hv, dualCh v, kos v hv⟩
  · intro R inst v hv k l
    have h0 : v 0 = 1 := by simpa [castN, factNat] using hv 0 (by decide)
    have h1 : v 1 = 1 := by simpa [castN, factNat] using hv 1 (by decide)
    have h2 := hv 2 (by decide)
    have h3 := hv 3 (by decide)
    norm_num [factNat, castN] at h2 h3
    have pair (m : ℕ) (hm : m ≤ 3) (t : TruncPoly R m) :
        mukaiPairing t (chO v k) (chO v l) =
          truncMul (chO v (-k+l)) t ⟨m, Nat.lt_succ_self m⟩ := by
      unfold mukaiPairing
      rw [dualCh, tensor v (fun i hi => hv i (hi.trans hm))]
    intro t1 t2 t3
    rw [pair 1 (by decide) t1, pair 2 (by decide) t2, pair 3 (by decide) t3]
    unfold t1 t2 t3
    norm_num [truncMul, sumNat, chO, power, castN, h0, h1]
    refine ⟨by ring, ?_, ?_⟩
    · linear_combination ((l-k)^2 + 3*(l-k)) * h2
    · linear_combination ((l-k)^3 + 11*(l-k)) * h3 + 6*(l-k)^2 * h2
