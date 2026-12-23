import OMAStatements.S_arxiv_2002_12874
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Module.LinearMap.Rat
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Combinatorics.Enumerative.Catalan.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.RingTheory.Algebraic.Integral
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Derivation.MapCoeffs
import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

-- Candidate differential operator and analytic exclusion lemma from Left to Solve PR 157354.
section
namespace Elizalde.TwoPunctures
variable {K A : Type*} [CommRing K] [CommRing A]
variable (ι : K →+* A) (w p q : A)
inductive Parts : A → Prop
  | wpow (n : ℕ) : Parts (w^n)
  | ppow (n : ℕ) : Parts (p^n)
  | qpow (n : ℕ) : Parts (q^n)
  | add {f g} : Parts f → Parts g → Parts (f+g)
  | scale (a : K) {f} : Parts f → Parts (ι a*f)
variable {ι w p q}
theorem Parts.sub {f g : A} (hf : (Parts ι w p q) f) (hg : (Parts ι w p q) g) : (Parts ι w p q) (f-g) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))
variable (hp : w*p=1) (hq : w*q=q-1)
include hp hq in
theorem parts_w {f : A} (hf : (Parts ι w p q) f) : (Parts ι w p q) (w*f) := by
  induction hf with
  | wpow n => simpa [pow_succ'] using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) (n+1))
  | ppow n =>
    cases n with
    | zero => simpa using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n => simpa [pow_succ', ← mul_assoc, hp] using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) n)
  | qpow n =>
    cases n with
    | zero => simpa using (Parts.wpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n =>
      rw [pow_succ', ← mul_assoc, hq, sub_mul, one_mul, ← pow_succ']
      exact (Parts.qpow (n+1)).sub (Parts.qpow n)
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a
include hp hq in
theorem product_poles : p*q=p+q := by
  linear_combination q*hp - p*hq
include hp hq in
theorem parts_p {f : A} (hf : (Parts ι w p q) f) : (Parts ι w p q) (p*f) := by
  induction hf with
  | wpow n =>
    cases n with
    | zero => simpa using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n =>
      rw [pow_succ', ← mul_assoc, mul_comm p w, hp, one_mul]
      exact Parts.wpow n
  | ppow n => rw [← pow_succ']; exact Parts.ppow _
  | qpow n =>
    induction n with
    | zero => simpa using (Parts.ppow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, product_poles hp hq, add_mul, ← pow_succ']
      exact ih.add (Parts.qpow _)
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a
include hp hq in
theorem parts_q {f : A} (hf : (Parts ι w p q) f) : (Parts ι w p q) (q*f) := by
  induction hf with
  | wpow n =>
    induction n with
    | zero => simpa using (Parts.qpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, mul_comm q w, hq, sub_mul, one_mul]
      exact ih.sub (Parts.wpow _)
  | ppow n =>
    induction n with
    | zero => simpa using (Parts.qpow (ι := ι) (w := w) (p := p) (q := q) 1)
    | succ n ih =>
      rw [pow_succ', ← mul_assoc, mul_comm q p, product_poles hp hq, add_mul, ← pow_succ']
      exact (Parts.ppow _).add ih
  | qpow n => rw [← pow_succ']; exact Parts.qpow _
  | add hf hg ih jh => rw [mul_add]; exact ih.add jh
  | scale a hf ih => rw [mul_left_comm]; exact ih.scale a
private theorem parts_power (a : A) (h : ∀ {b}, (Parts ι w p q) b → (Parts ι w p q) (a*b)) {f : A} (hf : (Parts ι w p q) f) (n : ℕ) :
    (Parts ι w p q) (a^n*f) := by
  induction n with
  | zero => simpa using hf
  | succ n ih => rw [pow_succ', mul_assoc]; exact h ih
include hp hq in
theorem Parts.mul {f g : A} (hf : (Parts ι w p q) f) (hg : (Parts ι w p q) g) : (Parts ι w p q) (f*g) := by
  induction hf with
  | wpow n => exact parts_power _ (parts_w hp hq) hg n
  | ppow n => exact parts_power _ (parts_p hp hq) hg n
  | qpow n => exact parts_power _ (parts_q hp hq) hg n
  | add hf hk ih jh => rw [add_mul]; exact ih.add jh
  | scale a hf ih => rw [mul_assoc]; exact ih.scale a
end Elizalde.TwoPunctures
end

section
noncomputable section
namespace Elizalde.FormalBranch
open PowerSeries
variable {A : Type*} [CommRing A]
def catMap (y : A) : PowerSeries ℕ →+* PowerSeries A :=
  (rescale y).comp ((expand 2 (by decide)).toRingHom.comp (map (Nat.castRingHom A)))
def root (y : A) : PowerSeries A := X * C y * catMap y catalanSeries
theorem catMap_X (y : A) : catMap y X = (X * C y)^2 := by
  simp [catMap, expand_X, rescale_X, mul_comm]
theorem root_eq (y : A) : root y = X*C y*(1+(root y)^2) := by
  have h := congrArg (catMap y) catalanSeries_sq_mul_X_add_one
  simp only [map_add, map_mul, map_pow, map_one, catMap_X] at h
  unfold root
  linear_combination -(X*C y)*h
def mark (q : A) : PowerSeries A := 1 + X * C q
def imark (q : A) : PowerSeries A := invOfUnit (mark q) 1
def boundary (q : A) : PowerSeries A := 1 - imark q
theorem mark_mul (q : A) : mark q * imark q = 1 := by
  apply mul_invOfUnit
  simp [mark]
theorem imark_cc (q : A) : constantCoeff (imark q) = 1 := by
  have h := congrArg constantCoeff (mark_mul q)
  simpa [mark] using h
def den (q y : A) : PowerSeries A :=
  1 - boundary q * C y - 2 * X * C y * imark q * root y
def pole (q y : A) : PowerSeries A := invOfUnit (den q y) 1
theorem den_mul (q y : A) : den q y * pole q y = 1 := by
  apply mul_invOfUnit
  simp [den, boundary, imark_cc]
def bulkDen (y : A) : PowerSeries A := 1 - 2 * X * C y
def bulkPole (y : A) : PowerSeries A := invOfUnit (bulkDen y) 1
theorem bulk_mul (y : A) : bulkDen y * bulkPole y = 1 := by
  apply mul_invOfUnit
  simp [bulkDen]
def returns (q y : A) (h : ℕ) := (root y)^h * pole q y
def constantSource (q y : A) (h : ℕ) :=
  (1+boundary q*(1-2*X)*C y*returns q y h)*bulkPole y
end Elizalde.FormalBranch
end
end

section
noncomputable section
namespace Elizalde.Resolvent
variable {K : Type*} [Field K] [CharZero K]
def shift (s : K) := 1-1/s
def line (z s : K) (f : ℕ → K) : ℕ → K
  | 0 => shift s * f 0 + (2*z/s) * f 1
  | h+1 => z * (f h + f (h+2))
def delta (h : ℕ) : K := if h=0 then 1 else 0
def ret (z s w r : K) (h : ℕ) : K :=
  r^h/(w-shift s-2*z/s*r)
def free (z s w r : K) (h : ℕ) : K :=
  (1+shift s*(1-2*z)*ret z s w r h)/(w-2*z)
theorem root_identity {z w A : K} (hz : z ≠ 0) (hA : A^2=w^2-4*z^2) :
    let r := (w-A)/(2*z)
    z*r^2-w*r+z = 0 := by
  dsimp
  field_simp
  linear_combination hA
theorem return_denominator {z s w A : K} (hs : s≠0) (hz : z≠0) :
    s*(w-shift s-2*z/s*((w-A)/(2*z))) = A+(s-1)*(w-1) := by
  unfold shift
  field_simp
  ring
theorem ret_equation {z s w r : K} (hr : z*r^2-w*r+z=0)
    (hd : w-shift s-2*z/s*r ≠ 0) (h : ℕ) :
    w * ret z s w r h - line z s (ret z s w r) h = delta h := by
  cases h with
  | zero =>
    simp only [ret, line, delta, pow_zero, pow_one, if_true]
    calc
      _ = (w-shift s-2*z/s*r)/(w-shift s-2*z/s*r) := by ring
      _ = 1 := div_self hd
  | succ h =>
    simp only [ret, line, delta, Nat.succ_ne_zero, if_false, pow_succ]
    linear_combination -(r^h/(w-shift s-2*z/s*r))*hr
theorem free_equation {z s w r : K} (hs : s ≠ 0) (hw : w-2*z ≠ 0)
    (hr : z*r^2-w*r+z=0) (hd : w-shift s-2*z/s*r ≠ 0) (h : ℕ) :
    w * free z s w r h - line z s (free z s w r) h = 1 := by
  have hret := ret_equation hr hd h
  cases h with
  | zero =>
    simp only [line, delta, if_true] at hret
    simp only [free, line]
    field_simp [hw] at *
    unfold shift at *
    field_simp [hs] at *
    linear_combination (s-1)*(1-2*z)*hret
  | succ h =>
    simp only [line, delta, Nat.succ_ne_zero, if_false] at hret
    simp only [free, line]
    field_simp [hw]
    linear_combination shift s*(1-2*z)*hret
private theorem line_pair (z s a b : K) (f g : ℕ → K) (h : ℕ) :
    line z s (fun k => a*f k-b*g k) h = a*line z s f h-b*line z s g h := by
  cases h <;> simp only [line] <;> ring
def plane (z s : K) (B : ℕ → ℕ → K) (c d : ℕ) : K :=
  line z s (fun u => B u d) c + line z s (fun v => B c v) d
theorem convolution_equation
    (z s w v : K) (hwv : w+v=1) (U F T G : ℕ → K)
    (hU : ∀ h, w*U h-line z s U h=1) (hF : ∀ h, w*F h-line z s F h=delta h)
    (hT : ∀ h, v*T h-line z s T h=1) (hG : ∀ h, v*G h-line z s G h=delta h)
    (c d : ℕ) :
    let B := fun i j => U i * G j-F i*T j
    B c d - plane z s B c d = G d - delta c*T d + U c*delta d - F c := by
  dsimp only
  unfold plane
  have hx : (fun u => U u*G d-F u*T d) = (fun u => G d*U u-T d*F u) := by
    funext u; ring
  rw [hx, line_pair, line_pair]
  linear_combination G d*(hU c)-T d*(hF c)+U c*(hG d)-F c*(hT d) -
    (U c*G d-F c*T d)*hwv
end Elizalde.Resolvent
end
end

section
noncomputable section
namespace Elizalde.FormalBranch
open PowerSeries
variable {A K : Type*} [CommRing A] [Field K]
theorem root_at (e : PowerSeries A →+* K) (y : A) (w : K) (hw : w*e (C y)=1) :
    e X * (e (root y))^2 - w * e (root y) + e X = 0 := by
  have h := congrArg e (root_eq y)
  simp only [map_mul, map_pow, map_add, map_one] at h
  linear_combination -w*h - e X*(1+e (root y)^2)*hw
theorem mark_at (e : PowerSeries A →+* K) (q : A) : e (mark q) * e (imark q) = 1 := by
  simpa only [map_mul, map_one] using congrArg e (mark_mul q)
theorem imark_at (e : PowerSeries A →+* K) (q : A) :
    e (imark q) = (e (mark q))⁻¹ := by
  exact (eq_inv_of_mul_eq_one_right (mark_at e q))
theorem den_at (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1) :
    w*e (den q y) = w - Resolvent.shift (e (mark q)) -
      2*e X/e (mark q)*e (root y) := by
  simp only [den, boundary, map_sub, map_mul, map_ofNat, map_one, imark_at, Resolvent.shift,
    div_eq_mul_inv]
  linear_combination (-(1-(e (mark q))⁻¹)-2*e X*(e (mark q))⁻¹*e (root y))*hw
theorem value_ret (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1) (h : ℕ) :
    e (C y * returns q y h) = Resolvent.ret (e X) (e (mark q)) w (e (root y)) h := by
  have hprod : e (den q y) * e (pole q y) = 1 := by
    simpa only [map_mul, map_one] using congrArg e (den_mul q y)
  have hw0 : w ≠ 0 := left_ne_zero_of_mul_eq_one hw
  have hd0 : e (den q y) ≠ 0 := left_ne_zero_of_mul_eq_one hprod
  rw [Resolvent.ret, ← den_at e q y w hw, eq_div_iff (mul_ne_zero hw0 hd0)]
  simp only [returns, map_mul, map_pow]
  calc
    _ = (e (root y))^h * ((w*e (C y)) * (e (den q y)*e (pole q y))) := by ring
    _ = _ := by rw [hw, hprod]; ring
theorem value_constant (e : PowerSeries A →+* K) (q y : A) (w : K) (hw : w*e (C y)=1)
    (h : ℕ) : e (C y * constantSource q y h) =
      Resolvent.free (e X) (e (mark q)) w (e (root y)) h := by
  have hb : e (bulkDen y) * e (bulkPole y) = 1 := by
    simpa only [map_mul, map_one] using congrArg e (bulk_mul y)
  have hb' : w * e (bulkDen y) = w - 2*e X := by
    simp only [bulkDen, map_sub, map_one, map_mul, map_ofNat]
    linear_combination -2*e X*hw
  have hret := value_ret e q y w hw h
  rw [map_mul] at hret
  have hscalar : e (C y) * e (bulkPole y) = (w - 2*e X)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    rw [← hb']
    calc
      _ = (w*e (C y))*(e (bulkDen y)*e (bulkPole y)) := by ring
      _ = 1 := by rw [hw, hb]; ring
  simp only [constantSource, map_mul, map_add, map_sub, map_one, map_ofNat,
    Resolvent.free, Resolvent.shift, boundary, imark_at, div_eq_mul_inv]
  rw [← hscalar, ← hret]
  ring
theorem base_return {R : Type*} [CommRing R] (a : A →+* R) (q y : A) (hy : a y = 0) (h : ℕ) :
    PowerSeries.map a (returns q y h) = if h=0 then 1 else 0 := by
  have hr : PowerSeries.map a (root y) = 0 := by
    simp [root, hy]
  have hd : PowerSeries.map a (den q y) = 1 := by simp [den, hy]
  have hp := congrArg (PowerSeries.map a) (den_mul q y)
  simp only [map_mul, hd, one_mul, map_one] at hp
  cases h <;> simp [returns, hr, hp]
theorem base_constant {R : Type*} [CommRing R] (a : A →+* R) (q y : A) (hy : a y = 0) (h : ℕ) :
    PowerSeries.map a (constantSource q y h) = 1 := by
  have hd : PowerSeries.map a (bulkDen y) = 1 := by simp [bulkDen, hy]
  have hp := congrArg (PowerSeries.map a) (bulk_mul y)
  simp only [map_mul, hd, one_mul, map_one] at hp
  simp [constantSource, hy, hp]
end Elizalde.FormalBranch
end
end

section
noncomputable section
namespace Elizalde.FormalContour
open HahnSeries
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K]
def residue : LaurentSeries K →ₗ[K] K := HahnSeries.coeff.linearMap (-1 : ℤ)
theorem residue_exact (f : LaurentSeries K) : residue (LaurentSeries.derivative K f) = 0 := by
  change (LaurentSeries.derivative K f).coeff (-1) = 0
  simp [LaurentSeries.derivative]
theorem residue_resolvent (j k : ℕ) :
    residue (single (-(j : ℤ)-1) (1 : K) *
      (((PowerSeries.invOneSubPow K (k+1)).val : PowerSeries K) : LaurentSeries K)) =
      ((j+k).choose j : K) := by
  change (_ * _ : LaurentSeries K).coeff (-1) = _
  rw [coeff_single_mul, show (-1 : ℤ)-(-(j : ℤ)-1) = (j : ℤ) by omega, one_mul,
    LaurentSeries.coeff_coe_powerSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose,
    PowerSeries.coeff_mk, Nat.add_comm k j, Nat.choose_symm_add]
def integrate (F : PowerSeries (LaurentSeries K)) : PowerSeries K :=
  PowerSeries.mk fun n => residue (PowerSeries.coeff n F)
def innerDerivative (F : PowerSeries (LaurentSeries K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.mk fun n => LaurentSeries.derivative K (PowerSeries.coeff n F)
theorem integrate_exact (F : PowerSeries (LaurentSeries K)) : integrate (innerDerivative F) = 0 := by
  ext n
  simp only [integrate, innerDerivative, PowerSeries.coeff_mk, residue_exact, map_zero]
theorem integrate_derivative (F : PowerSeries (LaurentSeries K)) :
    integrate (PowerSeries.derivative (LaurentSeries K) F) =
      PowerSeries.derivative K (integrate F) := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_derivative]
  simpa only [Nat.cast_succ, nsmul_eq_mul, mul_comm] using
    (map_nsmul (residue (K := K)) (n+1) (PowerSeries.coeff (n+1) F))
theorem integrate_iterate (i : ℕ) (F : PowerSeries (LaurentSeries K)) :
    integrate ((PowerSeries.derivative (LaurentSeries K))^[i] F) =
      (PowerSeries.derivative K)^[i] (integrate F) := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', integrate_derivative, ih]
theorem integrate_scalar_mul (A : PowerSeries K) (F : PowerSeries (LaurentSeries K)) :
    integrate (PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) A * F) = A * integrate F := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_map,
    map_sum]
  apply Finset.sum_congr rfl
  intro p _
  exact HahnSeries.coeff_single_zero_mul
theorem annihilates_residue {ι : Type*} (I : Finset ι) (ord : ι → ℕ)
    (A : ι → PowerSeries K) (F G : PowerSeries (LaurentSeries K))
    (cert : (∑ i ∈ I, PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) (A i) *
      (PowerSeries.derivative (LaurentSeries K))^[ord i] F) = innerDerivative G) :
    (∑ i ∈ I, A i * (PowerSeries.derivative K)^[ord i] (integrate F)) = 0 := by
  have h := congrArg integrate cert
  rw [integrate_exact] at h
  have hsum (s : Finset ι) (f : ι → PowerSeries (LaurentSeries K)) :
      integrate (∑ j ∈ s, f j) = ∑ j ∈ s, integrate (f j) := by
    ext n
    simp [integrate]
  rw [hsum I (fun i => PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) (A i) *
    (PowerSeries.derivative (LaurentSeries K))^[ord i] F)] at h
  simpa only [integrate_scalar_mul, integrate_iterate] using h
end Elizalde.FormalContour
end
end

section
noncomputable section
namespace Elizalde.ContourPair
open Elizalde.FormalContour HahnSeries
variable {K : Type*} [Field K]
def wl : LaurentSeries K := single (-1 : ℤ) 1
def yr : PowerSeries K := (PowerSeries.invOneSubPow K 1).val
def wr : LaurentSeries K := (yr : PowerSeries K)
def leftHom : Polynomial K →+* LaurentSeries K := Polynomial.eval₂RingHom HahnSeries.C wl
def rightHom : Polynomial K →+* LaurentSeries K :=
  (ofPowerSeries ℤ K).comp (Polynomial.eval₂RingHom PowerSeries.C yr)
def left (p : Polynomial K) := wl * leftHom p
def right (p : Polynomial K) := wr * rightHom p
def pairing (p q : Polynomial K) := residue (left p * right q)
theorem wl_pow (n : ℕ) : (wl : LaurentSeries K)^(n+1) = single (-(n : ℤ)-1) 1 := by
  rw [wl, single_pow, one_pow]
  have h : (n+1) • (-1 : ℤ) = -(n : ℤ)-1 := by
    rw [nsmul_eq_mul]
    push_cast
    ring
  rw [h]
theorem yr_pow (n : ℕ) : (yr : PowerSeries K)^n = (PowerSeries.invOneSubPow K n).val := by
  simp [yr, PowerSeries.invOneSubPow_eq_inv_one_sub_pow]
theorem wr_pow (n : ℕ) : (wr : LaurentSeries K)^n =
    ((PowerSeries.invOneSubPow K n).val : PowerSeries K) := by
  change (ofPowerSeries ℤ K yr)^n = ofPowerSeries ℤ K _
  rw [← map_pow, yr_pow]
theorem left_monomial (n : ℕ) (a : K) : left (Polynomial.monomial n a) =
    HahnSeries.C a * (wl : LaurentSeries K)^(n+1) := by
  unfold left leftHom
  rw [Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial, pow_succ]
  ring
theorem right_monomial (n : ℕ) (a : K) : right (Polynomial.monomial n a) =
    HahnSeries.C a * (wr : LaurentSeries K)^(n+1) := by
  unfold right rightHom
  rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_monomial,
    map_mul, map_pow, ofPowerSeries_C, pow_succ]
  change wr * (HahnSeries.C a * wr ^ n) = _
  ring
theorem pair_monomials (j k : ℕ) (a b : K) :
    pairing (Polynomial.monomial j a) (Polynomial.monomial k b) =
      (a*b) * ((j+k).choose j : K) := by
  unfold pairing
  rw [left_monomial, right_monomial]
  rw [show (HahnSeries.C a * wl ^ (j+1)) * (HahnSeries.C b * wr ^ (k+1)) =
    HahnSeries.C (a*b) * (wl^(j+1) * wr^(k+1)) by rw [map_mul]; ring]
  rw [wl_pow, wr_pow]
  change ((single (0 : ℤ) (a*b)) * _ : LaurentSeries K).coeff (-1) = _
  rw [HahnSeries.coeff_single_zero_mul]
  exact congrArg (fun x : K => a*b*x) (residue_resolvent j k)
theorem pair_add_left (p q r : Polynomial K) :
    pairing (p+q) r = pairing p r + pairing q r := by
  simp [pairing, left, mul_add, add_mul]
theorem pair_add_right (p q r : Polynomial K) :
    pairing p (q+r) = pairing p q + pairing p r := by
  simp [pairing, right, mul_add]
theorem pair_comm (p q : Polynomial K) : pairing p q = pairing q p := by
  induction p using Polynomial.induction_on' with
  | add p r hp hr => rw [pair_add_left, pair_add_right, hp, hr]
  | monomial j a =>
    induction q using Polynomial.induction_on' with
    | add q r hq hr => rw [pair_add_right, pair_add_left, hq, hr]
    | monomial k b => rw [pair_monomials, pair_monomials, mul_comm a b,
        Nat.choose_symm_add, Nat.add_comm j k]
theorem residue_right (p : Polynomial K) : residue (right p) = 0 := by
  change ((ofPowerSeries ℤ K yr) * (ofPowerSeries ℤ K _) : LaurentSeries K).coeff (-1) = 0
  rw [← map_mul]
  exact (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))
theorem residue_left (p : Polynomial K) : residue (left p) = p.coeff 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa only [left, map_add, mul_add, Polynomial.coeff_add] using congrArg₂ (·+·) hp hq
  | monomial n a =>
    rw [left_monomial, wl_pow]
    change ((single (0 : ℤ) a) * _ : LaurentSeries K).coeff (-1) = _
    rw [HahnSeries.coeff_single_zero_mul, HahnSeries.coeff_single, Polynomial.coeff_monomial]
    split_ifs <;> simp_all
    omega
end Elizalde.ContourPair
end
end

section
noncomputable section
namespace Elizalde.ContourPair
open Elizalde.FormalContour
variable {K : Type*} [Field K]
def lefts (p : PowerSeries (Polynomial K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C wl * PowerSeries.map leftHom p
def rights (p : PowerSeries (Polynomial K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.C wr * PowerSeries.map rightHom p
theorem coeff_lefts (p : PowerSeries (Polynomial K)) (n : ℕ) :
    PowerSeries.coeff n (lefts p) = left (PowerSeries.coeff n p) := by
  simp only [lefts, left, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
theorem coeff_rights (p : PowerSeries (Polynomial K)) (n : ℕ) :
    PowerSeries.coeff n (rights p) = right (PowerSeries.coeff n p) := by
  simp only [rights, right, PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
theorem integrate_lefts (p : PowerSeries (Polynomial K)) :
    integrate (lefts p) = PowerSeries.map (Polynomial.evalRingHom 0) p := by
  ext n
  simp [integrate, coeff_lefts, residue_left, Polynomial.coeff_zero_eq_eval_zero]
theorem integrate_rights (p : PowerSeries (Polynomial K)) : integrate (rights p) = 0 := by
  ext n
  simp [integrate, coeff_rights, residue_right]
theorem integral_product (p q : PowerSeries (Polynomial K)) :
    integrate (lefts p * rights q) = integrate (lefts q * rights p) := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk, PowerSeries.coeff_mul, coeff_lefts,
    coeff_rights, map_sum]
  let f (a b : PowerSeries (Polynomial K)) (i j : ℕ) :=
    pairing (PowerSeries.coeff i a) (PowerSeries.coeff j b)
  change (∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f p q x.1 x.2) =
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal n, f q p x.1 x.2
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f p q) n,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (f q p) n,
    ← Finset.sum_range_reflect (fun i => f p q i (n-i)) (n+1)]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' := Finset.mem_range.mp hi
  simp only [Nat.add_sub_cancel]
  rw [show n-(n-i)=i by omega]
  exact pair_comm _ _
end Elizalde.ContourPair
end
end

section
noncomputable section
namespace Elizalde.PhysicalPeriod
open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair
variable {K : Type*} [Field K]
def retP (x : K) (h : ℕ) := returns (Polynomial.C x) Polynomial.X h
def freeP (x : K) (h : ℕ) := constantSource (Polynomial.C x) Polynomial.X h
def kernel (x : K) (h j : ℕ) : PowerSeries (LaurentSeries K) :=
  lefts (freeP x h) * rights (retP x j) - lefts (retP x h) * rights (freeP x j)
theorem integrate_sub (f g : PowerSeries (LaurentSeries K)) :
    integrate (f-g) = integrate f - integrate g := by
  ext n
  simp [integrate]
theorem physical_skew (x : K) (h j : ℕ) :
    integrate (kernel x h j) = -integrate (kernel x j h) := by
  simp only [kernel, integrate_sub]
  rw [integral_product (freeP x h) (retP x j), integral_product (retP x h) (freeP x j)]
  abel
theorem physical_diagonal (x : K) (h : ℕ) : integrate (kernel x h h) = 0 := by
  rw [kernel, integrate_sub, integral_product, sub_self]
theorem left_ret (x : K) (h : ℕ) :
    integrate (lefts (retP x h)) = if h=0 then 1 else 0 := by
  rw [integrate_lefts]
  apply base_return
  simp
theorem left_free (x : K) (h : ℕ) :
    integrate (lefts (freeP x h)) = 1 := by
  rw [integrate_lefts]
  apply base_constant
  simp
theorem local_coords : (HahnSeries.single (1 : ℤ) (1 : K)) * wl = 1 ∧
    (1-HahnSeries.single (1 : ℤ) (1 : K)) * wr = 1 := by
  constructor
  · simp [wl]
  · rw [← PowerSeries.coe_X]
    change (1-(HahnSeries.ofPowerSeries ℤ K) PowerSeries.X) *
      (HahnSeries.ofPowerSeries ℤ K) yr = 1
    rw [← map_one (HahnSeries.ofPowerSeries ℤ K), ← map_sub, ← map_mul]
    congr 1
    have hu := (PowerSeries.invOneSubPow K 1).inv_val
    rw [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] at hu
    exact hu
end Elizalde.PhysicalPeriod
end
end

section
noncomputable section
namespace Elizalde.ThreeResidues
open HahnSeries Elizalde.FormalContour Elizalde.ContourPair Elizalde.TwoPunctures
variable {K : Type*} [Field K]
abbrev Triple (k : Type*) [Field k] := LaurentSeries k × LaurentSeries k × LaurentSeries k
def t : LaurentSeries K := single (1 : ℤ) 1
def diag : K →+* Triple K := HahnSeries.C.prod (HahnSeries.C.prod HahnSeries.C)
def W : Triple K := (t, 1-t, wl)
def P : Triple K := (wl, wr, t)
def Q : Triple K := (wr, wl, -t*wr)
def defect (a : Triple K) : K := residue a.1 - residue a.2.1 - a.2.2.coeff 1
private theorem res_regular (f : PowerSeries K) : residue (ofPowerSeries ℤ K f) = 0 :=
  (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))
private theorem t_eq : (t : LaurentSeries K) = ofPowerSeries ℤ K PowerSeries.X :=
  PowerSeries.coe_X.symm
private theorem w_succ (n : ℕ) : (t : LaurentSeries K)^(n+1) = single ((n : ℤ)+1) 1 := by
  simp [t, single_pow]
private theorem res_wpow (n : ℕ) : defect ((W : Triple K)^n) = 0 := by
  change residue (t^n) - residue ((1-t)^n) - (wl^n : LaurentSeries K).coeff 1 = 0
  have h1 : residue ((t : LaurentSeries K)^n) = 0 := by
    rw [t_eq, ← map_pow, res_regular]
  have h2 : residue ((1-t : LaurentSeries K)^n) = 0 := by
    rw [t_eq, ← map_one (ofPowerSeries ℤ K), ← map_sub, ← map_pow, res_regular]
  rw [h1, h2]
  cases n with
  | zero => simp
  | succ n => rw [wl_pow, coeff_single, if_neg (by omega)]; simp
private theorem res_wrpow (n : ℕ) : residue ((wr : LaurentSeries K)^n)=0 := by
  rw [wr_pow]; apply res_regular
private theorem res_ppow (n : ℕ) : defect ((P : Triple K)^n) = 0 := by
  change residue (wl^n) - residue (wr^n) - (t^n : LaurentSeries K).coeff 1 = 0
  rw [res_wrpow]
  cases n with
  | zero => simp [residue]
  | succ n =>
    rw [wl_pow, w_succ]
    change (single (-(n : ℤ)-1) (1 : K)).coeff (-1) - 0 - (single ((n : ℤ)+1) (1 : K)).coeff 1 = 0
    rw [coeff_single, coeff_single]
    by_cases hn : n = 0
    · subst n; simp
    · rw [if_neg (by omega), if_neg (by omega)]; simp
private theorem q_inf (n : ℕ) : ((-t*wr : LaurentSeries K)^(n+1)).coeff 1 =
    if n=0 then -1 else 0 := by
  rw [show (-t*wr : LaurentSeries K) = t*(-wr) by ring, mul_pow, w_succ, coeff_single_mul, one_mul]
  cases n with
  | zero =>
    simp only [Nat.cast_zero, zero_add, sub_self, pow_one, if_true]
    change -((ofPowerSeries ℤ K yr).coeff 0) = -1
    congr 1
    rw [← Int.natCast_zero, LaurentSeries.coeff_coe_powerSeries]
    change PowerSeries.coeff 0 (PowerSeries.invOneSubPow K (0+1)).val = 1
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk]
    simp
  | succ n =>
    change ((-(ofPowerSeries ℤ K yr))^(n+2)).coeff _ = _
    rw [← map_neg, ← map_pow]
    exact (PowerSeries.coeff_coe _ _).trans (if_pos (by push_cast; omega))
private theorem res_qpow (n : ℕ) : defect ((Q : Triple K)^n) = 0 := by
  change residue (wr^n) - residue (wl^n) - ((-t*wr : LaurentSeries K)^n).coeff 1 = 0
  rw [res_wrpow]
  cases n with
  | zero => simp [residue]
  | succ n =>
    rw [q_inf, wl_pow]
    change 0 - (single (-(n : ℤ)-1) (1 : K)).coeff (-1) - _ = 0
    rw [coeff_single]
    by_cases hn : n = 0
    · subst n; simp
    · rw [if_neg (by omega), if_neg hn]; simp
theorem defect_zero {a : Triple K} (h : Parts diag W P Q a) : defect a = 0 := by
  induction h with
  | wpow n => exact res_wpow n
  | ppow n => exact res_ppow n
  | qpow n => exact res_qpow n
  | add hu hv ih jh =>
    unfold defect at *
    change residue (_+_) - residue (_+_) - ((_+_ : LaurentSeries K).coeff 1) = 0
    rw [map_add, map_add, coeff_add]
    linear_combination ih+jh
  | @scale a f hu ih =>
    unfold defect at *
    change (single (0 : ℤ) a * _ : LaurentSeries K).coeff (-1) -
      (single (0 : ℤ) a * _ : LaurentSeries K).coeff (-1) -
      (single (0 : ℤ) a * _ : LaurentSeries K).coeff 1 = 0
    simp only [coeff_single_zero_mul]
    change f.1.coeff (-1) - f.2.1.coeff (-1) - f.2.2.coeff 1 = (0 : K) at ih
    linear_combination a*ih
theorem wp : (W : Triple K)*P=1 := by
  have hc := PhysicalPeriod.local_coords (K := K)
  apply Prod.ext
  · exact hc.1
  · apply Prod.ext
    · exact hc.2
    · exact (mul_comm _ _).trans hc.1
theorem wq : (W : Triple K)*Q=Q-1 := by
  have hc := PhysicalPeriod.local_coords (K := K)
  change t*wl=1 ∧ (1-t)*wr=1 at hc
  apply Prod.ext
  · change t*wr=wr-1
    linear_combination -hc.2
  · apply Prod.ext
    · change (1-t)*wl=wl-1
      linear_combination -hc.1
    · change wl*(-t*wr)= -t*wr-1
      linear_combination -(wr : LaurentSeries K)*hc.1 - hc.2
def supported (k : Type*) [Field k] : Subring (Triple k) where
  carrier := {a | Parts diag W P Q a}
  zero_mem' := by simpa using (Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple k)) 0).scale (0:k)
  one_mem' := by simpa using (Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple k)) 0)
  add_mem' := Parts.add
  neg_mem' := fun {f} hf => by simpa using hf.scale (-1 : k)
  mul_mem' := Parts.mul wp wq
def expansion (i : Fin 3) : supported K →+* LaurentSeries K :=
  (match i with
  | 0 => RingHom.fst _ _
  | 1 => (RingHom.fst _ _).comp (RingHom.snd _ _)
  | 2 => (RingHom.snd _ _).comp (RingHom.snd _ _)).comp (supported K).subtype
def infinityCoeff (f : PowerSeries (LaurentSeries K)) : PowerSeries K :=
  PowerSeries.mk fun n => (PowerSeries.coeff n f).coeff 1
theorem reflection (f : PowerSeries (supported K)) :
    integrate (PowerSeries.map (expansion 1) f) = integrate (PowerSeries.map (expansion 0) f) -
      infinityCoeff (PowerSeries.map (expansion 2) f) := by
  ext n
  simp only [integrate, infinityCoeff, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_map]
  have h := defect_zero (PowerSeries.coeff n f).property
  change residue (PowerSeries.coeff n f).val.2.1 = residue (PowerSeries.coeff n f).val.1 -
    (PowerSeries.coeff n f).val.2.2.coeff 1
  unfold defect at h
  linear_combination -h
end Elizalde.ThreeResidues
end
end

section
namespace Elizalde.RawCharacters
variable {A : Type*} [CommRing A]
def p (c h w : A) := w^2-h^2-c^2*(1-w)^2
def gOne (c h w a : A) := c*w*(1-w) - (w^2-h^2) + (w-c*(1-w))*a
def symNumerator (c h w a b : A) :=
  let v := 1-w
  (h*(b+c*w)-gOne c h v b)*(v-h)*p c h w +
  (h*(a+c*v)-gOne c h w a)*(w-h)*p c h v +
  c*(1-h)*(v-w)*(gOne c h w a*(b+c*w)-gOne c h v b*(a+c*v))
def evenNum (c h w : A) := symNumerator c h w 0 0
def oddNum (c h w : A) :=
  let v := 1-w
  (h-(v-c*w))*(v-h)*p c h w +
    c*(1-h)*(v-w)*(gOne c h w 0-(v-c*w)*c*v)
def mixedNum (c h w : A) := c*(1-h)*(1-2*w)*(1+c)*(2*w-1)
theorem character_decomposition (c h w a b : A) :
    symNumerator c h w a b = evenNum c h w + a*oddNum c h (1-w) +
      b*oddNum c h w + a*b*mixedNum c h w := by
  unfold evenNum symNumerator oddNum mixedNum gOne p
  ring
def affineSlope (c h : A) := (c+1)*(c^2-2*c*h-2*c+1)
def affine (c h w : A) :=
  -c^3+2*c^2*h+c^2+c*h+h + affineSlope c h*w
theorem even_partial (c h w : A) :
    (1+c^2)*evenNum c h w =
      (w-h)*(1-w-h)*(affine c h w*p c h (1-w) + affine c h (1-w)*p c h w) := by
  unfold evenNum symNumerator gOne p affine affineSlope
  ring
def oddLead (c : A) := (c-1)*(c+1)^2
def oddCubic (c h w : A) :=
  -(h-1)*(c^2-c*h+h^2-h) + w*((h-1)*(2*c^2-3*c*h+c-3*h+1) +
    w*(-(c+1)*(c^2+c*h-c+3*h-2) + w*oddLead c))
theorem odd_endpoint (c h w : A) :
    oddNum c h w = (w-h)*oddCubic c h w := by
  unfold oddNum oddCubic oddLead gOne p
  ring
def correction (c h w : A) :=
  -(h-1)*(c^2*h-c^2-2*c+h-3) + w*(-2*(c+1)*(3*h-4) +
    w*(-(c+1)*(2*c^2*h-3*c^2-2*h+7)-w*2*oddLead c))
def conic (c h w : A) :=
  -(c+1)*(1-2*w)*(1-w)*(1-w+h)*((1-c^2)*(w+h)+2*c^2)
theorem odd_regular_correction (c h w : A) :
    (1-w+h)*(1+c^2)*(1-h)*oddCubic c h w - conic c h w*p c h (1-w) =
      (1-w+h)*correction c h w*p c h w := by
  unfold oddCubic conic correction oddLead p
  ring
theorem affine_trace (c h : A) :
    affineSlope c h*(c-1) = (1-c^2)*(2*(-c^2+c*h+c-1)+(1+c^2)) := by
  unfold affineSlope
  ring
theorem infinity_leading (c : A) : oddLead c*(c-1) = (1-c^2)^2 := by
  unfold oddLead
  ring
section Field
variable {F : Type*} [Field F]
def original (c h w a b : F) :=
  let v := 1-w
  let f := (w-a)/h/(a-c*v)
  let g := 1/(b-c*w)
  (1+c*(1-h)*f)/(w-h)*g - f*((1+c*(1-h)*g)/(v-h))
private theorem zero_entry (c h w a : F) (ha : a^2 = w^2-h^2) (hp : p c h w ≠ 0) :
    1/(a-c*(1-w)) = (a+c*(1-w))/p c h w := by
  have he : (a-c*(1-w))*(a+c*(1-w)) = p c h w := by
    unfold p
    linear_combination ha
  have hn : a-c*(1-w)≠0 := left_ne_zero_of_mul (he ▸ hp)
  field_simp
  linear_combination -he
private theorem one_entry (c h w a : F) (ha : a^2 = w^2-h^2) (hh : h≠0) (hp : p c h w ≠ 0) :
    (w-a)/h/(a-c*(1-w)) = gOne c h w a/(h*p c h w) := by
  rw [div_eq_mul_one_div ((w-a)/h), zero_entry c h w a ha hp]
  unfold gOne
  field_simp
  linear_combination (norm := ring_nf) -ha
theorem original_symmetrized (c h w a b : F)
    (ha : a^2 = w^2-h^2) (hb : b^2 = (1-w)^2-h^2)
    (hh : h≠0) (hw : w-h≠0) (hv : 1-w-h≠0)
    (hp : p c h w ≠ 0) (hq : p c h (1-w)≠0) :
    (original c h w a b + original c h (1-w) b a) *
      (h*(w-h)*(1-w-h)*p c h w*p c h (1-w)) = symNumerator c h w a b := by
  have hz := zero_entry c h (1-w) b hb hq
  simp only [sub_sub_cancel] at hz
  have hf := one_entry c h (1-w) b hb hh hq
  simp only [sub_sub_cancel] at hf
  simp only [original, sub_sub_cancel, one_entry c h w a ha hh hp, zero_entry c h w a ha hp,
    hz, hf, symNumerator]
  field_simp
  ring
def evenValue (c h w : F) :=
  (affine c h w/p c h w + affine c h (1-w)/p c h (1-w))/(1+c^2)
def oddValue (c h w b : F) := b*oddCubic c h w/((1-w-h)*p c h w*p c h (1-w))
def mixedValue (c h w a b : F) :=
  a*b*mixedNum c h w/((w-h)*(1-w-h)*p c h w*p c h (1-w))
theorem original_components (c h w a b : F)
    (ha : a^2 = w^2-h^2) (hb : b^2 = (1-w)^2-h^2)
    (hh : h≠0) (hw : w-h≠0) (hv : 1-w-h≠0)
    (hp : p c h w ≠ 0) (hq : p c h (1-w)≠0) (hc : 1+c^2≠0) :
    h*(original c h w a b + original c h (1-w) b a) =
      evenValue c h w + oddValue c h w b + oddValue c h (1-w) a + mixedValue c h w a b := by
  let d := (w-h)*(1-w-h)*p c h w*p c h (1-w)
  have hd : d≠0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hw hv) hp) hq
  have ho := original_symmetrized c h w a b ha hb hh hw hv hp hq
  have hcO : h*(original c h w a b + original c h (1-w) b a)*d = symNumerator c h w a b := by
    convert ho using 1
    dsimp [d]
    ring
  have hr : evenValue c h w*d=evenNum c h w := by
    have he := even_partial c h w
    dsimp only [evenValue,d]
    field_simp
    linear_combination (norm := ring_nf) -he
  have hx : oddValue c h w b*d=b*oddNum c h w := by
    dsimp only [oddValue,d]
    rw [odd_endpoint]
    field_simp
  have hvx : oddValue c h (1-w) a*d=a*oddNum c h (1-w) := by
    dsimp only [oddValue,d]
    rw [odd_endpoint]
    simp only [sub_sub_cancel]
    field_simp
  have hm : mixedValue c h w a b*d=a*b*mixedNum c h w := by
    exact div_mul_cancel₀ _ hd
  apply mul_right_cancel₀ hd
  rw [hcO,add_mul,add_mul,add_mul,hr,hx,hvx,hm,character_decomposition]
  ring
end Field
end Elizalde.RawCharacters
end

section
noncomputable section
namespace Elizalde.CharacterReflection
open PowerSeries Elizalde.ThreeResidues Elizalde.FormalBranch Elizalde.RawCharacters
variable {A B : Type*} [CommRing A] [CommRing B]
def reversedCubic (c h p : A) :=
  oddLead c + p*(-(c+1)*(c^2+c*h-c+3*h-2) +
  p*((h-1)*(2*c^2-3*c*h+c-3*h+1) + p*(-(h-1)*(c^2-c*h+h^2-h))))
theorem cubic_identity (c h w p q : A) (hp : w*p=1) (hq : (1-w)*q=1) :
    p^2*q^2*oddCubic c h w = (q^2-q)*reversedCubic c h p := by
  have hr : q^2-q=w*q^2 := by linear_combination q*hq
  have hv : p^3*oddCubic c h w=reversedCubic c h p := by
    unfold oddCubic reversedCubic
    linear_combination (p^2*((h-1)*(2*c^2-3*c*h+c-3*h+1)) +
      p*(-(c+1)*(c^2+c*h-c+3*h-2))*(w*p+1) +
      oddLead c*((w*p)^2+w*p+1))*hp
  rw [hr, ← hv]
  linear_combination -(p^2*q^2*oddCubic c h w)*hp
def revDen (c h p q : A) := (1-h*q) *
  (1-c^2*(p-1)^2-h^2*p^2) * (1-c^2*(q-1)^2-h^2*q^2)
def den (x p q : A) : PowerSeries A :=
  revDen (X*C x) (2*X) (C p) (C q)
def oddUnit (x p q : A) : PowerSeries A :=
  invOfUnit (den x p q) 1
theorem den_unit (x p q : A) : den x p q * oddUnit x p q=1 := by
  apply mul_invOfUnit
  simp [den, revDen]
def branch (q : A) : PowerSeries A := 1-2*X*C q*root q
def rest (x p q : A) : PowerSeries A :=
  reversedCubic (X*C x) (2*X) (C p) * branch q * oddUnit x p q
def scaled (x p q : A) := C (q^2-q) * rest x p q
theorem map_root (φ : A →+* B) (q : A) : PowerSeries.map φ (root q)=root (φ q) := by
  have hn : map φ (map (Nat.castRingHom A) catalanSeries) = map (Nat.castRingHom B) catalanSeries := by
    ext n
    simp
  simp only [root, map_mul, map_X, map_C]
  congr 1
  change map φ (rescale q (expand 2 (by decide) (map (Nat.castRingHom A) catalanSeries))) =
    rescale (φ q) (expand 2 (by decide) (map (Nat.castRingHom B) catalanSeries))
  rw [← rescale_map, map_expand, hn]
theorem map_den (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (den x p q)=den (φ x) (φ p) (φ q) := by
  simp only [den, revDen, map_sub, map_mul, map_pow, map_one, map_ofNat, map_X, map_C]
theorem map_unit (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (oddUnit x p q)=oddUnit (φ x) (φ p) (φ q) := by
  have he := congrArg (PowerSeries.map φ) (den_unit x p q)
  rw [map_mul, map_den, map_one] at he
  calc
    _ = PowerSeries.map φ (oddUnit x p q) * (den (φ x) (φ p) (φ q) * oddUnit (φ x) (φ p) (φ q)) := by rw [den_unit, mul_one]
    _ = _ := by rw [← mul_assoc, mul_comm _ (den _ _ _), he, one_mul]
theorem map_rest (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (rest x p q)=rest (φ x) (φ p) (φ q) := by
  simp only [rest, reversedCubic, oddLead, branch, map_add, map_sub, map_mul, map_neg, map_pow,
    map_one, map_ofNat, map_X, map_C, map_root, map_unit]
theorem map_scaled (φ : A →+* B) (x p q : A) :
    PowerSeries.map φ (scaled x p q)=scaled (φ x) (φ p) (φ q) := by
  simp only [scaled, map_mul, map_C, map_sub, map_pow, map_rest]
end Elizalde.CharacterReflection
end
end

section
noncomputable section
namespace Elizalde.CharacterReflection
open PowerSeries Elizalde.ThreeResidues Elizalde.ContourPair Elizalde.FormalContour Elizalde.RawCharacters
variable {K : Type*} [Field K]
def pt : supported K := ⟨P, by
  change TwoPunctures.Parts diag W P Q P
  simpa using TwoPunctures.Parts.ppow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 1⟩
def qt : supported K := ⟨Q, by
  change TwoPunctures.Parts diag W P Q Q
  simpa using TwoPunctures.Parts.qpow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 1⟩
def xt (x : K) : supported K := ⟨diag x, by
  change TwoPunctures.Parts diag W P Q (diag x)
  simpa using (TwoPunctures.Parts.wpow (ι := diag) (w := W) (p := P) (q := (Q : Triple K)) 0).scale x⟩
def qinf : PowerSeries K := -PowerSeries.X*yr
private theorem cc_yr : constantCoeff (yr : PowerSeries K)=1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  change coeff 0 (invOneSubPow K (0+1)).val = 1
  rw [invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk]; simp
private theorem first_factor : coeff 1 ((qinf : PowerSeries K)^2-qinf)=1 := by
  have hz : constantCoeff (qinf : PowerSeries K)=0 := by simp [qinf]
  have ho : coeff 1 (qinf : PowerSeries K) = -1 := by
    simp [qinf, cc_yr]
  rw [map_sub, pow_two, coeff_one_mul, hz, ho]; ring
private theorem chart_at_infinity (x : K) :
    map (expansion 2) (scaled (xt x) pt qt) =
    map (HahnSeries.ofPowerSeries ℤ K) (scaled (C x) PowerSeries.X qinf) := by
  rw [map_scaled, map_scaled]
  congr 1
  · change HahnSeries.C x = HahnSeries.ofPowerSeries ℤ K (C x)
    rw [HahnSeries.ofPowerSeries_C]
  · exact PowerSeries.coe_X.symm
  · change -t*wr = HahnSeries.ofPowerSeries ℤ K _
    simp [qinf, t, wr]
theorem infinity_scaled (x : K) :
    infinityCoeff (map (expansion 2) (scaled (xt x) pt qt)) = rest x 0 0 := by
  rw [chart_at_infinity]
  have ev := map_rest (constantCoeff : PowerSeries K →+* K) (C x) PowerSeries.X qinf
  rw [constantCoeff_C, constantCoeff_X, show constantCoeff (qinf : PowerSeries K)=0 by simp [qinf]] at ev
  rw [← ev]
  ext n
  simp only [infinityCoeff, coeff_mk, coeff_map]
  change (HahnSeries.ofPowerSeries ℤ K (coeff n (scaled (C x) PowerSeries.X qinf))).coeff (1 : ℤ) = _
  rw [← Int.natCast_one, LaurentSeries.coeff_coe_powerSeries]
  simp only [scaled, coeff_C_mul, coeff_one_mul, first_factor]
  simp [qinf]
theorem infinity_value (x : K) :
    (PowerSeries.X*C x-1)*infinityCoeff (map (expansion 2) (scaled (xt x) pt qt)) = 1 := by
  rw [infinity_scaled, rest]
  have he := den_unit x 0 0
  have hd : den x 0 0 = (1-(PowerSeries.X*C x)^2)^2 := by simp [den,revDen,pow_two]
  rw [hd] at he
  simp only [reversedCubic, map_zero, zero_mul, add_zero, branch, mul_zero, sub_zero, mul_one]
  rw [← mul_assoc, mul_comm (_-1) (oddLead _), infinity_leading, he]
theorem reflected_odd (x : K) : (PowerSeries.X*C x-1) *
    (integrate (scaled (HahnSeries.C x) wr wl) - integrate (scaled (HahnSeries.C x) wl wr)) = -1 := by
  have h := reflection (scaled (xt x) pt qt)
  rw [map_scaled, map_scaled] at h
  change integrate (scaled (HahnSeries.C x) wr wl) = integrate (scaled (HahnSeries.C x) wl wr) - _ at h
  rw [h, sub_sub_cancel_left, mul_neg, infinity_value]
end Elizalde.CharacterReflection
end
end

section
noncomputable section
namespace Elizalde.CharacterReflection
open PowerSeries Elizalde.RawCharacters
variable {K : Type*} [Field K]
theorem den_identity (c h w P Q : K) (hp : w*P=1) (hq : (1-w)*Q=1) :
    revDen c h P Q = ((1-w-h)*p c h w*p c h (1-w))*(P^2*Q^3) := by
  have h1 : 1-h*Q=(1-w-h)*Q := by linear_combination -hq
  have hP : P-1=(1-w)*P := by linear_combination hp
  have hQ : Q-1=w*Q := by linear_combination hq
  have h2 : 1-c^2*(P-1)^2-h^2*P^2=p c h w*P^2 := by
    rw [hP]; unfold p
    linear_combination -(w*P+1)*hp
  have h3 : 1-c^2*(Q-1)^2-h^2*Q^2=p c h (1-w)*Q^2 := by
    rw [hQ]; unfold p
    linear_combination -((1-w)*Q+1)*hq
  rw [revDen, h1,h2,h3]; ring
theorem scaled_chart {A : Type*} [CommRing A] (φ : PowerSeries A →+* K) (x P Q : A) (w : K)
    (hp : w*φ (C P)=1) (hq : (1-w)*φ (C Q)=1) :
    φ (scaled x P Q) = oddValue (φ X*φ (C x)) (2*φ X) w ((1-w)*φ (branch Q)) := by
  let c := φ X*φ (C x)
  let h := 2*φ X
  let U := φ (C P)
  let V := φ (C Q)
  let bulk := (1-w-h)*p c h w*p c h (1-w)
  have hden : φ (den x P Q)=bulk*(U^2*V^3) := by
    change φ (revDen _ _ _ _) = _
    simp only [revDen,map_mul,map_sub,map_one,map_pow,map_ofNat]
    exact den_identity c h w U V hp hq
  have hi := congrArg φ (den_unit x P Q)
  rw [map_mul, map_one,hden] at hi
  have hb : bulk ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul_eq_one hi)
  have hU : U ≠ 0 := right_ne_zero_of_mul_eq_one hp
  have hV : V ≠ 0 := right_ne_zero_of_mul_eq_one hq
  have hi' := eq_inv_of_mul_eq_one_right hi
  have hval : φ (scaled x P Q) =
      ((V^2-V)*reversedCubic c h U)*φ (branch Q)*φ (oddUnit x P Q) := by
    simp only [scaled,rest,reversedCubic,oddLead,map_mul,map_sub,map_add,map_neg,map_pow,
      map_one,map_ofNat]
    dsimp [c,h,U,V]
    ring
  rw [hval, ← cubic_identity c h w U V hp hq, hi']
  change _ = ((1-w)*φ (branch Q))*oddCubic c h w/bulk
  field_simp [hb,hU,hV]
  linear_combination (norm := ring1) -oddCubic c h w*φ (branch Q)*hq
end Elizalde.CharacterReflection
end
end

section
noncomputable section
namespace Elizalde.KernelConic
variable {K : Type*} [Field K]
def pole (c z w : K) : K := w^2 - c^2*(1-w)^2 - 4*z^2
def divided (c z w : K) : K := (1-c^2)*(w+2*z)+2*c^2
theorem divided_difference (c z w : K) :
    (w-2*z)*divided c z w = pole c z w + c^2*(1-2*z)^2 := by
  unfold divided pole
  ring
def residueFactor (c z w : K) : K :=
  -(c^2*(c+1)*(1-2*z)*(1-2*w)*(1-w)) /
    (2*z*(1+c^2)*(w-2*z)*((1-w)-2*z)*(w+c^2*(1-w)))
def representative (c z w : K) : K :=
  -((c+1)*(1-2*w)*(1-w)*((1-w)+2*z)*divided c z w) /
    (2*z*(1+c^2)*(1-2*z))
theorem representative_at_pole (c z w : K) (hp : pole c z w = 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : w-2*z ≠ 0) (hv : (1-w)-2*z ≠ 0) (hd : w+c^2*(1-w) ≠ 0) :
    representative c z w =
      (w+c^2*(1-w))*((1-w)^2-4*z^2)*residueFactor c z w := by
  have h := divided_difference c z w
  rw [hp, zero_add] at h
  have hf : (1-w)^2-4*z^2 = ((1-w)-2*z)*((1-w)+2*z) := by ring
  unfold representative residueFactor
  rw [hf]
  apply (div_eq_iff (mul_ne_zero hz hone)).2
  rw [mul_div_assoc', mul_comm (_ / _) _, ← mul_div_assoc']
  simp only [← mul_div_assoc]
  apply (eq_div_iff (mul_ne_zero (mul_ne_zero (mul_ne_zero hz hw) hv) hd)).2
  linear_combination -((c+1)*(1-2*w)*(1-w)*((1-w)+2*z)*
    (2*z*(1+c^2))*((1-w)-2*z)*(w+c^2*(1-w)))*h
def leftCoordinate (z r : K) : K := 1-z*(r+r⁻¹)
def radical (z r : K) : K := z*(r⁻¹-r)
def quartic (c z r : K) : K :=
  (r-z*(r^2+1))^2-c^2*z^2*(r^2+1)^2-4*z^2*r^2
theorem radical_squared (z r : K) (hr : r ≠ 0) :
    radical z r ^ 2 = (1-leftCoordinate z r)^2 - 4*z^2 := by
  unfold radical leftCoordinate
  field_simp
  ring
theorem quartic_eq (c z r : K) (hr : r ≠ 0) :
    quartic c z r = r^2 * pole c z (leftCoordinate z r) := by
  unfold quartic pole leftCoordinate
  field_simp
  ring
theorem conic_fraction (c z r n : K) (hr : r ≠ 0)
    (hb : radical z r ≠ 0) :
    (n/(radical z r * pole c z (leftCoordinate z r))) * (radical z r/r) =
      r*n/quartic c z r := by
  rw [quartic_eq c z r hr]
  by_cases hp : pole c z (leftCoordinate z r) = 0
  · simp [hp]
  · field_simp
end Elizalde.KernelConic
end
end

section
noncomputable section
namespace Elizalde.PhysicalPoles
open PowerSeries
variable {K : Type*} [Field K]
def cat (u : PowerSeries K) : PowerSeries K :=
  (map (Nat.castRingHom K) catalanSeries).subst (u^2)
def cut (u : PowerSeries K) : PowerSeries K := 1-2*u^2*cat u
theorem cut_cc (u : PowerSeries K) (hu : constantCoeff u=0) : constantCoeff (cut u)=1 := by
  simp [cut,hu]
theorem cut_sq (u : PowerSeries K) (hu : constantCoeff u=0) : (cut u)^2=1-4*u^2 := by
  have hs : HasSubst (u^2) := HasSubst.of_constantCoeff_zero' (by simp [hu])
  let φ : PowerSeries ℕ →+* PowerSeries K :=
    (substAlgHom (R := K) hs).toRingHom.comp (map (Nat.castRingHom K))
  have he := congrArg φ catalanSeries_sq_mul_X_add_one
  have hx : φ X = u^2 := by
    simp only [φ, RingHom.comp_apply, map_X, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      coe_substAlgHom, subst_X hs]
  change φ (_^2*X+1) = φ _ at he
  rw [map_add,map_one,map_mul,map_pow,hx] at he
  have hφ : φ catalanSeries=cat u := by
    simp only [φ, cat, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, coe_substAlgHom]
  rw [hφ] at he
  unfold cut
  linear_combination (norm := ring_nf) 4*u^2*he
def weight (q : K) : PowerSeries K := X*C q
def lead (q : K) : PowerSeries K := 1-(weight q)^2
def slope (q y : K) : PowerSeries K :=
  (C y * cut (X * C (q/y)) - X * (C q)^2) * (lead q)⁻¹
def root (q y : K) : PowerSeries K := X * slope q y
def beta (q y : K) : PowerSeries K :=
  let v := 1-root q y
  v * cut (X*v⁻¹)
theorem root_cc (q y : K) : constantCoeff (root q y) = 0 := by simp [root]
theorem lead_cc (q : K) : constantCoeff (lead q)=1 := by simp [lead,weight]
theorem slope_cc (q y : K) : constantCoeff (slope q y)=y := by
  simp [slope,cut_cc,lead_cc, PowerSeries.constantCoeff_inv]
theorem root_first (q y : K) : PowerSeries.coeff 1 (root q y) = y := by
  change PowerSeries.coeff (0+1) (X*slope q y)=y
  rw [PowerSeries.coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply,slope_cc]
theorem beta_cc (q y : K) : constantCoeff (beta q y) = 1 := by simp [beta, root_cc, cut_cc]
theorem beta_sq (q y : K) :
    (beta q y)^2 = (1-root q y)^2 - 4*(X : PowerSeries K)^2 := by
  let v := 1-root q y
  have hv : constantCoeff v ≠ 0 := by simp [v,root_cc]
  have hi : v*v⁻¹=1 := PowerSeries.mul_inv_cancel _ hv
  change (v * cut (X*v⁻¹))^2 = v^2-4*X^2
  rw [mul_pow, cut_sq _ (by simp)]
  linear_combination (norm := ring_nf) -4*X^2*(v*v⁻¹+1)*hi
theorem root_equation (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    (root q y)^2 - (weight q)^2*(1-root q y)^2 - 4*X^2=0 := by
  let a := lead q
  let c := weight q
  let r := root q y
  let b := C y * cut (X*C (q/y))
  have hau : a*a⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [a, lead_cc])
  have haa : a=1-c^2 := rfl
  have hr : a*r+c^2=X*b := by
    change a*(X*((b-X*(C q)^2)*a⁻¹))+(X*C q)^2=X*b
    linear_combination (X*(b-X*(C q)^2))*hau
  have cy : (C y : PowerSeries K)^2=(C q)^2+4 := by
    have hh := congrArg (C : K →+* PowerSeries K) hy2
    simpa only [map_pow, map_add, map_ofNat] using hh
  have hc : (C y : PowerSeries K)*C (q/y) = C q := by rw [← map_mul]; congr 1; field_simp
  have hb : (X*b)^2=c^2+4*a*X^2 := by
    dsimp only [b]
    rw [mul_pow, mul_pow, cut_sq _ (by simp), haa]
    change _ = (X*C q)^2+4*(1-(X*C q)^2)*X^2
    linear_combination (norm := ring_nf) X^2*cy - 4*X^4*(C y*C (q/y)+C q)*hc
  have han : a≠0 := by
    intro h
    rw [h,zero_mul] at hau
    exact zero_ne_one hau
  apply (mul_eq_zero.mp ?_).resolve_left han
  change a*(r^2-c^2*(1-r)^2-4*X^2)=0
  rw [haa] at hr hb ⊢
  linear_combination (norm := ring_nf) ((1-c^2)*r+c^2+X*b)*hr + hb
theorem cut_neg (u : PowerSeries K) : cut (-u) = cut u := by simp [cut,cat]
theorem root_sum (q y : K) :
    lead q * (root q y + root q (-y)) = -2*(weight q)^2 := by
  have hau : lead q*(lead q)⁻¹=1 := PowerSeries.mul_inv_cancel _ (by simp [lead_cc])
  have hcut : cut (X*C (q/(-y))) = cut ((X:PowerSeries K)*C (q/y)) := by
    rw [div_neg, map_neg, mul_neg, cut_neg]
  simp only [root, slope, map_neg, hcut, weight]
  linear_combination (norm := ring_nf) -(2*X^2*(C q)^2)*hau
theorem root_product (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    lead q * (root q y*root q (-y)) = -(weight q)^2-4*X^2 := by
  have he := root_equation q y hy hy2
  have hs := root_sum q y
  unfold lead at *
  linear_combination (norm := ring_nf) root q y * hs - he
theorem factor_pole {R : Type*} [CommRing R] (φ : PowerSeries K →+* R)
    (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) (w : R) :
    w^2 - (φ (weight q))^2*(1-w)^2 - 4*(φ X)^2 =
      φ (lead q)*(w-φ (root q y))*(w-φ (root q (-y))) := by
  have hs := congrArg φ (root_sum q y)
  have hp := congrArg φ (root_product q y hy hy2)
  simp only [lead, map_mul, map_add,map_sub,map_pow,map_neg,map_one,map_ofNat] at *
  linear_combination (norm := ring_nf) w*hs - hp
theorem branch_distinct [CharZero K] (q y : K) (hy : y≠0) : root q y ≠ root q (-y) := by
  intro h
  have hh := congrArg (coeff 1) h
  rw [root_first,root_first] at hh
  exact hy (CharZero.eq_neg_self_iff.mp hh)
private theorem cc_nonzero (f : PowerSeries K) (h : constantCoeff f≠0) : f≠0 := by
  intro hf
  exact h (by simp [hf])
theorem regularity [CharZero K] (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let c := weight q
    let w := root q y
    c≠0 ∧ 1-w≠0 ∧ beta q y≠0 ∧ 1+c^2≠0 ∧ (X:PowerSeries K)≠0 ∧
      w-2*X≠0 ∧ 1-w-2*X≠0 ∧ w+c^2*(1-w)≠0 := by
  dsimp only
  have hw : constantCoeff (root q y)=0 := root_cc q y
  have hc : constantCoeff (weight q)=0 := by simp [weight]
  have hx : (X : PowerSeries K) ≠ 0 := X_ne_zero
  have hq' : C q ≠ (0 : PowerSeries K) := fun h => hq (by simpa using congrArg constantCoeff h)
  have hn : y ≠ 2 := by
    rintro rfl
    have hq2 : q^2=0 := by linear_combination -hy2
    exact (pow_ne_zero 2 hq) hq2
  refine ⟨mul_ne_zero hx hq', cc_nonzero _ (by simp [hw]), cc_nonzero _ (by simp [beta_cc]),
    cc_nonzero _ (by simp [hc]), hx, ?_, cc_nonzero _ (by simp [hw]), ?_⟩
  · have hf : root q y-2*X=X*(slope q y-2) := by unfold root; ring
    rw [hf]
    apply mul_ne_zero hx
    apply cc_nonzero
    rw [map_sub,slope_cc]
    change y-2≠0
    exact sub_ne_zero.mpr hn
  · have hf : root q y+(weight q)^2*(1-root q y) =
        X*(slope q y+X*(C q)^2*(1-root q y)) := by unfold root weight; ring
    rw [hf]
    exact mul_ne_zero hx (cc_nonzero _ (by simp [slope_cc,hy]))
end Elizalde.PhysicalPoles
end
end

section
noncomputable section
namespace Elizalde.MovingPole
open Elizalde.FormalContour HahnSeries
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K]
def scalar (a : PowerSeries K) : PowerSeries (LaurentSeries K) :=
  PowerSeries.map (HahnSeries.C : K →+* LaurentSeries K) a
def regular (h : PowerSeries (PowerSeries K)) : PowerSeries (LaurentSeries K) :=
  PowerSeries.map (ofPowerSeries ℤ K) h
def coordinate : PowerSeries (LaurentSeries K) :=
  PowerSeries.C (single (1 : ℤ) (1 : K))
private def back : PowerSeries (LaurentSeries K) :=
  PowerSeries.C Elizalde.ContourPair.wl
private theorem back_coordinate : (back : PowerSeries (LaurentSeries K)) * coordinate = 1 := by
  simp [back, coordinate, ← map_mul, Elizalde.ContourPair.wl]
def wCoeff (h : PowerSeries (PowerSeries K)) (j : ℕ) : PowerSeries K :=
  PowerSeries.mk fun n => PowerSeries.coeff j (PowerSeries.coeff n h)
def atPole (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => ∑ j ∈ Finset.range (n+1),
    PowerSeries.coeff n (rho^j * wCoeff h j)
private theorem regular_shift (h : PowerSeries (PowerSeries K)) (j : ℕ) :
    integrate ((back : PowerSeries (LaurentSeries K))^(j+1) * regular h) = wCoeff h j := by
  ext n
  simp only [integrate, wCoeff, back, regular, PowerSeries.coeff_mk, ← map_pow,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_map]
  change (_ * _ : LaurentSeries K).coeff (-1) = _
  rw [Elizalde.ContourPair.wl_pow, coeff_single_mul,
    show (-1 : ℤ)-(-(j : ℤ)-1) = j by omega, one_mul]
  exact LaurentSeries.coeff_coe_powerSeries _ _
private theorem regular_term (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K) (j : ℕ) :
    integrate (scalar rho ^ j * (back^(j+1) * regular h)) = rho^j * wCoeff h j := by
  unfold scalar
  rw [← map_pow, integrate_scalar_mul, regular_shift]
private theorem scalar_constant (rho : PowerSeries K) :
    PowerSeries.constantCoeff (scalar rho) = HahnSeries.C (PowerSeries.constantCoeff rho) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
private theorem denominator_unit (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0) :
    (coordinate - scalar rho) * (coordinate - scalar rho)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simpa only [map_sub, coordinate, PowerSeries.constantCoeff_C, scalar_constant, h0, map_zero, sub_zero] using
    (HahnSeries.single_ne_zero (one_ne_zero : (1 : K) ≠ 0) :
      single (1 : ℤ) (1 : K) ≠ 0)
private theorem kernel_rec (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0) :
    (coordinate-scalar rho)⁻¹ = back + (scalar rho*back)*(coordinate-scalar rho)⁻¹ := by
  have hu := congrArg (fun x : PowerSeries (LaurentSeries K) => back*x) (denominator_unit rho h0)
  change back*((coordinate - scalar rho) * (coordinate-scalar rho)⁻¹) = back*1 at hu
  rw [← mul_assoc, mul_sub, back_coordinate, sub_mul, one_mul, mul_one] at hu
  linear_combination hu
private theorem kernel_expansion (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0)
    (h : PowerSeries (PowerSeries K)) (n : ℕ) :
    regular h * (coordinate-scalar rho)⁻¹ =
      (∑ j ∈ Finset.range n, scalar rho^j * (back^(j+1) * regular h)) +
        (scalar rho)^n * (back^n * regular h * (coordinate-scalar rho)⁻¹) := by
  induction n with
  | zero => simp [mul_comm]
  | succ n ih =>
    have hr := congrArg
      (fun x : PowerSeries (LaurentSeries K) => scalar rho ^ n * (back ^ n * regular h * x))
      (kernel_rec rho h0)
    rw [Finset.sum_range_succ]
    calc
      _ = _ := ih
      _ = _ := by
        linear_combination (norm := ring_nf) hr
private theorem tail_zero (rho : PowerSeries K) (h0 : PowerSeries.constantCoeff rho = 0)
    (v : PowerSeries (LaurentSeries K)) (n : ℕ) :
    PowerSeries.coeff n (scalar rho ^ (n+1) * v) = 0 := by
  have hd : (PowerSeries.X : PowerSeries (LaurentSeries K)) ∣ scalar rho :=
    PowerSeries.X_dvd_iff.mpr (by rw [scalar_constant, h0, map_zero])
  obtain ⟨u, hu⟩ := hd
  rw [hu, mul_pow, mul_assoc, PowerSeries.coeff_X_pow_mul']
  simp
theorem integrate_div (h : PowerSeries (PowerSeries K)) (rho : PowerSeries K)
    (h0 : PowerSeries.constantCoeff rho = 0) :
    integrate (regular h * (coordinate - scalar rho)⁻¹) = atPole h rho := by
  ext n
  simp only [integrate, PowerSeries.coeff_mk]
  rw [kernel_expansion rho h0 h (n+1)]
  simp only [map_add, map_sum, tail_zero rho h0, add_zero, atPole, PowerSeries.coeff_mk]
  apply Finset.sum_congr rfl
  intro j _
  simpa only [integrate, PowerSeries.coeff_mk] using
    congrArg (PowerSeries.coeff n) (regular_term h rho j)
theorem integrate_two (h : PowerSeries (PowerSeries K)) (r s : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0) (hs : PowerSeries.constantCoeff s = 0) :
    (r-s) * integrate (regular h * (coordinate-scalar r)⁻¹ * (coordinate-scalar s)⁻¹) =
      atPole h r - atPole h s := by
  have part :
      scalar (r-s) * (regular h * (coordinate-scalar r)⁻¹ * (coordinate-scalar s)⁻¹) =
      regular h * (coordinate-scalar r)⁻¹ - regular h * (coordinate-scalar s)⁻¹ := by
    have hsc : scalar (r-s) = scalar r - scalar s := map_sub _ _ _
    rw [hsc]
    linear_combination (norm := ring_nf)
      regular h * (coordinate-scalar r)⁻¹ * (denominator_unit s hs) -
      regular h * (coordinate-scalar s)⁻¹ * (denominator_unit r hr)
  rw [← integrate_scalar_mul, ← integrate_div h r hr, ← integrate_div h s hs]
  change integrate (scalar (r-s) * _) = _
  rw [part]
  ext n
  simp [integrate]
abbrev LocalRing (K : Type*) [Field K] := PowerSeries (PowerSeries K)
def liftScalar : PowerSeries K →+* LocalRing K := PowerSeries.map PowerSeries.C
def localW : LocalRing K := PowerSeries.C PowerSeries.X
def poleIdeal (r : PowerSeries K) : Ideal (LocalRing K) :=
  Ideal.span {localW - liftScalar r}
theorem quotient_coordinate (r : PowerSeries K) :
    Ideal.Quotient.mk (poleIdeal r) localW = Ideal.Quotient.mk (poleIdeal r) (liftScalar r) :=
  Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_singleton _))
theorem integrate_regular (h : LocalRing K) : integrate (regular h) = 0 := by
  ext n
  simp only [integrate, regular, PowerSeries.coeff_mk, PowerSeries.coeff_map, map_zero]
  exact (PowerSeries.coeff_coe _ (-1)).trans (if_pos (by decide))
private theorem wCoeff_one (j : ℕ) : wCoeff (1 : LocalRing K) j = if j = 0 then 1 else 0 := by
  ext n
  by_cases hn : n = 0 <;> by_cases hj : j = 0 <;>
    simp [wCoeff, PowerSeries.coeff_one, hn, hj]
theorem integrate_kernel (r : PowerSeries K) (hr : PowerSeries.constantCoeff r = 0) :
    integrate ((coordinate-scalar r)⁻¹) = 1 := by
  have h := integrate_div (1 : LocalRing K) r hr
  rw [show regular (1 : LocalRing K) = 1 from map_one _, one_mul] at h
  rw [h]
  ext n
  simp only [atPole, PowerSeries.coeff_mk, wCoeff_one]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    simp [hj]
  · simp
theorem regular_lift (a : PowerSeries K) : regular (liftScalar a) = scalar a := by
  ext n
  simp [regular, liftScalar, scalar, PowerSeries.coeff_map, HahnSeries.ofPowerSeries_C]
theorem regular_w : regular (localW : LocalRing K) = coordinate := by
  simp [regular, localW, coordinate, PowerSeries.map_C, HahnSeries.ofPowerSeries_X]
theorem atPole_of_quotient (h : LocalRing K) (r a : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (he : Ideal.Quotient.mk (poleIdeal r) h = Ideal.Quotient.mk (poleIdeal r) (liftScalar a)) :
    atPole h r = a := by
  obtain ⟨q, hq⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp he)
  have hd : h = liftScalar a + (localW-liftScalar r)*q := by linear_combination hq
  rw [← integrate_div h r hr, hd]
  have hi : regular (liftScalar a + (localW-liftScalar r)*q) * (coordinate-scalar r)⁻¹ =
      scalar a*(coordinate-scalar r)⁻¹ + regular q := by
    change (PowerSeries.map (ofPowerSeries ℤ K) _)*_ = _
    simp only [map_add, map_sub, map_mul]
    change (regular (liftScalar a) + (regular localW-regular (liftScalar r))*regular q)*_ = _
    rw [regular_lift, regular_lift, regular_w]
    linear_combination regular q * denominator_unit r hr
  rw [hi]
  have ha := integrate_scalar_mul a ((coordinate-scalar r)⁻¹)
  change integrate (scalar a*_) = _ at ha
  have hq0 := integrate_regular q
  rw [integrate_kernel r hr, mul_one] at ha
  ext n
  simpa only [integrate, PowerSeries.coeff_mk, map_add, map_zero, add_zero] using
    congrArg (PowerSeries.coeff n) (congrArg₂ (·+·) ha hq0)
def physicalB : LocalRing K :=
  1-localW-2*PowerSeries.X*Elizalde.FormalBranch.root (Elizalde.ContourPair.yr : PowerSeries K)
theorem physicalB_sq : (physicalB : LocalRing K)^2 =
    (1-localW)^2-4*(PowerSeries.X : LocalRing K)^2 := by
  let y := (Elizalde.ContourPair.yr : PowerSeries K)
  let u := Elizalde.FormalBranch.root y
  have hy : (1-localW : LocalRing K)*PowerSeries.C y = 1 := by
    change (1-PowerSeries.C PowerSeries.X)*PowerSeries.C y = 1
    rw [← map_one PowerSeries.C, ← map_sub, ← map_mul]
    congr 1
    change (1-PowerSeries.X)*(PowerSeries.invOneSubPow K 1).val = 1
    simpa only [PowerSeries.invOneSubPow_inv_eq_one_sub_pow, pow_one] using
      (PowerSeries.invOneSubPow K 1).inv_val
  have hu := congrArg (fun x : LocalRing K => (1-localW)*x) (Elizalde.FormalBranch.root_eq y)
  change (1-localW)*u = (1-localW)*(PowerSeries.X*PowerSeries.C y*(1+u^2)) at hu
  rw [show (1-localW)*(PowerSeries.X*PowerSeries.C y*(1+u^2)) =
      (1-localW)*PowerSeries.C y*(PowerSeries.X*(1+u^2)) by ring, hy, one_mul] at hu
  change (1-localW-2*PowerSeries.X*u)^2 = _
  linear_combination -4*PowerSeries.X*hu
theorem lift_X : liftScalar (PowerSeries.X : PowerSeries K) = PowerSeries.X :=
  PowerSeries.map_X _
private theorem lift_cc (a : PowerSeries K) :
    PowerSeries.constantCoeff (liftScalar a) = PowerSeries.C (PowerSeries.constantCoeff a) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftScalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
theorem quotient_physicalB [CharZero K] (r b : PowerSeries K)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    Ideal.Quotient.mk (poleIdeal r) physicalB = Ideal.Quotient.mk (poleIdeal r) (liftScalar b) := by
  let f := Ideal.Quotient.mk (poleIdeal r)
  have hplus : IsUnit (physicalB + liftScalar b) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    simp [physicalB, localW, lift_cc, hb0]
  have hs : (f physicalB)^2 = (f (liftScalar b))^2 := by
    rw [← map_pow, ← map_pow, physicalB_sq, ← map_pow liftScalar, hb]
    simp only [map_sub, map_pow, map_mul, map_ofNat, map_one, lift_X]
    rw [show f localW = f (liftScalar r) from quotient_coordinate r]
  apply (hplus.map f).mul_left_cancel
  change f (physicalB+liftScalar b) * f physicalB = f (physicalB+liftScalar b) * f (liftScalar b)
  rw [map_add]
  linear_combination hs
theorem atPole_physicalB [CharZero K] (r b : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    atPole physicalB r = b :=
  atPole_of_quotient _ _ _ hr (quotient_physicalB r b hb hb0)
theorem representative_residue [CharZero K] (c z r s b : K)
    (hvieta : (1-c^2)*(r+s) = -2*c^2) (hp : Elizalde.KernelConic.pole c z r = 0)
    (hb : b^2 = (1-r)^2-4*z^2) (hbn : b ≠ 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : r-2*z ≠ 0) (hv : (1-r)-2*z ≠ 0) (hd : r+c^2*(1-r) ≠ 0) :
    Elizalde.KernelConic.representative c z r / (b*((1-c^2)*(r-s))) =
      b*Elizalde.KernelConic.residueFactor c z r/2 := by
  have hder : (1-c^2)*(r-s) = 2*(r+c^2*(1-r)) := by linear_combination -hvieta
  rw [Elizalde.KernelConic.representative_at_pole c z r hp hz hone hw hv hd, ← hb, hder]
  field_simp
def conicNumerator {A : Type*} [CommRing A] (c z w : A) :=
  -((c+1)*(1-2*w)*(1-w)*(1-w+2*z)*((1-c^2)*(w+2*z)+2*c^2))
private theorem map_numerator {A D : Type*} [CommRing A] [CommRing D]
    (f : A →+* D) (c z w : A) :
    f (conicNumerator c z w) = conicNumerator (f c) (f z) (f w) := by
  simp only [conicNumerator, map_neg, map_mul, map_add, map_sub, map_one, map_ofNat, map_pow]
theorem physicalB_unit : IsUnit (physicalB : LocalRing K) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [physicalB, localW]
def conicRegular (c : PowerSeries K) : LocalRing K :=
  conicNumerator (liftScalar c) PowerSeries.X localW * (physicalB_unit (K := K)).unit.inv
theorem atPole_conicRegular [CharZero K] (c r b : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1) :
    atPole (conicRegular c) r = conicNumerator c PowerSeries.X r * b⁻¹ := by
  apply atPole_of_quotient _ _ _ hr
  let f := Ideal.Quotient.mk (poleIdeal r)
  have hw : f localW = f (liftScalar r) := quotient_coordinate _
  have hB : f physicalB = f (liftScalar b) := quotient_physicalB r b hb hb0
  have hu : (physicalB : LocalRing K)*physicalB_unit.unit.inv = 1 := by
    simpa only [IsUnit.unit_spec] using (physicalB_unit (K := K)).unit.val_inv
  have hbunit : b*b⁻¹ = 1 := PowerSeries.mul_inv_cancel _ (by simp [hb0])
  have hi : f (physicalB_unit (K := K)).unit.inv = f (liftScalar b⁻¹) := by
    apply (physicalB_unit.map f).mul_left_cancel
    rw [← map_mul, hu, map_one, hB, ← map_mul f, ← map_mul liftScalar, hbunit, map_one, map_one]
  change f (conicRegular c) = f (liftScalar _)
  simp only [conicRegular, map_mul, map_numerator, lift_X, hw, hi]
theorem integrate_conicRegular [CharZero K] (c r s b d : PowerSeries K)
    (hr : PowerSeries.constantCoeff r = 0) (hs : PowerSeries.constantCoeff s = 0)
    (hb : b^2 = (1-r)^2-4*PowerSeries.X^2) (hb0 : PowerSeries.constantCoeff b = 1)
    (hd : d^2 = (1-s)^2-4*PowerSeries.X^2) (hd0 : PowerSeries.constantCoeff d = 1) :
    (r-s)*integrate (regular (conicRegular c)*(coordinate-scalar r)⁻¹*(coordinate-scalar s)⁻¹) =
      conicNumerator c PowerSeries.X r*b⁻¹ - conicNumerator c PowerSeries.X s*d⁻¹ := by
  rw [integrate_two _ _ _ hr hs, atPole_conicRegular c r b hr hb hb0,
    atPole_conicRegular c s d hs hd hd0]
open Elizalde.PhysicalPoles in
theorem physical_conic_evaluation [CharZero K] (q y : K) :
    (root q y-root q (-y))*integrate (regular (conicRegular (weight q))*
      (coordinate-scalar (root q y))⁻¹*(coordinate-scalar (root q (-y)))⁻¹) =
    conicNumerator (weight q) PowerSeries.X (root q y)*(beta q y)⁻¹ -
      conicNumerator (weight q) PowerSeries.X (root q (-y))*(beta q (-y))⁻¹ :=
  integrate_conicRegular _ _ _ _ _ (root_cc _ _) (root_cc _ _)
    (beta_sq _ _) (beta_cc _ _) (beta_sq _ _) (beta_cc _ _)
end Elizalde.MovingPole
namespace Elizalde.MovingPole
open Elizalde.PhysicalPoles Elizalde.FormalContour HahnSeries
open scoped LaurentSeries PowerSeries
variable {K : Type*} [Field K] [CharZero K]
private local instance : CharZero (LaurentSeries K) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := K)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h
def conicScale (c z : K) := 2*z*(1+c^2)*(1-2*z)
private theorem conicNumerator_value (c z r s b : K)
    (hvieta : (1-c^2)*(r+s) = -2*c^2) (hp : Elizalde.KernelConic.pole c z r = 0)
    (hb : b^2 = (1-r)^2-4*z^2) (hbn : b ≠ 0)
    (hz : 2*z*(1+c^2) ≠ 0) (hone : 1-2*z ≠ 0)
    (hw : r-2*z ≠ 0) (hv : (1-r)-2*z ≠ 0) (hd : r+c^2*(1-r) ≠ 0) :
    conicNumerator c z r/b =
      conicScale c z*((1-c^2)*(r-s))*(b*Elizalde.KernelConic.residueFactor c z r/2) := by
  have hrep := representative_residue c z r s b hvieta hp hb hbn hz hone hw hv hd
  change (conicNumerator c z r/conicScale c z)/(b*((1-c^2)*(r-s))) = _ at hrep
  have hder : (1-c^2)*(r-s) = 2*(r+c^2*(1-r)) := by linear_combination -hvieta
  have hsep : (1-c^2)*(r-s) ≠ 0 := hder ▸ mul_ne_zero (by norm_num) hd
  have hsc : conicScale c z ≠ 0 := mul_ne_zero hz hone
  rw [← hrep]
  field_simp
  rw [mul_assoc, mul_div_cancel_right₀ _ hsep]
private theorem physicalNumerator_value (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    let r := e (root q y)
    let s := e (root q (-y))
    let b := e (beta q y)
    e (conicNumerator (weight q) PowerSeries.X (root q y)*(beta q y)⁻¹) =
      conicScale c z*((1-c^2)*(r-s))*(b*Elizalde.KernelConic.residueFactor c z r/2) := by
  dsimp only
  let e := ofPowerSeries ℤ K
  have hinj : Function.Injective e := ofPowerSeries_injective
  have ne {v : PowerSeries K} (h : v≠0) : e v≠0 :=
    fun hh => h (hinj (hh.trans (map_zero e).symm))
  obtain ⟨_, _, hbn, h1, hx, hw, hv, hd⟩ := regularity q y hq hy hy2
  have hone : (1-2*PowerSeries.X : PowerSeries K) ≠ 0 := by
    intro h
    have h0 := congrArg PowerSeries.constantCoeff h
    simp at h0
  have hbi : e ((beta q y)⁻¹) = (e (beta q y))⁻¹ := by
    have hh := congrArg e (PowerSeries.mul_inv_cancel (beta q y) (by simp [beta_cc]))
    rw [map_mul, map_one] at hh
    exact eq_inv_of_mul_eq_one_right hh
  change e (_*_) = _
  rw [map_mul, map_numerator, hbi, ← div_eq_mul_inv]
  apply conicNumerator_value
  · simpa only [lead, map_mul, map_add, map_sub, map_one, map_pow, map_ofNat, map_neg] using
      congrArg e (root_sum q y)
  · simpa only [Elizalde.KernelConic.pole, map_sub, map_mul, map_pow, map_one, map_ofNat, map_zero] using
      congrArg e (root_equation q y hy hy2)
  · simpa only [map_sub, map_pow, map_mul, map_ofNat, map_one] using congrArg e (beta_sq q y)
  · exact ne hbn
  · apply mul_ne_zero (mul_ne_zero (by norm_num) (ne hx))
    simpa only [map_add, map_one, map_pow] using ne h1
  · simpa only [map_sub, map_one, map_mul, map_ofNat] using ne hone
  · simpa only [map_sub, map_mul, map_ofNat] using ne hw
  · simpa only [map_sub, map_one, map_mul, map_ofNat] using ne hv
  · simpa only [map_add, map_sub, map_one, map_mul, map_pow] using ne hd
theorem physical_conic_residue (q y : K) (hq : q≠0) (hy : y≠0)
    (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    let r := root q y
    let s := root q (-y)
    e (integrate (regular (conicRegular (weight q))*(coordinate-scalar r)⁻¹*(coordinate-scalar s)⁻¹)) =
      (conicScale c z*(1-c^2))*
        ((e (beta q y)*Elizalde.KernelConic.residueFactor c z (e r) +
          e (beta q (-y))*Elizalde.KernelConic.residueFactor c z (e s))/2) := by
  let e := ofPowerSeries ℤ K
  have hh := congrArg e (physical_conic_evaluation q y)
  rw [map_mul, map_sub, map_sub, physicalNumerator_value q y hq hy hy2,
    physicalNumerator_value q (-y) hq (neg_ne_zero.mpr hy) (by simpa using hy2), neg_neg] at hh
  have hsep : e (root q y)-e (root q (-y)) ≠ 0 := by
    exact sub_ne_zero.mpr (fun he => branch_distinct q y hy (ofPowerSeries_injective he))
  apply mul_left_cancel₀ hsep
  linear_combination hh
def conicQuadratic (q : K) : PowerSeries (LaurentSeries K) :=
  coordinate^2-(scalar (weight q))^2*(1-coordinate)^2-4*(scalar PowerSeries.X)^2
private theorem scalar_factor {R : Type*} [Field R] (p a u v : PowerSeries R)
    (hf : p=a*u*v) (ha : PowerSeries.constantCoeff a ≠ 0)
    (hu : PowerSeries.constantCoeff u ≠ 0) (hv : PowerSeries.constantCoeff v ≠ 0) :
    a*p⁻¹ = u⁻¹*v⁻¹ := by
  have hp : p*p⁻¹=1 := PowerSeries.mul_inv_cancel _ (by
    rw [hf, map_mul, map_mul]; exact mul_ne_zero (mul_ne_zero ha hu) hv)
  have e : p*(u⁻¹*v⁻¹)=a := by
    calc
      _ = a*(u*u⁻¹)*(v*v⁻¹) := by rw [hf]; ac_rfl
      _ = a := by rw [PowerSeries.mul_inv_cancel _ hu, PowerSeries.mul_inv_cancel _ hv, mul_one, mul_one]
  calc
    a*p⁻¹ = (p*(u⁻¹*v⁻¹))*p⁻¹ := congrArg (·*p⁻¹) e.symm
    _ = (p*p⁻¹)*(u⁻¹*v⁻¹) := by ac_rfl
    _ = _ := by rw [hp,one_mul]
omit [CharZero K] in
theorem quadratic_factor (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    conicQuadratic q = scalar (lead q)*(coordinate-scalar (root q y))*(coordinate-scalar (root q (-y))) :=
  factor_pole (R := PowerSeries (LaurentSeries K)) (PowerSeries.map HahnSeries.C) q y hy hy2 coordinate
omit [CharZero K] in
theorem quadratic_inverse (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    scalar (lead q)*(conicQuadratic q)⁻¹ =
      (coordinate-scalar (root q y))⁻¹*(coordinate-scalar (root q (-y)))⁻¹ := by
  have hcc (a : PowerSeries K) (ha : PowerSeries.constantCoeff a = 0) :
      PowerSeries.constantCoeff (coordinate-scalar a) ≠ 0 := by
    simp only [map_sub, coordinate, PowerSeries.constantCoeff_C, scalar_constant, ha, map_zero, sub_zero]
    exact HahnSeries.single_ne_zero one_ne_zero
  exact scalar_factor _ _ _ _ (quadratic_factor q y hy hy2)
    (by rw [scalar_constant, lead_cc, map_one]; exact one_ne_zero)
    (hcc _ (root_cc _ _)) (hcc _ (root_cc _ _))
theorem physical_conic_integral (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹)) =
      conicScale c z*((e (beta q y)*Elizalde.KernelConic.residueFactor c z (e (root q y)) +
        e (beta q (-y))*Elizalde.KernelConic.residueFactor c z (e (root q (-y))))/2) := by
  let e := ofPowerSeries ℤ K
  have hlead : e (lead q) ≠ 0 := by
    intro h
    have h0 := ofPowerSeries_injective (h.trans (map_zero e).symm)
    have hc := congrArg PowerSeries.constantCoeff h0
    simp [lead_cc] at hc
  have h := integrate_scalar_mul (lead q) (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹)
  change integrate (scalar (lead q)*(_*_)) = _ at h
  rw [mul_left_comm, quadratic_inverse q y hy hy2, ← mul_assoc] at h
  have hloc := congrArg e h.symm
  rw [map_mul, physical_conic_residue q y hq hy hy2] at hloc
  apply mul_left_cancel₀ hlead
  rw [hloc]
  change _ = e (1-(weight q)^2)*_
  rw [map_sub, map_one, map_pow]
  ring
end Elizalde.MovingPole
end
end

section
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open HahnSeries
variable {K : Type*} [Field K]
def htime : PowerSeries K := 2*PowerSeries.X
def leftQ (q : K) : LocalRing K := p (liftScalar (weight q)) (liftScalar htime) localW
def rightQ (q : K) : LocalRing K := p (liftScalar (weight q)) (liftScalar htime) (1-localW)
def rightEnd : LocalRing K := 1-localW-liftScalar htime
private theorem lift_cc (a : PowerSeries K) :
    PowerSeries.constantCoeff (liftScalar a) = PowerSeries.C (PowerSeries.constantCoeff a) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, liftScalar, PowerSeries.coeff_map,
    PowerSeries.coeff_zero_eq_constantCoeff_apply]
theorem rightQ_unit (q : K) : IsUnit (rightQ q) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [rightQ,p,localW,lift_cc,weight,htime]
theorem rightEnd_unit : IsUnit (rightEnd : LocalRing K) := by
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  apply PowerSeries.isUnit_iff_constantCoeff.mpr
  simp [rightEnd,localW,lift_cc,htime]
theorem regular_leftQ (q : K) : regular (leftQ q) = conicQuadratic q := by
  change (PowerSeries.map (ofPowerSeries ℤ K)) (leftQ q) = _
  unfold leftQ p
  simp only [map_sub, map_pow, map_mul, map_one]
  change (regular localW)^2 - (regular (liftScalar htime))^2 -
    (regular (liftScalar (weight q)))^2*(1-regular localW)^2 = _
  rw [regular_w,regular_lift,regular_lift]
  change _ = coordinate^2-(scalar (weight q))^2*(1-coordinate)^2-4*(scalar PowerSeries.X)^2
  have hh : scalar (htime : PowerSeries K) = 2*scalar (PowerSeries.X : PowerSeries K) := by
    simp only [htime, scalar, map_mul, map_ofNat]
  rw [hh]
  ring
def aff (q : K) (w : LocalRing K) := affine (liftScalar (weight q)) (liftScalar htime) w
def evenScaled (q : K) : PowerSeries (LaurentSeries K) :=
  regular (aff q localW)*(conicQuadratic q)⁻¹ +
    regular (aff q (1-localW)*(rightQ_unit q).unit.inv)
private theorem map_aff {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (affine c h w) = affine (f c) (f h) (f w) := by
  simp only [affine,affineSlope,map_add,map_sub,map_neg,map_pow,map_mul,map_one,map_ofNat]
private theorem atPole_aff (q : K) (r : PowerSeries K) (hr : PowerSeries.constantCoeff r=0) :
    atPole (aff q localW) r = affine (weight q) htime r := by
  apply atPole_of_quotient _ _ _ hr
  let f := Ideal.Quotient.mk (poleIdeal r)
  change f (affine _ _ localW) = f (liftScalar (affine _ _ r))
  simp only [map_aff, show f localW = f (liftScalar r) from quotient_coordinate r]
private theorem integrate_add (f g : PowerSeries (LaurentSeries K)) :
    integrate (f+g) = integrate f + integrate g := by
  ext n
  simp [integrate]
theorem even_integral [CharZero K] (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    lead q*integrate (evenScaled q) = affineSlope (weight q) htime := by
  let r := root q y
  let s := root q (-y)
  let H := aff q localW
  have hh := integrate_two H r s (root_cc _ _) (root_cc _ _)
  rw [atPole_aff q r (root_cc _ _), atPole_aff q s (root_cc _ _)] at hh
  have h := integrate_scalar_mul (lead q) (regular H*(conicQuadratic q)⁻¹)
  change integrate (scalar (lead q)*(regular H*(conicQuadratic q)⁻¹)) = _ at h
  rw [mul_left_comm,quadratic_inverse q y hy hy2,← mul_assoc] at h
  unfold evenScaled
  rw [integrate_add,integrate_regular,add_zero]
  change lead q*integrate (regular H*(conicQuadratic q)⁻¹) = _
  rw [← h]
  have hn : r-s≠0 := sub_ne_zero.mpr (branch_distinct q y hy)
  apply mul_left_cancel₀ hn
  rw [hh]
  unfold affine
  ring
def oddRegular (q : K) : LocalRing K :=
  physicalB*oddCubic (liftScalar (weight q)) (liftScalar htime) localW *
    (rightEnd_unit (K := K)).unit.inv * (rightQ_unit q).unit.inv
def oddScaled (q : K) : PowerSeries (LaurentSeries K) :=
  regular (oddRegular q)*(conicQuadratic q)⁻¹
def corrRegular (q : K) : LocalRing K :=
  (1-localW+liftScalar htime)*correction (liftScalar (weight q)) (liftScalar htime) localW *
    (physicalB_unit (K := K)).unit.inv*(rightQ_unit q).unit.inv
private theorem unit_mul_inv {A : Type*} [CommMonoid A] {x : A} (u : IsUnit x) :
    x*u.unit.inv=1 := by simpa only [IsUnit.unit_spec] using u.unit.val_inv
private theorem correction_algebra {A : Type*} [CommRing A]
    (b h v p q d n s k ib ie iq : A) (eb : b*ib=1) (ee : (v-h)*ie=1) (eqn : q*iq=1)
    (hb : b^2 = (v-h)*(v+h)) (hx : (v+h)*s*d-n*q=(v+h)*k*p) :
    s*(b*d*ie*iq)-n*ib = p*((v+h)*k*ib*iq) := by
  have he : b*ie = (v+h)*ib := by
    linear_combination (norm := ring_nf) -b*ie*eb + ib*ie*hb + (v+h)*ib*ee
  linear_combination (norm := ring_nf) s*d*iq*he + ib*iq*hx + n*ib*eqn
theorem correction_local (q : K) :
    liftScalar ((1+(weight q)^2)*(1-htime))*oddRegular q - conicRegular (weight q) =
      leftQ q*corrRegular q := by
  let c := liftScalar (weight q)
  let h : LocalRing K := liftScalar htime
  let v : LocalRing K := 1-localW
  have hb : (physicalB : LocalRing K)^2=(v-h)*(v+h) := by
    rw [physicalB_sq]
    have hh : h = 2*PowerSeries.X := by simp only [h,htime,map_mul,map_ofNat,lift_X]
    rw [hh]
    dsimp only [v]
    ring
  have hg := odd_regular_correction c h localW
  let n := conic c h localW
  have hn : n=conicNumerator c PowerSeries.X localW := by
    change conic _ (liftScalar htime) _ = _
    simp only [conic,conicNumerator,htime,map_mul,map_ofNat,lift_X]
    ring
  rw [map_mul,map_sub,map_one,map_add,map_one,map_pow]
  change ((1+c^2)*(1-h))*(_)-conicNumerator c PowerSeries.X localW*physicalB_unit.unit.inv = _
  rw [← hn]
  apply correction_algebra physicalB h v (leftQ q) (rightQ q) _ n ((1+c^2)*(1-h))
    (correction c h localW)
  · exact unit_mul_inv physicalB_unit
  · exact unit_mul_inv rightEnd_unit
  · exact unit_mul_inv (rightQ_unit q)
  · exact hb
  · simpa only [v,n,c,h,rightQ,leftQ,mul_assoc] using hg
theorem quadratic_unit (q : K) : conicQuadratic q*(conicQuadratic q)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  have hs (a : PowerSeries K) :
      PowerSeries.constantCoeff (scalar a) = HahnSeries.C (PowerSeries.constantCoeff a) := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, scalar, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp only [conicQuadratic,map_sub,map_pow,map_mul,map_one,map_ofNat,hs,weight,
    PowerSeries.constantCoeff_X,zero_mul,map_zero,zero_pow (by decide : 2≠0),
    mul_zero,sub_zero,coordinate,PowerSeries.constantCoeff_C]
  exact pow_ne_zero _ (HahnSeries.single_ne_zero one_ne_zero)
private theorem regular_mul (a b : LocalRing K) : regular (a*b) = regular a*regular b := map_mul _ _ _
theorem odd_integral (q : K) :
    ((1+(weight q)^2)*(1-htime))*integrate (oddScaled q) =
      integrate (regular (conicRegular (weight q))*(conicQuadratic q)⁻¹) := by
  let a : PowerSeries K := (1+(weight q)^2)*(1-htime)
  have hc := congrArg (fun x : LocalRing K => regular x) (correction_local q)
  change regular (_*_-_) = regular (_*_) at hc
  rw [show ∀ x y : LocalRing K, regular (x-y)=regular x-regular y from fun _ _ => map_sub _ _ _,
    regular_mul, regular_lift, regular_mul, regular_leftQ] at hc
  have hu := quadratic_unit q
  have hp : scalar a * oddScaled q = regular (conicRegular (weight q))*(conicQuadratic q)⁻¹ +
      regular (corrRegular q) := by
    change scalar a*(regular (oddRegular q)*(conicQuadratic q)⁻¹) = _
    change scalar a*regular (oddRegular q)-regular (conicRegular (weight q)) = _ at hc
    linear_combination (norm := ring_nf) (conicQuadratic q)⁻¹*hc + regular (corrRegular q)*hu
  change a*integrate (oddScaled q) = _
  rw [← integrate_scalar_mul]
  change integrate (scalar a*oddScaled q) = _
  rw [hp,integrate_add,integrate_regular,add_zero]
end Elizalde.RawLocal
end
end

section
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open HahnSeries
variable {K F : Type*} [Field K] [Field F]
def regularHom : LocalRing K →+* PowerSeries (LaurentSeries K) :=
  PowerSeries.map (ofPowerSeries ℤ K)
private theorem map_p {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (p c h w) = p (f c) (f h) (f w) := by
  simp only [p,map_sub,map_mul,map_pow,map_one]
private theorem map_aff' {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (affine c h w) = affine (f c) (f h) (f w) := by
  simp only [affine,affineSlope,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat]
private theorem map_cubic {A R : Type*} [CommRing A] [CommRing R] (f : A →+* R) (c h w : A) :
    f (oddCubic c h w) = oddCubic (f c) (f h) (f w) := by
  simp only [oddCubic,oddLead,map_mul,map_add,map_sub,map_neg,map_pow,map_one,map_ofNat]
private theorem unit_inv_map {A : Type*} [CommRing A] (g : A →+* F) {x : A} (hu : IsUnit x) :
    g hu.unit.inv = (g x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  have hh : x*hu.unit.inv = 1 := by simpa only [IsUnit.unit_spec] using hu.unit.val_inv
  rw [hh,map_one]
private theorem pole_inv_map (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    φ (conicQuadratic q)⁻¹ = (φ (regular (leftQ q)))⁻¹ := by
  rw [regular_leftQ]
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul,quadratic_unit,map_one]
theorem odd_chart (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    φ (oddScaled q) = oddValue (φ (scalar (weight q))) (φ (scalar htime))
      (φ coordinate) (φ (regular physicalB)) := by
  let f := φ.comp regularHom
  have hs (a : PowerSeries K) : f (liftScalar a) = φ (scalar a) := congrArg φ (regular_lift a)
  have hw : f localW=φ coordinate := congrArg φ regular_w
  unfold oddScaled
  rw [map_mul,pole_inv_map]
  change f (oddRegular q)*(f (leftQ q))⁻¹ = _
  simp only [oddRegular,leftQ,rightQ,rightEnd,map_mul,map_p,map_cubic,map_sub,map_one,
    unit_inv_map,hs,hw,oddValue]
  change _ = f physicalB*_/_
  rw [div_eq_mul_inv,mul_inv_rev,mul_inv_rev]
  ring
theorem even_chart (φ : PowerSeries (LaurentSeries K) →+* F) (q : K) :
    let c := φ (scalar (weight q))
    let h := φ (scalar htime)
    let w := φ coordinate
    φ (evenScaled q) = affine c h w/p c h w + affine c h (1-w)/p c h (1-w) := by
  let f := φ.comp regularHom
  have hs (a : PowerSeries K) : f (liftScalar a) = φ (scalar a) := congrArg φ (regular_lift a)
  have hw : f localW=φ coordinate := congrArg φ regular_w
  unfold evenScaled
  rw [map_add,map_mul,pole_inv_map]
  change f (aff q localW)*(f (leftQ q))⁻¹ + f (aff q (1-localW)*(rightQ_unit q).unit.inv) = _
  simp only [aff,leftQ,rightQ,map_mul,map_p,map_aff',map_sub,map_one,unit_inv_map,hs,hw,div_eq_mul_inv]
end Elizalde.RawLocal
end
end

section
noncomputable section
namespace Elizalde.PhysicalPeriod
open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair
variable {K : Type*} [Field K] [CharZero K]
theorem laurentCharZero (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := k)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h
local instance (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) := laurentCharZero k
def lineR {A : Type*} [CommRing A] (t m : A) (f : ℕ → A) : ℕ → A
  | 0 => (1-m)*f 0 + 2*t*m*f 1
  | h+1 => t*(f h+f (h+2))
def planeR {A : Type*} [CommRing A] (t m : A) (f : ℕ → ℕ → A) (c d : ℕ) :=
  lineR t m (fun i => f i d) c + lineR t m (fun j => f c j) d
theorem map_lineR {A B : Type*} [CommRing A] [Field B] [CharZero B] (ι : A →+* B)
    (t m : A) (s : B) (hm : ι m = s⁻¹) (f : ℕ → A) (h : ℕ) :
    ι (lineR t m f h) = Resolvent.line (ι t) s (fun i => ι (f i)) h := by
  cases h <;> simp only [lineR, Resolvent.line, Resolvent.shift, hm, div_eq_mul_inv,
    map_add, map_sub, map_mul, map_one, map_ofNat, one_mul]
theorem map_planeR {A B : Type*} [CommRing A] [Field B] [CharZero B] (ι : A →+* B)
    (t m : A) (s : B) (hm : ι m = s⁻¹) (f : ℕ → ℕ → A) (c d : ℕ) :
    ι (planeR t m f c d) = Resolvent.plane (ι t) s (fun i j => ι (f i j)) c d := by
  simp only [planeR, Resolvent.plane, map_add, map_lineR ι t m s hm]
private theorem one_side {A D : Type*} [CommRing A] [Field D] [CharZero D]
    (e : PowerSeries A →+* D) (q y : A) (w : D) (hw : w*e (PowerSeries.C y)=1) :
    (∀ h, w*e (PowerSeries.C y*constantSource q y h) -
      Resolvent.line (e PowerSeries.X) (e (mark q)) (fun i => e (PowerSeries.C y*constantSource q y i)) h = 1) ∧
    (∀ h, w*e (PowerSeries.C y*returns q y h) -
      Resolvent.line (e PowerSeries.X) (e (mark q)) (fun i => e (PowerSeries.C y*returns q y i)) h = Resolvent.delta h) := by
  have hs := left_ne_zero_of_mul_eq_one (mark_at e q)
  have hden := congrArg e (den_mul q y)
  have hbulk := congrArg e (bulk_mul y)
  simp only [map_mul, map_one] at hden hbulk
  have hw0 := left_ne_zero_of_mul_eq_one hw
  have hD := mul_ne_zero hw0 (left_ne_zero_of_mul_eq_one hden)
  rw [den_at e q y w hw] at hD
  have hb : w*e (bulkDen y) = w-2*e PowerSeries.X := by
    simp only [bulkDen, map_sub, map_one, map_mul, map_ofNat]
    linear_combination -2*e PowerSeries.X*hw
  have hB := mul_ne_zero hw0 (left_ne_zero_of_mul_eq_one hbulk)
  rw [hb] at hB
  simp only [value_ret e q y w hw, value_constant e q y w hw]
  exact ⟨Resolvent.free_equation hs hB (root_at e y w hw) hD,
    Resolvent.ret_equation (root_at e y w hw) hD⟩
abbrev outer : PowerSeries (LaurentSeries K) →+* LaurentSeries (LaurentSeries K) :=
  HahnSeries.ofPowerSeries ℤ (LaurentSeries K)
abbrev scal : PowerSeries K →+* PowerSeries (LaurentSeries K) := PowerSeries.map HahnSeries.C
def evalSide (p : Polynomial K →+* LaurentSeries K) :=
  outer.comp (PowerSeries.map p)
private theorem side_eq (p : Polynomial K →+* LaurentSeries K) (v : LaurentSeries K)
    (hv : v*p Polynomial.X = 1) (x : K) (hp : p (Polynomial.C x) = HahnSeries.C x)
    (U F : ℕ → PowerSeries (LaurentSeries K))
    (hU : ∀ h, evalSide p (PowerSeries.C Polynomial.X * freeP x h) = outer (U h))
    (hF : ∀ h, evalSide p (PowerSeries.C Polynomial.X * retP x h) = outer (F h)) :
    (∀ h, outer (PowerSeries.C v)*outer (U h) -
      Resolvent.line (outer PowerSeries.X) (outer (scal (mark x))) (fun i => outer (U i)) h = 1) ∧
    (∀ h, outer (PowerSeries.C v)*outer (F h) -
      Resolvent.line (outer PowerSeries.X) (outer (scal (mark x))) (fun i => outer (F i)) h = Resolvent.delta h) := by
  have hv' : outer (PowerSeries.C v) * evalSide p (PowerSeries.C Polynomial.X) = 1 := by
    simp [evalSide, hv]
  have h := one_side (evalSide p) (Polynomial.C x) Polynomial.X _ hv'
  change (∀ h, _ * evalSide p (PowerSeries.C Polynomial.X * freeP x h) - _ = _) ∧
    (∀ h, _ * evalSide p (PowerSeries.C Polynomial.X * retP x h) - _ = _) at h
  have ht : evalSide p PowerSeries.X = outer PowerSeries.X := by simp [evalSide]
  have hm : evalSide p (mark (Polynomial.C x)) = outer (scal (mark x)) := by
    simp [evalSide, mark, hp, scal]
  unfold freeP at hU
  unfold retP at hF
  simpa only [freeP, retP, hU, hF, ht, hm] using h
theorem physical_equation (x : K) (c d : ℕ) :
    kernel x c d - planeR PowerSeries.X (scal (imark x)) (kernel x) c d =
      rights (retP x d) - (if c=0 then 1 else 0)*rights (freeP x d) +
      lefts (freeP x c)*(if d=0 then 1 else 0) - lefts (retP x c) := by
  let w : LaurentSeries K := HahnSeries.single 1 1
  have hc := local_coords (K := K)
  have lx : (leftHom : Polynomial K →+* LaurentSeries K) Polynomial.X = wl := by
    simp [leftHom]
  have rx : (rightHom : Polynomial K →+* LaurentSeries K) Polynomial.X = wr := by
    simp [rightHom, wr]
  have L := side_eq leftHom w (by rw [lx]; exact hc.1) x
    (by simp [leftHom]) (fun h => lefts (freeP x h)) (fun h => lefts (retP x h))
    (by intro h; simp [evalSide, lefts, lx]) (by intro h; simp [evalSide, lefts, lx])
  have R := side_eq rightHom (1-w) (by rw [rx]; exact hc.2) x
    (by simp [rightHom, HahnSeries.ofPowerSeries_C]) (fun h => rights (freeP x h))
    (fun h => rights (retP x h))
    (by intro h; simp [evalSide, rights, rx]) (by intro h; simp [evalSide, rights, rx])
  have h := Resolvent.convolution_equation (outer PowerSeries.X) (outer (scal (mark x)))
    (outer (PowerSeries.C w)) (outer (PowerSeries.C (1-w)))
    (by rw [← map_add, ← map_add]; simp)
    _ _ _ _ L.1 L.2 R.1 R.2 c d
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  have hm : outer (scal (imark x)) = (outer (scal (mark x)))⁻¹ :=
    imark_at (outer.comp scal) x
  have hp := map_planeR (outer (K := K)) PowerSeries.X (scal (imark x))
    (outer (scal (mark x))) hm (kernel x) c d
  change outer _ = outer _
  rw [map_sub, hp]
  simp only [kernel, map_sub, map_add, map_mul, apply_ite outer, map_one, map_zero]
  simpa only [Resolvent.delta] using h
end Elizalde.PhysicalPeriod
end
end

section
namespace Elizalde.Folding
open OMA.S_arxiv_2002_12874
open scoped BigOperators
abbrev Word (m : ℕ) := Fin m → Bool
abbrev Pair (n : ℕ) := Word n × Word n
def step (b : Bool) : ℤ := if b then 1 else -1
def altitude {m : ℕ} (w : Word m) (k : ℕ) : ℤ :=
  ∑ i : Fin m, if i.val < k then step (w i) else 0
@[simp] theorem altitude_zero {m : ℕ} (w : Word m) : altitude w 0 = 0 := by
  simp [altitude]
theorem altitude_succ {m k : ℕ} (w : Word m) (hk : k < m) :
    altitude w (k + 1) = altitude w k + step (w ⟨k, hk⟩) := by
  let v : Fin m := ⟨k, hk⟩
  calc
    altitude w (k + 1) = ∑ i : Fin m,
        ((if i.val < k then step (w i) else 0) +
          (if i = v then step (w v) else 0)) := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases he : i = v
      · subst i
        simp [v]
      · have hv : i.val ≠ k := fun h => he (Fin.ext h)
        by_cases hl : i.val < k
        · simp [he, hl, Nat.lt_succ_of_lt hl]
        · have hn : ¬ i.val < k + 1 := by omega
          simp [he, hl, hn]
    _ = _ := by simp [Finset.sum_add_distrib, altitude, v]
theorem altitude_full {n : ℕ} (w : Word (2 * n)) (k : ℕ) :
    altitude w k = height w k := rfl
def fold {n : ℕ} (w : Word (2 * n)) : Pair n :=
  (fun i => w ⟨i.val, by omega⟩,
   fun i => !(w ⟨2 * n - (i.val + 1), by omega⟩))
def unfoldPair {n : ℕ} (p : Pair n) (i : Fin (2 * n)) : Bool :=
  if h : i.val < n then p.1 ⟨i.val, h⟩
  else !(p.2 ⟨2 * n - (i.val + 1), by omega⟩)
@[simp] theorem unfold_fold {n : ℕ} (w : Word (2 * n)) :
    unfoldPair (fold w) = w := by
  funext i
  by_cases h : i.val < n
  · simp [unfoldPair, fold, h]
  · have hi : (⟨2*n-(2*n-(i.val+1)+1), by omega⟩ : Fin (2*n)) = i :=
      Fin.ext (by change 2*n-(2*n-(i.val+1)+1) = i.val; omega)
    simp [unfoldPair, fold, h, hi]
@[simp] theorem fold_unfold {n : ℕ} (p : Pair n) :
    fold (unfoldPair p) = p := by
  apply Prod.ext
  · funext i
    simp [fold, unfoldPair]
  · funext i
    have h : ¬ 2 * n - (i.val + 1) < n := by omega
    have hi : (⟨2*n-(2*n-(i.val+1)+1), by omega⟩ : Fin n) = i :=
      Fin.ext (by change 2*n-(2*n-(i.val+1)+1) = i.val; omega)
    simp [fold, unfoldPair, h, hi]
def wordEquiv (n : ℕ) : Word (2 * n) ≃ Pair n where
  toFun := fold
  invFun := unfoldPair
  left_inv := unfold_fold
  right_inv := fold_unfold
theorem left_altitude {n : ℕ} (w : Word (2 * n)) {k : ℕ} (hk : k ≤ n) :
    altitude (fold w).1 k = altitude w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [altitude_succ _ (show k < n by omega), altitude_succ _ (show k < 2*n by omega),
        ih (by omega)]
    rfl
theorem right_altitude {n : ℕ} (w : Word (2 * n)) {k : ℕ} (hk : k ≤ n) :
    altitude (fold w).2 k + altitude w (2*n) = altitude w (2*n-k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hp := ih (show k ≤ n by omega)
    have hfull := altitude_succ w (show 2*n-(k+1) < 2*n by omega)
    have hi : 2*n-(k+1)+1 = 2*n-k := by omega
    rw [hi] at hfull
    rw [altitude_succ _ (show k < n by omega)]
    have hstep : step ((fold w).2 ⟨k, by omega⟩) =
        - step (w ⟨2*n-(k+1), by omega⟩) := by
      simp only [fold]
      cases w ⟨2*n-(k+1), by omega⟩ <;> decide
    omega
def Admissible {n : ℕ} (p : Pair n) : Prop :=
  altitude p.1 n = altitude p.2 n ∧
  (∀ k ≤ n, 0 ≤ altitude p.1 k) ∧ (∀ k ≤ n, 0 ≤ altitude p.2 k)
theorem dyck_iff_fold {n : ℕ} (w : Word (2*n)) :
    IsDyck w ↔ Admissible (fold w) := by
  change (altitude w (2*n) = 0 ∧ ∀ k ≤ 2*n, 0 ≤ altitude w k) ↔ _
  have hl := left_altitude w (k := n) (by omega)
  have hr := right_altitude w (k := n) (by omega)
  have hn : 2*n-n = n := by omega
  rw [hn] at hr
  constructor
  · rintro ⟨hclosed, hpos⟩
    refine ⟨by omega, ?_, ?_⟩
    · intro k hk
      rw [left_altitude w hk]
      exact hpos k (by omega)
    · intro k hk
      have hright := right_altitude w hk
      have hp := hpos (2*n-k) (by omega)
      omega
  · rintro ⟨he, hp, hq⟩
    have hclosed : altitude w (2*n) = 0 := by omega
    refine ⟨hclosed, ?_⟩
    intro k hk
    by_cases h : k ≤ n
    · rw [← left_altitude w h]
      exact hp k h
    · have hkn : 2*n-k ≤ n := by omega
      have hright := right_altitude w hkn
      have hback : 2*n-(2*n-k) = k := by omega
      rw [hback] at hright
      have hpos := hq _ hkn
      omega
def commonEdges {n : ℕ} (p : Pair n) : ℕ :=
  ((Finset.range n).filter fun k => altitude p.1 k = altitude p.2 k ∧
    altitude p.1 (k+1) = altitude p.2 (k+1)).card
theorem symmetry_eq_commonEdges {n : ℕ} (w : Word (2*n)) (hw : IsDyck w) :
    symmetryDegree w = commonEdges (fold w) := by
  have hclosed : altitude w (2*n) = 0 := hw.1
  have ham {k : ℕ} (hk : k ≤ n) : altitude (fold w).2 k = altitude w (2*n-k) := by
    simpa [hclosed] using right_altitude w hk
  unfold symmetryDegree commonEdges
  congr 1
  apply Finset.filter_congr
  intro k hk
  have h : k < n := Finset.mem_range.mp hk
  rw [left_altitude w (by omega : k ≤ n), left_altitude w (by omega : k+1 ≤ n),
    ham (by omega : k ≤ n), ham (by omega : k+1 ≤ n)]
  rfl
def dyckEquiv (n : ℕ) :
    {w : Word (2*n) // IsDyck w} ≃ {p : Pair n // Admissible p} where
  toFun w := ⟨fold w.val, (dyck_iff_fold w.val).mp w.property⟩
  invFun p := ⟨unfoldPair p.val, (dyck_iff_fold _).mpr (by simp [p.property])⟩
  left_inv w := Subtype.ext (unfold_fold w.val)
  right_inv p := Subtype.ext (fold_unfold p.val)
open Classical in
theorem coeff_eq_folded (n : ℕ) :
    PowerSeries.coeff n dyckSeries =
      ∑ p ∈ Finset.univ.filter (Admissible (n := n)),
        (Polynomial.X : Weight) ^ commonEdges p := by
  classical
  rw [dyckSeries, PowerSeries.coeff_mk, Finset.sum_filter, Finset.sum_filter]
  apply Fintype.sum_equiv (wordEquiv n)
  intro w
  change (if IsDyck w then (Polynomial.X : Weight) ^ symmetryDegree w else 0) =
      (if Admissible (fold w) then (Polynomial.X : Weight) ^ commonEdges (fold w) else 0)
  by_cases hw : IsDyck w
  · simp [hw, (dyck_iff_fold w).mp hw, symmetry_eq_commonEdges w hw]
  · have hp : ¬ Admissible (fold w) := fun h => hw ((dyck_iff_fold w).mpr h)
    simp [hw, hp]
noncomputable def totalMarks (n : ℕ) : ℕ := by
  classical
  exact ∑ w ∈ Finset.univ.filter (IsDyck (n := n)), symmetryDegree w
theorem marked_coefficient (n : ℕ) :
    (Polynomial.derivative (PowerSeries.coeff n dyckSeries)).eval 1 =
      (totalMarks n : ℚ) := by
  classical
  simp [dyckSeries, totalMarks, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum]
def mountain (n : ℕ) : Word (2*n) :=
  unfoldPair ((fun _ => true), (fun _ => true))
theorem mountain_dyck (n : ℕ) : IsDyck (mountain n) := by
  apply (dyck_iff_fold _).mpr
  rw [mountain, fold_unfold]
  have hpos (k : ℕ) : 0 ≤ altitude (fun _ : Fin n => true) k := by
    apply Finset.sum_nonneg
    intro i _
    split <;> simp [step]
  exact ⟨rfl, fun k _ => hpos k, fun k _ => hpos k⟩
theorem mountain_degree (n : ℕ) : symmetryDegree (mountain n) = n := by
  rw [symmetry_eq_commonEdges _ (mountain_dyck n), mountain, fold_unfold]
  simp [commonEdges]
theorem le_totalMarks (n : ℕ) : n ≤ totalMarks n := by
  classical
  have hmem : mountain n ∈ Finset.univ.filter (IsDyck (n := n)) := by
    simp [mountain_dyck]
  calc
    n = symmetryDegree (mountain n) := (mountain_degree n).symm
    _ ≤ totalMarks n := Finset.single_le_sum (f := symmetryDegree) (fun _ _ => Nat.zero_le _) hmem
theorem totalMarks_pos {n : ℕ} (hn : 0 < n) : 0 < totalMarks n :=
  hn.trans_le (le_totalMarks n)
theorem totalMarks_le (n : ℕ) : totalMarks n ≤ n * 4^n := by
  classical
  let S := Finset.univ.filter (IsDyck (n := n))
  have hdeg (w : Word (2*n)) : symmetryDegree w ≤ n := by
    simpa [symmetryDegree] using
      (Finset.card_filter_le (Finset.range n) (fun k =>
        height w k = height w (2*n-k) ∧ height w (k+1) = height w (2*n-(k+1))))
  calc
    totalMarks n ≤ ∑ _w ∈ S, n := Finset.sum_le_sum (fun w _ => hdeg w)
    _ = S.card * n := by simp
    _ ≤ (Finset.univ : Finset (Word (2*n))).card * n :=
      Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
    _ = 2^(2*n) * n := by simp [Word]
    _ = n * 4^n := by rw [pow_mul]; exact Nat.mul_comm _ _
@[simp] theorem totalMarks_zero : totalMarks 0 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using totalMarks_le 0)
abbrev Position := ℤ × ℤ
abbrev Move := Bool × Bool
def next (v : Position) (b : Move) : Position :=
  (v.1 + step b.1, v.2 + step b.2)
abbrev quadrant (v : Position) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2
def position {n : ℕ} (p : Pair n) (k : ℕ) : Position :=
  (altitude p.1 k, altitude p.2 k)
def positive {n : ℕ} (p : Pair n) : Prop := ∀ k ≤ n, quadrant (position p k)
def snoc {n : ℕ} (p : Pair n) (b : Move) : Pair (n+1) :=
  (Fin.snoc p.1 b.1, Fin.snoc p.2 b.2)
theorem altitude_snoc_prefix {n k : ℕ} (w : Word n) (b : Bool) (hk : k ≤ n) :
    altitude (Fin.snoc w b : Word (n+1)) k = altitude w k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h : k < n := by omega
    rw [altitude_succ _ (show k < n+1 by omega), altitude_succ _ h, ih (by omega)]
    exact congrArg (fun t => altitude w k + step t)
      (Fin.snoc_castSucc (α := fun _ : Fin (n+1) => Bool) b w ⟨k,h⟩)
theorem position_snoc_prefix {n k : ℕ} (p : Pair n) (b : Move) (hk : k ≤ n) :
    position (snoc p b) k = position p k :=
  Prod.ext (altitude_snoc_prefix _ _ hk) (altitude_snoc_prefix _ _ hk)
theorem position_snoc_last {n : ℕ} (p : Pair n) (b : Move) :
    position (snoc p b) (n+1) = next (position p n) b := by
  apply Prod.ext <;>
    simp [position, snoc, next, altitude_succ _ (Nat.lt_succ_self n),
      altitude_snoc_prefix, show (⟨n, Nat.lt_succ_self n⟩ : Fin (n+1)) = Fin.last n from rfl]
theorem positive_snoc_iff {n : ℕ} (p : Pair n) (b : Move) :
    positive (snoc p b) ↔ positive p ∧ quadrant (next (position p n) b) := by
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · simpa [position_snoc_prefix p b hk] using h k (show k ≤ n+1 by omega)
    · simpa [position_snoc_last] using h (n+1) (by omega)
  · rintro ⟨h, hn⟩ k hk
    rcases Nat.eq_or_lt_of_le hk with rfl | hl
    · simpa [position_snoc_last] using hn
    · rw [position_snoc_prefix p b (by omega)]
      exact h k (by omega)
abbrev diagonal (v : Position) : Prop := v.1 = v.2
theorem commonEdges_snoc {n : ℕ} (p : Pair n) (b : Move) :
    commonEdges (snoc p b) = commonEdges p +
      (if diagonal (position p n) ∧ diagonal (next (position p n) b) then 1 else 0) := by
  let edge {m : ℕ} (q : Pair m) (k : ℕ) := diagonal (position q k) ∧ diagonal (position q (k+1))
  change ((Finset.range (n+1)).filter (edge (snoc p b))).card =
    ((Finset.range n).filter (edge p)).card + _
  have hprefix : (Finset.range n).filter (edge (snoc p b)) =
      (Finset.range n).filter (edge p) := by
    apply Finset.filter_congr
    intro k hk
    have h : k < n := Finset.mem_range.mp hk
    simp [edge, position_snoc_prefix p b (show k ≤ n by omega),
      position_snoc_prefix p b (show k+1 ≤ n by omega)]
  have hend : edge (snoc p b) n ↔ diagonal (position p n) ∧ diagonal (next (position p n) b) := by
    simp [edge, position_snoc_prefix, position_snoc_last]
  rw [Finset.range_add_one, Finset.filter_insert, hprefix]
  by_cases he : diagonal (position p n) ∧ diagonal (next (position p n) b)
  · simp [hend.mpr he, he]
  · have hno : ¬ edge (snoc p b) n := fun h => he (hend.mp h)
    simp [hno, he]
def extendEquiv (n : ℕ) : Pair n × Move ≃ Pair (n+1) where
  toFun t := snoc t.1 t.2
  invFun q := ((Fin.init q.1, Fin.init q.2), (q.1 (Fin.last n), q.2 (Fin.last n)))
  left_inv := by rintro ⟨⟨l,r⟩,⟨b,c⟩⟩; simp [snoc]
  right_inv := by rintro ⟨l,r⟩; simp [snoc]
noncomputable def transfer (f : Position → Weight) (v : Position) : Weight :=
  ∑ b : Move, if quadrant (next v b) then
      (if diagonal v ∧ diagonal (next v b) then Polynomial.X else 1) * f (next v b)
    else 0
noncomputable def openSum (n : ℕ) (f : Position → Weight) : Weight := by
  classical
  exact ∑ p : Pair n, if positive p then Polynomial.X ^ commonEdges p * f (position p n) else 0
theorem openSum_succ (n : ℕ) (f : Position → Weight) :
    openSum (n+1) f = openSum n (transfer f) := by
  classical
  unfold openSum
  rw [← (extendEquiv n).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ b : Move, if positive (snoc p b) then
      Polynomial.X ^ commonEdges (snoc p b) * f (position (snoc p b) (n+1)) else 0) = _
  by_cases hp : positive p
  · rw [if_pos hp, transfer, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hq : quadrant (next (position p n) b)
    · have hg : positive (snoc p b) := (positive_snoc_iff _ _).mpr ⟨hp,hq⟩
      rw [if_pos hg, if_pos hq, position_snoc_last, commonEdges_snoc, pow_add, mul_assoc]
      by_cases hd : diagonal (position p n) ∧ diagonal (next (position p n) b) <;> simp [hd]
    · have hg : ¬ positive (snoc p b) := fun h => hq ((positive_snoc_iff _ _).mp h).2
      simp [hg, hq]
  · have hg (b : Move) : ¬ positive (snoc p b) := fun h => hp ((positive_snoc_iff _ _).mp h).1
    simp [hp, hg]
theorem openSum_zero (f : Position → Weight) : openSum 0 f = f (0,0) := by
  classical
  simp [openSum, positive, position, quadrant, commonEdges]
noncomputable def acceptDiagonal (v : Position) : Weight := if diagonal v then 1 else 0
theorem coeff_eq_openSum (n : ℕ) : PowerSeries.coeff n dyckSeries = openSum n acceptDiagonal := by
  classical
  rw [coeff_eq_folded, Finset.sum_filter, openSum]
  apply Finset.sum_congr rfl
  intro p _
  have h : Admissible p ↔ positive p ∧ diagonal (position p n) := by
    constructor
    · rintro ⟨he,hl,hr⟩
      exact ⟨fun k hk => ⟨hl k hk, hr k hk⟩, he⟩
    · rintro ⟨hp,he⟩
      exact ⟨he,fun k hk => (hp k hk).1, fun k hk => (hp k hk).2⟩
  by_cases hp : positive p <;> by_cases hd : diagonal (position p n) <;> simp [h, hp, hd, acceptDiagonal]
theorem openSum_eq_iterate (n : ℕ) (f : Position → Weight) :
    openSum n f = (transfer^[n] f) (0,0) := by
  induction n generalizing f with
  | zero => exact openSum_zero f
  | succ n ih =>
    rw [openSum_succ, ih, Function.iterate_succ_apply]
theorem coeff_eq_transfer (n : ℕ) :
    PowerSeries.coeff n dyckSeries = (transfer^[n] acceptDiagonal) (0,0) :=
  (coeff_eq_openSum n).trans (openSum_eq_iterate n _)
end Elizalde.Folding
end

section
noncomputable section
namespace Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators
def T (f : ℕ → Weight) : ℕ → Weight
  | 0 => 2 * f 1
  | h+1 => f h + f (h+2)
def V (f : ℕ → Weight) : ℕ → Weight
  | 0 => Polynomial.X * f 0
  | h+1 => f (h+1)
def H (f : ℕ → ℕ → Weight) (c d : ℕ) : Weight :=
  V (fun v => T (fun u => f u v) c) d + V (fun u => T (fun v => f u v) d) c
def base (c d : ℕ) : Weight :=
  (if d = 0 then 1 else 0) - (if c = 0 then 1 else 0)
def kernel (n : ℕ) := H^[n] base
def walks (n : ℕ) := transfer^[n] acceptDiagonal
theorem H_neg (f : ℕ → ℕ → Weight) (c d : ℕ) :
    H (fun u v => -f u v) c d = -H f c d := by
  cases c <;> cases d <;> simp [H, T, V] <;> ring
theorem kernel_skew (n c d : ℕ) : kernel n c d = -kernel n d c := by
  induction n generalizing c d with
  | zero => simp [kernel, base]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change H (kernel n) c d = -H (kernel n) d c
    have hs : (fun u v => kernel n v u) = (fun u v => -kernel n u v) :=
      funext fun u => funext fun v => ih v u
    calc
      _ = H (fun u v => kernel n v u) d c := add_comm _ _
      _ = _ := by rw [hs, H_neg]
private theorem walks_succ (n : ℕ) : walks (n+1) = transfer (walks n) := by
  simp only [walks, Function.iterate_succ_apply']
theorem walks_swap (n : ℕ) (x y : ℤ) : walks n (x,y) = walks n (y,x) := by
  induction n generalizing x y with
  | zero =>
    simp [walks, acceptDiagonal, diagonal, eq_comm]
  | succ n ih =>
    rw [walks_succ]
    unfold transfer
    conv_rhs => rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
    apply Finset.sum_congr rfl
    rintro ⟨b,c⟩ _
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, next, quadrant, diagonal]
    rw [ih (x+step b) (y+step c)]
    have q : (0 ≤ x+step b ∧ 0 ≤ y+step c) ↔ (0 ≤ y+step c ∧ 0 ≤ x+step b) := and_comm
    have d : x+step b = y+step c ↔ y+step c = x+step b := eq_comm
    simp only [q, d, eq_comm (a := x) (b := y)]
    congr 1
theorem kernel_diag (n c : ℕ) : kernel n c c = 0 :=
  CharZero.eq_neg_self_iff.mp (kernel_skew n c c)
private theorem walks_at_zero (n : ℕ) : walks (n+1) (0,0) = Polynomial.X * walks n (1,1) := by
  rw [walks_succ]
  norm_num [transfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, quadrant, diagonal]
private theorem walks_at_equal (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,x) = Polynomial.X * walks n (x-1,x-1) + Polynomial.X * walks n (x+1,x+1) +
      2 * walks n (x+1,x-1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x+1 ≠ x+(-1) := by omega
  simp only [transfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
    if_false, if_true, quadrant, diagonal, hh, hk, hd, Ne.symm hd, and_self,
    and_false, and_true, one_mul]
  rw [walks_swap n (x+(-1)) (x+1)]
  ring
private theorem walks_at_wall (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,0) = walks n (x-1,1) + walks n (x+1,1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x ≠ 0 := by omega
  simp [transfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hh, hk, hd, sub_eq_add_neg, add_comm]
private theorem walks_inside (n : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    walks (n+1) (x,y) = walks n (x-1,y-1) + walks n (x+1,y+1) +
      (walks n (x-1,y+1) + walks n (x+1,y-1)) := by
  rw [walks_succ]
  have hx' : 0 ≤ x+(-1) := by omega
  have hy' : 0 ≤ y+(-1) := by omega
  have hx'' : 0 ≤ x+1 := by omega
  have hy'' : 0 ≤ y+1 := by omega
  simp [transfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hx', hy', hx'', hy'', hxy, sub_eq_add_neg]
  abel
private theorem kernel_succ (n c d : ℕ) : kernel (n+1) c d = H (kernel n) c d := by
  simp [kernel, Function.iterate_succ_apply']
theorem kernel_at (n g d : ℕ) :
    kernel n (d+g+1) d = walks n (2*(d : ℤ)+g,g) := by
  induction n generalizing d g with
  | zero =>
    have h : 2*(d : ℤ)+g = g ↔ d=0 := by omega
    simp [kernel, walks, base, acceptDiagonal, diagonal, h]
  | succ n ih =>
    have ev (c d g : ℕ) (h : c = d+g+1) :
        kernel n c d = walks n (2*(d : ℤ)+g,g) := h ▸ ih g d
    cases d with
    | zero =>
      cases g with
      | zero =>
        simp [kernel_succ, H, T, V, kernel_diag, walks_at_zero, ev 2 0 1 (by decide)]
      | succ g =>
        simp only [Nat.cast_zero, mul_zero, zero_add, kernel_succ, H, T, V]
        rw [walks_at_equal _ _ (by positivity)]
        rw [ev (g+1) 0 g (by omega), ev (g+1+2) 0 (g+2) (by omega),
          ev (g+1+1) 1 g (by omega)]
        push_cast
        ring_nf
    | succ d =>
      cases g with
      | zero =>
        simp only [Nat.cast_zero, add_zero, kernel_succ, H, T, V, kernel_diag, zero_add]
        rw [walks_at_wall _ _ (by positivity), ev (d+1+2) (d+1) 1 (by omega),
          ev (d+1+1) d 1 (by omega)]
        push_cast
        ring_nf
      | succ g =>
        simp only [kernel_succ, H, T, V]
        rw [walks_inside _ _ _ (by positivity) (by positivity) (by push_cast; omega)]
        rw [ev (d+1+(g+1)) (d+1) g (by omega),
          ev (d+1+(g+1)+2) (d+1) (g+2) (by omega),
          ev (d+1+(g+1)+1) d (g+2) (by omega),
          ev (d+1+(g+1)+1) (d+2) g (by omega)]
        push_cast
        ring_nf
theorem kernel_origin (n : ℕ) : kernel n 1 0 = walks n (0,0) := by
  simpa using kernel_at n 0 0
theorem coeff_eq_quadrant (n : ℕ) :
    PowerSeries.coeff n dyckSeries = (H^[n] base) 1 0 :=
  (coeff_eq_transfer n).trans (kernel_origin n).symm
end Elizalde.CommonKernel
end
end

section
noncomputable section
namespace Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874
def boundaryFactor {R : Type*} [One R] (s : R) : ℕ → R
  | 0 => s
  | _+1 => 1
def lineStep {R : Type*} [Semiring R] (f : ℕ → R) : ℕ → R
  | 0 => 2 * f 1
  | h+1 => f h + f (h+2)
def weightedH {R : Type*} [Semiring R] (s : R) (f : ℕ → ℕ → R) (c d : ℕ) : R :=
  boundaryFactor s d * lineStep (fun u => f u d) c +
  boundaryFactor s c * lineStep (fun v => f c v) d
def terminal {R : Type*} [Ring R] (c d : ℕ) : R :=
  (if d=0 then 1 else 0) - (if c=0 then 1 else 0)
theorem map_weightedH {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (s : R)
    (f : ℕ → ℕ → R) (c d : ℕ) :
    φ (weightedH s f c d) = weightedH (φ s) (fun i j => φ (f i j)) c d := by
  cases c <;> cases d <;> simp [weightedH, boundaryFactor, lineStep, two_mul]
theorem map_terminal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c d : ℕ) :
    φ (terminal c d) = terminal c d := by cases c <;> cases d <;> simp [terminal]
theorem map_H {R : Type*} [CommRing R] (φ : Weight →+* R) (f : ℕ → ℕ → Weight) (c d : ℕ) :
    φ (H f c d) = weightedH (φ Polynomial.X) (fun u v => φ (f u v)) c d := by
  cases c <;> cases d <;> simp [H, T, V, weightedH, boundaryFactor, lineStep, two_mul]
theorem map_kernel {R : Type*} [CommRing R] (φ : Weight →+* R) (n c d : ℕ) :
    φ (kernel n c d) = (weightedH (φ Polynomial.X))^[n] terminal c d := by
  induction n generalizing c d with
  | zero =>
    cases c <;> cases d <;> simp [kernel, base, terminal]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change φ (H (kernel n) c d) = _
    rw [map_H]
    congr 1
    exact funext fun i => funext fun j => ih i j
theorem conjugacy {K : Type*} [Field K] [CharZero K] (z s : K) (hs : s ≠ 0)
    (f : ℕ → ℕ → K) (h00 : f 0 0 = 0) (c d : ℕ) :
    boundaryFactor s⁻¹ c * boundaryFactor s⁻¹ d * (f c d - z*weightedH s f c d) =
      f c d - Resolvent.plane z s f c d := by
  cases c <;> cases d <;> simp [weightedH, boundaryFactor, lineStep, Resolvent.plane,
    Resolvent.line, Resolvent.shift, h00] <;> field_simp <;> ring
theorem terminal_factor {K : Type*} [Field K] (s : K) (c d : ℕ) :
    boundaryFactor s⁻¹ c * boundaryFactor s⁻¹ d * terminal c d =
      s⁻¹ * terminal c d := by
  cases c <;> cases d <;> simp [boundaryFactor, terminal]
theorem of_separated {K : Type*} [Field K] [CharZero K] (z s : K) (hs : s ≠ 0)
    (f : ℕ → ℕ → K) (h00 : f 0 0 = 0)
    (heq : ∀ c d, f c d - Resolvent.plane z s f c d = s⁻¹ * terminal c d)
    (c d : ℕ) : f c d = terminal c d + z*weightedH s f c d := by
  have hf (j : ℕ) : boundaryFactor s⁻¹ j ≠ 0 := by cases j <;> simp [boundaryFactor, hs]
  have hh := (conjugacy z s hs f h00 c d).trans (heq c d)
  rw [← terminal_factor s c d] at hh
  have he := (mul_right_inj' (mul_ne_zero (hf c) (hf d))).mp hh
  linear_combination he
section Series
variable {R : Type*} [CommRing R]
def quadrantSeries (s : R) (c d : ℕ) : PowerSeries R :=
  PowerSeries.mk (fun n => (weightedH s)^[n] terminal c d)
theorem coeff_weightedH (s : R) (f : ℕ → ℕ → PowerSeries R) (n c d : ℕ) :
    PowerSeries.coeff n (weightedH (PowerSeries.C s) f c d) =
      weightedH s (fun i j => PowerSeries.coeff n (f i j)) c d := by
  cases c <;> cases d <;>
    simp [weightedH, boundaryFactor, lineStep, PowerSeries.coeff_C_mul, two_mul]
theorem quadrantSeries_equation (s : R) (c d : ℕ) :
    quadrantSeries s c d = PowerSeries.C (terminal c d) +
      PowerSeries.X * weightedH (PowerSeries.C s) (quadrantSeries s) c d := by
  apply PowerSeries.ext
  rintro (_ | n)
  · simp [quadrantSeries]
  · simp only [quadrantSeries, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C,
      Nat.succ_ne_zero, if_false, zero_add, PowerSeries.coeff_succ_X_mul,
      coeff_weightedH, Function.iterate_succ_apply']
theorem quadrantSeries_unique (s : R) (f : ℕ → ℕ → PowerSeries R)
    (heq : ∀ c d, f c d = PowerSeries.C (terminal c d) +
      PowerSeries.X * weightedH (PowerSeries.C s) f c d) :
    f = quadrantSeries s := by
  have hc (n : ℕ) (c d : ℕ) : PowerSeries.coeff n (f c d) =
      (weightedH s)^[n] terminal c d := by
    induction n generalizing c d with
    | zero =>
      have h := congrArg (PowerSeries.coeff 0) (heq c d)
      simpa using h
    | succ n ih =>
      have h := congrArg (PowerSeries.coeff (n+1)) (heq c d)
      simp only [map_add, PowerSeries.coeff_C, Nat.succ_ne_zero, if_false, zero_add,
        PowerSeries.coeff_succ_X_mul, coeff_weightedH] at h
      rw [h, Function.iterate_succ_apply']
      congr 1
      exact funext fun i => funext fun j => ih i j
  funext c d
  apply PowerSeries.ext
  intro n
  simpa only [quadrantSeries, PowerSeries.coeff_mk] using hc n c d
theorem official_series_origin (φ : Weight →+* R) :
    PowerSeries.map φ dyckSeries = quadrantSeries (φ Polynomial.X) 1 0 := by
  apply PowerSeries.ext
  intro n
  rw [PowerSeries.coeff_map, coeff_eq_quadrant]
  simpa only [quadrantSeries, PowerSeries.coeff_mk, kernel] using map_kernel φ n 1 0
theorem official_series_corner (φ : Weight →+* R) :
    quadrantSeries (φ Polynomial.X) 0 0 = 0 := by
  apply PowerSeries.ext
  intro n
  simp only [quadrantSeries, PowerSeries.coeff_mk, map_zero]
  rw [← map_kernel φ n 0 0, kernel_diag, map_zero]
theorem recognize_separated {K : Type*} [Field K] [CharZero K]
    (s : R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (PowerSeries.C s) ≠ 0) (f : ℕ → ℕ → PowerSeries R)
    (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) -
      Resolvent.plane (ι PowerSeries.X) (ι (PowerSeries.C s)) (fun i j => ι (f i j)) c d =
        (ι (PowerSeries.C s))⁻¹ * terminal c d) :
    f = quadrantSeries s := by
  apply quadrantSeries_unique
  intro c d
  apply hinj
  rw [map_add, map_mul, map_weightedH]
  have hbase := map_terminal (ι.comp PowerSeries.C) c d
  change ι (PowerSeries.C (terminal c d)) = terminal c d at hbase
  rw [hbase]
  apply of_separated _ _ hs (fun i j => ι (f i j)) _ heq
  simp [h00]
theorem official_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (φ : Weight →+* R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (PowerSeries.C (φ Polynomial.X)) ≠ 0) (f : ℕ → ℕ → PowerSeries R)
    (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X)
      (ι (PowerSeries.C (φ Polynomial.X))) (fun i j => ι (f i j)) c d =
      (ι (PowerSeries.C (φ Polynomial.X)))⁻¹ * terminal c d) :
    PowerSeries.map φ dyckSeries = f 1 0 := by
  rw [recognize_separated _ ι hinj hs f h00 heq, official_series_origin]
end Series
end Elizalde.CommonKernel
end
end

section
noncomputable section
namespace Elizalde.Homogeneous
open scoped BigOperators
open Polynomial
variable {R : Type*} [CommRing R]
abbrev Series (R : Type*) [CommRing R] := PowerSeries (Polynomial R)
def substitute (f : Series R) : Series R :=
  PowerSeries.mk fun k => ∑ j ∈ Finset.range (k+1),
    Polynomial.monomial j ((taylor 1 (PowerSeries.coeff (k-j) f)).coeff j)
theorem double_coeff (f : Series R) (k j : ℕ) :
    (PowerSeries.coeff k (substitute f)).coeff j =
      if j ≤ k then (taylor 1 (PowerSeries.coeff (k-j) f)).coeff j else 0 := by
  simp [substitute, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
    Finset.sum_ite_eq']
theorem recover (f : Series R) (n j : ℕ) :
    (PowerSeries.coeff (n+j) (substitute f)).coeff j =
      (taylor 1 (PowerSeries.coeff n f)).coeff j := by
  simp [double_coeff]
theorem substitute_injective : Function.Injective (substitute (R := R)) := by
  intro f g he
  apply PowerSeries.ext
  intro n
  apply Polynomial.taylor_injective 1
  apply Polynomial.ext
  intro j
  rw [← recover, he, recover]
@[simp] theorem substitute_zero : substitute (0 : Series R) = 0 := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp [double_coeff]
theorem substitute_add (f g : Series R) :
    substitute (f+g) = substitute f + substitute g := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  by_cases hj : j ≤ k <;> simp [double_coeff, hj]
theorem substitute_X_mul (f : Series R) :
    substitute (PowerSeries.X*f) = PowerSeries.X*substitute f := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  cases k with
  | zero => rw [double_coeff]; cases j <;> simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, double_coeff, double_coeff]
    by_cases hj : j ≤ k
    · rw [if_pos hj, if_pos (by omega : j ≤ k+1)]
      have he : k+1-j = (k-j)+1 := by omega
      rw [he, PowerSeries.coeff_succ_X_mul]
    · by_cases he : j = k+1
      · subst j
        simp
      · simp [hj, show ¬ j ≤ k+1 by omega]
theorem substitute_shifted_weight_mul (f : Series R) :
    substitute (PowerSeries.C (Polynomial.X-1)*f) =
      PowerSeries.X*(PowerSeries.C Polynomial.X*substitute f) := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  have hs : taylor (1 : R) (Polynomial.X-1) = Polynomial.X := by
    simp [Polynomial.taylor_apply]
  cases k with
  | zero =>
    rw [double_coeff]
    simp only [PowerSeries.coeff_C_mul, Polynomial.taylor_mul, hs]
    cases j <;> simp
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_C_mul, double_coeff]
    simp only [PowerSeries.coeff_C_mul, Polynomial.taylor_mul, hs]
    cases j with
    | zero => simp
    | succ j =>
      simp only [Polynomial.coeff_X_mul, double_coeff, Nat.succ_le_succ_iff,
        Nat.succ_sub_succ_eq_sub]
def weightEval : Polynomial R →+* Series R :=
  Polynomial.eval₂RingHom (PowerSeries.C.comp Polynomial.C)
    (1 + PowerSeries.X * PowerSeries.C Polynomial.X)
@[simp] theorem weightEval_C (a : R) :
    weightEval (Polynomial.C a) = PowerSeries.C (Polynomial.C a) := by simp [weightEval]
@[simp] theorem weightEval_X :
    weightEval (Polynomial.X : Polynomial R) =
      1 + PowerSeries.X * PowerSeries.C Polynomial.X := by simp [weightEval]
theorem substitute_weight_mul (f : Series R) :
    substitute (PowerSeries.C Polynomial.X*f) = weightEval Polynomial.X*substitute f := by
  have he : PowerSeries.C Polynomial.X*f = PowerSeries.C (Polynomial.X-1)*f+f := by
    rw [map_sub, map_one]
    ring
  rw [he, substitute_add, substitute_shifted_weight_mul, weightEval_X]
  ring
theorem substitute_scalar_mul (a : R) (f : Series R) :
    substitute (PowerSeries.C (Polynomial.C a)*f) =
      PowerSeries.C (Polynomial.C a)*substitute f := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp only [double_coeff, PowerSeries.coeff_C_mul, Polynomial.taylor_mul,
    Polynomial.taylor_C, Polynomial.coeff_C_mul]
  by_cases hj : j ≤ k <;> simp [hj]
theorem substitute_C_mul (p : Polynomial R) (f : Series R) :
    substitute (PowerSeries.C p*f) = weightEval p*substitute f := by
  induction p using Polynomial.induction_on generalizing f with
  | C a => rw [weightEval_C, substitute_scalar_mul]
  | add p q hp hq =>
    rw [map_add, add_mul, substitute_add, hp, hq, map_add, add_mul]
  | monomial n a ih =>
    rw [pow_succ, ← mul_assoc, map_mul, mul_assoc, ih, substitute_weight_mul]
    simp only [map_mul, mul_assoc]
@[simp] theorem substitute_one : substitute (1 : Series R) = 1 := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  rw [double_coeff]
  cases k with
  | zero => cases j <;> simp [Polynomial.coeff_one]
  | succ k =>
    by_cases hj : j ≤ k+1
    · rw [if_pos hj]
      by_cases he : j = k+1
      · subst j
        simp [Polynomial.coeff_one]
      · have hp : k+1-j ≠ 0 := by omega
        simp [PowerSeries.coeff_one, hp]
    · simp [hj]
theorem substitute_C (p : Polynomial R) : substitute (PowerSeries.C p) = weightEval p := by
  simpa using substitute_C_mul p (1 : Series R)
theorem substitute_mul (f g : Series R) : substitute (f*g) = substitute f*substitute g := by
  apply PowerSeries.ext
  intro n
  induction n generalizing f with
  | zero =>
    have h := PowerSeries.eq_X_mul_shift_add_const f
    conv_lhs => rw [h, add_mul, mul_assoc, substitute_add, substitute_X_mul, substitute_C_mul]
    conv_rhs => rw [h, substitute_add, substitute_X_mul, substitute_C, add_mul, mul_assoc]
    simp
  | succ n ih =>
    have h := PowerSeries.eq_X_mul_shift_add_const f
    conv_lhs => rw [h, add_mul, mul_assoc, substitute_add, substitute_X_mul, substitute_C_mul]
    conv_rhs => rw [h, substitute_add, substitute_X_mul, substitute_C, add_mul, mul_assoc]
    simp only [map_add, PowerSeries.coeff_succ_X_mul, ih]
def substituteHom : Series R →+* Series R where
  toFun := substitute
  map_zero' := substitute_zero
  map_add' := substitute_add
  map_one' := substitute_one
  map_mul' := substitute_mul
theorem substitute_X : substitute (PowerSeries.X : Series R) = PowerSeries.X := by
  simpa using substitute_X_mul (1 : Series R)
def eulerT (f : Series R) : Series R :=
  PowerSeries.X * PowerSeries.derivative (Polynomial R) f
def eulerX (f : Series R) : Series R :=
  PowerSeries.mk fun n => Polynomial.X * (PowerSeries.coeff n f).derivative
theorem coeff_eulerT (f : Series R) (k : ℕ) :
    PowerSeries.coeff k (eulerT f) = (k : Polynomial R) * PowerSeries.coeff k f := by
  cases k with
  | zero => simp [eulerT]
  | succ k => simp [eulerT, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, mul_comm]
theorem coeff_eulerX (f : Series R) (k j : ℕ) :
    (PowerSeries.coeff k (eulerX f)).coeff j =
      (j : R) * (PowerSeries.coeff k f).coeff j := by
  cases j with
  | zero => simp [eulerX]
  | succ j => simp [eulerX, Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]
private theorem poly_nat_mul_coeff (k j : ℕ) (p : Polynomial R) :
    ((k : Polynomial R) * p).coeff j = (k : R) * p.coeff j := by
  rw [← Polynomial.C_eq_natCast, Polynomial.coeff_C_mul]
theorem substitute_euler (f : Series R) :
    substitute (eulerT f) = eulerT (substitute f) - eulerX (substitute f) := by
  apply PowerSeries.ext
  intro k
  apply Polynomial.ext
  intro j
  simp only [map_sub, Polynomial.coeff_sub, coeff_eulerT, coeff_eulerX, double_coeff,
    poly_nat_mul_coeff]
  by_cases hj : j ≤ k
  · rw [if_pos hj, if_pos hj, Polynomial.taylor_mul]
    have hn (v : ℕ) : taylor (1 : R) (v : Polynomial R) = v := by
      exact map_natCast (taylorAlgHom (1 : R)) v
    rw [hn, poly_nat_mul_coeff, Nat.cast_sub hj]
    ring
  · simp [hj]
theorem substitute_derivative (f : Series R) :
    PowerSeries.X * substitute (PowerSeries.derivative (Polynomial R) f) =
      eulerT (substitute f) - eulerX (substitute f) := by
  rw [← substitute_X_mul]
  exact substitute_euler f
end Elizalde.Homogeneous
end
end

section
noncomputable section
namespace Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874 Elizalde.Homogeneous
variable {R : Type*} [CommRing R]
private theorem weightedH_sub {A : Type*} [CommRing A] (s : A) (f g : ℕ → ℕ → A) (c d : ℕ) :
    weightedH s (fun i j => f i j - g i j) c d = weightedH s f c d - weightedH s g c d := by
  cases c <;> cases d <;> simp only [weightedH, boundaryFactor, lineStep] <;> ring
private theorem weightedH_dvd {A : Type*} [CommRing A] (s a : A) (f : ℕ → ℕ → A)
    (ha : ∀ i j, a ∣ f i j) (c d : ℕ) : a ∣ weightedH s f c d := by
  have step (g : ℕ → A) (hg : ∀ i, a ∣ g i) (b : ℕ) : a ∣ lineStep g b := by
    cases b with
    | zero => exact dvd_mul_of_dvd_right (hg 1) 2
    | succ b => exact dvd_add (hg b) (hg (b+2))
  exact dvd_add (dvd_mul_of_dvd_right (step _ (fun i => ha i d) c) _)
    (dvd_mul_of_dvd_right (step _ (fun j => ha c j) d) _)
theorem variable_weight_unique (s : PowerSeries R) (b f g : ℕ → ℕ → PowerSeries R)
    (hf : ∀ c d, f c d = b c d + PowerSeries.X * weightedH s f c d)
    (hg : ∀ c d, g c d = b c d + PowerSeries.X * weightedH s g c d) : f = g := by
  let diff := fun c d => f c d - g c d
  have hstep (c d : ℕ) : diff c d = PowerSeries.X * weightedH s diff c d := by
    change f c d - g c d = _
    rw [hf c d, hg c d]
    dsimp only [diff]
    rw [weightedH_sub]
    ring
  have hd (k c d : ℕ) : (PowerSeries.X : PowerSeries R)^k ∣ diff c d := by
    induction k generalizing c d with
    | zero => simp
    | succ k ih =>
      rw [hstep, pow_succ']
      exact mul_dvd_mul_left _ (weightedH_dvd s _ diff ih c d)
  funext c d
  apply sub_eq_zero.mp
  apply PowerSeries.ext
  intro n
  simpa [diff] using (PowerSeries.X_pow_dvd_iff.mp (hd (n+1) c d) n (by omega))
theorem official_mapped_eq (χ : PowerSeries Weight →+* PowerSeries R)
    (hx : χ PowerSeries.X = PowerSeries.X) (s : PowerSeries R)
    (hs : χ (PowerSeries.C Polynomial.X) = s) (f : ℕ → ℕ → PowerSeries R)
    (heq : ∀ c d, f c d = PowerSeries.C (terminal c d) + PowerSeries.X * weightedH s f c d) :
    χ dyckSeries = f 1 0 := by
  let g := fun c d => χ (quadrantSeries (Polynomial.X : Weight) c d)
  have hg (c d : ℕ) : g c d = PowerSeries.C (terminal c d) + PowerSeries.X * weightedH s g c d := by
    change χ (quadrantSeries _ c d) = _
    rw [quadrantSeries_equation, map_add, map_mul, hx, map_weightedH, hs]
    have hbase := map_terminal (χ.comp PowerSeries.C) c d
    have hbase' := map_terminal (PowerSeries.C : R →+* PowerSeries R) c d
    exact congrArg (fun a => a+_) (hbase.trans hbase'.symm)
  have hh := congrFun (congrFun (variable_weight_unique _ _ _ _ hg heq) 1) 0
  have ho : dyckSeries = quadrantSeries (Polynomial.X : Weight) 1 0 := by
    simpa using (official_series_origin (RingHom.id Weight))
  rw [ho]
  exact hh
theorem official_mapped_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (χ : PowerSeries Weight →+* PowerSeries R) (hx : χ PowerSeries.X = PowerSeries.X)
    (s : PowerSeries R) (hsχ : χ (PowerSeries.C Polynomial.X) = s)
    (ι : PowerSeries R →+* K) (hinj : Function.Injective ι) (hs : ι s ≠ 0)
    (f : ℕ → ℕ → PowerSeries R) (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X) (ι s)
      (fun i j => ι (f i j)) c d = (ι s)⁻¹ * terminal c d) :
    χ dyckSeries = f 1 0 := by
  apply official_mapped_eq χ hx s hsχ
  intro c d
  apply hinj
  rw [map_add, map_mul, map_weightedH]
  have hbase := map_terminal (ι.comp PowerSeries.C) c d
  change ι (PowerSeries.C (terminal c d)) = terminal c d at hbase
  rw [hbase]
  apply of_separated _ _ hs (fun i j => ι (f i j)) _ heq
  simp [h00]
def homogeneousMap (η : Weight →+* R) : PowerSeries Weight →+* PowerSeries R :=
  (PowerSeries.map η).comp substituteHom
def homogeneousMark (η : Weight →+* R) : PowerSeries R :=
  1 + PowerSeries.X * PowerSeries.C (η Polynomial.X)
theorem homogeneousMap_injective (η : Weight →+* R) (hη : Function.Injective η) :
    Function.Injective (homogeneousMap η) :=
  (PowerSeries.map_injective _ hη).comp substitute_injective
theorem homogeneousMap_time (η : Weight →+* R) :
    homogeneousMap η PowerSeries.X = PowerSeries.X := by
  change PowerSeries.map η (substitute PowerSeries.X) = _
  rw [substitute_X, PowerSeries.map_X]
theorem homogeneousMap_mark (η : Weight →+* R) :
    homogeneousMap η (PowerSeries.C Polynomial.X) = homogeneousMark η := by
  change PowerSeries.map η (substitute (PowerSeries.C Polynomial.X)) = _
  simp only [substitute_C, weightEval_X, map_add, map_one, map_mul, PowerSeries.map_X,
    PowerSeries.map_C, homogeneousMark]
theorem homogeneous_eq_of_separated {K : Type*} [Field K] [CharZero K]
    (η : Weight →+* R) (ι : PowerSeries R →+* K) (hinj : Function.Injective ι)
    (hs : ι (homogeneousMark η) ≠ 0)
    (f : ℕ → ℕ → PowerSeries R) (h00 : f 0 0 = 0)
    (heq : ∀ c d, ι (f c d) - Resolvent.plane (ι PowerSeries.X) (ι (homogeneousMark η))
      (fun i j => ι (f i j)) c d = (ι (homogeneousMark η))⁻¹ * terminal c d) :
    homogeneousMap η dyckSeries = f 1 0 :=
  official_mapped_eq_of_separated _ (homogeneousMap_time η) _ (homogeneousMap_mark η)
    ι hinj hs f h00 heq
end Elizalde.CommonKernel
end
end

section
noncomputable section
namespace Elizalde.PhysicalPeriod
open Elizalde.FormalBranch Elizalde.FormalContour Elizalde.ContourPair
open Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874
local instance (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) := laurentCharZero k
variable {K : Type*} [Field K]
private theorem int_add (f g : PowerSeries (LaurentSeries K)) :
    integrate (f+g) = integrate f + integrate g := by
  ext n
  simp [integrate]
private theorem int_zero : integrate (0 : PowerSeries (LaurentSeries K)) = 0 := by
  ext n
  simp [integrate]
private theorem int_line (t m : PowerSeries K) (f : ℕ → PowerSeries (LaurentSeries K)) (h : ℕ) :
    integrate (lineR (scal t) (scal m) f h) = lineR t m (fun i => integrate (f i)) h := by
  cases h with
  | zero =>
    simp only [lineR, int_add]
    rw [show (1-scal m) = scal (1-m) by simp,
      show 2*scal t*scal m = scal (2*t*m) by simp only [map_mul, map_ofNat],
      integrate_scalar_mul, integrate_scalar_mul]
  | succ h => simp only [lineR, integrate_scalar_mul, int_add]
private theorem int_plane (t m : PowerSeries K) (f : ℕ → ℕ → PowerSeries (LaurentSeries K)) (c d : ℕ) :
    integrate (planeR (scal t) (scal m) f c d) =
      planeR t m (fun i j => integrate (f i j)) c d := by
  simp only [planeR, int_add, int_line]
variable [CharZero K]
theorem residue_equation (x : K) (c d : ℕ) :
    integrate (kernel x c d) - planeR PowerSeries.X (imark x)
      (fun i j => integrate (kernel x i j)) c d = terminal c d := by
  have he := congrArg integrate (physical_equation x c d)
  rw [integrate_sub, ← PowerSeries.map_X HahnSeries.C, int_plane] at he
  cases c <;> cases d <;>
    simpa only [terminal, if_true, Nat.succ_ne_zero, if_false, zero_mul, mul_zero,
      one_mul, mul_one, int_add, integrate_sub, integrate_rights, left_free, left_ret,
      sub_zero, zero_sub, add_zero, zero_add, sub_self, int_zero] using he
private theorem plane_scale {A : Type*} [CommRing A] (t m a : A) (f : ℕ → ℕ → A) (c d : ℕ) :
    planeR t m (fun i j => a*f i j) c d = a*planeR t m f c d := by
  cases c <;> cases d <;> simp only [planeR, lineR] <;> ring
theorem official_period (η : Weight →+* K) :
    homogeneousMap η OMA.S_arxiv_2002_12874.dyckSeries =
      imark (η Polynomial.X) * integrate (kernel (η Polynomial.X) 1 0) := by
  let x := η Polynomial.X
  let ι := HahnSeries.ofPowerSeries ℤ K
  have hu := mark_at ι x
  have hs := left_ne_zero_of_mul_eq_one hu
  have hm := imark_at ι x
  apply homogeneous_eq_of_separated η ι HahnSeries.ofPowerSeries_injective hs
    (fun i j => imark x * integrate (kernel x i j)) (by simp [physical_diagonal])
  intro c d
  change _ - Resolvent.plane _ (ι (mark x)) _ _ _ = _
  rw [← map_planeR ι PowerSeries.X (imark x) _ hm, ← map_sub, plane_scale,
    ← mul_sub, residue_equation, map_mul, hm, map_terminal]
  rfl
end Elizalde.PhysicalPeriod
end
end

section
noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.FormalBranch
open HahnSeries PowerSeries
variable {K : Type*} [Field K]
abbrev TField (K : Type*) [Field K] := LaurentSeries (LaurentSeries K)
def wF : TField K := outer coordinate
def zF : TField K := outer X
def cF (x : K) : TField K := outer (scalar (weight x))
def smallL : TField K := outer (Elizalde.FormalBranch.root (wl : LaurentSeries K))
def smallR : TField K := outer (Elizalde.FormalBranch.root (wr : LaurentSeries K))
def aF : TField K := wF-2*zF*smallL
def bF : TField K := outer (regular physicalB)
theorem inv_coords : (coordinate : PowerSeries (LaurentSeries K))*PowerSeries.C wl = 1 ∧
    (1-coordinate : PowerSeries (LaurentSeries K))*PowerSeries.C wr=1 := by
  obtain ⟨ha,hb⟩ := local_coords (K := K)
  constructor
  · simp only [coordinate,← map_mul,ha,map_one]
  · rw [coordinate,← map_one PowerSeries.C,← map_sub,← map_mul,hb,map_one]
theorem b_right : (bF : TField K) = 1-wF-2*zF*smallR := by
  have hm : regular (physicalB : LocalRing K) =
      1-coordinate-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K) := by
    change (PowerSeries.map (ofPowerSeries ℤ K)) (1-localW-2*X*Elizalde.FormalBranch.root yr) = _
    simp only [map_sub,map_mul,map_ofNat,map_one,map_X,CharacterReflection.map_root]
    change 1-regular localW-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K) = _
    rw [regular_w]
  simp only [bF,hm,map_sub,map_mul,map_one,map_ofNat,zF,wF,smallR]
theorem b_branch : regular (physicalB : LocalRing K) =
    (1-coordinate)*CharacterReflection.branch (wr : LaurentSeries K) := by
  apply (ofPowerSeries_injective (Γ := ℤ))
  change bF = outer ((1-coordinate)*CharacterReflection.branch (wr : LaurentSeries K))
  rw [b_right]
  have hc := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul,map_sub,map_one] at hc
  simp only [CharacterReflection.branch,map_mul,map_sub,map_one,map_ofNat,wF,zF,smallR]
  linear_combination (norm := ring_nf) (2*outer X*outer (Elizalde.FormalBranch.root wr))*hc
theorem ab_squares :
    (aF : TField K)^2=wF^2-(2*zF)^2 ∧ (bF : TField K)^2=(1-wF)^2-(2*zF)^2 := by
  have hw := congrArg outer (inv_coords (K := K)).1
  rw [map_mul,map_one] at hw
  have hw' : (wF : TField K)*outer (PowerSeries.C (wl : LaurentSeries K)) = 1 := hw
  have he := root_at (K := TField K) (A := LaurentSeries K) outer (wl : LaurentSeries K) (wF : TField K) hw'
  constructor
  · change (wF-2*zF*smallL)^2=wF^2-(2*zF)^2
    change zF*smallL^2-wF*smallL+zF=0 at he
    linear_combination (norm := ring_nf) 4*zF*he
  · have hb := congrArg (fun u : LocalRing K => outer (regular u)) (physicalB_sq (K := K))
    change outer ((PowerSeries.map (ofPowerSeries ℤ K)) _) = outer ((PowerSeries.map (ofPowerSeries ℤ K)) _) at hb
    simp only [map_pow,map_sub,map_one,map_mul,map_ofNat,map_X] at hb
    change bF^2 = (1-outer (regular localW))^2-4*zF^2 at hb
    rw [regular_w] at hb
    change (bF : TField K)^2=(1-outer coordinate)^2-(2*zF)^2
    linear_combination hb
private theorem cc_ne {f : PowerSeries (LaurentSeries K)} (h : constantCoeff f≠0) : outer f≠0 := by
  intro hh
  have hf := ofPowerSeries_injective (hh.trans (map_zero outer).symm)
  exact h (by simp [hf])
private theorem cc_scalar (a : PowerSeries K) :
    constantCoeff (scalar a) = HahnSeries.C (constantCoeff a) := by
  rw [← coeff_zero_eq_constantCoeff_apply, scalar, coeff_map,coeff_zero_eq_constantCoeff_apply]
theorem basic_nonzero (q : K) : (zF : TField K)≠0 ∧ (wF : TField K)-2*zF≠0 ∧ 1-(wF : TField K)-2*zF≠0 ∧
    p (cF q) (2*zF) wF≠0 ∧ p (cF q) (2*zF) (1-wF)≠0 ∧
    1+(cF q)^2≠0 ∧ cF q+1≠0 := by
  let L := (HahnSeries.single (1 : ℤ) (1 : K))
  obtain ⟨hu,hv⟩ := local_coords (K := K)
  have hl : L ≠ 0 := left_ne_zero_of_mul_eq_one hu
  have hr : 1-L ≠ 0 := left_ne_zero_of_mul_eq_one hv
  have ht : (zF : TField K)≠0 := fun h =>
    PowerSeries.X_ne_zero (ofPowerSeries_injective (h.trans (map_zero outer).symm))
  have hx : constantCoeff (scalar (weight q))=0 := by simp [cc_scalar,weight]
  have he : constantCoeff (coordinate : PowerSeries (LaurentSeries K))=L := constantCoeff_C _
  have hm (f : PowerSeries (LaurentSeries K)) (hf : constantCoeff f≠0) : outer f≠0 := cc_ne hf
  refine ⟨ht,?_,?_,?_,?_,?_,?_⟩
  · have hh := hm (coordinate-2*X) (by simp [he,hl])
    simpa only [map_sub,map_mul,map_ofNat,wF,zF] using hh
  · have hh := hm (1-coordinate-2*X) (by simp [he,hr])
    simpa only [map_sub,map_mul,map_ofNat,map_one,wF,zF] using hh
  · have hh := hm (p (scalar (weight q)) (2*X) coordinate) (by simp [p,hx,he,hl])
    simpa only [p,map_sub,map_mul,map_pow,map_one,map_ofNat,wF,zF,cF] using hh
  · have hh := hm (p (scalar (weight q)) (2*X) (1-coordinate)) (by simp [p,hx,he,hr])
    simpa only [p,map_sub,map_mul,map_pow,map_one,map_ofNat,wF,zF,cF] using hh
  · have hh := hm (1+(scalar (weight q))^2) (by simp [hx])
    simpa only [map_add,map_pow,map_one,cF] using hh
  · have hh := hm (scalar (weight q)+1) (by simp [hx])
    simpa only [map_add,map_one,cF] using hh
theorem mixed_nondegenerate (q : K) :
    (zF : TField K)≠0 ∧ 1-2*(wF : TField K)≠0 ∧ (aF : TField K)≠0 ∧ (bF : TField K)≠0 ∧
    (wF : TField K)-2*zF≠0 ∧ 1-(wF : TField K)-2*zF≠0 ∧
    p (cF q) (2*zF) wF≠0 ∧ p (cF q) (2*zF) (1-wF)≠0 := by
  obtain ⟨ht,hw,hv,hp,hq,_,_⟩ := basic_nonzero q
  refine ⟨ht,?_,?_,?_,hw,hv,hp,hq⟩
  · have he : (1-2*(single (1:ℤ) (1:K)) : LaurentSeries K) ≠ 0 := by
      intro h
      have hh := congrArg (fun u : LaurentSeries K => u.coeff 0) h
      simp [two_mul] at hh
    have h := cc_ne (f := 1-2*(coordinate : PowerSeries (LaurentSeries K)))
      (by simpa only [coordinate,map_sub,map_mul,map_one,map_ofNat,constantCoeff_C] using he)
    simpa only [map_sub,map_mul,map_one,map_ofNat,wF] using h
  · have h := cc_ne (f := coordinate-2*X*Elizalde.FormalBranch.root (wl : LaurentSeries K))
      (by simp [coordinate])
    simpa only [map_sub,map_mul,map_ofNat,aF,zF,wF,smallL] using h
  · have h := cc_ne (f := 1-coordinate-2*X*Elizalde.FormalBranch.root (wr : LaurentSeries K))
      (by simpa only [map_sub,map_mul,map_ofNat,constantCoeff_X,mul_zero,zero_mul,sub_zero,
        map_one,coordinate,constantCoeff_C] using left_ne_zero_of_mul_eq_one (local_coords (K := K)).2)
    simpa only [b_right,map_sub,map_mul,map_ofNat,map_one,wF,zF,smallR] using h
end Elizalde.RawBranchBridge
end
end

section
namespace Elizalde.EllipticData
def operator_0_0 : List Int := [0,864,-4320,8928,-9792,6048,-2016,288]
def operator_0_1 : List Int := [0,29952,-149760,344064,-477696,437184,-268608,107904,-25920,2880]
def operator_0_2 : List Int := [0,155520,-919296,2524608,-4133952,4336704,-2952576,1270080,-316224,35136]
def operator_0_3 : List Int := [0,-599040,999936,618240,-1877760,-2151168,9085440,-11341824,7607808,-2963712,633600,-57600]
def operator_0_4 : List Int := [0,-8672256,39246336,-101126400,186094848,-253458432,252179712,-179959296,89664768,-29706240,5905152,-536832]
def operator_0_5 : List Int := [0,-32292864,161150976,-456643584,877470720,-1149588480,976336896,-452164608,-8008704,162232320,-112075776,38992896,-7188480,552960]
def operator_0_6 : List Int := [0,39776256,-466845696,1870743552,-4434966528,7529422848,-9966962688,10432358400,-8409747456,5022210048,-2126739456,601399296,-101836800,7833600]
def operator_0_7 : List Int := [0,-320274432,716783616,1398546432,-6822076416,8934752256,-403931136,-14248906752,22345838592,-18968125440,10427486208,-3896721408,1005711360,-180695040,22118400,-1474560]
def operator_0_8 : List Int := [0,195747840,-712286208,2103459840,657186816,-18497200128,52224884736,-80000483328,77787168768,-49575862272,20060135424,-4416307200,107421696,198402048,-44236800,2949120]
def operator_0_9 : List Int := [0,4062117888,-8681029632,4622548992,-24265261056,126470406144,-292953243648,404773552128,-370454691840,231562297344,-97618477056,26045644800,-3601809408,15286272,56033280,-3735552]
def operator_0_10 : List Int := [0,-4729503744,18516344832,-59842707456,208866557952,-576559497216,1067853447168,-1328305225728,1133280116736,-660495777792,245768847360,-40269103104,-12299649024,10612654080,-3679027200,780435456,-100270080,5898240]
def operator_0_11 : List Int := [0,-15691677696,-758513664,-26717257728,557477068800,-1695695437824,2486583558144,-1966215659520,517776605184,622180368384,-841936994304,505435717632,-169126133760,23819255808,4125818880,-2415722496,401080320,-23592960]
def operator_0_12 : List Int := [0,-2934964224,-23943315456,304384770048,-1635118940160,5006395441152,-9597132668928,12249756598272,-10770505334784,6570227269632,-2710208839680,687832694784,-68133126144,-17343578112,8054046720,-1607270400,200540160,-11796480]
def operator_0_13 : List Int := [0,16609443840,90101514240,66507767808,-2105955581952,6574124040192,-10976800800768,12280576868352,-10002379309056,5970220548096,-2335257133056,243807289344,393843572736,-313844563968,125089873920,-29746003968,4010803200,-235929600]
def operator_0_14 : List Int := [0,0,180873068544,-580226383872,2204976021504,-10720935149568,32845654917120,-63163769290752,82558102536192,-77217479000064,53105373216768,-27119193686016,10243575644160,-2819171549184,553269067776,-76272893952,7379877888,-434110464]
def operator_0_15 : List Int := [0,0,-315579432960,856669814784,807193804800,-6930158321664,14143872565248,-14571889754112,4309449179136,11000233328640,-21028590845952,20706977906688,-13611929960448,6277894766592,-2020346953728,434097881088,-56097767424,3299868672]
def operator_0_16 : List Int := [0,0,0,-770376204288,632970805248,14801707204608,-66436391239680,146941937713152,-207737409503232,204761437569024,-145891553968128,75971508043776,-28735596134400,7734023946240,-1436477816832,180250214400,-15829303296,931135488]
def operator_0_17 : List Int := [0,0,0,597939978240,-339134644224,-14253771718656,66294003007488,-155656724152320,236939617763328,-256078214332416,205332424949760,-124845878673408,58009866731520,-20508246540288,5409456783360,-1017101942784,122997964800,-7235174400]
def operator_0_18 : List Int := [0,0,0,0,164282499072,2816961675264,-21550803714048,67307103584256,-126210432565248,161739341561856,-150489614254080,104687009267712,-54995177177088,21685692530688,-6264075583488,1257888546816,-157437394944,9261023232]
def operator_0_19 : List Int := []
def operator_0_20 : List Int := []
def operator_0_21 : List Int := []
def operator_0_22 : List Int := []
def operator_0_23 : List Int := []
def operator_0_24 : List Int := []
def operator_0_25 : List Int := []
def operator_0_26 : List Int := []
def operator_0_27 : List Int := []
def operator_0 : List (List Int) := [operator_0_0, operator_0_1, operator_0_2, operator_0_3, operator_0_4, operator_0_5, operator_0_6, operator_0_7, operator_0_8, operator_0_9, operator_0_10, operator_0_11, operator_0_12, operator_0_13, operator_0_14, operator_0_15, operator_0_16, operator_0_17, operator_0_18, operator_0_19, operator_0_20, operator_0_21, operator_0_22, operator_0_23, operator_0_24, operator_0_25, operator_0_26, operator_0_27]
def operator_1_0 : List Int := [-864,3888,-6336,3096,3672,-6624,4464,-1512,216]
def operator_1_1 : List Int := [-29952,139680,-287328,330240,-209952,49440,21408,-16704,3168]
def operator_1_2 : List Int := [-190080,1105344,-2980800,4822656,-5118720,3744000,-1967712,765312,-215424,38592,-3168]
def operator_1_3 : List Int := [-92160,3867264,-15589632,30196800,-35416128,27211200,-13865088,4503744,-828096,54720,3456]
def operator_1_4 : List Int := [3626496,-2101248,-22774272,66029568,-88039680,59861760,-4809600,-29676672,29247744,-14467584,4107648,-629376,39936]
def operator_1_5 : List Int := [10948608,-77865984,249306624,-546856704,975764736,-1389688320,1491008256,-1162894848,643027200,-243419136,59445504,-8398080,525312]
def operator_1_6 : List Int := [-105560064,-161611776,1540371456,-3888265728,5685914112,-5301714432,2735983104,173065728,-1583903232,1375468032,-646636032,182664192,-30363648,2749440,-122880]
def operator_1_7 : List Int := [-144703488,-2021732352,9055260672,-17971912704,19615832064,-9814493184,-4983011328,14764517376,-15143079936,9515261952,-3869067264,972736512,-127205376,2979840,737280]
def operator_1_8 : List Int := [512778240,618541056,-4676714496,15360030720,-31614191616,38117928960,-22554832896,-4661311488,21263136768,-19989725184,10977828864,-4129069056,1162057728,-248967168,35291136,-2211840]
def operator_1_9 : List Int := [1129906176,28920127488,-144830177280,401193443328,-742743859200,982429876224,-948336599040,661806170112,-321766391808,99314442240,-12943908864,-3651084288,2474876928,-704888832,119734272,-10813440,393216]
def operator_1_10 : List Int := [-1599700992,-7030063104,-10236542976,157618421760,-531897139200,976667394048,-1041157890048,551388069888,87351115776,-397535870976,338920366080,-164374855680,50315034624,-9596829696,1022386176,-34848768,-3145728]
def operator_1_11 : List Int := [-16642473984,-219571519488,1181136519168,-3414572384256,7240473427968,-12294587498496,16502829711360,-16847476113408,12672591347712,-6789194366976,2419309805568,-452006952960,-35505192960,50235064320,-15990620160,2946269184,-333053952,17694720]
def operator_1_12 : List Int := [7442399232,3905028096,189053927424,-2478942388224,10263306436608,-21903703474176,27401479028736,-20040298954752,6340201611264,2656803225600,-4062141972480,2143452758016,-605670604800,77014892544,5713330176,-3757277184,560332800,-27525120]
def operator_1_13 : List Int := [79350988800,1302940090368,-7495356383232,22067416989696,-50394069663744,98307176792064,-154294719676416,183779233628160,-162896862314496,107267847880704,-52545166442496,19137215987712,-5177409994752,1047783407616,-163682648064,20916535296,-2172911616,137625600]
def operator_1_14 : List Int := [-70670352384,39414398976,1695727484928,3874415837184,-46935949836288,140353540325376,-236292965793792,269545663758336,-230502804357120,158620648341504,-90427456880640,41368427298816,-13959160528896,3034849345536,-306610569216,-15042084864,5670174720,-168296448,-18874368]
def operator_1_15 : List Int := [34930163712,-5141591752704,31568516087808,-108302795538432,291355490254848,-664569932414976,1227101978492928,-1761897346498560,1949908746633216,-1670819258302464,1113680273473536,-577304571936768,231232744980480,-70637580189696,16108275892224,-2638031093760,284301459456,-15583936512,25165824]
def operator_1_16 : List Int := [-81738596352,4807553187840,-41500507373568,131637738209280,-189014829170688,72697965969408,129469435084800,-84292213407744,-338771510820864,826621993943040,-988393160835072,775529834741760,-429743551807488,170855384481792,-48019330301952,9129512927232,-1069934444544,61382590464,-465567744]
def operator_1_17 : List Int := [19327352832,-4628498350080,37740557107200,-51535933341696,-435316743733248,2414836753367040,-6253697254293504,10378852096278528,-12166364078800896,10518455119773696,-6837313908768768,3357537925595136,-1238251811635200,337983225987072,-66728207843328,9190470844416,-809565683712,30400315392,1258291200]
def operator_1_18 : List Int := [0,7177293004800,-56866608513024,160525140885504,157638797033472,-2605846659858432,9370983488028672,-19916543873777664,29181622326657024,-31313361534713856,25335468644106240,-15656980102250496,7401691120926720,-2653110983983104,705831817445376,-133714277302272,16610840543232,-1119539429376,21290287104]
def operator_1_19 : List Int := [0,-1758789107712,46696092401664,-270278131187712,503481869795328,960058368196608,-7541574950977536,20772042735353856,-35897789367975936,43992050558828544,-40121157512331264,27791377286823936,-14681847971708928,5861528372772864,-1726565553537024,358489704628224,-48169878552576,3497244229632,-80077651968]
def operator_1_20 : List Int := [0,0,-31909459525632,144790863740928,226397389848576,-3607667033505792,14061854326259712,-32512002232418304,52064029501292544,-61389132168953856,54829660143353856,-37502870127378432,19612542619877376,-7736094489575424,2237590652583936,-451206514212864,57798247317504,-3849565765632,67847061504]
def operator_1_21 : List Int := [0,0,8735963480064,-28797755719680,-428029998268416,3844861165830144,-15196954187268096,37226894252310528,-63156543691948032,78278049732231168,-72924381453484032,51771755634622464,-28086829647396864,11556802302836736,-3537406066163712,777008707534848,-114879771967488,10104782979072,-389969608704]
def operator_1_22 : List Int := [0,0,0,4947802324992,64939905515520,-895242983178240,4428283080867840,-12718171257569280,24443573709570048,-33577158819446784,34118981828739072,-26073294755069952,15033588126842880,-6479108489871360,2036368549085184,-445224899837952,61963493179392,-4541927915520,96636764160]
def operator_1_23 : List Int := [0,0,0,-2473901162496,23502061043712,-110707077021696,350984727429120,-839580207022080,1575720421687296,-2336676957388800,2732655762210816,-2512555868160000,1807803274493952,-1007960104894464,427211806998528,-132972187484160,28604482191360,-3788161155072,231928233984]
def operator_1_24 : List Int := []
def operator_1_25 : List Int := []
def operator_1_26 : List Int := []
def operator_1_27 : List Int := []
def operator_1 : List (List Int) := [operator_1_0, operator_1_1, operator_1_2, operator_1_3, operator_1_4, operator_1_5, operator_1_6, operator_1_7, operator_1_8, operator_1_9, operator_1_10, operator_1_11, operator_1_12, operator_1_13, operator_1_14, operator_1_15, operator_1_16, operator_1_17, operator_1_18, operator_1_19, operator_1_20, operator_1_21, operator_1_22, operator_1_23, operator_1_24, operator_1_25, operator_1_26, operator_1_27]
def operator_2_0 : List Int := [72,-468,1260,-1800,1440,-612,108]
def operator_2_1 : List Int := [3360,-18672,47136,-70536,67848,-42672,17280,-4248,504]
def operator_2_2 : List Int := [34272,-184320,447744,-640200,586728,-350544,131088,-26856,2088]
def operator_2_3 : List Int := [-32640,-40512,314688,-331104,-306528,1161024,-1452384,1029888,-435168,103968,-11232]
def operator_2_4 : List Int := [-1891968,11393856,-31251456,50722176,-54798720,42075936,-23869920,10173312,-3204096,674208,-69408]
def operator_2_5 : List Int := [-11653632,103340544,-308428032,490232064,-469817088,269772288,-70877568,-19847808,29231232,-15424128,5019648,-1000704,98304]
def operator_2_6 : List Int := [-24079872,265178112,-771260928,1186882176,-1014629760,331706496,275932032,-459207552,338094720,-159622272,49742976,-9563904,891648]
def operator_2_7 : List Int := [-37373952,-1101625344,4622091264,-8855562240,10107961344,-7047390720,2314030080,877774848,-1666891776,1113795072,-440128512,107742720,-16868352,2135040,-245760]
def operator_2_8 : List Int := [338147328,-8805590016,33676050432,-72833307648,106817138688,-115465860096,96426279936,-63416727552,32884313088,-13477745664,4423507968,-1164825600,231235584,-28462080,1290240]
def operator_2_9 : List Int := [1123737600,6200389632,-21680959488,21191804928,6627158016,-34045722624,23386994688,18569723904,-50069501952,48795549696,-28610770944,10887352320,-2668105728,407304192,-40009728,2949120]
def operator_2_10 : List Int := [-3106332672,100216897536,-413155786752,1078126823424,-2038099691520,2894738325504,-3134759510016,2593334790144,-1626746652672,760414298112,-255572410368,56753645568,-6179788800,-459239424,242294784,-27156480,1081344]
def operator_2_11 : List Int := [-7791476736,-59832877056,51719159808,569202548736,-1874026586112,2880273776640,-2451068215296,806363848704,670995283968,-1082437582848,726019473408,-290127519744,70903455744,-9663602688,480043008,44089344,-8650752]
def operator_2_12 : List Int := [17524752384,-769007960064,3329737555968,-9460720730112,20497040769024,-34434559795200,44623162417152,-44342696017920,33677338607616,-19511789838336,8615811588096,-2905120358400,755694600192,-155564236800,26176020480,-3572170752,358612992,-20643840]
def operator_2_13 : List Int := [17931829248,468814921728,-722422923264,-4102296698880,18500578443264,-36992154206208,44582772178944,-33771893194752,14489718521856,-1086352097280,-2799095316480,2045381836800,-883552616448,312100847616,-94206099456,20675100672,-2687631360,157286400]
def operator_2_14 : List Int := [-97018576896,4158975639552,-20410437599232,64657002430464,-158986557751296,308718481735680,-465928411447296,541984236208128,-486891585306624,339966032510976,-185609411002368,79429547950080,-26557754867712,6869358379008,-1351081230336,196392517632,-19734528000,1077411840]
def operator_2_15 : List Int := [79402893312,-3653747343360,20140757090304,-40806135889920,28251585773568,24082603180032,-48652060459008,-11614051368960,111927467704320,-164595070009344,145134500708352,-92043179851776,44857268109312,-16929112326144,4756989149184,-922091913216,109171703808,-6091702272,18874368]
def operator_2_16 : List Int := [-55364812800,-4179440959488,34238898634752,-187838211293184,682953569992704,-1705439567020032,3063466932043776,-4098926131544064,4184813344653312,-3309385494822912,2040313378504704,-978964938227712,362103609753600,-101538718285824,21066352951296,-3112564162560,300582961152,-13875019776,-213909504]
def operator_2_17 : List Int := [86570434560,3484378202112,-45451960123392,209591454400512,-652354567274496,1611340994052096,-3241300830191616,5209389081821184,-6576811413602304,6484731211284480,-4990587502067712,2991377726570496,-1385292029755392,487220319879168,-126334575575040,22978467201024,-2675301679104,160754565120,-1799356416]
def operator_2_18 : List Int := [-19327352832,-6147129999360,38775841357824,-7681075052544,-625476297031680,2784955390230528,-6535515778056192,9974084769153024,-10601656114741248,7996765642948608,-4177091666903040,1341213672210432,-108737083736064,-130311480410112,74440526266368,-20543271075840,3240879980544,-272583622656,9059696640]
def operator_2_19 : List Int := [0,11148661358592,-88341303263232,309648049569792,-169449042739200,-2631691080302592,11408233595928576,-25882810436812800,39147135175753728,-42711478777675776,34834214534774784,-21575058648465408,10180346775601152,-3632172764233728,960623598895104,-181075496140800,22465008893952,-1522884673536,29645340672]
def operator_2_20 : List Int := [0,-2879775571968,88922734460928,-568593406230528,1427451641069568,-157742404730880,-9051760647733248,29588249307512832,-54480380073345024,69010145232814080,-64223681559134208,45089684119879680,-24040866771369984,9655551478726656,-2852353631846400,591718105743360,-78960364879872,5613413203968,-117398568960]
def operator_2_21 : List Int := [0,0,-62792958738432,295333628215296,339675206123520,-6653949260070912,26593739145216000,-62257044010303488,100495202891857920,-119135133927211008,106787433747578880,-73203211334320128,38325673688825856,-15121305820987392,4371831054139392,-880809930129408,112740274274304,-7517434281984,135039811584]
def operator_2_22 : List Int := [0,0,18064632446976,-56422985367552,-918390709420032,8127209847914496,-32020641733410816,78372637998317568,-132960114733744128,164846054682918912,-153630878642208768,109100264526446592,-59191599669706752,24346927684386816,-7444918456811520,1631984761700352,-240375495131136,20998162219008,-799870550016]
def operator_2_23 : List Int := [0,0,0,11184094838784,140110423130112,-1956817164828672,9702492182937600,-27886052274339840,53601568737460224,-73614180917182464,74766049270038528,-57091930818871296,32881696240041984,-14147606166896640,4435147512348672,-965588105035776,133336185962496,-9597641293824,188441690112]
def operator_2_24 : List Int := [0,0,0,-5772436045824,54838142435328,-258316513050624,818964364001280,-1959020483051520,3676680983937024,-5452246233907200,6376196778491904,-5862630359040000,4218207640485888,-2351906911420416,996827549663232,-310268437463040,66743791779840,-8839042695168,541165879296]
def operator_2_25 : List Int := []
def operator_2_26 : List Int := []
def operator_2_27 : List Int := []
def operator_2 : List (List Int) := [operator_2_0, operator_2_1, operator_2_2, operator_2_3, operator_2_4, operator_2_5, operator_2_6, operator_2_7, operator_2_8, operator_2_9, operator_2_10, operator_2_11, operator_2_12, operator_2_13, operator_2_14, operator_2_15, operator_2_16, operator_2_17, operator_2_18, operator_2_19, operator_2_20, operator_2_21, operator_2_22, operator_2_23, operator_2_24, operator_2_25, operator_2_26, operator_2_27]
def operator_3_0 : List Int := [0,12,-60,120,-120,60,-12]
def operator_3_1 : List Int := [-72,324,-540,360,0,-108,36]
def operator_3_2 : List Int := [432,-4632,18144,-36348,42276,-30336,13848,-3948,564]
def operator_3_3 : List Int := [47904,-257184,601728,-799848,659304,-343824,109200,-18216,936]
def operator_3_4 : List Int := [517440,-2844480,6735360,-9035872,7412128,-3542976,616624,329600,-252672,74784,-9936]
def operator_3_5 : List Int := [948864,-5634240,13855488,-19704384,15826944,-4481952,-3894624,4861440,-2456064,666912,-80544]
def operator_3_6 : List Int := [-18985728,119714688,-314887680,476186816,-463409856,299718656,-126286528,30622592,-779712,-2941952,1525824,-431808,62208]
def operator_3_7 : List Int := [-80179712,570515456,-1665390080,2976878976,-3618141056,3143122560,-2021912192,977464192,-343931008,77726080,-6780544,-1407744,350976]
def operator_3_8 : List Int := [187259904,-1455882240,4120347648,-6777925632,7850265088,-7027255808,5126219264,-3091399680,1503909888,-564656128,157427712,-31342080,3661824,145920,-122880]
def operator_3_9 : List Int := [1000916992,-9738648576,33810132992,-74214163456,114848549888,-131237709824,114170547200,-76870079488,40181653504,-16217193472,4999367680,-1152069632,187190272,-17869824,503808]
def operator_3_10 : List Int := [-1519529984,12555581440,-27856506880,27528596480,-16742032384,20394033152,-43893823488,65065888768,-64341136384,44785842176,-22411327488,8023096320,-2007163904,339298304,-37945344,2703360]
def operator_3_11 : List Int := [-8173264896,95929327616,-359483981824,909182601216,-1693933205504,2373182394368,-2542575603712,2104516773888,-1346393114624,659306139648,-241776152576,63733028864,-11129706496,1046568960,-7643136,-7741440,688128]
def operator_3_12 : List Int := [8045379584,-98746843136,180338327552,78785945600,-653388177408,1010178637824,-737373900800,56458354688,463486017536,-533578268672,324684345344,-121015918592,26644226048,-2684665856,-101789696,52191232,-5505024]
def operator_3_13 : List Int := [47747268608,-679249395712,2763863490560,-7834267533312,16872992243712,-27757000368128,35139020234752,-34518359343104,26464810532864,-15894904856576,7502850859008,-2794940825600,826279591936,-194786795520,36399980544,-5204934656,520617984,-28508160]
def operator_3_14 : List Int := [-37476433920,728696651776,-2263452483584,2544217309184,70888046592,-3223626317824,2534277726208,2576569073664,-7627969740800,8597927133184,-6114311487488,3130241187840,-1256459354112,416857391104,-111718481920,21719072768,-2601910272,145489920]
def operator_3_15 : List Int := [-90846396416,2391212294144,-12330777575424,44001445052416,-115717554339840,226047753748480,-334229044232192,380810590715904,-338873581928448,237718093201408,-132118185607168,58166347464704,-20156575481856,5423841574912,-1108399521792,165885968384,-16842162176,908328960]
def operator_3_16 : List Int := [91874394112,-2835848888320,16271452143616,-45645052510208,94451963133952,-174578613485568,290659228712960,-405660253290496,451490334113792,-394554977812480,271322956431360,-147734026911744,63718626820096,-21476459544576,5467689713664,-989282172928,114450497536,-6701973504,53477376]
def operator_3_17 : List Int := [-104362672128,327448788992,6973330030592,-82545891082240,353432710676480,-892577252900864,1550625107345408,-1981694299865088,1924989965565952,-1442721208205312,836296138031104,-371533857947648,123737053069312,-29685567717376,4774715981824,-437864890368,8523087872,2770599936,-301989888]
def operator_3_18 : List Int := [173577076736,-1977301860352,-1565329981440,61770583506944,-369694757355520,1224772000153600,-2703338507862016,4319035258306560,-5215600958767104,4871799790632960,-3559334065209344,2038177462747136,-908859954167808,310605515325440,-79093785690112,14308523114496,-1682998558720,104478539776,-1365245952]
def operator_3_19 : List Int := [-44023414784,-580667834368,-8310510059520,78838281273344,-276760548605952,570221837418496,-713046788931584,337763889053696,610534667845632,-1614107668119552,2018669501612032,-1679515418886144,999486861082624,-432105236463616,134087056556032,-28764963602432,3949910294528,-294058459136,7323254784]
def operator_3_20 : List Int := [0,3783396425728,-22940309520384,127853559545856,-388364964462592,402898613698560,930756813651968,-4199378237521920,7977655762681856,-9726053557731328,8411281545494528,-5359890373541888,2550162618580992,-904600456527872,235832482988032,-43740464939008,5369977896960,-362819878912,6694109184]
def operator_3_21 : List Int := [0,-1018980990976,37662098456576,-291733170552832,1056720851828736,-1891902358028288,654419695763456,4915997051977728,-13545109966553088,20098272978796544,-20363157310537728,15055953900601344,-8295898782105600,3398989151993856,-1013142427533312,209497263964160,-27334396608512,1809548574720,-25149046784]
def operator_3_22 : List Int := [0,0,-30204894380032,147027602178048,70434846408704,-2690595516579840,11307750453673984,-27162873583108096,44637863576338432,-53621233278779392,48532868804116480,-33499824342958080,17619571024330752,-6970636761038848,2017944431230976,-406802441175040,52150264659968,-3507444776960,67259858944]
def operator_3_23 : List Int := [0,0,9135395438592,-25993142075392,-487974856818688,4228017882660864,-16590760732262400,40585802148741120,-68905120053592064,85539014773309440,-79841116878274560,56791574763274240,-30863830141632512,12716869681152000,-3895507353075712,855531581341696,-126282440376320,11062728458240,-423356268544]
def operator_3_24 : List Int := [0,0,0,6098853560320,75067438399488,-1053997859340288,5231345328455680,-15039504444293120,28906711523786752,-39688271827042304,40290085865783296,-30744118934110208,17688837840961536,-7599380915814400,2376876777537536,-515527072022528,70691940466688,-5005247512576,90731184128]
def operator_3_25 : List Int := [0,0,0,-3298534883328,31336081391616,-147609436028928,467979636572160,-1119440276029440,2100960562249728,-3115569276518400,3643541016281088,-3350074490880000,2410404365991936,-1343946806525952,569615742664704,-177296249978880,38139309588480,-5050881540096,309237645312]
def operator_3_26 : List Int := []
def operator_3_27 : List Int := []
def operator_3 : List (List Int) := [operator_3_0, operator_3_1, operator_3_2, operator_3_3, operator_3_4, operator_3_5, operator_3_6, operator_3_7, operator_3_8, operator_3_9, operator_3_10, operator_3_11, operator_3_12, operator_3_13, operator_3_14, operator_3_15, operator_3_16, operator_3_17, operator_3_18, operator_3_19, operator_3_20, operator_3_21, operator_3_22, operator_3_23, operator_3_24, operator_3_25, operator_3_26, operator_3_27]
def operator_4_0 : List Int := []
def operator_4_1 : List Int := [0,8,-40,80,-80,40,-8]
def operator_4_2 : List Int := [-84,450,-990,1140,-720,234,-30]
def operator_4_3 : List Int := [-1968,8840,-15776,13460,-3972,-2604,3148,-1376,248]
def operator_4_4 : List Int := [-5648,15008,-13432,1656,12312,-22976,20552,-8984,1512]
def operator_4_5 : List Int := [215040,-1116960,2488576,-3156608,2518560,-1277792,363536,-10272,-37520,16320,-2880]
def operator_4_6 : List Int := [1328320,-6834784,16497056,-24995456,25297152,-16980192,7209248,-1628960,-8416,111200,-22048]
def operator_4_7 : List Int := [-5574912,30363648,-70339840,95997376,-90617600,65084672,-37214208,16749824,-5507072,1103488,-34496,-50944,13184]
def operator_4_8 : List Int := [-40387840,240454656,-674208640,1236896640,-1603530880,1505974400,-1040842880,532046208,-198049280,51009792,-7960576,430464,44928]
def operator_4_9 : List Int := [74991616,-393067520,805479424,-965610496,1024442880,-1231184384,1357655296,-1125889536,671468032,-288564736,88742144,-18784256,2458880,-117760,-20480]
def operator_4_10 : List Int := [512259072,-3529030144,11277014528,-24571706368,38805990400,-45115508224,39243548160,-25870787584,12990643200,-4947441152,1408906752,-291884544,41446912,-3321856,49152]
def operator_4_11 : List Int := [-809783296,4130375680,-6367776768,2108320768,1959266304,3418103808,-13862836224,18757692416,-15642307584,9314771968,-4166033408,1410608128,-355947520,64160768,-7671808,552960]
def operator_4_12 : List Int := [-4110168064,32841523200,-116090824704,290049353728,-537358166016,742723715072,-778603493376,629261920256,-395485186048,192984924160,-72200882176,20187648000,-4034502656,533655552,-40163328,778240,139264]
def operator_4_13 : List Int := [5427757056,-37290614784,74450436096,-50613518336,2584109056,-37159346176,153731706880,-246541631488,245565280256,-170794254336,84557594624,-29055262720,6465748992,-770629632,8994816,8937472,-1114112]
def operator_4_14 : List Int := [18603065344,-194047713280,801304993792,-2342913179648,5065732620288,-8167120248832,10027383873536,-9562875682816,7174709239808,-4262456852480,2010746617856,-753917026304,224728604672,-53166866432,9874309120,-1388773376,136036352,-7372800]
def operator_4_15 : List Int := [-21780955136,254175281152,-886570942464,1783582310400,-3089503551488,5241593266176,-7810233335808,9308960325632,-8631123607552,6197563424768,-3454208786432,1508025581568,-524517867520,147755532288,-33373470720,5642584064,-619675648,33751040]
def operator_4_16 : List Int := [-3596025856,367549743104,-2420860682240,10040821841920,-27480379588608,52648815656960,-74723007889408,81619705233408,-70210248769536,48189237231616,-26548470513664,11734965583872,-4132251729920,1142082273280,-241556946944,37443436544,-3895328768,210698240]
def operator_4_17 : List Int := [-6209142784,-393511698432,2915946987520,-10658468593664,30203276820480,-67892502986752,117208693014528,-155404087328768,160439939104768,-130715970830336,84857517047808,-44082215911424,18255555395584,-5932482297856,1464508743680,-259596484608,29929963520,-1801060352,18874368]
def operator_4_18 : List Int := [-20949499904,101828263936,1428834746368,-15615206096896,59818937942016,-135131194195968,211725549305856,-246457131335680,219293972430848,-149943692034048,77553415749632,-28918818799616,6780236070912,-414408245248,-340488617984,136449622016,-24799870976,2329149440,-93323264]
def operator_4_19 : List Int := [50683969536,-712763244544,2391985356800,-122519814144,-39777422540800,179789329334272,-444895349440512,750496650625024,-934481826676736,890718128439296,-660805742231552,383290802438144,-172931313041408,59796225261568,-15423535054848,2832331440128,-339249725440,21596209152,-310378496]
def operator_4_20 : List Int := [-13958643712,283165851648,-6575339077632,35176025423872,-84458232348672,94659815669760,29297526964224,-319726307770368,664877655916544,-867829229289472,816908175671296,-577820120055808,310026160832512,-125137604050944,37085021995008,-7706765164544,1030804733952,-73866936320,1600126976]
def operator_4_21 : List Int := [0,316686729216,576700022784,13281548828672,-109275829501952,348695274979328,-639121940807680,758361452707840,-607565178208256,328814242562048,-117793133428736,30949335105536,-12377992986624,8169512239104,-3878844104704,1081297862656,-167252066304,13144948736,-507510784]
def operator_4_22 : List Int := [0,-82678120448,4635142127616,-49518489894912,252503526473728,-724298419404800,1268919272734720,-1362289999478784,721666862743552,259453874077696,-902821796904960,934935368040448,-603785252569088,268387531882496,-82623913263104,16817934303232,-1989651988480,87384129536,3305111552]
def operator_4_23 : List Int := [0,0,-4752649748480,23868207005696,-11238922780672,-288440541249536,1367350083321856,-3474709073100800,5929211831255040,-7318065431707648,6754361292095488,-4726674289590272,2508852935262208,-998017574371328,289725223010304,-58490441695232,7522685550592,-514364276736,11031019520]
def operator_4_24 : List Int := [0,0,1507533520896,-3637837299712,-86259049431040,725823703220224,-2832325847023616,6924900056956928,-11771433629777920,14642988969885696,-13701687965384704,9773691332198400,-5328515071213568,2203584242384896,-678006490136576,149751416750080,-22279874412544,1975752065024,-77242302464]
def operator_4_25 : List Int := [0,0,0,1078036791296,13329431003136,-187001802326016,928096798638080,-2667934363156480,5126892529123328,-7036783820800000,7140027586838528,-5444625888182272,3129592881610752,-1342640331161600,419046268862464,-90570659725312,12339172605952,-860201418752,14361296896]
def operator_4_26 : List Int := [0,0,0,-618475290624,5875515260928,-27676769255424,87746181857280,-209895051755520,393930105421824,-584169239347200,683163940552704,-628138967040000,451950818623488,-251990026223616,106802951749632,-33243046871040,7151120547840,-947040288768,57982058496]
def operator_4_27 : List Int := []
def operator_4 : List (List Int) := [operator_4_0, operator_4_1, operator_4_2, operator_4_3, operator_4_4, operator_4_5, operator_4_6, operator_4_7, operator_4_8, operator_4_9, operator_4_10, operator_4_11, operator_4_12, operator_4_13, operator_4_14, operator_4_15, operator_4_16, operator_4_17, operator_4_18, operator_4_19, operator_4_20, operator_4_21, operator_4_22, operator_4_23, operator_4_24, operator_4_25, operator_4_26, operator_4_27]
def operator_5_0 : List Int := []
def operator_5_1 : List Int := []
def operator_5_2 : List Int := [0,1,-5,10,-10,5,-1]
def operator_5_3 : List Int := [-12,66,-150,180,-120,42,-6]
def operator_5_4 : List Int := [-352,1656,-3224,3308,-1808,340,188,-136,28]
def operator_5_5 : List Int := [-2704,11632,-22952,26976,-19056,6392,640,-1192,264]
def operator_5_6 : List Int := [18176,-90800,189760,-222320,166624,-86592,31824,-6848,-544,960,-240]
def operator_5_7 : List Int := [187456,-926112,2207200,-3397248,3613024,-2659264,1328608,-425920,71936,-32,-1568]
def operator_5_8 : List Int := [-390144,1822720,-3271040,3029312,-2086848,2031360,-2206400,1644928,-756160,206592,-28480,-512,832]
def operator_5_9 : List Int := [-4561152,24558080,-66171520,122035712,-163301376,159021568,-112745728,58016896,-21358592,5427584,-869248,62592,1920]
def operator_5_10 : List Int := [5892096,-23150336,20837888,26232576,-58251776,20987648,40324096,-61961216,44774144,-21107712,7005184,-1591296,220672,-13568,-1024]
def operator_5_11 : List Int := [59247616,-348633600,1047708160,-2254643200,3603269120,-4246914048,3710219776,-2425237504,1192670720,-439799808,119619584,-23180288,2985984,-204800]
def operator_5_12 : List Int := [-71524352,294033408,-199727104,-707595264,1522160640,-1107521536,-53573632,778040320,-774664192,465533952,-201093120,65795072,-16733184,3224576,-413696,30720]
def operator_5_13 : List Int := [-474558464,3200970752,-10924931072,27202134016,-50586927104,69836318720,-72492785664,57581893632,-35444455424,16979124224,-6296524800,1778624512,-370792448,53956608,-4954112,204800,8192]
def operator_5_14 : List Int := [566755328,-3424473088,6744162304,-5838934016,6187327488,-17126793216,33284722688,-40327241728,33674690560,-20480053248,9202118656,-3015217152,691376128,-100212736,6787072,172032,-65536]
def operator_5_15 : List Int := [1764016128,-15850954752,67826720768,-206573699072,452391280640,-721128013824,862037401600,-794317389824,575108481024,-330932584448,152173199360,-55966982144,16418095104,-3817766912,693788672,-95092736,9093120,-491520]
def operator_5_16 : List Int := [-2245525504,22024224768,-77660848128,181245493248,-392849211392,758243393536,-1147701870592,1314080948224,-1146689667072,771963027456,-404220657664,165529665536,-53256863744,13506641920,-2682060800,399802368,-40058880,2129920]
def operator_5_17 : List Int := [1544880128,12296126464,-145549656064,704230850560,-1950522015744,3585826684928,-4779967578112,4878290878464,-3944770437120,2583143153664,-1386117791744,610692431872,-219107295232,62830510080,-13950222336,2274000896,-245694464,13434880]
def operator_5_18 : List Int := [-3923247104,1987969024,91782840320,-559579463680,2153466036224,-5535724077056,9924722491392,-13073797349376,13166933377024,-10404428578816,6549662072832,-3305110437888,1332500168704,-422821232640,102418612224,-17948868608,2069364736,-127205376,1572864]
def operator_5_19 : List Int := [-185597952,-22725263360,246685630464,-1228356714496,3253226569728,-5336414945280,5862173704192,-4306223759360,1750054600704,294836633600,-1144283332608,1060819828736,-634973847552,272956129280,-84978827264,18596102144,-2680160256,222298112,-7340032]
def operator_5_20 : List Int := [3581935616,-25677529088,143343484928,-712907948032,1250442346496,852560183296,-8615627587584,21217186414592,-32455549779968,35474794348544,-29084791341056,18214723518464,-8731713339392,3170802860032,-851222200320,161444265984,-19832504320,1290534912,-19922944]
def operator_5_21 : List Int := [-1073741824,21785214976,-569536151552,3393078689792,-9840240885760,16796999483392,-15777025490944,64893222912,25418873700352,-45458696175616,48480626147328,-36483668901888,20241719492608,-8324351262720,2491894726656,-519752908800,69239570432,-4859101184,94371840]
def operator_5_22 : List Int := [0,167772160,263888830464,87426072576,-6574034649088,27412872036352,-62132917895168,95723800494080,-110208042926080,99988214382592,-73595434827776,44318603608064,-21597865902080,8284746547200,-2396375744512,491400462336,-64946700288,4657774592,-119537664]
def operator_5_23 : List Int := [0,1073741824,136834973696,-2537956573184,17259326078976,-60950912696320,133234880937984,-198498301509632,212899037446144,-169345867055104,101204948418560,-45542230982656,15453409771520,-4073491267584,942170701824,-228048502784,53007613952,-8510242816,629145600]
def operator_5_24 : List Int := [0,0,-220922380288,1137897897984,-1994005676032,-3977945022464,34009329434624,-103113776168960,194335643533312,-255750647578624,246403406233600,-177427816906752,95907760570368,-38556105965568,11248905224192,-2275762241536,294222036992,-20711473152,528482304]
def operator_5_25 : List Int := [0,0,73014444032,-128312147968,-4592662216704,37176834260992,-143963210121216,351676418490368,-598728104738816,746764218925056,-701093214420992,502065973428224,-274981254594560,114348806635520,-35429520769024,7898377748480,-1190779682816,107776835584,-4362076160]
def operator_5_26 : List Int := [0,0,0,55834574848,706522120192,-9853728718848,48857937346560,-140394427842560,269705961013248,-370036531265536,375277196673024,-285973954953216,164225053884416,-70359885807616,21914802192384,-4720705929216,639144820736,-43889197056,671088640]
def operator_5_27 : List Int := [0,0,0,-34359738368,326417514496,-1537598291968,4874787880960,-11660836208640,21885005856768,-32453846630400,37953552252928,-34896609280000,25108378812416,-13999445901312,5933497319424,-1846835937280,397284474880,-52613349376,3221225472]
def operator_5 : List (List Int) := [operator_5_0, operator_5_1, operator_5_2, operator_5_3, operator_5_4, operator_5_5, operator_5_6, operator_5_7, operator_5_8, operator_5_9, operator_5_10, operator_5_11, operator_5_12, operator_5_13, operator_5_14, operator_5_15, operator_5_16, operator_5_17, operator_5_18, operator_5_19, operator_5_20, operator_5_21, operator_5_22, operator_5_23, operator_5_24, operator_5_25, operator_5_26, operator_5_27]
def operator : List (List (List Int)) := [operator_0, operator_1, operator_2, operator_3, operator_4, operator_5]
end Elizalde.EllipticData
end

section
namespace Elizalde.Elementary
open Elizalde.EllipticData
def horner {A K : Type*} [Semiring K] (φ : A → K) (x : K) : List A → K
  | [] => 0
  | a::q => φ a + x * horner φ x q
def addWith {A : Type*} (f : A → A → A) : List A → List A → List A
  | [], q => q
  | p, [] => p
  | a::p,b::q => f a b :: addWith f p q
theorem horner_add {A K : Type*} [CommRing K] (φ : A → K) (add : A → A → A)
    (ha : ∀ a b, φ (add a b) = φ a + φ b) (x : K) (p q : List A) :
    horner φ x (addWith add p q) = horner φ x p + horner φ x q := by
  induction p generalizing q with
  | nil => simp [addWith, horner]
  | cons a p ih =>
    cases q with
    | nil => simp [addWith, horner]
    | cons b q => simp only [addWith, horner, ha, ih]; ring
def pad {A : Type*} (zero : A) (n : ℕ) (p : List A) := List.replicate n zero ++ p
theorem horner_pad {A K : Type*} [CommRing K] (φ : A → K) (zero : A)
    (hz : φ zero = 0) (x : K) (n : ℕ) (p : List A) :
    horner φ x (pad zero n p) = x^n * horner φ x p := by
  induction n with
  | zero => simp [pad]
  | succ n ih =>
    simp only [pad, List.replicate_succ, List.cons_append, horner, hz, zero_add] at *
    rw [ih, pow_succ]; ring
def intPoly {K : Type*} [CommRing K] (s : K) := horner (fun a : ℤ => (a : K)) s
def mulPoly (p q : List Int) : List Int :=
  match p with
  | [] => []
  | a::r => addWith (·+·) (q.map (a*·)) (0 :: mulPoly r q)
theorem horner_map_mul {A K : Type*} [CommRing K] (φ : A → K) (g : A → A)
    (h : K) (hg : ∀ a, φ (g a) = h*φ a) (x : K) (p : List A) :
    horner φ x (p.map g) = h * horner φ x p := by
  induction p with
  | nil => simp [horner]
  | cons a p ih => simp only [List.map_cons, horner, ih, hg]; ring
theorem eval_mulPoly {K : Type*} [CommRing K] (s : K) (p q : List Int) :
    intPoly s (mulPoly p q) = intPoly s p * intPoly s q := by
  induction p with
  | nil => simp [mulPoly, intPoly, horner]
  | cons a p ih =>
    change horner _ _ (addWith _ _ _) = _
    rw [horner_add _ _ (fun a b => Int.cast_add a b), horner_map_mul _ _ _ (fun b => Int.cast_mul a b)]
    change (a : K) * intPoly s q + ((0 : ℤ) + s * intPoly s (mulPoly p q)) =
      ((a : K) + s * intPoly s p) * intPoly s q
    rw [ih]; push_cast; ring
abbrev Square := List (List Int)
def plane {K : Type*} [CommRing K] (s z : K) := horner (intPoly s) z
def squareAdd : Square → Square → Square := addWith (addWith (·+·))
def scaled (p : List Int) (n : ℕ) (q : Square) : Square := pad [] n (q.map (mulPoly p))
theorem plane_add {K : Type*} [CommRing K] (s z : K) (p q : Square) :
    plane s z (squareAdd p q) = plane s z p + plane s z q :=
  horner_add _ _ (horner_add _ _ (fun a b => Int.cast_add a b) _) _ _ _
theorem plane_scaled {K : Type*} [CommRing K] (s z : K) (p : List Int) (n : ℕ) (q : Square) :
    plane s z (scaled p n q) = z^n * (intPoly s p * plane s z q) := by
  unfold plane scaled
  rw [horner_pad (intPoly s) [] rfl z n _, horner_map_mul (intPoly s) _ _ (eval_mulPoly s p)]
def testZero (p : Square) := p.all (fun row => row.all (· == 0))
theorem plane_eq_zero {K : Type*} [CommRing K] (s z : K) (p : Square) (h : testZero p = true) :
    plane s z p = 0 := by
  have hrow (q : List Int) (hq : q.all (· == 0) = true) : intPoly s q = 0 := by
    induction q with
    | nil => rfl
    | cons a q ih =>
      simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at hq
      change (a : K) + s*intPoly s q = 0
      simp [hq.1, ih hq.2]
  induction p with
  | nil => rfl
  | cons q p ih =>
    change (q.all (· == 0) && testZero p) = true at h
    rw [Bool.and_eq_true] at h
    change intPoly s q + z*plane s z p = 0
    simp [hrow q h.1, ih h.2]
def traceSquare : Square :=
  let y := [-3,3,-1]
  squareAdd (scaled [-2,2] 6 operator_0)
    (squareAdd (scaled y 5 operator_0)
    (squareAdd (scaled (y.map (-1*·)) 4 operator_1)
    (squareAdd (scaled (y.map (2*·)) 3 operator_2)
    (squareAdd (scaled (y.map (-6*·)) 2 operator_3)
    (squareAdd (scaled (y.map (24*·)) 1 operator_4)
      (scaled (y.map (-120*·)) 0 operator_5))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem trace_verified : testZero traceSquare = true := by decide +kernel
def traceNumerator {K : Type*} [CommRing K] (s z : K) :=
  let y := -(s-1)^2+(s-1)-1
  (2*(s-1)*z+y)*z^5 * plane s z operator_0 -
    y*z^4 * plane s z operator_1 + 2*y*z^3 * plane s z operator_2 -
    6*y*z^2 * plane s z operator_3 + 24*y*z * plane s z operator_4 -
    120*y * plane s z operator_5
theorem traceNumerator_zero {K : Type*} [CommRing K] (s z : K) : traceNumerator s z = 0 := by
  have h := plane_eq_zero s z traceSquare trace_verified
  simp only [traceSquare, plane_add, plane_scaled] at h
  norm_num [intPoly, horner] at h
  unfold traceNumerator
  linear_combination h
def rationalTrace {K : Type*} [Field K] (s z : K) :=
  let c := s-1
  (-(c^2)+2*c*z+c-1) / (2*z*(c-1)*(1+c^2))
def operatorApply {K : Type*} [Field K] (D : K → K) (s z f : K) :=
  plane s z operator_0 * f + plane s z operator_1 * D f +
  plane s z operator_2 * D (D f) + plane s z operator_3 * D (D (D f)) +
  plane s z operator_4 * D (D (D (D f))) + plane s z operator_5 * D (D (D (D (D f))))
theorem rationalTrace_annihilated {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (s z : K) (hs : D s = 0) (hz : D z = 1)
    (hne : z ≠ 0) (hd : s-1-1 ≠ 0) (hu : 1+(s-1)^2 ≠ 0) :
    operatorApply D s z (rationalTrace s z) = 0 := by
  let c := s-1
  let y := -(c^2)+c-1
  let a := c/((c-1)*(1+c^2))
  let b := y/(2*(c-1)*(1+c^2))
  let v := z⁻¹
  have hc : D c = 0 := by simp [c, hs]
  have hy : D y = 0 := by simp [y, Derivation.leibniz_pow, hc]
  have ha : D a = 0 := by simp [a, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc]
  have htwo : D 2 = 0 := D.map_natCast 2
  have hb : D b = 0 := by simp [b, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc, hy, htwo]
  have hv : D v = -v^2 := by simp [v, D.leibniz_inv, hz]
  have hrep : rationalTrace s z = a + b*v := by
    dsimp [rationalTrace, a, b, c, y, v]
    field_simp
    ring
  have d1 : D (a+b*v) = -(b*v^2) := by
    simp [D.leibniz, ha, hb, hv, mul_comm]
  have step (n : ℕ) (m : ℤ) : D ((m : K)*(b*v^n)) = -(m : K)*n*(b*v^(n-1)*v^2) := by
    simp [D.leibniz, Derivation.leibniz_pow, hv, hb]; ring
  have d2 : D (-(b*v^2)) = 2*(b*v^3) := by
    convert! step 2 (-1) using 1 <;> norm_num
    ring
  have d3 : D (2*(b*v^3)) = -6*(b*v^4) := by
    convert! step 3 2 using 1 <;> norm_num
    ring
  have d4 : D (-6*(b*v^4)) = 24*(b*v^5) := by
    convert! step 4 (-6) using 1 <;> norm_num
    ring
  have d5 : D (24*(b*v^5)) = -120*(b*v^6) := by
    convert! step 5 24 using 1 <;> norm_num
    ring
  simp only [operatorApply, hrep, d1, d2, d3, d4, d5]
  dsimp [a,b,v,y,c]
  have he := traceNumerator_zero s z
  dsimp only [traceNumerator] at he
  field_simp
  linear_combination he
end Elizalde.Elementary
end

section
noncomputable section
namespace Elizalde.RawLocal
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters Elizalde.FormalContour
open Elizalde.Elementary HahnSeries
variable {K : Type*} [Field K] [CharZero K]
private local instance : CharZero (LaurentSeries K) where
  cast_injective a b h := by
    apply Nat.cast_injective (R := K)
    apply HahnSeries.C_injective (Γ := ℤ)
    simpa only [map_natCast] using h
omit [CharZero K] in
private theorem scalar_neq (a : PowerSeries K) (h : PowerSeries.constantCoeff a ≠ 0) :
    ofPowerSeries ℤ K a ≠ 0 := by
  intro ha
  have h0 := ofPowerSeries_injective (ha.trans (map_zero (ofPowerSeries ℤ K)).symm)
  exact h (by simp [h0])
private theorem trace_identity {L : Type*} [Field L] [CharZero L] (c z e : L)
    (he : (1-c^2)*e=affineSlope c (2*z)) (ha : 1-c^2≠0) (hb : 1+c^2≠0)
    (hc : c-1≠0) (hz : z≠0) :
    e/(1+c^2)-1/(c-1) = 2*(2*z)*rationalTrace (c+1) z := by
  have hh := affine_trace c (2*z)
  rw [← he] at hh
  have htrace : e*(c-1) = 2*(-c^2+c*(2*z)+c-1)+(1+c^2) := by
    apply mul_left_cancel₀ ha
    linear_combination hh
  simp only [rationalTrace,add_sub_cancel_right]
  field_simp
  linear_combination (norm := ring_nf) htrace
theorem even_trace (q y : K) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (evenScaled q))/(1+c^2)-1/(c-1) = 2*(2*z)*rationalTrace (c+1) z := by
  let e := ofPowerSeries ℤ K
  let c := e (weight q)
  let z := e PowerSeries.X
  have hz : z ≠ 0 := by
    exact fun h => PowerSeries.X_ne_zero (ofPowerSeries_injective (h.trans (map_zero e).symm))
  have ha : 1-c^2≠0 := by
    have hn := scalar_neq (1-(weight q)^2) (by simp [weight])
    simpa only [map_sub,map_one,map_pow] using hn
  have hb : 1+c^2≠0 := by
    have hn := scalar_neq (1+(weight q)^2) (by simp [weight])
    simpa only [map_add,map_one,map_pow] using hn
  have hc : c-1≠0 := by
    have hn := scalar_neq (weight q-1) (by simp [weight])
    simpa only [map_sub,map_one] using hn
  have he := congrArg e (even_integral q y hy hy2)
  have hm : (1-c^2)*e (integrate (evenScaled q)) = affineSlope c (2*z) := by
    simpa only [lead,htime,affineSlope,map_mul,map_add,map_sub,map_pow,map_one,map_ofNat] using he
  exact trace_identity c z _ hm ha hb hc hz
def physicalQ (q y : K) : LaurentSeries K :=
  ofPowerSeries ℤ K (beta q y)*Elizalde.KernelConic.residueFactor
    (ofPowerSeries ℤ K (weight q)) (ofPowerSeries ℤ K PowerSeries.X) (ofPowerSeries ℤ K (root q y))
theorem odd_trace (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    ofPowerSeries ℤ K (integrate (oddScaled q)) =
      (2*ofPowerSeries ℤ K PowerSeries.X)*((physicalQ q y+physicalQ q (-y))/2) := by
  let e := ofPowerSeries ℤ K
  let c := e (weight q)
  let z := e PowerSeries.X
  have hb : 1+c^2≠0 := by
    have hn := scalar_neq (1+(weight q)^2) (by simp [weight])
    simpa only [map_add,map_one,map_pow] using hn
  have h1 : 1-2*z≠0 := by
    have hn := scalar_neq (1-(htime : PowerSeries K)) (by simp [htime])
    simpa only [htime,map_sub,map_one,map_mul,map_ofNat] using hn
  have ho := congrArg e (odd_integral q)
  rw [physical_conic_integral q y hq hy hy2] at ho
  have ho' : ((1+c^2)*(1-2*z))*e (integrate (oddScaled q)) =
      conicScale c z*((physicalQ q y+physicalQ q (-y))/2) := by
    simpa only [map_mul,map_add,map_sub,map_one,map_pow,htime,map_ofNat,c,z,e,physicalQ] using ho
  apply mul_left_cancel₀ (mul_ne_zero hb h1)
  unfold conicScale at ho'
  linear_combination ho'
theorem elementary_character_sum (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4) :
    let e := ofPowerSeries ℤ K
    let c := e (weight q)
    let z := e PowerSeries.X
    e (integrate (evenScaled q))/(1+c^2) + 2*e (integrate (oddScaled q))-1/(c-1) =
      2*(2*z)*(rationalTrace (c+1) z + (physicalQ q y+physicalQ q (-y))/2) := by
  dsimp only
  rw [odd_trace q y hq hy hy2]
  have ht := even_trace q y hy hy2
  dsimp only at ht
  linear_combination ht
end Elizalde.RawLocal
end
end

section
noncomputable section
namespace Elizalde.SeriesDerivation
open scoped nonZeroDivisors
section Fraction
variable {A : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
variable (L : Type*) [Field L] [Algebra ℚ L] [Algebra A L] [IsFractionRing A L]
private def dualMap (D : Derivation ℚ A A) : A →+* DualNumber L where
  toFun a := ⟨algebraMap A L a, algebraMap A L (D a)⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' a b := by
    apply Prod.ext
    · exact map_add _ _ _
    · change algebraMap A L (D (a+b)) = algebraMap A L (D a)+algebraMap A L (D b)
      rw [map_add,map_add]
  map_mul' a b := by
    apply Prod.ext
    · exact map_mul _ _ _
    · change algebraMap A L (D (a*b)) = (algebraMap A L a)*(algebraMap A L (D b)) +
        (algebraMap A L (D a))*(algebraMap A L b)
      simp [D.leibniz, mul_comm]
omit [Algebra ℚ L] in
private theorem dualUnit (D : Derivation ℚ A A) (a : A⁰) : IsUnit (dualMap L D a) := by
  apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
  apply isUnit_iff_ne_zero.mpr
  change algebraMap A L (a:A) ≠ 0
  exact (IsFractionRing.injective A L).ne (nonZeroDivisors.ne_zero a.property) |>.trans_eq (map_zero _)
private def dualLift (D : Derivation ℚ A A) : L →+* DualNumber L :=
  IsLocalization.lift (M := A⁰) (dualUnit L D)
omit [Algebra ℚ L] in
private theorem lift_fst (D : Derivation ℚ A A) (a : L) : (dualLift L D a).fst = a := by
  let fst : DualNumber L →+* L := (TrivSqZeroExt.fstHom L L L).toRingHom
  have he : fst.comp (dualLift L D) = RingHom.id L := by
    apply IsLocalization.ringHom_ext A⁰
    ext b
    change (dualLift L D (algebraMap A L b)).fst = algebraMap A L b
    rw [dualLift, IsLocalization.lift_eq]
    rfl
  exact RingHom.congr_fun he a
private def fractionAdd (D : Derivation ℚ A A) : L →+ L where
  toFun x := (dualLift L D x).snd
  map_zero' := by simp
  map_add' x y := by simp
def extendFraction (D : Derivation ℚ A A) : Derivation ℚ L L :=
  Derivation.mk' (fractionAdd L D).toRatLinearMap fun a b => by
    change (dualLift L D (a*b)).snd = a * (dualLift L D b).snd + b * (dualLift L D a).snd
    rw [map_mul, DualNumber.snd_mul, lift_fst, lift_fst, mul_comm b]
theorem extendFraction_apply (D : Derivation ℚ A A) (a : A) :
    extendFraction L D (algebraMap A L a) = algebraMap A L (D a) := by
  change (dualLift L D (algebraMap A L a)).snd = _
  rw [dualLift, IsLocalization.lift_eq]
  rfl
end Fraction
section Coeff
variable {K : Type*} [Field K] [Algebra ℚ K]
private def coeffAdd (D : Derivation ℚ K K) : PowerSeries K →+ PowerSeries K where
  toFun f := PowerSeries.mk fun n => D (PowerSeries.coeff n f)
  map_zero' := by ext n; simp
  map_add' f g := by ext n; simp
def liftCoeffs (D : Derivation ℚ K K) : Derivation ℚ (PowerSeries K) (PowerSeries K) :=
  Derivation.mk' (coeffAdd D).toRatLinearMap fun f g => by
    apply PowerSeries.ext
    intro n
    simp only [AddMonoidHom.coe_toRatLinearMap, smul_eq_mul]
    change PowerSeries.coeff n (PowerSeries.mk (fun i => D (PowerSeries.coeff i (f*g)))) = PowerSeries.coeff n (f*coeffAdd D g + g*coeffAdd D f)
    rw [PowerSeries.coeff_mk, map_add]
    rw [mul_comm g, PowerSeries.coeff_mul, PowerSeries.coeff_mul, PowerSeries.coeff_mul, map_sum]
    simp only [D.leibniz, smul_eq_mul, coeffAdd, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      PowerSeries.coeff_mk, Finset.sum_add_distrib, mul_comm (PowerSeries.coeff _ g)]
theorem coeff_liftCoeffs (D : Derivation ℚ K K) (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (liftCoeffs D f)= D (PowerSeries.coeff n f) :=
  PowerSeries.coeff_mk n (fun j => D (PowerSeries.coeff j f))
theorem liftCoeffs_C (D : Derivation ℚ K K) (a : K) :
    liftCoeffs D (PowerSeries.C a)=PowerSeries.C (D a) := by
  ext n
  rw [coeff_liftCoeffs, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split <;> simp_all
theorem liftCoeffs_X (D : Derivation ℚ K K) : liftCoeffs D PowerSeries.X=0 := by
  ext n
  rw [coeff_liftCoeffs, PowerSeries.coeff_X]
  split <;> simp
end Coeff
end Elizalde.SeriesDerivation
end
end

section
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.SeriesDerivation Elizalde.FormalContour
open HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
def laurentCoeffs (E : Derivation ℚ K K) :=
  extendFraction (LaurentSeries K) (liftCoeffs E)
theorem laurentCoeffs_regular (E : Derivation ℚ K K) (g : PowerSeries K) :
    laurentCoeffs E (g : LaurentSeries K) = (liftCoeffs E g : PowerSeries K) := by
  exact extendFraction_apply (LaurentSeries K) (liftCoeffs E) g
private theorem diff_zpow_zero {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (x : L) (hx : D x=0) (k : ℤ) : D (x^k)=0 := by
  simp [D.leibniz_zpow,hx]
theorem laurentCoeffs_single (E : Derivation ℚ K K) (k : ℤ) :
    laurentCoeffs E (single k 1)=0 := by
  rw [RatFunc.single_zpow]
  apply diff_zpow_zero
  rw [← PowerSeries.coe_X,laurentCoeffs_regular,liftCoeffs_X,PowerSeries.coe_zero]
private theorem coeff_regular (E : Derivation ℚ K K) (g : PowerSeries K) (i : ℤ) :
    ((liftCoeffs E g : PowerSeries K) : LaurentSeries K).coeff i = E ((g : LaurentSeries K).coeff i) := by
  simp only [PowerSeries.coeff_coe, coeff_liftCoeffs]
  split <;> simp
private theorem diff_product {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (v g : L) (h : D v=0) : D (v*g)=v*D g := by
  simp [D.leibniz,h]
theorem coeff_laurentCoeffs (E : Derivation ℚ K K) (f : LaurentSeries K) (i : ℤ) :
    (laurentCoeffs E f).coeff i = E (f.coeff i) := by
  obtain ⟨n,g,rfl⟩ : ∃ (n : ℤ) (g : PowerSeries K), f = single n 1 * (g : LaurentSeries K) :=
    ⟨f.order,f.powerSeriesPart,f.single_order_mul_powerSeriesPart.symm⟩
  rw [diff_product _ _ _ (laurentCoeffs_single E n), laurentCoeffs_regular,
    coeff_single_mul,coeff_single_mul,one_mul,one_mul,coeff_regular]
theorem residue_laurentCoeffs (E : Derivation ℚ K K) (f : LaurentSeries K) :
    residue (laurentCoeffs E f) = E (residue f) := coeff_laurentCoeffs E f (-1)
theorem integrate_liftCoeffs (E : Derivation ℚ K K) (F : PowerSeries (LaurentSeries K)) :
    integrate (liftCoeffs (laurentCoeffs E) F) = liftCoeffs E (integrate F) := by
  ext n
  simp only [integrate,PowerSeries.coeff_mk,coeff_liftCoeffs,residue_laurentCoeffs]
def integrateLaurent (F : LaurentSeries (LaurentSeries K)) : LaurentSeries K := F.map (residue (K := K))
omit [Algebra ℚ K] in
theorem coeff_integrateLaurent (F : LaurentSeries (LaurentSeries K)) (i : ℤ) :
    (integrateLaurent F).coeff i = residue (F.coeff i) := rfl
omit [Algebra ℚ K] in
theorem integrateLaurent_regular (F : PowerSeries (LaurentSeries K)) :
    integrateLaurent (F : LaurentSeries (LaurentSeries K)) = (integrate F : PowerSeries K) := by
  ext i
  simp only [coeff_integrateLaurent,PowerSeries.coeff_coe,integrate,PowerSeries.coeff_mk]
  split <;> simp
theorem integrateLaurent_laurentCoeffs (E : Derivation ℚ K K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (laurentCoeffs (laurentCoeffs E) F) = laurentCoeffs E (integrateLaurent F) := by
  ext i
  simp only [coeff_integrateLaurent, coeff_laurentCoeffs, residue_laurentCoeffs]
end Elizalde.ContourDerivation
end
end

section
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.FormalContour HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K]
def scalarRegular : PowerSeries K →+* LaurentSeries (LaurentSeries K) :=
  (ofPowerSeries ℤ (LaurentSeries K)).comp (PowerSeries.map HahnSeries.C)
private theorem scalarRegular_injective : Function.Injective (scalarRegular (K := K)) :=
  fun _ _ h => PowerSeries.map_injective (HahnSeries.C : K →+* LaurentSeries K)
    (HahnSeries.C_injective (Γ := ℤ))
    (HahnSeries.ofPowerSeries_injective (Γ := ℤ) (R := LaurentSeries K) h)
def scalarField : LaurentSeries K →+* LaurentSeries (LaurentSeries K) :=
  IsFractionRing.lift scalarRegular_injective
theorem scalarField_regular (p : PowerSeries K) :
    scalarField (p : LaurentSeries K) = (PowerSeries.map HahnSeries.C p : PowerSeries (LaurentSeries K)) :=
  IsFractionRing.lift_algebraMap scalarRegular_injective p
theorem scalarField_single (k : ℤ) : scalarField (K := K) (single k 1)=single k 1 := by
  rw [RatFunc.single_zpow, map_zpow₀, ← PowerSeries.coe_X,scalarField_regular,
    PowerSeries.map_X,PowerSeries.coe_X, ← RatFunc.single_zpow]
theorem integrateLaurent_add (F G : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (F+G)=integrateLaurent F+integrateLaurent G := by
  ext n
  simp only [coeff_integrateLaurent, coeff_add, map_add]
theorem integrateLaurent_shift (k : ℤ) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (single k 1 * F) = single k 1 * integrateLaurent F := by
  ext n
  simp only [coeff_integrateLaurent,coeff_single_mul,one_mul]
private theorem integrate_regular_scalar (p : PowerSeries K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (scalarField (p:LaurentSeries K)*F) = (p : LaurentSeries K)*integrateLaurent F := by
  obtain ⟨k,g,rfl⟩ : ∃ (k : ℤ) (g : PowerSeries (LaurentSeries K)), F=single k 1 * (g:LaurentSeries (LaurentSeries K)) :=
    ⟨F.order,F.powerSeriesPart,F.single_order_mul_powerSeriesPart.symm⟩
  rw [mul_left_comm,integrateLaurent_shift,integrateLaurent_shift,scalarField_regular,
    ← PowerSeries.coe_mul,integrateLaurent_regular,integrate_scalar_mul,PowerSeries.coe_mul,
    integrateLaurent_regular,mul_left_comm]
theorem integrateLaurent_scalar_mul (p : LaurentSeries K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (scalarField p * F)=p*integrateLaurent F := by
  obtain ⟨k,g,rfl⟩ : ∃ (k : ℤ) (g : PowerSeries K), p=single k 1 * (g:LaurentSeries K) :=
    ⟨p.order,p.powerSeriesPart,p.single_order_mul_powerSeriesPart.symm⟩
  rw [map_mul,scalarField_single,mul_assoc,integrateLaurent_shift,integrate_regular_scalar,mul_assoc]
end Elizalde.ContourDerivation
end
end

section
noncomputable section
namespace Elizalde.RawReflection
open Elizalde.CharacterReflection Elizalde.RawBranchBridge Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.MovingPole Elizalde.PhysicalPoles
open Elizalde.RawLocal Elizalde.FormalContour Elizalde.ContourDerivation
open PowerSeries HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K]
theorem scalar_mark (x : K) : cF x = zF * outer (C (HahnSeries.C x)) := by
  simp [cF,zF,scalar,weight]
theorem scaled_left (x : K) : outer (scaled (HahnSeries.C x) wl wr) =
    oddValue (cF x) (2*zF) wF bF := by
  have hl := congrArg outer (inv_coords (K := K)).1
  have hr := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul, map_one, map_sub] at hl hr
  have hb := congrArg outer (b_branch (K := K))
  simp only [map_mul,map_sub,map_one] at hb
  rw [scalar_mark]
  change _ = oddValue _ _ _ (outer (regular physicalB))
  rw [hb]
  simpa only [wF,zF] using
    (scaled_chart outer (HahnSeries.C x) (wl : LaurentSeries K) wr (outer coordinate) hl hr)
theorem scaled_right (x : K) : outer (scaled (HahnSeries.C x) wr wl) =
    oddValue (cF x) (2*zF) (1-wF) aF := by
  have hl := congrArg outer (inv_coords (K := K)).1
  have hr := congrArg outer (inv_coords (K := K)).2
  simp only [map_mul, map_one, map_sub] at hl hr
  have hwl : wF * outer (C (wl : LaurentSeries K))=1 := hl
  have ha : wF*outer (branch (wl : LaurentSeries K))=aF := by
    simp only [branch,map_sub,map_mul,map_ofNat,map_one,aF,zF,smallL]
    linear_combination (norm := ring_nf) -(2*outer X*outer (Elizalde.FormalBranch.root wl))*hwl
  rw [scalar_mark, ← ha]
  have h := scaled_chart outer (HahnSeries.C x) wr wl (1-wF) hr
    (by rw [sub_sub_cancel]; exact hwl)
  simpa only [sub_sub_cancel,zF] using h
theorem charts_agree (x : K) : scaled (HahnSeries.C x) wl wr = oddScaled x := by
  apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
  change outer _ = outer _
  rw [scaled_left]
  have he := odd_chart outer x
  simpa only [htime, scalar, PowerSeries.map_X, map_mul, map_ofNat, zF, wF, bF, cF] using he.symm
private theorem difference_of_product (v a b : K) (h : (v-1)*(a-b) = -1) :
    a = b - 1/(v-1) := by
  have hn : v-1 ≠ 0 := by
    intro hv
    rw [hv,zero_mul] at h
    exact one_ne_zero (neg_eq_zero.mp h.symm)
  field_simp [hn]
  linear_combination h
theorem odd_reflected_integral (x : K) :
    integrateLaurent (oddValue (cF x) (2*zF) (1-wF) aF) =
    ofPowerSeries ℤ K (integrate (oddScaled x)) - 1/(ofPowerSeries ℤ K (weight x)-1) := by
  rw [← scaled_right]
  rw [show integrateLaurent (outer (scaled (HahnSeries.C x) wr wl)) =
    ofPowerSeries ℤ K (integrate (scaled (HahnSeries.C x) wr wl)) from integrateLaurent_regular _]
  have he := congrArg (ofPowerSeries ℤ K) (reflected_odd x)
  rw [charts_agree] at he
  simp only [map_mul,map_sub,map_one,map_neg] at he
  apply difference_of_product
  simpa only [weight,map_mul] using he
end Elizalde.RawReflection
end
end

section
namespace Elizalde.RawResolvent
open Elizalde.Resolvent Elizalde.RawCharacters
variable {L : Type*} [Field L]
private theorem ret_value (z c w r a : L) (hs : c+1≠0) (ha : a=w-2*z*r) (n : ℕ) :
    ret z (c+1) w r n = (c+1)*(r^n/(a-c*(1-w))) := by
  let d := w-shift (c+1)-2*z/(c+1)*r
  have he : (c+1)*d = a-c*(1-w) := by
    rw [ha]
    unfold d shift
    field_simp
    ring
  change r^n/d = _
  calc
    _ = ((c+1)*r^n)/((c+1)*d) := (mul_div_mul_left _ _ hs).symm
    _ = _ := by rw [he,mul_div_assoc]
private theorem free_value (z c w r a : L) (hs : c+1≠0) (ha : a=w-2*z*r) (n : ℕ) :
    free z (c+1) w r n = (1+c*(1-2*z)*(r^n/(a-c*(1-w))))/(w-2*z) := by
  unfold free
  rw [ret_value z c w r a hs ha]
  have hshift : shift (c+1)*(c+1) = c := by unfold shift; field_simp; ring
  congr 2
  linear_combination (norm := ring_nf) (1-2*z)*(r^n/(a-c*(1-w)))*hshift
theorem determinant (z c w r u a b : L) (hs : c+1≠0) (hh : 2*z≠0)
    (ha : a=w-2*z*r) (hb : b=(1-w)-2*z*u) :
    (c+1)⁻¹*(free z (c+1) w r 1 * ret z (c+1) (1-w) u 0 -
      ret z (c+1) w r 1 * free z (c+1) (1-w) u 0) = original c (2*z) w a b := by
  rw [free_value z c w r a hs ha, ret_value z c w r a hs ha,
    ret_value z c (1-w) u b hs hb, free_value z c (1-w) u b hs hb]
  simp only [pow_zero,pow_one,sub_sub_cancel]
  have hr : (w-a)/(2*z) = r := (div_eq_iff hh).mpr (by rw [ha]; ring)
  simp only [original,hr]
  rw [show ∀ a f g j k : L, a⁻¹*(f*(a*g)-a*j*k)=(a⁻¹*a)*(f*g-j*k) from
    fun a f g j k => by ring,inv_mul_cancel₀ hs,one_mul]
end Elizalde.RawResolvent
end

section
noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.MovingPole Elizalde.PhysicalPoles Elizalde.RawCharacters
open Elizalde.PhysicalPeriod Elizalde.ContourPair Elizalde.FormalBranch
open PowerSeries
variable {K : Type*} [Field K]
local instance (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) := laurentCharZero k
private def values (φ : Polynomial K →+* LaurentSeries K) (P : PowerSeries (Polynomial K)) :=
  C (φ Polynomial.X)*map φ P
private theorem side_values (φ : Polynomial K →+* LaurentSeries K) (v : LaurentSeries K) (x : K)
    (hv : v*φ Polynomial.X = 1) (hx : φ (Polynomial.C x) = HahnSeries.C x) (i : ℕ) :
    outer (values φ (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) (outer (C v))
        (outer (Elizalde.FormalBranch.root (φ Polynomial.X))) i ∧
    outer (values φ (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) (outer (C v))
        (outer (Elizalde.FormalBranch.root (φ Polynomial.X))) i := by
  let e := evalSide φ
  have hw : outer (C v)*e (C Polynomial.X) = 1 := by simp [e,evalSide,hv]
  have hmark : e (mark (Polynomial.C x)) = cF x + 1 := by
    simp only [e,evalSide,mark,cF,scalar,weight,map_mul,map_add,map_one,map_X,map_C,
      RingHom.comp_apply,hx,add_comm]
  have hroot : e (Elizalde.FormalBranch.root Polynomial.X) =
      outer (Elizalde.FormalBranch.root (φ Polynomial.X)) := by
    simp only [e,evalSide,RingHom.comp_apply,CharacterReflection.map_root]
  have rt := value_ret e (Polynomial.C x) Polynomial.X (outer (C v)) hw i
  have fr := value_constant e (Polynomial.C x) Polynomial.X (outer (C v)) hw i
  rw [hmark,hroot] at rt fr
  change _ ∧ _
  constructor
  · simpa only [e,evalSide,retP,values,map_mul,map_X,map_C,RingHom.comp_apply,zF] using rt
  · simpa only [e,evalSide,freeP,values,map_mul,map_X,map_C,RingHom.comp_apply,zF] using fr
private theorem left_values (x : K) (i : ℕ) :
    outer (lefts (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) wF smallL i ∧
    outer (lefts (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) wF smallL i := by
  have hx : (leftHom : Polynomial K →+* LaurentSeries K) Polynomial.X=wl := by simp [leftHom]
  have h := side_values leftHom (HahnSeries.single 1 1) x
    (by rw [hx]; exact (local_coords (K := K)).1) (by simp [leftHom]) i
  simpa only [values,hx,lefts,smallL,wF,coordinate] using h
private theorem right_values (x : K) (i : ℕ) :
    outer (rights (retP x i)) = Elizalde.Resolvent.ret zF (cF x+1) (1-wF) smallR i ∧
    outer (rights (freeP x i)) = Elizalde.Resolvent.free zF (cF x+1) (1-wF) smallR i := by
  have hx : (rightHom : Polynomial K →+* LaurentSeries K) Polynomial.X=wr := by simp [rightHom,wr]
  have h := side_values rightHom (1-HahnSeries.single 1 1) x
    (by rw [hx]; exact (local_coords (K := K)).2) (by simp [rightHom,HahnSeries.ofPowerSeries_C]) i
  simpa only [values,hx,rights,smallR,wF,coordinate,map_sub,map_one] using h
theorem normalized_imark (x : K) : outer (scalar (imark x)) = (cF x+1)⁻¹ := by
  have h := imark_at (outer.comp (PowerSeries.map HahnSeries.C)) x
  simpa only [RingHom.comp_apply,mark,cF,scalar,weight,map_add,map_one,add_comm] using h
theorem kernel_original [CharZero K] (x : K) :
    outer (scalar (imark x)*kernel x 1 0) = original (cF x) (2*zF) wF aF bF := by
  obtain ⟨hz,_,_,_,_,_,hs⟩ := basic_nonzero x
  rw [map_mul,normalized_imark,kernel,map_sub,map_mul,map_mul,(left_values x 1).2,
    (right_values x 0).1,(left_values x 1).1,(right_values x 0).2]
  have hh : 2*(zF : TField K)≠0 := mul_ne_zero (by norm_num) hz
  have he := RawResolvent.determinant (L := TField K) zF (cF x) wF smallL smallR aF bF hs hh rfl b_right
  conv_rhs => rw [← he]
theorem kernel_original_reflected [CharZero K] (x : K) :
    outer (-(scalar (imark x)*kernel x 0 1)) = original (cF x) (2*zF) (1-wF) bF aF := by
  obtain ⟨hz,_,_,_,_,_,hs⟩ := basic_nonzero x
  rw [map_neg,map_mul,normalized_imark,kernel,map_sub,map_mul,map_mul,(left_values x 0).2,
    (right_values x 1).1,(left_values x 0).1,(right_values x 1).2]
  have hh := RawResolvent.determinant zF (cF x) (1-wF) smallR smallL bF aF hs
    (mul_ne_zero (by norm_num) hz) b_right (by simp only [sub_sub_cancel,aF])
  rw [sub_sub_cancel] at hh
  rw [← hh]
  ring
theorem kernel_components [CharZero K] (x : K) :
    let c := cF x
    let h := 2*(zF : TField K)
    let w := (wF : TField K)
    h*outer (scalar (imark x)*(kernel x 1 0-kernel x 0 1)) =
      evenValue c h w + oddValue c h w bF + oddValue c h (1-w) aF + mixedValue c h w aF bF := by
  obtain ⟨hz,hw,hv,hp,hq,hc,_⟩ := basic_nonzero x
  obtain ⟨ha,hb⟩ := ab_squares (K := K)
  have hh := original_components (cF x) (2*zF) wF aF bF ha hb (mul_ne_zero (by norm_num) hz)
    hw hv hp hq hc
  dsimp only
  rw [mul_sub,sub_eq_add_neg,map_add,kernel_original,kernel_original_reflected]
  conv_rhs => rw [← hh]
theorem official_symmetrized [CharZero K] (η : OMA.S_arxiv_2002_12874.Weight →+* K) :
    let x := η Polynomial.X
    2*Elizalde.CommonKernel.homogeneousMap η OMA.S_arxiv_2002_12874.dyckSeries =
      Elizalde.FormalContour.integrate (scalar (imark x)*(kernel x 1 0-kernel x 0 1)) := by
  dsimp only
  rw [official_period η]
  change _ = Elizalde.FormalContour.integrate (PowerSeries.map HahnSeries.C (imark _) * _)
  rw [Elizalde.FormalContour.integrate_scalar_mul,integrate_sub,physical_skew _ 0 1]
  ring
end Elizalde.RawBranchBridge
end
end

section
namespace Elizalde.ElementaryPacking
open Polynomial
theorem coeff_le_eval_one (p : ℕ[X]) (j : ℕ) : p.coeff j ≤ p.eval 1 := by
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  by_cases h : j ∈ p.support
  · simpa using Finset.single_le_sum (f := fun i => p.coeff i * (1 : ℕ)^i)
      (fun _ _ => Nat.zero_le _) h
  · simp [Polynomial.notMem_support_iff.mp h]
theorem recover_one (p q : ℕ[X]) (b : ℕ) (hp : p.eval 1 < b) (hq : q.eval 1 < b)
    (he : p.eval b = q.eval b) : p=q := by
  have rec' (j : ℕ) (p q : ℕ[X]) (hp : ∀ i, p.coeff i < b) (hq : ∀ i, q.coeff i < b)
      (he : p.eval b = q.eval b) : p.coeff j=q.coeff j := by
    induction j generalizing p q with
    | zero =>
      have e := congrArg (fun x => x%b) he
      conv at e => lhs; rw [← p.divX_mul_X_add]
      conv at e => rhs; rw [← q.divX_mul_X_add]
      simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using e
    | succ j ih =>
      have h0 : p.coeff 0 = q.coeff 0 := by
        have e := congrArg (fun x => x%b) he
        conv at e => lhs; rw [← p.divX_mul_X_add]
        conv at e => rhs; rw [← q.divX_mul_X_add]
        simpa [Nat.add_mod, Nat.mod_eq_of_lt (hp 0), Nat.mod_eq_of_lt (hq 0)] using e
      have he' : p.divX.eval b = q.divX.eval b := by
        conv at he => lhs; rw [← p.divX_mul_X_add]
        conv at he => rhs; rw [← q.divX_mul_X_add]
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C, h0,
          Nat.add_left_inj] at he
        exact Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (hp 0)) he
      simpa only [Polynomial.coeff_divX] using ih p.divX q.divX
        (fun i => by rw [Polynomial.coeff_divX]; exact hp _) (fun i => by rw [Polynomial.coeff_divX]; exact hq _) he'
  exact Polynomial.ext fun j => rec' j p q
    (fun i => (coeff_le_eval_one p i).trans_lt hp) (fun i => (coeff_le_eval_one q i).trans_lt hq) he
abbrev Poly₂ := Polynomial (Polynomial ℕ)
noncomputable def evaluated (p : Poly₂) (c x : ℕ) : ℕ := (p.map (evalRingHom c)).eval x
theorem recover_two (p q : Poly₂) (c x : ℕ) (hpc : evaluated p 1 1 < c)
    (hqc : evaluated q 1 1 < c) (hpx : evaluated p c 1 < x) (hqx : evaluated q c 1 < x)
    (he : evaluated p c x = evaluated q c x) : p=q := by
  have hx := recover_one _ _ x hpx hqx he
  apply Polynomial.ext
  intro i
  apply recover_one _ _ c
  · have h := coeff_le_eval_one (p.map (evalRingHom 1)) i
    exact (by simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evaluated] using h : (p.coeff i).eval 1 ≤ evaluated p 1 1).trans_lt hpc
  · have h := coeff_le_eval_one (q.map (evalRingHom 1)) i
    exact (by simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom, evaluated] using h : (q.coeff i).eval 1 ≤ evaluated q 1 1).trans_lt hqc
  · simpa only [Polynomial.coeff_map, Polynomial.coe_evalRingHom] using congrArg (fun p : ℕ[X] => p.coeff i) hx
end Elizalde.ElementaryPacking
end

section
namespace Elizalde.ElementaryPacking
open Polynomial
inductive Expr
  | lit (a : Int)
  | c | x
  | add (l r : Expr) | sub (l r : Expr) | mul (l r : Expr) | pow (p : Expr) (n : ℕ)
  deriving Inhabited
def Expr.eval {R : Type*} [CommRing R] (c x : R) : Expr → R
  | .lit a => a
  | .c => c
  | .x => x
  | .add p q => p.eval c x + q.eval c x
  | .sub p q => p.eval c x - q.eval c x
  | .mul p q => p.eval c x * q.eval c x
  | .pow p n => p.eval c x ^ n
def times {R : Type*} [CommSemiring R] (a b : R × R) : R × R :=
  (a.1*b.1+a.2*b.2, a.1*b.2+a.2*b.1)
def pairPow {R : Type*} [CommSemiring R] (p : R × R) : ℕ → R × R
  | 0 => (1,0)
  | n+1 => times p (pairPow p n)
def Expr.parts {R : Type*} [CommSemiring R] (c x : R) : Expr → R × R
  | .lit a => (a.toNat, (-a).toNat)
  | .c => (c,0)
  | .x => (x,0)
  | .add p q => let a := p.parts c x; let b := q.parts c x; (a.1+b.1,a.2+b.2)
  | .sub p q => let a := p.parts c x; let b := q.parts c x; (a.1+b.2,a.2+b.1)
  | .mul p q => times (p.parts c x) (q.parts c x)
  | .pow p n => pairPow (p.parts c x) n
theorem map_pairPow {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (p : A×A) (n : ℕ) :
    (φ (pairPow p n).1, φ (pairPow p n).2) = pairPow (φ p.1, φ p.2) n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih =>
    have h1 := congrArg Prod.fst ih
    have h2 := congrArg Prod.snd ih
    simp only [pairPow, times, map_add, map_mul,
      show φ (pairPow p n).1 = _ from h1, show φ (pairPow p n).2 = _ from h2]
theorem map_parts {A B : Type*} [CommSemiring A] [CommSemiring B] (φ : A →+* B) (c x : A) (e : Expr) :
    (φ (e.parts c x).1,φ (e.parts c x).2) = e.parts (φ c) (φ x) := by
  induction e with
  | lit a => simp [Expr.parts]
  | c | x => simp [Expr.parts]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    have h1 := congrArg Prod.fst hp
    have h2 := congrArg Prod.snd hp
    have h3 := congrArg Prod.fst hq
    have h4 := congrArg Prod.snd hq
    dsimp only at h1 h2 h3 h4
    simp only [Expr.parts, times, map_add, map_mul, h1, h2, h3, h4]
  | pow p n hp => rw [Expr.parts, map_pairPow, hp, Expr.parts]
theorem pairPow_sub {R : Type*} [CommRing R] (a : R×R) (n : ℕ) :
    (pairPow a n).1-(pairPow a n).2 = (a.1-a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih => simp only [pairPow,times,pow_succ]; linear_combination (a.1-a.2)*ih
theorem parts_sub {R : Type*} [CommRing R] (c x : R) (e : Expr) :
    (e.parts c x).1-(e.parts c x).2=e.eval c x := by
  induction e with
  | lit a =>
    cases a <;> simp [Expr.parts, Expr.eval]
  | c | x => simp [Expr.parts, Expr.eval]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [Expr.parts, Expr.eval, times, ← hp, ← hq]; ring
  | pow p n hp => simp [Expr.parts, Expr.eval, pairPow_sub, hp]
def Expr.mass (c x : ℕ) : Expr → ℕ
  | .lit a => a.natAbs
  | .c => c
  | .x => x
  | .add p q | .sub p q => p.mass c x + q.mass c x
  | .mul p q => p.mass c x * q.mass c x
  | .pow p n => p.mass c x ^ n
theorem pairPow_add (a : ℕ×ℕ) (n : ℕ) : (pairPow a n).1+(pairPow a n).2=(a.1+a.2)^n := by
  induction n with
  | zero => simp [pairPow]
  | succ n ih => simp only [pairPow,times,pow_succ]; rw [← ih]; ring
theorem parts_size (c x : ℕ) (e : Expr) : (e.parts c x).1+(e.parts c x).2=e.mass c x := by
  induction e with
  | lit a => cases a <;> simp [Expr.parts, Expr.mass]
  | c | x => simp [Expr.parts, Expr.mass]
  | add p q hp hq | sub p q hp hq | mul p q hp hq =>
    simp only [Expr.parts, Expr.mass, times, ← hp, ← hq]; ring
  | pow p n hp => simp [Expr.parts, Expr.mass, pairPow_add, hp]
noncomputable def eval₂Hom {K : Type*} [CommSemiring K] (c x : K) : Poly₂ →+* K :=
  (evalRingHom x).comp (mapRingHom (eval₂RingHom (Nat.castRingHom K) c))
theorem map_vars {K : Type*} [CommSemiring K] (c x : K) (e : Expr) :
    (eval₂Hom c x (e.parts (C X : Poly₂) X).1, eval₂Hom c x (e.parts (C X : Poly₂) X).2)
      = e.parts c x := by
  simpa [eval₂Hom] using map_parts (A := Poly₂) (B := K) (eval₂Hom c x) (C X) X e
theorem expr_zero (e : Expr) (b d : ℕ) (hb : e.mass 1 1 < b) (hd : e.mass b 1 < d)
    (he : e.eval (b:ℤ) (d:ℤ) = 0) {K : Type*} [CommRing K] (c x : K) :
    e.eval c x = 0 := by
  let P := e.parts (C X : Poly₂) X
  have hmap (u v : ℕ) : (evaluated P.1 u v,evaluated P.2 u v) = e.parts u v := by
    exact map_vars u v e
  have hbnd (u v : ℕ) : evaluated P.1 u v + evaluated P.2 u v = e.mass u v := by
    rw [← parts_size, ← hmap]
  have hc := map_parts (Nat.castRingHom ℤ) b d e
  have hei := parts_sub (b:ℤ) (d:ℤ) e
  change (((e.parts b d).1 : ℤ), ((e.parts b d).2 : ℤ)) = e.parts (b:ℤ) (d:ℤ) at hc
  rw [he, ← hc, sub_eq_zero] at hei
  change ((e.parts b d).1 : ℤ) = ((e.parts b d).2 : ℤ) at hei
  have hn : (e.parts b d).1=(e.parts b d).2 := by exact_mod_cast hei
  have hpair : P.1=P.2 := by
    apply recover_two _ _ b d
    · have h := hbnd 1 1; omega
    · have h := hbnd 1 1; omega
    · have h := hbnd b 1; omega
    · have h := hbnd b 1; omega
    · rw [← hmap] at hn; exact hn
  have hk := parts_sub c x e
  rw [← map_vars c x e] at hk
  change eval₂Hom c x P.1 - eval₂Hom c x P.2 = _ at hk
  simpa [hpair] using hk.symm
end Elizalde.ElementaryPacking
end

section
namespace Elizalde.ElementaryData
def n0_0 : List Int := [0,-1]
def n0_1 : List Int := [2,0,-1]
def n0_2 : List Int := [0,1]
def n0_3 : List Int := [0,0,-1]
def n0 : List (List Int) := [n0_0, n0_1, n0_2, n0_3]
def n1_0 : List Int := [0,0,0,0,0,0,0,-2]
def n1_1 : List Int := [0,0,0,0,-8,0,4,0,-4]
def n1_2 : List Int := [0,0,0,0,0,8,0,30]
def n1_3 : List Int := [0,0,64,0,-24,0,120,0,64]
def n1_4 : List Int := [0,0,0,128,0,-200,0,200,0,32]
def n1_5 : List Int := [-128,0,64,0,-424,0,-584,0,80]
def n1_6 : List Int := [0,-512,0,448,0,-1592,0,-664,0,-32]
def n1_7 : List Int := [-128,0,-128,0,1352,0,-1640,0,-384]
def n1_8 : List Int := [0,-768,0,2432,0,1976,0,-524,0,-64]
def n1_9 : List Int := [-384,0,-1664,0,4328,0,1920,0,104]
def n1_10 : List Int := [0,-2048,0,-1536,0,3160,0,1108,0,64]
def n1_11 : List Int := [-384,0,-3008,0,-456,0,872,0,320]
def n1_12 : List Int := [0,-768,0,-1536,0,232,0,-184,0,32]
def n1_13 : List Int := [0,0,-448,0,200,0,200,0,-176]
def n1_14 : List Int := [0,0,0,64,0,472,0,40,0,-32]
def n1_15 : List Int := [0,0,0,0,152,0,136]
def n1_16 : List Int := [0,0,0,0,0,40,0,-2]
def n1_17 : List Int := [0,0,0,0,0,0,-4,0,-4]
def n1_18 : List Int := [0,0,0,0,0,0,0,-2]
def n1 : List (List Int) := [n1_0, n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n1_16, n1_17, n1_18]
def n2_0 : List Int := [0,0,0,0,0,0,0,0,0,16,0,8,0,-24]
def n2_1 : List Int := [0,0,0,0,0,0,0,0,96,0,-64,0,-32,0,-96]
def n2_2 : List Int := [0,0,0,0,0,0,0,-192,0,112,0,-736,0,-144,0,-96]
def n2_3 : List Int := [0,0,0,0,0,0,-1408,0,576,0,-1088,0,-2496,0,160]
def n2_4 : List Int := [0,0,0,0,0,768,0,-4928,0,11088,0,-6400,0,-5424,0,512]
def n2_5 : List Int := [0,0,0,0,7680,0,-3328,0,4512,0,46144,0,-22752,0,-8672]
def n2_6 : List Int := [0,0,0,-1024,0,38656,0,-67456,0,74288,0,103520,0,-38608,0,-8032]
def n2_7 : List Int := [0,0,-18432,0,16384,0,40448,0,-312704,0,287296,0,175744,0,-21344,0,-2048]
def n2_8 : List Int := [0,0,0,-111616,0,264448,0,-232576,0,-709168,0,601184,0,237104,0,6656]
def n2_9 : List Int := [16384,0,-36864,0,-177664,0,1342720,0,-1212320,0,-1123904,0,650976,0,183072,0,6144]
def n2_10 : List Int := [0,106496,0,-565248,0,544000,0,3212480,0,-3071824,0,-1713376,0,244656,0,57888]
def n2_11 : List Int := [16384,0,36864,0,-3198976,0,3129472,0,4331968,0,-4756544,0,-2101056,0,-105696]
def n2_12 : List Int := [0,360448,0,-2031616,0,-8761856,0,7488320,0,4669200,0,-4101120,0,-1522160,0,-106496]
def n2_13 : List Int := [196608,0,2256896,0,-8791040,0,-12689920,0,12404896,0,6152256,0,-1362144,0,-512608,0,-16384]
def n2_14 : List Int := [0,2203648,0,6600704,0,-17615360,0,-9234688,0,14886000,0,7223136,0,590704,0,-26336]
def n2_15 : List Int := [360448,0,9224192,0,10039296,0,-21164032,0,-3050752,0,11567168,0,5210112,0,649504,0,12288]
def n2_16 : List Int := [0,2686976,0,19462144,0,5374464,0,-18726656,0,-2411216,0,4364080,0,1860864,0,177152]
def n2_17 : List Int := [212992,0,8376320,0,21513216,0,-7489024,0,-15541216,0,-5381824,0,-658272,0,134368,0,12288]
def n2_18 : List Int := [0,1564672,0,14516224,0,9234944,0,-18058048,0,-12587952,0,-5336992,0,-1377968,0,-88352]
def n2_19 : List Int := [147456,0,5304320,0,14815232,0,-6442112,0,-17915456,0,-7823040,0,-2335808,0,-513568,0,-16384]
def n2_20 : List Int := [0,1146880,0,9232384,0,7790336,0,-11647168,0,-9793296,0,-2855680,0,-213392,0,-65024]
def n2_21 : List Int := [98304,0,2772992,0,8463872,0,245504,0,-6347808,0,-2175296,0,-361888,0,187488]
def n2_22 : List Int := [0,319488,0,3042304,0,3433216,0,-1841024,0,-94320,0,720416,0,68752,0,64992]
def n2_23 : List Int := [0,0,395264,0,1396736,0,-429568,0,-341376,0,1752256,0,645248,0,480,0,6144]
def n2_24 : List Int := [0,0,0,187392,0,-211712,0,-994432,0,612592,0,944224,0,173264,0,-11776]
def n2_25 : List Int := [0,0,0,0,-44544,0,-542464,0,-322784,0,378176,0,179360,0,16480,0,-2048]
def n2_26 : List Int := [0,0,0,0,0,-91904,0,-225472,0,5776,0,51040,0,-12400,0,-160]
def n2_27 : List Int := [0,0,0,0,0,0,-36480,0,-13760,0,22336,0,-19136,0,-9632]
def n2_28 : List Int := [0,0,0,0,0,0,0,192,0,18608,0,5120,0,-5968,0,-1024]
def n2_29 : List Int := [0,0,0,0,0,0,0,0,4576,0,7360,0,1888,0,-32]
def n2_30 : List Int := [0,0,0,0,0,0,0,0,0,1488,0,1568,0,720,0,96]
def n2_31 : List Int := [0,0,0,0,0,0,0,0,0,0,192,0,256,0,96]
def n2_32 : List Int := [0,0,0,0,0,0,0,0,0,0,0,8,0,24]
def n2 : List (List Int) := [n2_0, n2_1, n2_2, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n2_16, n2_17, n2_18, n2_19, n2_20, n2_21, n2_22, n2_23, n2_24, n2_25, n2_26, n2_27, n2_28, n2_29, n2_30, n2_31, n2_32]
def n3_0 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,-384,0,480,0,576,0,-480]
def n3_1 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,-1920,0,1920,0,4800,0,1920,0,-2880]
def n3_2 : List Int := [0,0,0,0,0,0,0,0,0,0,0,6144,0,-15360,0,25824,0,24960,0,480,0,-5760]
def n3_3 : List Int := [0,0,0,0,0,0,0,0,0,0,38400,0,-34176,0,-49920,0,165504,0,86400,0,5760,0,-3840]
def n3_4 : List Int := [0,0,0,0,0,0,0,0,0,-36864,0,261120,0,-521088,0,71520,0,724416,0,201120,0,32640]
def n3_5 : List Int := [0,0,0,0,0,0,0,0,-319488,0,354816,0,699648,0,-2908800,0,1157952,0,1787136,0,248640,0,33792]
def n3_6 : List Int := [0,0,0,0,0,0,0,98304,0,-2260992,0,5078016,0,-1552896,0,-11585952,0,3575040,0,2398560,0,49920]
def n3_7 : List Int := [0,0,0,0,0,0,1425408,0,-2322432,0,-7841280,0,26799360,0,-23175168,0,-33387264,0,5456640,0,1989888,0,-115200]
def n3_8 : List Int := [0,0,0,0,0,-98304,0,10444800,0,-33681408,0,-8438784,0,92896128,0,-92414688,0,-66212160,0,6056160,0,1628928]
def n3_9 : List Int := [0,0,0,0,-3637248,0,8306688,0,39051264,0,-196618752,0,93924480,0,255811200,0,-199080384,0,-91807872,0,4960320,0,1201152]
def n3_10 : List Int := [0,0,0,0,0,-26738688,0,137256960,0,83337216,0,-672549888,0,588043776,0,575504928,0,-274038912,0,-98223840,0,-91776,0,196608]
def n3_11 : List Int := [0,0,5111808,0,-13860864,0,-80756736,0,951656448,0,-131770368,0,-1610628480,0,1707599616,0,1012383360,0,-249962112,0,-83036544,0,-3121920]
def n3_12 : List Int := [0,0,0,37748736,0,-298156032,0,-18554880,0,3676200960,0,-1786417152,0,-3130505856,0,3083878560,0,1411179840,0,-107799456,0,-41245824,0,-983040]
def n3_13 : List Int := [-3145728,0,7471104,0,46596096,0,-2476032000,0,1145757696,0,9062590464,0,-6730896384,0,-5313603456,0,3796381632,0,1581288960,0,57484224,0,-5861376]
def n3_14 : List Int := [0,-25165824,0,305135616,0,-865861632,0,-10882326528,0,6632054784,0,15842635776,0,-14957807616,0,-8062754400,0,3049503744,0,1263919776,0,89674752,0,1179648]
def n3_15 : List Int := [0,0,46792704,0,3074359296,0,-6689341440,0,-29309018112,0,21645527040,0,21668908032,0,-22938365952,0,-10959492096,0,957084672,0,564636672,0,32090112]
def n3_16 : List Int := [0,-138412032,0,1893728256,0,14835548160,0,-26514432000,0,-52568236032,0,47239704576,0,26025494784,0,-25643736384,0,-12178412928,0,-836295360,0,72569856,0,1966080]
def n3_17 : List Int := [-94371840,0,-1563033600,0,13148454912,0,41342582784,0,-70452092928,0,-66373502976,0,75080585472,0,32055251712,0,-19076092032,0,-9316204800,0,-1024568448,0,-28078080]
def n3_18 : List Int := [0,-1547698176,0,-7257194496,0,50127962112,0,70119776256,0,-134873800704,0,-60866568192,0,94773571584,0,42131472576,0,-5560423680,0,-3993718080,0,-397417728,0,-5701632]
def n3_19 : List Int := [-220200960,0,-10367533056,0,-15747416064,0,126428823552,0,68976746496,0,-192072576000,0,-42191198976,0,97502593536,0,47436274944,0,4654879488,0,-476750592,0,-46124544]
def n3_20 : List Int := [0,-2843738112,0,-38598082560,0,-2847375360,0,228440629248,0,21943762944,0,-216183306240,0,-34758716160,0,72736136640,0,36480488832,0,5700543552,0,274849536,0,1769472]
def n3_21 : List Int := [-251658240,0,-17302290432,0,-88181440512,0,76145344512,0,305720107008,0,-52458329088,0,-218240156160,0,-56382796032,0,27399052416,0,15925642752,0,2396032128,0,95778816]
def n3_22 : List Int := [0,-3787456512,0,-65103986688,0,-126453547008,0,223805202432,0,303388532736,0,-120980207616,0,-212128570368,0,-82455219264,0,-7679881728,0,2085773760,0,362439168,0,7077888]
def n3_23 : List Int := [-396361728,0,-25349062656,0,-166047645696,0,-105891938304,0,358103580672,0,230735293440,0,-139323204096,0,-173930409984,0,-74360553984,0,-14856125952,0,-1243292160,0,-19663872]
def n3_24 : List Int := [0,-5309988864,0,-95510593536,0,-296426962944,0,-18573680640,0,402324553728,0,172085495808,0,-79169736960,0,-94368426432,0,-37763530368,0,-7168733760,0,-580529664,0,-7077888]
def n3_25 : List Int := [-408944640,0,-28329639936,0,-223299796992,0,-365032095744,0,97324474368,0,373404595200,0,176639286528,0,15869797632,0,-18926944128,0,-7873762560,0,-1279032192,0,-79325184]
def n3_26 : List Int := [0,-3787456512,0,-82191581184,0,-336869720064,0,-285030408192,0,188534022144,0,313746978816,0,188168266752,0,66144665664,0,12179571456,0,1716846144,0,102682368,0,-1769472]
def n3_27 : List Int := [-157286400,0,-14948106240,0,-146326192128,0,-323019128832,0,-92341837824,0,206149908480,0,220571126016,0,142232858112,0,53058781440,0,9983573760,0,1342902528,0,64467456]
def n3_28 : List Int := [0,-1233125376,0,-34546384896,0,-165153374208,0,-167959289856,0,68485029888,0,138605604864,0,101140562688,0,62334417216,0,20720830080,0,2533005504,0,252003072,0,5701632]
def n3_29 : List Int := [-47185920,0,-4907728896,0,-50934644736,0,-109053984768,0,5301313536,0,101273339904,0,38476827648,0,8030025984,0,7825771392,0,3112409088,0,-59112576,0,5787648]
def n3_30 : List Int := [0,-515899392,0,-11025776640,0,-46777761792,0,-20394762240,0,77549101056,0,45403975680,0,-23506741248,0,-24419583168,0,-6928794624,0,-479163072,0,-154881024,0,-1966080]
def n3_31 : List Int := [-31457280,0,-1732116480,0,-14323089408,0,-21563424768,0,32175955968,0,52221782016,0,-6544315392,0,-29671428096,0,-17116689408,0,-4175195136,0,-193704960,0,-26597376]
def n3_32 : List Int := [0,-138412032,0,-2793406464,0,-10011181056,0,3275661312,0,30239465472,0,7593357312,0,-17243758464,0,-12563067552,0,-4874078400,0,-971113824,0,11498496,0,-1179648]
def n3_33 : List Int := [0,0,-249692160,0,-2291761152,0,-1785249792,0,10606092288,0,7883986944,0,-9496443264,0,-7355064960,0,-1123649088,0,-128611968,0,-81873984,0,10211328]
def n3_34 : List Int := [0,0,0,-217055232,0,-574881792,0,2894438400,0,5259288576,0,-3907639296,0,-6064260096,0,-184574880,0,1111331712,0,316562784,0,1295232,0,983040]
def n3_35 : List Int := [0,0,0,0,-52789248,0,638730240,0,2497830912,0,6096384,0,-3456118656,0,-870461184,0,897289344,0,445967232,0,87719040,0,-664320]
def n3_36 : List Int := [0,0,0,0,0,71663616,0,666574848,0,667963392,0,-965452800,0,-613915008,0,532667616,0,286660800,0,36173856,0,8835456,0,-196608]
def n3_37 : List Int := [0,0,0,0,0,0,73875456,0,221233152,0,-140084736,0,-256746240,0,358624128,0,302775360,0,10333440,0,-14513088,0,205824]
def n3_38 : List Int := [0,0,0,0,0,0,0,23371776,0,-27893760,0,-129967104,0,106249728,0,242431968,0,73493760,0,-8841504,0,-3747072]
def n3_39 : List Int := [0,0,0,0,0,0,0,0,-5345280,0,-47789568,0,-17793792,0,83546112,0,65469696,0,13284096,0,-406272,0,-262656]
def n3_40 : List Int := [0,0,0,0,0,0,0,0,0,-6918144,0,-15049728,0,7744896,0,20257440,0,8940480,0,2698080,0,363264]
def n3_41 : List Int := [0,0,0,0,0,0,0,0,0,0,-2136576,0,-940416,0,2606208,0,621888,0,157056,0,380736,0,46080]
def n3_42 : List Int := [0,0,0,0,0,0,0,0,0,0,0,-52224,0,579072,0,-181344,0,-893568,0,-248160,0,1920]
def n3_43 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,148608,0,154368,0,-241536,0,-274560,0,-63360,0,-3840]
def n3_44 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,44928,0,13344,0,-59328,0,-41760,0,-5760]
def n3_45 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,5760,0,192,0,-7680,0,-2880]
def n3_46 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,288,0,0,0,-480]
def n3 : List (List Int) := [n3_0, n3_1, n3_2, n3_3, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n3_16, n3_17, n3_18, n3_19, n3_20, n3_21, n3_22, n3_23, n3_24, n3_25, n3_26, n3_27, n3_28, n3_29, n3_30, n3_31, n3_32, n3_33, n3_34, n3_35, n3_36, n3_37, n3_38, n3_39, n3_40, n3_41, n3_42, n3_43, n3_44, n3_45, n3_46]
def n4_0 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,9984,0,-26880,0,384,0,26880,0,-13440]
def n4_1 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,53760,0,-89856,0,-226560,0,105984,0,161280,0,-107520]
def n4_2 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-178176,0,847104,0,-1678848,0,-1522176,0,991488,0,322560,0,-322560]
def n4_3 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1290240,0,2371584,0,2899200,0,-14878464,0,-6988800,0,4242432,0,537600,0,-430080]
def n4_4 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,1167360,0,-13867008,0,32862720,0,-7969536,0,-82727040,0,-17968128,0,11629440,0,1935360,0,-215040]
def n4_5 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,13590528,0,-33116160,0,-45474816,0,227747328,0,-110931456,0,-291658752,0,-31570944,0,20625408,0,3870720]
def n4_6 : List Int := [0,0,0,0,0,0,0,0,0,0,0,-2949120,0,129773568,0,-375564288,0,160790016,0,1181104128,0,-529198080,0,-724698624,0,-67891200,0,16293888,0,2580480]
def n4_7 : List Int := [0,0,0,0,0,0,0,0,0,0,-83361792,0,277413888,0,608673792,0,-2093592576,0,2391031296,0,4425512448,0,-1564348416,0,-1377533952,0,-150546432,0,-6303744]
def n4_8 : List Int := [0,0,0,0,0,0,0,0,0,-983040,0,-727252992,0,3234447360,0,1054930944,0,-9131235072,0,12492506880,0,12414622080,0,-2930702592,0,-1874839680,0,-181893120,0,-13080576]
def n4_9 : List Int := [0,0,0,0,0,0,0,0,332267520,0,-1375666176,0,-4094853120,0,19063160832,0,-8407208448,0,-32818891008,0,41438993664,0,28110672384,0,-2859431424,0,-1508183040,0,-60665856]
def n4_10 : List Int := [0,0,0,0,0,0,0,17301504,0,2600140800,0,-18855690240,0,-17933058048,0,80437997568,0,-75790404864,0,-96240360960,0,97790851584,0,51223302912,0,-183579648,0,-559180800,0,34455552]
def n4_11 : List Int := [0,0,0,0,0,0,-896532480,0,3910139904,0,13833928704,0,-135438729216,0,-30996946944,0,266410991616,0,-327410889984,0,-242117193984,0,162041711616,0,69318687744,0,1985817600,0,-198303744]
def n4_12 : List Int := [0,0,0,0,0,-22020096,0,-6431440896,0,67863969792,0,68149641216,0,-652908355584,0,142095298560,0,704293266432,0,-966385644288,0,-535465719936,0,174005905920,0,65075203968,0,1348595712,0,-218836992]
def n4_13 : List Int := [0,0,0,0,1604321280,0,-5904531456,0,-23840686080,0,594172575744,0,157797629952,0,-2299115446272,0,1184758118400,0,1557164682240,0,-2075545402368,0,-975297902592,0,102773458944,0,43600687104,0,894099456,0,-25165824]
def n4_14 : List Int := [0,0,0,0,0,11573133312,0,-147400949760,0,-48039591936,0,3251420332032,0,-415775858688,0,-6107252649984,0,4571767778304,0,3213633847296,0,-3182607882240,0,-1344483867648,0,6848102400,0,23421984768,0,885129216]
def n4_15 : List Int := [0,0,-1711276032,0,3774873600,0,19654508544,0,-1566239096832,0,442202456064,0,12385202405376,0,-4491219173376,0,-12413673185280,0,12156352158720,0,6446584679424,0,-3310349352960,0,-1357602299904,0,-52091375616,0,7870144512,0,176160768]
def n4_16 : List Int := [0,0,0,-13539213312,0,197501386752,0,-292790206464,0,-9450566909952,0,5358637350912,0,34920323727360,0,-18011862478848,0,-20410486765824,0,23725084803840,0,11267242121088,0,-2060804073216,0,-1008499568256,0,-64430100480,0,-89739264]
def n4_17 : List Int := [805306368,0,301989888,0,8002732032,0,2570839916544,0,-3749542232064,0,-37703548600320,0,28105320923136,0,74670846492672,0,-49078003871232,0,-31509542686464,0,33659926690560,0,15409362009600,0,-228208790016,0,-514521547776,0,-36599439360,0,-402653184]
def n4_18 : List Int := [0,6845104128,0,-165087805440,0,1001373302784,0,16741331632128,0,-25180045639680,0,-108747385012224,0,92661841477632,0,122342964566016,0,-103577572774656,0,-51625952577024,0,33354810705408,0,15842136676608,0,1063429241856,0,-121556007936,0,-7529742336]
def n4_19 : List Int := [-1610612736,0,-60397977600,0,-2576275734528,0,10000281894912,0,67371440013312,0,-112394495262720,0,-238014842339328,0,219181200715776,0,159985513107456,0,-172759957181184,0,-81934678791936,0,20243366218752,0,11823364033536,0,1226257953792,0,22865498112]
def n4_20 : List Int := [0,59995324416,0,-1650928386048,0,-17601619034112,0,59098911473664,0,184336585850880,0,-354623431704576,0,-402243971469312,0,408916069054464,0,191288896790016,0,-222053075224320,0,-108527669707392,0,1654247940096,0,5653195045248,0,631160887296,0,16499681280]
def n4_21 : List Int := [50734301184,0,1043878379520,0,-15082910121984,0,-68121582895104,0,245848341479424,0,359683503685632,0,-823555674562560,0,-524813283274752,0,643920277718016,0,252159525677568,0,-209456172212736,0,-110915910288384,0,-10978872960000,0,1034457434112,0,134512816128,0,1509949440]
def n4_22 : List Int := [0,1038039908352,0,6462382276608,0,-82816587005952,0,-152019790725120,0,758709974728704,0,505234322227200,0,-1471385888010240,0,-538835718862848,0,873682889243136,0,360172238813184,0,-125933535949824,0,-81590001646080,0,-11840302264320,0,-444301148160,0,-372547584]
def n4_23 : List Int := [121601261568,0,9196296732672,0,14850705063936,0,-316135044022272,0,-132690581913600,0,1776921132662784,0,473389281705984,0,-2136718728290304,0,-496198852644864,0,996600444965376,0,466018763266560,0,-13592179838976,0,-37343356084224,0,-5921895487488,0,-275146444800,0,-2113929216]
def n4_24 : List Int := [0,2256065789952,0,46997427978240,0,-42286385725440,0,-894025278160896,0,318339952017408,0,3220304060350464,0,163653040963584,0,-2676244931844096,0,-553658804346624,0,902216168694528,0,478606896355200,0,60600302681856,0,-5657794144896,0,-1301747066880,0,-42654468096]
def n4_25 : List Int := [213406187520,0,20882500091904,0,149418103799808,0,-449267688800256,0,-1931701863579648,0,1509318732152832,0,4647775212601344,0,-330678315417600,0,-3016711911473664,0,-803759162863872,0,566848954901760,0,353707816296960,0,65647593503232,0,3912551298048,0,19472314368,0,-805306368]
def n4_26 : List Int := [0,5058531950592,0,122339123527680,0,283387537391616,0,-1760999003652096,0,-3229589694971904,0,3348949630058496,0,5584138901028864,0,-697148974325760,0,-3078662529729792,0,-1133525799912960,0,130512004311552,0,162371500008192,0,33153297570816,0,2408868578304,0,49329045504]
def n4_27 : List Int := [560493232128,0,51464915386368,0,492244725399552,0,194127738175488,0,-4390572439633920,0,-4203499350786048,0,5233634432385024,0,5910637539999744,0,-603748087185408,0,-2721236108057856,0,-1258414210906368,0,-167533577094144,0,25114296536064,0,7580248181760,0,476782706688,0,4429185024]
def n4_28 : List Int := [0,10798353088512,0,300189172629504,0,1417531115962368,0,-597158651756544,0,-7877462794174464,0,-4328339354812416,0,6382081394982912,0,5833262044422144,0,71800596903936,0,-1856718734208768,0,-990600928797312,0,-213446762844672,0,-17627213877888,0,-218079780864,0,17927036928]
def n4_29 : List Int := [787589627904,0,89190498828288,0,1140101329453056,0,2979110445907968,0,-2413816035409920,0,-10812917028225024,0,-3700066930753536,0,6365773155876864,0,5558012170506240,0,1085320011786240,0,-725718788278272,0,-492401519235072,0,-115343499202560,0,-11819782397952,0,-469381201920,0,-2768240640]
def n4_30 : List Int := [0,12065100005376,0,433644191612928,0,3021901154746368,0,4580834616016896,0,-4896289979105280,0,-11830183529938944,0,-2905995698749440,0,5302309836447744,0,4976192677423104,0,1813391651684352,0,129834371887104,0,-103959524493312,0,-28933461639168,0,-2731058774016,0,-76473237504]
def n4_31 : List Int := [594316099584,0,86094599159808,0,1416187468578816,0,5823354611171328,0,5052312280104960,0,-6962918718701568,0,-10671604901216256,0,-2469931707334656,0,3497333927854080,0,3753591060842496,0,1733238368987136,0,391684687822848,0,36036666900480,0,417580228608,0,-129357496320,0,-2768240640]
def n4_32 : List Int := [0,9131368906752,0,383146298179584,0,3323974813483008,0,8337123921887232,0,3654555452178432,0,-7625806785675264,0,-8337691155529728,0,-2609022647869440,0,1289991676243200,0,1977529769010432,0,1018742488401024,0,255419595203328,0,32429673009792,0,2162812133376,0,41557106688]
def n4_33 : List Int := [475936063488,0,66241783922688,0,1174585089196032,0,5792974176780288,0,8831328106315776,0,863841070743552,0,-6935547887812608,0,-6174775345053696,0,-3068798507776512,0,-625186921936128,0,400471806040320,0,314344129006080,0,78783718101504,0,8824723092480,0,484125523968,0,4429185024]
def n4_34 : List Int := [0,7289230589952,0,284633522503680,0,2572130646491136,0,7515962628636672,0,6480605550084096,0,-2040897039630336,0,-5701212083552256,0,-4640754684659712,0,-3111668104466688,0,-1457595715533312,0,-335484498476544,0,-8767078925568,0,5139058492416,0,514492038144,0,30728945664]
def n4_35 : List Int := [362387865600,0,45704760262656,0,788674677571584,0,4047181140983808,0,6997579640340480,0,2306948210491392,0,-3825032067416064,0,-4320301195874304,0,-3209900415234048,0,-2264692385251584,0,-1169748598811904,0,-347155595062272,0,-49234327735296,0,-4337997530112,0,-228419039232,0,-805306368]
def n4_36 : List Int := [0,3927076503552,0,158568296742912,0,1470413842415616,0,4477709583384576,0,4086167829479424,0,-1374805834727424,0,-3812675345829888,0,-2637196076132352,0,-1567334314308096,0,-981470401974528,0,-496231826485632,0,-145062962838528,0,-18257665029504,0,-1329093888000,0,-44864403456]
def n4_37 : List Int := [108716359680,0,17931152916480,0,345845237022720,0,1859447307632640,0,3204386776940544,0,542949124866048,0,-2728874487668736,0,-2290195417509888,0,-869411036077056,0,-206898063042048,0,-78247440683520,0,-68168151868416,0,-25802637788160,0,-2107048802304,0,-101310566400,0,-2113929216]
def n4_38 : List Int := [0,864093732864,0,48182889283584,0,498144513097728,0,1513314645442560,0,979263897993216,0,-1473311157583872,0,-1838640420237312,0,-458361731487744,0,286479192820224,0,364043674920960,0,187603243232256,0,42125101622784,0,2136580927488,0,364588670976,0,11026046976]
def n4_39 : List Int := [12079595520,0,3708737814528,0,84675095691264,0,463151271247872,0,588560977625088,0,-665246855331840,0,-1412426458398720,0,-302029396647936,0,548558209953792,0,539644386083328,0,307908604021248,0,120221495906304,0,26230852927488,0,1752252622848,0,127394623488,0,1509949440]
def n4_40 : List Int := [0,215419453440,0,9773248413696,0,97942618767360,0,225364892712960,0,-238730679091200,0,-973986755051520,0,-430139357872128,0,507551023122432,0,585213114520320,0,297957251339520,0,104888745548928,0,30346795621632,0,6126502667904,0,195801790464,0,10274396160]
def n4_41 : List Int := [12079595520,0,972709429248,0,15985583063040,0,66533455822848,0,-41063807582208,0,-487775048761344,0,-463337365733376,0,214548572651520,0,458527570942464,0,243900915019008,0,62635433586432,0,4124251153920,0,-513529115136,0,455173045248,0,-28719894528]
def n4_42 : List Int := [0,66437775360,0,2104466866176,0,15536750592000,0,9659906260992,0,-154262542811136,0,-283973534023680,0,7595733172224,0,253257152655360,0,141809009402112,0,13797080532480,0,-15360432873984,0,-9698954972928,0,-2452460461056,0,-57325716480,0,-7552843776]
def n4_43 : List Int := [0,0,155625455616,0,2478934327296,0,6731036884992,0,-28242059722752,0,-106784351256576,0,-32513892483072,0,122894535499776,0,71985688092672,0,-30734478997248,0,-35972137323264,0,-13026124766208,0,-3136702712832,0,-650990902272,0,-6019276800,0,-402653184]
def n4_44 : List Int := [0,0,0,191511920640,0,1376372391936,0,-2893970669568,0,-27854240612352,0,-19814437552128,0,57893984870400,0,53998979690496,0,-27748601453568,0,-45248182483200,0,-18575169558912,0,-2857686612480,0,-75400581504,0,-67707310080,0,1451053056]
def n4_45 : List Int := [0,0,0,0,108156420096,0,-251548139520,0,-5848105746432,0,-9015139368960,0,19759846440960,0,37264412270592,0,-2711135471616,0,-28962963477504,0,-17259139611648,0,-4061450041344,0,-2267609088,0,170872909824,0,-1365516288,0,176160768]
def n4_46 : List Int := [0,0,0,0,0,-24363663360,0,-972449906688,0,-3109908774912,0,3233090961408,0,15894725124096,0,6382879543296,0,-10140748944384,0,-8129457930240,0,-2085358393344,0,-257609972736,0,63503745024,0,42121863168,0,7274496]
def n4_47 : List Int := [0,0,0,0,0,0,-85437972480,0,-634122141696,0,-70664454144,0,4149887041536,0,3890355044352,0,-2630583558144,0,-2435013829632,0,861702786048,0,741483479040,0,43631665152,0,-16760721408,0,3948404736,0,-25165824]
def n4_48 : List Int := [0,0,0,0,0,0,0,-55992385536,0,-84326154240,0,780798590976,0,1360012296192,0,-759874695168,0,-1188068629248,0,1053971677440,0,1356633375360,0,397469424384,0,5187137664,0,-9887010816,0,111095808]
def n4_49 : List Int := [0,0,0,0,0,0,0,0,-6564741120,0,129152385024,0,404433764352,0,-92475310080,0,-653096495616,0,222227768064,0,842085490944,0,454445849088,0,93183951360,0,1942828032,0,-1540890624]
def n4_50 : List Int := [0,0,0,0,0,0,0,0,0,13112377344,0,88193826816,0,51031719936,0,-190523627520,0,-52093208832,0,282260626944,0,231742468608,0,71843580672,0,14667224064,0,1344531456,0,-82034688]
def n4_51 : List Int := [0,0,0,0,0,0,0,0,0,0,8921088000,0,19097911296,0,-28596252672,0,-33910689792,0,73093371648,0,84829047552,0,21267710976,0,1443628032,0,1548721152,0,286961664]
def n4_52 : List Int := [0,0,0,0,0,0,0,0,0,0,0,1833369600,0,-4150898688,0,-11911378944,0,14722540032,0,31928365824,0,9048859776,0,-4730861568,0,-1968822144,0,-3545088,0,20158464]
def n4_53 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,-619880448,0,-3634778112,0,-325272576,0,8426853888,0,5968470528,0,-624835584,0,-1716378624,0,-486426624,0,-30879744]
def n4_54 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,-501043200,0,-926926848,0,663209472,0,1619552256,0,686846976,0,-22144512,0,-179245056,0,-53133312,0,-3072000]
def n4_55 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,-130326528,0,-99938304,0,66006528,0,81569280,0,182734848,0,124723200,0,12392448,0,-1044480]
def n4_56 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-7710720,0,-7789824,0,-50396928,0,-9416064,0,72129792,0,39611520,0,5253120,0,215040]
def n4_57 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,4323840,0,-4731648,0,-18575616,0,2827776,0,16461312,0,5544960,0,430080]
def n4_58 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1274112,0,-1565184,0,-2867712,0,1513728,0,2012160,0,322560]
def n4_59 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,149760,0,-215808,0,-224256,0,230400,0,107520]
def n4_60 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,6912,0,-11136,0,-7680,0,13440]
def n4 : List (List Int) := [n4_0, n4_1, n4_2, n4_3, n4_4, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15, n4_16, n4_17, n4_18, n4_19, n4_20, n4_21, n4_22, n4_23, n4_24, n4_25, n4_26, n4_27, n4_28, n4_29, n4_30, n4_31, n4_32, n4_33, n4_34, n4_35, n4_36, n4_37, n4_38, n4_39, n4_40, n4_41, n4_42, n4_43, n4_44, n4_45, n4_46, n4_47, n4_48, n4_49, n4_50, n4_51, n4_52, n4_53, n4_54, n4_55, n4_56, n4_57, n4_58, n4_59, n4_60]
def n5_0 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-307200,0,1236480,0,-952320,0,-729600,0,1344000,0,-483840]
def n5_1 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1935360,0,4869120,0,8970240,0,-12871680,0,-1090560,0,11074560,0,-4838400]
def n5_2 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,5160960,0,-41502720,0,120491520,0,50979840,0,-109386240,0,34659840,0,34997760,0,-19353600]
def n5_3 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,51609600,0,-160143360,0,-32778240,0,1189785600,0,124231680,0,-582666240,0,229877760,0,66662400,0,-38707200]
def n5_4 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-20643840,0,710369280,0,-2352322560,0,2152135680,0,7503667200,0,-641571840,0,-1911045120,0,764574720,0,152678400,0,-38707200]
def n5_5 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-619315200,0,2697707520,0,458434560,0,-17535713280,0,20583936000,0,33258516480,0,-4981555200,0,-4253061120,0,1682688000,0,361267200,0,-15482880]
def n5_6 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-137625600,0,-7040040960,0,28458147840,0,-37933086720,0,-96210355200,0,116543047680,0,110432609280,0,-15062492160,0,-8218076160,0,2198138880,0,470507520]
def n5_7 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,4529848320,0,-27345223680,0,-21009039360,0,147912407040,0,-364484106240,0,-409944207360,0,449858396160,0,285940500480,0,-30954792960,0,-16511815680,0,683335680,0,233963520]
def n5_8 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,1651507200,0,42253025280,0,-280122654720,0,107229511680,0,569668945920,0,-2085557291520,0,-1452519659520,0,1220015992320,0,589506439680,0,-46115719680,0,-26597806080,0,-1791098880]
def n5_9 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,-23231201280,0,172035932160,0,218763755520,0,-1489618698240,0,1633823047680,0,1832933299200,0,-8617485127680,0,-4473122703360,0,2418561991680,0,1005382087680,0,-22479713280,0,-22647767040,0,-1557135360]
def n5_10 : List Int := [0,0,0,0,0,0,0,0,0,0,0,-6606028800,0,-164875468800,0,2028662292480,0,1134013808640,0,-5974373990400,0,11430883246080,0,5817799165440,0,-26811396541440,0,-11604169136640,0,3598823216640,0,1447548956160,0,65932001280,0,-2589327360]
def n5_11 : List Int := [0,0,0,0,0,0,0,0,0,0,89841991680,0,-678879559680,0,-983016407040,0,14057730539520,0,4181683568640,0,-19544634900480,0,57403267399680,0,21656328929280,0,-63748712693760,0,-24618986618880,0,3703136010240,0,1577204121600,0,117989867520,0,5809766400]
def n5_12 : List Int := [0,0,0,0,0,0,0,0,0,12331253760,0,489947136000,0,-9815843143680,0,-8933336678400,0,76892193914880,0,886763520000,0,-51544384880640,0,220933180170240,0,78990956298240,0,-116964799979520,0,-42785981276160,0,1443061800960,0,991685345280,0,48830545920]
def n5_13 : List Int := [0,0,0,0,0,0,0,0,-264241152000,0,1672206090240,0,2313321185280,0,-86208565739520,0,-51378214010880,0,338982858424320,0,-99633262510080,0,-126462217912320,0,655381621309440,0,233475749806080,0,-163733273640960,0,-59463081000960,0,-2260592148480,0,164287119360,0,-12388270080]
def n5_14 : List Int := [0,0,0,0,0,0,0,-9059696640,0,-1359080325120,0,31616422379520,0,24396732825600,0,-563169656832000,0,-153143961354240,0,1156083329433600,0,-728966043156480,0,-369200787087360,0,1504009175285760,0,541518898421760,0,-160715458928640,0,-60663724400640,0,-3540100546560,0,-52819722240]
def n5_15 : List Int := [0,0,0,0,0,0,563714457600,0,-2493178183680,0,-4055095050240,0,339200798883840,0,105939948011520,0,-2813685392670720,0,-62877235445760,0,3029040723148800,0,-3114056002682880,0,-1194870171893760,0,2680780929761280,0,989465619578880,0,-78895298396160,0,-40210758696960,0,-1672967454720,0,46775009280]
def n5_16 : List Int := [0,0,0,0,0,0,0,3325915299840,0,-71392045301760,0,-26736171417600,0,2451522697297920,0,-158779690844160,0,-10756342802841600,0,1826360174346240,0,6354717133209600,0,-9339589216512000,0,-3438988209561600,0,3635202390005760,0,1388048678430720,0,33962050344960,0,-15712452771840,0,-366247280640,0,4026531840]
def n5_17 : List Int := [0,0,0,0,-803293102080,0,1964947537920,0,7224101437440,0,-929635982376960,0,183349668741120,0,12895899946844160,0,-3809910559211520,0,-31613138147573760,0,10945565720125440,0,11759668876062720,0,-21025020343910400,0,-8047049481461760,0,3455615145308160,0,1418360205864960,0,85658936832000,0,-4400160276480,0,-240097689600]
def n5_18 : List Int := [0,0,0,0,0,-5508295557120,0,119887972270080,0,-36991370526720,0,-7186022148341760,0,4453822318510080,0,51610030809415680,0,-21734095211888640,0,-72531334585221120,0,38975833009889280,0,21967638221199360,0,-36408003005460480,0,-14785901794314240,0,1752106894940160,0,1001169721620480,0,66332899491840,0,-991519703040,0,-36238786560]
def n5_19 : List Int := [0,0,676457349120,0,66437775360,0,-531502202880,0,1885405666344960,0,-1528201079685120,0,-38215898816839680,0,34302428860907520,0,160753197427261440,0,-80050453450752000,0,-133613839885639680,0,101488884559257600,0,44335970253127680,0,-47618283340922880,0,-20577695753625600,0,-453593756344320,0,468265892167680,0,34153923870720,0,365539491840]
def n5_20 : List Int := [0,0,0,5025111736320,0,-143686788710400,0,370575818096640,0,15386867348275200,0,-18784173120552960,0,-151880721534812160,0,160497327766241280,0,395934667891507200,0,-223819064745984000,0,-207231610435706880,0,206321394489692160,0,88642688420904960,0,-43458014783016960,0,-20928264080855040,0,-1646847830814720,0,125645491814400,0,12135380582400,0,120795955200]
def n5_21 : List Int := [-257698037760,0,-1932735283200,0,-34364435988480,0,-2673295019212800,0,5585476622745600,0,81224381811916800,0,-130323263709511680,0,-470479349124956160,0,535902110080696320,0,785374055702691840,0,-507073834258636800,0,-295657027730964480,0,332012450384363520,0,152215499203952640,0,-21090880049971200,0,-15033715377192960,0,-1534098795110400,0,-9439524126720,0,1467567636480]
def n5_22 : List Int := [0,-2061584302080,0,100502234726400,0,-1119400010711040,0,-22832471951278080,0,51169922729902080,0,307046830036746240,0,-605453908196720640,0,-1161097761981726720,0,1379218476250398720,0,1283720447650037760,0,-968194085177794560,0,-440927836845895680,0,409996170281410560,0,204045790576373760,0,6333817613291520,0,-7109234575011840,0,-849331425361920,0,-23884750356480,0,-120795955200]
def n5_23 : List Int := [1288490188800,0,56242596741120,0,2193209614663680,0,-13087694137589760,0,-118433493590999040,0,321002528487505920,0,872629705491087360,0,-2058089868951552000,0,-2324369697052753920,0,2862179611200552960,0,1783431283675176960,0,-1592821834656522240,0,-712542153235415040,0,355894418202132480,0,203278067791749120,0,21715426422497280,0,-1524595447971840,0,-265478183976960,0,-6549966028800]
def n5_24 : List Int := [0,-31439160606720,0,1427840402718720,0,19065688660377600,0,-100172500020756480,0,-407005503915294720,0,1451773701547622400,0,1894785828425564160,0,-5417471484016066560,0,-3863650203270021120,0,4950403652751360000,0,2234755982986076160,0,-2232340115542517760,0,-1094548025585295360,0,161760346691696640,0,144425327303239680,0,20654939185305600,0,569393444044800,0,-24025015910400,0,-301989888000]
def n5_25 : List Int := [-30923764531200,0,-754217732014080,0,15607554134507520,0,90544138302259200,0,-560004566687416320,0,-913997978727874560,0,4936093422075248640,0,3115071377465671680,0,-11480502226710036480,0,-5489980424824258560,0,7384569900001443840,0,2823762985271562240,0,-2524737792006635520,0,-1386836016223887360,0,-62970527954350080,0,65820508835942400,0,11267850910248960,0,546024691630080,0,6858677944320]
def n5_26 : List Int := [0,-721039109652480,0,-5743573865594880,0,109046631927644160,0,216476146257100800,0,-2366343061249720320,0,-1016549932133253120,0,13104021415738736640,0,3749063968018268160,0,-20120831858760253440,0,-6887188567410769920,0,9817014413033717760,0,3900132614139156480,0,-2075354171646750720,0,-1341738225754122240,0,-186810578868480000,0,10374706918963200,0,3301528384143360,0,150666071900160,0,978447237120]
def n5_27 : List Int := [-63136019251200,0,-7639522753904640,0,-11788904080343040,0,545933711753871360,0,-119649181064232960,0,-7701720185941524480,0,1410773818571489280,0,28112393463941038080,0,3070780583300628480,0,-29812615533721190400,0,-8041121162590863360,0,11689213055210373120,0,5415516046987100160,0,-913813383160135680,0,-934177478430965760,0,-174363849003909120,0,-8764884145274880,0,190996215398400,0,11042274017280]
def n5_28 : List Int := [0,-1592058477281280,0,-47407097393971200,0,130061504253788160,0,2045874667310284800,0,-3210638104272568320,0,-19668157380994007040,0,10116565623979376640,0,50193385796732190720,0,1414144003239936000,0,-38332646739008716800,0,-9671109287091486720,0,11898106625693245440,0,6512663257690275840,0,355417080624291840,0,-408725900542402560,0,-93060031356641280,0,-6755759275868160,0,-157343153848320,0,-612032839680]
def n5_29 : List Int := [-171369195110400,0,-20656494886256640,0,-175488828419604480,0,1352926842260029440,0,5815141675051253760,0,-14616942148331765760,0,-40317383464310538240,0,28255352371685621760,0,76295107066199408640,0,238261006004551680,0,-44133771056222945280,0,-12888010328438046720,0,9330736161065533440,0,6150892550222807040,0,1041571650594078720,0,-45695032487116800,0,-26107745544192000,0,-1921771407114240,0,-34419507855360]
def n5_30 : List Int := [0,-5697188218798080,0,-167650483576504320,0,-278443438469283840,0,6867000623565373440,0,12421466058475438080,0,-42654651227748433920,0,-68286102763080253440,0,54139558823177748480,0,100536763677148938240,0,1299723486015160320,0,-46297251817172090880,0,-17476164333600645120,0,4328367384548229120,0,4231736155895930880,0,965853582931845120,0,71807688170496000,0,-615572915650560,0,-168179396444160,0,-1449551462400]
def n5_31 : List Int := [-654810713948160,0,-77690482301337600,0,-918115624817786880,0,873529539790110720,0,23531582061690224640,0,19127615854624112640,0,-93580364201601269760,0,-98814162719712215040,0,79391259760942448640,0,117238886694348226560,0,6410254999868129280,0,-43175457502870978560,0,-20808155022432337920,0,-858608287013928960,0,1824899793488855040,0,511466859391303680,0,51271105928232960,0,1927971830661120,0,19259804221440]
def n5_32 : List Int := [0,-16203537218273280,0,-608678448746987520,0,-3537555853148160000,0,7763246666156605440,0,59986499087420620800,0,18458479836360867840,0,-163751074625342668800,0,-126151513659296317440,0,93485493060598333440,0,124155541794915778560,0,16828463360219750400,0,-33035491899951406080,0,-19707278455446958080,0,-3712407048753945600,0,176848777348193280,0,140873050624435200,0,15093204488847360,0,512844184289280,0,2778306969600]
def n5_33 : List Int := [-1111193938821120,0,-179606190764851200,0,-3160065163206328320,0,-9731440208825548800,0,30162176745028976640,0,119624626959254814720,0,2834087574346137600,0,-235520058672355737600,0,-145853547817431859200,0,90458366219652464640,0,121622664584496599040,0,30722954410687948800,0,-17201550039396433920,0,-13751209912593592320,0,-3586186527300925440,0,-350805954961766400,0,-394297595566080,0,1419196724183040,0,38935194501120]
def n5_34 : List Int := [0,-23935509143224320,0,-1220717924151459840,0,-11734844024920473600,0,-18720170992793026560,0,80855002181554667520,0,192867622648786452480,0,-26488807518130667520,0,-284514767586064465920,0,-156429548370237358080,0,70408226944584253440,0,108926343626106163200,0,41729129490565678080,0,-1372501433061181440,0,-6142510181401144320,0,-1942246850722913280,0,-251141681183370240,0,-13880370506096640,0,-267129742295040,0,-523449139200]
def n5_35 : List Int := [-1266585855590400,0,-250044921434603520,0,-5784171167518556160,0,-32667758034923028480,0,-22487330995442810880,0,165179687768225218560,0,257149625854926520320,0,-57255729954973286400,0,-295381194515637534720,0,-159678388468327219200,0,37160217469998428160,0,84309688795173457920,0,42542716498085191680,0,7950581644836126720,0,-798669616727961600,0,-550753169080750080,0,-77415903158231040,0,-4186735324446720,0,-65991870382080]
def n5_36 : List Int := [0,-29172964062658560,0,-1664271330091991040,0,-20421255482132398080,0,-70379010643344752640,0,-6256282505167503360,0,267417192399466659840,0,287931001960755363840,0,-75350006989549731840,0,-270386105562349731840,0,-157572953214991810560,0,-2124142362389483520,0,49931776530561853440,0,31581903134911119360,0,8891123436929832960,0,1034891579154831360,0,602903076464640,0,-7737974517719040,0,-418138008698880,0,-3140694835200]
def n5_37 : List Int := [-1658286872985600,0,-311242987017338880,0,-7776461280604323840,0,-55770449064272855040,0,-119875065164888801280,0,39692057783335649280,0,350769383296550830080,0,274932972417963786240,0,-73942181946129776640,0,-222332500462266286080,0,-148107425422230097920,0,-36059179953204756480,0,15291654218651934720,0,15453616042472448000,0,5175908964789780480,0,812857630601256960,0,60402958838476800,0,1963919251046400,0,12376066129920]
def n5_38 : List Int := [0,-35257214734172160,0,-1997353710413414400,0,-26742619457370193920,0,-120221606637585039360,0,-162948148777074032640,0,106371204211927941120,0,380845124864106823680,0,230875682565134745600,0,-53704546743984291840,0,-162594379689394913280,0,-125742646498583040000,0,-52298702982542039040,0,-7524580163184906240,0,3149426370545080320,0,1614379287583795200,0,271594132804577280,0,20455861206097920,0,638228541358080,0,3140694835200]
def n5_39 : List Int := [-1681479696384000,0,-327257245026877440,0,-8613092133584240640,0,-69581988933056593920,0,-206201426991214755840,0,-174841858838117744640,0,168974679878066503680,0,353171295916743720960,0,182493780876244746240,0,-19241720370547752960,0,-97798596534954209280,0,-88069470582550302720,0,-46250555517713817600,0,-13772136394755194880,0,-1724987901953986560,0,67772341407682560,0,31888611200901120,0,2403116768870400,0,55067362590720]
def n5_40 : List Int := [0,-28674060661555200,0,-1802842007446487040,0,-26597910388597063680,0,-139299894853632000000,0,-280642377740860784640,0,-139748895114783621120,0,205656404916043776000,0,293741161262153072640,0,150118652127527731200,0,21283030660820336640,0,-35658239377718169600,0,-43140681346543119360,0,-26552281472678645760,0,-9348769082509532160,0,-1744203389708620800,0,-158744645838105600,0,-7511735749632000,0,-127044529029120,0,523449139200]
def n5_41 : List Int := [-952451947560960,0,-224591119877406720,0,-6720507215326740480,0,-61170002234211041280,0,-216168862362548305920,0,-297869153307753185280,0,-64427736143364096000,0,210734428258931834880,0,232435192083867893760,0,134089788659494256640,0,54536313620086702080,0,10793251812460861440,0,-7015728999540940800,0,-8037969512386621440,0,-3398138356603668480,0,-670162457628026880,0,-63174253863475200,0,-3132306982993920,0,-50914944614400]
def n5_42 : List Int := [0,-15012972283822080,0,-1095572799168184320,0,-18153161032288174080,0,-107051141047894671360,0,-258532646686744903680,0,-234163138917637816320,0,22089737972605255680,0,190130251739141898240,0,179511960730604175360,0,118470231035673477120,0,66089475717552783360,0,30477929439741342720,0,9567376415895951360,0,996791818129536000,0,-371116492771568640,0,-105438748407290880,0,-8838955253268480,0,-361286324060160,0,-2778306969600]
def n5_43 : List Int := [-470814314987520,0,-115531892958167040,0,-3718966679112253440,0,-36761523840582942720,0,-143044160748194365440,0,-230557495823947530240,0,-113393433141911224320,0,84136320771835822080,0,149936371353276579840,0,127258989881262243840,0,88471241251770286080,0,52242808236576030720,0,25954973339014594560,0,9825835509920563200,0,2302438298311311360,0,251390517835776000,0,12349501761454080,0,501335041474560,0,-2468387880960]
def n5_44 : List Int := [0,-8089141405286400,0,-546975745981808640,0,-9170721184898088960,0,-56288664847562833920,0,-142475118369067499520,0,-136561490384199352320,0,5135695470204026880,0,99258151735429693440,0,94793346509141606400,0,70216240653383270400,0,46611091751316111360,0,25821213678454824960,0,12073767850884464640,0,4503421793607720960,0,1094319600180142080,0,131335547014963200,0,8234659775938560,0,301142766059520,0,1449551462400]
def n5_45 : List Int := [-297641233612800,0,-58225647566192640,0,-1717939177154150400,0,-16618072504459591680,0,-63966447997424762880,0,-96688732729025495040,0,-25231168495414149120,0,68651348696723619840,0,70347061991278510080,0,36071241365570027520,0,18502613747625246720,0,10170394890144153600,0,4755774309159075840,0,2036553002701455360,0,841691062082273280,0,231611125550284800,0,24522060100976640,0,1171605840691200,0,29680236625920]
def n5_46 : List Int := [0,-3738683131822080,0,-233633808446914560,0,-3718905065122037760,0,-21873466135617208320,0,-50306033107599360000,0,-28627765619117260800,0,46453770840118394880,0,66243370126643036160,0,23235163042896445440,0,-7422636661006172160,0,-11907021629514301440,0,-7554977257717309440,0,-3469287860620738560,0,-1165102927424348160,0,-208577939904798720,0,-2843388052807680,0,111268013506560,0,-10909869342720,0,612032839680]
def n5_47 : List Int := [-81174881894400,0,-19366071962173440,0,-594519205903073280,0,-5618713609686220800,0,-19866380211931054080,0,-20603618359278305280,0,22989876364176261120,0,56895111931837808640,0,28541091273317744640,0,-11549328220129689600,0,-23531525066526965760,0,-17604340405816934400,0,-8756943810987294720,0,-3208644215126753280,0,-908193260246384640,0,-174277469657088000,0,-13263919954329600,0,-705770932961280,0,-16143095562240]
def n5_48 : List Int := [0,-643729698324480,0,-58588615252377600,0,-1015998205982146560,0,-5762391346753044480,0,-10221295497746841600,0,6915526447532605440,0,36311017098856366080,0,29046771998980177920,0,-4366854611280691200,0,-20556610665434480640,0,-17855875750357893120,0,-10124256899059599360,0,-4067836200274206720,0,-1146350803344721920,0,-250770924558858240,0,-44819549475194880,0,-2641247736791040,0,-97659379384320,0,-978447237120]
def n5_49 : List Int := [0,0,-2800984396922880,0,-116819946268262400,0,-1165358973981818880,0,-3459817082160414720,0,940134712297390080,0,17447601213391503360,0,21132789055853690880,0,449253189139169280,0,-14318733249108541440,0,-12247988424210309120,0,-6230599015112970240,0,-2489503878812958720,0,-737460673446912000,0,-112846307250032640,0,-6500805493248000,0,-3635836072611840,0,-50958182154240,0,-1778830540800]
def n5_50 : List Int := [0,-77824807403520,0,-8046621229056000,0,-157844944390717440,0,-804586905277562880,0,-131520343037706240,0,6609070848202506240,0,12040367434015703040,0,2181379373033717760,0,-9889053646647951360,0,-8525078043727134720,0,-2187248148748492800,0,573252735998883840,0,583117799507496960,0,205348139548416000,0,63573821129963520,0,16191652181760000,0,653716597063680,0,45531874590720,0,301989888000]
def n5_51 : List Int := [-5411658792960,0,-508341591736320,0,-15392543374049280,0,-135553919169331200,0,-122835281589043200,0,1936396243320176640,0,5477150729384755200,0,2462566325708390400,0,-5755300224057016320,0,-6565505070618869760,0,-1155181751227883520,0,1978926091483422720,0,1773944043225661440,0,726432152152473600,0,160697058012241920,0,24429611899084800,0,4779494600785920,0,148511970754560,0,5169329602560]
def n5_52 : List Int := [0,-35562329210880,0,-1449229339852800,0,-18864676137861120,0,-48620671944622080,0,390789179941847040,0,1871930920890531840,0,1666140187923578880,0,-2403893958365675520,0,-4285349968004874240,0,-1191749265028546560,0,1520225943188889600,0,1678356005996728320,0,880227842574090240,0,270892390023229440,0,39338851813355520,0,1042086778736640,0,513962073538560,0,424090828800,0,120795955200]
def n5_53 : List Int := [0,0,-101983998443520,0,-2281024247562240,0,-12661960873082880,0,41576709991956480,0,446475857968496640,0,704914307835494400,0,-725732194516992000,0,-2202883608228003840,0,-918723338349281280,0,888616616597544960,0,1023329782372270080,0,497343934562549760,0,172633192619458560,0,43231109302517760,0,3018517306982400,0,-1315307995176960,0,-5205528576000,0,-1934348451840]
def n5_54 : List Int := [0,0,0,-161190122618880,0,-1951474762383360,0,-110724592435200,0,71400794577960960,0,197578148617912320,0,-173815992067031040,0,-945281674857676800,0,-583996600066867200,0,511805967118172160,0,638825320053596160,0,166392156267417600,0,-42280250986536960,0,-27674354357637120,0,-2650753756262400,0,-90229939630080,0,-366717661593600,0,-3942049873920,0,-120795955200]
def n5_55 : List Int := [0,0,0,0,-137266483691520,0,-440937448734720,0,8343102569840640,0,41276752873390080,0,-28932964708515840,0,-334613959991623680,0,-334819171242147840,0,217329213819617280,0,419170904979087360,0,96394229499617280,0,-114768727252254720,0,-90431033578782720,0,-27126021330247680,0,-2596378824007680,0,234518702899200,0,-39445589852160,0,138854400000]
def n5_56 : List Int := [0,0,0,0,0,-26965683732480,0,927030438789120,0,7471904399032320,0,893735298662400,0,-86995346695127040,0,-147365348075765760,0,48181426629672960,0,220551941082808320,0,86513190542991360,0,-71661742333102080,0,-77923112982896640,0,-33576366228203520,0,-7865155518167040,0,-588190447011840,0,117220703354880,0,-1250979348480,0,36238786560]
def n5_57 : List Int := [0,0,0,0,0,0,73927124582400,0,1102930992168960,0,1987422002872320,0,-14537979073658880,0,-44155957837824000,0,1532508766863360,0,90479206247792640,0,57967183900262400,0,-29389881265336320,0,-42292214460334080,0,-18077751859322880,0,-4918255018536960,0,-1170929532579840,0,-125697705676800,0,21552478126080,0,16625172480]
def n5_58 : List Int := [0,0,0,0,0,0,0,86193953832960,0,437914655784960,0,-1473727577456640,0,-9111544788418560,0,-2033812201144320,0,31654627491348480,0,32261814571008000,0,-7774992804986880,0,-20290302200432640,0,-6371778343956480,0,853230457681920,0,559863422023680,0,-55833180088320,0,-34445963919360,0,1754681180160,0,-4026531840]
def n5_59 : List Int := [0,0,0,0,0,0,0,0,33934352056320,0,-126719361024000,0,-1513650231705600,0,-1042450478530560,0,8973682559877120,0,14969550675148800,0,1579568505077760,0,-7825031256883200,0,-2238277722439680,0,2300082147164160,0,1652666638417920,0,419915775098880,0,19558583500800,0,-6901545861120,0,47526051840]
def n5_60 : List Int := [0,0,0,0,0,0,0,0,0,-11295554273280,0,-224251556659200,0,-411567178383360,0,1671292912926720,0,4952763518976000,0,2530388649738240,0,-1692850909102080,0,-286252768419840,0,1801357116702720,0,1294535749754880,0,429961158451200,0,94044916654080,0,7791626649600,0,-731486945280]
def n5_61 : List Int := [0,0,0,0,0,0,0,0,0,0,-19470986772480,0,-92040713994240,0,156516215685120,0,1067084523110400,0,1026417273569280,0,-173311210045440,0,245173530624000,0,1271107778641920,0,896466774097920,0,229827614146560,0,32541711728640,0,10794380574720,0,1656401264640,0,-30633492480]
def n5_62 : List Int := [0,0,0,0,0,0,0,0,0,0,0,-8341243822080,0,5429660221440,0,160595281182720,0,236738061434880,0,-65722845265920,0,33394458869760,0,612125061488640,0,604690313625600,0,188222941716480,0,-3117900226560,0,-9257601884160,0,93730406400,0,194878832640]
def n5_63 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,344740331520,0,21435659059200,0,47336868741120,0,-26477471170560,0,-60754469437440,0,147666109808640,0,272812135219200,0,146344944599040,0,21362009948160,0,-7797183037440,0,-3150071070720,0,-207035596800,0,9549250560]
def n5_64 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,1993251225600,0,9019201290240,0,-844365004800,0,-26764112855040,0,7470664519680,0,71077751877120,0,64191566592000,0,23404772175360,0,3484123230720,0,-777485406720,0,-413871144960,0,-34817310720]
def n5_65 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,901726863360,0,960137134080,0,-4643245424640,0,-3993906677760,0,11139886525440,0,16698708910080,0,8901349201920,0,3583621708800,0,1440329456640,0,201198259200,0,-15148154880,0,-2028994560]
def n5_66 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,102540902400,0,-595150602240,0,-1257627893760,0,1201197004800,0,3523084623360,0,2129084728320,0,697701496320,0,644841008640,0,375993914880,0,65618227200,0,2581463040]
def n5_67 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-71548600320,0,-303456583680,0,-59990906880,0,653756160000,0,670131302400,0,150648299520,0,-36102850560,0,60650956800,0,46521692160,0,7233331200,0,261488640]
def n5_68 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-39775272960,0,-71184752640,0,28513167360,0,153412992000,0,134963650560,0,3059573760,0,-51851934720,0,-13472793600,0,778874880,0,195256320]
def n5_69 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-9371566080,0,-12517693440,0,1421721600,0,31983759360,0,35001446400,0,-7658373120,0,-19209523200,0,-5394708480,0,-454164480,0,-15482880]
def n5_70 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-929341440,0,-2876897280,0,-1683686400,0,7965296640,0,6847718400,0,-3938903040,0,-3841582080,0,-733286400,0,-38707200]
def n5_71 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,70072320,0,-750950400,0,-340439040,0,1695375360,0,665241600,0,-893921280,0,-415027200,0,-38707200]
def n5_72 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,32163840,0,-134945280,0,-9000960,0,232250880,0,-5260800,0,-101767680,0,-19353600]
def n5_73 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,3732480,0,-13455360,0,3471360,0,17802240,0,-7203840,0,-4838400]
def n5_74 : List Int := [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,161280,0,-568320,0,284160,0,591360,0,-483840]
def n5 : List (List Int) := [n5_0, n5_1, n5_2, n5_3, n5_4, n5_5, n5_6, n5_7, n5_8, n5_9, n5_10, n5_11, n5_12, n5_13, n5_14, n5_15, n5_16, n5_17, n5_18, n5_19, n5_20, n5_21, n5_22, n5_23, n5_24, n5_25, n5_26, n5_27, n5_28, n5_29, n5_30, n5_31, n5_32, n5_33, n5_34, n5_35, n5_36, n5_37, n5_38, n5_39, n5_40, n5_41, n5_42, n5_43, n5_44, n5_45, n5_46, n5_47, n5_48, n5_49, n5_50, n5_51, n5_52, n5_53, n5_54, n5_55, n5_56, n5_57, n5_58, n5_59, n5_60, n5_61, n5_62, n5_63, n5_64, n5_65, n5_66, n5_67, n5_68, n5_69, n5_70, n5_71, n5_72, n5_73, n5_74]
end Elizalde.ElementaryData
end

section
namespace Elizalde.ElementaryRadical
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
theorem root_log (D : Derivation ℚ K K) (r g : K) (hr : r^2=g) (hg : g≠0) :
    D r = r*(D g/(2*g)) := by
  have he := congrArg D hr
  simp only [Derivation.leibniz_pow, smul_eq_mul, Nat.reduceSub,
    pow_one] at he
  field_simp
  linear_combination r*he - 2*D r*hr
theorem pow_log (D : Derivation ℚ K K) (m : K) (hm : m≠0) (i : ℕ) :
    D (m^i) = m^i*((i : K)*D m / m) := by
  cases i with
  | zero => simp
  | succ i =>
    rw [Derivation.leibniz_pow]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.succ_sub_one, Nat.cast_succ, pow_succ]
    field_simp
theorem quotient_log (D : Derivation ℚ K K) (r g h m n : K) (i : ℕ)
    (hr : r^2=g) (hg : g≠0) (hh : h≠0) (hm : m≠0) :
    D (r*n/(h*m^i)) = r/(h*m^i) *
      (D n + n*(D g/(2*g)-D h/h-(i:K)*D m/m)) := by
  rw [D.leibniz_div, D.leibniz r n, D.leibniz h (m^i), root_log D r g hr hg, pow_log D m hm i]
  simp only [smul_eq_mul]
  field_simp
  ring
def kfun (c x : K) := x^2+1+2*c*x
def dfun (c x : K) := 2*x+c*(x^2+1)
def tfun (c x : K) := c*(1-x^2)
def gfun (c x : K) := 4*x^2-(tfun c x)^2
def hfun (c x : K) := (1-x^2)*(2*x-tfun c x)*kfun c x
def n0 (c x : K) := (1+c*x)*(2*x-c*(x^2+1))
def jfun (k h g : K) := k*h*g
def mfun (c k h g : K) := c*k*jfun k h g
def next (D : Derivation ℚ K K) (d k h g n : K) (i : ℕ) :=
  -d^2 * (jfun k h g * D n +
    (-((i:K)+1)*k*g*D h + (1/2-(i:K))*k*h*D g - 2*i*h*g*D k)*n)
theorem jacobian (D : Derivation ℚ K K) (c x : K) (hc : D c=0) (hx : D x=1)
    (hd : dfun c x ≠ 0) :
    D (tfun c x/(2*dfun c x)) = -c*kfun c x/(dfun c x)^2 := by
  have htwo : D 2=0 := D.map_natCast 2
  simp [tfun, dfun, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hx, hc, htwo]
  unfold kfun
  change 2*x+c*(x^2+1) ≠ 0 at hd
  field_simp
  ring
theorem residue_step (D : Derivation ℚ K K) (c d k h g r n : K) (i : ℕ)
    (hc : c≠0) (hDc : D c=0) (hk : k≠0) (hh : h≠0) (hg : g≠0) (hr : r^2=g) :
    let m := mfun c k h g
    (-d^2/(c*k)) * D (r*n/(h*m^i)) = r * next D d k h g n i /(h*m^(i+1)) := by
  let m := mfun c k h g
  have hm : m ≠ 0 := by dsimp [m, mfun, jfun]; positivity
  change (-d^2/(c*k)) * D (r*n/(h*m^i)) = _ / (h*m^(i+1))
  rw [quotient_log D r g h m n i hr hg hh hm, pow_succ m i]
  have hlog : D m/m = 2*D k/k+D h/h+D g/g := by
    dsimp [m,mfun,jfun]
    simp only [D.leibniz, hDc, smul_eq_mul, mul_zero, add_zero]
    field_simp
    ring
  rw [show (i:K)*D m/m = (i:K)*(D m/m) by ring, hlog]
  unfold next jfun
  have hm' : m = c*k*(k*h*g) := rfl
  generalize m^i = mi at *
  by_cases hmi : mi=0
  · simp [hmi]
  · rw [hm']
    field_simp
    ring
end Elizalde.ElementaryRadical
end

section
namespace Elizalde.ElementaryQ
open Elizalde.ElementaryPacking Elizalde.ElementaryData Elizalde.EllipticData
instance : Add Expr := ⟨.add⟩
instance : Sub Expr := ⟨.sub⟩
instance : Mul Expr := ⟨.mul⟩
instance : HPow Expr ℕ Expr := ⟨.pow⟩
instance (n : ℕ) : OfNat Expr n := ⟨.lit n⟩
def plus : Expr → Expr → Expr
  | .lit 0,b => b
  | a,.lit 0 => a
  | a,b => a+b
def times' : Expr → Expr → Expr
  | .lit 0,_ | _,.lit 0 => 0
  | .lit 1,b => b
  | a,.lit 1 => a
  | a,b => a*b
def dx : Expr → Expr
  | .lit _ | .c => .lit 0
  | .x => .lit 1
  | .add p q => plus (dx p) (dx q)
  | .sub p q => plus (dx p) (times' (.lit (-1)) (dx q))
  | .mul p q => plus (times' (dx p) q) (times' p (dx q))
  | .pow p n => times' (dx p) (times' (.lit n) (.pow p (n-1)))
theorem plus_eval {K : Type*} [CommRing K] (c x : K) (p q : Expr) :
    (plus p q).eval c x = p.eval c x + q.eval c x := by
  unfold plus; split <;> simp [Expr.eval]
theorem times_eval {K : Type*} [CommRing K] (c x : K) (p q : Expr) :
    (times' p q).eval c x = p.eval c x * q.eval c x := by
  unfold times'; split <;> simp [Expr.eval]
theorem deriv_eval {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
    (D : Derivation ℚ K K) (c x : K) (hc : D c=0) (hx : D x=1) (p : Expr) :
    D (p.eval c x) = (dx p).eval c x := by
  induction p with
  | lit a => simp [Expr.eval, dx]
  | c => simpa [Expr.eval,dx] using hc
  | x => simpa [Expr.eval,dx] using hx
  | add p q hp hq => simp only [Expr.eval, dx, plus_eval, map_add, hp, hq]
  | sub p q hp hq =>
    simp only [Expr.eval, dx, plus_eval, times_eval, Int.cast_neg, Int.cast_one, map_sub,hp,hq]; ring
  | mul p q hp hq => simp only [Expr.eval, dx, plus_eval, times_eval, D.leibniz, smul_eq_mul,hp,hq]; ring
  | pow p n hp =>
    simp only [Expr.eval, dx, times_eval, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hp]
    simp only [Int.cast_natCast]
    ring
def hor (arg : Expr) : List Expr → Expr
  | [] => 0
  | [a] => a
  | a::b::r => plus a (times' arg (hor arg (b::r)))
def square (p : List (List Int)) : Expr :=
  hor .x (p.map fun row => hor .c (row.map .lit))
def U : ℕ → Expr
  | 0 => square n0
  | 1 => square n1
  | 2 => square n2
  | 3 => square n3
  | 4 => square n4
  | _ => square n5
def c : Expr := .c
def x : Expr := .x
def d := 2*x+c*(x^2+1)
def t := c*(1-x^2)
def k := x^2+1+2*c*x
def g := 4*x^2-t^2
def h := (1-x^2)*(2*x-t)*k
def j := k*h*g
def m := c*k*j
def initial := U 0 - (1+c*x)*(2*x-c*(x^2+1))
def residual (i : ℕ) : Expr :=
  let v := Expr.lit i
  let l := (0-2*(v+1))*k*g*dx h + (1-2*v)*k*h*dx g - 4*v*h*g*dx k
  U (i+1) + d^2*(2*j*dx (U i)+l*U i)
def homog (p : List (List Int)) : Expr :=
  ((p.zipIdx.map fun entry =>
    times' (hor (c+1) (entry.1.map .lit)) (times' (t^entry.2) ((2*d)^(27-entry.2))))).foldr plus 0
def lastResidue : Expr :=
  ((operator.zipIdx.map fun entry =>
    times' (homog entry.1) (times' (U entry.2) ((2*m)^(5-entry.2))))).foldr plus 0
def passed (e : Expr) : Bool :=
  let b := e.mass 1 1+1
  let v := e.mass b 1+1
  e.eval (b:ℤ) (v:ℤ) == 0
theorem sound {K : Type*} [CommRing K] (e : Expr) (he : passed e=true) (c x : K) : e.eval c x = 0 := by
  exact expr_zero _ _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) (beq_iff_eq.mp he) _ _
end Elizalde.ElementaryQ
end

section
namespace Elizalde.ElementaryQ
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem initial_cert : passed initial = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec0_cert : passed (residual 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec1_cert : passed (residual 1) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec2_cert : passed (residual 2) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec3_cert : passed (residual 3) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem rec4_cert : passed (residual 4) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem last_cert : passed lastResidue = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem last_identity {K : Type*} [CommRing K] (c x : K) :
    lastResidue.eval c x=0 := sound _ last_cert c x
end Elizalde.ElementaryQ
end

section
namespace Elizalde.ElementaryQ
open Elizalde.ElementaryPacking Elizalde.Elementary Elizalde.EllipticData
open Elizalde.ElementaryRadical (kfun dfun tfun hfun gfun jfun mfun next)
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_add (s v : K) (p q : Expr) : (p+q).eval s v = p.eval s v+q.eval s v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_sub (s v : K) (p q : Expr) : (p-q).eval s v = p.eval s v-q.eval s v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_mul (s v : K) (p q : Expr) : (p*q).eval s v = p.eval s v*q.eval s v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_pow (s v : K) (p : Expr) (i : ℕ) : (p^i).eval s v=p.eval s v^i := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_num (s v : K) (i : ℕ) : (OfNat.ofNat i : Expr).eval s v=(i:K) := by
  change ((i:ℤ):K) = i
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem e0 (s v : K) : (0:Expr).eval s v=0 := by change ((0:ℤ):K)=0; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem e1 (s v : K) : (1:Expr).eval s v=1 := by change ((1:ℤ):K)=1; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem e2 (s v : K) : (2:Expr).eval s v=2 := by change ((2:ℤ):K)=2; norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem e4 (s v : K) : (4:Expr).eval s v=4 := by change ((4:ℤ):K)=4; norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem ec (s v : K) : c.eval s v=s := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem ex (s v : K) : x.eval s v=v := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem et (s v : K) : t.eval s v=tfun s v := by simp [t,tfun,eval_mul,eval_sub,eval_pow,e1,ec,ex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem ed (s v : K) : d.eval s v=dfun s v := by simp [d,dfun,eval_mul,eval_add,eval_pow,e1,e2,ec,ex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem ek (s v : K) : k.eval s v=kfun s v := by simp [k,kfun,eval_mul,eval_add,eval_pow,e1,e2,ec,ex]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eg (s v : K) : g.eval s v=gfun s v := by simp [g,gfun,eval_mul,eval_sub,eval_pow,e4,ex,et]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eh (s v : K) : h.eval s v=hfun s v := by simp [h,hfun,eval_mul,eval_sub,eval_pow,e1,e2,ex,et,ek]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem ej (s v : K) : j.eval s v=jfun (kfun s v) (hfun s v) (gfun s v) := by simp [j,jfun,eval_mul,eg,eh,ek]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem em (s v : K) : m.eval s v=mfun s (kfun s v) (hfun s v) (gfun s v) := by simp [m,mfun,eval_mul,ej,ek,ec]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem eval_hor (s v : K) (u : Expr) (r : List Int) :
    (hor u (r.map .lit)).eval s v = intPoly (u.eval s v) r := by
  induction r with
  | nil => simp [hor, intPoly, horner, e0]
  | cons a r ih =>
    cases r with
    | nil => simp [hor, intPoly, horner, Expr.eval]
    | cons b r =>
      change (plus (.lit a) (times' u (hor u ((b::r).map .lit)))).eval s v = _
      rw [plus_eval, times_eval, ih]
      rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem homogeneous_eval (cc xx : K) (p : List (List Int)) (hlen : p.length ≤ 28)
    (he : 2*dfun cc xx ≠ 0) :
    (homog p).eval cc xx = (2*dfun cc xx)^27 * plane (cc+1) (tfun cc xx/(2*dfun cc xx)) p := by
  let a := tfun cc xx
  let b := 2*dfun cc xx
  let zz := a/b
  have ab : zz*b=a := div_mul_cancel₀ _ he
  have row (i : ℕ) (hi : i≤27) : a^i*b^(27-i) = b^27*zz^i := by
    rw [← ab, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le hi, mul_comm]
  have hh (q : List (List Int)) (i : ℕ) (hi : i+q.length≤28) :
      ((q.zipIdx i |>.map fun entry =>
        times' (hor (c+1) (entry.1.map .lit)) (times' (t^entry.2) ((2*d)^(27-entry.2))))
        |>.foldr plus 0).eval cc xx = b^27 * zz^i * plane (cc+1) zz q := by
    induction q generalizing i with
    | nil => simp [plane, horner, e0]
    | cons q qs ih =>
      have hi' : i+1+qs.length ≤ 28 := by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
      have hi0 : i≤27 := by simp at hi; omega
      simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons, plus_eval, times_eval, eval_hor, ih _ hi', eval_add,eval_mul,eval_pow,e1,e2,ec,et,ed]
      change intPoly (cc+1) q * (a^i*b^(27-i)) + _ = b^27*zz^i*(intPoly (cc+1) q + zz*_)
      rw [row i hi0, pow_succ]; unfold plane
      ring
  simpa [homog, zz, a, b] using hh p 0 (by simpa using hlen)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem numerator_rec (D : Derivation ℚ K K) (cc xx : K) (hc : D cc=0) (hx : D xx=1)
    (i : ℕ) (hi : i<5) :
    (U (i+1)).eval cc xx = 2*next D (dfun cc xx) (kfun cc xx) (hfun cc xx)
      (gfun cc xx) ((U i).eval cc xx) i := by
  have good : passed (residual i)=true := by
    interval_cases i
    · exact rec0_cert
    · exact rec1_cert
    · exact rec2_cert
    · exact rec3_cert
    · exact rec4_cert
  have hh := sound _ good cc xx
  simp only [residual, eval_add, eval_sub, eval_mul, eval_pow, e0,e1,e2,e4,
    ← deriv_eval D cc xx hc hx (U i), ← deriv_eval D cc xx hc hx h,
    ← deriv_eval D cc xx hc hx g, ← deriv_eval D cc xx hc hx k,
    ed,ej,ek,eh,eg, show ∀ a : ℤ, (Expr.lit a).eval cc xx = (a:K) from fun _ => rfl, Int.cast_natCast] at hh
  dsimp only [next]
  linear_combination hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem numerator_initial (cc xx : K) :
    (U 0).eval cc xx = Elizalde.ElementaryRadical.n0 cc xx := by
  have hh := sound _ initial_cert cc xx
  simp only [initial, eval_sub, eval_mul, eval_add, eval_pow, e1,e2,ec,ex,sub_eq_zero] at hh
  exact hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
private theorem operator_sum (cc xx : K) (hd : dfun cc xx ≠ 0) :
    let z := tfun cc xx/(2*dfun cc xx)
    let M := 2*mfun cc (kfun cc xx) (hfun cc xx) (gfun cc xx)
    let p := fun a => plane (cc+1) z a
    let u := fun i => (U i).eval cc xx
    p operator_0*u 0*M^5 + p operator_1*u 1*M^4 + p operator_2*u 2*M^3 +
      p operator_3*u 3*M^2 + p operator_4*u 4*M + p operator_5*u 5=0 := by
  have hd2 : 2*dfun cc xx ≠ 0 := mul_ne_zero (by norm_num) hd
  have hs := sound _ last_cert cc xx
  simp only [lastResidue, operator, List.zipIdx_cons, List.zipIdx_nil, List.map_cons, List.map_nil,
    List.foldr_cons, List.foldr_nil, plus_eval, times_eval, eval_pow, eval_mul, e2, e0, em] at hs
  rw [homogeneous_eval cc xx operator_0 (by decide) hd2,
    homogeneous_eval cc xx operator_1 (by decide) hd2,
    homogeneous_eval cc xx operator_2 (by decide) hd2,
    homogeneous_eval cc xx operator_3 (by decide) hd2,
    homogeneous_eval cc xx operator_4 (by decide) hd2,
    homogeneous_eval cc xx operator_5 (by decide) hd2] at hs
  dsimp only
  apply mul_left_cancel₀ (pow_ne_zero 27 hd2)
  rw [mul_zero]
  norm_num1 at hs
  linear_combination hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
def zDerivative (D : Derivation ℚ K K) (cc xx : K) (a : K) :=
  -(dfun cc xx)^2/(cc*kfun cc xx)*D a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 3000000 in
theorem normalized_annihilated (D : Derivation ℚ K K) (cc xx rr : K) (hDc : D cc=0) (hDx : D xx=1)
    (hc : cc≠0) (hd : dfun cc xx≠0) (hk : kfun cc xx≠0) (hh : hfun cc xx≠0)
    (hg : gfun cc xx≠0) (hr : rr^2=gfun cc xx) :
    operatorApply (zDerivative D cc xx) (cc+1) (tfun cc xx/(2*dfun cc xx))
      (rr*Elizalde.ElementaryRadical.n0 cc xx/(hfun cc xx)) = 0 := by
  let h' := hfun cc xx
  let k' := kfun cc xx
  let g' := gfun cc xx
  let m' := mfun cc k' h' g'
  let M := 2*m'
  let q (i : ℕ) := rr*(U i).eval cc xx/(h'*M^i)
  have hm : m' ≠ 0 := by dsimp [m',mfun,jfun]; exact mul_ne_zero (mul_ne_zero hc hk) (mul_ne_zero (mul_ne_zero hk hh) hg)
  have hm2 : M≠0 := mul_ne_zero (by norm_num) hm
  have q0 : rr * Elizalde.ElementaryRadical.n0 cc xx / hfun cc xx = q 0 := by
    simp [q, numerator_initial, h']
  have qstep (i : ℕ) (hi : i<5) : zDerivative D cc xx (q i) = q (i+1) := by
    let n := (U i).eval cc xx
    have eq1 : q i = (rr*n/(h'*m'^i))/(2:K)^i := by
      dsimp [q, M, n]; field_simp; ring
    have Dtwo : D ((2:K)^i) = 0 := by
      have D2 : D 2=0 := D.map_natCast 2
      simp [Derivation.leibniz_pow, D2]
    have hstep := Elizalde.ElementaryRadical.residue_step D cc (dfun cc xx) k' h' g' rr n i hc hDc hk hh hg hr
    change _ * D (rr*n/(h'*m'^i)) = rr * next D _ _ _ _ n i / (h'*m'^(i+1)) at hstep
    dsimp only [zDerivative]
    rw [eq1, D.leibniz_div_const _ _ Dtwo, smul_eq_mul, mul_left_comm, hstep]
    dsimp only [q]
    rw [numerator_rec D cc xx hDc hDx i hi]
    change _ = rr*(2*next D _ k' h' g' n i)/(h'*M^(i+1))
    dsimp only [M]
    rw [mul_pow, pow_succ (2:K)]
    field_simp
  rw [q0]
  simp only [operatorApply, qstep 0 (by decide), qstep 1 (by decide), qstep 2 (by decide),
    qstep 3 (by decide), qstep 4 (by decide)]
  let p := plane (cc+1) (tfun cc xx/(2*dfun cc xx))
  let u := fun i => (U i).eval cc xx
  have hs := operator_sum cc xx hd
  change p operator_0*u 0*M^5 + p operator_1*u 1*M^4 + p operator_2*u 2*M^3 +
    p operator_3*u 3*M^2 + p operator_4*u 4*M + p operator_5*u 5=0 at hs
  have hh' : h'≠0 := hh
  have den (i : ℕ) (hi : i≤5) : (h'*M^5) * q i = rr*u i * M^(5-i) := by
    have hp : M^5=M^i*M^(5-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
    dsimp only [q,u]
    rw [hp]
    field_simp [hh',hm2]
  change p operator_0*q 0 + p operator_1*q 1 + p operator_2*q 2 +
    p operator_3*q 3 + p operator_4*q 4 + p operator_5*q 5 = 0
  apply mul_left_cancel₀ (mul_ne_zero hh' (pow_ne_zero 5 hm2))
  rw [mul_zero]
  simp only [mul_add]
  have oneterm (a : List (List ℤ)) (i : ℕ) (hi : i≤5) :
      h'*M^5*(p a*q i) = p a*(rr*u i*M^(5-i)) := by rw [mul_left_comm, den i hi]
  rw [oneterm _ 0 (by decide),oneterm _ 1 (by decide),oneterm _ 2 (by decide),
    oneterm _ 3 (by decide),oneterm _ 4 (by decide),oneterm _ 5 (by decide)]
  norm_num1
  linear_combination rr*hs
end Elizalde.ElementaryQ
end

section
namespace Elizalde.ElementaryQ
open Elizalde.Elementary Elizalde.ElementaryRadical
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
def movingW (cc xx : K) := cc*(xx^2+1)/dfun cc xx
def movingZ (cc xx : K) := tfun cc xx/(2*dfun cc xx)
def movingQ (cc xx rr : K) :=
  KernelConic.residueFactor cc (movingZ cc xx) (movingW cc xx) * (rr/dfun cc xx)
def normalization (cc : K) := -(2*(cc+1))/(cc*(1+cc^2))
omit [Algebra ℚ K] in
theorem radical_on_conic (cc xx rr : K) (hd : dfun cc xx ≠ 0) (hr : rr^2=gfun cc xx) :
    (rr/dfun cc xx)^2 = (1-movingW cc xx)^2-4*(movingZ cc xx)^2 := by
  unfold movingW movingZ
  rw [div_pow, hr]
  field_simp [hd]
  dsimp only [gfun, dfun, tfun]
  ring
omit [Algebra ℚ K] in
theorem movingQ_normalized (cc xx rr : K) (hc : cc≠0) (hd : dfun cc xx ≠ 0) (hh : hfun cc xx ≠ 0)
    (hu : 1+cc^2 ≠ 0) (hz : movingZ cc xx ≠ 0)
    (hw : movingW cc xx-2*movingZ cc xx ≠ 0) (hv : 1-movingW cc xx-2*movingZ cc xx ≠ 0)
    (hp : movingW cc xx+cc^2*(1-movingW cc xx) ≠ 0) :
    movingQ cc xx rr = normalization cc * (rr*Elizalde.ElementaryRadical.n0 cc xx/hfun cc xx) := by
  unfold movingQ normalization KernelConic.residueFactor
  rw [div_mul_div_comm, div_mul_div_comm]
  apply (div_eq_div_iff _ _).2
  · unfold movingW movingZ
    dsimp only [Elizalde.ElementaryRadical.n0, hfun, kfun]
    field_simp [hd]
    dsimp only [dfun, tfun]
    ring
  · exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hz) hu) hw) hv) hp) hd
  · exact mul_ne_zero (mul_ne_zero hc hu) hh
theorem movingQ_annihilated (D : Derivation ℚ K K) (cc xx rr : K) (hDc : D cc=0) (hDx : D xx=1)
    (hc : cc≠0) (hd : dfun cc xx≠0) (hk : kfun cc xx≠0) (hh : hfun cc xx≠0)
    (hg : gfun cc xx≠0) (hr : rr^2=gfun cc xx)
    (hu : 1+cc^2 ≠ 0) (hz : movingZ cc xx ≠ 0)
    (hw : movingW cc xx-2*movingZ cc xx ≠ 0) (hv : 1-movingW cc xx-2*movingZ cc xx ≠ 0)
    (hp : movingW cc xx+cc^2*(1-movingW cc xx) ≠ 0) :
    operatorApply (zDerivative D cc xx) (cc+1) (movingZ cc xx) (movingQ cc xx rr)=0 := by
  have htwo : D 2=0 := D.map_natCast 2
  have hcst : D (normalization cc) = 0 := by
    simp [normalization, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hDc, htwo]
  have hdistr (y : K) : zDerivative D cc xx (normalization cc * y) =
      normalization cc*zDerivative D cc xx y := by
    simp [zDerivative, D.leibniz, hcst, mul_left_comm]
  rw [movingQ_normalized cc xx rr hc hd hh hu hz hw hv hp]
  have he := normalized_annihilated D cc xx rr hDc hDx hc hd hk hh hg hr
  dsimp only [operatorApply, movingZ] at *
  simp only [hdistr]
  linear_combination normalization cc * he
end Elizalde.ElementaryQ
end

section
namespace Elizalde.ElementaryQ
open Elizalde.Elementary Elizalde.ElementaryRadical
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
def inverseCoordinate (cc z w : K) := (w-2*z)/(cc*(1-w))
omit [Algebra ℚ K] in
theorem recover_coordinates (cc z w : K) (hc : cc≠0) (hv : 1-w≠0)
    (hroot : KernelConic.pole cc z w = 0)
    (hd : dfun cc (inverseCoordinate cc z w) ≠ 0) :
    movingW cc (inverseCoordinate cc z w)=w ∧ movingZ cc (inverseCoordinate cc z w)=z := by
  let xx := inverseCoordinate cc z w
  have ha : cc*(1-w)*xx = w-2*z := by dsimp [xx,inverseCoordinate]; field_simp
  have hb : (w+2*z)*xx=cc*(1-w) := by
    apply mul_left_cancel₀ (mul_ne_zero hc hv)
    unfold KernelConic.pole at hroot
    linear_combination (w+2*z)*ha + hroot
  have hw : cc*(1-w)*(xx^2+1)=2*w*xx := by linear_combination xx*ha-hb
  have hz : cc*(1-w)*(1-xx^2)=4*z*xx := by linear_combination -xx*ha-hb
  have he : (1-w)*dfun cc xx=2*xx := by dsimp [dfun]; linear_combination hw
  constructor
  · apply (div_eq_iff hd).2
    change cc*(xx^2+1)=w*dfun cc xx
    apply mul_left_cancel₀ hv
    linear_combination hw-w*he
  · apply (div_eq_iff (mul_ne_zero (by norm_num : (2:K)≠0) hd)).2
    change cc*(1-xx^2)=z*(2*dfun cc xx)
    apply mul_left_cancel₀ hv
    linear_combination hz-2*z*he
private theorem jacobian_along (D : Derivation ℚ K K) (cc xx : K) (hc : D cc=0)
    (hd : dfun cc xx≠0) :
    D (movingZ cc xx) = (-cc*kfun cc xx/(dfun cc xx)^2)*D xx := by
  have htwo : D 2=0 := D.map_natCast 2
  simp [movingZ, tfun, dfun, D.leibniz_div, D.leibniz, Derivation.leibniz_pow, hc, htwo]
  unfold kfun
  change 2*xx+cc*(xx^2+1) ≠ 0 at hd
  field_simp
  ring
theorem original_moving_residue (D : Derivation ℚ K K) (cc z w radical : K)
    (hDc : D cc=0) (hDz : D z=1) (hc : cc≠0) (hv0 : 1-w ≠ 0)
    (hroot : KernelConic.pole cc z w=0) (hr : radical^2=(1-w)^2-4*z^2)
    (hd : dfun cc (inverseCoordinate cc z w)≠0)
    (hk : kfun cc (inverseCoordinate cc z w)≠0)
    (hh : hfun cc (inverseCoordinate cc z w)≠0)
    (hg : gfun cc (inverseCoordinate cc z w)≠0)
    (hu : 1+cc^2≠0) (hz : z≠0) (hw : w-2*z≠0) (hv : 1-w-2*z≠0)
    (hp : w+cc^2*(1-w)≠0) :
    operatorApply D (cc+1) z (KernelConic.residueFactor cc z w * radical)=0 := by
  let xx := inverseCoordinate cc z w
  change dfun cc xx ≠ 0 at hd
  change kfun cc xx ≠ 0 at hk
  change hfun cc xx ≠ 0 at hh
  change gfun cc xx ≠ 0 at hg
  let fac := -cc*kfun cc xx/(dfun cc xx)^2
  let rr := radical*dfun cc xx
  let Dp : Derivation ℚ K K := fac • D
  obtain ⟨hW,hZ⟩ := recover_coordinates cc z w hc hv0 hroot hd
  change movingW cc xx=w at hW
  change movingZ cc xx=z at hZ
  have hx : Dp xx=1 := by
    have hj := jacobian_along D cc xx hDc hd
    rw [hZ, hDz] at hj
    exact hj.symm
  have hDp : Dp cc=0 := by simp [Dp,Derivation.smul_apply,hDc]
  have hrr : rr^2=gfun cc xx := by
    dsimp only [rr]
    rw [mul_pow, hr, ← hW, ← hZ]
    unfold movingW movingZ
    field_simp [hd]
    dsimp only [dfun,tfun,gfun]
    ring
  have hdistr : zDerivative Dp cc xx = D := by
    funext a
    change (-(dfun cc xx)^2/(cc*kfun cc xx))*(fac*D a) = D a
    dsimp only [fac]
    field_simp [hc,hk,hd]
  have he := movingQ_annihilated Dp cc xx rr hDp hx hc hd hk hh hg hrr hu
    (by simpa [hZ] using hz) (by simpa [hW,hZ] using hw) (by simpa [hW,hZ] using hv)
    (by simpa [hW] using hp)
  simpa only [hdistr, movingQ, hZ, hW, rr, mul_div_cancel_right₀ _ hd] using he
theorem moving_residue (D : Derivation ℚ K K) (cc z w radical : K)
    (hDc : D cc=0) (hDz : D z=1) (hc : cc≠0) (hv0 : 1-w ≠ 0)
    (hroot : KernelConic.pole cc z w=0) (hr : radical^2=(1-w)^2-4*z^2) (hrn : radical≠0)
    (hu : 1+cc^2≠0) (hz : z≠0) (hw : w-2*z≠0) (hv : 1-w-2*z≠0)
    (hp : w+cc^2*(1-w)≠0) :
    operatorApply D (cc+1) z (KernelConic.residueFactor cc z w * radical)=0 := by
  let xx := inverseCoordinate cc z w
  have hx : xx≠0 := div_ne_zero hw (mul_ne_zero hc hv0)
  have ha : cc*(1-w)*xx=w-2*z := by dsimp [xx,inverseCoordinate]; field_simp
  have hb : (w+2*z)*xx=cc*(1-w) := by
    apply mul_left_cancel₀ (mul_ne_zero hc hv0)
    dsimp only [KernelConic.pole] at hroot
    linear_combination (w+2*z)*ha + hroot
  have he : (1-w)*dfun cc xx = 2*xx := by
    unfold dfun
    linear_combination xx*ha-hb
  have hd : dfun cc xx≠0 := by
    intro h
    rw [h,mul_zero] at he
    exact (mul_ne_zero (by norm_num : (2:K)≠0) hx) he.symm
  obtain ⟨hW,hZ⟩ := recover_coordinates cc z w hc hv0 hroot hd
  change movingW cc xx = w at hW
  change movingZ cc xx = z at hZ
  have hW' : cc*(xx^2+1)=w*dfun cc xx := (div_eq_iff hd).mp hW
  have hZ' : cc*(1-xx^2)=z*(2*dfun cc xx) :=
    (div_eq_iff (mul_ne_zero (by norm_num : (2:K)≠0) hd)).mp hZ
  have hk : kfun cc xx≠0 := by
    have hkk : cc*kfun cc xx=(w+cc^2*(1-w))*dfun cc xx := by
      dsimp [kfun]
      linear_combination hW'-cc^2*he
    intro hk0
    simp only [hk0,mul_zero] at hkk
    exact mul_ne_zero hp hd hkk.symm
  have ht : 1-xx^2≠0 := by
    intro h
    rw [h,mul_zero] at hZ'
    exact (mul_ne_zero hz (mul_ne_zero (by norm_num : (2:K)≠0) hd)) hZ'.symm
  have hv' : 2*xx - tfun cc xx ≠ 0 := by
    have e : 2*xx-tfun cc xx = (1-w-2*z)*dfun cc xx := by
      dsimp [tfun]; linear_combination -he-hZ'
    exact e ▸ mul_ne_zero hv hd
  have hh : hfun cc xx≠0 := mul_ne_zero (mul_ne_zero ht hv') hk
  have hg' : gfun cc xx = (radical*dfun cc xx)^2 := by
    rw [mul_pow, hr, ← hW, ← hZ]
    unfold movingW movingZ
    field_simp [hd]
    dsimp only [dfun,tfun,gfun]
    ring
  have hg : gfun cc xx≠0 := hg' ▸ pow_ne_zero 2 (mul_ne_zero hrn hd)
  exact original_moving_residue D cc z w radical hDc hDz hc hv0 hroot hr hd hk hh hg hu hz hw hv hp
theorem elementary_annihilated (D : Derivation ℚ K K) (s z a b : K) (hDs : D s=0) (hDz : D z=1)
    (hz : z≠0) (hd : s-1-1≠0) (hu : 1+(s-1)^2≠0)
    (ha : operatorApply D s z a=0) (hb : operatorApply D s z b=0) :
    operatorApply D s z (rationalTrace s z+(a+b)/2) = 0 := by
  have ht := rationalTrace_annihilated D s z hDs hDz hz hd hu
  have dhalf (v : K) : D (v/2) = D v/2 := by
    have hd2 : D (2:K)=0 := D.map_natCast 2
    rw [D.leibniz_div_const v 2 hd2, smul_eq_mul, div_eq_mul_inv, mul_comm]
  simp only [operatorApply, map_add, dhalf] at *
  linear_combination ht + (1/2:K)*ha + (1/2:K)*hb
end Elizalde.ElementaryQ
end

section
noncomputable section
namespace Elizalde.PhysicalPoles
open PowerSeries Elizalde.Elementary Elizalde.ElementaryQ
abbrev DirectionField := RatFunc ℚ
def direction : DirectionField := RatFunc.X - RatFunc.X⁻¹
def eigenvalue : DirectionField := RatFunc.X + RatFunc.X⁻¹
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
theorem direction_transcendental : Transcendental ℚ direction := by
  apply RatFunc.transcendental_of_ne_C
  rintro ⟨a, ha⟩
  apply (RatFunc.transcendental_X (K := ℚ))
  refine ⟨Polynomial.X^2-Polynomial.C a*Polynomial.X-1, ?_, ?_⟩
  · intro he
    have hh := congrArg (fun p : Polynomial ℚ => p.coeff 2) he
    norm_num [Polynomial.coeff_sub, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      Polynomial.coeff_X, Polynomial.coeff_one] at hh
  · change RatFunc.X - RatFunc.X⁻¹ = RatFunc.C a at ha
    have hn : (RatFunc.X : DirectionField) ≠ 0 := RatFunc.X_ne_zero
    simp only [map_sub,map_mul,map_one,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
    rw [RatFunc.algebraMap_eq_C, ← ha]
    field_simp
    ring
def directionMap : Polynomial ℚ →+* DirectionField := (Polynomial.aeval direction).toRingHom
theorem directionMap_injective : Function.Injective directionMap :=
  transcendental_iff_injective.mp direction_transcendental
theorem direction_nonzero : direction ≠ 0 := by
  intro hz
  apply (Polynomial.X_ne_zero : (Polynomial.X : Polynomial ℚ)≠0)
  apply directionMap_injective
  change Polynomial.aeval direction Polynomial.X = Polynomial.aeval direction 0
  simpa using hz
theorem eigenvalue_squared : eigenvalue^2=direction^2+4 := by
  have hn : (RatFunc.X : DirectionField) ≠ 0 := RatFunc.X_ne_zero
  unfold eigenvalue direction
  field_simp
  ring
theorem eigenvalue_nonzero : eigenvalue≠0 := by
  intro he
  have hh := eigenvalue_squared
  rw [he,zero_pow (by decide),eq_comm] at hh
  apply direction_transcendental
  refine ⟨Polynomial.X^2+4, ?_, ?_⟩
  · intro h
    have e := congrArg (fun p : Polynomial ℚ => p.coeff 0) h
    norm_num [Polynomial.coeff_X_pow] at e
  · simpa only [map_add,map_pow,map_ofNat,Polynomial.aeval_X] using hh
variable {K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra ℚ L]
def residue (φ : PowerSeries K →+* L) (q y : K) : L :=
  KernelConic.residueFactor (φ (weight q)) (φ X) (φ (root q y)) * φ (beta q y)
theorem residue_annihilated (φ : PowerSeries K →+* L) (hinj : Function.Injective φ)
    (D : Derivation ℚ L L) (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4)
    (hDc : D (φ (weight q))=0) (hDt : D (φ X)=1) :
    operatorApply D (φ (weight q)+1) (φ X) (residue φ q y)=0 := by
  obtain ⟨hc, hv0, hB, hu, hz, hw, hv, hp⟩ := regularity q y hq hy hy2
  have neq (v : PowerSeries K) (hv : v≠0) : φ v≠0 := fun h => hv (hinj (h.trans (map_zero φ).symm))
  apply moving_residue D _ _ _ _ hDc hDt (neq _ hc)
  · simpa only [map_sub,map_one] using neq _ hv0
  · have he := congrArg φ (root_equation q y hy hy2)
    simpa only [KernelConic.pole,map_zero,map_sub,map_pow,map_mul,map_one,map_ofNat] using he
  · simpa only [map_sub,map_one,map_ofNat,map_mul,map_pow] using congrArg φ (beta_sq q y)
  · exact neq _ hB
  · simpa only [map_add,map_one,map_pow] using neq _ hu
  · exact neq _ hz
  · simpa only [map_sub,map_mul,map_ofNat] using neq _ hw
  · simpa only [map_sub,map_one,map_mul,map_ofNat] using neq _ hv
  · simpa only [map_add,map_mul,map_sub,map_one,map_pow] using neq _ hp
def elementaryPart (φ : PowerSeries K →+* L) (q y : K) : L :=
  rationalTrace (φ (weight q)+1) (φ X) + (residue φ q y+residue φ q (-y))/2
theorem physical_elementary_annihilated (φ : PowerSeries K →+* L) (hinj : Function.Injective φ)
    (D : Derivation ℚ L L) (q y : K) (hq : q≠0) (hy : y≠0) (hy2 : y^2=q^2+4)
    (hDc : D (φ (weight q))=0) (hDt : D (φ X)=1) :
    operatorApply D (φ (weight q)+1) (φ X) (elementaryPart φ q y)=0 := by
  have neq (v : PowerSeries K) (hv : v≠0) : φ v≠0 := fun h => hv (hinj (h.trans (map_zero φ).symm))
  have hc0 : constantCoeff (weight q)=0 := by simp [weight]
  have hconst (v : PowerSeries K) (h : constantCoeff v≠0) : v≠0 := fun e => h (by simp [e])
  apply elementary_annihilated D _ _ _ _ (by simp [hDc]) hDt (neq _ X_ne_zero)
  · simpa only [add_sub_cancel_right,map_sub,map_one] using neq _ (hconst (weight q-1) (by simp [hc0]))
  · have hun : φ (1+(weight q)^2) ≠ 0 := neq _ (hconst (1+(weight q)^2) (by simp [hc0]))
    rw [map_add, map_one, map_pow] at hun
    simpa only [add_sub_cancel_right] using hun
  · exact residue_annihilated φ hinj D q y hq hy hy2 hDc hDt
  · exact residue_annihilated φ hinj D q (-y) hq (neg_ne_zero.mpr hy) (by simpa using hy2) hDc hDt
end Elizalde.PhysicalPoles
end
end

section
noncomputable section
namespace Elizalde.IntegralCharacters
open Elizalde.RawBranchBridge Elizalde.RawCharacters Elizalde.RawLocal Elizalde.RawReflection
open Elizalde.CharacterReflection Elizalde.PhysicalPeriod Elizalde.PhysicalPoles
open Elizalde.FormalBranch Elizalde.MovingPole Elizalde.FormalContour Elizalde.ContourDerivation
open Elizalde.CommonKernel OMA.S_arxiv_2002_12874 HahnSeries PowerSeries
open scoped LaurentSeries
variable {K : Type*} [Field K]
local instance (k : Type*) [Field k] [CharZero k] : CharZero (LaurentSeries k) := laurentCharZero k
abbrev eK : PowerSeries K →+* LaurentSeries K := ofPowerSeries ℤ K
theorem lift_z : scalarField (eK (X : PowerSeries K))=zF := by
  rw [scalarField_regular, PowerSeries.map_X]
  rfl
theorem lift_c (x : K) : scalarField (eK (weight x))=cF x := by
  rw [scalarField_regular]
  rfl
theorem integral_even (x : K) :
    integrateLaurent (evenValue (cF x) (2*zF) wF) =
      eK (integrate (evenScaled x))/(1+(eK (weight x))^2) := by
  have he := even_chart outer x
  change outer (evenScaled x) = _ at he
  have hh : outer (scalar (htime : PowerSeries K)) = 2*zF := by simp [htime,scalar,zF,map_ofNat]
  rw [hh] at he
  change outer (evenScaled x) = affine (cF x) (2*zF) wF/p (cF x) (2*zF) wF +
    affine (cF x) (2*zF) (1-wF)/p (cF x) (2*zF) (1-wF) at he
  unfold evenValue
  rw [← he]
  have hc : scalarField (1+(eK (weight x))^2) = 1+(cF x)^2 := by rw [map_add,map_one,map_pow,lift_c]
  rw [← hc, div_eq_inv_mul, ← map_inv₀, integrateLaurent_scalar_mul, div_eq_inv_mul]
  rw [integrateLaurent_regular]
theorem integral_odd (x : K) :
    integrateLaurent (oddValue (cF x) (2*zF) wF bF) = eK (integrate (oddScaled x)) := by
  have he := odd_chart outer x
  have hh : outer (scalar (htime : PowerSeries K)) = 2*zF := by simp [htime,scalar,zF,map_ofNat]
  rw [hh] at he
  change outer (oddScaled x) = oddValue (cF x) (2*zF) wF bF at he
  rw [← he]
  exact integrateLaurent_regular _
variable [CharZero K]
theorem physical_decomposition (x y : K) (hx : x≠0) (hy : y≠0) (hy2 : y^2=x^2+4) :
    eK (imark x * integrate (Elizalde.PhysicalPeriod.kernel x 1 0)) =
      Elizalde.Elementary.rationalTrace (eK (weight x)+1) (eK X) +
        (physicalQ x y + physicalQ x (-y))/2 +
        integrateLaurent (mixedValue (cF x) (2*zF) wF aF bF / (4*zF)) := by
  let f := eK (imark x*integrate (Elizalde.PhysicalPeriod.kernel x 1 0))
  let S := scalar (imark x)*(Elizalde.PhysicalPeriod.kernel x 1 0-Elizalde.PhysicalPeriod.kernel x 0 1)
  have hi : integrateLaurent (outer S) = 2*f := by
    change integrateLaurent (S : LaurentSeries (LaurentSeries K)) = _
    rw [integrateLaurent_regular]
    have he : integrate S = 2*(imark x*integrate (Elizalde.PhysicalPeriod.kernel x 1 0)) := by
      change integrate (PowerSeries.map HahnSeries.C (imark x)*_) = _
      rw [integrate_scalar_mul, integrate_sub, physical_skew x 0 1]
      ring
    rw [he,PowerSeries.coe_mul]
    change (ofPowerSeries ℤ K) 2 * _ = _
    rw [map_ofNat]
  let m := mixedValue (cF x) (2*zF) wF aF bF
  have hzm : scalarField (2*eK (X : PowerSeries K)) = 2*zF := by rw [map_mul,map_ofNat,lift_z]
  have hzm' : scalarField (4*eK (X : PowerSeries K)) = 4*zF := by rw [map_mul,map_ofNat,lift_z]
  have h4 : 4*eK (X : PowerSeries K)≠0 := by
    apply mul_ne_zero (by norm_num)
    intro he
    exact X_ne_zero (HahnSeries.ofPowerSeries_injective (he.trans (map_zero eK).symm))
  have hcmp := kernel_components x
  have ht := congrArg (integrateLaurent (K := K)) hcmp
  have scaleH (v : TField K) : integrateLaurent ((2*zF)*v) = (2*eK X) * integrateLaurent v := by
    rw [← hzm,integrateLaurent_scalar_mul]
  simp only [scaleH,integrateLaurent_add] at ht
  change (2*eK X)*integrateLaurent (outer S)=_ at ht
  simp only [hi,integral_even x,integral_odd x,odd_reflected_integral x] at ht
  have hEL := elementary_character_sum x y hx hy hy2
  dsimp only at hEL
  have hmix : integrateLaurent (m/(4*zF)) = (4*eK X)⁻¹ * integrateLaurent m := by
    rw [← hzm', div_eq_inv_mul, ← map_inv₀,integrateLaurent_scalar_mul]
  change f = _ + _ + integrateLaurent (m/(4*zF))
  rw [hmix]
  apply mul_left_cancel₀ h4
  rw [mul_add, ← mul_assoc, mul_inv_cancel₀ h4, one_mul]
  change _ = _ + integrateLaurent (mixedValue (cF x) (2*zF) wF aF bF)
  linear_combination ht + hEL
end Elizalde.IntegralCharacters
end
end

section
namespace Elizalde.PackedHermite
structure Ops (α : Type) where
  lit : Int → α
  add : α → α → α
  mul : α → α → α
abbrev Poly (α : Type) := List α
def plus (add : α → α → α) : Poly α → Poly α → Poly α
  | [], b => b
  | a, [] => a
  | a::as, b::bs => add a b :: plus add as bs
def times (zero : α) (add mul : α → α → α) : Poly α → Poly α → Poly α
  | [], _ => []
  | a::as, bs => plus add (bs.map (mul a)) (zero :: times zero add mul as bs)
def pc (o : Ops α) : Ops (Poly α) where
  lit k := [o.lit k]
  add := plus o.add
  mul := times (o.lit 0) o.add o.mul
def jc (o : Ops α) : Ops (Poly α) where
  lit k := [o.lit k]
  add := plus o.add
  mul a b := (times (o.lit 0) o.add o.mul a b).take 6
def deriv (scale : Nat → α → α) (a : Poly α) : Poly α :=
  a.tail.zipIdx.map (fun (v,i) => scale (i+1) v)
def atZero (o : Ops α) (p : Poly α) : α := p.headD (o.lit 0)
def coef (o : Ops α) (p : Poly α) (i : Nat) : α := p[i]?.getD (o.lit 0)
def horner (o : Ops α) (f : β → α) (v : α) : List β → α
  | [] => o.lit 0
  | a::as => o.add (f a) (o.mul v (horner o f v as))
abbrev Input := List (List (List Int))
structure Start (α : Type) where
  r : Poly (Poly α)
  v : Poly (Poly α)
  z : Poly (Poly α)
  p : Poly (Poly α)
def initial (o : Ops α) (s z : α) : Start α := Id.run do
  let j := jc (pc o)
  let Z : Poly (Poly α) := [[z],[o.lit 1]]
  let U : Poly (Poly α) := [[o.lit 0,o.lit 1]]
  let scale := fun k v => j.mul (j.lit k) v
  let square := fun v => j.mul v v
  let t := o.mul (o.add s (o.lit (-1))) (o.add s (o.lit (-1)))
  let a : Poly (Poly α) := [[o.add (o.lit 1) (o.mul (o.lit (-1)) t)]]
  let b : Poly (Poly α) := [[o.mul (o.lit 2) t]]
  let e := j.add (scale (-4) (square Z)) [[o.mul (o.lit (-1)) t]]
  let R := j.add (j.add (j.mul (square U) (square a))
    (j.mul U (j.add (j.add (j.mul a b) (scale (-2) (j.mul e a))) (square b))))
    (j.mul e (j.add (j.add a b) e))
  let lin := j.add (j.lit 1) (scale (-4) U)
  let V := j.mul lin (j.add (square (j.add U (scale 4 (square Z)))) (scale (-4) (square Z)))
  let P := j.mul (j.mul (j.add (j.lit 1) (scale (-2) Z)) lin)
    (j.add (j.add U (scale 2 Z)) (scale 4 (square Z)))
  return ⟨R,V,Z,P⟩
structure Rows (α : Type) where
  h : Poly α
  a : Poly α
  g : Poly α
  lead : α
abbrev Jet (α : Type) := Poly (Poly α)
def jscale (o : Ops α) (k : Int) (v : Jet α) := v.map (List.map (o.mul (o.lit k)))
def jderiv (o : Ops α) := deriv (fun n => List.map (o.mul (o.lit n)))
def advance (o : Ops α) (s z : α) (q rv rg vg : Jet α)
    (state : Poly α × Jet α) (item : List (List Int) × Nat) : Poly α × Jet α :=
  let p := pc o
  let j := jc p
  let (h,w) := state
  let (block,i) := item
  let op := horner o (horner o o.lit s) z block
  let next := p.add (p.mul h (atZero p q)) ((atZero p w).map (o.mul op))
  if i < 5 then
    let drift := j.add (jscale o (2*(i+1)) (j.add rv rg)) (jscale o (2*i+1) vg)
    (next, (j.add (j.mul q (jderiv o w)) (jscale o (-1) (j.mul drift w))).take (5-i))
  else (next,w)
def build (o : Ops α) (s z : α) (input : Input) : Rows α := Id.run do
  let p := pc o
  let j := jc p
  let base := initial o s z
  let du := deriv (fun n => o.mul (o.lit n))
  let rv := j.mul base.r base.v
  let q := jscale o 2 (j.mul base.z rv)
  let rg := j.mul base.z (j.mul (jderiv o base.r) base.v)
  let vg := j.mul base.z (j.mul base.r (jderiv o base.v))
  let h := (input.zipIdx.foldl (advance o s z q rv rg vg) ([],base.p)).1
  let r0 := atZero p base.r
  let v0 := atZero p base.v
  let rv0 := atZero p rv
  let g := p.add ((p.mul (du r0) v0).map (o.mul (o.lit (-10))))
                 ((p.mul r0 (du v0)).map (o.mul (o.lit (-9))))
  return ⟨h, rv0.map (o.mul (o.lit 2)), g, coef o rv0 5⟩
def clear (o : Ops α) (a g : Poly α) (lead : α) (h : Poly α) (k : Nat) : Poly α :=
  let v := o.mul (o.lit ((2*k : Nat) - (47 : Int))) lead
  let top := coef o h (k+4)
  (List.range (k+4)).map fun j =>
    let c := o.mul (coef o h j) v
    if j+1<k then c else
      let b := o.mul (o.lit k) (coef o a (j+1-k))
      let d := if j<k then b else o.add b (coef o g (j-k))
      o.add c (o.mul (o.lit (-1)) (o.mul top d))
def run (o : Ops α) (s z : α) (input : Input) : Poly α :=
  let r := build o s z input
  (List.range 24).reverse.foldl (clear o r.a r.g r.lead) r.h
def clearFull (o : Ops α) (a g : Poly α) (lead : α) (h : Poly α) (k : Nat) : Poly α :=
  let pivot := o.mul (o.lit ((2*k : Nat) - (47 : Int))) lead
  let top := o.mul (o.lit (-1)) (coef o h (k+4))
  let mon := List.replicate k (o.lit 0) ++ g
  let derivMon := List.replicate (k-1) (o.lit 0) ++ a.map (o.mul (o.lit k))
  let col := plus o.add derivMon mon
  plus o.add (h.map (o.mul pivot)) (col.map (o.mul top))
def runFull (o : Ops α) (s z : α) (input : Input) : Poly α :=
  let r := build o s z input
  (List.range 24).reverse.foldl (clearFull o r.a r.g r.lead) r.h
def signed : Ops Int := ⟨id,(· + ·),(· * ·)⟩
def major : Ops Nat := ⟨Int.natAbs,(· + ·),(· * ·)⟩
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedHermite
open Polynomial
noncomputable section
variable {K : Type} [Field K]
def scalar : Ops K := ⟨Int.cast,(· + ·),(· * ·)⟩
def polynomial : List K → K[X]
  | [] => 0
  | x::xs => C x + X*polynomial xs
theorem polynomial_plus (u v : List K) :
    polynomial (plus (· + ·) u v) = polynomial u + polynomial v := by
  induction u generalizing v with
  | nil => simp [polynomial,plus]
  | cons x xs ih => cases v <;> simp [polynomial,plus,ih] <;> ring
theorem polynomial_scale (a : K) (u : List K) :
    polynomial (u.map (a*·)) = C a * polynomial u := by
  induction u <;> simp_all [polynomial] <;> ring
theorem polynomial_times (u v : List K) :
    polynomial (times 0 (· + ·) (· * ·) u v) = polynomial u * polynomial v := by
  induction u with
  | nil => simp [polynomial,times]
  | cons x xs ih => simp [times,polynomial_plus,polynomial_scale,polynomial,ih]; ring
theorem polynomial_coeff (xs : List K) (i : Nat) :
    (polynomial xs).coeff i = xs[i]?.getD 0 := by
  induction xs generalizing i with
  | nil => simp [polynomial]
  | cons x xs ih => cases i <;> simp [polynomial,ih]
theorem polynomial_take_coeff (xs : List K) {i n : Nat} (hi : i < n) :
    (polynomial (xs.take n)).coeff i = (polynomial xs).coeff i := by
  simp [polynomial_coeff,List.getElem?_take,hi]
theorem polynomial_deriv (xs : List K) :
    polynomial (deriv (fun n v => (n:K)*v) xs) = derivative (polynomial xs) := by
  ext i
  simp only [Polynomial.coeff_derivative,polynomial_coeff,deriv,List.getElem?_map,
    List.getElem?_zipIdx,List.getElem?_tail,Nat.zero_add]
  cases he : xs[i+1]? <;> simp [mul_comm]
theorem polynomial_shift (n : Nat) (u : List K) :
    polynomial (List.replicate n 0 ++ u) = X^n * polynomial u := by
  induction n <;> simp_all [List.replicate_succ,polynomial,pow_succ] <;> ring
def hermiteLinear (a g : K[X]) : K[X] →ₗ[K] K[X] where
  toFun b := a * derivative b + g*b
  map_add' x y := by simp [mul_add]; ring
  map_smul' c x := by simp [mul_smul_comm,smul_add]
def pivot (lead : K) (k : Nat) : K := (((2*k:Nat) - (47:Int)):Int) * lead
theorem polynomial_clear (a g : Poly K) (lead : K) (h : Poly K) (k : Nat) :
    polynomial (clearFull scalar a g lead h k) =
      pivot lead k • polynomial h -
      coef scalar h (k+4) • hermiteLinear (polynomial a) (polynomial g) (X^k) := by
  simp only [clearFull,scalar,polynomial_plus,polynomial_scale,polynomial_shift,
    hermiteLinear,LinearMap.coe_mk,AddHom.coe_mk,derivative_X_pow,pivot,
    Polynomial.smul_eq_C_mul,Int.cast_neg,Int.cast_one,Int.cast_natCast,neg_one_mul,
    Int.cast_zero,Polynomial.C_neg]
  ring
theorem from_clear (a g : Poly K) (lead : K) (h : Poly K) (k : Nat)
    (hp : pivot lead k ≠ 0)
    (hc : polynomial (clearFull scalar a g lead h k) ∈
      LinearMap.range (hermiteLinear (polynomial a) (polynomial g))) :
    polynomial h ∈ LinearMap.range (hermiteLinear (polynomial a) (polynomial g)) := by
  let T := hermiteLinear (polynomial a) (polynomial g)
  have hm : T (X^k) ∈ LinearMap.range T := LinearMap.mem_range_self T _
  have hr := (LinearMap.range T).add_mem hc
    ((LinearMap.range T).smul_mem (coef scalar h (k+4)) hm)
  rw [polynomial_clear] at hr
  change pivot lead k • polynomial h - _ + _ ∈ _ at hr
  rw [sub_add_cancel] at hr
  have hx := (LinearMap.range T).smul_mem (pivot lead k)⁻¹ hr
  simpa [smul_smul,inv_mul_cancel₀ hp] using hx
theorem from_all (a g : Poly K) (lead : K) (steps : List Nat) (row : Poly K)
    (hp : ∀ k ∈ steps, pivot lead k ≠ 0)
    (hc : polynomial (steps.foldl (clearFull scalar a g lead) row) ∈
      LinearMap.range (hermiteLinear (polynomial a) (polynomial g))) :
    polynomial row ∈ LinearMap.range (hermiteLinear (polynomial a) (polynomial g)) := by
  induction steps generalizing row with
  | nil => exact hc
  | cons i is ih =>
    apply from_clear _ _ _ _ _ (hp i (by simp))
    exact ih _ (fun k hk => hp k (by simp [hk])) hc
theorem polynomial_zero_of_entries (xs : List K) (h : ∀ x ∈ xs, x=0) :
    polynomial xs=0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp [polynomial,hx,ht]
private theorem rows_primitive [CharZero K] (r : Rows K) (hl : r.lead ≠ 0)
    (h : ∀ v ∈ (List.range 24).reverse.foldl (clearFull scalar r.a r.g r.lead) r.h,v=0) :
    ∃ b : K[X], polynomial r.a * derivative b + polynomial r.g*b = polynomial r.h := by
  have hp : ∀ k ∈ (List.range 24).reverse, pivot r.lead k ≠ 0 := by
    intro k hk
    have hk' : k < 24 := List.mem_range.mp (List.mem_reverse.mp hk)
    have hn : ((2*k:Nat) - (47:Int)) ≠ 0 := by omega
    exact mul_ne_zero (Int.cast_ne_zero.mpr hn) hl
  have hc : polynomial ((List.range 24).reverse.foldl (clearFull scalar r.a r.g r.lead) r.h) ∈
      LinearMap.range (hermiteLinear (polynomial r.a) (polynomial r.g)) := by
    rw [polynomial_zero_of_entries _ h]
    exact Submodule.zero_mem _
  obtain ⟨b,hb⟩ := from_all r.a r.g r.lead _ r.h hp hc
  exact ⟨b,hb⟩
theorem polynomial_primitive [CharZero K] (s z : K) (input : Input)
    (hl : (build scalar s z input).lead ≠ 0) (h : ∀ v ∈ runFull scalar s z input, v=0) :
    ∃ b : K[X], polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g*b = polynomial (build scalar s z input).h :=
  rows_primitive (build scalar s z input) hl h
end
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedHermite
structure Respects (o : Ops α) (p : Ops β) (f : α → β) : Prop where
  lit : ∀ k, f (o.lit k) = p.lit k
  add : ∀ x y, f (o.add x y) = p.add (f x) (f y)
  mul : ∀ x y, f (o.mul x y) = p.mul (f x) (f y)
namespace Respects
variable {o : Ops α} {p : Ops β} {f : α → β}
theorem map_plus (h : Respects o p f) (a b : Poly α) :
    (plus o.add a b).map f = plus p.add (a.map f) (b.map f) := by
  induction a generalizing b with
  | nil => rfl
  | cons x xs ih =>
    cases b with
    | nil => rfl
    | cons y ys => simp [plus, h.add, ih]
theorem map_scale (h : Respects o p f) (x : α) (xs : List α) :
    (xs.map (o.mul x)).map f = (xs.map f).map (p.mul (f x)) := by
  simp [List.map_map, Function.comp_def, h.mul]
theorem map_times (h : Respects o p f) (a b : Poly α) :
    (times (o.lit 0) o.add o.mul a b).map f =
      times (p.lit 0) p.add p.mul (a.map f) (b.map f) := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [times, List.map_cons, h.map_plus, h.map_scale, h.lit, ih]
theorem pc (h : Respects o p f) : Respects (PackedHermite.pc o) (PackedHermite.pc p) (List.map f) :=
  ⟨by simp [PackedHermite.pc,h.lit], h.map_plus, h.map_times⟩
theorem jc (h : Respects o p f) : Respects (PackedHermite.jc o) (PackedHermite.jc p) (List.map f) :=
  ⟨by simp [PackedHermite.jc,h.lit], h.map_plus,
   by intro a b; simp only [PackedHermite.jc,List.map_take,h.map_times]⟩
theorem zeroCoeff (h : Respects o p f) (xs : List α) :
    f (atZero o xs) = atZero p (xs.map f) := by
  cases xs <;> simp [atZero,h.lit]
theorem coeff (h : Respects o p f) (xs : List α) (i : Nat) :
    f (coef o xs i) = coef p (xs.map f) i := by
  simp only [coef,List.getElem?_map]
  cases xs[i]? <;> simp [h.lit]
theorem map_horner (h : Respects o p f) (g : γ → α) (v : α) (xs : List γ) :
    f (horner o g v xs) = horner p (fun x => f (g x)) (f v) xs := by
  induction xs <;> simp_all [horner,h.lit,h.add,h.mul]
theorem map_deriv {scale : Nat → α → α} {scale' : Nat → β → β}
    (hs : ∀ i a, f (scale i a) = scale' i (f a)) (xs : List α) :
    (deriv scale xs).map f = deriv scale' (xs.map f) := by
  unfold deriv
  rw [← List.map_tail,← List.map_zipIdx]
  simp [List.map_map,Function.comp_def,Prod.map,hs]
abbrev mapJ (f : α → β) := List.map (List.map f)
theorem jscale (h : Respects o p f) (k : Int) (x : Jet α) :
    mapJ f (PackedHermite.jscale o k x) = PackedHermite.jscale p k (mapJ f x) := by
  simp [mapJ,PackedHermite.jscale,List.map_map,Function.comp_def,h.mul,h.lit]
theorem jderiv (h : Respects o p f) (xs : Jet α) :
    mapJ f (PackedHermite.jderiv o xs) = PackedHermite.jderiv p (mapJ f xs) := by
  apply map_deriv
  intro i a
  rw [h.map_scale,h.lit]
theorem advance (h : Respects o p f) (s z : α) (q rv rg vg : Jet α)
    (state : Poly α × Jet α) (item : List (List Int) × Nat) :
    Prod.map (List.map f) (mapJ f) (PackedHermite.advance o s z q rv rg vg state item) =
      PackedHermite.advance p (f s) (f z) (mapJ f q) (mapJ f rv) (mapJ f rg) (mapJ f vg)
        (Prod.map (List.map f) (mapJ f) state) item := by
  rcases state with ⟨a,b⟩
  rcases item with ⟨c,i⟩
  by_cases hi : i < 5 <;> simp only [PackedHermite.advance,hi,if_true,if_false,
    Prod.map, mapJ, h.pc.add, h.pc.mul, h.pc.zeroCoeff,
    h.map_scale, h.map_horner, h.lit, h.pc.jc.add, h.pc.jc.mul, h.jderiv,
    h.jscale, List.map_take]
theorem through_fold (φ : α → β) (g : α → γ → α) (g' : β → γ → β)
    (h : ∀ a i, φ (g a i) = g' (φ a) i) (xs : List γ) (a : α) :
    φ (xs.foldl g a) = xs.foldl g' (φ a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons, ih,h]
theorem initial (h : Respects o p f) (s z : α) :
    let x := PackedHermite.initial o s z
    let y := PackedHermite.initial p (f s) (f z)
    mapJ f x.r = y.r ∧ mapJ f x.v = y.v ∧ mapJ f x.z = y.z ∧ mapJ f x.p = y.p := by
  simp only [PackedHermite.initial,Id.run, pure,Bind.bind, id, h.pc.jc.add, h.pc.jc.mul,
    h.pc.jc.lit, mapJ,List.map_cons,List.map_nil,h.lit,h.add,h.mul,true_and]
theorem advance_all (h : Respects o p f) (s z : α) (q rv rg vg : Jet α)
    (w : Jet α) (input : Input) :
    List.map f (input.zipIdx.foldl (PackedHermite.advance o s z q rv rg vg) ([],w)).1 =
      (input.zipIdx.foldl (PackedHermite.advance p (f s) (f z) (mapJ f q) (mapJ f rv)
        (mapJ f rg) (mapJ f vg)) ([],mapJ f w)).1 := by
  exact congrArg Prod.fst (through_fold _ _ _ (h.advance s z q rv rg vg) input.zipIdx ([],w))
theorem build (h : Respects o p f) (s z : α) (input : Input) :
    let a := PackedHermite.build o s z input
    let b := PackedHermite.build p (f s) (f z) input
    a.h.map f = b.h ∧ a.a.map f = b.a ∧ a.g.map f = b.g ∧ f a.lead = b.lead := by
  obtain ⟨hr,hv,hz,hp⟩ := h.initial s z
  have hd (xs : Poly α) : (deriv (fun n => o.mul (o.lit n)) xs).map f =
      deriv (fun n => p.mul (p.lit n)) (xs.map f) := by
    apply map_deriv
    intro n a
    rw [h.mul,h.lit]
  simp only [PackedHermite.build, Id.run, pure, h.advance_all, h.pc.jc.mul,h.pc.add,h.pc.mul,
    h.jscale,h.jderiv,h.pc.zeroCoeff,h.coeff,h.map_scale,hd,h.lit,hr,hv,hz,hp,true_and]
theorem clear (h : Respects o p f) (a g : Poly α) (lead : α) (row : Poly α) (k : Nat) :
    (PackedHermite.clear o a g lead row k).map f =
      PackedHermite.clear p (a.map f) (g.map f) (f lead) (row.map f) k := by
  unfold PackedHermite.clear
  simp only [List.map_map,Function.comp_def]
  apply congrArg (fun t => (List.range (k+4)).map t)
  funext j
  by_cases hh : j+1<k <;> by_cases hj : j<k <;>
    simp only [hh,hj,if_true,if_false,h.add,h.mul,h.lit,h.coeff]
theorem run (h : Respects o p f) (s z : α) (input : Input) :
    (PackedHermite.run o s z input).map f = PackedHermite.run p (f s) (f z) input := by
  obtain ⟨hh,ha,hg,hl⟩ := h.build s z input
  simp only [PackedHermite.run, through_fold _ _ _ (h.clear _ _ _),hh,ha,hg,hl]
theorem clearFull (h : Respects o p f) (a g : Poly α) (lead : α) (row : Poly α) (k : Nat) :
    (PackedHermite.clearFull o a g lead row k).map f =
      PackedHermite.clearFull p (a.map f) (g.map f) (f lead) (row.map f) k := by
  simp only [PackedHermite.clearFull,h.map_plus,h.map_scale,List.map_append,List.map_replicate,
    h.mul,h.lit,h.coeff]
theorem runFull (h : Respects o p f) (s z : α) (input : Input) :
    (PackedHermite.runFull o s z input).map f = PackedHermite.runFull p (f s) (f z) input := by
  obtain ⟨hh,ha,hg,hl⟩ := h.build s z input
  simp only [PackedHermite.runFull, through_fold _ _ _ (h.clearFull _ _ _),hh,ha,hg,hl]
end Respects
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedHermite
open Polynomial
noncomputable section
variable {K : Type} [Field K]
def curveR (u s z : K) : K :=
  let t := (s-1)^2
  let a := 1-t
  let b := 2*t
  let e := -4*z^2-t
  a^2*u^2+(a*b-2*a*e+b^2)*u+e*(a+b+e)
def curveV (u z : K) : K := (1-4*u)*((u+4*z^2)^2-4*z^2)
def rowR (s z : K) : K[X] := polynomial (atZero (pc scalar) (initial scalar s z).r)
def rowV (s z : K) : K[X] := polynomial (atZero (pc scalar) (initial scalar s z).v)
def evalRow (u : K) (row : Poly K) : K := (polynomial row).eval u
theorem evalRow_respects (u : K) : Respects (pc scalar) scalar (evalRow u) := by
  constructor
  · intro k; simp [evalRow,pc,scalar,polynomial]
  · intro x y; simp [evalRow,pc,scalar,polynomial_plus]
  · intro x y; simp [evalRow,pc,scalar,polynomial_times]
private theorem first_respects (o : Ops α) (hz : o.add (o.lit 0) (o.lit 0) = o.lit 0)
    (h0 : ∀ x, o.add x (o.lit 0) = x) (h0' : ∀ x, o.add (o.lit 0) x = x)
    (hm : ∀ x, o.mul x (o.lit 0) = o.lit 0)
    (hm' : ∀ x, o.mul (o.lit 0) x = o.lit 0) :
    Respects (jc o) o (atZero o) := by
  constructor
  · intro i; rfl
  · intro x y; cases x <;> cases y <;> simp [jc,plus,atZero,hz,h0,h0']
  · intro x y; cases x <;> cases y <;> simp [jc,times,plus,atZero,hm,hm',h0,h0']
def initialValue (u : K) (j : Jet K) := evalRow u (atZero (pc scalar) j)
theorem initialValue_respects (u : K) :
    Respects (jc (pc scalar)) scalar (initialValue u) := by
  let ev := evalRow u
  have h := evalRow_respects u
  have h0 : Respects (jc (scalar : Ops K)) scalar (atZero scalar) :=
    first_respects (scalar : Ops K) (by simp [scalar]) (by simp [scalar]) (by simp [scalar])
      (by simp [scalar]) (by simp [scalar])
  have hfirst (x : Jet K) : initialValue u x = atZero scalar (x.map ev) :=
    h.zeroCoeff x
  exact ⟨fun k => (hfirst _).trans ((congrArg _ (h.jc.lit k)).trans (h0.lit k)),
    fun x y => by rw [hfirst,h.jc.add,h0.add,← hfirst,← hfirst],
    fun x y => by rw [hfirst,h.jc.mul,h0.mul,← hfirst,← hfirst]⟩
private theorem atomic (u : K) (x : K) : initialValue u [[x]] = x := by
  simp [initialValue,evalRow,atZero,polynomial]
private theorem atomicU (u : K) : initialValue u [[0,1]] = u := by
  simp [initialValue,evalRow,atZero,polynomial]
private theorem atomicZ (u z : K) : initialValue u [[z],[1]] = z := by
  simp [initialValue,evalRow,atZero,polynomial]
theorem eval_rowR (u s z : K) : (rowR s z).eval u = curveR u s z := by
  change initialValue u (initial scalar s z).r = _
  have h := initialValue_respects u
  simp only [initial,Id.run,pure,h.lit,h.mul,h.add,atomic,atomicU,atomicZ]
  simp only [scalar,atomic,atomicU,atomicZ,curveR,
    Int.cast_one,Int.cast_neg,Int.cast_ofNat]
  simp [initialValue,evalRow,atZero,polynomial]
  ring
theorem eval_rowV (u s z : K) : (rowV s z).eval u = curveV u z := by
  change initialValue u (initial scalar s z).v = _
  have h := initialValue_respects u
  simp only [initial,Id.run,pure,h.lit,h.mul,h.add,atomic,atomicU,atomicZ]
  simp only [scalar,atomic,atomicU,atomicZ,curveV,
    Int.cast_one,Int.cast_neg,Int.cast_ofNat]
  simp [initialValue,evalRow,atZero,polynomial]
  ring
theorem evalRow_scale (u c : K) (xs : List K) :
    evalRow u (xs.map (c*·)) = c*evalRow u xs := by
  simp [evalRow,polynomial_scale]
theorem evalRow_deriv (u : K) (xs : List K) :
    evalRow u (deriv (fun n v => (n:K)*v) xs) = (derivative (polynomial xs)).eval u := by
  rw [evalRow,polynomial_deriv]
theorem hermite_rows (u s z : K) (input : Input) :
    let rows := build scalar s z input
    evalRow u rows.a = 2*curveR u s z*curveV u z ∧
    evalRow u rows.g = -(10*(derivative (rowR s z)).eval u*curveV u z +
        9*curveR u s z*(derivative (rowV s z)).eval u) := by
  have hrv (a : Jet K) : evalRow u (atZero (pc scalar) a) = initialValue u a := rfl
  have hr : initialValue u (initial scalar s z).r = curveR u s z := eval_rowR u s z
  have hv : initialValue u (initial scalar s z).v = curveV u z := eval_rowV u s z
  have ev := evalRow_respects u
  have scale (k : Int) (x : List K) :
      evalRow u (x.map (scalar.mul (scalar.lit k))) = (k:K)*evalRow u x := evalRow_scale u _ _
  have diff (x : List K) : evalRow u (deriv (fun n => scalar.mul (scalar.lit n)) x) =
      (derivative (polynomial x)).eval u := by simpa [scalar] using evalRow_deriv u x
  simp only [build,Id.run,pure,ev.add,ev.mul,scale,diff,hrv,(initialValue_respects u).mul,
    hr,hv]
  simp only [rowR,rowV,scalar,Int.cast_ofNat,Int.cast_neg]
  constructor <;> ring
end
end Elizalde.PackedHermite
end

section
noncomputable section
namespace Elizalde.MixedCharacter
open Elizalde.RawCharacters
variable {K : Type*} [Field K]
def discr (u z : K) := (1-4*u)*((u+4*z^2)^2-4*z^2)
def poles (u c z : K) :=
  let a := 1-c^2
  let b := 2*c^2
  let e := -c^2-4*z^2
  a^2*u^2 + (a*b-2*a*e+b^2)*u + e*(a+b+e)
theorem poles_product (w c z : K) : poles (w*(1-w)) c z =
    p c (2*z) w * p c (2*z) (1-w) := by
  unfold poles p
  ring
theorem discriminant_pullback (w z a b : K)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2) :
    discr (w*(1-w)) z = ((1-2*w)*a*b)^2 := by
  rw [mul_pow, mul_pow, ha, hb]
  unfold discr
  ring
theorem mixed_pullback (c z w a b : K)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0) :
    let u := w*(1-w)
    let y := (1-2*w)*a*b
    mixedValue c (2*z) w a b = -z*c*(c+1)*(1-2*w) *
      ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*poles u c z*y)) := by
  dsimp only
  rw [poles_product]
  unfold mixedValue mixedNum
  have he : (a*b)^2 = ((w-2*z)*(1-w-2*z))*((w+2*z)*(1-w+2*z)) := by
    rw [mul_pow, ha,hb]; ring
  have hprod : (a*b)/((w-2*z)*(1-w-2*z)) = ((w+2*z)*(1-w+2*z))/(a*b) := by
    apply (div_eq_div_iff (mul_ne_zero hw hv) (mul_ne_zero hA hB)).2
    linear_combination he
  rw [show 1-4*(w*(1-w)) = (1-2*w)^2 by ring,
    show w*(1-w)+2*z+4*z^2=(w+2*z)*(1-w+2*z) by ring]
  let n := -c*(1-2*z)*(c+1)*(1-2*w)^2
  calc
    _ = n*((a*b)/((w-2*z)*(1-w-2*z)))/(p c (2*z) w*p c (2*z) (1-w)) := by
      dsimp only [n]
      field_simp [hw,hv,hp,hq]
      ring
    _ = _ := by
      rw [hprod]
      dsimp only [n]
      field_simp [hz,hd,hA,hB,hp,hq]
end Elizalde.MixedCharacter
end
end

section
noncomputable section
namespace Elizalde.CompactPullback
open Elizalde.RawCharacters Elizalde.MixedCharacter Elizalde.PackedHermite Elizalde.Elementary
variable {K : Type} [Field K]
theorem curve_poles (u c z : K) : curveR u (c+1) z = poles u c z := by
  simp only [curveR, poles,add_sub_cancel_right]
  ring
private theorem const_scale (D : Derivation ℤ K K) (s z a x : K) (ha : D a=0) :
    operatorApply D s z (a*x)=a*operatorApply D s z x := by
  have hx (v : K) : D (a*v)=a*D v := by simp [D.leibniz,ha]
  simp only [operatorApply,hx]
  ring
variable [CharZero K]
theorem mixed_of_exact (c z w a b : K) (D W : Derivation ℤ K K)
    (dc : D c=0) (dw : D w=0) (wc : W c=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0)
    (he : let u := w*(1-w)
          let y := (1-2*w)*a*b
          ∃ G, W u * operatorApply D (c+1) z
            ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u (c+1) z*y)) = W G) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G := by
  let u := w*(1-w)
  let y := (1-2*w)*a*b
  let J := 1-2*w
  let Ω := (1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*poles u c z*y)
  let m := -c*(c+1)/4
  have d2 : D (2:K)=0 := D.map_natCast 2
  have d4 : D (4:K)=0 := D.map_natCast 4
  have w4 : W (4:K)=0 := W.map_natCast 4
  have dJ : D J=0 := by simp [J,D.leibniz,dw,d2]
  have wU : W u=J := by simp [u,J,W.leibniz,ww]; ring
  obtain ⟨g,hg⟩ := he
  rw [curve_poles] at hg
  change W u * operatorApply D (c+1) z Ω=W g at hg
  rw [wU] at hg
  have dm : D m=0 := by simp [m,D.leibniz_div,D.leibniz,dc,d4]
  have wm : W m=0 := by simp [m,W.leibniz_div,W.leibniz,wc,w4]
  have hmix : mixedValue c (2*z) w a b/(4*z)=m*(J*Ω) := by
    have hval := mixed_pullback c z w a b ha hb hz hd hA hB hw hv hp hq
    change mixedValue c (2*z) w a b= -z*c*(c+1)*J*Ω at hval
    rw [hval]
    dsimp only [m]
    field_simp
  refine ⟨m*g,?_⟩
  rw [hmix,const_scale _ _ _ _ _ dm,const_scale _ _ _ _ _ dJ,hg]
  simp [W.leibniz,wm]
end Elizalde.CompactPullback
end
end

section
namespace Elizalde.PackedHermite
open Elizalde.ElementaryPacking
def expression : Ops Expr := ⟨.lit,.add,.mul⟩
def inRing (K : Type) [CommRing K] : Ops K := ⟨Int.cast,(· + ·),(· * ·)⟩
theorem massRespects (b d : Nat) : Respects expression major (Expr.mass b d) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem evalRespects {K : Type} [CommRing K] (s z : K) :
    Respects expression (inRing K) (Expr.eval s z) :=
  ⟨fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
theorem intRespects (b d : Int) : Respects expression signed (Expr.eval b d) := by
  refine ⟨?_,fun _ _ => rfl, fun _ _ => rfl⟩
  intro a
  exact Int.cast_id
theorem universal_remainder (input : Input) (b d : Nat)
    (hb : (runFull major 1 1 input).all (· < b) = true)
    (hd : (runFull major b 1 input).all (· < d) = true)
    (he : (runFull signed b d input).all (· == 0) = true) {K : Type} [CommRing K] (s z : K) :
    ∀ v ∈ runFull (inRing K) s z input, v = 0 := by
  let expressions := runFull expression Expr.c Expr.x input
  have hm (u v : Nat) : expressions.map (Expr.mass u v) = runFull major u v input :=
    (massRespects u v).runFull Expr.c Expr.x input
  have hs : expressions.map (Expr.eval (b:Int) (d:Int)) = runFull signed b d input :=
    (intRespects b d).runFull Expr.c Expr.x input
  have hk : expressions.map (Expr.eval s z) = runFull (inRing K) s z input :=
    (evalRespects s z).runFull Expr.c Expr.x input
  intro v hv
  rw [← hk] at hv
  obtain ⟨e,hem,rfl⟩ := List.mem_map.mp hv
  apply expr_zero e b d
  · exact of_decide_eq_true (List.all_eq_true.mp hb _ ((hm 1 1) ▸ List.mem_map_of_mem hem))
  · exact of_decide_eq_true (List.all_eq_true.mp hd _ ((hm b 1) ▸ List.mem_map_of_mem hem))
  · have hei := List.mem_map_of_mem (f:=Expr.eval (b:Int) (d:Int)) hem
    rw [hs] at hei
    exact eq_of_beq (List.all_eq_true.mp he _ hei)
private def leadingExpression : Expr :=
  let t : Expr := .mul (.sub .c (.lit 1)) (.sub .c (.lit 1))
  let a : Expr := .sub (.lit 1) t
  .add (build expression .c .x []).lead (.mul (.lit 4) (.mul a a))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leadingChecks :
    leadingExpression.mass 1 1 < 2^12 ∧ leadingExpression.mass (2^12) 1 < 2^80 ∧
    leadingExpression.eval (2^12 : Int) (2^80 : Int) = 0 := by decide +kernel
theorem leading_formula {K : Type} [CommRing K] (s z : K) (input : Input) :
    (build (inRing K) s z input).lead = -4*(1-(s-1)^2)^2 := by
  have he := expr_zero leadingExpression (2^12) (2^80)
    leadingChecks.1 leadingChecks.2.1 leadingChecks.2.2 s z
  have hl := ((evalRespects s z).build Expr.c Expr.x []).2.2.2
  change Expr.eval s z (build expression .c .x []).lead = (build (inRing K) s z []).lead at hl
  simp only [leadingExpression,Expr.eval,Int.cast_one,Int.cast_ofNat] at he
  rw [hl] at he
  change (build (inRing K) s z []).lead = _
  linear_combination he
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedHermite
open Elizalde.EllipticData Polynomial
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def markBase : Nat := Nat.shiftLeft 1 511
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private def timeBase : Nat := Nat.shiftLeft 1 68832
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem candidate_bounds :
    (runFull major 1 1 operator).all (· < markBase) = true ∧
    (runFull major markBase 1 operator).all (· < timeBase) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem candidate_zero :
    (runFull signed (markBase:Int) (timeBase:Int) operator).all (· == 0) = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem operator_remainder_zero {K : Type} [CommRing K] (s z : K) :
    ∀ v ∈ runFull (inRing K) s z operator, v = 0 :=
  universal_remainder operator markBase timeBase candidate_bounds.1 candidate_bounds.2
    candidate_zero s z
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem operator_polynomial_primitive {K : Type} [Field K] [CharZero K] (s z : K)
    (hs : 1-(s-1)^2 ≠ 0) :
    ∃ b : K[X], polynomial (build scalar s z operator).a * derivative b +
      polynomial (build scalar s z operator).g * b = polynomial (build scalar s z operator).h := by
  apply polynomial_primitive s z operator _ (operator_remainder_zero s z)
  change (build (inRing K) s z operator).lead ≠ 0
  rw [leading_formula]
  exact mul_ne_zero (by norm_num) (pow_ne_zero 2 hs)
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedHermite
open Polynomial
noncomputable section
variable {K L : Type} [Field K] [Field L]
def constants (W : Derivation ℤ K K) : Subfield K where
  carrier := {x | W x = 0}
  zero_mem' := W.map_zero
  one_mem' := W.map_one_eq_zero
  add_mem' := by intro a b ha hb; simp only [Set.mem_ofPred_eq] at *; rw [map_add,ha,hb,add_zero]
  neg_mem' := by intro a ha; simp only [Set.mem_ofPred_eq] at *; rw [map_neg,ha,neg_zero]
  mul_mem' := by
    intro a b ha hb
    simp only [Set.mem_ofPred_eq] at *
    rw [W.leibniz,ha,hb,smul_zero,smul_zero,add_zero]
  inv_mem' := by
    intro a ha
    simp only [Set.mem_ofPred_eq] at *
    rw [W.leibniz_inv,ha,smul_zero]
theorem const_deriv (W : Derivation ℤ K K) (c : constants W) : W (c:K)=0 := c.property
theorem deriv_eval_constants (W : Derivation ℤ K K) (u : K)
    (p : Polynomial (constants W)) :
    W (p.eval₂ (constants W).subtype u) = W u * (derivative p).eval₂ (constants W).subtype u := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add,map_add,hp,hq,mul_add]
  | monomial n a =>
    simp only [eval₂_monomial,derivative_monomial,W.leibniz,W.leibniz_pow,
      smul_eq_mul,nsmul_eq_mul,map_mul,map_natCast]
    rw [show W ((constants W).subtype a)=0 from a.property]
    ring
theorem ring_respects (φ : K →+* L) : Respects scalar scalar φ :=
  ⟨fun n => map_intCast φ n,φ.map_add,φ.map_mul⟩
theorem polynomial_map (φ : K →+* L) (x : List K) :
    polynomial (x.map φ) = (polynomial x).map φ := by
  induction x <;> simp_all [polynomial]
theorem fold_eval_map (φ : K →+* L) (u : L) (x : List K) :
    (polynomial x).eval₂ φ u = evalRow u (x.map φ) := by
  simp [evalRow,polynomial_map,Polynomial.eval_map]
theorem curve_map (φ : K →+* L) (s z : K) :
    (rowR s z).map φ = rowR (φ s) (φ z) ∧ (rowV s z).map φ = rowV (φ s) (φ z) := by
  have ht := ring_respects φ
  obtain ⟨hr,hv,_,_⟩ := ht.initial s z
  simp only [rowR,rowV,← polynomial_map,ht.pc.zeroCoeff,hr,hv,true_and]
theorem curve_relative (W : Derivation ℤ K K) (u : K) (wu : W u=1) (s z : constants W) :
    W (curveR u (s:K) (z:K)) = (derivative (rowR (s:K) (z:K))).eval u ∧
    W (curveV u (z:K)) = (derivative (rowV (s:K) (z:K))).eval u := by
  let φ := (constants W).subtype
  obtain ⟨hr,hv⟩ := curve_map φ s z
  have h (p : Polynomial (constants W)) :
      W ((p.map φ).eval u) = (derivative (p.map φ)).eval u := by
    rw [Polynomial.derivative_map,Polynomial.eval_map,Polynomial.eval_map,
      deriv_eval_constants,wu,one_mul]
  exact ⟨by simpa only [hr,eval_rowR,φ,Subfield.subtype_apply] using h (rowR s z),
    by simpa only [hv,eval_rowV,φ,Subfield.subtype_apply] using h (rowV s z)⟩
theorem eval_hom_rows (φ : K →+* L) (s z : K) (u : L) (input : Input) :
    let a := build scalar s z input
    let b := build scalar (φ s) (φ z) input
    (polynomial a.h).eval₂ φ u = evalRow u b.h ∧
    (polynomial a.a).eval₂ φ u = evalRow u b.a ∧
    (polynomial a.g).eval₂ φ u = evalRow u b.g := by
  obtain ⟨hh,ha,hg,_⟩ := (ring_respects φ).build s z input
  exact ⟨(fold_eval_map φ u _).trans (congrArg (evalRow u) hh),
    (fold_eval_map φ u _).trans (congrArg (evalRow u) ha),
    (fold_eval_map φ u _).trans (congrArg (evalRow u) hg)⟩
theorem relative_image (W : Derivation ℤ K K) (u : K) (wu : W u=1)
    (s z : constants W) (input : Input)
    (cert : ∃ b : Polynomial (constants W), polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g * b = polynomial (build scalar s z input).h) :
    let rows := build scalar (s:K) (z:K) input
    ∃ b : K, evalRow u rows.a * W b + evalRow u rows.g*b = evalRow u rows.h := by
  obtain ⟨p,hp⟩ := cert
  let φ := (constants W).subtype
  obtain ⟨hh,ha,hg⟩ := eval_hom_rows φ s z u input
  refine ⟨p.eval₂ φ u,?_⟩
  have he := congrArg (Polynomial.eval₂RingHom φ u) hp
  simp only [map_add,map_mul,Polynomial.coe_eval₂RingHom,hh,ha,hg] at he
  rw [deriv_eval_constants,wu,one_mul]
  exact he
theorem relative_primitive (W : Derivation ℤ K K) (u : K) (wu : W u=1)
    (s z : constants W) (input : Input)
    (cert : ∃ b : Polynomial (constants W), polynomial (build scalar s z input).a * derivative b +
      polynomial (build scalar s z input).g * b = polynomial (build scalar s z input).h) :
    ∃ b : K, evalRow u (build scalar (s:K) (z:K) input).h =
      2*curveR u (s:K) (z:K)*curveV u (z:K)*W b -
        (10*W (curveR u (s:K) (z:K))*curveV u (z:K) +
         9*curveR u (s:K) (z:K)*W (curveV u (z:K)))*b := by
  obtain ⟨b,hb⟩ := relative_image W u wu s z input cert
  obtain ⟨ha,hg⟩ := hermite_rows u (s:K) (z:K) input
  obtain ⟨hr,hv⟩ := curve_relative W u wu s z
  rw [ha,hg,← hr,← hv] at hb
  exact ⟨b,by linear_combination -hb⟩
end
end Elizalde.PackedHermite
end

section
namespace Elizalde.PackedJets
open Polynomial
open scoped Differential
noncomputable section
variable {K : Type*} [CommRing K] [Differential K]
def defect : Derivation ℤ K[X] K[X] :=
  Differential.mapCoeffs - Polynomial.derivative'.restrictScalars ℤ
def Correct (n : Nat) (p : K[X]) : Prop := X^n ∣ defect p
theorem defect_coeff (p : K[X]) (i : Nat) :
    (defect p).coeff i = (p.coeff i)′ - p.coeff (i+1) * (i+1) := by
  change (Differential.mapCoeffs p - derivative p).coeff i = _
  simp only [coeff_sub,Differential.coeff_mapCoeffs,coeff_derivative]
theorem correct_iff (p : K[X]) (n : Nat) :
    Correct n p ↔ ∀ i < n, (p.coeff i)′ = p.coeff (i+1) * (i+1) := by
  simp only [Correct,X_pow_dvd_iff,defect_coeff,sub_eq_zero]
theorem Correct.weaken {p : K[X]} {m n : Nat} (hp : Correct n p) (h : m ≤ n) :
    Correct m p := by
  exact (correct_iff _ _).2 fun i hi => (correct_iff _ _).1 hp i (by omega)
theorem Correct.add {p q : K[X]} {n : Nat} (hp : Correct n p) (hq : Correct n q) :
    Correct n (p+q) := by
  unfold Correct at *
  rw [map_add]
  exact dvd_add hp hq
theorem Correct.mul {p q : K[X]} {n : Nat} (hp : Correct n p) (hq : Correct n q) :
    Correct n (p*q) := by
  unfold Correct at *
  rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul]
  exact dvd_add (dvd_mul_of_dvd_right hq _) (dvd_mul_of_dvd_right hp _)
theorem Correct.congr {p q : K[X]} {n : Nat} (hp : Correct n p)
    (h : ∀ i ≤ n, p.coeff i = q.coeff i) : Correct n q := by
  apply (correct_iff _ _).2
  intro i hi
  rw [← h i (by omega), ← h (i+1) (by omega)]
  exact (correct_iff _ _).1 hp i hi
theorem Correct.differentiate {p : K[X]} {n : Nat} (hp : Correct (n+1) p) :
    Correct n (derivative p) := by
  apply (correct_iff _ _).2
  intro i hi
  rw [coeff_derivative,coeff_derivative,Derivation.leibniz]
  have hv := (correct_iff _ _).1 hp (i+1) (by omega)
  simp only [smul_eq_mul,map_add,Derivation.map_natCast,Derivation.map_one_eq_zero,add_zero,
    zero_add,mul_zero,hv,Nat.cast_add,Nat.cast_one]
  ring
theorem Correct.constant {c : K} (hc : c′ = 0) (n : Nat) : Correct n (C c) := by
  unfold Correct
  change X^n ∣ Differential.mapCoeffs (C c) - derivative (C c)
  simp [hc]
theorem Correct.coordinate {z : K} (hz : z′ = 1) (n : Nat) : Correct n (C z + X) := by
  unfold Correct
  change X^n ∣ Differential.mapCoeffs (C z + X) - derivative (C z + X)
  simp [hz]
theorem Correct.first {p : K[X]} {n : Nat} (hp : Correct n p) (hn : 0 < n) :
    (p.coeff 0)′ = (derivative p).coeff 0 := by
  simpa [coeff_derivative] using (correct_iff _ _).1 hp 0 hn
end
end Elizalde.PackedJets
end

section
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.PackedJets
open scoped Differential
variable {K : Type} [Field K]
def atU (u : K) (xs : Poly K) := (polynomial xs).eval u
def jetAt (u : K) (js : Jet K) : K[X] := polynomial (js.map (atU u))
def headAt (u : K) (js : Jet K) := (jetAt u js).coeff 0
abbrev jOp : Ops (Jet K) := jc (pc (scalar : Ops K))
theorem eval_gates (u : K) : Respects (pc scalar) scalar (atU u) where
  lit k := by simp [atU,pc,scalar,polynomial]
  add a b := by simp [atU,pc,scalar,polynomial_plus]
  mul a b := by simp [atU,pc,scalar,polynomial_times]
theorem atU_scale (u k : K) (xs : Poly K) : atU u (xs.map (k*·)) = k*atU u xs := by
  simp [atU,polynomial_scale]
theorem atU_zero (u : K) (j : Jet K) : atU u (atZero (pc scalar) j) = headAt u j := by
  cases j <;> simp [atU,atZero,pc,scalar,headAt,jetAt,polynomial]
theorem jet_lit (u : K) (k : Int) : jetAt u (jOp.lit k) = C (k : K) := by
  simp [jetAt,atU,jOp,jc,pc,scalar,polynomial]
theorem jet_plus (u : K) (a b : Jet K) :
    jetAt u (jOp.add a b)=jetAt u a+jetAt u b := by
  unfold jetAt
  have h := (eval_gates u).jc.add a b
  change List.map (atU u) (jOp.add a b) = plus (·+·) _ _ at h
  rw [h,polynomial_plus]
theorem jet_mul_coeff (u : K) (a b : Jet K) (i : Nat) (hi : i < 6) :
    (jetAt u (jOp.mul a b)).coeff i=(jetAt u a*jetAt u b).coeff i := by
  unfold jetAt
  have h := (eval_gates u).jc.mul a b
  rw [h]
  simp only [jc,scalar,Int.cast_zero,polynomial_take_coeff _ hi,polynomial_times]
theorem jet_deriv (u : K) (a : Jet K) :
    jetAt u (jderiv scalar a) = derivative (jetAt u a) := by
  unfold jetAt jderiv
  rw [Respects.map_deriv (scale' := fun n (v : K) => (n : K)*v) (by
    intro i v
    simpa only [scalar,Int.cast_natCast] using atU_scale u (i : K) v), polynomial_deriv]
theorem jet_scale (u : K) (k : Int) (a : Jet K) :
    jetAt u (jscale scalar k a) = C (k:K)*jetAt u a := by
  unfold jetAt jscale
  rw [← polynomial_scale]
  congr 1
  simp only [List.map_map, Function.comp_def, scalar,atU_scale]
theorem jet_take (u : K) (a : Jet K) (i m : Nat) (hi : i < m) :
    (jetAt u (a.take m)).coeff i=(jetAt u a).coeff i := by
  rw [jetAt,jetAt,List.map_take,polynomial_take_coeff _ hi]
theorem head_plus (u : K) (a b : Jet K) : headAt u (jOp.add a b)=headAt u a +headAt u b := by
  simp [headAt,jet_plus]
theorem head_mul (u : K) (a b : Jet K) : headAt u (jOp.mul a b)=headAt u a * headAt u b := by
  simp only [headAt,jet_mul_coeff u a b 0 (by decide),mul_coeff_zero]
theorem head_scale (u : K) (k : Int) (a : Jet K) : headAt u (jscale scalar k a)=(k:K)*headAt u a := by
  simp [headAt,jet_scale]
theorem head_take (u : K) (a : Jet K) (m : Nat) (hm : 0 < m) : headAt u (a.take m)=headAt u a :=
  jet_take u a 0 m hm
variable [Differential K]
def Valid (u : K) (n : Nat) (a : Jet K) := Correct n (jetAt u a)
theorem Valid.weaken {u : K} {m n : Nat} {a : Jet K} (h : Valid u n a) (hm : m≤n) :
    Valid u m a := Correct.weaken h hm
theorem Valid.add {u : K} {n : Nat} {a b : Jet K} (ha : Valid u n a) (hb : Valid u n b) :
    Valid u n (jOp.add a b) := by rw [Valid,jet_plus]; exact Correct.add ha hb
theorem Valid.mul {u : K} {n : Nat} {a b : Jet K} (ha : Valid u n a) (hb : Valid u n b)
    (hn : n<6) : Valid u n (jOp.mul a b) := by
  apply (Correct.mul ha hb).congr
  intro i hi
  exact (jet_mul_coeff u a b i (by omega)).symm
theorem Valid.scale {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (k : Int) :
    Valid u n (jscale scalar k a) := by
  rw [Valid,jet_scale]
  exact (Correct.constant (Differential.deriv (R := K) |>.map_intCast k) n).mul ha
theorem Valid.take {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (m : Nat) (hm : n < m) :
    Valid u n (a.take m) := by
  apply Correct.congr ha
  intro i hi
  exact (jet_take u a i m (by omega)).symm
theorem Valid.dz {u : K} {n : Nat} {a : Jet K} (ha : Valid u (n+1) a) :
    Valid u n (jderiv scalar a) := by rw [Valid,jet_deriv]; exact Correct.differentiate ha
theorem Valid.head_dz {u : K} {n : Nat} {a : Jet K} (ha : Valid u n a) (hn : 0<n) :
    headAt u (jderiv scalar a) = (headAt u a)′ := by
  rw [headAt,jet_deriv]
  exact (Correct.first ha hn).symm
end Elizalde.PackedHermite
end
end

section
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.PackedJets
open scoped Differential
variable {K : Type} [Field K] [Differential K]
private theorem valid_const (u v : K) (n : Nat) (hv : v′=0) : Valid u n [[v]] := by
  have hh : jetAt u [[v]]=C v := by simp [jetAt,atU,polynomial]
  rw [Valid,hh]
  exact Correct.constant hv n
private theorem valid_jetLit (u : K) (n : Nat) (k : Int) : Valid u n (jOp.lit k) := by
  rw [Valid,jet_lit]
  exact Correct.constant (Derivation.map_intCast (Differential.deriv : Derivation ℤ K K) k) n
private theorem valid_u (u : K) (hu : u′=0) :
    Valid u 5 [[scalar.lit 0,scalar.lit 1]] := by
  have hh : jetAt u [[scalar.lit 0,scalar.lit 1]]=C u := by simp [jetAt,atU,polynomial,scalar]
  rw [Valid,hh]
  exact Correct.constant hu _
private theorem valid_z (u z : K) (hz : z′=1) :
    Valid u 5 [[z],[scalar.lit 1]] := by
  have hh : jetAt u [[z],[scalar.lit 1]]=C z + X := by simp [jetAt,atU,polynomial,scalar]
  rw [Valid,hh]
  exact Correct.coordinate hz _
theorem initial_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    Valid u 5 b.r ∧ Valid u 5 b.v ∧ Valid u 5 b.z ∧ Valid u 5 b.p := by
  let t := scalar.mul (scalar.add s (scalar.lit (-1))) (scalar.add s (scalar.lit (-1)))
  have da : Valid u 5 [[scalar.add (scalar.lit 1) (scalar.mul (scalar.lit (-1)) t)]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs]
  have db : Valid u 5 [[scalar.mul (scalar.lit 2) t]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs,show (2:K)′=0 from Differential.deriv.map_natCast 2]
  have de : Valid u 5 [[scalar.mul (scalar.lit (-1)) t]] := by
    apply valid_const
    simp [t,scalar,Derivation.leibniz,hs]
  have hU := valid_u u hu
  have hZ := valid_z u z hz
  have hl (k : Int) := valid_jetLit u 5 k
  have hm {a b : Jet K} (ha : Valid u 5 a) (hb : Valid u 5 b) := Valid.mul ha hb (by decide)
  have hp {a b : Jet K} (ha : Valid u 5 a) (hb : Valid u 5 b) := Valid.add ha hb
  have hzz := hm hZ hZ
  have he := hp (hm (hl (-4)) hzz) de
  have hlin := hp (hl 1) (hm (hl (-4)) hU)
  have harg := hp hU (hm (hl 4) hzz)
  have hr := hp (hp (hm (hm hU hU) (hm da da))
    (hm hU (hp (hp (hm da db) (hm (hl (-2)) (hm he da))) (hm db db))))
    (hm he (hp (hp da db) he))
  have hv := hm hlin (hp (hm harg harg) (hm (hl (-4)) hzz))
  have hw := hm (hm (hp (hl 1) (hm (hl (-2)) hZ)) hlin) (hp (hp hU (hm (hl 2) hZ)) (hm (hl 4) hzz))
  exact ⟨hr,hv,hZ,hw⟩
def jetRV (b : Start K) := jOp.mul b.r b.v
def jetQ (b : Start K) := jscale scalar 2 (jOp.mul b.z (jetRV b))
def jetRG (b : Start K) := jOp.mul b.z (jOp.mul (jderiv scalar b.r) b.v)
def jetVG (b : Start K) := jOp.mul b.z (jOp.mul b.r (jderiv scalar b.v))
theorem base_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    Valid u 5 (jetQ b) ∧ Valid u 5 (jetRV b) ∧ Valid u 4 (jetRG b) ∧ Valid u 4 (jetVG b) := by
  obtain ⟨hr,hv,hz',_⟩ := initial_valid u s z hu hs hz
  have hrv := hr.mul hv (by decide)
  have hr' := hr.weaken (by decide : 4≤5)
  have hv' := hv.weaken (by decide : 4≤5)
  have hz'' := hz'.weaken (by decide : 4≤5)
  exact ⟨(hz'.mul hrv (by decide)).scale 2,hrv,
    hz''.mul (hr.dz.mul hv' (by decide)) (by decide),
    hz''.mul (hr'.mul hv.dz (by decide)) (by decide)⟩
theorem base_values (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) :
    let b := initial scalar s z
    let r := headAt u b.r
    let v := headAt u b.v
    headAt u b.z=z ∧ headAt u (jetRV b)=r*v ∧ headAt u (jetQ b)=2*z*r*v ∧
      headAt u (jetRG b)=z*r′*v ∧ headAt u (jetVG b)=z*r*v′ := by
  let b := initial scalar s z
  have hz' : headAt u b.z=z := by
    change headAt u [[z],[scalar.lit 1]]=z
    simp [headAt,jetAt,atU,polynomial]
  obtain ⟨hr,hv,_,_⟩ := initial_valid u s z hu hs hz
  dsimp only
  change headAt u b.z=z ∧ _
  refine ⟨hz',?_,?_,?_,?_⟩ <;>
    simp only [jetRV,jetRG,jetVG,jetQ,head_scale,head_mul,hr.head_dz (by decide),
      hv.head_dz (by decide),show headAt u (initial scalar s z).z=z from hz',Int.cast_ofNat] <;> ring
omit [Differential K] in
theorem base_numerator (u s z : K) :
    headAt u (initial scalar s z).p=(1-2*z)*(1-4*u)*(u+2*z+4*z^2) := by
  dsimp only [initial,Id.run, pure,Bind.bind,id]
  simp only [head_mul,head_plus]
  simp [headAt,jetAt,atU,polynomial,scalar,jc,pc]
  ring
end Elizalde.PackedHermite
end
end

section
namespace Elizalde.EllipticHermite
variable {A K : Type*} [CommRing A] [Field K] [CharZero K] [Algebra A K]
theorem primitive_derivative (W : Derivation A K K) (b z r v y : K)
    (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (hw : W z = 0) (curve : y^2=v) :
    W (b / (z^6*r^5*v^4*y)) =
      (2*r*v*W b-(10*W r*v+9*r*W v)*b) / (2*z^6*r^6*v^5*y) := by
  subst v
  simp only [W.leibniz_div, W.leibniz, W.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    hw, mul_zero, add_zero]
  field_simp
  ring
theorem denominator_step (D : Derivation A K K) (n : Nat) (z r y : K) (hz : D z = 1) :
    (2*z*r*y^2) * D (z^(n+1)*r^(n+1)*(y^2)^n*y) =
      (2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2)) *
      (z^(n+1)*r^(n+1)*(y^2)^n*y) := by
  cases n with
  | zero =>
    simp [D.leibniz_pow, D.leibniz, smul_eq_mul, hz]
    ring
  | succ n =>
    simp only [D.leibniz, D.leibniz_pow, smul_eq_mul, nsmul_eq_mul, hz,
      Nat.add_sub_cancel, Nat.succ_sub_one, Nat.cast_add, Nat.cast_one, Nat.cast_succ,
      pow_succ, pow_zero, mul_one, one_mul]
    cases n <;> simp [pow_succ] <;> ring
omit [CharZero K] in
private theorem quotient_step (D : Derivation A K K) (a e g p : K)
    (ha : a ≠ 0) (he : e ≠ 0) (h : a*D e = g*e) :
    D (p/e) = (a*D p-g*p)/(a*e) := by
  have hd : D e = g*e/a := (eq_div_iff ha).2 (by simpa [mul_comm] using h)
  rw [D.leibniz_div, hd]
  simp only [smul_eq_mul]
  field_simp
theorem numerator_step (D : Derivation A K K) (n : Nat) (b z r y : K)
    (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (dz : D z = 1) :
    D (b / (z^(n+1)*r^(n+1)*(y^2)^n*y)) =
    (2*z*r*y^2*D b -
      (2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2))*b) /
    (2*z*r*y^2*(z^(n+1)*r^(n+1)*(y^2)^n*y)) :=
  quotient_step D _ _ _ _ (by simp [hz,hr,hy]) (by simp [hz,hr,hy])
    (denominator_step D n z r y dz)
def base (z r y : K) := z*r*y
def factor (z r y : K) := 2*z*r*y^2
def drift (D : Derivation A K K) (n : Nat) (z r y : K) :=
  2*(n+1:K)*r*y^2+2*(n+1:K)*z*D r*y^2+(2*n+1:K)*z*r*D (y^2)
omit [CharZero K] in
private theorem expanded_denominator (n : Nat) (z r y : K) :
    factor z r y ^ n * base z r y = (2:K)^n*(z^(n+1)*r^(n+1)*(y^2)^n*y) := by
  simp only [factor, base, mul_pow, pow_succ]
  ring
theorem derivatives_of_recurrence (D : Derivation A K K) {N : Nat}
    (p : Nat → K) (z r y : K) (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0) (dz : D z = 1)
    (hn : ∀ n < N, p (n+1) = factor z r y * D (p n) - drift D n z r y * p n)
    (n : Nat) (bound : n ≤ N) :
    D^[n] (p 0 / base z r y) = p n / (factor z r y ^ n * base z r y) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le bound), hn n (Nat.lt_of_succ_le bound)]
    have hd := denominator_step D n z r y dz
    have hf : factor z r y ≠ 0 := by simp [factor,hz,hr,hy]
    have he : factor z r y ^ n * base z r y ≠ 0 := by simp [hf,base,hz,hr,hy]
    have ht : D (2:K)=0 := D.map_natCast 2
    have hpow : D ((2:K)^n)=0 := by simp [D.leibniz_pow, ht]
    have hcomp : factor z r y * D (factor z r y ^ n * base z r y) =
        drift D n z r y * (factor z r y ^ n * base z r y) := by
      rw [expanded_denominator, D.leibniz, hpow]
      simp only [smul_eq_mul,mul_zero,add_zero]
      change (2*z*r*y^2)*((2:K)^n*_) = _*(_*_)
      rw [mul_left_comm, hd]
      unfold drift
      ring
    rw [quotient_step D _ _ _ _ hf he hcomp]
    rw [pow_succ]
    ring
theorem exact_of_hermite (D W : Derivation A K K) (p op : Nat → K)
    (z r y b : K) (hz : z ≠ 0) (hr : r ≠ 0) (hy : y ≠ 0)
    (dz : D z=1) (wz : W z=0)
    (recurrence : ∀ n < 5, p (n+1) = factor z r y * D (p n) - drift D n z r y * p n)
    (hermite : (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i)) =
      32*r*y^2*W b-(160*W r*y^2+144*r*W (y^2))*b) :
    (∑ i ∈ Finset.range 6, op i * D^[i] (p 0/base z r y)) =
      W (b / (z^6*r^5*(y^2)^4*y)) := by
  have hf : factor z r y ≠ 0 := by simp [factor,hz,hr,hy]
  have hb : base z r y ≠ 0 := by simp [base,hz,hr,hy]
  trans (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i)) /
    (factor z r y^5*base z r y)
  · conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl ?_
    intro i hi
    have le : i ≤ 5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    rw [derivatives_of_recurrence D p z r y hz hr hy dz recurrence i le]
    have hp : factor z r y^5 = factor z r y^i * factor z r y^(5-i) := by
      rw [←pow_add, Nat.add_sub_of_le le]
    rw [hp, ← div_eq_mul_inv]
    field_simp
  · rw [hermite, primitive_derivative W b z r (y^2) y hz hr hy wz rfl]
    unfold factor base
    field_simp
    ring
end Elizalde.EllipticHermite
end

section
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial Elizalde.EllipticHermite
open scoped Differential
variable {K : Type} [Field K]
def jetDrift (i : Nat) (rv rg vg : Jet K) := jOp.add
  (jscale scalar (2*(i+1)) (jOp.add rv rg)) (jscale scalar (2*i+1) vg)
def jetStep (i : Nat) (q rv rg vg w : Jet K) :=
  (jOp.add (jOp.mul q (jderiv scalar w))
    (jscale scalar (-1) (jOp.mul (jetDrift i rv rg vg) w))).take (5-i)
def numeratorJet (b : Start K) : Nat → Jet K
  | 0 => b.p
  | i+1 => jetStep i (jetQ b) (jetRV b) (jetRG b) (jetVG b) (numeratorJet b i)
theorem r_head (u s z : K) : headAt u (initial scalar s z).r=curveR u s z := by
  rw [← atU_zero]
  change (rowR s z).eval u=curveR u s z
  exact eval_rowR u s z
theorem v_head (u s z : K) : headAt u (initial scalar s z).v=curveV u z := by
  rw [← atU_zero]
  change (rowV s z).eval u=curveV u z
  exact eval_rowV u s z
variable [Differential K]
theorem valid_step {u : K} {i : Nat} (hi : i<5) {q rv rg vg w : Jet K}
    (hq : Valid u 5 q) (hrv : Valid u 5 rv) (hrg : Valid u 4 rg) (hvg : Valid u 4 vg)
    (hw : Valid u (5-i) w) : Valid u (5-(i+1)) (jetStep i q rv rg vg w) := by
  let n := 5-(i+1)
  have h4 : n≤4 := by dsimp [n]; omega
  have h5 : n≤5 := by omega
  have he : n+1=5-i := by dsimp [n]; omega
  have hnew : Valid u n (jderiv scalar w) := (he.symm ▸ hw).dz
  have hd : Valid u n (jetDrift i rv rg vg) :=
    (((hrv.weaken h5).add (hrg.weaken h4)).scale _).add ((hvg.weaken h4).scale _)
  have hn : n<6 := by omega
  exact (((hq.weaken h5).mul hnew hn).add ((hd.mul (hw.weaken (by omega)) hn).scale _)).take _
    (by omega)
theorem head_step {u : K} {i : Nat} (hi : i<5) (q rv rg vg w : Jet K)
    (hw : Valid u (5-i) w) :
    headAt u (jetStep i q rv rg vg w) = headAt u q*(headAt u w)′-
      (2*((i:K)+1)*(headAt u rv+headAt u rg)+(2*(i:K)+1)*headAt u vg)*headAt u w := by
  rw [jetStep,head_take _ _ _ (by omega)]
  simp only [jetDrift,head_plus,head_mul,head_scale,hw.head_dz (by omega)]
  push_cast
  ring
theorem numerator_valid (u s z : K) (hu : u′=0) (hs : s′=0) (hz : z′=1) (i : Nat) (hi : i≤5) :
    Valid u (5-i) (numeratorJet (initial scalar s z) i) := by
  induction i with
  | zero => exact (initial_valid u s z hu hs hz).2.2.2
  | succ i ih =>
    obtain ⟨hq,hrv,hrg,hvg⟩ := base_valid u s z hu hs hz
    exact valid_step (by omega) hq hrv hrg hvg (ih (by omega))
def numValue (u s z : K) (i : Nat) := headAt u (numeratorJet (initial scalar s z) i)
theorem num_recurrence (u s z y : K) (hu : u′=0) (hs : s′=0) (hz : z′=1)
    (hy : y^2=curveV u z) (i : Nat) (hi : i<5) :
    numValue u s z (i+1) = factor z (curveR u s z) y * (numValue u s z i)′ -
      drift Differential.deriv i z (curveR u s z) y * numValue u s z i := by
  obtain ⟨_,hrv,hq,hrg,hvg⟩ := base_values u s z hu hs hz
  unfold numValue
  rw [numeratorJet, head_step hi _ _ _ _ _ (numerator_valid u s z hu hs hz i (by omega)),
    hq,hrv,hrg,hvg,r_head,v_head]
  unfold Elizalde.EllipticHermite.factor drift
  rw [hy]
  ring
end Elizalde.PackedHermite
end
end

section
noncomputable section
namespace Elizalde.PackedHermite
open Polynomial
variable {K : Type} [Field K]
abbrev Block := List (List Int)
def opValue (s z : K) (b : Block) := horner scalar (horner scalar scalar.lit s) z b
private theorem advance_head (u s z : K) (q rv rg vg : Jet K) (st : Poly K × Jet K) (b : Block) (i : Nat) :
    atU u (advance scalar s z q rv rg vg st (b,i)).1 =
      atU u st.1*headAt u q + opValue s z b*headAt u st.2 := by
  rcases st with ⟨h,w⟩
  have hmap : atU u ((atZero (pc scalar) w).map (scalar.mul (opValue s z b))) =
      opValue s z b*headAt u w := by rw [← atU_zero]; exact atU_scale _ _ _
  by_cases hi : i<5 <;> simp only [advance,hi,if_true,if_false] <;>
    rw [(eval_gates u).add,(eval_gates u).mul] <;>
    change atU u h*atU u (atZero (pc scalar) q)+atU u ((atZero (pc scalar) w).map (scalar.mul (opValue s z b))) = _ <;>
    rw [atU_zero,hmap]
private theorem advance_tail (s z : K) (b : Start K) (st : Poly K × Jet K) (block : Block)
    (i : Nat) (hi : i<5) : (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b) st (block,i)).2 =
      jetStep i (jetQ b) (jetRV b) (jetRG b) (jetVG b) st.2 := by
  rcases st with ⟨h,w⟩
  simp only [advance,hi,if_true]
  rfl
def sixBlocks (f : Nat → Block) := [f 0,f 1,f 2,f 3,f 4,f 5]
private theorem fold_six {A : Type*} (g : A → Block × Nat → A) (f : Nat → Block) (a : A) :
    (sixBlocks f).zipIdx.foldl g a = (List.range 6).foldl (fun st i => g st (f i,i)) a := rfl
private theorem six_sum (H op p : Nat → K) (q : K) (h0 : H 0=0)
    (step : ∀ i≤5, H (i+1)=H i*q+op i*p i) :
    H 6=∑ i ∈ Finset.range 6, op i*p i*q^(5-i) := by
  rw [step 5 (by decide),step 4 (by decide),step 3 (by decide),step 2 (by decide),
    step 1 (by decide),step 0 (by decide),h0]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,Nat.reduceSub]
  ring
private theorem fold_head (u s z : K) (f : Nat → Block) (b : Start K) :
    let q := headAt u (jetQ b)
    atU u ((sixBlocks f).zipIdx.foldl (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)) ([],b.p)).1 =
      ∑ i ∈ Finset.range 6, opValue s z (f i) * headAt u (numeratorJet b i) * q^(5-i) := by
  let adv := advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)
  let q := headAt u (jetQ b)
  let H (n : Nat) := ((List.range n).foldl (fun st i => adv st (f i,i)) ([],b.p))
  have hs (i : Nat) : H (i+1) = adv (H i) (f i,i) := by simp [H,List.range_succ]
  have hw (i : Nat) (hi : i≤5) : (H i).2 = numeratorJet b i := by
    induction i with
    | zero => rfl
    | succ n ih =>
      rw [hs]
      change (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b) _ _).2 = _
      rw [advance_tail _ _ _ _ _ _ (by omega),ih (by omega)]
      rfl
  have hrow (i : Nat) (hi : i≤5) :
      atU u (H (i+1)).1 = atU u (H i).1*q + opValue s z (f i)*headAt u (numeratorJet b i) := by
    rw [hs]
    change atU u (advance scalar s z _ _ _ _ _ _).1 = _
    rw [advance_head,hw _ hi]
  have h0 : atU u (H 0).1 = 0 := by simp [H,atU,polynomial]
  rw [fold_six]
  dsimp only
  change atU u (H 6).1 = ∑ i ∈ Finset.range 6, _ * _ * q^(5-i)
  exact six_sum (fun i => atU u (H i).1) (fun i => opValue s z (f i)) (fun i => headAt u (numeratorJet b i)) q h0 hrow
private theorem build_accumulator (s z : K) (input : Input) :
    let b := initial scalar s z
    (build scalar s z input).h = (input.zipIdx.foldl
      (advance scalar s z (jetQ b) (jetRV b) (jetRG b) (jetVG b)) ([],b.p)).1 := by
  unfold build jetQ jetRV jetRG jetVG
  rfl
theorem build_head (u s z : K) (f : Nat → Block) :
    let b := initial scalar s z
    let q := headAt u (jetQ b)
    atU u (build scalar s z (sixBlocks f)).h =
      ∑ i ∈ Finset.range 6, opValue s z (f i) * numValue u s z i * q^(5-i) := by
  rw [build_accumulator]
  simpa only [numValue] using fold_head u s z f (initial scalar s z)
end Elizalde.PackedHermite
end
end

section
noncomputable section
namespace Elizalde.PackedHermite
open Elizalde.EllipticHermite
variable {K : Type} [Field K] [CharZero K]
private theorem common_denominator (D : Derivation ℤ K K) (p op : Nat → K) (z r y : K)
    (dz : D z=1) (hz : z≠0) (hr : r≠0) (hy : y≠0)
    (recurrence : ∀ n<5, p (n+1)=factor z r y*D (p n)-drift D n z r y*p n) :
    (∑ i ∈ Finset.range 6, op i*D^[i] (p 0/base z r y)) =
      (∑ i ∈ Finset.range 6, op i*p i*factor z r y^(5-i))/(factor z r y^5*base z r y) := by
  have hf : factor z r y≠0 := by simp [factor,hz,hr,hy]
  have hb : base z r y≠0 := by simp [base,hz,hr,hy]
  conv_rhs => rw [div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro i hi
  have le : i≤5 := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [derivatives_of_recurrence D p z r y hz hr hy dz recurrence i le]
  have hp : factor z r y^5=factor z r y^i*factor z r y^(5-i) := by
    rw [←pow_add,Nat.add_sub_of_le le]
  rw [hp,← div_eq_mul_inv]
  field_simp
theorem build_semantics (D : Derivation ℤ K K) (u s z y : K) (f : Nat → Block)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (hz : z≠0) (hr : curveR u s z≠0)
    (hy : y≠0) (hy2 : y^2=curveV u z) :
    (∑ i ∈ Finset.range 6, opValue s z (f i)*
      D^[i] ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u s z*y))) =
      atU u (build scalar s z (sixBlocks f)).h /
        (32*z^6*(curveR u s z)^6*(curveV u z)^5*y) := by
  let _ : Differential K := ⟨D⟩
  let p := numValue u s z
  let r := curveR u s z
  have hrec (i : Nat) (hi : i<5) : p (i+1)=factor z r y*D (p i)-drift D i z r y*p i :=
    num_recurrence u s z y du ds dz hy2 i hi
  have he := common_denominator D p (fun i => opValue s z (f i)) z r y dz hz hr hy hrec
  have h0 : p 0=(1-2*z)*(1-4*u)*(u+2*z+4*z^2) := base_numerator u s z
  rw [h0] at he
  have hj := (base_values u s z du ds dz).2.2.1
  rw [r_head,v_head,←hy2] at hj
  have hq : headAt u (jetQ (initial scalar s z)) = factor z r y := hj
  have hh := build_head u s z f
  dsimp only at hh
  rw [hq] at hh
  change atU u (build scalar s z (sixBlocks f)).h =
    ∑ i ∈ Finset.range 6, opValue s z (f i)*p i*factor z r y^(5-i) at hh
  rw [← hh] at he
  have hden : factor z r y^5 * base z r y = 32*z^6*r^6*(curveV u z)^5*y := by
    rw [←hy2]
    unfold factor base
    ring
  rw [hden] at he
  exact he
end Elizalde.PackedHermite
end
end

section
namespace Elizalde.PackedHermite
open Elizalde.EllipticData Elizalde.EllipticHermite
noncomputable section
variable {K : Type} [Field K]
private def orderBlock : Nat → Block
  | 0 => operator_0 | 1 => operator_1 | 2 => operator_2
  | 3 => operator_3 | 4 => operator_4 | 5 => operator_5 | _ => []
private theorem asHorner {A : Type} (f : A → K) (z : K) (xs : List A) :
    horner scalar f z xs = Elizalde.Elementary.horner f z xs := by
  induction xs <;> simp_all [horner,Elizalde.Elementary.horner,scalar]
private theorem opValue_eq (s z : K) (p : Block) :
    opValue s z p = Elizalde.Elementary.plane s z p := by
  unfold opValue Elizalde.Elementary.plane
  rw [asHorner]
  apply congrArg (fun f => Elizalde.Elementary.horner f z p)
  funext row
  rw [asHorner]
  rfl
private theorem named_operator (D : K → K) (s z x : K) :
    (∑ i ∈ Finset.range 6, opValue s z (orderBlock i)*D^[i] x) =
      Elizalde.Elementary.operatorApply D s z x := by
  simp [Finset.sum_range_succ,opValue_eq,orderBlock,Function.iterate_succ_apply',
    Elizalde.Elementary.operatorApply]
variable [CharZero K]
private theorem relative_form (W : Derivation ℤ K K) (u s z y : K)
    (wu : W u=1) (ws : W s=0) (wz : W z=0) (hz : z≠0) (hy : y≠0)
    (hr : curveR u s z≠0) (hv : curveV u z=y^2) (hs : 1-(s-1)^2≠0) :
    ∃ G : K, evalRow u (build scalar s z operator).h /
      (32*z^6*(curveR u s z)^6*(curveV u z)^5*y) = W G := by
  let ss : constants W := ⟨s,ws⟩
  let zz : constants W := ⟨z,wz⟩
  have hs' : 1-(ss-1)^2≠0 := by
    intro h
    exact hs (by simpa [ss] using congrArg (constants W).subtype h)
  obtain ⟨b,hb⟩ := relative_primitive W u wu ss zz operator
    (operator_polynomial_primitive ss zz hs')
  change evalRow u (build scalar s z operator).h =
    2*curveR u s z*curveV u z*W b -
     (10*W (curveR u s z)*curveV u z + 9*curveR u s z*W (curveV u z))*b at hb
  let r := curveR u s z
  let v := curveV u z
  let g := b/(z^6*r^5*v^4*y)
  have hder : W g = (2*r*v*W b - (10*W r*v+9*r*W v)*b)/(2*z^6*r^6*v^5*y) :=
    primitive_derivative W b z r v y hz hr hy wz hv.symm
  have w16 : W (16:K) = 0 := W.map_natCast 16
  refine ⟨g/16,?_⟩
  rw [W.leibniz_div_const _ _ w16,hder,hb]
  simp only [smul_eq_mul]
  have vne : v≠0 := by change curveV u z≠0; rw [hv]; exact pow_ne_zero _ hy
  dsimp only [r,v] at *
  field_simp
  ring
theorem packed_pulled_back (u s z y : K) (D W : Derivation ℤ K K)
    (du : D u=0) (ds : D s=0) (dz : D z=1) (wu : W u≠0) (ws : W s=0) (wz : W z=0)
    (hz : z≠0) (hy : y≠0) (hr : curveR u s z≠0) (hv : curveV u z=y^2)
    (hs : 1-(s-1)^2≠0) :
    ∃ G : K, W u * Elizalde.Elementary.operatorApply D s z
      ((1-2*z)*(1-4*u)*(u+2*z+4*z^2)/(z*curveR u s z*y)) = W G := by
  let U := (W u)⁻¹ • W
  have unity : U u=1 := by change (W u)⁻¹ * W u=1; exact inv_mul_cancel₀ wu
  have us : U s=0 := by change (W u)⁻¹*W s=0; rw [ws,mul_zero]
  have uz : U z=0 := by change (W u)⁻¹*W z=0; rw [wz,mul_zero]
  obtain ⟨g,hg⟩ := relative_form U u s z y unity us uz hz hy hr hv hs
  have he := build_semantics D u s z y orderBlock du ds dz hz hr hy hv.symm
  rw [named_operator] at he
  have ho : sixBlocks orderBlock = operator := rfl
  rw [ho] at he
  refine ⟨g,?_⟩
  rw [he]
  change W u*(evalRow u (build scalar s z operator).h / _) = W g
  rw [hg]
  change W u*((W u)⁻¹*W g)=W g
  rw [← mul_assoc,mul_inv_cancel₀ wu,one_mul]
end
end Elizalde.PackedHermite
end

section
noncomputable section
namespace Elizalde.EllipticIntegral
open Elizalde.RawCharacters Elizalde.MixedCharacter Elizalde.PackedHermite Elizalde.Elementary
variable {K : Type} [Field K] [CharZero K]
theorem mixed_exact (c z w a b : K) (D W : Derivation ℤ K K)
    (dc : D c=0) (dz : D z=1) (dw : D w=0) (wc : W c=0) (wz : W z=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0)
    (hc : 1-c^2≠0) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G := by
  apply CompactPullback.mixed_of_exact c z w a b D W dc dw wc ww ha hb hz hd hA hB hw hv hp hq
  let u := w*(1-w)
  let y := (1-2*w)*a*b
  have dU : D u=0 := by simp [u,D.leibniz,dw]
  have wU : W u=1-2*w := by simp [u,W.leibniz,ww]; ring
  have hr : curveR u (c+1) z ≠ 0 := by
    rw [CompactPullback.curve_poles,poles_product]; exact mul_ne_zero hp hq
  exact packed_pulled_back u (c+1) z y D W dU (by simp [dc]) dz (wU ▸ hd)
    (by simp [wc]) wz hz (mul_ne_zero (mul_ne_zero hd hA) hB) hr
    (discriminant_pullback w z a b ha hb) (by simpa only [add_sub_cancel_right] using hc)
end Elizalde.EllipticIntegral
end
end

section
noncomputable section
namespace Elizalde.Homogeneous
variable {R : Type*} [CommRing R]
def transformedEuler (g : Series R) := eulerT g - eulerX g
def fallingEuler : ℕ → Series R → Series R
  | 0, g => g
  | r+1, g => transformedEuler (fallingEuler r g) - (r : Series R) * fallingEuler r g
private theorem weighted_derivative_step (r : ℕ) (g : Series R) :
    eulerT (PowerSeries.X^r * g) - (r : Series R) * (PowerSeries.X^r * g) =
      PowerSeries.X^(r+1) * PowerSeries.derivative (Polynomial R) g := by
  apply PowerSeries.ext
  intro k
  have hcast : (r : Series R) = PowerSeries.C (r : Polynomial R) := (map_natCast PowerSeries.C r).symm
  rw [map_sub, coeff_eulerT, hcast, PowerSeries.coeff_C_mul]
  simp only [PowerSeries.coeff_X_pow_mul']
  by_cases h : r < k
  · rw [if_pos h.le, if_pos (by omega : r+1 ≤ k), PowerSeries.coeff_derivative]
    have hk : k-(r+1)+1 = k-r := by omega
    have hq : ((k-(r+1) : ℕ) : Polynomial R) + 1 = (k : Polynomial R) - r := by
      rw [← Nat.cast_one (R := Polynomial R), ← Nat.cast_add, hk, Nat.cast_sub h.le]
    rw [hk, hq]
    ring
  · by_cases he : r=k
    · subst k
      simp
    · simp [show ¬r ≤ k by omega, show ¬r+1 ≤ k by omega]
theorem fallingEuler_substitute (r : ℕ) (f : Series R) :
    fallingEuler r (substitute f) =
      PowerSeries.X^r * substitute ((PowerSeries.derivative (Polynomial R))^[r] f) := by
  induction r with
  | zero => simp [fallingEuler]
  | succ r ih =>
    let g := (PowerSeries.derivative (Polynomial R))^[r] f
    have hm (i : ℕ) (h : Series R) :
        substitute (PowerSeries.X^i * h) = PowerSeries.X^i * substitute h := by
      change substituteHom (PowerSeries.X^i * h) = _
      rw [map_mul, map_pow]
      change substitute PowerSeries.X ^ i * substitute h = _
      rw [substitute_X]
    have hstep := congrArg (substituteHom (R := R)) (weighted_derivative_step r g)
    rw [map_sub, map_mul, map_natCast] at hstep
    change substitute (eulerT (PowerSeries.X^r * g)) - (r : Series R) * substitute (PowerSeries.X^r * g) =
      substitute (PowerSeries.X^(r+1) * PowerSeries.derivative _ g) at hstep
    rw [substitute_euler, hm, hm] at hstep
    simpa only [fallingEuler, ih, transformedEuler, Function.iterate_succ_apply', g] using hstep
theorem ode_of_transformed (m : ℕ) (p : Fin (m+1) → Series R) (f : Series R)
    (h : ∑ i, substitute (p i) * (PowerSeries.X^(m-i.val) *
      fallingEuler i.val (substitute f)) = 0) :
    ∑ i, p i * (PowerSeries.derivative (Polynomial R))^[i.val] f = 0 := by
  have term (i : Fin (m+1)) :
      substitute (p i) * (PowerSeries.X^(m-i.val) * fallingEuler i.val (substitute f)) =
        PowerSeries.X^m * substitute (p i * (PowerSeries.derivative (Polynomial R))^[i.val] f) := by
    rw [fallingEuler_substitute, substitute_mul]
    have hh : (PowerSeries.X : Series R)^(m-i.val) * PowerSeries.X^i.val = PowerSeries.X^m := by
      rw [← pow_add, Nat.sub_add_cancel (by omega : i.val ≤ m)]
    linear_combination substitute (p i) * substitute ((PowerSeries.derivative (Polynomial R))^[i.val] f) * hh
  simp_rw [term] at h
  rw [← Finset.mul_sum] at h
  have hzero := PowerSeries.X_pow_mul_cancel (show PowerSeries.X^m *
      (∑ i, substitute (p i * (PowerSeries.derivative (Polynomial R))^[i.val] f)) =
      PowerSeries.X^m * 0 by simpa using h)
  apply substitute_injective
  change substituteHom _ = substituteHom (0 : Series R)
  rw [map_sum, map_zero]
  exact hzero
end Elizalde.Homogeneous
end
end

section
noncomputable section
namespace Elizalde.PhysicalEuler
open Elizalde.SeriesDerivation Elizalde.PhysicalPoles Elizalde.Homogeneous
open scoped LaurentSeries
variable {K : Type*} [Field K] [CharZero K] [Algebra ℚ K]
set_option maxRecDepth 4000 in
def seriesEuler (E : Derivation ℚ K K) : Derivation ℚ (PowerSeries K) (PowerSeries K) :=
  (PowerSeries.X : PowerSeries K) • ((PowerSeries.derivative K).restrictScalars ℚ) - liftCoeffs E
set_option maxRecDepth 4000 in
theorem seriesEuler_X (E : Derivation ℚ K K) :
    seriesEuler E PowerSeries.X=PowerSeries.X := by simp [seriesEuler,liftCoeffs_X]
set_option maxRecDepth 4000 in
theorem seriesEuler_C (E : Derivation ℚ K K) (a : K) :
    seriesEuler E (PowerSeries.C a) = -PowerSeries.C (E a) := by simp [seriesEuler,liftCoeffs_C]
set_option maxRecDepth 4000 in
theorem seriesEuler_weight (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    seriesEuler E (weight q) = 0 := by
  simp [weight, Derivation.leibniz,seriesEuler_X,seriesEuler_C,h,mul_comm]
set_option maxRecDepth 4000 in
def embedding : PowerSeries K →+* LaurentSeries K := algebraMap _ _
set_option maxRecDepth 4000 in
abbrev FieldDerivation (L : Type*) [Field L] [Algebra ℚ L] := Derivation ℚ L L
set_option maxRecDepth 4000 in
private theorem scaledExtension_apply {A L : Type*} [CommRing A] [IsDomain A] [Algebra ℚ A]
    [Field L] [Algebra ℚ L] [Algebra A L] [IsFractionRing A L]
    (c : L) (D : Derivation ℚ A A) (p : A) :
    (c • extendFraction L D) (algebraMap A L p) = c * algebraMap A L (D p) := by
  rw [Derivation.smul_apply, smul_eq_mul, extendFraction_apply]
set_option maxRecDepth 4000 in
def fixedMark (E : Derivation ℚ K K) : FieldDerivation (LaurentSeries K) :=
  ((embedding (K := K)) PowerSeries.X)⁻¹ • extendFraction (LaurentSeries K) (seriesEuler E)
set_option maxRecDepth 4000 in
theorem time_ne : embedding (PowerSeries.X : PowerSeries K)≠0 := by
  intro h
  exact PowerSeries.X_ne_zero (IsFractionRing.injective _ _ (h.trans (map_zero embedding).symm))
set_option maxRecDepth 4000 in
theorem fixedMark_apply (E : Derivation ℚ K K) (p : PowerSeries K) :
    fixedMark E (embedding p) = (embedding PowerSeries.X)⁻¹ * embedding (seriesEuler E p) := by
  exact scaledExtension_apply _ _ _
set_option maxRecDepth 4000 in
theorem fixedMark_time (E : Derivation ℚ K K) :
    fixedMark E (embedding PowerSeries.X) = 1 := by simp [fixedMark_apply,seriesEuler_X,time_ne]
set_option maxRecDepth 4000 in
theorem fixedMark_weight (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    fixedMark E (embedding (weight q))=0 := by simp [fixedMark_apply,seriesEuler_weight E q h]
set_option maxRecDepth 4000 in
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
set_option maxRecDepth 4000 in
def lambdaDerivative : Derivation ℚ DirectionField DirectionField :=
  extendFraction DirectionField (Polynomial.derivative' (R := ℚ))
set_option maxRecDepth 4000 in
theorem lambdaDerivative_X : lambdaDerivative RatFunc.X=1 := by
  rw [← RatFunc.algebraMap_X]
  change extendFraction DirectionField _ (algebraMap (Polynomial ℚ) DirectionField _) = _
  rw [extendFraction_apply]
  simp [Polynomial.derivative'_apply]
set_option maxRecDepth 4000 in
def directionEuler : Derivation ℚ DirectionField DirectionField :=
  (RatFunc.X*direction/eigenvalue) • lambdaDerivative
set_option maxRecDepth 4000 in
theorem directionEuler_q : directionEuler direction = direction := by
  change (RatFunc.X*direction/eigenvalue)*lambdaDerivative direction=direction
  have hn : (RatFunc.X : DirectionField) ≠0 := RatFunc.X_ne_zero
  rw [div_mul_eq_mul_div, div_eq_iff eigenvalue_nonzero]
  dsimp only [direction,eigenvalue]
  simp only [map_sub, Derivation.leibniz_inv, lambdaDerivative_X, smul_eq_mul, mul_one]
  field_simp
  ring
set_option maxRecDepth 4000 in
theorem directionEuler_eval (p : Polynomial ℚ) :
    directionEuler (directionMap p)= directionMap (Polynomial.X*p.derivative) := by
  change directionEuler (Polynomial.aeval direction p) = Polynomial.aeval direction _
  rw [Derivation.comp_aeval_eq, directionEuler_q, map_mul, Polynomial.aeval_X, smul_eq_mul, mul_comm]
set_option maxRecDepth 4000 in
theorem seriesEuler_map (f : Homogeneous.Series ℚ) :
    seriesEuler directionEuler (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (transformedEuler f) := by
  have hD : PowerSeries.derivative DirectionField (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (PowerSeries.derivative _ f) := by
    ext n
    simp [PowerSeries.coeff_derivative]
  have hE : liftCoeffs directionEuler (PowerSeries.map directionMap f) =
      PowerSeries.map directionMap (eulerX f) := by
    ext n
    simp only [coeff_liftCoeffs, PowerSeries.coeff_map, eulerX, PowerSeries.coeff_mk,
      directionEuler_eval]
  change PowerSeries.X * PowerSeries.derivative DirectionField _ -
    (liftCoeffs directionEuler) (PowerSeries.map directionMap f) = _
  rw [hD,hE]
  simp [transformedEuler, eulerT]
set_option maxRecDepth 4000 in
local instance : Algebra ℚ (LaurentSeries DirectionField) := HahnSeries.powerSeriesAlgebra ℤ DirectionField
set_option maxRecDepth 4000 in
local instance : CharZero (LaurentSeries DirectionField) :=
  charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries DirectionField)).injective
set_option maxRecDepth 4000 in
theorem physical_ode :
    Elizalde.Elementary.operatorApply (fixedMark directionEuler) (embedding (weight direction)+1)
      (embedding PowerSeries.X) (elementaryPart embedding direction eigenvalue)=0 :=
  physical_elementary_annihilated embedding (IsFractionRing.injective _ _)
    (fixedMark directionEuler) direction eigenvalue direction_nonzero eigenvalue_nonzero eigenvalue_squared
    (fixedMark_weight directionEuler direction directionEuler_q) (fixedMark_time directionEuler)
end Elizalde.PhysicalEuler
end
end

section
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.SeriesDerivation Elizalde.PhysicalEuler Elizalde.FormalContour
open HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem coeff_seriesEuler (E : Derivation ℚ K K) (g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (seriesEuler E g) = (n:K) * PowerSeries.coeff n g - E (PowerSeries.coeff n g) := by
  change PowerSeries.coeff n (PowerSeries.X * PowerSeries.derivative K g - liftCoeffs E g) = _
  rw [map_sub,coeff_liftCoeffs]
  cases n with
  | zero => simp
  | succ n => simp [PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_derivative,mul_comm]
def laurentEuler (E : Derivation ℚ K K) := extendFraction (LaurentSeries K) (seriesEuler E)
private theorem laurentEuler_regular (E : Derivation ℚ K K) (g : PowerSeries K) :
    laurentEuler E (g : LaurentSeries K) = (seriesEuler E g : PowerSeries K) :=
  extendFraction_apply _ _ _
private theorem diff_zpow_self {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (x : L) (hx : D x=x) (hne:x≠0) (k : ℤ) :
    D (x^k)=(k:L)*x^k := by
  rw [D.leibniz_zpow,hx,smul_eq_mul,zsmul_eq_mul]
  rw [← zpow_add_one₀ hne]
  simp
private theorem laurentEuler_single (E : Derivation ℚ K K) (k : ℤ) :
    laurentEuler E (single k 1) = (k:LaurentSeries K)*(single k 1) := by
  rw [RatFunc.single_zpow]
  apply diff_zpow_self
  · let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
    rw [← PowerSeries.coe_X,laurentEuler_regular,seriesEuler_X]
  · exact single_ne_zero one_ne_zero
private theorem coeff_euler_regular (E : Derivation ℚ K K) (g : PowerSeries K) (i : ℤ) :
    ((seriesEuler E g : PowerSeries K) : LaurentSeries K).coeff i =
      (i:K)*(g:LaurentSeries K).coeff i-E ((g:LaurentSeries K).coeff i) := by
  cases i with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, LaurentSeries.coeff_coe_powerSeries, LaurentSeries.coeff_coe_powerSeries, coeff_seriesEuler, Int.cast_natCast]
  | negSucc n => simp [PowerSeries.coeff_coe]
omit [Algebra ℚ K] in
private theorem coeff_int_mul (k : ℤ) (g : LaurentSeries K) (i : ℤ) :
    ((k:LaurentSeries K)*g).coeff i=(k:K)*g.coeff i := by
  rw [← map_intCast (HahnSeries.C : K →+* LaurentSeries K) k]
  exact HahnSeries.coeff_single_zero_mul
private theorem diff_product_full {L : Type*} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L) (a b : L) :
    D (a*b)=a*D b+D a*b := by simp [D.leibniz,mul_comm]
theorem coeff_laurentEuler (E : Derivation ℚ K K) (g : LaurentSeries K) (i : ℤ) :
    (laurentEuler E g).coeff i = (i:K)*g.coeff i - E (g.coeff i) := by
  obtain ⟨k,p,rfl⟩ : ∃ (k : ℤ) (p : PowerSeries K), g = single k 1 * (p : LaurentSeries K) :=
    ⟨g.order,g.powerSeriesPart,g.single_order_mul_powerSeriesPart.symm⟩
  rw [diff_product_full,laurentEuler_single,laurentEuler_regular,mul_assoc,coeff_add,coeff_int_mul]
  simp only [coeff_single_mul,one_mul,coeff_euler_regular,Int.cast_sub]
  ring
private theorem scaledExtension {L : Type*} [Field L] [Algebra ℚ L]
    (D : Derivation ℚ L L) (a g : L) : (a • D) g=a * D g := rfl
omit [Algebra ℚ K] in
private theorem time_inv : (embedding (PowerSeries.X : PowerSeries K))⁻¹ = single (-1) 1 := by
  change ((PowerSeries.X : PowerSeries K) : LaurentSeries K)⁻¹ = _
  rw [PowerSeries.coe_X,inv_single,inv_one]
theorem coeff_fixedMark (E : Derivation ℚ K K) (f : LaurentSeries K) (i : ℤ) :
    (fixedMark E f).coeff i =
      ((i+1:ℤ):K)*f.coeff (i+1) - E (f.coeff (i+1)) := by
  change (((embedding PowerSeries.X)⁻¹ • laurentEuler E) f).coeff i = _
  rw [scaledExtension,time_inv,coeff_single_mul,one_mul,sub_neg_eq_add,coeff_laurentEuler]
theorem integrateLaurent_fixedMark (E : Derivation ℚ K K) (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (fixedMark (laurentCoeffs E) F) = fixedMark E (integrateLaurent F) := by
  ext i
  simp only [coeff_integrateLaurent,coeff_fixedMark,map_sub,residue_laurentCoeffs]
  simp only [← zsmul_eq_mul,map_zsmul]
def innerLaurent (K : Type*) [Field K] [Algebra ℚ K] :=
  laurentCoeffs (fixedMark (0 : Derivation ℚ K K))
theorem integrateLaurent_inner_exact (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (innerLaurent K F) = 0 := by
  ext i
  change ((laurentCoeffs _ F).coeff i).coeff (-1) = 0
  rw [coeff_laurentCoeffs,coeff_fixedMark]
  simp
end Elizalde.ContourDerivation
end
end

section
noncomputable section
namespace Elizalde.PhysicalEuler
open Elizalde.PhysicalPoles Elizalde.Homogeneous Elizalde.CommonKernel
open OMA.S_arxiv_2002_12874 Elizalde.Elementary Elizalde.EllipticData
open scoped LaurentSeries
set_option maxRecDepth 4000 in
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
set_option maxRecDepth 4000 in
abbrev FormalField := LaurentSeries DirectionField
set_option maxRecDepth 4000 in
def χ : PowerSeries Weight →+* FormalField :=
  embedding.comp (homogeneousMap directionMap)
set_option maxRecDepth 4000 in
theorem χ_injective : Function.Injective χ :=
  (IsFractionRing.injective (PowerSeries DirectionField) FormalField).comp
    (homogeneousMap_injective directionMap directionMap_injective)
set_option maxRecDepth 4000 in
theorem χ_time : χ PowerSeries.X = embedding PowerSeries.X := by
  change embedding (homogeneousMap directionMap PowerSeries.X) = _
  rw [homogeneousMap_time]
set_option maxRecDepth 4000 in
theorem χ_mark : χ (PowerSeries.C Polynomial.X) = embedding (weight direction)+1 := by
  change embedding (homogeneousMap directionMap (PowerSeries.C Polynomial.X)) = _
  rw [homogeneousMap_mark]
  simp [homogeneousMark, weight, directionMap, add_comm]
set_option maxRecDepth 4000 in
theorem χ_derivative (f : PowerSeries Weight) :
    fixedMark directionEuler (χ f) = χ (PowerSeries.derivative Weight f) := by
  change fixedMark directionEuler (embedding (PowerSeries.map directionMap (substitute f))) = _
  rw [fixedMark_apply, seriesEuler_map]
  change _ * embedding (PowerSeries.map directionMap (eulerT (substitute f)-eulerX (substitute f))) = _
  rw [← substitute_derivative, map_mul, PowerSeries.map_X, map_mul, ← mul_assoc, inv_mul_cancel₀ time_ne, one_mul]
  rfl
set_option maxRecDepth 4000 in
private theorem horner_map {A B C : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (f : C → A) (v : A) (ls : List C) :
    φ (horner f v ls) = horner (fun a => φ (f a)) (φ v) ls := by
  induction ls with
  | nil => simp [horner]
  | cons x xs ih => simp [horner, ih]
set_option maxRecDepth 4000 in
theorem plane_map {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (s z : A) (p : Square) :
    φ (plane s z p) = plane (φ s) (φ z) p := by
  simp only [plane, intPoly, horner_map, map_intCast]
set_option maxRecDepth 4000 in
def originalOperator (f : PowerSeries Weight) : PowerSeries Weight :=
  let P := plane (PowerSeries.C Polynomial.X : PowerSeries Weight) PowerSeries.X
  let D := PowerSeries.derivative Weight
  P operator_0 * f + P operator_1 * D f + P operator_2 * D (D f) +
  P operator_3 * D (D (D f)) + P operator_4 * D (D (D (D f))) +
  P operator_5 * D (D (D (D (D f))))
set_option maxRecDepth 4000 in
theorem descend (f : PowerSeries Weight)
    (h : operatorApply (fixedMark directionEuler) (embedding (weight direction)+1)
      (embedding PowerSeries.X) (χ f)=0) : originalOperator f=0 := by
  apply χ_injective
  simp only [originalOperator, map_add, map_mul, map_zero, plane_map, χ_time, χ_mark, ← χ_derivative]
  exact h
end Elizalde.PhysicalEuler
end
end

section
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.Elementary Elizalde.PhysicalEuler Elizalde.EllipticData
variable {K : Type*} [Field K] [Algebra ℚ K]
theorem integrateLaurent_operator (E : Derivation ℚ K K) (s z : LaurentSeries K)
    (F : LaurentSeries (LaurentSeries K)) :
    integrateLaurent (operatorApply (fixedMark (laurentCoeffs E)) (scalarField s) (scalarField z) F) =
      operatorApply (fixedMark E) s z (integrateLaurent F) := by
  simp only [operatorApply,integrateLaurent_add,← plane_map,integrateLaurent_scalar_mul,
    integrateLaurent_fixedMark]
theorem operator_of_inner_exact (E : Derivation ℚ K K) (s z : LaurentSeries K)
    (F G : LaurentSeries (LaurentSeries K))
    (h : operatorApply (fixedMark (laurentCoeffs E)) (scalarField s) (scalarField z) F =
      innerLaurent K G) : operatorApply (fixedMark E) s z (integrateLaurent F) = 0 := by
  rw [← integrateLaurent_operator,h,integrateLaurent_inner_exact]
end Elizalde.ContourDerivation
end
end

section
noncomputable section
namespace Elizalde.ContourDerivation
open Elizalde.SeriesDerivation Elizalde.PhysicalEuler Elizalde.PhysicalPoles
open HahnSeries
open scoped LaurentSeries
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem laurentCoeffs_C (E : Derivation ℚ K K) (a : K) :
    laurentCoeffs E (HahnSeries.C a) = HahnSeries.C (E a) := by
  rw [← PowerSeries.coe_C,laurentCoeffs_regular,liftCoeffs_C,PowerSeries.coe_C]
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private theorem fixedMark_C (E : Derivation ℚ K K) (a : K) (h : E a=0) :
    fixedMark E (HahnSeries.C a)=0 := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  rw [← PowerSeries.coe_C]
  change fixedMark E (embedding (PowerSeries.C a))=0
  rw [fixedMark_apply,seriesEuler_C,h,map_zero,neg_zero,map_zero,mul_zero]
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
def contourW : LaurentSeries (LaurentSeries K) := HahnSeries.C (single (1 : ℤ) (1 : K))
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
def contourT : LaurentSeries (LaurentSeries K) := embedding PowerSeries.X
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
def contourC (q : K) : LaurentSeries (LaurentSeries K) := embedding (weight (HahnSeries.C q))
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
omit [Algebra ℚ K] in
theorem scalarField_time : scalarField (K := K) (embedding PowerSeries.X) = contourT := by
  rw [show embedding (K := K) PowerSeries.X = ((PowerSeries.X : PowerSeries K) : LaurentSeries K) from rfl,
    scalarField_regular, PowerSeries.map_X]
  rfl
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
omit [Algebra ℚ K] in
theorem scalarField_weight (q : K) : scalarField (embedding (weight q)) = contourC q := by
  rw [show embedding (weight q) = ((weight q : PowerSeries K) : LaurentSeries K) from rfl,
    scalarField_regular]
  simp only [weight,map_mul,PowerSeries.map_X,PowerSeries.map_C,contourC]
  rfl
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
local instance : Algebra ℚ (LaurentSeries K) := HahnSeries.powerSeriesAlgebra ℤ K
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
private theorem deriv_mul_zero {L : Type*} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L)
    (a b : L) (ha : D a=0) (hb : D b=0) : D (a*b)=0 := by
  simp [D.leibniz,ha,hb]
set_option maxRecDepth 3000 in
set_option maxHeartbeats 1000000 in
theorem partials (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    fixedMark (laurentCoeffs E) (contourC q)=0 ∧ fixedMark (laurentCoeffs E) (contourT (K:=K))=1 ∧
    fixedMark (laurentCoeffs E) (contourW (K:=K))=0 ∧ innerLaurent K (contourC q)=0 ∧
    innerLaurent K contourT=0 ∧ innerLaurent K contourW=1 := by
  let _ : CharZero K := charZero_of_injective_ringHom (algebraMap ℚ K).injective
  let _ : CharZero (LaurentSeries K) := charZero_of_injective_ringHom (HahnSeries.C : K →+* LaurentSeries K).injective
  have hE : laurentCoeffs E (HahnSeries.C q)=HahnSeries.C q := by rw [laurentCoeffs_C,h]
  have hW : innerLaurent K (contourT (K:=K))=0 := by
    change laurentCoeffs (fixedMark (0 : Derivation ℚ K K)) (embedding (PowerSeries.X : PowerSeries (LaurentSeries K)))=0
    change laurentCoeffs (fixedMark (0 : Derivation ℚ K K)) ((PowerSeries.X : PowerSeries (LaurentSeries K)) : LaurentSeries (LaurentSeries K))=0
    rw [PowerSeries.coe_X,laurentCoeffs_single]
  refine ⟨fixedMark_weight _ _ hE,fixedMark_time _,?_,?_,hW,?_⟩
  · exact fixedMark_C _ _ (laurentCoeffs_single E 1)
  · have he : contourC q=contourT*HahnSeries.C (HahnSeries.C q) := by
      simp only [contourC,weight,map_mul,contourT]
      exact congrArg (embedding PowerSeries.X * ·) (ofPowerSeries_C (HahnSeries.C q))
    rw [he]
    have hq : innerLaurent K (HahnSeries.C (HahnSeries.C q))=0 := by
      change laurentCoeffs _ (HahnSeries.C (HahnSeries.C q))=0
      rw [laurentCoeffs_C,fixedMark_C (0 : Derivation ℚ K K) q (by simp),map_zero]
    exact deriv_mul_zero (innerLaurent K) _ _ hW hq
  · change laurentCoeffs _ (HahnSeries.C (single (1:ℤ) (1:K)))=1
    rw [laurentCoeffs_C,←PowerSeries.coe_X]
    change HahnSeries.C (fixedMark (0 : Derivation ℚ K K) (embedding PowerSeries.X))=1
    rw [fixedMark_time,map_one]
end Elizalde.ContourDerivation
end
end

section
noncomputable section
namespace Elizalde.RawBranchBridge
open Elizalde.PhysicalPoles Elizalde.PhysicalPeriod Elizalde.MovingPole
open PowerSeries HahnSeries
theorem physical_lead_nonzero {K : Type*} [Field K] (q : K) : 1-(cF q)^2≠0 := by
  have hc : cF (-q) = -cF q := by simp [cF,weight,scalar]
  have hp := (basic_nonzero q).2.2.2.2.2.2
  have hm := (basic_nonzero (-q)).2.2.2.2.2.2
  rw [hc] at hm
  rw [show 1-(cF q)^2=(-cF q+1)*(cF q+1) by ring]
  exact mul_ne_zero hm hp
end Elizalde.RawBranchBridge
end
end

section
noncomputable section
namespace Elizalde.EllipticIntegral
open Elizalde.PhysicalPoles Elizalde.PhysicalEuler Elizalde.ContourDerivation
open Elizalde.RawBranchBridge Elizalde.RawCharacters Elizalde.Elementary HahnSeries
private theorem mixed_exact_Q {L : Type} [Field L] [CharZero L] [Algebra ℚ L]
    (c z w a b : L) (D W : Derivation ℚ L L)
    (dc : D c=0) (dz : D z=1) (dw : D w=0) (wc : W c=0) (wz : W z=0) (ww : W w=1)
    (ha : a^2=w^2-(2*z)^2) (hb : b^2=(1-w)^2-(2*z)^2)
    (hz : z≠0) (hd : 1-2*w≠0) (hA : a≠0) (hB : b≠0)
    (hw : w-2*z≠0) (hv : 1-w-2*z≠0) (hp : p c (2*z) w≠0) (hq : p c (2*z) (1-w)≠0) (hc : 1-c^2≠0) :
    ∃ G, operatorApply D (c+1) z (mixedValue c (2*z) w a b/(4*z))=W G :=
  mixed_exact c z w a b (D.restrictScalars ℤ) (W.restrictScalars ℤ)
    dc dz dw wc wz ww ha hb hz hd hA hB hw hv hp hq hc
variable {K : Type} [Field K] [Algebra ℚ K]
omit [Algebra ℚ K] in
private theorem cF_eq (q : K) : cF q=contourC q := by
  change ofPowerSeries ℤ (LaurentSeries K) (PowerSeries.map HahnSeries.C (PowerSeries.X*PowerSeries.C q)) =
    ofPowerSeries ℤ (LaurentSeries K) (PowerSeries.X*PowerSeries.C (HahnSeries.C q))
  rw [map_mul,PowerSeries.map_X,PowerSeries.map_C]
omit [Algebra ℚ K] in
private theorem wF_eq : (wF : TField K)=contourW := by
  exact ofPowerSeries_C _
local instance : Algebra ℚ (LaurentSeries K) := HahnSeries.powerSeriesAlgebra ℤ K
local instance : Algebra ℚ (TField K) := HahnSeries.powerSeriesAlgebra ℤ (LaurentSeries K)
set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem mixed_period_of_direction (E : Derivation ℚ K K) (q : K) (h : E q=q) :
    operatorApply (fixedMark E) (embedding (weight q)+1) (embedding PowerSeries.X)
      (integrateLaurent (mixedValue (cF q) (2*zF) wF aF bF / (4*zF)))=0 := by
  obtain ⟨dc,dz,dw,wc,wz,ww⟩ := partials E q h
  have dt : (zF : TField K)=contourT := rfl
  rw [←cF_eq] at dc wc
  rw [←dt] at dz wz
  rw [←wF_eq] at dw ww
  obtain ⟨hz,hd,hA,hB,hw,hv,hp,hq⟩ := mixed_nondegenerate q
  obtain ⟨ha,hb⟩ := ab_squares (K:=K)
  let _ : CharZero (TField K) := charZero_of_injective_ringHom (algebraMap ℚ (TField K)).injective
  obtain ⟨G,he⟩ := mixed_exact_Q (cF q) zF wF aF bF (fixedMark (laurentCoeffs E)) (innerLaurent K)
    dc dz dw wc wz ww ha hb hz hd hA hB hw hv hp hq (physical_lead_nonzero q)
  apply operator_of_inner_exact E _ _ _ G
  rw [map_add,map_one,scalarField_weight,scalarField_time,←cF_eq,←dt]
  exact he
set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem physical_mixed_ode :
    operatorApply (fixedMark directionEuler) (embedding (weight direction)+1) (embedding PowerSeries.X)
      (integrateLaurent (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF)))=0 :=
  mixed_period_of_direction directionEuler direction directionEuler_q
set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
private theorem operator_add {L : Type} [Field L] [Algebra ℚ L] (D : Derivation ℚ L L) (s z f g : L) :
    operatorApply D s z (f+g)=operatorApply D s z f+operatorApply D s z g := by
  simp only [operatorApply,map_add,mul_add]
  abel
set_option maxRecDepth 4000 in
set_option maxHeartbeats 600000 in
theorem equation_of_period (f : PowerSeries OMA.S_arxiv_2002_12874.Weight)
    (hf : χ f = elementaryPart embedding direction eigenvalue +
      integrateLaurent (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF))) :
    originalOperator f=0 := by
  apply descend
  rw [hf,operator_add,physical_ode,physical_mixed_ode,add_zero]
end Elizalde.EllipticIntegral
end
end

section
namespace Elizalde.OperatorCoefficients
open Polynomial OMA.S_arxiv_2002_12874 Elizalde.Elementary
noncomputable section
variable {A R : Type*} [CommRing R]
def fromList (f : A → R) := horner (fun a => Polynomial.C (f a)) (Polynomial.X : Polynomial R)
theorem fromList_coeff (f : A → R) (ls : List A) (n : Nat) :
    (fromList f ls).coeff n = ((ls[n]?).map f).getD 0 := by
  induction ls generalizing n with
  | nil => simp [fromList, horner]
  | cons a t ih =>
    change (C (f a) + X*fromList f t).coeff n = _
    cases n with
    | zero => simp
    | succ n => simp [ih]
theorem fromList_sum (f : A → R) (ls : List A) (m : Nat) (hm : ls.length ≤ m) :
    fromList f ls = ∑ i ∈ Finset.range m, Polynomial.monomial i (((ls[i]?).map f).getD 0) := by
  ext k
  rw [fromList_coeff, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial, Finset.sum_ite_eq', Finset.mem_range]
  by_cases h : k < m
  · simp [h]
  · simp [h, List.getElem?_eq_none (by omega : ls.length ≤ k)]
def rowPoly (r : List Int) : Weight := fromList (fun v : Int => (v:ℚ)) r
def orderPoly (r : Square) : Polynomial Weight := fromList rowPoly r
private theorem map_horner {R S : Type*} [CommRing R] [CommRing S] (m : R →+* S)
    (f : A → R) (v : R) (ls : List A) :
    m (horner f v ls) = horner (fun a => m (f a)) (m v) ls := by
  induction ls with
  | nil => simp [horner]
  | cons a t ih => simp [horner, ih]
private theorem row_cast (row : List Int) :
    PowerSeries.C (rowPoly row) =
      intPoly (PowerSeries.C (Polynomial.X : Weight)) row := by
  rw [rowPoly, fromList, intPoly, map_horner]
  apply congrArg (fun f => horner f _ row)
  funext a
  simp
theorem order_cast (op : Square) :
    ((orderPoly op : Polynomial Weight) : PowerSeries Weight) =
      plane (PowerSeries.C (Polynomial.X : Weight)) PowerSeries.X op := by
  change Polynomial.coeToPowerSeries.ringHom (fromList rowPoly op) = _
  rw [fromList, map_horner, plane]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X, Polynomial.coe_C]
  apply congrArg (fun f => horner f _ op)
  funext a
  exact row_cast a
end
end Elizalde.OperatorCoefficients
end

section
open Filter Set Polynomial OMA.S_arxiv_2002_12874
open scoped Topology BigOperators
namespace OMA.R_arxiv_2002_12874_R1
private theorem normalize_coefficients (a : ℝ) (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) :
    ∃ (m : ℕ) (Q : Polynomial (Polynomial ℝ)),
      P = C ((X - C a)^m) * Q ∧ Q.map (evalRingHom a) ≠ 0 := by
  classical
  let s := P.support.image fun i => (P.coeff i).rootMultiplicity a
  have hs : s.Nonempty := (support_nonempty.mpr hP).image _
  let m := s.min' hs
  have hmin : ∀ i ∈ P.support, m ≤ (P.coeff i).rootMultiplicity a := by
    intro i hi
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hi)
  have hdvd : C ((X - C a)^m) ∣ P := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    by_cases hi : P.coeff i = 0
    · rw [hi]; exact dvd_zero _
    exact (le_rootMultiplicity_iff hi).mp (hmin i (mem_support_iff.mpr hi))
  obtain ⟨Q, hQ⟩ := hdvd
  refine ⟨m, Q, hQ, ?_⟩
  intro hz
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp (Finset.min'_mem s hs)
  have hn := mem_support_iff.mp hi
  have hc : P.coeff i = (X-C a)^m * Q.coeff i := by rw [hQ, coeff_C_mul]
  have h0 : (Q.coeff i).eval a = 0 := by
    simpa [coeff_map] using congrArg (fun P : Polynomial ℝ => P.coeff i) hz
  obtain ⟨R, hR⟩ := dvd_iff_isRoot.mpr h0
  have hplus : (X-C a)^(m+1) ∣ P.coeff i := by
    refine ⟨R, ?_⟩
    rw [hc, hR, pow_succ, mul_assoc]
  change (P.coeff i).rootMultiplicity a = m at he
  exact ((rootMultiplicity_le_iff hn a m).mp he.le) hplus
private theorem inv_pow_mul {t : ℝ} (ht : t ≠ 0) (i n : ℕ) :
    (t⁻¹)^n * t^i = if i ≤ n then (t⁻¹)^(n-i) else t^(i-n) := by
  by_cases h : i ≤ n
  · have he : n = (n-i)+i := (Nat.sub_add_cancel h).symm
    have hc : (t⁻¹)^i * t^i = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    rw [if_pos h, he, pow_add, mul_assoc, hc, mul_one, Nat.add_sub_cancel_right]
  · have h' : n ≤ i := by omega
    have he : i = n + (i-n) := (Nat.add_sub_of_le h').symm
    have hc : (t⁻¹)^n * t^n = 1 := by rw [← mul_pow, inv_mul_cancel₀ ht, one_pow]
    rw [if_neg h, he, pow_add, ← mul_assoc, hc, one_mul, Nat.add_sub_cancel_left]
private theorem excludes_algebraic {a : ℝ} {f : ℝ → ℝ}
    (hInf : Tendsto f (𝓝[<] a) atTop)
    (hSlow : ∀ n : ℕ, Tendsto (fun x => (x-a) * (f x)^n) (𝓝[<] a) (𝓝 0))
    (P : Polynomial (Polynomial ℝ)) (hP : P ≠ 0) :
    ¬ ∀ᶠ x in 𝓝[<] a, P.eval₂ (evalRingHom x) (f x) = 0 := by
  classical
  intro hEq
  obtain ⟨m, Q, hQ, hNonzero⟩ := normalize_coefficients a P hP
  let R := Q.map (evalRingHom a)
  let d := R.natDegree
  have hd : (Q.coeff d).eval a ≠ 0 := by
    have hlead := leadingCoeff_ne_zero.mpr hNonzero
    rw [← coeff_natDegree, coeff_map] at hlead
    exact hlead
  have hqd : d ≤ Q.natDegree := natDegree_map_le
  have hsmall : ∀ᶠ x in 𝓝[<] a, x < a :=
    self_mem_nhdsWithin
  have hQeq : ∀ᶠ x in 𝓝[<] a, Q.eval₂ (evalRingHom x) (f x) = 0 := by
    filter_upwards [hEq, hsmall] with x hx hxa
    rw [hQ, eval₂_mul, eval₂_C] at hx
    change (((X-C a : Polynomial ℝ)^m).eval x) * _ = 0 at hx
    rw [eval_pow, eval_sub, eval_X, eval_C] at hx
    exact (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (sub_ne_zero.mpr hxa.ne))
  let term (i : ℕ) (x : ℝ) : ℝ :=
    (Q.coeff i).eval x * if i ≤ d then ((f x)⁻¹)^(d-i) else (f x)^(i-d)
  have hterm : ∀ i : ℕ, Tendsto (term i) (𝓝[<] a)
      (𝓝 (if i = d then (Q.coeff d).eval a else 0)) := by
    intro i
    have hcont : Tendsto (fun x => (Q.coeff i).eval x) (𝓝[<] a) (𝓝 ((Q.coeff i).eval a)) :=
      (Q.coeff i).continuousWithinAt
    rcases lt_trichotomy i d with h | rfl | h
    · have hi : d-i ≠ 0 := Nat.sub_ne_zero_of_lt h
      have ht := hcont.mul ((tendsto_inv_atTop_zero.comp hInf).pow (d-i))
      simpa [term, h.ne, h.le, zero_pow hi] using ht
    · simpa [term] using hcont
    · have hz : (Q.coeff i).eval a = 0 := by
        have h0 : R.coeff i = 0 := coeff_eq_zero_of_natDegree_lt h
        simpa [R, coeff_map] using h0
      obtain ⟨B, hB⟩ := dvd_iff_isRoot.mpr hz
      have hBlim : Tendsto (fun x => B.eval x) (𝓝[<] a) (𝓝 (B.eval a)) := B.continuousWithinAt
      have ht := hBlim.mul (hSlow (i-d))
      simpa [term, h.ne', h.not_ge, hB, eval_mul, eval_sub, eval_X, eval_C, mul_left_comm,
        mul_assoc, mul_comm] using ht
  let S := Finset.range (Q.natDegree+1)
  have hsum : Tendsto (fun x => ∑ i ∈ S, term i x) (𝓝[<] a) (𝓝 ((Q.coeff d).eval a)) := by
    have hs := tendsto_finsetSum S (fun i _ => hterm i)
    have hmem : d ∈ S := Finset.mem_range.mpr (Nat.lt_succ_of_le hqd)
    simpa [hmem] using hs
  have hz : ∀ᶠ x in 𝓝[<] a, (∑ i ∈ S, term i x) = 0 := by
    filter_upwards [hQeq, hInf.eventually_ne_atTop 0] with x hx h0
    rw [eval₂_eq_sum_range] at hx
    have he (i : ℕ) : term i x =
        (f x)⁻¹ ^ d * ((Q.coeff i).eval x * (f x)^i) := by
      dsimp [term]
      rw [← inv_pow_mul h0, mul_left_comm]
    simp_rw [he, ← Finset.mul_sum]
    change (f x)⁻¹ ^ d * _ = 0
    rw [show (∑ i ∈ S, (Q.coeff i).eval x * (f x)^i) = 0 from hx, mul_zero]
  have hzero : Tendsto (fun x => ∑ i ∈ S, term i x) (𝓝[<] a) (𝓝 0) :=
    tendsto_const_nhds.congr' (hz.mono fun _ h => h.symm)
  exact hd (tendsto_nhds_unique hsum hzero)
private noncomputable def markedEdgeTotal (n : ℕ) : ℝ := by
  classical
  exact ∑ p ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree p : ℝ)
private noncomputable def markedSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, markedEdgeTotal n * z^n
def H2 : Prop :=
  Tendsto markedSeries (𝓝[<] (1/4 : ℝ)) atTop ∧
  ∀ j : ℕ, Tendsto (fun z => (z-1/4) * markedSeries z^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0)
def H3 : Prop :=
  (∃ p : Polynomial (Polynomial Weight), p ≠ 0 ∧
    p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0) →
  ∃ p : Polynomial (Polynomial ℝ), p ≠ 0 ∧
    ∀ᶠ z in 𝓝[<] (1/4 : ℝ), p.eval₂ (evalRingHom z) (markedSeries z) = 0
end OMA.R_arxiv_2002_12874_R1
end

section
noncomputable section
open Polynomial
namespace DyckMarked
def HasRelation {R : Type*} [CommRing R] (F : PowerSeries R) : Prop :=
  ∃ P : Polynomial (Polynomial R), P ≠ 0 ∧
    P.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0
variable {K : Type*} [Field K]
private theorem eval_map_series {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (P : Polynomial (Polynomial R)) (F : PowerSeries R) :
    (P.map (Polynomial.mapRingHom g)).eval₂ Polynomial.coeToPowerSeries.ringHom
      (PowerSeries.map g F) =
    PowerSeries.map g (P.eval₂ Polynomial.coeToPowerSeries.ringHom F) := by
  rw [Polynomial.eval₂_map, Polynomial.hom_eval₂]
  have comm : Polynomial.coeToPowerSeries.ringHom.comp (Polynomial.mapRingHom g) =
      (PowerSeries.map g).comp Polynomial.coeToPowerSeries.ringHom := by
    apply RingHom.ext
    intro t
    exact Polynomial.polynomial_map_coe
  rw [comm]
theorem map_hasRelation {R S : Type*} [CommRing R] [CommRing S]
    (g : R →+* S) (hg : Function.Injective g) {F : PowerSeries R} (hf : HasRelation F) :
    HasRelation (PowerSeries.map g F) := by
  obtain ⟨P, hp, he⟩ := hf
  refine ⟨P.map (Polynomial.mapRingHom g), ?_, ?_⟩
  · intro hz
    apply hp
    apply Polynomial.map_injective (Polynomial.mapRingHom g) (Polynomial.map_injective g hg)
    simpa using hz
  · rw [eval_map_series, he, map_zero]
private theorem sub_relation {R : Type*} [CommRing R] [IsDomain R] {U V : PowerSeries R}
    (hu : HasRelation U) (hv : HasRelation V) : HasRelation (U-V) := by
  let _ : Algebra (Polynomial R) (PowerSeries R) := Polynomial.coeToPowerSeries.ringHom.toAlgebra
  change IsAlgebraic (Polynomial R) U at hu
  change IsAlgebraic (Polynomial R) V at hv
  exact (hu.sub hv)
private theorem primitiveRelation (a : K) (F : PowerSeries (Polynomial K))
    (P : Polynomial (Polynomial (Polynomial K))) (hp : P ≠ 0)
    (he : P.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0) :
    ∃ Q : Polynomial (Polynomial (Polynomial K)),
      Q.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) ≠ 0 ∧
      Q.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0 := by
  classical
  revert hp he
  refine (wellFounded_dvdNotUnit (α := Polynomial (Polynomial (Polynomial K)))).induction
    (C := fun T => T ≠ 0 → T.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0 →
      ∃ Q : Polynomial (Polynomial (Polynomial K)),
        Q.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) ≠ 0 ∧
        Q.eval₂ Polynomial.coeToPowerSeries.ringHom F = 0) P ?_
  · intro P ih hp he
    by_cases hmap : P.map (Polynomial.mapRingHom (Polynomial.evalRingHom a)) = 0
    · let p : Polynomial K := X - C a
      have hd : C (C p) ∣ P := by
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro i
        apply (C_dvd_iff_dvd_coeff _ _).mpr
        intro j
        apply dvd_iff_isRoot.mpr
        have hz := congrArg (fun k : Polynomial (Polynomial K) => (k.coeff i).coeff j) hmap
        simpa [Polynomial.coeff_map] using hz
      obtain ⟨Q, hQ⟩ := hd
      have hq : Q ≠ 0 := by
        intro hz
        exact hp (by rw [hQ, hz, mul_zero])
      have hu : ¬IsUnit (C (C p) : Polynomial (Polynomial (Polynomial K))) := by
        intro hunit
        have := hunit.map (Polynomial.mapRingHom (Polynomial.mapRingHom (Polynomial.evalRingHom a)))
        simp [p] at this
      have hproper : DvdNotUnit Q P := ⟨hq, C (C p), hu, hQ.trans (mul_comm (C (C p)) Q)⟩
      apply ih Q hproper hq
      rw [hQ, eval₂_mul, eval₂_C] at he
      apply (mul_eq_zero.mp he).resolve_left
      change (Polynomial.coeToPowerSeries.ringHom (C p) : PowerSeries (Polynomial K)) ≠ 0
      intro hz
      exact Polynomial.X_sub_C_ne_zero a (Polynomial.C_eq_zero.mp (Polynomial.coe_eq_zero_iff.mp hz))
    · exact ⟨P, hmap, he⟩
theorem specialize (a : K) {F : PowerSeries (Polynomial K)} (hf : HasRelation F) :
    HasRelation (PowerSeries.map (Polynomial.evalRingHom a) F) := by
  obtain ⟨P, hp, he⟩ := hf
  obtain ⟨Q, hq, hz⟩ := primitiveRelation a F P hp he
  refine ⟨_, hq, ?_⟩
  rw [eval_map_series, hz, map_zero]
private theorem coeff_diff_dvd (a : K) (p : Polynomial K) :
    X - C a ∣ p - C (p.eval a) := by
  apply dvd_iff_isRoot.mpr
  simp [Polynomial.IsRoot]
private def dividedCoeff (a : K) (p : Polynomial K) : Polynomial K :=
  Classical.choose (coeff_diff_dvd a p)
private theorem dividedCoeff_spec (a : K) (p : Polynomial K) :
    p - C (p.eval a) = (X-C a) * dividedCoeff a p :=
  Classical.choose_spec (coeff_diff_dvd a p)
private theorem eval_dividedCoeff (a : K) (p : Polynomial K) :
    (dividedCoeff a p).eval a = p.derivative.eval a := by
  have h := congrArg (fun q : Polynomial K => q.derivative.eval a) (dividedCoeff_spec a p)
  simpa [Polynomial.derivative_mul] using h.symm
def markedAt (a : K) (F : PowerSeries (Polynomial K)) : PowerSeries K :=
  PowerSeries.mk fun n => ((PowerSeries.coeff n F).derivative).eval a
theorem markedAt_hasRelation (a : K) {F : PowerSeries (Polynomial K)}
    (hf : HasRelation F) : HasRelation (markedAt a F) := by
  classical
  let E := PowerSeries.map (Polynomial.evalRingHom a) F
  let B := PowerSeries.map (Polynomial.C : K →+* Polynomial K) E
  let G := PowerSeries.mk fun n => dividedCoeff a (PowerSeries.coeff n F)
  let π : Polynomial K := X - C a
  have hB : HasRelation B := map_hasRelation Polynomial.C Polynomial.C_injective (specialize a hf)
  obtain ⟨P, hp, hP⟩ := sub_relation hf hB
  have hdiff : F - B = PowerSeries.C π * G := by
    apply PowerSeries.ext
    intro n
    simp only [B, E, G, map_sub, PowerSeries.coeff_map,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    exact dividedCoeff_spec a _
  have hg : HasRelation G := by
    let r : Polynomial (Polynomial K) := C π
    have hr : r ≠ 0 := Polynomial.C_ne_zero.mpr (Polynomial.X_sub_C_ne_zero a)
    refine ⟨P.comp (C r * X), ?_, ?_⟩
    · exact fun hz => hp ((Polynomial.comp_C_mul_X_eq_zero_iff
        (mem_nonZeroDivisors_iff_ne_zero.mpr hr)).mp hz)
    · rw [Polynomial.eval₂_comp, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]
      rw [hdiff] at hP
      simpa [r] using hP
  have hmark : PowerSeries.map (Polynomial.evalRingHom a) G = markedAt a F := by
    apply PowerSeries.ext
    intro n
    simpa [G, markedAt, PowerSeries.coeff_map] using eval_dividedCoeff a (PowerSeries.coeff n F)
  rw [← hmark]
  exact specialize a hg
theorem marked_finite_family (ι : ℕ → Type*) (objects : (n : ℕ) → Finset (ι n))
    (degree : (n : ℕ) → ι n → ℕ) :
    markedAt (1 : K)
        (PowerSeries.mk fun n => ∑ i ∈ objects n, (X : Polynomial K) ^ degree n i) =
      PowerSeries.mk (fun n => ∑ i ∈ objects n, (degree n i : K)) := by
  apply PowerSeries.ext
  intro n
  simp [markedAt, Polynomial.derivative_X_pow, Polynomial.eval_finsetSum]
theorem finite_family_marked_hasRelation (ι : ℕ → Type*) (objects : (n : ℕ) → Finset (ι n))
    (degree : (n : ℕ) → ι n → ℕ)
    (h : HasRelation (PowerSeries.mk fun n => ∑ i ∈ objects n, (X : Polynomial K)^degree n i)) :
    HasRelation (PowerSeries.mk fun n => ∑ i ∈ objects n, (degree n i : K)) := by
  rw [← marked_finite_family ι objects degree]
  exact markedAt_hasRelation 1 h
end DyckMarked
end
end

section
noncomputable section
open Polynomial Filter
open scoped Topology
namespace DyckMarked
private def HasValue (z : ℝ) (F : PowerSeries ℝ) (v : ℝ) : Prop :=
  HasSum (fun n : ℕ => PowerSeries.coeff n F * z^n) v
private theorem value_add {z a b : ℝ} {F G : PowerSeries ℝ}
    (hf : HasValue z F a) (hg : HasValue z G b) : HasValue z (F+G) (a+b) := by
  simpa [HasValue, add_mul] using (hf.add hg)
private theorem value_mul {z a b : ℝ} {F G : PowerSeries ℝ}
    (hf : HasValue z F a) (hg : HasValue z G b) : HasValue z (F*G) (a*b) := by
  let f (n : ℕ) := PowerSeries.coeff n F * z^n
  let g (n : ℕ) := PowerSeries.coeff n G * z^n
  have hf' : HasSum f a := hf
  have hg' : HasSum g b := hg
  have hfn : Summable (fun n => ‖f n‖) := by simpa only [Real.norm_eq_abs] using hf'.summable.abs
  have hgn : Summable (fun n => ‖g n‖) := by simpa only [Real.norm_eq_abs] using hg'.summable.abs
  have habs := summable_norm_sum_mul_antidiagonal_of_summable_norm hfn hgn
  have ht := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
  rw [hf'.tsum_eq, hg'.tsum_eq] at ht
  unfold HasValue
  rw [ht]
  apply habs.of_norm.hasSum.congr_fun
  intro n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  dsimp [f, g]
  ring
private theorem value_polynomial (z : ℝ) (P : Polynomial ℝ) :
    HasValue z P (P.eval z) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using value_add hp hq
  | monomial d c =>
    unfold HasValue
    rw [Polynomial.eval_monomial]
    have h : (fun n : ℕ => PowerSeries.coeff n
        ((Polynomial.monomial d c : Polynomial ℝ) : PowerSeries ℝ) * z^n) =
        fun n => if n=d then c*z^d else 0 := by
      funext n
      by_cases hn : n=d <;> simp [PowerSeries.coeff_monomial, hn]
    rw [h]
    exact hasSum_ite_eq d _
private theorem value_pow {z a : ℝ} {F : PowerSeries ℝ}
    (hf : HasValue z F a) (n : ℕ) : HasValue z (F^n) (a^n) := by
  induction n with
  | zero => simpa using value_polynomial z 1
  | succ n ih => simpa only [pow_succ] using value_mul ih hf
private theorem value_eval {z a : ℝ} {F : PowerSeries ℝ} (hf : HasValue z F a)
    (P : Polynomial (Polynomial ℝ)) :
    HasValue z (P.eval₂ Polynomial.coeToPowerSeries.ringHom F) (P.eval₂ (evalRingHom z) a) := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simpa using value_add hp hq
  | monomial d c =>
    simp only [Polynomial.eval₂_monomial]
    exact value_mul (value_polynomial z c) (value_pow hf d)
theorem relation_at_convergence {F : PowerSeries ℝ} (hF : HasRelation F) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧ ∀ z : ℝ,
      Summable (fun n : ℕ => PowerSeries.coeff n F * z^n) →
      P.eval₂ (evalRingHom z) (∑' n : ℕ, PowerSeries.coeff n F * z^n) = 0 := by
  obtain ⟨P, hp, he⟩ := hF
  refine ⟨P, hp, ?_⟩
  intro z hs
  have ht := value_eval (show HasValue z F _ from hs.hasSum) P
  rw [he] at ht
  exact HasSum.unique ht (by simp)
theorem marked_relation_near_quarter {F : PowerSeries (Polynomial ℚ)} (A : ℕ → ℕ)
    (hcoeff : ∀ n, ((PowerSeries.coeff n F).derivative).eval 1 = (A n : ℚ))
    (hbound : ∀ n, A n ≤ n * 4^n) (hF : HasRelation F) :
    ∃ P : Polynomial (Polynomial ℝ), P ≠ 0 ∧
      ∀ᶠ z in 𝓝[<] (1/4 : ℝ),
        P.eval₂ (evalRingHom z) (∑' n : ℕ, (A n : ℝ) * z^n) = 0 := by
  let G := PowerSeries.map (Rat.castHom ℝ) (markedAt (1 : ℚ) F)
  have hG : HasRelation G :=
    map_hasRelation (Rat.castHom ℝ) (Rat.castHom ℝ).injective (markedAt_hasRelation 1 hF)
  have hc (n : ℕ) : PowerSeries.coeff n G = (A n : ℝ) := by
    simp [G, PowerSeries.coeff_map, markedAt, hcoeff]
  obtain ⟨P, hp, hev⟩ := relation_at_convergence hG
  refine ⟨P, hp, ?_⟩
  have hlt : ∀ᶠ z in 𝓝[<] (1/4 : ℝ), z < 1/4 := self_mem_nhdsWithin
  have hpos : ∀ᶠ z in 𝓝[<] (1/4 : ℝ), 0 < z :=
    (lt_mem_nhds (by norm_num : (0:ℝ)<1/4)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hlt, hpos] with z hz hzpos
  simp only [hc] at hev
  apply hev z
  have hsmall : ‖(4:ℝ)*z‖ < 1 := by
    rw [Real.norm_eq_abs, abs_of_pos (by positivity)]
    linarith
  have hmaj : Summable (fun n : ℕ => (n:ℝ)*(4*z)^n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hsmall
  apply Summable.of_nonneg_of_le (fun n => by positivity) _ hmaj
  intro n
  calc (A n : ℝ)*z^n ≤ ((n : ℝ)*4^n)*z^n := by
         exact mul_le_mul_of_nonneg_right (by exact_mod_cast hbound n) (pow_nonneg hzpos.le _)
       _ = (n:ℝ)*(4*z)^n := by rw [mul_pow, mul_assoc]
end DyckMarked
end
end

section
open Polynomial Filter OMA.S_arxiv_2002_12874
open scoped BigOperators Topology
namespace Elizalde.Marked
noncomputable def markedEdgeTotal (n : ℕ) : ℝ := by
  classical
  exact ∑ path ∈ Finset.univ.filter (IsDyck (n := n)), (symmetryDegree path : ℝ)
noncomputable def markedSeries (z : ℝ) : ℝ :=
  ∑' n : ℕ, markedEdgeTotal n * z^n
theorem h3 :
    (∃ p : Polynomial (Polynomial Weight), p ≠ 0 ∧
      p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0) →
    ∃ p : Polynomial (Polynomial ℝ), p ≠ 0 ∧
      ∀ᶠ z in 𝓝[<] (1/4 : ℝ), p.eval₂ (evalRingHom z) (markedSeries z) = 0 := by
  classical
  intro hyp
  obtain ⟨P, hp, he⟩ := DyckMarked.marked_relation_near_quarter Folding.totalMarks
    Folding.marked_coefficient Folding.totalMarks_le hyp
  exact ⟨P, hp, by simpa [markedSeries, markedEdgeTotal, Folding.totalMarks] using he⟩
end Elizalde.Marked
end

section
namespace Elizalde.Folding
open OMA.S_arxiv_2002_12874
open scoped BigOperators
abbrev ScalarFamily := Position → ℚ
def unweighted (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) then f (next v b) else 0
def insertMark (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) ∧ diagonal v ∧ diagonal (next v b)
    then f (next v b) else 0
def diagonalIndicator (v : Position) : ℚ := if diagonal v then 1 else 0
noncomputable def value (f : Position → Weight) (v : Position) : ℚ := (f v).eval 1
noncomputable def slope (f : Position → Weight) (v : Position) : ℚ :=
  (f v).derivative.eval 1
theorem value_transfer (f : Position → Weight) :
    value (transfer f) = unweighted (value f) := by
  funext v
  unfold value transfer unweighted
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all
theorem slope_transfer (f : Position → Weight) :
    slope (transfer f) = unweighted (slope f) + insertMark (value f) := by
  funext v
  simp only [slope, transfer, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    unweighted, Pi.add_apply, insertMark, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all [value, Polynomial.derivative_mul, add_comm]
theorem value_iterate (n : ℕ) (f : Position → Weight) :
    value (transfer^[n] f) = unweighted^[n] (value f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', value_transfer, ih]
theorem unweighted_zero : unweighted 0 = 0 := by
  funext v
  simp [unweighted]
theorem unweighted_sum {ι : Type*} (I : Finset ι) (f : ι → ScalarFamily) :
    unweighted (∑ i ∈ I, f i) = ∑ i ∈ I, unweighted (f i) := by
  classical
  funext v
  simp only [unweighted, Finset.sum_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : quadrant (next v b) <;> simp [h]
theorem value_acceptDiagonal : value acceptDiagonal = diagonalIndicator := by
  funext v
  simp only [value, acceptDiagonal, diagonalIndicator]
  split_ifs <;> simp
theorem slope_acceptDiagonal : slope acceptDiagonal = 0 := by
  funext v
  simp only [slope, acceptDiagonal]
  split_ifs <;> simp
theorem slope_iterate_diagonal (n : ℕ) :
    slope (transfer^[n] acceptDiagonal) =
      ∑ i ∈ Finset.range n, unweighted^[i] (insertMark
        (unweighted^[n-1-i] diagonalIndicator)) := by
  induction n with
  | zero => simpa using slope_acceptDiagonal
  | succ n ih =>
    rw [Function.iterate_succ_apply', slope_transfer, ih, unweighted_sum, value_iterate,
      value_acceptDiagonal, Finset.sum_range_succ']
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply']
      have hi : n+1-1-(i+1) = n-1-i := by omega
      rw [hi]
theorem totalMarks_eq_insertions (n : ℕ) :
    (totalMarks n : ℚ) = ∑ i ∈ Finset.range n,
      (unweighted^[i] (insertMark (unweighted^[n-1-i] diagonalIndicator))) (0,0) := by
  rw [← marked_coefficient, coeff_eq_transfer]
  simpa [slope, Finset.sum_apply] using
    congrFun (slope_iterate_diagonal n) (0,0)
abbrev Row := ℤ →₀ ℚ
noncomputable def inner (x y : Row) : ℚ := x.sum (fun j a => a * y j)
theorem inner_of_support {S : Finset ℤ} (x y : Row) (hx : x.support ⊆ S) :
    inner x y = ∑ j ∈ S, x j * y j := by
  apply Finset.sum_subset hx
  intro i _ hi
  simp [Finsupp.notMem_support_iff.mp hi]
theorem inner_add_left (a b c : Row) : inner (a+b) c = inner a c + inner b c := by
  exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)
theorem inner_add_right (a b c : Row) : inner a (b+c) = inner a b + inner a c := by
  simp [inner, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem inner_sub_left (a b c : Row) : inner (a-b) c = inner a c - inner b c := by
  apply eq_sub_of_add_eq
  rw [← inner_add_left, sub_add_cancel]
theorem inner_sub_right (a b c : Row) : inner a (b-c) = inner a b - inner a c := by
  apply eq_sub_of_add_eq
  rw [← inner_add_right, sub_add_cancel]
@[simp] theorem inner_zero_left (v : Row) : inner 0 v = 0 := by simp [inner]
@[simp] theorem inner_zero_right (v : Row) : inner v 0 = 0 := by simp [inner]
theorem inner_gate (P Q : Prop) [Decidable P] [Decidable Q] (a b : Row) :
    inner (if P then a else 0) (if Q then b else 0) =
      if P ∧ Q then inner a b else 0 := by split_ifs <;> simp_all
theorem inner_difference_nonneg (a b : Row) :
    0 ≤ inner a a + inner b b - inner a b - inner b a := by
  let s := a.support ∪ b.support
  have ha : a.support ⊆ s := Finset.subset_union_left
  have hb : b.support ⊆ s := Finset.subset_union_right
  rw [inner_of_support a a ha, inner_of_support b b hb,
    inner_of_support a b ha, inner_of_support b a hb, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_nonneg
  intro i _
  nlinarith [sq_nonneg (a i - b i)]
noncomputable def heat : ℕ → ℤ → Row
  | 0, h => Finsupp.single h 1
  | l+1, h =>
    (if 0 ≤ h+1 then heat l (h+1) else 0) +
    (if 0 ≤ h-1 then heat l (h-1) else 0)
theorem kernel_as_inner (l : ℕ) (v : Position) :
    (unweighted^[l] diagonalIndicator) v = inner (heat l v.1) (heat l v.2) := by
  induction l generalizing v with
  | zero =>
    obtain ⟨a,b⟩ := v
    by_cases h : a=b <;> simp [diagonalIndicator, diagonal, inner, heat, Finsupp.single_apply, h]
  | succ l ih =>
    obtain ⟨a,b⟩ := v
    rw [Function.iterate_succ_apply']
    simp only [unweighted, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
      if_false, if_true, ih, heat, quadrant, inner_add_left, inner_add_right, inner_gate,
      sub_eq_add_neg]
    ring
def insertSeparation (f : ScalarFamily) (v : Position) : ℚ :=
  ∑ b : Move, if quadrant (next v b) ∧ diagonal v ∧ ¬ diagonal (next v b)
    then f (next v b) else 0
noncomputable def rowOrZero (l : ℕ) (h : ℤ) : Row := if 0 ≤ h then heat l h else 0
theorem signed_insertion_diagonal (l : ℕ) (h : ℤ) :
    insertMark (unweighted^[l] diagonalIndicator) (h,h) -
      insertSeparation (unweighted^[l] diagonalIndicator) (h,h) =
      inner (rowOrZero l (h+1) - rowOrZero l (h-1))
            (rowOrZero l (h+1) - rowOrZero l (h-1)) := by
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  simp only [insertSeparation, insertMark, Fintype.sum_prod_type, Fintype.sum_bool,
    next, step, Bool.false_eq_true, if_false, if_true, diagonal, quadrant, kernel_as_inner,
    rowOrZero, sub_eq_add_neg]
  have hne : h+1 ≠ h+(-1) := by omega
  by_cases hu : 0 ≤ h+1 <;> by_cases hd : 0 ≤ h+(-1) <;>
    simp [hu, hd, hne, hne.symm]
  ring
theorem insertSeparation_le_insertMark (l : ℕ) (v : Position) :
    insertSeparation (unweighted^[l] diagonalIndicator) v ≤
      insertMark (unweighted^[l] diagonalIndicator) v := by
  obtain ⟨a,b⟩ := v
  by_cases hab : a=b
  · subst b
    rw [← sub_nonneg, signed_insertion_diagonal]
    apply Finset.sum_nonneg
    intro j _
    exact mul_self_nonneg _
  · simp [insertSeparation, insertMark, diagonal, hab]
theorem unweighted_mono {f g : ScalarFamily} (h : f ≤ g) : unweighted f ≤ unweighted g := by
  intro v
  apply Finset.sum_le_sum
  intro b _
  split_ifs
  · exact h _
  · exact le_rfl
theorem sum_separation_insertions_le (n : ℕ) :
    (∑ i ∈ Finset.range n, (unweighted^[i] (insertSeparation
      (unweighted^[n-1-i] diagonalIndicator))) (0,0)) ≤ totalMarks n := by
  rw [totalMarks_eq_insertions]
  apply Finset.sum_le_sum
  intro i _
  exact (show Monotone unweighted from fun _ _ h => unweighted_mono h).iterate i
    (insertSeparation_le_insertMark (n-1-i)) (0,0)
noncomputable def rowSum (a : Row) (f : ℤ → ℚ) : ℚ := a.sum (fun i m => m * f i)
noncomputable def contract (a b : Row) (f : ScalarFamily) : ℚ :=
  rowSum a fun i => rowSum b fun j => f (i,j)
theorem rowSum_add (a b : Row) (f : ℤ → ℚ) :
    rowSum (a+b) f = rowSum a f + rowSum b f :=
  Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul ..)
theorem rowSum_add_test (a : Row) (f g : ℤ → ℚ) :
    rowSum a (fun i => f i + g i) = rowSum a f + rowSum a g := by
  simp [rowSum, Finsupp.sum, mul_add, Finset.sum_add_distrib]
theorem contract_add_left (a b c : Row) (f : ScalarFamily) :
    contract (a+b) c f = contract a c f + contract b c f := rowSum_add ..
theorem contract_add_right (a b c : Row) (f : ScalarFamily) :
    contract a (b+c) f = contract a b f + contract a c f := by
  simp only [contract, rowSum_add, rowSum_add_test]
theorem contract_gate (P Q : Prop) [Decidable P] [Decidable Q] (a b : Row) (f : ScalarFamily) :
    contract (if P then a else 0) (if Q then b else 0) f =
      if P ∧ Q then contract a b f else 0 := by
  split_ifs <;> simp_all [contract, rowSum]
theorem unweighted_as_contract (l : ℕ) (f : ScalarFamily) (v : Position) :
    (unweighted^[l] f) v = contract (heat l v.1) (heat l v.2) f := by
  induction l generalizing v with
  | zero => simp [contract, rowSum, heat]
  | succ l ih =>
    obtain ⟨a,b⟩ := v
    rw [Function.iterate_succ_apply']
    simp only [unweighted, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
      if_false, if_true, ih, heat, quadrant, contract_add_left, contract_add_right,
      contract_gate, sub_eq_add_neg]
    ring
theorem contract_supported_diagonal (v : Row) (f : ScalarFamily)
    (hf : ∀ a b, a ≠ b → f (a,b) = 0) :
    contract v v f = ∑ h ∈ v.support, v h ^ 2 * f (h,h) := by
  unfold contract rowSum Finsupp.sum
  apply Finset.sum_congr rfl
  intro i hi
  change v i * (∑ j ∈ v.support, v j * f (i,j)) = v i ^ 2 * f (i,i)
  rw [Finset.sum_eq_single_of_mem i hi]
  · ring
  · intro j _ hj
    simp [hf i j hj.symm]
theorem unweighted_sub (f g : ScalarFamily) :
    unweighted (f-g) = unweighted f - unweighted g := by
  funext v
  simp only [unweighted, Pi.sub_apply, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp
theorem unweighted_iterate_sub (i : ℕ) (f g : ScalarFamily) :
    unweighted^[i] (f-g) = unweighted^[i] f - unweighted^[i] g := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, unweighted_sub]
theorem signed_insertions_energy (n : ℕ) :
    (totalMarks n : ℚ) - (∑ i ∈ Finset.range n, (unweighted^[i] (insertSeparation
      (unweighted^[n-1-i] diagonalIndicator))) (0,0)) =
    ∑ i ∈ Finset.range n, ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 *
      inner (rowOrZero (n-1-i) (h+1) - rowOrZero (n-1-i) (h-1))
            (rowOrZero (n-1-i) (h+1) - rowOrZero (n-1-i) (h-1)) := by
  rw [totalMarks_eq_insertions, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let f := unweighted^[n-1-i] diagonalIndicator
  change ((unweighted^[i] (insertMark f) - unweighted^[i] (insertSeparation f)) (0,0)) = _
  rw [← unweighted_iterate_sub, unweighted_as_contract]
  have hoff (a b : ℤ) (hab : a ≠ b) : (insertMark f - insertSeparation f) (a,b) = 0 := by
    simp [insertMark, insertSeparation, diagonal, hab]
  rw [contract_supported_diagonal _ _ hoff]
  apply Finset.sum_congr rfl
  intro h _
  rw [Pi.sub_apply, signed_insertion_diagonal]
def separationTotal (n : ℕ) : ℚ := ∑ i ∈ Finset.range n,
  (unweighted^[i] (insertSeparation (unweighted^[n-1-i] diagonalIndicator))) (0,0)
theorem separationTotal_le (n : ℕ) : separationTotal n ≤ (totalMarks n : ℚ) :=
  sum_separation_insertions_le n
end Elizalde.Folding
end

section
open Finset
namespace Elizalde.Reflection
def rowDifference (n : ℕ) : ℕ → ℤ
  | 0 => 1
  | j+1 => (n.choose (j+1) : ℤ) - (n.choose j : ℤ)
private theorem adjacent_sum (n : ℕ) :
    ∑ j ∈ range (n+1), n.choose (j+1) * n.choose j = (2*n).choose (n+1) := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.sum_range_succ' (fun x => n.choose x * n.choose (n+1-x)) (n+1)]
  simp only [Nat.choose_zero_right, Nat.sub_zero, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
    mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Nat.add_sub_add_right, Nat.choose_symm (Finset.mem_range_succ_iff.mp hj)]
private theorem central_split (n : ℕ) :
    (2*n).choose n = (2*n).choose (n+1) + catalan n := by
  have h1 := Nat.add_one_mul_choose_eq (2*n) n
  rw [Nat.choose_succ_succ] at h1
  have h2 := succ_mul_catalan_eq_centralBinom n
  rw [Nat.centralBinom_eq_two_mul_choose] at h2
  apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n)
  nlinarith only [h1, h2]
theorem pascal_energy (n : ℕ) :
    ∑ j ∈ range (n+2), (rowDifference n j)^2 = 2 * (catalan n : ℤ) := by
  let b (j : ℕ) : ℤ := n.choose j
  have hs : ∑ j ∈ range (n+1), (b j)^2 = ((2*n).choose n : ℤ) := by
    dsimp [b]
    exact_mod_cast Nat.sum_range_choose_sq n
  have ht : (∑ j ∈ range (n+1), (b (j+1))^2)+1 = ((2*n).choose n : ℤ) := by
    have hz := Finset.sum_range_succ' (fun j => (b j)^2) (n+1)
    rw [Finset.sum_range_succ] at hz
    simpa [b, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n), hs] using hz.symm.trans (by
      simpa [b, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n)] using hs)
  have hx : ∑ j ∈ range (n+1), b (j+1) * b j = ((2*n).choose (n+1) : ℤ) := by
    dsimp [b]
    exact_mod_cast adjacent_sum n
  have hc : ((2*n).choose n : ℤ) = ((2*n).choose (n+1) : ℤ) + (catalan n : ℤ) := by
    exact_mod_cast central_split n
  rw [Finset.sum_range_succ']
  change (∑ j ∈ range (n+1), (b (j+1)-b j)^2) + 1^2 = _
  have expand (j : ℕ) : (b (j+1)-b j)^2 = (b (j+1))^2 + (b j)^2 - 2*(b (j+1)*b j) := by ring
  simp_rw [expand]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  linarith
theorem reflected_energy_bound (S : Finset ℕ) (T : Finset ℤ) (h : ℤ) (g : ℤ → ℤ)
    (support : ∀ t ∉ T, g t = 0) :
    ∑ y ∈ S, (g ((y : ℤ)-h)-g (-(y : ℤ)-h-2))^2 ≤
      2 * ∑ t ∈ T, (g t)^2 := by
  let a (y : ℕ) : ℤ := (y : ℤ)-h
  let b (y : ℕ) : ℤ := -(y : ℤ)-h-2
  have ha : Function.Injective a := by intro i j hij; dsimp [a] at hij; omega
  have hb : Function.Injective b := by intro i j hij; dsimp [b] at hij; omega
  have disj : Disjoint (S.image a) (S.image b) := by
    apply Finset.disjoint_left.mpr
    intro t ht hu
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp ht
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu
    dsimp [a] at hi
    dsimp [b] at hj
    omega
  let U := S.image a ∪ S.image b
  have hsub : ∑ t ∈ U, (g t)^2 ≤ ∑ t ∈ T, (g t)^2 := by
    calc
      ∑ t ∈ U, (g t)^2 = ∑ t ∈ U ∩ T, (g t)^2 := by
        symm
        refine Finset.sum_subset Finset.inter_subset_left ?_
        intro t ht hn
        have hout : t ∉ T := by simpa [ht] using hn
        simp [support t hout]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
        (fun t _ _ => sq_nonneg (g t))
  change ∑ y ∈ S, (g (a y)-g (b y))^2 ≤ _
  calc
    _ ≤ ∑ y ∈ S, 2*((g (a y))^2+(g (b y))^2) := by
      apply Finset.sum_le_sum
      intro y _
      nlinarith only [sq_nonneg (g (a y)+g (b y))]
    _ = 2*∑ t ∈ U, (g t)^2 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_union disj,
        Finset.sum_image (fun _ _ _ _ he => ha he), Finset.sum_image (fun _ _ _ _ he => hb he)]
    _ ≤ _ := by linarith
def site (n j : ℕ) : ℤ := 2*(j : ℤ)-(n+1 : ℕ)
private theorem site_injective (n : ℕ) : Function.Injective (site n) := by
  intro i j h
  dsimp [site] at h
  omega
def freeGradient (n : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range (n+2), if t = site n j then rowDifference n j else 0
private theorem freeGradient_site {n j : ℕ} (hj : j ∈ range (n+2)) :
    freeGradient n (site n j) = rowDifference n j := by
  unfold freeGradient
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    have ne : site n j ≠ site n k := fun he => hk ((site_injective n he).symm)
    rw [if_neg ne]
  · exact fun hn => (hn hj).elim
def freeCount (n : ℕ) (t : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), if t = 2*(j : ℤ)-(n : ℤ) then (n.choose j : ℤ) else 0
private def rightTerm (n : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  if t = site n j then (n.choose j : ℤ) else 0
private def leftTerm (n : ℕ) (t : ℤ) (j : ℕ) : ℤ :=
  if t = site n (j+1) then (n.choose j : ℤ) else 0
private theorem count_plus (n : ℕ) (t : ℤ) :
    freeCount n (t+1) = ∑ j ∈ range (n+2), rightTerm n t j := by
  rw [Finset.sum_range_succ]
  have hend : rightTerm n t (n+1) = 0 := by simp [rightTerm]
  rw [hend, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  have he : t + 1 = 2*(j : ℤ)-(n : ℤ) ↔ t = site n j := by dsimp [site]; omega
  simp only [rightTerm, he]
private theorem count_minus (n : ℕ) (t : ℤ) :
    freeCount n (t-1) = ∑ j ∈ range (n+1), leftTerm n t j := by
  apply Finset.sum_congr rfl
  intro j _
  have he : t - 1 = 2*(j : ℤ)-(n : ℤ) ↔ t = site n (j+1) := by dsimp [site]; omega
  simp only [leftTerm, he]
theorem freeCount_zero (t : ℤ) : freeCount 0 t = if t=0 then 1 else 0 := by
  simp [freeCount]
theorem freeCount_at (n j : ℕ) :
    freeCount n (2*(j:ℤ)-n) = (n.choose j : ℤ) := by
  unfold freeCount
  by_cases hj : j≤n
  · rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk
      have ne : 2*(j:ℤ)-n ≠ 2*(k:ℤ)-n := by omega
      simp [ne]
    · exact fun hj' => (hj' (Finset.mem_range_succ_iff.mpr hj)).elim
  · rw [Nat.choose_eq_zero_of_lt (by omega : n<j), Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hk' := Finset.mem_range_succ_iff.mp hk
    simp [show 2*(j:ℤ)-n ≠ 2*(k:ℤ)-n by omega]
theorem freeCount_neg (n : ℕ) (t : ℤ) : freeCount n (-t) = freeCount n t := by
  unfold freeCount
  rw [← Finset.sum_range_reflect (fun j => if t=2*(j : ℤ)-(n : ℤ) then (n.choose j : ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  simp only [Nat.add_sub_cancel, Nat.choose_symm hj', Nat.cast_sub hj']
  have he : -t=2*(j : ℤ)-(n : ℤ) ↔ t=2*((n : ℤ)-(j : ℤ))-(n : ℤ) := by omega
  simp only [he]
theorem freeCount_succ (n : ℕ) (t : ℤ) :
    freeCount (n+1) t = freeCount n (t+1) + freeCount n (t-1) := by
  rw [count_plus, count_minus, Finset.sum_range_succ' (rightTerm n t)]
  change (∑ j ∈ range (n+2), if t=site n j then ((n+1).choose j : ℤ) else 0) = _
  rw [Finset.sum_range_succ']
  have hx (j : ℕ) : (if t=site n (j+1) then ((n+1).choose (j+1) : ℤ) else 0) =
      rightTerm n t (j+1) + leftTerm n t j := by
    by_cases he : t=site n (j+1) <;> simp [he, rightTerm, leftTerm, Nat.choose_succ_succ, add_comm]
  simp_rw [hx]
  rw [Finset.sum_add_distrib]
  have h0 : (if t=site n 0 then ((n+1).choose 0 : ℤ) else 0) = rightTerm n t 0 := by simp [rightTerm]
  rw [h0]
  abel
theorem freeGradient_eq (n : ℕ) (t : ℤ) :
    freeGradient n t = freeCount n (t+1) - freeCount n (t-1) := by
  rw [count_plus, count_minus, Finset.sum_range_succ' (rightTerm n t),
    freeGradient, Finset.sum_range_succ']
  have hd (j : ℕ) : (if t=site n (j+1) then rowDifference n (j+1) else 0) =
      rightTerm n t (j+1) - leftTerm n t j := by
    by_cases he : t=site n (j+1) <;> simp [rightTerm, leftTerm, he, rowDifference]
  simp_rw [hd]
  rw [Finset.sum_sub_distrib]
  have h0 : (if t=site n 0 then rowDifference n 0 else 0) = rightTerm n t 0 := by
    simp [rightTerm, rowDifference]
  rw [h0]
  abel
def ballotCount (n : ℕ) (h y : ℤ) : ℤ :=
  freeCount n (y-h) - freeCount n (-y-2-h)
theorem ballotCount_even_origin (n : ℕ) : ballotCount (2*n) 0 0 = (catalan n : ℤ) := by
  have hzero := freeCount_at (2*n) n
  have htwo := freeCount_at (2*n) (n+1)
  rw [show 2*(n:ℤ)-((2*n:ℕ):ℤ)=0 by omega] at hzero
  rw [show 2*((n+1:ℕ):ℤ)-((2*n:ℕ):ℤ)=2 by omega] at htwo
  have hs : ((2*n).choose n : ℤ) = ((2*n).choose (n+1) : ℤ) + (catalan n : ℤ) := by
    exact_mod_cast central_split n
  simpa [ballotCount, freeCount_neg (2*n) 2, hzero, htwo] using (sub_eq_of_eq_add' hs)
theorem ballotCount_minus_one (n : ℕ) (y : ℤ) : ballotCount n (-1) y = 0 := by
  unfold ballotCount
  rw [show -y-2-(-1) = -(y-(-1)) by ring, freeCount_neg, sub_self]
theorem ballotCount_zero (h y : ℤ) (hh : 0≤h) (hy : 0≤y) :
    ballotCount 0 h y = if h=y then 1 else 0 := by
  simp only [ballotCount, freeCount_zero]
  have hneg : -y-2-h ≠ 0 := by omega
  have he : y-h=0 ↔ h=y := by omega
  simp only [hneg, if_false, sub_zero, he]
theorem ballotCount_succ (n : ℕ) (h y : ℤ) :
    ballotCount (n+1) h y = ballotCount n (h+1) y + ballotCount n (h-1) y := by
  simp only [ballotCount, freeCount_succ]
  ring_nf
theorem ballot_row_difference (n : ℕ) (h y : ℤ) :
    ballotCount n (h-1) y - ballotCount n (h+1) y =
      freeGradient n (y-h) - freeGradient n (-y-h-2) := by
  simp only [ballotCount, freeGradient_eq]
  ring_nf
theorem reflected_pascal_energy (n : ℕ) (h : ℤ) (S : Finset ℕ) :
    ∑ y ∈ S, (freeGradient n ((y : ℤ)-h)-freeGradient n (-(y : ℤ)-h-2))^2 ≤
      4*(catalan n : ℤ) := by
  let T := (range (n+2)).image (site n)
  have support (t : ℤ) (ht : t ∉ T) : freeGradient n t = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have ne : t ≠ site n j := fun he => ht (Finset.mem_image.mpr ⟨j,hj,he.symm⟩)
    simp [ne]
  have h := reflected_energy_bound S T h (freeGradient n) support
  have energy : ∑ t ∈ T, (freeGradient n t)^2 = 2*(catalan n : ℤ) := by
    rw [Finset.sum_image (fun _ _ _ _ he => site_injective n he)]
    calc _ = ∑ j ∈ range (n+2), (rowDifference n j)^2 := by
           apply Finset.sum_congr rfl
           intro j hj
           rw [freeGradient_site hj]
         _ = _ := pascal_energy n
  rw [energy] at h
  linarith
theorem ballot_energy (n : ℕ) (h : ℤ) (S : Finset ℕ) :
    ∑ y ∈ S, (ballotCount n ((h : ℤ)-1) y - ballotCount n ((h : ℤ)+1) y)^2 ≤
      4*(catalan n : ℤ) := by
  simpa only [ballot_row_difference] using reflected_pascal_energy n h S
theorem freeGradient_neg (n : ℕ) (t : ℤ) : freeGradient n (-t) = -freeGradient n t := by
  simp only [freeGradient_eq]
  rw [show -t+1 = -(t-1) by ring, show -t-1 = -(t+1) by ring, freeCount_neg, freeCount_neg]
  ring
private theorem prefix_gradient (n : ℕ) (y : ℤ) :
    ballotCount n 0 y = -freeGradient n (y+1) := by
  simp only [ballotCount, freeGradient_eq, sub_zero]
  rw [show -y-2 = -(y+1+1) by ring, freeCount_neg, show y+1-1=y by ring]
  ring
theorem prefix_energy (n : ℕ) (S : Finset ℕ) :
    ∑ y ∈ S, (ballotCount n 0 y)^2 ≤ (catalan n : ℤ) := by
  have he := reflected_pascal_energy n (-1) S
  have step (y : ℕ) : (freeGradient n ((y : ℤ)-(-1))-freeGradient n (-(y : ℤ)-(-1)-2))^2 =
      4*(ballotCount n 0 y)^2 := by
    rw [show (y : ℤ)-(-1) = y+1 by ring, show -(y : ℤ)-(-1)-2 = -(y+1) by ring,
      freeGradient_neg, prefix_gradient]
    ring
  simp_rw [step] at he
  rw [← Finset.mul_sum] at he
  linarith
private theorem sum_nonnegative_sites (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) (f : ℤ → ℤ) :
    (∑ y ∈ S.image Int.toNat, f y) = ∑ y ∈ S, f y := by
  rw [Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro y hy
    rw [Int.toNat_of_nonneg (hS y hy)]
  · intro a ha b hb he
    have := congrArg (fun n : ℕ => (n : ℤ)) he
    simpa [Int.toNat_of_nonneg (hS a ha), Int.toNat_of_nonneg (hS b hb)] using this
theorem ballot_energy_int (n : ℕ) (h : ℤ) (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) :
    ∑ y ∈ S, (ballotCount n (h-1) y - ballotCount n (h+1) y)^2 ≤
    4*(catalan n : ℤ) := by
  rw [← sum_nonnegative_sites S hS]
  exact ballot_energy n h _
theorem prefix_energy_int (n : ℕ) (S : Finset ℤ) (hS : ∀ y ∈ S, 0≤y) :
    ∑ y ∈ S, (ballotCount n 0 y)^2 ≤ (catalan n : ℤ) := by
  rw [← sum_nonnegative_sites S hS]
  exact prefix_energy n _
theorem weighted_ballot_convolution (n : ℕ) (H : ℕ × ℕ → Finset ℕ)
    (S : ℕ × ℕ → ℕ → Finset ℕ) :
    ∑ ij ∈ antidiagonal n, ∑ h ∈ H ij, (ballotCount ij.1 0 h)^2 *
        (∑ y ∈ S ij h, (ballotCount ij.2 ((h : ℤ)-1) y-
          ballotCount ij.2 ((h : ℤ)+1) y)^2) ≤ 4*(catalan (n+1) : ℤ) := by
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, 4*(catalan ij.2 : ℤ)*(catalan ij.1 : ℤ) := by
      apply Finset.sum_le_sum
      intro ij _
      calc
        _ ≤ ∑ h ∈ H ij, (4*(catalan ij.2 : ℤ))*(ballotCount ij.1 0 h)^2 := by
          apply Finset.sum_le_sum
          intro h _
          rw [mul_comm (4*_)]
          exact mul_le_mul_of_nonneg_left (ballot_energy ij.2 h _) (sq_nonneg _)
        _ = _ := Finset.mul_sum .. |>.symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (prefix_energy ij.1 _) (by positivity)
    _ = 4 * ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(catalan ij.2 : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring
    _ = _ := by exact_mod_cast congrArg (fun t : ℕ => 4*t) (catalan_succ' n).symm
theorem reflected_catalan_convolution (n : ℕ) (height : ℕ × ℕ → ℕ)
    (sites : ℕ × ℕ → Finset ℕ) :
    ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ) *
        (∑ y ∈ sites ij, (freeGradient ij.2 ((y : ℤ)-height ij)-
          freeGradient ij.2 (-(y : ℤ)-height ij-2))^2) ≤ 4*(catalan (n+1) : ℤ) := by
  calc
    _ ≤ ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(4*(catalan ij.2 : ℤ)) := by
      apply Finset.sum_le_sum
      intro ij _
      exact mul_le_mul_of_nonneg_left (reflected_pascal_energy _ _ _) (by positivity)
    _ = 4 * ∑ ij ∈ antidiagonal n, (catalan ij.1 : ℤ)*(catalan ij.2 : ℤ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ij _
      ring
    _ = _ := by exact_mod_cast congrArg (fun t : ℕ => 4*t) (catalan_succ' n).symm
end Elizalde.Reflection
end

section
namespace Elizalde.Folding
open Elizalde.Reflection
open scoped BigOperators
theorem heat_eq_ballot (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    heat l h y = (ballotCount l h y : ℚ) := by
  induction l generalizing h with
  | zero =>
    rw [ballotCount_zero h y hh hy]
    by_cases e : h=y <;> simp [heat, e]
  | succ l ih =>
    rw [ballotCount_succ]
    have hu : 0 ≤ h+1 := by omega
    by_cases hd : 0 ≤ h-1
    · simp only [heat, if_pos hu, if_pos hd, Finsupp.add_apply, Int.cast_add, ih _ hu, ih _ hd]
    · have hzero : h=0 := by omega
      subst h
      simp [heat, ballotCount_minus_one, ih 1 (by decide)]
theorem rowOrZero_eq_ballot (l : ℕ) (h y : ℤ) (hh : -1 ≤ h) (hy : 0 ≤ y) :
    rowOrZero l h y = (ballotCount l h y : ℚ) := by
  by_cases hpos : 0 ≤ h
  · simp [rowOrZero, hpos, heat_eq_ballot l h y hpos hy]
  · have hneg : h = -1 := by omega
    subst h
    simp [rowOrZero, ballotCount_minus_one]
theorem heat_neg_endpoint (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : y < 0) :
    heat l h y = 0 := by
  induction l generalizing h with
  | zero =>
    have he : h ≠ y := by omega
    simp [heat, he]
  | succ l ih =>
    have hu : 0 ≤ h+1 := by omega
    by_cases hd : 0 ≤ h-1
    · simp only [heat, if_pos hu, if_pos hd, Finsupp.add_apply, ih _ hu, ih _ hd, zero_add]
    · simp only [heat, if_pos hu, if_neg hd, add_zero, ih _ hu]
theorem rowOrZero_neg_endpoint (l : ℕ) (h y : ℤ) (hy : y < 0) :
    rowOrZero l h y = 0 := by
  by_cases hn : 0 ≤ h
  · simpa only [rowOrZero, if_pos hn] using heat_neg_endpoint l h y hn hy
  · simp [rowOrZero, hn]
theorem heat_support_nonneg {l : ℕ} {h y : ℤ} (hh : 0 ≤ h) (hy : y ∈ (heat l h).support) :
    0 ≤ y := by
  by_contra! hn
  exact (Finsupp.mem_support_iff.mp hy) (heat_neg_endpoint l h y hh hn)
theorem heat_symmetric (l : ℕ) (h y : ℤ) (hh : 0 ≤ h) (hy : 0 ≤ y) :
    heat l h y = heat l y h := by
  rw [heat_eq_ballot l h y hh hy, heat_eq_ballot l y h hy hh]
  simp only [ballotCount, show h-y = -(y-h) by ring, freeCount_neg,
    show -h-2-y = -y-2-h by ring]
def halfLineStep (f : ℤ → ℚ) (h : ℤ) : ℚ :=
  (if 0 ≤ h+1 then f (h+1) else 0) + (if 0 ≤ h-1 then f (h-1) else 0)
theorem halfLine_iterate (i : ℕ) (f : ℤ → ℚ) (h : ℤ) :
    (halfLineStep^[i] f) h = rowSum (heat i h) f := by
  induction i generalizing h with
  | zero => simp [heat, rowSum]
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    simp only [halfLineStep, heat, rowSum_add, ih]
    split_ifs <;> simp [rowSum]
theorem rowSum_point (a : Row) (y : ℤ) :
    rowSum a (fun k => if y=k then 1 else 0) = a y := by
  unfold rowSum Finsupp.sum
  by_cases hy : y ∈ a.support
  · rw [Finset.sum_eq_single_of_mem y hy]
    · simp
    · intro j _ hj
      simp [hj.symm]
  · apply Eq.trans _ (Finsupp.notMem_support_iff.mp hy).symm
    apply Finset.sum_eq_zero
    intro j hj
    have he : y ≠ j := fun h => hy (h ▸ hj)
    simp [he]
theorem heat_semigroup (i l : ℕ) (h y : ℤ) :
    heat (i+l) h y = rowSum (heat i h) (fun k => heat l k y) := by
  let f : ℤ → ℚ := fun k => if y=k then 1 else 0
  have hv (m : ℕ) (k : ℤ) : (halfLineStep^[m] f) k = heat m k y :=
    (halfLine_iterate m f k).trans (rowSum_point _ y)
  have hr : halfLineStep^[l] f = fun k => heat l k y := funext (hv l)
  rw [← hv (i+l) h, Function.iterate_add_apply, halfLine_iterate, hr]
theorem prefix_energy_exact (i : ℕ) :
    ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 = (catalan i : ℚ) := by
  calc
    _ = rowSum (heat i 0) (fun h => heat i h 0) := by
      apply Finset.sum_congr rfl
      intro h hh
      change (heat i 0 h)^2 = heat i 0 h * heat i h 0
      rw [heat_symmetric i h 0 (heat_support_nonneg (by decide) hh) (by decide), pow_two]
    _ = heat (i+i) 0 0 := (heat_semigroup i i 0 0).symm
    _ = _ := by
      rw [show i+i=2*i by omega, heat_eq_ballot _ 0 0 (by decide) (by decide), ballotCount_even_origin]
      simp
theorem prefix_energy_le (i : ℕ) :
    ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 ≤ (catalan i : ℚ) :=
  (prefix_energy_exact i).le
theorem suffix_energy_le (l : ℕ) (h : ℤ) (hh : 0 ≤ h) :
    inner (rowOrZero l (h+1)-rowOrZero l (h-1)) (rowOrZero l (h+1)-rowOrZero l (h-1))
      ≤ 4 * (catalan l : ℚ) := by
  let v := rowOrZero l (h+1)-rowOrZero l (h-1)
  have hp (y) (hy : y ∈ v.support) : 0 ≤ y := by
    by_contra! hn
    apply (Finsupp.mem_support_iff.mp hy)
    simp [v, rowOrZero_neg_endpoint l _ _ hn]
  have hb := ballot_energy_int l h v.support hp
  calc
    _ = ∑ y ∈ v.support, ((ballotCount l (h-1) y : ℚ)-(ballotCount l (h+1) y : ℚ))^2 := by
      apply Finset.sum_congr rfl
      intro y hy
      change v y * v y = _
      simp only [v, Finsupp.sub_apply, rowOrZero_eq_ballot l (h+1) y (by omega) (hp y hy),
        rowOrZero_eq_ballot l (h-1) y (by omega) (hp y hy)]
      ring
    _ ≤ _ := by exact_mod_cast hb
theorem totalMarks_le_separation_add (n : ℕ) :
    (totalMarks n : ℚ) ≤ separationTotal n + 4 * (catalan n : ℚ) := by
  cases n with
  | zero => simp [separationTotal]
  | succ n =>
    have h := signed_insertions_energy (n+1)
    change (totalMarks (n+1) : ℚ) - separationTotal (n+1) = _ at h
    have hconv : (∑ i ∈ Finset.range (n+1), (catalan i : ℚ) * catalan (n-i)) =
        (catalan (n+1) : ℚ) := by
      rw [← Fin.sum_univ_eq_sum_range]
      exact_mod_cast (catalan_succ n).symm
    have hu : (totalMarks (n+1) : ℚ) - separationTotal (n+1) ≤ 4 * (catalan (n+1) : ℚ) := by
      rw [h, ← hconv, Finset.mul_sum]
      apply Finset.sum_le_sum
      intro i _
      simp only [Nat.add_sub_cancel]
      calc
        _ ≤ ∑ h ∈ (heat i 0).support, (heat i 0 h)^2 * (4*(catalan (n-i) : ℚ)) := by
          apply Finset.sum_le_sum
          intro y hy
          exact mul_le_mul_of_nonneg_left
            (suffix_energy_le (n-i) y (heat_support_nonneg (by decide) hy)) (sq_nonneg _)
        _ = (∑ h ∈ (heat i 0).support, (heat i 0 h)^2) * (4*(catalan (n-i) : ℚ)) :=
          (Finset.sum_mul ..).symm
        _ ≤ (catalan i : ℚ) * (4 * catalan (n-i)) :=
          mul_le_mul_of_nonneg_right (prefix_energy_le i) (by positivity)
        _ = _ := by ring
    linarith
end Elizalde.Folding
end

section
noncomputable section
namespace Elizalde.Wedge
open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators
def sepTransfer (f : Position → Weight) (v : Position) : Weight :=
  ∑ b : Move, if quadrant (next v b) then
      (if diagonal v ∧ ¬diagonal (next v b) then Polynomial.X else 1) * f (next v b)
    else 0
def walks (n : ℕ) := sepTransfer^[n] acceptDiagonal
theorem value_sepTransfer (f : Position → Weight) :
    value (sepTransfer f) = unweighted (value f) := by
  funext v
  unfold value sepTransfer unweighted
  rw [Polynomial.eval_finsetSum]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all
theorem slope_sepTransfer (f : Position → Weight) :
    Folding.slope (sepTransfer f) = unweighted (Folding.slope f) + insertSeparation (value f) := by
  funext v
  simp only [Folding.slope, sepTransfer, Polynomial.derivative_sum, Polynomial.eval_finsetSum,
    unweighted, Pi.add_apply, insertSeparation, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all [value, Polynomial.derivative_mul, add_comm]
theorem walks_value (n : ℕ) :
    value (walks n) = unweighted^[n] diagonalIndicator := by
  induction n with
  | zero => exact value_acceptDiagonal
  | succ n ih =>
    rw [walks, Function.iterate_succ_apply']
    change value (sepTransfer (walks n)) = _
    rw [value_sepTransfer, ih, Function.iterate_succ_apply']
theorem walks_value_origin (n : ℕ) : (walks n (0,0)).eval 1 = (catalan n : ℚ) := by
  change value (walks n) (0,0) = _
  rw [walks_value, kernel_as_inner]
  exact (show Folding.inner (heat n 0) (heat n 0) =
    ∑ h ∈ (heat n 0).support, (heat n 0 h)^2 by simp [Folding.inner, Finsupp.sum, pow_two]).trans
    (prefix_energy_exact n)
theorem walks_slope_origin (n : ℕ) :
    (walks n (0,0)).derivative.eval 1 = separationTotal n := by
  have hm (k : ℕ) : Folding.slope (walks k) =
      ∑ i ∈ Finset.range k, unweighted^[i] (insertSeparation
        (unweighted^[k-1-i] diagonalIndicator)) := by
    induction k with
    | zero => simpa [walks] using slope_acceptDiagonal
    | succ k ih =>
      rw [walks, Function.iterate_succ_apply']
      change Folding.slope (sepTransfer (walks k)) = _
      rw [slope_sepTransfer, ih, unweighted_sum, walks_value, Finset.sum_range_succ']
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [Function.iterate_succ_apply']
      have hi : k+1-1-(i+1) = k-1-i := by omega
      rw [hi]
  simpa [Folding.slope, separationTotal, Finset.sum_apply] using congrFun (hm n) (0,0)
end Elizalde.Wedge
end
end

section
open Finset Polynomial
open Elizalde.Reflection
noncomputable section
namespace Elizalde.OneDim
abbrev Family := ℕ → Polynomial ℚ
def step (f : Family) : Family
  | 0 => 2*X*f 1
  | h+1 => f h + f (h+2)
def one : Family := fun _ => 1
def atZero : Family := fun h => if h=0 then 1 else 0
def A (m : ℕ) : Polynomial ℚ := (step^[m] one) 0
def B (m : ℕ) : Polynomial ℚ := (step^[m] atZero) 0
private theorem step_linear (a b : Polynomial ℚ) (f g : Family) :
    step (fun h => a*f h+b*g h) = fun h => a*step f h+b*step g h := by
  funext h
  cases h <;> simp only [step] <;> ring
private theorem iterate_linear (m : ℕ) (a b : Polynomial ℚ) (f g : Family) :
    (step^[m] (fun h => a*f h+b*g h)) = fun h => a*(step^[m] f) h+b*(step^[m] g) h := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', ih, step_linear, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
theorem A_succ (m : ℕ) : A (m+1) = 2*A m + 2*(X-1)*B m := by
  have ht : step one = fun h => 2*one h + 2*(X-1)*atZero h := by
    funext h
    cases h <;> simp [step, one, atZero] <;> ring
  unfold A B
  rw [Function.iterate_succ_apply, ht, iterate_linear]
theorem A_eval (m : ℕ) : (A m).eval 1 = 2^m := by
  induction m with
  | zero => simp [A, one]
  | succ m ih => simp [A_succ, ih, pow_succ, mul_comm]
theorem A_derivative_succ (m : ℕ) :
    (A (m+1)).derivative.eval 1 = 2*(A m).derivative.eval 1 + 2*(B m).eval 1 := by
  simp [A_succ, Polynomial.derivative_mul]
theorem freeCount_gt (n : ℕ) (t : ℤ) (ht : n<t) : freeCount n t = 0 := by
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range_succ_iff.mp hj
  simp [show t ≠ 2*(j:ℤ)-n by omega]
def ray (n : ℕ) (h : ℤ) : ℤ :=
  ∑ j ∈ range (n+1), freeCount n (h+2*((j:ℤ)+1))
private theorem ray_last (n : ℕ) (h : ℤ) (hh : -1≤h) :
    freeCount n (h+2*(((n+1:ℕ):ℤ)+1))=0 := freeCount_gt _ _ (by omega)
theorem ray_succ (n : ℕ) (h : ℤ) (hh : 0≤h) :
    ray (n+1) h = ray n (h+1) + ray n (h-1) := by
  unfold ray
  rw [Finset.sum_range_succ, freeCount_gt (n+1) _ (by omega), add_zero,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [freeCount_succ]
  ring_nf
private theorem ray_boundary (n : ℕ) : ray n (-1) = freeCount n 1 + ray n 1 := by
  let u (j : ℕ) := freeCount n (-1+2*((j:ℤ)+1))
  have shift := Finset.sum_range_succ' u (n+1)
  rw [Finset.sum_range_succ] at shift
  have last : u (n+1)=0 := ray_last n (-1) (by decide)
  have first : u 0=freeCount n 1 := by simp [u]
  rw [last, add_zero, first] at shift
  have hs : ray n 1 = ∑ j ∈ range (n+1), u (j+1) := by
    apply Finset.sum_congr rfl
    intro j _
    dsimp [u]
    ring_nf
  change ∑ j ∈ range (n+1), u j = _
  rw [hs, add_comm (freeCount n 1)]
  exact shift
theorem B_row_eval (m h : ℕ) :
    ((step^[m] atZero) h).eval 1 = (freeCount m h : ℚ) := by
  induction m generalizing h with
  | zero =>
    by_cases he : h=0 <;> simp [atZero, freeCount_zero, he]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h with
    | zero => simp [step, ih, freeCount_succ, freeCount_neg m 1]; ring
    | succ h =>
      simp only [step, Polynomial.eval_add, ih, freeCount_succ]
      push_cast
      ring_nf
theorem B_row_derivative (m h : ℕ) :
    ((step^[m] atZero) h).derivative.eval 1 = (2*(ray m h) : ℤ) := by
  induction m generalizing h with
  | zero =>
    have hz : ray 0 h = 0 := by
      simp [ray, freeCount_gt 0 _ (by omega : (0:ℤ) < (h:ℤ)+2)]
    rw [hz]
    by_cases he : h=0 <;> simp [atZero, he]
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    cases h with
    | zero =>
      simp [step, Polynomial.derivative_mul, B_row_eval, ih, ray_succ m 0 (by decide), ray_boundary]
      ring
    | succ h =>
      rw [ray_succ m (↑(h+1) : ℤ) (by positivity)]
      simp only [step, map_add, eval_add, ih]
      push_cast
      ring_nf
private theorem even_at_odd (k : ℕ) (j : ℤ) : freeCount (2*k+1) (2*j)=0 := by
  apply Finset.sum_eq_zero
  intro i _
  rw [if_neg (show 2*j ≠ 2*(i:ℤ)-((2*k+1:ℕ):ℤ) by omega)]
theorem B_eval_odd (k : ℕ) : (B (2*k+1)).eval 1=0 := by
  rw [B, B_row_eval]
  simpa using congrArg (fun t : ℤ => (t:ℚ)) (even_at_odd k 0)
theorem B_eval_even (k : ℕ) : (B (2*k)).eval 1=(k.centralBinom : ℚ) := by
  rw [B, B_row_eval, Nat.centralBinom_eq_two_mul_choose]
  have he := freeCount_at (2*k) k
  rw [show 2*(k:ℤ)-((2*k:ℕ):ℤ)=0 by omega] at he
  exact_mod_cast he
theorem B_derivative_odd (k : ℕ) : (B (2*k+1)).derivative.eval 1=0 := by
  rw [B, B_row_derivative]
  have hz : ray (2*k+1) 0 = 0 := by simp [ray, even_at_odd]
  simp [hz]
private theorem ray_even_sum (k : ℕ) :
    ray (2*k) 0 = ∑ j ∈ range k, ((2*k).choose (k+1+j) : ℤ) := by
  let f (j : ℕ) : ℤ := (2*k).choose (k+1+j)
  calc
    ray (2*k) 0 = ∑ j ∈ range (2*k+1), f j := by
      apply Finset.sum_congr rfl
      intro j _
      have he := freeCount_at (2*k) (k+1+j)
      rw [show 2*((k+1+j:ℕ):ℤ)-((2*k:ℕ):ℤ)=0+2*((j:ℤ)+1) by omega] at he
      exact he
    _ = ∑ j ∈ range k, f j := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj
      have hj' : k≤j := by simpa using hj
      simp [f, Nat.choose_eq_zero_of_lt (by omega : 2*k<k+1+j)]
private theorem twice_ray_even (k : ℕ) : 2*ray (2*k) 0 = 4^k-(k.centralBinom:ℤ) := by
  rw [ray_even_sum, Nat.centralBinom_eq_two_mul_choose]
  let f (j : ℕ) : ℤ := (2*k).choose j
  have hsum : ∑ j ∈ range (2*k+1), f j = 4^k := by
    have ht : ∑ j ∈ range (2*k+1), f j = (2:ℤ)^(2*k) := by
      dsimp [f]
      exact_mod_cast Nat.sum_range_choose (2*k)
    rw [ht, pow_mul]
    norm_num
  have heq : (∑ j ∈ range k, f j) = ∑ j ∈ range k, f (k+1+j) := by
    rw [← Finset.sum_range_reflect f k]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    dsimp [f]
    exact_mod_cast Nat.choose_symm_of_eq_add (by omega : 2*k=(k-1-j)+(k+1+j))
  rw [show 2*k+1=(k+1)+k by omega, Finset.sum_range_add, Finset.sum_range_succ] at hsum
  change 2*(∑ j ∈ range k, f (k+1+j)) = 4^k-f k
  linarith
theorem B_derivative_even (k : ℕ) :
    (B (2*k)).derivative.eval 1 = 4^k-(k.centralBinom:ℚ) := by
  rw [B, B_row_derivative]
  exact_mod_cast twice_ray_even k
theorem A_derivative_even (k : ℕ) :
    (A (2*k)).derivative.eval 1 = 2*(k:ℚ)*k.centralBinom := by
  induction k with
  | zero => simp [A, one]
  | succ k ih =>
    have hratio : ((k:ℚ)+1)*(k+1).centralBinom=2*(2*(k:ℚ)+1)*k.centralBinom := by
      exact_mod_cast Nat.succ_mul_centralBinom_succ k
    rw [show 2*(k+1)=2*k+1+1 by omega, A_derivative_succ, B_eval_odd,
      A_derivative_succ, B_eval_even, ih]
    push_cast
    linarith
theorem A_derivative_odd (k : ℕ) :
    (A (2*k+1)).derivative.eval 1 = 2*(2*(k:ℚ)+1)*k.centralBinom := by
  rw [A_derivative_succ, B_eval_even, A_derivative_even]
  ring
theorem A_derivative_two_step (m : ℕ) :
    (A (m+2)).derivative.eval 1-4*(A m).derivative.eval 1 =
      4*(B m).eval 1+2*(B (m+1)).eval 1 := by
  rw [A_derivative_succ, A_derivative_succ]
  ring
private theorem central_difference (k : ℕ) :
    4*(k.centralBinom:ℚ)-((k+1).centralBinom:ℚ) = 2*(catalan k:ℚ) := by
  have hratio : ((k:ℚ)+1)*(k+1).centralBinom=2*(2*(k:ℚ)+1)*k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  have hc : ((k:ℚ)+1)*(catalan k:ℚ)=k.centralBinom := by
    exact_mod_cast succ_mul_catalan_eq_centralBinom k
  apply (mul_right_inj' (show (k:ℚ)+1≠0 by positivity)).mp
  nlinarith only [hratio, hc]
theorem B_eval_two_step_even (k : ℕ) :
    (B (2*k+2)).eval 1-4*(B (2*k)).eval 1 = -2*(catalan k:ℚ) := by
  rw [show 2*k+2=2*(k+1) by omega, B_eval_even, B_eval_even]
  linarith only [central_difference k]
theorem B_derivative_two_step_even (k : ℕ) :
    (B (2*k+2)).derivative.eval 1-4*(B (2*k)).derivative.eval 1 = 2*(catalan k:ℚ) := by
  rw [show 2*k+2=2*(k+1) by omega, B_derivative_even, B_derivative_even, pow_succ]
  linarith only [central_difference k]
end Elizalde.OneDim
end
end

section
namespace Elizalde.SeparationSums
open Finset
private theorem choose_ratio (a b : ℕ) : (((a+b).choose a : ℕ) : ℚ) =
    ((a+b).factorial : ℚ) / (a.factorial*b.factorial) := by
  apply (eq_div_iff (by positivity)).mpr
  have h := Nat.choose_mul_factorial_mul_factorial (n := a+b) (k := a) (by omega)
  rw [show a+b-a=b by omega] at h
  rw [← mul_assoc]
  exact_mod_cast h
theorem paired_binomials (a b : ℕ) :
    (((2*(a+b)).choose (2*a) : ℕ) : ℚ) * ((2*a).choose a : ℕ) * ((2*b).choose b : ℕ) =
      ((2*(a+b)).choose (a+b) : ℕ) * (((a+b).choose a : ℕ) : ℚ)^2 := by
  have h₀ := choose_ratio (2*a) (2*b)
  have h₁ := choose_ratio a a
  have h₂ := choose_ratio b b
  have h₃ := choose_ratio (a+b) (a+b)
  rw [← Nat.mul_add] at h₀
  rw [← two_mul] at h₁ h₂ h₃
  rw [h₀, h₁, h₂, h₃, choose_ratio]
  field_simp
private theorem next_row (a b : ℕ) : (((a+b).choose a : ℕ) : ℚ) *
    ((a+b : ℕ)+1 : ℚ) / (b+1 : ℚ) = ((a+b+1).choose a : ℕ) := by
  apply (div_eq_iff (by positivity)).mpr
  have h := Nat.choose_mul_succ_eq (a+b) a
  rw [show a+b+1-a = b+1 by omega] at h
  exact_mod_cast h
theorem odd_sum (t : ℕ) :
    (∑ p ∈ antidiagonal t, (((2*t).choose (2*p.1) : ℕ) : ℚ) *
      ((2*p.1).choose p.1 : ℕ) * ((2*p.2).choose p.2 : ℕ) *
      (t+1 : ℚ)/(p.2+1 : ℚ)) =
      ((2*t).choose t : ℕ) * (((2*t+1).choose t : ℕ) : ℚ) := by
  have hv := Nat.add_choose_eq (t+1) t t
  rw [show t+1+t=2*t+1 by omega] at hv
  rw [hv, Nat.cast_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hh : a+b=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  subst t
  push_cast
  rw [paired_binomials, ← next_row a b, ← Nat.choose_symm_add (a := a) (b := b)]
  push_cast
  ring
theorem even_sum (u : ℕ) :
    (∑ p ∈ antidiagonal u, (((u.choose p.1 : ℕ) : ℚ)^2 /
      ((p.1+1 : ℚ)*(p.2+1 : ℚ)))) =
      (((2*(u+1)).choose u : ℕ) : ℚ)/(u+1 : ℚ)^2 := by
  have hv := Nat.add_choose_eq (u+1) (u+1) u
  rw [← two_mul] at hv
  rw [hv, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hh : a+b=u := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
  subst u
  push_cast
  have hn := next_row b a
  rw [Nat.add_comm b a] at hn
  rw [← next_row a b, ← hn, ← Nat.choose_symm_add (a := a) (b := b)]
  push_cast
  field_simp
end Elizalde.SeparationSums
end

section
noncomputable section
open Finset Polynomial Elizalde.OneDim
namespace Elizalde.SeparationMoment
def kernel (m k : ℕ) : Polynomial ℚ := A (m+2)*B k-A m*B (k+2)
private def jet : Polynomial ℚ →ₗ[ℚ] ℚ :=
  (Polynomial.leval 1).comp Polynomial.derivative + Polynomial.leval 1
private theorem jet_apply (p : Polynomial ℚ) : jet p = p.derivative.eval 1+p.eval 1 := rfl
private theorem jet_nat_mul (n : ℕ) (p : Polynomial ℚ) :
    jet ((n : Polynomial ℚ)*p) = n*jet p := by
  simp [jet_apply, Polynomial.derivative_mul, mul_add]
private theorem jet_odd (m j : ℕ) : jet (kernel m (2*j+1))=0 := by
  rw [jet_apply, kernel, show 2*j+1+2=2*(j+1)+1 by omega]
  simp [Polynomial.derivative_mul, B_eval_odd, B_derivative_odd]
private theorem jet_even (m j : ℕ) : jet (kernel m (2*j)) =
    (4*(B m).eval 1+2*(B (m+1)).eval 1)*(j.centralBinom :ℚ) +
      2*(A m).derivative.eval 1*(catalan j:ℚ) := by
  have ha : (A (m+2)).eval 1 = 4*(A m).eval 1 := by
    rw [A_eval, A_eval, pow_add]
    ring
  have ham := sub_eq_iff_eq_add.mp (A_derivative_two_step m)
  have hb := sub_eq_iff_eq_add.mp (B_eval_two_step_even j)
  have hbm := sub_eq_iff_eq_add.mp (B_derivative_two_step_even j)
  rw [jet_apply, kernel]
  simp only [map_sub, Polynomial.derivative_mul, eval_add, eval_sub, eval_mul]
  rw [ha, ham, hb, hbm, B_eval_even]
  ring
private theorem halve (n e : ℕ) (he : e≤1) (f : ℕ → ℕ → ℚ)
    (hodd : ∀ i j, f i (2*j+1)=0) :
    (∑ p ∈ antidiagonal (2*n+e), f p.1 p.2) =
    ∑ p ∈ antidiagonal n, f (2*p.1+e) (2*p.2) := by
  let g (p : ℕ × ℕ) := (2*p.1+e,2*p.2)
  have hg : Function.Injective g := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    dsimp [g] at h₁ h₂
    congr 1 <;> omega
  have sub : (antidiagonal n).image g ⊆ antidiagonal (2*n+e) := by
    intro p h
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := Finset.mem_image.mp h
    have hh : a+b=n := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    apply Finset.HasAntidiagonal.mem_antidiagonal.mpr
    dsimp [g]
    omega
  calc _ = ∑ p ∈ (antidiagonal n).image g, f p.1 p.2 := by
         symm
         apply Finset.sum_subset sub
         rintro ⟨a,b⟩ hh hn
         have hab : a+b=2*n+e := Finset.HasAntidiagonal.mem_antidiagonal.mp hh
         by_cases hb : b%2=0
         · exfalso
           apply hn
           apply Finset.mem_image.mpr
           refine ⟨(a/2,b/2), Finset.HasAntidiagonal.mem_antidiagonal.mpr (by change a/2+b/2=n; omega), ?_⟩
           dsimp [g]
           congr 1 <;> omega
         · rw [show b=2*(b/2)+1 by omega]
           exact hodd _ _
       _ = _ := Finset.sum_image (fun _ _ _ _ h => hg h)
def Identity (D : ℕ → Polynomial ℚ) : Prop :=
  ∀ n, 2*X*D (n+1) = ∑ p ∈ antidiagonal n,
    ((n.choose p.1 : ℕ) : Polynomial ℚ) * (A (p.1+2)*B p.2 - A p.1*B (p.2+2))
private theorem differentiated {D : ℕ → Polynomial ℚ} (hd : Identity D) (n : ℕ) :
    2*((D (n+1)).derivative.eval 1+2*(D (n+1)).eval 1) =
      ∑ p ∈ antidiagonal n, (n.choose p.1 : ℚ)*jet (kernel p.1 p.2) := by
  have h := congrArg jet (hd n)
  rw [map_sum] at h
  simp only [jet_nat_mul] at h
  unfold kernel
  rw [← h, jet_apply]
  simp [Polynomial.derivative_mul]
  ring
private theorem cat_frac (j : ℕ) : (catalan j:ℚ) = (j.centralBinom:ℚ)/(j+1:ℚ) := by
  apply (eq_div_iff (by positivity)).mpr
  rw [mul_comm]
  exact_mod_cast succ_mul_catalan_eq_centralBinom j
theorem moment_odd {D : ℕ → Polynomial ℚ} (hd : Identity D) (t : ℕ) :
    (D (2*t+1)).derivative.eval 1+2*(D (2*t+1)).eval 1 =
      2*(t.centralBinom:ℚ)*((2*t+1).choose t :ℚ) := by
  have h := differentiated hd (2*t)
  have pair := halve t 0 (by decide)
    (fun i j => ((2*t).choose i :ℚ)*jet (kernel i j)) (by intro i j; simp [jet_odd])
  simp only [Nat.add_zero] at pair
  rw [pair] at h
  have weight (p : ℕ × ℕ) (hp : p ∈ antidiagonal t) :
      (((2*t).choose (2*p.1) : ℚ)*jet (kernel (2*p.1) (2*p.2))) =
       4*((((2*t).choose (2*p.1) :ℚ)*((2*p.1).choose p.1:ℚ)*
          ((2*p.2).choose p.2:ℚ)*(t+1:ℚ)/(p.2+1:ℚ))) := by
    have ht : p.1+p.2=t := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    rw [← ht, jet_even, B_eval_even, B_eval_odd, A_derivative_even, cat_frac]
    push_cast
    simp only [Nat.centralBinom_eq_two_mul_choose]
    field_simp
    ring
  rw [Finset.sum_congr rfl weight, ← Finset.mul_sum, SeparationSums.odd_sum] at h
  rw [Nat.centralBinom_eq_two_mul_choose]
  linarith
private theorem even_weight (u a b : ℕ) (hu : a+b=u) :
    (((2*u+1).choose (2*a+1):ℚ)*jet (kernel (2*a+1) (2*b))) =
    (4*(2*(u:ℚ)+1)*(u+2:ℚ)*u.centralBinom) *
      ((u.choose a :ℚ)^2/((a+1:ℚ)*(b+1:ℚ))) := by
  have hch : ((2*u+1).choose (2*a+1):ℚ)*(2*(a:ℚ)+1) =
      (2*(u:ℚ)+1)*((2*u).choose (2*a):ℚ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq (2*u) (2*a)).symm
  have hc : ((a:ℚ)+1)*(a+1).centralBinom=2*(2*(a:ℚ)+1)*a.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ a
  have hcn : (((a+1).centralBinom:ℕ):ℚ)=2*(2*(a:ℚ)+1)*a.centralBinom/(a+1:ℚ) := by
    apply (eq_div_iff (by positivity)).mpr
    simpa [mul_comm] using hc
  have hp := SeparationSums.paired_binomials a b
  rw [hu] at hp
  rw [jet_even, B_eval_odd, show 2*a+1+1=2*(a+1) by omega,
    B_eval_even, A_derivative_odd, cat_frac, hcn]
  simp only [Nat.centralBinom_eq_two_mul_choose]
  have he : (u:ℚ) = (a:ℚ)+b := by exact_mod_cast hu.symm
  field_simp
  linear_combination (norm := ring_nf)
    4*((b:ℚ)+1+a+1)*((2*b).choose b:ℚ)*((2*a).choose a:ℚ)*hch +
      4*(2*(u:ℚ)+1)*((b:ℚ)+1+a+1)*hp -
      4*(2*(u:ℚ)+1)*((2*u).choose u:ℚ)*((u.choose a:ℚ)^2)*he
theorem moment_even_succ {D : ℕ → Polynomial ℚ} (hd : Identity D) (u : ℕ) :
    (D (2*(u+1))).derivative.eval 1+2*(D (2*(u+1))).eval 1 =
      (((u+1).centralBinom :ℚ))^2 := by
  have h := differentiated hd (2*u+1)
  have pair := halve u 1 (by decide)
    (fun i j => ((2*u+1).choose i:ℚ)*jet (kernel i j)) (by intro i j; simp [jet_odd])
  rw [pair, show 2*u+1+1=2*(u+1) by omega] at h
  rw [Finset.sum_congr rfl (fun p hp => even_weight u p.1 p.2 (Finset.HasAntidiagonal.mem_antidiagonal.mp hp)),
    ← Finset.mul_sum, SeparationSums.even_sum] at h
  have hr : ((u:ℚ)+1)*(u+1).centralBinom = 2*(2*(u:ℚ)+1)*u.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ u
  have hc : ((2*(u+1)).choose u:ℚ)*((u:ℚ)+2) = ((u:ℚ)+1)*(u+1).centralBinom := by
    have h' := Nat.add_one_mul_choose_eq (2*u+1) u
    have h'' := Nat.choose_mul_succ_eq (2*u+1) u
    rw [show 2*u+1+1=2*(u+1) by omega] at h' h''
    rw [show 2*(u+1)-u=u+2 by omega] at h''
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact_mod_cast (show (2*(u+1)).choose u*(u+2)=(u+1)*(2*(u+1)).choose (u+1) by
      nlinarith only [h', h''])
  field_simp at h
  have hp : ((u:ℚ)+1)^2 ≠ 0 := by positivity
  apply (mul_right_inj' hp).mp
  linear_combination (norm := ring_nf) h/2 +
    (u+1:ℚ)*(u+1).centralBinom*hc - ((2*(u+1)).choose u:ℚ)*(u+2:ℚ)*hr
theorem moment_even {D : ℕ → Polynomial ℚ} (hd : Identity D) (t : ℕ) (ht : 1≤t) :
    (D (2*t)).derivative.eval 1+2*(D (2*t)).eval 1 = (t.centralBinom :ℚ)^2 := by
  cases t with
  | zero => omega
  | succ u => exact moment_even_succ hd u
end Elizalde.SeparationMoment
end
end

section
namespace Elizalde.CentralBounds
noncomputable section
def mass (t : ℕ) : ℝ := (t.centralBinom : ℝ) / 4^t
theorem mass_nonneg (t : ℕ) : 0 ≤ mass t := by unfold mass; positivity
theorem mass_succ (t : ℕ) :
    mass (t+1) = ((2*(t : ℝ)+1)/(2*(t+1))) * mass t := by
  have h : ((t : ℝ)+1) * ((t+1).centralBinom : ℝ) =
      2 * (2*(t : ℝ)+1) * (t.centralBinom : ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ t
  unfold mass
  rw [pow_succ]
  field_simp
  linear_combination 2 * h
theorem wallis_upper (t : ℕ) : ((t : ℝ)+1) * mass t^2 ≤ 1 := by
  induction t with
  | zero => norm_num [mass, Nat.centralBinom_zero]
  | succ t ih =>
    rw [mass_succ, Nat.cast_succ, mul_pow, div_pow]
    calc
      _ ≤ ((t : ℝ)+1) * mass t^2 := by
        rw [← mul_assoc]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith
      _ ≤ 1 := ih
theorem wallis_lower (t : ℕ) (ht : 1 ≤ t) : 1/4 ≤ (t : ℝ) * mass t^2 := by
  induction t, ht using Nat.le_induction with
  | base => norm_num [mass, Nat.centralBinom, Nat.choose]
  | succ t ht ih =>
    rw [mass_succ, Nat.cast_succ, mul_pow, div_pow]
    apply ih.trans
    rw [← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
    nlinarith
def evenMass (t : ℕ) : ℝ := mass t^2
def oddMass (t : ℕ) : ℝ := (2*(t : ℝ)+1)/(2*((t : ℝ)+1)) * mass t^2
theorem even_bounds (t : ℕ) (ht : 1 ≤ t) :
    1/2 ≤ (2*(t : ℝ)) * evenMass t ∧ (2*(t : ℝ)) * evenMass t ≤ 2 := by
  unfold evenMass
  constructor <;> nlinarith [wallis_lower t ht, wallis_upper t, sq_nonneg (mass t)]
theorem odd_bounds (t : ℕ) :
    1/2 ≤ (2*(t : ℝ)+1) * oddMass t ∧ (2*(t : ℝ)+1) * oddMass t ≤ 2 := by
  cases t with
  | zero => norm_num [oddMass, mass, Nat.centralBinom_zero]
  | succ t =>
    let u : ℝ := (t+1 : ℕ)
    have hu : 0 ≤ u := by dsimp [u]; positivity
    have hlo := wallis_lower (t+1) (by omega)
    have hhi := wallis_upper (t+1)
    change 1/4 ≤ u * mass (t+1)^2 at hlo
    change (u+1) * mass (t+1)^2 ≤ 1 at hhi
    change 1/2 ≤ (2*u+1) * ((2*u+1)/(2*(u+1)) * _) ∧
      (2*u+1) * ((2*u+1)/(2*(u+1)) * _) ≤ 2
    have hc : 2*u ≤ (2*u+1) * ((2*u+1)/(2*(u+1))) := by
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have hd : (2*u+1) * ((2*u+1)/(2*(u+1))) ≤ 2*(u+1) := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
      nlinarith
    rw [← mul_assoc]
    constructor
    · exact le_trans (by linarith [hlo] : 1/2 ≤ 2*u * mass (t+1)^2)
        (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
    · exact le_trans (mul_le_mul_of_nonneg_right hd (sq_nonneg _))
        (by linarith [hhi] : 2*(u+1)*mass (t+1)^2 ≤ 2)
theorem catalan_mass (n : ℕ) :
    ((n : ℝ)+1) * ((catalan n : ℝ)/4^n) = mass n := by
  rw [← mul_div_assoc, mass]
  congr 1
  exact_mod_cast succ_mul_catalan_eq_centralBinom n
theorem catalan_error (n : ℕ) (h : 64 ≤ n) :
    (n : ℝ) * ((catalan n : ℝ)/4^n) ≤ 1/8 := by
  have hn : (64 : ℝ) ≤ n := by exact_mod_cast h
  have hw := wallis_upper n
  have hs : 0 ≤ mass n^2 := sq_nonneg _
  have hb : 64 * mass n^2 ≤ 1 := by nlinarith [mul_nonneg (by linarith : 0 ≤ (n : ℝ)+1-64) hs]
  have hm : mass n ≤ 1/8 := by nlinarith [sq_nonneg (mass n-1/8)]
  have hp : (0 : ℝ) ≤ (catalan n : ℝ)/4^n := by positivity
  nlinarith [catalan_mass n]
end
end Elizalde.CentralBounds
end

section
namespace Elizalde.MarkedBounds
open Filter Set
open scoped Topology
theorem log_bounds {b : ℕ → ℝ} {c C x : ℝ} (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k + 1 : ℝ) ≤ b k ∧ b k ≤ C / (k + 1 : ℝ))
    (hx : 0 < x) (hx' : x < 1) :
    c * (-Real.log (1-x)) ≤ ∑' k : ℕ, b k * x^(k+1) ∧
    (∑' k : ℕ, b k * x^(k+1)) ≤ C * (-Real.log (1-x)) := by
  have hs := Real.hasSum_pow_div_log_of_abs_lt_one (abs_of_pos hx ▸ hx')
  have hlow (k : ℕ) : c * (x^(k+1) / (k+1 : ℝ)) ≤ b k * x^(k+1) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hb k).1 (pow_nonneg hx.le (k+1))
  have hhigh (k : ℕ) : b k * x^(k+1) ≤ C * (x^(k+1) / (k+1 : ℝ)) := by
    simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
      mul_le_mul_of_nonneg_right (hb k).2 (pow_nonneg hx.le (k+1))
  have hnonneg (k : ℕ) : 0 ≤ b k * x^(k+1) :=
    le_trans (by positivity) (hlow k)
  have hsum := Summable.of_nonneg_of_le hnonneg hhigh (hs.mul_left C).summable
  constructor
  · rw [← (hs.mul_left c).tsum_eq]
    exact (hs.mul_left c).summable.tsum_le_tsum hlow hsum
  · rw [← (hs.mul_left C).tsum_eq]
    exact hsum.tsum_le_tsum hhigh (hs.mul_left C).summable
theorem mul_abs_log_pow (j : ℕ) :
    Tendsto (fun y : ℝ => y * |Real.log y| ^ j) (𝓝[>] 0) (𝓝 0) := by
  have h := (isLittleO_abs_log_rpow_rpow_nhdsGT_zero (j : ℝ)
    (show (-1 : ℝ) < 0 by norm_num)).tendsto_div_nhds_zero
  simpa [Real.rpow_natCast, Real.rpow_neg_one, div_inv_eq_mul, mul_comm] using h
theorem marked_singularity {b : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k + 1 : ℝ) ≤ b k ∧ b k ≤ C / (k + 1 : ℝ)) :
    let f := fun z : ℝ => ∑' k : ℕ, b k * (4*z)^(k+1)
    Tendsto f (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z - 1/4) * (f z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  intro f
  have hmem : ∀ᶠ z : ℝ in 𝓝[<] (1/4 : ℝ), z ∈ Ioo 0 (1/4 : ℝ) :=
    Ioo_mem_nhdsLT (by norm_num)
  have hy : Tendsto (fun z : ℝ => 1 - 4*z) (𝓝[<] (1/4 : ℝ)) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Tendsto (fun z : ℝ => 1 - 4*z) (𝓝 (1/4 : ℝ)) (𝓝 (1-4*(1/4 : ℝ))) :=
        (by fun_prop : Continuous (fun z : ℝ => 1 - 4*z)).continuousAt
      simpa using ht.mono_left nhdsWithin_le_nhds
    · filter_upwards [hmem] with z hz
      change 0 < 1 - 4*z
      linarith [hz.2]
  have hh : ∀ᶠ z : ℝ in 𝓝[<] (1/4 : ℝ),
      c * (-Real.log (1-4*z)) ≤ f z ∧ f z ≤ C * (-Real.log (1-4*z)) := by
    filter_upwards [hmem] with z hz
    exact log_bounds hc hb (by linarith [hz.1]) (by linarith [hz.2])
  have hbig : Tendsto f (𝓝[<] (1/4 : ℝ)) atTop :=
    tendsto_atTop_mono' _ (hh.mono fun _ h => h.1)
      ((tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hy)).const_mul_atTop hc)
  refine ⟨hbig, fun j => ?_⟩
  have hC : 0 ≤ C := by
    have hk := (hb 0).1.trans (hb 0).2
    simp at hk
    linarith
  have hu : Tendsto (fun z : ℝ => (1-4*z) * |Real.log (1-4*z)| ^ j * C^j)
      (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
    simpa [Function.comp_def] using ((mul_abs_log_pow j).comp hy).mul_const (C^j)
  have hsq : Tendsto (fun z : ℝ => (1-4*z) * (f z)^j)
      (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [hmem, hbig.eventually_ge_atTop 0] with z hz hf
      exact mul_nonneg (by linarith [hz.2]) (pow_nonneg hf _)
    · filter_upwards [hmem, hh, hbig.eventually_ge_atTop 0] with z hz h hf
      have hlog : -Real.log (1-4*z) ≤ |Real.log (1-4*z)| := neg_le_abs _
      have ha := pow_le_pow_left₀ hf (h.2.trans (mul_le_mul_of_nonneg_left hlog hC)) j
      rw [mul_pow] at ha
      calc
        _ ≤ (1-4*z) * (C^j * |Real.log (1-4*z)|^j) :=
          mul_le_mul_of_nonneg_left ha (by linarith [hz.2])
        _ = _ := by ring
  convert hsq.const_mul (-1/4 : ℝ) using 1
  · ext z
    ring
  · ring
theorem counts_singularity {a : ℕ → ℝ} {c C : ℝ} (ha : a 0 = 0) (hc : 0 < c)
    (hb : ∀ k : ℕ, c / (k+1 : ℝ) ≤ a (k+1) / 4^(k+1) ∧
      a (k+1) / 4^(k+1) ≤ C / (k+1 : ℝ)) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  intro g
  let b := fun k : ℕ => a (k+1) / 4^(k+1)
  let f := fun z : ℝ => ∑' k : ℕ, b k * (4*z)^(k+1)
  have hf := marked_singularity (b := b) hc hb
  change Tendsto f _ _ ∧ ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (f z)^j) _ _ at hf
  have heq : g =ᶠ[𝓝[<] (1/4 : ℝ)] f := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1/4 by norm_num)] with z hz
    have hx : |4*z| < 1 := by rw [abs_of_pos (by linarith [hz.1])]; linarith [hz.2]
    have hn (k : ℕ) : b k * (4*z)^(k+1) = a (k+1) * z^(k+1) := by
      dsimp [b]
      rw [mul_pow]
      field_simp
    have hs := (Real.hasSum_pow_div_log_of_abs_lt_one hx).mul_left C
    have hpos (k : ℕ) : 0 ≤ b k := (by positivity : 0 ≤ c / (k+1 : ℝ)).trans (hb k).1
    have hsum : Summable (fun k : ℕ => b k * (4*z)^(k+1)) := by
      apply Summable.of_nonneg_of_le (fun k => mul_nonneg (hpos k) (pow_nonneg (by linarith [hz.1]) _)) _ hs.summable
      intro k
      simpa [b, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using
        mul_le_mul_of_nonneg_right (hb k).2 (pow_nonneg (show 0 ≤ 4*z by linarith [hz.1]) (k+1))
    have hsum' : HasSum (fun k : ℕ => b k * (4*z)^(k+1)) (f z) := hsum.hasSum
    have ht : HasSum (fun k : ℕ => a (k+1) * z^(k+1)) (f z) := by
      simpa only [hn] using hsum'
    have hall := (hasSum_nat_add_iff 1 (f := fun k => a k * z^k) (g := f z)).mp ht
    simpa [g, ha] using hall.tsum_eq
  refine ⟨hf.1.congr' heq.symm, fun j => (hf.2 j).congr' ?_⟩
  filter_upwards [heq] with z hz
  rw [hz]
theorem counts_singularity_of_eventually {a : ℕ → ℝ} {c C : ℝ} (ha : a 0 = 0)
    (hp : ∀ k : ℕ, 0 < a (k+1)) (hc : 0 < c)
    (h : ∀ᶠ k : ℕ in atTop, c ≤ (k+1 : ℝ) * (a (k+1) / 4^(k+1)) ∧
      (k+1 : ℝ) * (a (k+1) / 4^(k+1)) ≤ C) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  let w := fun k : ℕ => (k+1 : ℝ) * (a (k+1) / 4^(k+1))
  have hw : ∀ k, 0 < w k := fun k =>
    mul_pos (by positivity) (div_pos (hp k) (by positivity))
  have hupper : ∀ᶠ k : ℕ in atTop, w k ≤ C := h.mono fun _ hx => hx.2
  have hinv : ∀ᶠ k : ℕ in atTop, (w k)⁻¹ ≤ c⁻¹ :=
    h.mono fun _ hx => inv_anti₀ hc hx.1
  obtain ⟨M, hM⟩ := (isBoundedUnder_of_eventually_le hupper).bddAbove_range
  obtain ⟨B, hB⟩ := (isBoundedUnder_of_eventually_le hinv).bddAbove_range
  have htB (k : ℕ) : (w k)⁻¹ ≤ B := hB (Set.mem_range_self k)
  have hposB : 0 < B := (inv_pos.mpr (hw 0)).trans_le (htB 0)
  apply counts_singularity (c := 1/B) (C := M) ha (one_div_pos.mpr hposB)
  intro k
  constructor
  · rw [div_le_iff₀ (show 0 < (k+1 : ℝ) by positivity)]
    have hv := one_div_le_one_div_of_le (inv_pos.mpr (hw k)) (htB k)
    simpa [w, one_div, mul_comm] using hv
  · rw [le_div_iff₀ (show 0 < (k+1 : ℝ) by positivity)]
    simpa [w, mul_comm] using hM (Set.mem_range_self k)
theorem counts_singularity_of_limit {a : ℕ → ℝ} {L : ℝ} (ha : a 0 = 0)
    (hp : ∀ k : ℕ, 0 < a (k+1)) (hL : 0 < L)
    (h : Tendsto (fun k : ℕ => (k+1 : ℝ) * (a (k+1) / 4^(k+1))) atTop (𝓝 L)) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  apply counts_singularity_of_eventually (c := L/2) (C := 2*L) ha hp (by positivity)
  filter_upwards [h.eventually_const_lt (show L/2 < L by linarith),
    h.eventually_lt_const (show L < 2*L by linarith)] with k lo hi
  exact ⟨lo.le, hi.le⟩
end Elizalde.MarkedBounds
end

section
namespace Elizalde.CentralBounds
open Filter Set
open scoped Topology
theorem parity_bounds (g : ℕ → ℝ)
    (he : ∀ t, 1 ≤ t → g (2*t) = evenMass t)
    (ho : ∀ t, g (2*t+1) = oddMass t) {n : ℕ} (hn : 0 < n) :
    1/2 ≤ (n : ℝ) * g n ∧ (n : ℝ) * g n ≤ 2 := by
  let t := n/2
  have hor : n = 2*t ∨ n = 2*t+1 := by dsimp [t]; omega
  rcases hor with hh | hh
  · have ht : 1 ≤ t := by omega
    rw [hh, he t ht]
    push_cast
    exact even_bounds t ht
  · rw [hh, ho t]
    push_cast
    exact odd_bounds t
theorem singularity_of_first_moments (a w : ℕ → ℝ)
    (ha : a 0 = 0) (hp : ∀ k : ℕ, 0 < a (k+1))
    (hj : ∀ n, 0 ≤ a n-w n ∧ a n-w n ≤ 4*(catalan n : ℝ))
    (he : ∀ t, 1 ≤ t → (w (2*t)+2*(catalan (2*t) : ℝ))/4^(2*t) = evenMass t)
    (ho : ∀ t, (w (2*t+1)+2*(catalan (2*t+1) : ℝ))/4^(2*t+1) = oddMass t) :
    let g := fun z : ℝ => ∑' k : ℕ, a k * z^k
    Tendsto g (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (g z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  apply MarkedBounds.counts_singularity_of_eventually (c := 1/4) (C := 3) ha hp (by norm_num)
  filter_upwards [eventually_ge_atTop (64 : ℕ)] with k hk
  let n := k+1
  let q := fun m : ℕ => (w m+2*(catalan m : ℝ))/4^m
  have hn : 64 ≤ n := by dsimp [n]; omega
  have hb := parity_bounds q he ho (n := n) (by omega)
  have hc := catalan_error n hn
  have hnn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hl := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (show w n ≤ a n by linarith [(hj n).1]) (by positivity : (0 : ℝ) ≤ 4^n)) hnn
  have hu := mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (show a n ≤ w n+4*(catalan n : ℝ) by linarith [(hj n).2])
      (by positivity : (0 : ℝ) ≤ 4^n)) hnn
  have hncast : (k : ℝ)+1 = (n : ℝ) := by simp [n]
  rw [hncast]
  change 1/4 ≤ (n : ℝ)*(a n/4^n) ∧ (n : ℝ)*(a n/4^n) ≤ 3
  dsimp [q] at hb
  have hscale (c : ℝ) : (n : ℝ)*((w n+c*(catalan n : ℝ))/4^n) =
      (n : ℝ)*(w n/4^n) + c*((n : ℝ)*((catalan n : ℝ)/4^n)) := by ring
  rw [hscale 2] at hb
  rw [hscale 4] at hu
  constructor <;> linarith [hb.1, hb.2]
end Elizalde.CentralBounds
end

section
noncomputable section
namespace Elizalde.Wedge
open OMA.S_arxiv_2002_12874 Elizalde.Folding
open scoped BigOperators
def axis (f : ℕ → Weight) : ℕ → Weight
  | 0 => 2*Polynomial.X*f 1
  | h+1 => f h + f (h+2)
def planes (f : ℕ → ℕ → Weight) (c d : ℕ) : Weight :=
  axis (fun u => f u d) c + axis (fun v => f c v) d
def base (c d : ℕ) : Weight :=
  (if d = 0 then 1 else 0) - (if c = 0 then 1 else 0)
def kernel (n : ℕ) := planes^[n] base
private theorem axis_neg (f : ℕ → Weight) (h : ℕ) :
    axis (fun u => -f u) h = -axis f h := by
  cases h <;> simp [axis, add_comm]
theorem kernel_skew (n c d : ℕ) : kernel n c d = -kernel n d c := by
  induction n generalizing c d with
  | zero => simp [kernel, base]
  | succ n ih =>
    simp only [kernel, Function.iterate_succ_apply']
    change planes (kernel n) c d = -planes (kernel n) d c
    have hl : (fun u => kernel n u d) = (fun u => -kernel n d u) := funext fun u => ih u d
    have hr : (fun v => kernel n c v) = (fun v => -kernel n v c) := funext fun v => ih c v
    unfold planes
    rw [hl, hr, axis_neg, axis_neg]
    abel
def pos (c d : ℕ) : Position := ((c : ℤ)+d-1,(c : ℤ)-d-1)
private theorem walks_succ (n : ℕ) : walks (n+1) = sepTransfer (walks n) := by
  simp only [walks, Function.iterate_succ_apply']
theorem walks_swap (n : ℕ) (x y : ℤ) : walks n (x,y) = walks n (y,x) := by
  induction n generalizing x y with
  | zero =>
    simp [walks, acceptDiagonal, diagonal, eq_comm]
  | succ n ih =>
    rw [walks_succ]
    unfold sepTransfer
    conv_rhs => rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
    apply Finset.sum_congr rfl
    rintro ⟨b,c⟩ _
    simp only [Equiv.prodComm_apply, Prod.swap_prod_mk, next, quadrant, diagonal]
    rw [ih (x+step b) (y+step c)]
    have q : (0 ≤ x+step b ∧ 0 ≤ y+step c) ↔ (0 ≤ y+step c ∧ 0 ≤ x+step b) := and_comm
    have d : x+step b = y+step c ↔ y+step c = x+step b := eq_comm
    simp only [q, d, eq_comm (a := x) (b := y)]
    congr 1
theorem kernel_diag (n c : ℕ) : kernel n c c = 0 :=
  CharZero.eq_neg_self_iff.mp (kernel_skew n c c)
private theorem walks_at_zero (n : ℕ) : walks (n+1) (0,0) = walks n (1,1) := by
  rw [walks_succ]
  norm_num [sepTransfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, quadrant, diagonal]
private theorem walks_at_equal (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,x) = walks n (x-1,x-1) + walks n (x+1,x+1) +
      2*Polynomial.X * walks n (x+1,x-1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x+1 ≠ x+(-1) := by omega
  simp only [sepTransfer, Fintype.sum_prod_type, Fintype.sum_bool, next, step, Bool.false_eq_true,
    if_false, if_true, quadrant, diagonal, hh, hk, hd, Ne.symm hd, and_self, not_true_eq_false,
    and_false, not_false_eq_true, and_true, one_mul]
  rw [walks_swap n (x+(-1)) (x+1)]
  ring
private theorem walks_at_wall (n : ℕ) (x : ℤ) (hx : 0 < x) :
    walks (n+1) (x,0) = walks n (x-1,1) + walks n (x+1,1) := by
  rw [walks_succ]
  have hh : 0 ≤ x+(-1) := by omega
  have hk : 0 ≤ x+1 := by omega
  have hd : x ≠ 0 := by omega
  simp [sepTransfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hh, hk, hd, sub_eq_add_neg, add_comm]
private theorem walks_inside (n : ℕ) (x y : ℤ) (hx : 0 < x) (hy : 0 < y) (hxy : x ≠ y) :
    walks (n+1) (x,y) = walks n (x-1,y-1) + walks n (x+1,y+1) +
      (walks n (x-1,y+1) + walks n (x+1,y-1)) := by
  rw [walks_succ]
  have hx' : 0 ≤ x+(-1) := by omega
  have hy' : 0 ≤ y+(-1) := by omega
  have hx'' : 0 ≤ x+1 := by omega
  have hy'' : 0 ≤ y+1 := by omega
  simp [sepTransfer, Fintype.sum_prod_type, next, step, quadrant, diagonal,
    hx', hy', hx'', hy'', hxy, sub_eq_add_neg]
  abel
private theorem kernel_succ (n c d : ℕ) : kernel (n+1) c d = planes (kernel n) c d := by
  simp [kernel, Function.iterate_succ_apply']
theorem kernel_at (n g d : ℕ) :
    kernel n (d+g+1) d = walks n (2*(d : ℤ)+g,g) := by
  induction n generalizing d g with
  | zero =>
    have h : 2*(d : ℤ)+g = g ↔ d=0 := by omega
    simp [kernel, walks, base, acceptDiagonal, diagonal, h]
  | succ n ih =>
    have ev (c d g : ℕ) (h : c = d+g+1) :
        kernel n c d = walks n (2*(d : ℤ)+g,g) := h ▸ ih g d
    cases d with
    | zero =>
      cases g with
      | zero =>
        simp [kernel_succ, planes, axis, kernel_diag, walks_at_zero, ev 2 0 1 (by decide)]
      | succ g =>
        simp only [Nat.cast_zero, mul_zero, zero_add, kernel_succ, planes, axis]
        rw [walks_at_equal _ _ (by positivity)]
        rw [ev (g+1) 0 g (by omega), ev (g+1+2) 0 (g+2) (by omega),
          ev (g+1+1) 1 g (by omega)]
        push_cast
        ring_nf
    | succ d =>
      cases g with
      | zero =>
        simp only [Nat.cast_zero, add_zero, kernel_succ, planes, axis, kernel_diag, zero_add]
        rw [walks_at_wall _ _ (by positivity), ev (d+1+2) (d+1) 1 (by omega),
          ev (d+1+1) d 1 (by omega)]
        push_cast
        ring_nf
      | succ g =>
        simp only [kernel_succ, planes, axis]
        rw [walks_inside _ _ _ (by positivity) (by positivity) (by push_cast; omega)]
        rw [ev (d+1+(g+1)) (d+1) g (by omega),
          ev (d+1+(g+1)+2) (d+1) (g+2) (by omega),
          ev (d+1+(g+1)+1) d (g+2) (by omega),
          ev (d+1+(g+1)+1) (d+2) g (by omega)]
        push_cast
        ring_nf
theorem kernel_origin (n : ℕ) : kernel n 1 0 = walks n (0,0) := by
  simpa using kernel_at n 0 0
end Elizalde.Wedge
end
end

section
noncomputable section
open Finset Polynomial Elizalde.OneDim
namespace Elizalde.WedgeTensor
abbrev R := Polynomial ℚ
abbrev Plane := ℕ → ℕ → R
def planes (f : Plane) (c d : ℕ) : R :=
  step (fun u => f u d) c + step (fun v => f c v) d
def base (c d : ℕ) : R := (if d=0 then 1 else 0) - (if c=0 then 1 else 0)
private def first : Module.End R Plane where
  toFun f c d := step (fun u => f u d) c
  map_add' f g := by funext c d; cases c <;> simp [step, mul_add]; ring
  map_smul' a f := by funext c d; cases c <;> simp [step, smul_eq_mul] <;> ring
private def second : Module.End R Plane where
  toFun f c d := step (fun v => f c v) d
  map_add' f g := by funext c d; cases d <;> simp [step, mul_add]; ring
  map_smul' a f := by funext c d; cases d <;> simp [step, smul_eq_mul] <;> ring
private theorem commute : Commute first second := by
  apply LinearMap.ext
  intro f
  funext c d
  change step (fun u => step (f u) d) c = step (fun v => step (fun u => f u v) c) d
  cases c <;> cases d <;> simp only [step] <;> ring
private def tensor (f g : Family) (c d : ℕ) : R := f c*g d
private theorem first_tensor (f g : Family) : first (tensor f g)=tensor (step f) g := by
  funext c d
  change step (fun u => f u*g d) c = step f c*g d
  cases c <;> simp only [step] <;> ring
private theorem second_tensor (f g : Family) : second (tensor f g)=tensor f (step g) := by
  funext c d
  change step (fun v => f c*g v) d = f c*step g d
  cases d <;> simp only [step] <;> ring
private theorem first_pow_tensor (m : ℕ) (f g : Family) :
    (first^m) (tensor f g)=tensor (step^[m] f) g := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, first_tensor, Function.iterate_succ_apply']
private theorem second_pow_tensor (m : ℕ) (f g : Family) :
    (second^m) (tensor f g)=tensor f (step^[m] g) := by
  induction m with
  | zero => rfl
  | succ m ih => rw [pow_succ', Module.End.mul_apply, ih, second_tensor, Function.iterate_succ_apply']
private theorem base_eq : base=tensor one atZero-tensor atZero one := by
  funext c d
  simp [base, tensor, one, atZero]
theorem expansion (n c d : ℕ) :
    (planes^[n] base) c d =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*
        ((step^[p.1] one) c*(step^[p.2] atZero) d-(step^[p.1] atZero) c*(step^[p.2] one) d) := by
  change ((⇑(first+second : Module.End R Plane))^[n] base) c d = _
  rw [← Module.End.pow_apply, commute.add_pow', LinearMap.sum_apply, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ _
  rw [LinearMap.smul_apply, Module.End.mul_apply, base_eq, map_sub, map_sub,
    second_pow_tensor, second_pow_tensor, first_pow_tensor, first_pow_tensor]
  simp [tensor, nsmul_eq_mul]
private theorem step_neg (f : Family) (h : ℕ) :
    step (fun j => -f j) h = -step f h := by
  cases h <;> simp [step, add_comm]
private theorem skew (n c d : ℕ) : (planes^[n] base) c d = -(planes^[n] base) d c := by
  induction n generalizing c d with
  | zero => simp [base]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    let f := planes^[n] base
    change planes f c d = -planes f d c
    have h₁ : (fun u => f u d) = fun u => -f d u := funext fun u => ih u d
    have h₂ : (fun v => f c v) = fun v => -f v c := funext fun v => ih c v
    unfold planes
    rw [h₁, h₂, step_neg, step_neg]
    abel
private theorem on_diagonal (n d : ℕ) : (planes^[n] base) d d=0 := by
  have h := skew n d d
  apply (mul_eq_zero.mp (show (2:R)*((planes^[n] base) d d)=0 by linear_combination h)).resolve_left
  norm_num
private theorem axis_two (m : ℕ) (f : Family) :
    2*X*(step^[m] f) 2=(step^[m+2] f) 0-2*X*(step^[m] f) 0 := by
  rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
  simp only [step]
  ring
private theorem weighted_swap (n : ℕ) (f : ℕ → ℕ → R) :
    (∑ p ∈ antidiagonal n, (n.choose p.1:R)*f p.2 p.1) =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*f p.1 p.2 := by
  have hs := Finset.Nat.sum_antidiagonal_swap (n:=n)
    (f:=fun p : ℕ × ℕ => (n.choose p.1:R)*f p.1 p.2)
  rw [← hs]
  apply Finset.sum_congr rfl
  intro p hp
  have h : n=p.1+p.2 := (Finset.HasAntidiagonal.mem_antidiagonal.mp hp).symm
  simp [Prod.swap, Nat.choose_symm_of_eq_add h]
theorem departure_identity (n : ℕ) :
    2*X*(planes^[n+1] base) 1 0 =
      ∑ p ∈ antidiagonal n, (n.choose p.1:R)*
        (A (p.1+2)*B p.2-A p.1*B (p.2+2)) := by
  have hnext : (planes^[n+1] base) 1 0=(planes^[n] base) 2 0 := by
    rw [Function.iterate_succ_apply']
    change ((planes^[n] base) 0 0+(planes^[n] base) 2 0)+2*X*(planes^[n] base) 1 1=_
    rw [on_diagonal, on_diagonal n 1]
    ring
  rw [hnext, expansion, Finset.mul_sum]
  let term (i j : ℕ) := (A (i+2)-2*X*A i)*B j
  let other (i j : ℕ) := (B (i+2)-2*X*B i)*A j
  have replace (p : ℕ × ℕ) :
      2*X*((n.choose p.1:R)*((step^[p.1] one) 2*(step^[p.2] atZero) 0-
        (step^[p.1] atZero) 2*(step^[p.2] one) 0)) =
        (n.choose p.1:R)*term p.1 p.2 - (n.choose p.1:R)*other p.1 p.2 := by
    calc _ = (n.choose p.1:R)*((2*X*(step^[p.1] one) 2)*B p.2) -
           (n.choose p.1:R)*((2*X*(step^[p.1] atZero) 2)*A p.2) := by
             unfold A B
             ring
         _ = _ := by rw [axis_two, axis_two]; rfl
  simp_rw [replace]
  rw [Finset.sum_sub_distrib, ← weighted_swap n other, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  dsimp [term, other]
  ring
end Elizalde.WedgeTensor
end
end

section
namespace Elizalde.Wedge
private theorem planes_eq : planes = WedgeTensor.planes := by
  have hs : axis = OneDim.step := by funext f k; cases k <;> rfl
  funext f c d
  simp only [planes, WedgeTensor.planes, hs]
theorem separationIdentity : SeparationMoment.Identity (fun n => walks n (0,0)) := by
  intro n
  dsimp only
  rw [← kernel_origin (n+1)]
  simpa only [kernel, planes_eq, show base = WedgeTensor.base from rfl] using
    WedgeTensor.departure_identity n
end Elizalde.Wedge
end

section
namespace Elizalde.Marked
open Filter Folding Wedge CentralBounds
open scoped Topology
theorem markedEdgeTotal_eq (n : ℕ) : markedEdgeTotal n = (totalMarks n : ℝ) := by
  classical
  simp [markedEdgeTotal, totalMarks]
private theorem odd_choose (t : ℕ) :
    ((2*t+1).choose t : ℝ) = (t.centralBinom : ℝ) * (2*t+1) / (t+1) := by
  apply (eq_div_iff (by positivity : (t : ℝ)+1 ≠ 0)).mpr
  have h := Nat.choose_mul_succ_eq (2*t) t
  rw [show 2*t+1-t=t+1 by omega, ← Nat.centralBinom_eq_two_mul_choose] at h
  exact_mod_cast h.symm
theorem h2_of_identity (hd : SeparationMoment.Identity (fun n => walks n (0,0))) :
    Tendsto markedSeries (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (markedSeries z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) := by
  have hj (n : ℕ) : 0 ≤ (totalMarks n : ℝ)-(separationTotal n : ℝ) ∧
      (totalMarks n : ℝ)-(separationTotal n : ℝ) ≤ 4*(catalan n : ℝ) := by
    have hl : (separationTotal n : ℝ) ≤ (totalMarks n : ℝ) := by exact_mod_cast separationTotal_le n
    have hu : (totalMarks n : ℝ) ≤ (separationTotal n : ℝ) + 4*(catalan n : ℝ) := by
      exact_mod_cast totalMarks_le_separation_add n
    constructor <;> linarith
  have he (t : ℕ) (ht : 1 ≤ t) :
      ((separationTotal (2*t) : ℝ)+2*(catalan (2*t) : ℝ))/4^(2*t) = evenMass t := by
    have hr := SeparationMoment.moment_even hd t ht
    change (walks (2*t) (0,0)).derivative.eval 1 + 2*(walks (2*t) (0,0)).eval 1 = _ at hr
    rw [walks_value_origin, walks_slope_origin] at hr
    have h : (separationTotal (2*t) : ℝ)+2*(catalan (2*t) : ℝ)=(t.centralBinom:ℝ)^2 := by
      exact_mod_cast hr
    rw [h, evenMass, mass, div_pow, show 2*t=t*2 by omega, pow_mul]
  have ho (t : ℕ) :
      ((separationTotal (2*t+1) : ℝ)+2*(catalan (2*t+1) : ℝ))/4^(2*t+1) = oddMass t := by
    have hr := SeparationMoment.moment_odd hd t
    change (walks (2*t+1) (0,0)).derivative.eval 1 + 2*(walks (2*t+1) (0,0)).eval 1 = _ at hr
    rw [walks_value_origin, walks_slope_origin] at hr
    have h : (separationTotal (2*t+1) : ℝ)+2*(catalan (2*t+1) : ℝ) =
        2*(t.centralBinom : ℝ)*((2*t+1).choose t:ℝ) := by exact_mod_cast hr
    rw [h, odd_choose, oddMass, mass, pow_succ, show 2*t=t*2 by omega, pow_mul]
    field_simp
    ring
  have hp (k : ℕ) : 0 < (totalMarks (k+1) : ℝ) := by exact_mod_cast totalMarks_pos (Nat.zero_lt_succ k)
  have h := singularity_of_first_moments (fun n => (totalMarks n : ℝ))
    (fun n => (separationTotal n : ℝ)) (by simp) hp hj he ho
  have hs : markedSeries = fun z : ℝ => ∑' n : ℕ, (totalMarks n : ℝ) * z^n := by
    funext z
    simp [markedSeries, markedEdgeTotal_eq]
  rw [hs]
  exact h
theorem h2 :
    Tendsto markedSeries (𝓝[<] (1/4 : ℝ)) atTop ∧
      ∀ j : ℕ, Tendsto (fun z => (z-1/4) * (markedSeries z)^j) (𝓝[<] (1/4 : ℝ)) (𝓝 0) :=
  h2_of_identity Wedge.separationIdentity
end Elizalde.Marked
end

section
open Polynomial OMA.S_arxiv_2002_12874
namespace Elizalde.Marked
open OMA.R_arxiv_2002_12874_R1 in
theorem nonalgebraic :
    ¬ ∃ p : Polynomial (Polynomial Weight), p ≠ 0 ∧
      p.eval₂ Polynomial.coeToPowerSeries.ringHom dyckSeries = 0 := by
  have hs : OMA.R_arxiv_2002_12874_R1.H2 := h2
  have hm : OMA.R_arxiv_2002_12874_R1.H3 := h3
  intro hp
  obtain ⟨p, hp0, hzero⟩ := hm hp
  exact excludes_algebraic hs.1 hs.2 p hp0 hzero
end Elizalde.Marked
end

section
noncomputable section
namespace Elizalde.FinalStatement
open OMA.S_arxiv_2002_12874 Polynomial Elizalde.OperatorCoefficients
open Elizalde.Elementary Elizalde.EllipticData Elizalde.PhysicalEuler
def rows (n : Fin 6) : Square := operator[n.val]?.getD []
def coefficient (n : Fin 6) := orderPoly (rows n)
private theorem row_length : ∀ n : Fin 6, (rows n).length ≤ 28 := by decide +kernel
private theorem degree_bound (i : Fin 6) : (coefficient i).natDegree ≤ 27 := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  rw [coefficient,orderPoly,fromList_coeff,List.getElem?_eq_none (by have := row_length i; omega)]
  rfl
private theorem nonzero_top : coefficient 5 ≠ 0 := by
  have h : ((coefficient 5).coeff 27).coeff 18 = (3221225472 : ℚ) := by
    rw [coefficient,orderPoly,fromList_coeff]
    change (rowPoly operator_5_27).coeff 18 = _
    rw [rowPoly,fromList_coeff]
    rfl
  intro hz
  rw [hz,coeff_zero,coeff_zero] at h
  norm_num at h
theorem solution_of_operator (h : originalOperator dyckSeries=0) :
    type_of% @OMA.S_arxiv_2002_12874.main := by
  refine ⟨⟨coefficient,nonzero_top,degree_bound,?_⟩,Elizalde.Marked.nonalgebraic⟩
  simp only [coefficient,order_cast,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,
    Fin.sum_univ_zero,add_zero]
  unfold originalOperator at h
  have h' := h
  simp only [add_assoc] at h'
  convert h' using 1
  rfl
end Elizalde.FinalStatement
end
end

section
noncomputable section
namespace Elizalde
open OMA.S_arxiv_2002_12874 PhysicalPeriod PhysicalPoles PhysicalEuler
open FormalContour RawBranchBridge RawCharacters EllipticIntegral FormalBranch
open HahnSeries
local instance : Algebra ℚ DirectionField := RatFunc.instAlgebraOfPolynomial ℚ ℚ
local instance : Algebra ℚ (LaurentSeries DirectionField) := HahnSeries.powerSeriesAlgebra ℤ DirectionField
local instance : CharZero (LaurentSeries DirectionField) :=
  charZero_of_injective_ringHom (algebraMap ℚ (LaurentSeries DirectionField)).injective
private theorem evaluated_residue (y : DirectionField) :
    RawLocal.physicalQ direction y = PhysicalPoles.residue embedding direction y := by
  unfold RawLocal.physicalQ PhysicalPoles.residue
  exact mul_comm _ _
theorem operator_of_decomposition
    (hd : ofPowerSeries ℤ DirectionField (imark direction * integrate (kernel direction 1 0)) =
      Elementary.rationalTrace (ofPowerSeries ℤ DirectionField (weight direction)+1)
        (ofPowerSeries ℤ DirectionField PowerSeries.X) +
        (RawLocal.physicalQ direction eigenvalue + RawLocal.physicalQ direction (-eigenvalue))/2 +
        ContourDerivation.integrateLaurent
          (mixedValue (cF direction) (2*zF) wF aF bF / (4*zF))) :
    originalOperator dyckSeries = 0 := by
  apply equation_of_period
  have hx : directionMap Polynomial.X = direction := Polynomial.aeval_X _
  have hp := official_period directionMap
  rw [hx] at hp
  change embedding (CommonKernel.homogeneousMap directionMap dyckSeries) = _
  rw [hp]
  rw [evaluated_residue, evaluated_residue] at hd
  exact hd
end Elizalde
end
end

section
noncomputable section
namespace Elizalde
open OMA.S_arxiv_2002_12874 PhysicalPeriod PhysicalPoles PhysicalEuler
open IntegralCharacters
theorem official_operator : originalOperator dyckSeries = 0 := by
  apply operator_of_decomposition
  exact physical_decomposition direction eigenvalue direction_nonzero
    eigenvalue_nonzero eigenvalue_squared
theorem solution : type_of% @OMA.S_arxiv_2002_12874.main :=
  FinalStatement.solution_of_operator official_operator
end Elizalde
end
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_12874.main := Elizalde.solution
