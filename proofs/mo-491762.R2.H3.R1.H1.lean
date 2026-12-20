import OMAReductions.R_mo_491762_R2_H3_R1
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify
import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Eval

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Step mo-491762.R2.H3. Credit: @ywb10150011

namespace RecurrenceMoments

open Finset

def weight (t k i : ℕ) : ℤ :=
  (t.choose i : ℤ)^2 * (t.choose (k-i) : ℤ)^2 * (k.choose i : ℤ)

def moment (t k a b : ℕ) : ℤ :=
  ∑ i ∈ range (k+1), weight t k i * (i : ℤ)^a * ((k-i : ℕ) : ℤ)^b

theorem moment_symm (t k a b : ℕ) : moment t k a b = moment t k b a := by
  unfold moment
  rw [← sum_range_reflect (fun i => weight t k i * (i : ℤ)^b * ((k-i : ℕ) : ℤ)^a) (k+1)]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [Nat.add_sub_cancel, weight, Nat.sub_sub_self h, Nat.choose_symm h]
  ring

theorem moment_raise (t k a b : ℕ) :
    (k:ℤ) * moment t k a b = moment t k (a+1) b + moment t k a (b+1) := by
  unfold moment
  rw [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [Nat.cast_sub h]
  ring

private theorem choose_lower (t j : ℕ) :
    (t.choose (j+1) : ℤ) * ((j : ℤ)+1) = (t.choose j : ℤ) * ((t:ℤ) - (j:ℤ)) := by
  by_cases h : j ≤ t
  · have h' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_succ_right_eq t j)
    simpa [Nat.cast_sub h] using h'
  · have h1 : t < j := by omega
    have h2 : t < j+1 := by omega
    simp [Nat.choose_eq_zero_of_lt h1, Nat.choose_eq_zero_of_lt h2]

private theorem weight_lower (t k i : ℕ) (hi : i ≤ k) :
    weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3 =
    ((k:ℤ)+1) * weight t k i * ((t:ℤ) - ((k-i : ℕ):ℤ))^2 := by
  let j := k-i
  have hs : k+1-i = j+1 := by dsimp [j]; omega
  have hk' := congrArg (fun n : ℕ => (n : ℤ)) (Nat.choose_mul_succ_eq k i)
  have hk : (k.choose i : ℤ) * ((k:ℤ)+1) = ((k+1).choose i : ℤ) * ((j:ℤ)+1) := by
    simpa [hs] using hk'
  change (t.choose i : ℤ)^2 * (t.choose (k+1-i):ℤ)^2 * ((k+1).choose i:ℤ) * _ =
    ((k:ℤ)+1) * ((t.choose i:ℤ)^2 * (t.choose j:ℤ)^2 * (k.choose i:ℤ)) * ((t:ℤ)-(j:ℤ))^2
  rw [hs, Nat.cast_add, Nat.cast_one]
  calc
    _ = (t.choose i:ℤ)^2 * ((t.choose (j+1):ℤ) * ((j:ℤ)+1))^2 *
      (((k+1).choose i:ℤ) * ((j:ℤ)+1)) := by ring
    _ = _ := by rw [choose_lower, ← hk]; ring

theorem moment_lower (t k a : ℕ) :
    moment t (k+1) a 3 = ((k:ℤ)+1) *
      (moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0) := by
  unfold moment
  rw [sum_range_succ]
  simp only [Nat.sub_self, Nat.cast_zero, zero_pow (by decide : 3 ≠ 0), mul_zero, add_zero]
  simp only [mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro i hi
  have h := weight_lower t k i (Nat.lt_succ_iff.mp (mem_range.mp hi))
  calc
    _ = (weight t (k+1) i * (((k+1-i : ℕ):ℤ))^3) * (i:ℤ)^a := by ring
    _ = _ := by rw [h]; ring

theorem moment_zero (t a b : ℕ) : moment t 0 a b = (0 : ℤ)^a * (0 : ℤ)^b := by
  simp [moment, weight]

def lowered (t k a : ℕ) : ℤ :=
  moment t k a 2 - 2*(t:ℤ)*moment t k a 1 + (t:ℤ)^2*moment t k a 0

theorem moment_rules (t k : ℕ) :
    let M := moment t (k+1)
    let K : ℤ := k+1
    M 2 2 = 2*lowered t k 2 ∧
    K*M 1 2 = M 2 2 + K*lowered t k 1 ∧
    K*M 1 1 = 2*M 1 2 ∧
    K*M 0 2 = M 1 2 + K*lowered t k 0 ∧
    K*M 0 1 = M 1 1 + M 0 2 ∧
    K*M 0 0 = 2*M 0 1 := by
  dsimp only
  have r (a b : ℕ) := moment_raise t (k+1) a b
  simp only [Nat.cast_add, Nat.cast_one] at r
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h := r 2 2
    change _ = moment t (k+1) 3 2 + moment t (k+1) 2 3 at h
    rw [moment_symm t _ 3 2, moment_lower] at h
    apply mul_left_cancel₀ (a := (k:ℤ)+1) (by omega)
    rw [h]; unfold lowered; ring
  · exact (r 1 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · have h := r 1 1
    change _ = moment t (k+1) 2 1 + moment t (k+1) 1 2 at h
    rw [moment_symm t _ 2 1] at h
    simpa [two_mul] using h
  · exact (r 0 2).trans (by rw [show 2+1 = 3 by rfl, moment_lower]; rfl)
  · exact r 0 1
  · have h := r 0 0
    change _ = moment t (k+1) 1 0 + moment t (k+1) 0 1 at h
    rw [moment_symm t _ 1 0] at h
    simpa [two_mul] using h

end RecurrenceMoments

namespace MomentCost

structure Moments where
  a : Nat
  b : Nat
  c : Nat
  d : Nat
  e : Nat
  f : Nat

def next (t k : Nat) (p : Moments) : Moments :=
  let l0 := t*t*p.a + p.c - 2*t*p.b
  let l1 := t*t*p.b + p.e - 2*t*p.d
  let l2 := t*t*p.c + p.f - 2*t*p.e
  let f := 2*l2
  let e := f/k+l1
  let d := 2*e/k
  let c := e/k+l0
  let b := (c+d)/k
  ⟨2*b/k,b,c,d,e,f⟩

def rows (t m : Nat) : List Nat := Id.run do
  let mut p : Moments := ⟨1,0,0,0,0,0⟩
  let mut accum := [1]
  for j in [1:m+1] do
    p := next t j p
    accum := p.a :: accum
  return accum.reverse

open RecurrenceMoments

theorem moment_nonneg (t k a b : ℕ) : 0 ≤ moment t k a b := by
  unfold moment
  apply Finset.sum_nonneg
  intro i _
  dsimp [weight]
  positivity

theorem lower_nonneg (t k a : ℕ) : 0 ≤ lowered t k a := by
  by_contra! h
  have h' := mul_neg_of_pos_of_neg (show (0:ℤ) < (k:ℤ)+1 by omega) h
  unfold lowered at h'
  rw [← moment_lower] at h'
  have := moment_nonneg t (k+1) a 3
  omega

def mc (t k a b : ℕ) := (moment t k a b).toNat

theorem mc_cast (t k a b : ℕ) : (mc t k a b : ℤ) = moment t k a b :=
  Int.toNat_of_nonneg (moment_nonneg ..)

theorem mc_swap (t k a b : ℕ) : mc t k a b = mc t k b a :=
  congrArg Int.toNat (moment_symm ..)

def lc (t k a : ℕ) := t*t*mc t k a 0 + mc t k a 2 - 2*t*mc t k a 1

theorem lc_cast (t k a : ℕ) : (lc t k a : ℤ) = lowered t k a := by
  have h := lower_nonneg t k a
  unfold lowered at h
  have le : 2*t*mc t k a 1 ≤ t*t*mc t k a 0 + mc t k a 2 := by
    have z : ((2*t*mc t k a 1 : ℕ):ℤ) ≤ ((t*t*mc t k a 0 + mc t k a 2 : ℕ):ℤ) := by
      push_cast
      simp only [mc_cast, ← sq] at *
      omega
    exact_mod_cast z
  unfold lc lowered
  rw [Nat.cast_sub le]
  push_cast
  simp only [mc_cast]
  ring

def spec (t k : ℕ) : Moments :=
  ⟨mc t k 0 0, mc t k 0 1, mc t k 0 2, mc t k 1 1, mc t k 1 2, mc t k 2 2⟩

private theorem div_solve {K x y : ℕ} (hK : 0 < K) (h : K*x = y) : y/K = x := by
  rw [← h, Nat.mul_div_cancel_left x hK]

private theorem div_add_solve {K x y z : ℕ} (hK : 0 < K) (h : K*x = y + K*z) :
    y/K+z = x := by
  rw [← Nat.add_mul_div_left y z hK, ← h, Nat.mul_div_cancel_left x hK]

theorem next_spec (t k : ℕ) : next t (k+1) (spec t k) = spec t (k+1) := by
  have h := moment_rules t k
  rcases h with ⟨hf, he, hd, hc, hb, ha⟩
  have Fn : mc t (k+1) 2 2 = 2 * lc t k 2 := by
    exact_mod_cast (show (mc t (k+1) 2 2 : ℤ) = 2 * (lc t k 2 : ℤ) by simpa [mc_cast, lc_cast] using hf)
  have En : (k+1)*mc t (k+1) 1 2 = mc t (k+1) 2 2 + (k+1)*lc t k 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 2 : ℤ) = (mc t (k+1) 2 2 : ℤ) + ((k:ℤ)+1)*(lc t k 1 : ℤ) by simpa [mc_cast, lc_cast] using he)
  have Dn : (k+1)*mc t (k+1) 1 1 = 2*mc t (k+1) 1 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 1 1 : ℤ) = 2*(mc t (k+1) 1 2 : ℤ) by simpa [mc_cast] using hd)
  have Cn : (k+1)*mc t (k+1) 0 2 = mc t (k+1) 1 2 + (k+1)*lc t k 0 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 2 : ℤ) = (mc t (k+1) 1 2 : ℤ) + ((k:ℤ)+1)*(lc t k 0 : ℤ) by simpa [mc_cast,lc_cast] using hc)
  have Bn : (k+1)*mc t (k+1) 0 1 = mc t (k+1) 1 1 + mc t (k+1) 0 2 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 1 : ℤ) = (mc t (k+1) 1 1 : ℤ) + (mc t (k+1) 0 2 : ℤ) by simpa [mc_cast] using hb)
  have An : (k+1)*mc t (k+1) 0 0 = 2*mc t (k+1) 0 1 := by
    exact_mod_cast (show ((k:ℤ)+1)*(mc t (k+1) 0 0 : ℤ) = 2*(mc t (k+1) 0 1 : ℤ) by simpa [mc_cast] using ha)
  have hL1 : lc t k 1 = t*t*mc t k 0 1 + mc t k 1 2 - 2*t*mc t k 1 1 := by
    unfold lc; rw [mc_swap t k 1 0]
  have hL2 : lc t k 2 = t*t*mc t k 0 2 + mc t k 2 2 - 2*t*mc t k 1 2 := by
    unfold lc; rw [mc_swap t k 2 0, mc_swap t k 2 1]
  dsimp [next, spec]
  rw [← hL2, ← hL1, ← Fn, div_add_solve (by omega) En, div_solve (by omega) Dn]
  rw [← show lc t k 0 = t*t*mc t k 0 0 + mc t k 0 2 - 2*t*mc t k 0 1 from rfl]
  rw [div_add_solve (by omega) Cn, Nat.add_comm (mc t (k+1) 0 2) (mc t (k+1) 1 1), div_solve (by omega) Bn, div_solve (by omega) An]

theorem spec_zero (t : ℕ) : spec t 0 = ⟨1,0,0,0,0,0⟩ := by
  simp [spec, mc, moment_zero]

private def stepPair (t : ℕ) (p : Moments × List ℕ) (j : ℕ) : Moments × List ℕ :=
  (next t j p.1, (next t j p.1).a :: p.2)

private theorem fold_spec (t m : ℕ) :
    (List.range' 1 m).foldl (stepPair t) (⟨1,0,0,0,0,0⟩,[1]) =
    (spec t m, ((List.range (m+1)).map (fun i => mc t i 0 0)).reverse) := by
  induction m with
  | zero => simp [spec_zero, mc, moment_zero]
  | succ m ih =>
    rw [List.range'_concat, List.foldl_append, ih]
    simp only [List.foldl_cons, List.foldl_nil, Nat.one_mul]
    rw [Nat.add_comm 1 m]
    simp only [stepPair, next_spec]
    rw [List.range_succ (n := m+1), List.map_append, List.reverse_append]
    rfl

theorem rows_spec (t m : ℕ) : rows t m = (List.range (m+1)).map (fun i => mc t i 0 0) := by
  unfold rows
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', Std.Legacy.Range.size, Nat.add_sub_cancel, Nat.div_one]
  change (forIn (m := Id) (List.range' 1 m) ((⟨1,0,0,0,0,0⟩,[1]) : Moments × List ℕ)
    (fun j p => pure (.yield (stepPair t p j)))).2.reverse = _
  rw [List.forIn_pure_yield_eq_foldl (m := Id) (fun j p => stepPair t p j)]
  change ((List.range' 1 m).foldl (stepPair t) _).2.reverse = _
  rw [fold_spec, List.reverse_reverse]

def radix (w : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + (radix w xs <<< w)

def packedMomentRow (n M w : Nat) := radix w (rows n M)

lemma radix_append (w : ℕ) (xs ys : List ℕ) : radix w (xs++ys) =
    radix w xs + radix w ys * (2^w)^xs.length := by
  induction xs with
  | nil => simp [radix]
  | cons x xs ih =>
    simp only [List.cons_append, radix, ih, Nat.shiftLeft_eq, List.length_cons, pow_succ]
    ring

lemma radix_map_range (w N : ℕ) (f : ℕ → ℕ) :
    radix w ((List.range N).map f) = ∑ j ∈ Finset.range N, f j * (2^w)^j := by
  induction N with
  | zero => simp [radix]
  | succ N ih =>
    rw [List.range_succ, List.map_append, radix_append, ih, Finset.sum_range_succ]
    simp [radix]

lemma mc00 (n j : ℕ) : mc n j 0 0 =
    ∑ i ∈ Finset.range (j+1), n.choose i^2 * n.choose (j-i)^2 * j.choose i := by
  have hc := mc_cast n j 0 0
  simp only [RecurrenceMoments.moment, RecurrenceMoments.weight, pow_zero, mul_one] at hc
  exact_mod_cast hc

lemma packedMomentRow_spec (n M w : ℕ) :
    packedMomentRow n M w =
    ∑ j ∈ Finset.range (M+1), (∑ i ∈ Finset.range (j+1),
        n.choose i^2 * n.choose (j-i)^2 * j.choose i) * (2^w)^j := by
  rw [packedMomentRow, rows_spec, radix_map_range]
  simp only [mc00]

end MomentCost

namespace PackedBench

def packedRow := MomentCost.packedMomentRow

def guardMask (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => guardMask w k ||| 2^(k*w+(w-1))

def checkedSub (totalWidth guard x y : Nat) : Option Nat :=
  let mask := (1 <<< totalWidth) - 1
  let a := x &&& mask
  let b := y &&& mask
  let z := a - b
  if b ≤ a && (b &&& guard) == 0 && (z &&& guard) == 0 then some z else none

def zipDiff (sub : Nat → Nat → Option Nat) (prev : Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x::xs => do
    let h ← sub x prev
    let tail ← zipDiff sub x xs
    pure (h::tail)

def diffRow (sub : Nat → Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | x::xs => zipDiff sub x xs

def block (sub : Nat → Nat → Option Nat) : Nat → List Nat → Option (List Nat)
  | 0, xs => some xs
  | k+1, xs => do
    let ys ← diffRow sub xs
    block sub k ys

def gapRows (sub : Nat → Nat → Option Nat) : List Nat → Option (List Nat)
  | a::b::c::rest => do
    let d ← sub (a*c) (b*b)
    let tail ← gapRows sub (b::c::rest)
    pure (d::tail)
  | _ => some []

end PackedBench

namespace PackedBench



set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows0to19 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+0) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows0to19_ok : rows0to19 = (List.range 20).map (fun i => packedRow (i+0) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows20to39 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+20) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows20to39_ok : rows20to39 = (List.range 20).map (fun i => packedRow (i+20) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows40to59 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+40) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows40to59_ok : rows40to59 = (List.range 20).map (fun i => packedRow (i+40) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows60to79 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+60) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows60to79_ok : rows60to79 = (List.range 20).map (fun i => packedRow (i+60) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows80to99 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+80) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows80to99_ok : rows80to99 = (List.range 20).map (fun i => packedRow (i+80) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows100to119 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+100) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows100to119_ok : rows100to119 = (List.range 20).map (fun i => packedRow (i+100) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows120to139 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+120) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows120to139_ok : rows120to139 = (List.range 20).map (fun i => packedRow (i+120) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows140to159 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+140) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows140to159_ok : rows140to159 = (List.range 20).map (fun i => packedRow (i+140) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows160to179 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+160) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows160to179_ok : rows160to179 = (List.range 20).map (fun i => packedRow (i+160) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows180to184 : List Nat := eval% ((List.range 5).map (fun i => packedRow (i+180) 239 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows180to184_ok : rows180to184 = (List.range 5).map (fun i => packedRow (i+180) 239 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows185to204 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+185) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows185to204_ok : rows185to204 = (List.range 20).map (fun i => packedRow (i+185) 150 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows205to224 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+205) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows205to224_ok : rows205to224 = (List.range 20).map (fun i => packedRow (i+205) 150 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows225to244 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+225) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows225to244_ok : rows225to244 = (List.range 20).map (fun i => packedRow (i+225) 150 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows245to264 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+245) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows245to264_ok : rows245to264 = (List.range 20).map (fun i => packedRow (i+245) 150 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows265to284 : List Nat := eval% ((List.range 20).map (fun i => packedRow (i+265) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows265to284_ok : rows265to284 = (List.range 20).map (fun i => packedRow (i+265) 150 4096) := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def rows285to300 : List Nat := eval% ((List.range 16).map (fun i => packedRow (i+285) 150 4096))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem rows285to300_ok : rows285to300 = (List.range 16).map (fun i => packedRow (i+285) 150 4096) := by decide +kernel

def allSampleRows : List Nat := rows0to19 ++ rows20to39 ++ rows40to59 ++ rows60to79 ++ rows80to99 ++ rows100to119 ++ rows120to139 ++ rows140to159 ++ rows160to179 ++ rows180to184 ++ rows185to204 ++ rows205to224 ++ rows225to244 ++ rows245to264 ++ rows265to284 ++ rows285to300

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem allSampleRows_eq : allSampleRows = (List.range 301).map (fun t => packedRow t (if t ≤ 184 then 239 else 150) 4096) := by

  simp only [allSampleRows, rows0to19_ok, rows20to39_ok, rows40to59_ok, rows60to79_ok, rows80to99_ok, rows100to119_ok, rows120to139_ok, rows140to159_ok, rows160to179_ok, rows180to184_ok, rows185to204_ok, rows205to224_ok, rows225to244_ok, rows245to264_ok, rows265to284_ok, rows285to300_ok] <;> rfl

def earlySampleRows : List Nat := rows0to19 ++ rows20to39 ++ rows40to59 ++ rows60to79 ++ rows80to99 ++ rows100to119 ++ rows120to139 ++ rows140to159 ++ rows160to179 ++ rows180to184

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem earlySampleRows_eq : earlySampleRows = (List.range 185).map (fun t => packedRow t 239 4096) := by

  simp only [earlySampleRows, rows0to19_ok, rows20to39_ok, rows40to59_ok, rows60to79_ok, rows80to99_ok, rows100to119_ok, rows120to139_ok, rows140to159_ok, rows160to179_ok, rows180to184_ok] <;> rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loGuard : Nat := eval% (guardMask 4096 151)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loGuard_ok : loGuard = guardMask 4096 151 := by decide +kernel

def loSub := checkedSub 618496 loGuard

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD0 : List Nat := eval% ((gapRows loSub allSampleRows).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD0_ok : gapRows loSub allSampleRows = some loD0 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def hiGuard : Nat := eval% (guardMask 4096 240)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem hiGuard_ok : hiGuard = guardMask 4096 240 := by decide +kernel

def hiSub := checkedSub 983040 hiGuard

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def hiD0 : List Nat := eval% ((gapRows hiSub earlySampleRows).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem hiD0_ok : gapRows hiSub earlySampleRows = some hiD0 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD5 : List Nat := eval% ((block loSub 5 loD0).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD5_ok : block loSub 5 loD0 = some loD5 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD10 : List Nat := eval% ((block loSub 5 loD5).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD10_ok : block loSub 5 loD5 = some loD10 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD15 : List Nat := eval% ((block loSub 5 loD10).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD15_ok : block loSub 5 loD10 = some loD15 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD20 : List Nat := eval% ((block loSub 5 loD15).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD20_ok : block loSub 5 loD15 = some loD20 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD25 : List Nat := eval% ((block loSub 5 loD20).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD25_ok : block loSub 5 loD20 = some loD25 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD30 : List Nat := eval% ((block loSub 5 loD25).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD30_ok : block loSub 5 loD25 = some loD30 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD35 : List Nat := eval% ((block loSub 5 loD30).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD35_ok : block loSub 5 loD30 = some loD35 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD40 : List Nat := eval% ((block loSub 5 loD35).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD40_ok : block loSub 5 loD35 = some loD40 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD45 : List Nat := eval% ((block loSub 5 loD40).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD45_ok : block loSub 5 loD40 = some loD45 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD50 : List Nat := eval% ((block loSub 5 loD45).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD50_ok : block loSub 5 loD45 = some loD50 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD55 : List Nat := eval% ((block loSub 5 loD50).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD55_ok : block loSub 5 loD50 = some loD55 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD60 : List Nat := eval% ((block loSub 5 loD55).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD60_ok : block loSub 5 loD55 = some loD60 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD65 : List Nat := eval% ((block loSub 5 loD60).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD65_ok : block loSub 5 loD60 = some loD65 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD70 : List Nat := eval% ((block loSub 5 loD65).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD70_ok : block loSub 5 loD65 = some loD70 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD75 : List Nat := eval% ((block loSub 5 loD70).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD75_ok : block loSub 5 loD70 = some loD75 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD80 : List Nat := eval% ((block loSub 5 loD75).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD80_ok : block loSub 5 loD75 = some loD80 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD85 : List Nat := eval% ((block loSub 5 loD80).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD85_ok : block loSub 5 loD80 = some loD85 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD90 : List Nat := eval% ((block loSub 5 loD85).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD90_ok : block loSub 5 loD85 = some loD90 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD95 : List Nat := eval% ((block loSub 5 loD90).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD95_ok : block loSub 5 loD90 = some loD95 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD100 : List Nat := eval% ((block loSub 5 loD95).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD100_ok : block loSub 5 loD95 = some loD100 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD105 : List Nat := eval% ((block loSub 5 loD100).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD105_ok : block loSub 5 loD100 = some loD105 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD110 : List Nat := eval% ((block loSub 5 loD105).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD110_ok : block loSub 5 loD105 = some loD110 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD115 : List Nat := eval% ((block loSub 5 loD110).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD115_ok : block loSub 5 loD110 = some loD115 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD120 : List Nat := eval% ((block loSub 5 loD115).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD120_ok : block loSub 5 loD115 = some loD120 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD125 : List Nat := eval% ((block loSub 5 loD120).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD125_ok : block loSub 5 loD120 = some loD125 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD130 : List Nat := eval% ((block loSub 5 loD125).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD130_ok : block loSub 5 loD125 = some loD130 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD135 : List Nat := eval% ((block loSub 5 loD130).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD135_ok : block loSub 5 loD130 = some loD135 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD140 : List Nat := eval% ((block loSub 5 loD135).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD140_ok : block loSub 5 loD135 = some loD140 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD145 : List Nat := eval% ((block loSub 5 loD140).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD145_ok : block loSub 5 loD140 = some loD145 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD150 : List Nat := eval% ((block loSub 5 loD145).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD150_ok : block loSub 5 loD145 = some loD150 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD155 : List Nat := eval% ((block loSub 5 loD150).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD155_ok : block loSub 5 loD150 = some loD155 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD160 : List Nat := eval% ((block loSub 5 loD155).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD160_ok : block loSub 5 loD155 = some loD160 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD165 : List Nat := eval% ((block loSub 5 loD160).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD165_ok : block loSub 5 loD160 = some loD165 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD170 : List Nat := eval% ((block loSub 5 loD165).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD170_ok : block loSub 5 loD165 = some loD170 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD175 : List Nat := eval% ((block loSub 5 loD170).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD175_ok : block loSub 5 loD170 = some loD175 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD180 : List Nat := eval% ((block loSub 5 loD175).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD180_ok : block loSub 5 loD175 = some loD180 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD185 : List Nat := eval% ((block loSub 5 loD180).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD185_ok : block loSub 5 loD180 = some loD185 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD190 : List Nat := eval% ((block loSub 5 loD185).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD190_ok : block loSub 5 loD185 = some loD190 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD195 : List Nat := eval% ((block loSub 5 loD190).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD195_ok : block loSub 5 loD190 = some loD195 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD200 : List Nat := eval% ((block loSub 5 loD195).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD200_ok : block loSub 5 loD195 = some loD200 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD205 : List Nat := eval% ((block loSub 5 loD200).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD205_ok : block loSub 5 loD200 = some loD205 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD210 : List Nat := eval% ((block loSub 5 loD205).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD210_ok : block loSub 5 loD205 = some loD210 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD215 : List Nat := eval% ((block loSub 5 loD210).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD215_ok : block loSub 5 loD210 = some loD215 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD220 : List Nat := eval% ((block loSub 5 loD215).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD220_ok : block loSub 5 loD215 = some loD220 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD225 : List Nat := eval% ((block loSub 5 loD220).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD225_ok : block loSub 5 loD220 = some loD225 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD230 : List Nat := eval% ((block loSub 5 loD225).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD230_ok : block loSub 5 loD225 = some loD230 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD235 : List Nat := eval% ((block loSub 5 loD230).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD235_ok : block loSub 5 loD230 = some loD235 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD240 : List Nat := eval% ((block loSub 5 loD235).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD240_ok : block loSub 5 loD235 = some loD240 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD245 : List Nat := eval% ((block loSub 5 loD240).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD245_ok : block loSub 5 loD240 = some loD245 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD250 : List Nat := eval% ((block loSub 5 loD245).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD250_ok : block loSub 5 loD245 = some loD250 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD255 : List Nat := eval% ((block loSub 5 loD250).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD255_ok : block loSub 5 loD250 = some loD255 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD260 : List Nat := eval% ((block loSub 5 loD255).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD260_ok : block loSub 5 loD255 = some loD260 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD265 : List Nat := eval% ((block loSub 5 loD260).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD265_ok : block loSub 5 loD260 = some loD265 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD270 : List Nat := eval% ((block loSub 5 loD265).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD270_ok : block loSub 5 loD265 = some loD270 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD275 : List Nat := eval% ((block loSub 5 loD270).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD275_ok : block loSub 5 loD270 = some loD275 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD280 : List Nat := eval% ((block loSub 5 loD275).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD280_ok : block loSub 5 loD275 = some loD280 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD285 : List Nat := eval% ((block loSub 5 loD280).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD285_ok : block loSub 5 loD280 = some loD285 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD290 : List Nat := eval% ((block loSub 5 loD285).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD290_ok : block loSub 5 loD285 = some loD290 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD295 : List Nat := eval% ((block loSub 5 loD290).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD295_ok : block loSub 5 loD290 = some loD295 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
def loD298 : List Nat := eval% ((block loSub 3 loD295).getD [])

set_option maxRecDepth 18000 in
set_option maxHeartbeats 50000000 in
theorem loD298_ok : block loSub 3 loD295 = some loD298 := by decide +kernel

set_option maxRecDepth 16000 in
theorem allSampleRows_length : allSampleRows.length = 301 := by decide +kernel

set_option maxRecDepth 16000 in
theorem earlySampleRows_length : earlySampleRows.length = 185 := by decide +kernel

set_option maxRecDepth 16000 in
theorem loD0_length : loD0.length = 299 := by decide +kernel

set_option maxRecDepth 16000 in
theorem hiD0_length : hiD0.length = 183 := by decide +kernel

set_option maxRecDepth 16000 in
theorem loD298_length : loD298.length = 1 := by decide +kernel

lemma packedBlockAdd (sub : Nat → Nat → Option Nat) (a b : Nat) (xs : List Nat) :
    block sub (a+b) xs = (block sub a xs).bind (block sub b) := by
  induction a generalizing xs with
  | zero => simp [block]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : diffRow sub xs <;> simp [block, h, ih]

lemma packedBlockJoin {sub : Nat → Nat → Option Nat} {a b : Nat} {xs ys zs : List Nat}
    (ha : block sub a xs = some ys) (hb : block sub b ys = some zs) :
    block sub (a+b) xs = some zs := by
  rw [packedBlockAdd, ha]
  exact hb



theorem loBlockAll : block loSub 298 loD0 = some loD298 := by

  have stage5 := loD5_ok

  have stage10 := packedBlockJoin stage5 loD10_ok

  have stage15 := packedBlockJoin stage10 loD15_ok

  have stage20 := packedBlockJoin stage15 loD20_ok

  have stage25 := packedBlockJoin stage20 loD25_ok

  have stage30 := packedBlockJoin stage25 loD30_ok

  have stage35 := packedBlockJoin stage30 loD35_ok

  have stage40 := packedBlockJoin stage35 loD40_ok

  have stage45 := packedBlockJoin stage40 loD45_ok

  have stage50 := packedBlockJoin stage45 loD50_ok

  have stage55 := packedBlockJoin stage50 loD55_ok

  have stage60 := packedBlockJoin stage55 loD60_ok

  have stage65 := packedBlockJoin stage60 loD65_ok

  have stage70 := packedBlockJoin stage65 loD70_ok

  have stage75 := packedBlockJoin stage70 loD75_ok

  have stage80 := packedBlockJoin stage75 loD80_ok

  have stage85 := packedBlockJoin stage80 loD85_ok

  have stage90 := packedBlockJoin stage85 loD90_ok

  have stage95 := packedBlockJoin stage90 loD95_ok

  have stage100 := packedBlockJoin stage95 loD100_ok

  have stage105 := packedBlockJoin stage100 loD105_ok

  have stage110 := packedBlockJoin stage105 loD110_ok

  have stage115 := packedBlockJoin stage110 loD115_ok

  have stage120 := packedBlockJoin stage115 loD120_ok

  have stage125 := packedBlockJoin stage120 loD125_ok

  have stage130 := packedBlockJoin stage125 loD130_ok

  have stage135 := packedBlockJoin stage130 loD135_ok

  have stage140 := packedBlockJoin stage135 loD140_ok

  have stage145 := packedBlockJoin stage140 loD145_ok

  have stage150 := packedBlockJoin stage145 loD150_ok

  have stage155 := packedBlockJoin stage150 loD155_ok

  have stage160 := packedBlockJoin stage155 loD160_ok

  have stage165 := packedBlockJoin stage160 loD165_ok

  have stage170 := packedBlockJoin stage165 loD170_ok

  have stage175 := packedBlockJoin stage170 loD175_ok

  have stage180 := packedBlockJoin stage175 loD180_ok

  have stage185 := packedBlockJoin stage180 loD185_ok

  have stage190 := packedBlockJoin stage185 loD190_ok

  have stage195 := packedBlockJoin stage190 loD195_ok

  have stage200 := packedBlockJoin stage195 loD200_ok

  have stage205 := packedBlockJoin stage200 loD205_ok

  have stage210 := packedBlockJoin stage205 loD210_ok

  have stage215 := packedBlockJoin stage210 loD215_ok

  have stage220 := packedBlockJoin stage215 loD220_ok

  have stage225 := packedBlockJoin stage220 loD225_ok

  have stage230 := packedBlockJoin stage225 loD230_ok

  have stage235 := packedBlockJoin stage230 loD235_ok

  have stage240 := packedBlockJoin stage235 loD240_ok

  have stage245 := packedBlockJoin stage240 loD245_ok

  have stage250 := packedBlockJoin stage245 loD250_ok

  have stage255 := packedBlockJoin stage250 loD255_ok

  have stage260 := packedBlockJoin stage255 loD260_ok

  have stage265 := packedBlockJoin stage260 loD265_ok

  have stage270 := packedBlockJoin stage265 loD270_ok

  have stage275 := packedBlockJoin stage270 loD275_ok

  have stage280 := packedBlockJoin stage275 loD280_ok

  have stage285 := packedBlockJoin stage280 loD285_ok

  have stage290 := packedBlockJoin stage285 loD290_ok

  have stage295 := packedBlockJoin stage290 loD295_ok

  have stage298 := packedBlockJoin stage295 loD298_ok

  exact stage298

end PackedBench


namespace AnalyticPacking
open Polynomial Finset

lemma eval_split (b : ℕ) (p : ℕ[X]) :
    p.eval b = p.coeff 0 + b * p.divX.eval b := by
  have h := congrArg (fun q : ℕ[X] => q.eval b) (Polynomial.X_mul_divX_add p)
  simpa only [eval_add, eval_mul, eval_X, eval_C, add_comm] using h.symm

lemma digit (b j : ℕ) (p : ℕ[X]) (hb : 0 < b)
    (h : ∀ k ≤ j, p.coeff k < b) : (p.eval b / b^j) % b = p.coeff j := by
  induction j generalizing p with
  | zero =>
    rw [pow_zero, Nat.div_one, eval_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (h 0 (by omega))]
  | succ j ih =>
    have step : p.eval b / b = p.divX.eval b := by
      rw [eval_split, Nat.add_mul_div_left _ _ hb, Nat.div_eq_of_lt (h 0 (by omega)), Nat.zero_add]
    rw [pow_succ', ← Nat.div_div_eq_div_mul, step, ih p.divX, coeff_divX]
    intro k hk
    rw [coeff_divX]
    exact h _ (by omega)

lemma coeff_convolution (p q : ℕ[X]) (j : ℕ) :
    (p*q).coeff j = ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i k => p.coeff i * q.coeff k) j

lemma digit_product (b j P Q : ℕ) (p q : ℕ[X]) (hp : ∀ k ≤ j, p.coeff k ≤ P)
    (hq : ∀ k ≤ j, q.coeff k ≤ Q) (hb : (j+1) * (P*Q) < b) :
    (p.eval b * q.eval b / b^j) % b =
      ∑ i ∈ range (j+1), p.coeff i * q.coeff (j-i) := by
  rw [← eval_mul, ← coeff_convolution]
  apply digit b j _ (by omega)
  intro k hk
  rw [coeff_convolution]
  calc
    _ ≤ ∑ _i ∈ range (k+1), P*Q := by
      apply sum_le_sum
      intro i hi
      have hi' := mem_range.mp hi
      exact Nat.mul_le_mul (hp i (by omega)) (hq (k-i) (by omega))
    _ = (k+1)*(P*Q) := by simp
    _ ≤ (j+1)*(P*Q) := Nat.mul_le_mul_right _ (by omega)
    _ < b := hb

noncomputable def digitsPoly (M : ℕ) (f : ℕ → ℕ) : ℕ[X] := ∑ i ∈ range (M+1), monomial i (f i)

lemma digitsPoly_coeff (M i : ℕ) (f : ℕ → ℕ) (hi : i ≤ M) :
    (digitsPoly M f).coeff i = f i := by
  simp [digitsPoly, finsetSum_coeff, coeff_monomial, show i < M+1 by omega]

lemma digitsPoly_eval (M b : ℕ) (f : ℕ → ℕ) :
    (digitsPoly M f).eval b = ∑ i ∈ range (M+1), f i * b^i := by
  simp [digitsPoly, eval_finsetSum, eval_monomial]

lemma packed_convolution (b j M P Q : ℕ) (f g : ℕ → ℕ)
    (hj : j ≤ M) (hf : ∀ k ≤ j, f k ≤ P) (hg : ∀ k ≤ j, g k ≤ Q)
    (hb : (j+1)*(P*Q) < b) :
    ((∑ i ∈ range (M+1), f i * b^i) * (∑ i ∈ range (M+1), g i * b^i) / b^j) % b =
      ∑ i ∈ range (j+1), f i * g (j-i) := by
  rw [← digitsPoly_eval M b f, ← digitsPoly_eval M b g,
    digit_product b j P Q (digitsPoly M f) (digitsPoly M g)]
  · apply sum_congr rfl
    intro i hi
    have hi' := mem_range.mp hi
    rw [digitsPoly_coeff, digitsPoly_coeff] <;> omega
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hf _ hk
  · intro k hk
    rw [digitsPoly_coeff _ _ _ (by omega)]
    exact hg _ hk
  · exact hb

end AnalyticPacking



namespace PackedBench
def lane (base index x : ℕ) := x / base^index % base

lemma guard_bit (w L k : ℕ) (hk : k<L) : (guardMask w L).testBit (k*w+(w-1)) = true := by
  induction L with
  | zero => omega
  | succ L ih =>
    rw [guardMask, Nat.testBit_or]
    by_cases he : k=L
    · subst k; simp [Nat.testBit_two_pow_self]
    · simp [ih (by omega)]

lemma guard_half (w L k x : ℕ) (hw : 0<w) (hk : k<L) (h : x &&& guardMask w L = 0) :
    lane (2^w) k x < 2^(w-1) := by
  let t := k*w + (w-1)
  have hx := congrArg (fun n : ℕ => n.testBit t) h
  change (x &&& guardMask w L).testBit (k*w + (w-1)) = (0:ℕ).testBit (k*w + (w-1)) at hx
  simp [guard_bit w L k hk] at hx
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  unfold lane
  rw [← pow_mul, Nat.mul_comm w k, ← Nat.shiftRight_eq_div_pow, Nat.testBit_mod_two_pow,
      Nat.testBit_shiftRight]
  by_cases he : i < w
  · have hi' : i=w-1 := by omega
    subst i; simp [he,hx]
  · simp [he]

lemma lane_next (b i x : ℕ) : lane b (i+1) x = lane b i (x/b) := by
  simp only [lane, pow_succ', Nat.div_div_eq_div_mul]

lemma lane_add (b k x y : ℕ) (hb : 0 < b) (h : ∀ i ≤ k, lane b i x + lane b i y < b) :
    lane b k (x+y) = lane b k x + lane b k y := by
  induction k generalizing x y with
  | zero =>
    have hh := h 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at hh ⊢
    rw [Nat.add_mod, Nat.mod_eq_of_lt hh]
  | succ k ih =>
    have hh := h 0 (by omega)
    simp only [lane, pow_zero, Nat.div_one] at hh
    have e : (x+y)/b = x/b + y/b := by rw [Nat.add_div hb, if_neg (by omega), Nat.add_zero]
    rw [lane_next, lane_next, lane_next, e, ih]
    intro i hi
    simpa only [← lane_next] using h (i+1) (by omega)

lemma lane_mod (b L k x : ℕ) (hk : k<L) : lane b k (x % b^L) = lane b k x := by
  have e : L=k+((L-k-1)+1) := by omega
  unfold lane
  conv_lhs => rw [e, pow_add, Nat.mod_mul_right_div_self, pow_succ', Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]

lemma checkedSub_sound (w L x y z k : ℕ) (hw : 0<w) (hk : k<L)
    (h : checkedSub (L*w) (guardMask w L) x y = some z) :
    (lane (2^w) k z : ℤ) = (lane (2^w) k x : ℤ) - lane (2^w) k y := by
  unfold checkedSub at h
  simp only [Nat.shiftLeft_eq, one_mul, Nat.and_two_pow_sub_one_eq_mod,
    Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  split at h
  · rename_i cond
    injection h with he
    obtain ⟨⟨hxy,hy⟩,hz⟩ := cond
    rw [he] at hz
    have hs : y % (2^(L*w)) + z = x % (2^(L*w)) := by omega
    have hL : 2^(L*w) = (2^w)^L := by rw [← pow_mul, Nat.mul_comm L w]
    rw [hL] at hs hy
    have hbase : 2^(w-1) + 2^(w-1) = 2^w := by
      conv_rhs => rw [show w=w-1+1 by omega, pow_succ, Nat.mul_two]
    have ha := lane_add (2^w) k (y % (2^w)^L) z (Nat.two_pow_pos _) (by
      intro i hi
      have h1 := guard_half w L i _ hw (by omega) hy
      have h2 := guard_half w L i _ hw (by omega) hz
      omega)
    rw [hs, lane_mod _ _ _ _ hk, lane_mod _ _ _ _ hk] at ha
    omega
  · simp_all

end PackedBench




namespace PackedBench
open Polynomial Finset OMA.S_mo_491762
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-491762.R1.lean
lemma row_coefficient (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  classical
  let weight (i j : ℕ) : ℤ :=
    (n.choose i : ℤ)^2 * (n.choose j : ℤ)^2 * ((i+j).choose i : ℤ)
  have gather (i : ℕ) :
      (∑ j ∈ range (n+1), if m = i+j then weight i j else 0) =
      if i ≤ m then weight i (m-i) else 0 := by
    by_cases hi : i ≤ m
    · rw [if_pos hi]
      by_cases hj : m-i ≤ n
      · rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega)]
        · intro j _ hne
          rw [if_neg (by omega)]
      · rw [sum_eq_zero]
        · simp [weight, Nat.choose_eq_zero_of_lt (show n < m-i by omega)]
        · intro j hj'
          have := mem_range.mp hj'
          rw [if_neg (by omega)]
    · rw [if_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  unfold a
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Nat.cast_mul, Nat.cast_pow]
  change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if m = i+j then weight i j else 0) = _
  simp_rw [gather]
  let F (i : ℕ) : ℤ := if i ≤ m then weight i (m-i) else 0
  have support : ∑ i ∈ range (n+1), F i = ∑ i ∈ range (m+1), F i := by
    rcases le_total n m with h | h
    · apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : n < i := by omega
      simp [F, weight, Nat.choose_eq_zero_of_lt this]
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : ¬i ≤ m := by omega
      simp [F, this]
  change ∑ i ∈ range (n+1), F i = _
  rw [support]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [F, weight, h, Nat.add_sub_of_le h]

open Polynomial Finset OMA.S_mo_491762

def natRow (n j : ℕ) : ℕ := ∑ i ∈ range (j+1), n.choose i^2 * n.choose (j-i)^2 * j.choose i

def RowMatch (b L n x : ℕ) : Prop :=
  ∃ p : ℕ[X], p.eval b = x ∧ ∀ j < L, p.coeff j = natRow n j

lemma rowMatch_of_sum {b L n x M : ℕ} (hL : L ≤ M+1)
    (hx : x = ∑ i ∈ range (M+1), natRow n i * b^i) : RowMatch b L n x := by
  refine ⟨AnalyticPacking.digitsPoly M (natRow n), ?_, ?_⟩
  · rw [AnalyticPacking.digitsPoly_eval, hx]
  · intro j hj
    exact AnalyticPacking.digitsPoly_coeff _ _ _ (by omega)

abbrev rowLimit : ℕ := 240 * ((2^300)^2 * (2^300)^2 * 2^239)

lemma row_le_limit (n j : ℕ) (hn : n≤300) (hj : j≤239) : natRow n j ≤ rowLimit := by
  have hc (v : ℕ) : n.choose v ≤ 2^300 :=
    (Nat.choose_le_two_pow n v).trans (Nat.pow_le_pow_right (by decide) hn)
  have hd (v : ℕ) : j.choose v ≤ 2^239 :=
    (Nat.choose_le_two_pow j v).trans (Nat.pow_le_pow_right (by decide) hj)
  calc
    _ ≤ ∑ _i ∈ range (j+1), ((2^300)^2 * (2^300)^2 * 2^239 : ℕ) := by
      apply Finset.sum_le_sum
      intro i hi
      exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left (hc _) 2)
        (Nat.pow_le_pow_left (hc _) 2)) (hd _)
    _ = (j+1) * _ := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (by omega)

lemma row_coeff_nat (n j : ℕ) : (natRow n j : ℤ) = (a n).coeff j := by
  rw [row_coefficient]
  simp [natRow]

set_option maxRecDepth 20000 in
lemma lane_prod {L n t x y j : ℕ} (hx : RowMatch (2^4096) L n x)
    (hy : RowMatch (2^4096) L t y) (hn : n≤300) (ht : t≤300) (hj : j<L) (hL : L≤240) :
    (lane (2^4096) j (x*y) : ℤ) = ((a n)*(a t)).coeff j := by
  obtain ⟨p,hp,hpc⟩ := hx
  obtain ⟨q,hq,hqc⟩ := hy
  have high : 240*(rowLimit*rowLimit) < 2^4096 := by decide +kernel
  have jj : j ≤ 239 := by omega
  have pro := AnalyticPacking.digit_product (2^4096) j rowLimit rowLimit p q
    (by intro k hk; rw [hpc _ (hk.trans_lt hj)]; exact row_le_limit _ _ hn (hk.trans jj))
    (by intro k hk; rw [hqc _ (hk.trans_lt hj)]; exact row_le_limit _ _ ht (hk.trans jj))
    (lt_of_le_of_lt (Nat.mul_le_mul_right _ (show j+1≤240 by omega)) high)
  rw [hp,hq] at pro
  unfold lane
  rw [pro, Nat.cast_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i k => (a n).coeff i * (a t).coeff k)]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  rw [hpc i ((Nat.le_of_lt_succ hi').trans_lt hj), hqc (j-i) ((Nat.sub_le _ _).trans_lt hj), Nat.cast_mul, row_coeff_nat, row_coeff_nat]

end PackedBench

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-491762.R1.lean
namespace YWBNewton
open Finset Polynomial OMA.S_mo_491762
open scoped fwdDiff

lemma difference_zero (k : ℕ) :
    (fwdDiff (1 : ℕ))^[k] (0 : ℕ → ℤ) = 0 := by
  ext n
  simp [fwdDiff_iter_eq_sum_shift]

lemma difference_weaken (f : ℕ → ℤ) {d k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hd : d ≤ k) : (fwdDiff 1)^[k] f = 0 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [Nat.add_comm, Function.iterate_add_apply, h, difference_zero]

lemma difference_product (k : ℕ) (f g : ℕ → ℤ) (p q : ℕ)
    (hf : (fwdDiff 1)^[p] f = 0) (hg : (fwdDiff 1)^[q] g = 0)
    (hk : p + q ≤ k + 1) : (fwdDiff 1)^[k] (f * g) = 0 := by
  induction k generalizing f g p q with
  | zero =>
    rcases (show p = 0 ∨ q = 0 by omega) with rfl | rfl
    · simp [show f = 0 from hf]
    · simp [show g = 0 from hg]
  | succ k ih =>
    cases p with
    | zero => simpa [show f = 0 from hf] using difference_zero (k+1)
    | succ p =>
      cases q with
      | zero => simpa [show g = 0 from hg] using difference_zero (k+1)
      | succ q =>
        have hshift : (fwdDiff 1)^[q+1] (fun x => g (x+1)) = 0 := by
          ext x
          rw [fwdDiff_iter_comp_add, hg]
          rfl
        have hprod : fwdDiff 1 (f*g) =
            fwdDiff 1 f * (fun x => g (x+1)) + f * fwdDiff 1 g := by
          ext x
          simp only [fwdDiff, Pi.mul_apply, Pi.add_apply]
          ring
        rw [Function.iterate_succ_apply, hprod, fwdDiff_iter_add,
          ih _ _ p (q+1) (by simpa only [Function.iterate_succ_apply] using hf) hshift (by omega),
          ih _ _ (p+1) q hf (by simpa only [Function.iterate_succ_apply] using hg) (by omega),
          add_zero]

lemma difference_choose (i : ℕ) :
    (fwdDiff 1)^[i+1] (fun n : ℕ => (n.choose i : ℤ)) = 0 := by
  have h := fwdDiff_iter_choose 0 i
  simp only [Nat.add_zero, Nat.choose_zero_right, Nat.cast_one] at h
  rw [Function.iterate_succ_apply', h, fwdDiff_const]
  rfl

lemma difference_choose_squared (i : ℕ) :
    (fwdDiff 1)^[2*i+1] (fun n : ℕ => (n.choose i : ℤ)^2) = 0 := by
  simpa only [pow_two, Pi.mul_def] using difference_product (2*i+1)
    (fun n : ℕ => (n.choose i : ℤ)) (fun n : ℕ => (n.choose i : ℤ))
    (i+1) (i+1) (difference_choose i) (difference_choose i) (by omega)

lemma row_coefficient (n m : ℕ) :
    (a n).coeff m = ∑ i ∈ range (m+1),
      (n.choose i : ℤ)^2 * (n.choose (m-i) : ℤ)^2 * (m.choose i : ℤ) := by
  classical
  let weight (i j : ℕ) : ℤ :=
    (n.choose i : ℤ)^2 * (n.choose j : ℤ)^2 * ((i+j).choose i : ℤ)
  have gather (i : ℕ) :
      (∑ j ∈ range (n+1), if m = i+j then weight i j else 0) =
      if i ≤ m then weight i (m-i) else 0 := by
    by_cases hi : i ≤ m
    · rw [if_pos hi]
      by_cases hj : m-i ≤ n
      · rw [sum_eq_single_of_mem (m-i) (mem_range.mpr (by omega))]
        · rw [if_pos (by omega)]
        · intro j _ hne
          rw [if_neg (by omega)]
      · rw [sum_eq_zero]
        · simp [weight, Nat.choose_eq_zero_of_lt (show n < m-i by omega)]
        · intro j hj'
          have := mem_range.mp hj'
          rw [if_neg (by omega)]
    · rw [if_neg hi]
      exact sum_eq_zero fun j _ => if_neg (by omega)
  unfold a
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, Nat.cast_mul, Nat.cast_pow]
  change (∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
    if m = i+j then weight i j else 0) = _
  simp_rw [gather]
  let F (i : ℕ) : ℤ := if i ≤ m then weight i (m-i) else 0
  have support : ∑ i ∈ range (n+1), F i = ∑ i ∈ range (m+1), F i := by
    rcases le_total n m with h | h
    · apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : n < i := by omega
      simp [F, weight, Nat.choose_eq_zero_of_lt this]
    · symm
      apply sum_subset (range_mono (by omega))
      intro i _ hi
      simp only [mem_range, not_lt] at hi
      have : ¬i ≤ m := by omega
      simp [F, this]
  change ∑ i ∈ range (n+1), F i = _
  rw [support]
  apply sum_congr rfl
  intro i hi
  have h : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp [F, weight, h, Nat.add_sub_of_le h]

lemma difference_row (m : ℕ) :
    (fwdDiff 1)^[2*m+1] (fun n => (a n).coeff m) = 0 := by
  classical
  have rows : (fun n => (a n).coeff m) =
      ∑ i ∈ range (m+1), (m.choose i : ℤ) •
        ((fun n : ℕ => (n.choose i : ℤ)^2) * (fun n : ℕ => (n.choose (m-i) : ℤ)^2)) := by
    funext n
    rw [row_coefficient]
    simp [Finset.sum_apply, mul_comm]
  rw [rows, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  intro i hi
  have hi' := mem_range.mp hi
  rw [fwdDiff_iter_const_smul, difference_product (2*m+1) _ _ (2*i+1) (2*(m-i)+1)
    (difference_choose_squared i) (difference_choose_squared (m-i)) (by omega), smul_zero]

lemma difference_sub (k : ℕ) (f g : ℕ → ℤ) :
    (fwdDiff 1)^[k] (f-g) = (fwdDiff 1)^[k] f - (fwdDiff 1)^[k] g := by
  funext n
  simp [fwdDiff_iter_eq_sum_shift, mul_sub, sum_sub_distrib]

lemma difference_after (f : ℕ → ℤ) {d t k : ℕ}
    (h : (fwdDiff 1)^[d] f = 0) (hk : d ≤ k+t) :
    (fwdDiff 1)^[k] ((fwdDiff 1)^[t] f) = 0 := by
  rw [← Function.iterate_add_apply]
  exact difference_weaken f h hk

lemma difference_gap (m : ℕ) :
    (fwdDiff 1)^[2*m-2+1] (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) = 0 := by
  let row (i : ℕ) (n : ℕ) : ℤ := (a n).coeff i
  have shape : (fun n => (a n * a (n+2) - a (n+1)^2).coeff m) =
      ∑ ij ∈ antidiagonal m,
        (row ij.1 * (fwdDiff 1)^[2] (row ij.2) -
          fwdDiff 1 (row ij.1) * fwdDiff 1 (row ij.2)) := by
    funext n
    have det : a n * a (n+2) - a (n+1)^2 =
        a n * ((a (n+2) - a (n+1)) - (a (n+1) - a n)) -
          (a (n+1) - a n) * (a (n+1) - a n) := by ring
    rw [det, coeff_sub, coeff_mul, coeff_mul, ← sum_sub_distrib, Finset.sum_apply]
    apply sum_congr rfl
    intro ij _
    simp [row, fwdDiff, coeff_sub, Function.iterate_succ_apply]
  rw [shape, fwdDiff_iter_finsetSum]
  apply sum_eq_zero
  rintro ⟨i,j⟩ hij
  have hsum : i+j=m := mem_antidiagonal.mp hij
  rw [difference_sub]
  have hsecond (s : ℕ) :
      (fwdDiff 1)^[2*s-1] ((fwdDiff 1)^[2] (row s)) = 0 :=
    difference_after _ (difference_row s) (by omega)
  have hfirst (s : ℕ) :
      (fwdDiff 1)^[2*s] (fwdDiff 1 (row s)) = 0 := by
    simpa only [Function.iterate_one] using
      (difference_after (row s) (d := 2*s+1) (k := 2*s) (t := 1) (difference_row s) (by omega))
  have hleft : (fwdDiff 1)^[2*m-2+1] (row i * (fwdDiff 1)^[2] (row j)) = 0 := by
    by_cases hj : j = 0
    · subst j
      have h : (fwdDiff 1)^[2] (row 0) = 0 := hsecond 0
      rw [h, mul_zero, difference_zero]
    · exact difference_product _ _ _ (2*i+1) (2*j-1) (difference_row i) (hsecond j) (by omega)
  have hright := difference_product (2*m-2+1) _ _ (2*i) (2*j)
    (hfirst i) (hfirst j) (by omega)
  exact sub_eq_zero.mpr (hleft.trans hright.symm)

lemma newton_evaluation (f : ℕ → ℤ) (d n : ℕ)
    (h : (fwdDiff 1)^[d+1] f = 0) :
    f n = ∑ r ∈ range (d+1), (n.choose r : ℤ) * (fwdDiff 1)^[r] f 0 := by
  have hn := shift_eq_sum_fwdDiff_iter 1 f n 0
  simp only [zero_add, nsmul_eq_mul, Nat.cast_id, mul_one] at hn
  rw [hn]
  rcases le_total n d with hnd | hdn
  · apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    simp [Nat.choose_eq_zero_of_lt (show n < r by omega)]
  · symm
    apply sum_subset (range_mono (by omega))
    intro r _ hr
    simp only [mem_range, not_lt] at hr
    rw [difference_weaken _ h hr]
    simp

lemma gap_nonneg_of_differences (m n : ℕ)
    (h : ∀ r ≤ 2*m-2,
      0 ≤ (fwdDiff 1)^[r] (fun t => (a t * a (t+2) - a (t+1)^2).coeff m) 0) :
    0 ≤ (a n * a (n+2) - a (n+1)^2).coeff m := by
  let g (t : ℕ) := (a t * a (t+2) - a (t+1)^2).coeff m
  change 0 ≤ g n
  rw [newton_evaluation g (2*m-2) n (difference_gap m)]
  apply sum_nonneg
  intro r hr
  exact mul_nonneg (Int.natCast_nonneg _) (h r (Nat.lt_succ_iff.mp (mem_range.mp hr)))

end YWBNewton

namespace PackedBench
open scoped fwdDiff
def Models (digit : Nat → Nat) (f : Nat → ℤ) (xs : List Nat) : Prop :=
  ∀ i v, xs[i]? = some v → (digit v : ℤ) = f i

def Sound (digit : Nat → Nat) (sub : Nat → Nat → Option Nat) : Prop :=
  ∀ a b c, sub a b = some c → (digit c : ℤ) = (digit a : ℤ) - digit b

lemma zip_spec {digit sub} (hs : Sound digit sub) (xs : List Nat)
    (prev : Nat) (ys : List Nat) (f : Nat → ℤ)
    (hp : (digit prev : ℤ) = f 0) (hx : Models digit (fun i => f (i+1)) xs)
    (hz : zipDiff sub prev xs = some ys) :
    ys.length = xs.length ∧ Models digit (fwdDiff 1 f) ys := by
  induction xs generalizing prev ys f with
  | nil =>
    simp [zipDiff] at hz
    subst ys
    exact ⟨rfl, by simp [Models]⟩
  | cons a as ih =>
    cases ha : sub a prev with
    | none => simp [zipDiff, ha] at hz
    | some v =>
      cases ht : zipDiff sub a as with
      | none => simp [zipDiff, ha, ht] at hz
      | some tail =>
        simp [zipDiff, ha, ht] at hz
        subst ys
        have h0 := hx 0 a (by simp)
        have hn : Models digit (fun i => f ((i+1)+1)) as := by
          intro i z h
          exact hx (i+1) z (by simpa using h)
        obtain ⟨hlen, hm⟩ := ih a tail (fun i => f (i+1)) h0 hn ht
        refine ⟨by simp [hlen], ?_⟩
        intro i z h
        cases i with
        | zero =>
          simp at h
          subst z
          simpa [fwdDiff, hp, h0] using hs a prev v ha
        | succ i =>
          exact hm i z (by simpa using h)

lemma diff_spec {digit sub} (hs : Sound digit sub) (xs ys : List Nat) (f : Nat → ℤ)
    (hx : Models digit f xs) (h : diffRow sub xs = some ys) :
    ys.length = xs.length-1 ∧ Models digit (fwdDiff 1 f) ys := by
  cases xs with
  | nil =>
    simp [diffRow] at h
    subst ys
    exact ⟨rfl, by simp [Models]⟩
  | cons x xs =>
    apply zip_spec hs xs x ys f (hx 0 x (by simp)) _ h
    intro i z hz
    exact hx (i+1) z (by simpa using hz)

lemma block_spec {digit sub} (hs : Sound digit sub) (k : Nat) (xs ys : List Nat)
    (f : Nat → ℤ) (hx : Models digit f xs) (h : block sub k xs = some ys) :
    ys.length = xs.length-k ∧ Models digit ((fwdDiff 1)^[k] f) ys := by
  induction k generalizing xs ys f with
  | zero =>
    simp [block] at h
    subst ys
    exact ⟨by simp, hx⟩
  | succ k ih =>
    cases ht : diffRow sub xs with
    | none => simp [block, ht] at h
    | some next =>
      simp [block, ht] at h
      obtain ⟨hl, hm⟩ := diff_spec hs xs next f hx ht
      obtain ⟨hl', hm'⟩ := ih next ys _ hm h
      exact ⟨by omega, by simpa [Function.iterate_succ_apply] using hm'⟩

lemma block_add (sub : Nat → Nat → Option Nat) (a b : Nat) (xs : List Nat) :
    block sub (a+b) xs = (block sub a xs).bind (block sub b) := by
  induction a generalizing xs with
  | zero => simp [block]
  | succ a ih =>
    rw [Nat.succ_add]
    cases h : diffRow sub xs <;> simp [block, h, ih]

lemma nonneg_differences {digit sub} (hs : Sound digit sub) (k : Nat) (xs ys : List Nat)
    (f : Nat → ℤ) (hx : Models digit f xs) (h : block sub k xs = some ys)
    {r : Nat} (hr : r ≤ k) (hl : r < xs.length) : 0 ≤ (fwdDiff 1)^[r] f 0 := by
  rw [show k = r+(k-r) by omega, block_add] at h
  cases h' : block sub r xs with
  | none => simp [h'] at h
  | some mid =>
    obtain ⟨hn,hm⟩ := block_spec hs r xs mid f hx h'
    have hp : 0 < mid.length := by omega
    rw [← hm 0 mid[0] (List.getElem?_eq_getElem hp)]
    exact Int.natCast_nonneg _

lemma gapRows_spec {digit sub} (hs : Sound digit sub) (xs ys : List Nat) (f : Nat → ℤ)
    (hp : ∀ i a b c, xs[i]? = some a → xs[i+1]? = some b → xs[i+2]? = some c →
      (digit (a*c) : ℤ) - digit (b*b) = f i)
    (h : gapRows sub xs = some ys) :
    ys.length = xs.length-2 ∧ Models digit f ys := by
  induction xs generalizing ys f with
  | nil =>
    simp [gapRows] at h
    subst ys
    exact ⟨rfl, by simp [Models]⟩
  | cons a xs ih =>
    cases xs with
    | nil =>
      simp [gapRows] at h
      subst ys
      exact ⟨rfl, by simp [Models]⟩
    | cons b xs =>
      cases xs with
      | nil =>
        simp [gapRows] at h
        subst ys
        exact ⟨rfl, by simp [Models]⟩
      | cons c rest =>
        cases hd : sub (a*c) (b*b) with
        | none => simp [gapRows, hd] at h
        | some v =>
          cases ht : gapRows sub (b::c::rest) with
          | none => simp only [gapRows, hd, ht] at h; cases h
          | some tail =>
            have hcons : gapRows sub (a::b::c::rest) = some (v::tail) := by
              change (do let d ← sub (a*c) (b*b); let t ← gapRows sub (b::c::rest); pure (d::t)) = _
              rw [hd, ht]; rfl
            rw [hcons] at h
            injection h with heq
            subst ys
            obtain ⟨hlen, hm⟩ := ih tail (fun k => f (k+1)) (by
              intro k a' b' c' ha hb hc
              exact hp (k+1) a' b' c' (by simpa using ha) (by simpa using hb) (by simpa using hc)) ht
            refine ⟨by simp at hlen ⊢; omega, ?_⟩
            intro i z hz
            cases i with
            | zero =>
              simp at hz
              subst z
              rw [hs _ _ _ hd]
              exact hp 0 a b c rfl rfl rfl
            | succ k =>
              exact hm k z (by simpa using hz)

end PackedBench

namespace PackedBench
open Finset Polynomial OMA.S_mo_491762
open scoped fwdDiff

def samples (N : Nat) : List Nat :=
  (List.range N).map (fun i => packedRow i (if i ≤ 184 then 239 else 150) 4096)

lemma sampleMatch {N L i x : Nat} (hN : N ≤ 301)
    (hL : L ≤ 151 ∨ (N ≤ 185 ∧ L ≤ 240)) (hx : (samples N)[i]? = some x) :
    RowMatch (2^4096) L i x := by
  obtain ⟨hi,hv⟩ := List.getElem?_eq_some_iff.mp hx
  simp [samples] at hi hv
  subst x
  by_cases ht : i ≤ 184
  · rw [if_pos ht]
    exact rowMatch_of_sum (by omega) (MomentCost.packedMomentRow_spec i 239 4096)
  · rw [if_neg ht]
    exact rowMatch_of_sum (by omega) (MomentCost.packedMomentRow_spec i 150 4096)

noncomputable def coeffGap (m n : Nat) : ℤ := (a n * a (n+2) - a (n+1)^2).coeff m

lemma gapModels {N L m : Nat} {xs ys : List Nat} {s : Nat → Nat → Option Nat}
    (hN : N ≤ 301) (hL : L ≤ 151 ∨ (N ≤ 185 ∧ L ≤ 240)) (hm : m < L)
    (hs : Sound (lane (2^4096) m) s)
    (hh : xs = samples N) (hg : gapRows s xs = some ys) :
    Models (lane (2^4096) m) (coeffGap m) ys := by
  subst xs
  apply (gapRows_spec hs (samples N) ys (coeffGap m) _ hg).2
  intro i x y z hx hy hz
  obtain ⟨hi,_⟩ := List.getElem?_eq_some_iff.mp hz
  simp [samples] at hi
  have px := sampleMatch hN hL hx
  have py := sampleMatch hN hL hy
  have pz := sampleMatch hN hL hz
  rw [lane_prod px pz (by omega) (by omega) hm (by omega),
      lane_prod py py (by omega) (by omega) hm (by omega)]
  simp [coeffGap, sq, coeff_sub]

lemma either_range (T m : Nat) (hm : m ≤ 239) (hmT : m ≤ 2*T)
    (hc : m*(4*T-m) < 480*T) : m ≤ 150 ∨ T ≤ 183 := by
  by_contra! h
  have hle : m ≤ 4*T := by omega
  zify [hle] at hc
  have hp : (0:ℤ) ≤ ((m:ℤ)-151) * (4*(T:ℤ)-(m:ℤ)-151) :=
    mul_nonneg (by omega) (by omega)
  nlinarith

lemma finish_with_tables {xsLo xsHi lo hi last : List Nat}
    {sLo sHi : Nat → Nat → Option Nat}
    (rlo : xsLo = samples 301) (rhi : xsHi = samples 185)
    (glo : gapRows sLo xsLo = some lo) (ghi : gapRows sHi xsHi = some hi)
    (hh : block sLo 298 lo = some last)
    (hl : lo.length = 299) (hu : hi.length = 183)
    (hsLo : ∀ m < 151, Sound (lane (2^4096) m) sLo)
    (hsHi : ∀ m < 240, Sound (lane (2^4096) m) sHi)
    (T m : Nat) (hT : 0<T) (hmax : m≤239) (hmT : m≤2*T)
    (hc : m*(4*T-m)<480*T) : 0 ≤ (a (T-1)*a (T+1)-a T^2).coeff m := by
  rcases either_range T m hmax hmT hc with small|bounded
  · have hm' : m < 151 := by omega
    have hx := gapModels (L:=151) (by decide) (Or.inl le_rfl) hm' (hsLo m hm') rlo glo
    cases T with
    | zero => omega
    | succ n =>
      apply YWBNewton.gap_nonneg_of_differences m n
      intro r hr
      exact nonneg_differences (hsLo m hm') 298 lo last (coeffGap m) hx hh (by omega) (by omega)
  · have hm' : m < 240 := by omega
    have hx := gapModels (L:=240) (by decide) (Or.inr ⟨le_rfl,le_rfl⟩) hm' (hsHi m hm') rhi ghi
    cases T with
    | zero => omega
    | succ n =>
      have hn : n < hi.length := by omega
      have he := hx n hi[n] (List.getElem?_eq_getElem hn)
      change 0 ≤ coeffGap m n
      rw [← he]
      exact Int.natCast_nonneg _
end PackedBench
open PackedBench in
theorem PackedBench.fullH3 : OMA.R_mo_491762_R2.H3 := by
  have early : earlySampleRows = samples 185 := by
    rw [earlySampleRows_eq]
    unfold samples
    apply List.map_congr_left
    intro n hn
    simp only [List.mem_range] at hn
    rw [if_pos (by omega : n ≤ 184)]
  have sl : ∀ m < 151, Sound (lane (2^4096) m) loSub := by
    intro m hm x y z h
    apply checkedSub_sound 4096 151 x y z m (by decide) hm
    simpa only [loSub,loGuard_ok] using h
  have sh : ∀ m < 240, Sound (lane (2^4096) m) hiSub := by
    intro m hm x y z h
    apply checkedSub_sound 4096 240 x y z m (by decide) hm
    simpa only [hiSub,hiGuard_ok] using h
  intro T m hT _ hmax hmT hc
  exact finish_with_tables allSampleRows_eq early loD0_ok hiD0_ok loBlockAll
    loD0_length hiD0_length sl sh T m hT hmax hmT hc

/-! Port note: this file is the merged proof `proofs/mo-491762.R2.H3.lean` (credit @ywb10150011),
unchanged except for the import, the name `PackedBench.fullH3` of its main theorem, and the
final `OMA.solution` below. -/

open PackedBench in
/-- The Newton branch of the merged proof: for `m ≤ 150` the gap coefficient is
nonnegative for every `T`. -/
theorem PackedBench.smallM (T m : ℕ) (hT : 0 < T) (hm : m ≤ 150) :
    0 ≤ (OMA.S_mo_491762.a (T - 1) * OMA.S_mo_491762.a (T + 1) -
      OMA.S_mo_491762.a T ^ 2).coeff m := by
  have sl : ∀ m < 151, Sound (lane (2^4096) m) loSub := by
    intro m hm x y z h
    apply checkedSub_sound 4096 151 x y z m (by decide) hm
    simpa only [loSub,loGuard_ok] using h
  have hm' : m < 151 := by omega
  have hx := gapModels (L:=151) (by decide) (Or.inl le_rfl) hm' (sl m hm') allSampleRows_eq loD0_ok
  cases T with
  | zero => omega
  | succ n =>
    apply YWBNewton.gap_nonneg_of_differences m n
    intro r hr
    exact nonneg_differences (sl m hm') 298 loD0 loD298 (coeffGap m) hx loBlockAll
      (by omega) (by rw [loD0_length]; omega)

theorem OMA.solution : OMA.R_mo_491762_R2_H3_R1.H1 := by
  intro T m hT _ hm
  exact PackedBench.smallM T m hT (by omega)
