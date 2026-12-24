import OMAStatements.S_mo_49051
import Mathlib

-- Problem: mo-49051
-- Upstream: https://mathoverflow.net/questions/49051
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_49051
namespace OMA.Aux_mo_49051
variable {R : Type} [CommRing R] {v w : R}

lemma shift (h : v * w = 1) (i : ℤ) :
    S_mo_49051.zpow v w (i+1) = v * S_mo_49051.zpow v w i := by
  match i with
  | .ofNat n => exact pow_succ' v n
  | .negSucc 0 => exact (pow_zero v).trans (by rw [pow_one, h] : (1:R) = v * w^1)
  | .negSucc (n+1) =>
    change w^(n+1) = v * w^(n+1+1)
    rw [pow_succ' w (n+1), ← mul_assoc, h, one_mul]

lemma scale (c : R) (n : ℕ) (f g : ℕ → R) (e : ∀ i, g i = c * f i) :
    finSum n g = c * finSum n f := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, finSum, ih, e, mul_add]

lemma headSum (n : ℕ) (f : ℕ → R) :
    finSum (n+1) f = f 0 + finSum n (fun i => f (i+1)) := by
  induction n with
  | zero => simp [finSum]
  | succ n ih => rw [finSum, ih, finSum, add_assoc]

lemma negPow (v w : R) (n : ℕ) : S_mo_49051.zpow v w (-(n:ℤ)) = w^n := by
  cases n with
  | zero => exact (pow_zero v).trans (pow_zero w).symm
  | succ n => rfl

lemma step (h : v*w = 1) (n : ℕ) :
    qInt v w (n+1) = v * qInt v w n + w^n := by
  unfold qInt
  rw [finSum]
  congr 1
  · apply scale
    intro i
    rw [← shift h]
    congr 1
    omega
  · rw [← negPow v w n]
    congr 1
    omega

lemma alt (h : v*w = 1) (n : ℕ) :
    qInt v w (n+1) = w * qInt v w n + v^n := by
  unfold qInt
  rw [headSum, add_comm]
  congr 1
  · apply scale
    intro i
    have e := shift h ((↑(n+1 : ℕ) : ℤ) - 1 - 2 * ↑(i+1))
    rw [show (n:ℤ)-1-2*i = (↑(n+1 : ℕ) : ℤ)-1-2*↑(i+1 : ℕ)+1 by omega,
      e, ← mul_assoc, mul_comm w, h, one_mul]
  · simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero, add_sub_cancel_right]
    rfl

lemma classicalQ (n : ℕ) : qInt (1:R) 1 n = n := by
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => rw [step (one_mul _), ih, one_mul, one_pow, Nat.cast_succ]

lemma plusQ (h : v*w = 1) (m n : ℕ) :
    qInt v w (m+n) = v^m * qInt v w n + w^n * qInt v w m := by
  induction m with
  | zero => simp [show qInt v w 0 = 0 by rfl]
  | succ m ih =>
    rw [Nat.succ_add, step h, ih, step h m, pow_succ, pow_add]
    ring

lemma cg (h : v*w = 1) (m n : ℕ) (le : n ≤ m) :
    qInt v w m * qInt v w n =
      finSum n (fun j => qInt v w (m + n - 1 - 2 * j)) := by
  induction n generalizing m with
  | zero => exact mul_zero _
  | succ n ih =>
    obtain _ | m := m
    · omega
    rw [headSum]
    have e : (fun i => qInt v w (m+1+(n+1)-1-2*(i+1))) =
        (fun i => qInt v w (m+n-1-2*i)) := by
      funext i
      congr 1
      omega
    rw [e, ← ih m (by omega), show m+1+(n+1)-1-2*0 = m+(n+1) by omega,
      plusQ h m (n+1), alt h m, step h n, pow_succ]
    linear_combination qInt v w m * qInt v w n * h

lemma halfStep (h : v*w = 1) (n : ℕ) :
    qHalf v w (n+1) = v^2 * qHalf v w n + w^(2*n) := by
  unfold qHalf
  rw [finSum]
  congr 1
  · apply scale
    intro i
    rw [sq, mul_assoc, ← shift h, ← shift h]
    congr 1
    omega
  · rw [← negPow v w (2*n)]
    congr 1
    push_cast
    omega

lemma half (h : v*w = 1) (n : ℕ) :
    (v+w) * qHalf v w n = qInt v w (2*n) := by
  induction n with
  | zero => exact mul_zero _
  | succ n ih =>
    rw [halfStep h, Nat.mul_succ, step h, step h (2*n), pow_succ]
    linear_combination v^2 * ih

lemma evenQ (h : v*w = 1) (n : ℕ) (e : n%2 = 0) :
    (v+w) * qHalf v w (n/2) = qInt v w n := by
  rw [half h, show 2*(n/2) = n by omega]

lemma dimA (h : v*w = 1) (a b : ℕ) :
    (v+w) * qDimA2 v w a b =
    qInt v w (a+1) * qInt v w (b+1) * qInt v w (a+b+2) := by
  unfold qDimA2
  split
  · next e => rw [← mul_assoc, ← mul_assoc, evenQ h _ e]
  split
  · next e =>
      rw [← evenQ h (b+1) e]
      ring
  · rw [← evenQ h (a+b+2) (by omega)]
    ring

lemma weylA (h : v*w = 1) (a b : ℕ) :
    weylDen rootA2 v w * qDimA2 v w a b = weylNum rootA2 v w a b := by
  have x : domPair rootA2 a b (1,0) = a+1 := by
    norm_num [domPair, rootA2, rootPair, twoRho]
  have y : domPair rootA2 a b (0,1) = b+1 := by
    norm_num [domPair, rootA2, rootPair, twoRho]
  have z : domPair rootA2 a b (1,1) = a+b+2 := by
    norm_num [domPair, rootA2, rootPair, twoRho]
    omega
  let q := qInt v w
  change q 1 * (q 1 * (q 2 * 1)) * _ =
    q (domPair rootA2 a b (1,0)) * (q (domPair rootA2 a b (0,1)) *
      (q (domPair rootA2 a b (1,1)) * 1))
  have one : q 1 = 1 := by simp [q, step h 0, show qInt v w 0 = 0 by rfl]
  have two : q 2 = v+w := by rw [show q 2 = v*q 1+w^1 from step h 1, one, mul_one, pow_one]
  rw [x,y,z,one,two,mul_one,one_mul,one_mul,dimA h]
  unfold q
  ring

def geom (v : R) : ℕ → R
  | 0 => 0
  | n+1 => geom v n + v^(2*n)

lemma reducePow (h : v*w = 1) (a b : ℕ) (e : b ≤ a) :
    w^a * v^b = w^(a-b) := by
  conv => lhs; lhs; rw [← Nat.sub_add_cancel e, pow_add]
  rw [mul_assoc, ← mul_pow, mul_comm w, h, one_pow, mul_one]

lemma normalQ (h : v*w = 1) (n : ℕ) :
    qInt v w (n+1) = w^n * geom v (n+1) := by
  induction n with
  | zero => simp [step h 0, show qInt v w 0 = 0 by rfl, geom]
  | succ n ih =>
    rw [alt h, ih, geom.eq_2 v (n+1), mul_add, pow_succ' w, ← mul_assoc]
    congr 1
    rw [← pow_succ', two_mul, pow_add v (n+1) (n+1), ← mul_assoc, reducePow h _ _ le_rfl]
    simp

lemma mon (h : v*w = 1) (a b : ℕ) :
    w^a * v^b = S_mo_49051.zpow v w ((b:ℤ)-a) := by
  rcases le_total b a with e|e
  · rw [reducePow h _ _ e, show (b:ℤ)-a = -↑(a-b : ℕ) by omega, negPow]
  · rw [mul_comm, reducePow (show w*v = 1 by rw [mul_comm,h]) _ _ e,
      show (b:ℤ)-a = ↑(b-a : ℕ) by omega]
    rfl

lemma factor6 (v : R) : geom v 6 = geom v 3 * (1 + v^6) := by
  norm_num [geom]
  ring

lemma factor8 (v : R) : geom v 8 = geom v 4 * (1 + v^8) := by
  norm_num [geom]
  ring

lemma factor12 (v : R) : geom v 12 = geom v 6 * (1 + v^12) := by
  norm_num [geom]
  ring

lemma factor15 (v : R) : geom v 15 = geom v 5 * (1 + v^10 + v^20) := by
  norm_num [geom]
  ring

def poly0 (v : R) := v^8 + v^6 + v^2 + v^0

lemma dim0 (h : v*w = 1) : qDimB2Spinor v w = w^4 * poly0 v := by
  unfold poly0
  simp only [mul_add, mon h]
  change (v^4) + (v^2) + (w^2) + (w^4) =
    (v^4) + (v^2) + (w^2) + (w^4)
  ring

lemma polyEq0 (v : R) : geom v 1 * poly0 v = geom v 2 * (1 + v^6) := by
  norm_num [geom, poly0]
  ring

lemma fixed0 (h : v*w = 1) : weylDen rootB2 v w * qDimB2Spinor v w =
    weylNum rootB2 v w 1 0 := by
  change (qInt v w 1 * (qInt v w 2 * (qInt v w 3 * (qInt v w 4 * (1))))) * qDimB2Spinor v w = qInt v w 2 * (qInt v w 2 * (qInt v w 4 * (qInt v w 6 * (1))))
  rw [dim0 h, normalQ h 0, normalQ h 1, normalQ h 2, normalQ h 3, normalQ h 5]
  have u : geom v 1 = 1 := by simp [geom]
  norm_num only [u, factor6]
  have p := polyEq0 v
  try rw [u] at p
  linear_combination w^10 * geom v 2 * geom v 3 * geom v 4 * p

def poly1 (v : R) := v^12 + v^8 + v^6 + v^4 + v^0

lemma dim1 (h : v*w = 1) : qDimB2Vector v w = w^6 * poly1 v := by
  unfold poly1
  simp only [mul_add, mon h]
  change (v^6) + (v^2) + 1 + (w^2) + (w^6) =
    (v^6) + (v^2) + (v^0) + (w^2) + (w^6)
  ring

lemma polyEq1 (v : R) : geom v 2 * poly1 v = geom v 5 * (1 + v^6) := by
  norm_num [geom, poly1]
  ring

lemma fixed1 (h : v*w = 1) : weylDen rootB2 v w * qDimB2Vector v w =
    weylNum rootB2 v w 0 1 := by
  change (qInt v w 1 * (qInt v w 2 * (qInt v w 3 * (qInt v w 4 * (1))))) * qDimB2Vector v w = qInt v w 1 * (qInt v w 4 * (qInt v w 5 * (qInt v w 6 * (1))))
  rw [dim1 h, normalQ h 0, normalQ h 1, normalQ h 2, normalQ h 3, normalQ h 4, normalQ h 5]
  have u : geom v 1 = 1 := by simp [geom]
  norm_num only [u, factor6]
  have p := polyEq1 v
  try rw [u] at p
  linear_combination w^12 * geom v 3 * geom v 4 * p

def poly2 (v : R) := v^16 + v^14 + v^12 + v^10 + v^8 + v^8 + v^6 + v^4 + v^2 + v^0

lemma dim2 (h : v*w = 1) : qDimB2Adjoint v w = w^8 * poly2 v := by
  unfold poly2
  simp only [mul_add, mon h]
  change (v^8) + (v^6) + (v^4) + (v^2) + 2 + (w^2) + (w^4) + (w^6) + (w^8) =
    (v^8) + (v^6) + (v^4) + (v^2) + (v^0) + (v^0) + (w^2) + (w^4) + (w^6) + (w^8)
  ring

lemma polyEq2 (v : R) : geom v 1 * poly2 v = geom v 5 * (1 + v^8) := by
  norm_num [geom, poly2]
  ring

lemma fixed2 (h : v*w = 1) : weylDen rootB2 v w * qDimB2Adjoint v w =
    weylNum rootB2 v w 2 0 := by
  change (qInt v w 1 * (qInt v w 2 * (qInt v w 3 * (qInt v w 4 * (1))))) * qDimB2Adjoint v w = qInt v w 3 * (qInt v w 2 * (qInt v w 5 * (qInt v w 8 * (1))))
  rw [dim2 h, normalQ h 0, normalQ h 1, normalQ h 2, normalQ h 3, normalQ h 4, normalQ h 7]
  have u : geom v 1 = 1 := by simp [geom]
  norm_num only [u, factor8]
  have p := polyEq2 v
  try rw [u] at p
  linear_combination w^14 * geom v 2 * geom v 3 * geom v 4 * p

def poly3 (v : R) := v^20 + v^18 + v^12 + v^10 + v^8 + v^2 + v^0

lemma dim3 (h : v*w = 1) : qDimG2Fund v w = w^10 * poly3 v := by
  unfold poly3
  simp only [mul_add, mon h]
  change (v^10) + (v^8) + (v^2) + 1 + (w^2) + (w^8) + (w^10) =
    (v^10) + (v^8) + (v^2) + (v^0) + (w^2) + (w^8) + (w^10)
  ring

lemma polyEq3 (v : R) : geom v 4 * poly3 v = geom v 2 * geom v 7 * (1 + v^12) := by
  norm_num [geom, poly3]
  ring

lemma fixed3 (h : v*w = 1) : weylDen rootG2 v w * qDimG2Fund v w =
    weylNum rootG2 v w 1 0 := by
  change (qInt v w 1 * (qInt v w 3 * (qInt v w 4 * (qInt v w 5 * (qInt v w 6 * (qInt v w 9 * (1))))))) * qDimG2Fund v w = qInt v w 2 * (qInt v w 3 * (qInt v w 5 * (qInt v w 7 * (qInt v w 9 * (qInt v w 12 * (1))))))
  rw [dim3 h, normalQ h 0, normalQ h 1, normalQ h 2, normalQ h 3, normalQ h 4, normalQ h 5, normalQ h 6, normalQ h 8, normalQ h 11]
  have u : geom v 1 = 1 := by simp [geom]
  norm_num only [u, factor12]
  have p := polyEq3 v
  try rw [u] at p
  linear_combination w^32 * geom v 3 * geom v 5 * geom v 6 * geom v 9 * p

def poly4 (v : R) := v^36 + v^30 + v^28 + v^26 + v^24 + v^20 + v^18 + v^18 + v^16 + v^12 + v^10 + v^8 + v^6 + v^0

lemma dim4 (h : v*w = 1) : qDimG2Adjoint v w = w^18 * poly4 v := by
  unfold poly4
  simp only [mul_add, mon h]
  change (v^18) + (v^12) + (v^10) + (v^8) + (v^6) + (v^2) + 2 + (w^2) + (w^6) + (w^8) + (w^10) + (w^12) + (w^18) =
    (v^18) + (v^12) + (v^10) + (v^8) + (v^6) + (v^2) + (v^0) + (v^0) + (w^2) + (w^6) + (w^8) + (w^10) + (w^12) + (w^18)
  ring

lemma polyEq4 (v : R) : geom v 3 * poly4 v = geom v 7 * (1 + v^8) * (1 + v^10 + v^20) := by
  norm_num [geom, poly4]
  ring

lemma fixed4 (h : v*w = 1) : weylDen rootG2 v w * qDimG2Adjoint v w =
    weylNum rootG2 v w 0 1 := by
  change (qInt v w 1 * (qInt v w 3 * (qInt v w 4 * (qInt v w 5 * (qInt v w 6 * (qInt v w 9 * (1))))))) * qDimG2Adjoint v w = qInt v w 1 * (qInt v w 6 * (qInt v w 7 * (qInt v w 8 * (qInt v w 9 * (qInt v w 15 * (1))))))
  rw [dim4 h, normalQ h 0, normalQ h 2, normalQ h 3, normalQ h 4, normalQ h 5, normalQ h 6, normalQ h 7, normalQ h 8, normalQ h 14]
  have u : geom v 1 = 1 := by simp [geom]
  norm_num only [u, factor8, factor15]
  have p := polyEq4 v
  try rw [u] at p
  linear_combination w^40 * geom v 4 * geom v 5 * geom v 6 * geom v 9 * p

end OMA.Aux_mo_49051
open OMA.Aux_mo_49051

theorem OMA.solution : type_of% @OMA.S_mo_49051.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro R _ v w h
    refine ⟨?_, classicalQ, ?_, cg h⟩
    · intro n
      rw [negPow]
      change _ = v^n - w^n
      linear_combination alt h n - step h n
    · intro n
      induction n with
      | zero => rfl
      | succ n ih => rw [step (show w*v = 1 by rw [mul_comm,h]), alt h, ih]
  · intro R _ v w h a b
    refine ⟨weylA h a b, ?_⟩
    have e := dimA (R := R) (one_mul 1) a b
    rw [classicalQ, classicalQ, classicalQ, one_add_one_eq_two] at e
    rw [Nat.cast_mul, Nat.cast_mul]
    exact e
  · intro R _ v w h
    refine ⟨fixed0 h, ?_, fixed1 h, ?_, fixed2 h, ?_⟩
    · rw [dim0 (one_mul 1)]
      norm_num [poly0]
    · rw [dim1 (one_mul 1)]
      norm_num [poly1]
    · rw [dim2 (one_mul 1)]
      norm_num [poly2]
  · intro R _ v w h
    refine ⟨fixed3 h, ?_, fixed4 h, ?_⟩
    · rw [dim3 (one_mul 1)]
      norm_num [poly3]
    · rw [dim4 (one_mul 1)]
      norm_num [poly4]
