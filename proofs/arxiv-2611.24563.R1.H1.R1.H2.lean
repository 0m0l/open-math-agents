import OMAReductions.R_arxiv_2611_24563_R1_H1_R1
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Tactic.Module
import Mathlib.Tactic.Push
import Mathlib.Tactic.Tauto

/-!
# Strict positivity of all interior Schur coefficients

Credit: @kimihiro64. This proves H2 of the reduction in PR 279784.
The argument also works for Schur index one.

Use an auxiliary series variable X and a polynomial variable Y. The
inverse kernel T gives a family V exp(tT) whose nth coefficient times n!
is the product of the n linear Chern factors translated by t. Extracting
a power of t gives the evaluation of the normalized Chern polynomial
at every positive integral shift s as a coefficient of V (T/X)^s.

Write W = T/X. Euler differentiation gives a positive coupled recurrence
for L = X W'/W and B = X U'/U - L, where U = T'. This controls the
expansion in the basis (1+Y)^a Y^b of weight a+2b. A second induction
constructs the polynomial in s and proves strictness in each required
degree. The final Schur difference follows from adjacent binomial
coefficients. No root-location hypothesis is needed.
-/

/-!
# The inverse series for the rank-two Chern product

Take the two weights to be 1 and Y. The variable X in this part is
the series variable. The inverse kernel has linear coefficient one.
-/

namespace ChernShift
open PowerSeries Finset

abbrev R := Polynomial ℚ
abbrev PS := PowerSeries R
noncomputable def Y : R := Polynomial.X

noncomputable def factorialCoeff (n : ℕ) : R :=
  algebraMap ℚ R (1 / (n.factorial : ℚ))

lemma coeff_factorial (n : ℕ) :
    factorialCoeff (n+1) * ((n : R)+1) = factorialCoeff n := by
  have he : (n : R)+1 = algebraMap ℚ R ((n : ℚ)+1) := by simp
  rw [he, factorialCoeff, factorialCoeff, ← map_mul]
  congr 1
  rw [Nat.factorial_succ]
  push_cast
  field_simp

lemma factorial_cancel (n : ℕ) :
    factorialCoeff n * (n.factorial : R) = 1 := by
  have he : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  rw [he, factorialCoeff, ← map_mul, one_div,
    inv_mul_cancel₀ (by positivity : (n.factorial : ℚ) ≠ 0), map_one]

noncomputable def Eplain (t : R) : PS := rescale t (exp R)

lemma coeff_plain (t : R) (n : ℕ) : coeff n (Eplain t) = t^n * factorialCoeff n := by
  simp [Eplain, coeff_rescale, coeff_exp, factorialCoeff]

lemma plain_zero : Eplain 0 = 1 := by
  ext n
  cases n with
  | zero => simp [coeff_plain, factorialCoeff]
  | succ n => simp [coeff_plain]

lemma plain_derivative (t : R) : derivative R (Eplain t) = C t * Eplain t := by
  refine PowerSeries.ext (fun n => ?_)
  rw [coeff_derivative, coeff_C_mul, coeff_plain, coeff_plain,
    mul_assoc, coeff_factorial, pow_succ]
  ring

noncomputable def inverseKernel : PS := PowerSeries.mk fun n =>
  (-1 : R)^(n-1) * (∑ i ∈ range n, Y^i) * factorialCoeff n

lemma kernel_zero : constantCoeff inverseKernel = 0 := by
  rw [← coeff_zero_eq_constantCoeff, inverseKernel, coeff_mk]
  simp

lemma kernel_unit : IsUnit (coeff 1 inverseKernel) := by
  simp [inverseKernel, coeff_mk, factorialCoeff]

lemma kernel_deriv : derivative R inverseKernel + inverseKernel = Eplain (-Y) := by
  ext n
  rw [map_add, coeff_derivative, coeff_plain, inverseKernel, coeff_mk, coeff_mk,
    Nat.add_sub_cancel, sum_range_succ, mul_assoc _ (factorialCoeff (n+1)),
    coeff_factorial, neg_pow]
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.add_sub_cancel, pow_succ (-1 : R)]
    ring

noncomputable def T : PS := substInvOfIsUnit inverseKernel kernel_unit
noncomputable def U : PS := derivative R T
noncomputable def E (t : R) : PS := subst T (Eplain t)

lemma Tzero : constantCoeff T = 0 := constantCoeff_substInvOfIsUnit _ _
lemma Tsubst : HasSubst T := HasSubst.substInvOfIsUnit _ _
lemma T_eq : subst T inverseKernel = (X : PS) :=
  subst_substInvOfIsUnit_right inverseKernel kernel_zero kernel_unit

lemma Eadd (a b : R) : E a * E b = E (a+b) := by
  unfold E Eplain
  rw [← subst_mul Tsubst, exp_mul_exp_eq_exp_add]

lemma Ezero : E 0 = 1 := by
  have h : subst T (C (1 : R)) = (C 1 : PS) := subst_C _
  rw [E, plain_zero]
  simpa only [map_one] using h

lemma deriv_E (t : R) : derivative R (E t) = C t * U * E t := by
  unfold E U
  rw [derivative_subst Tsubst, plain_derivative, subst_mul Tsubst, subst_C]
  change (C t * subst T (Eplain t) : PS) * derivative R T = _
  ring

lemma U_eq : U = (1 + X * U) * E Y := by
  have h : subst T (derivative R inverseKernel) * U = (1 : PS) := by
    unfold U
    rw [← derivative_subst Tsubst, T_eq, derivative_X]
  have d : E (-Y) * U = 1 + X * U := by
    rw [E, ← kernel_deriv, subst_add Tsubst, T_eq, add_mul, h]
  rw [← d]
  calc
    U = E (-Y) * E Y * U := by rw [Eadd, neg_add_cancel, Ezero, one_mul]
    _ = _ := by ring

lemma series_prod_rule {S : Type} [CommRing S] (f g : PowerSeries S) :
    derivative S (f*g) = derivative S f * g + f * derivative S g := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring

lemma Uprime : derivative R U = C (1+Y) * U^2 + C Y * X * U^3 := by
  have h := congrArg (derivative R) U_eq
  rw [series_prod_rule, map_add, derivative_one, series_prod_rule, derivative_X,
    zero_add, one_mul, deriv_E] at h
  have h' : (1 + X * U) * derivative R U =
      (U + X * derivative R U) * U + (1 + X * U) * C Y * U * U := by
    calc
      _ = (1 + X * U) * ((U + X * derivative R U) * E Y +
        (1 + X * U) * (C Y * U * E Y)) := congrArg (fun a : PS => (1+X*U)*a) h
      _ = (U + X * derivative R U) * ((1 + X * U) * E Y) +
        (1 + X * U) * C Y * U * ((1 + X * U) * E Y) := by ring
      _ = _ := by rw [← U_eq]
  rw [map_add, map_one]
  linear_combination h'

lemma Econst (t : R) : constantCoeff (E t) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, E, coeff_subst' Tsubst]
  rw [finsum_eq_single _ 0]
  · simp [coeff_plain, factorialCoeff]
  · intro n hn
    rw [coeff_zero_eq_constantCoeff_apply, map_pow, Tzero, zero_pow hn, smul_zero]

lemma Uconst : constantCoeff U = 1 := by
  rw [U_eq, map_mul, Econst, map_add, map_mul, constantCoeff_X]
  simp

noncomputable def V : PS := U * E (-(1+Y))

lemma Vconst : constantCoeff V = 1 := by rw [V, map_mul, Econst, Uconst, one_mul]

lemma Vprime : derivative R V = C Y * X * U^2 * V := by
  rw [V, series_prod_rule, Uprime, deriv_E, map_neg]
  ring

noncomputable def Erow (t : R) : PS := V * E t

lemma deriv_equation (t : R) :
    derivative R (Erow t) = (C t * U + C Y * X * U^2) * Erow t := by
  rw [Erow, series_prod_rule, Vprime, deriv_E]
  ring

lemma rowStep (t : R) :
    derivative R (Erow t) = C t * Erow (t+Y) + X * derivative R (Erow (t+Y)) := by
  rw [deriv_equation, deriv_equation, map_add, Erow, Erow, ← Eadd]
  calc
    _ = (C t + C Y * X * U) * U * (V * E t) := by ring
    _ = (C t + C Y * X * U) * ((1 + X * U) * E Y) * (V * E t) := by
      exact congrArg (fun a : PS => (C t + C Y * X * U) * a * (V * E t)) U_eq
    _ = _ := by ring

lemma coeff_rowS (n : ℕ) (t : R) :
    coeff (n+1) (Erow t) * ((n : R)+1) = (t + (n : R)) * coeff n (Erow (t+Y)) := by
  rw [← coeff_derivative, rowStep, map_add, coeff_C_mul]
  cases n with
  | zero => rw [coeff_zero_X_mul, Nat.cast_zero, add_zero, add_zero]
  | succ n =>
    rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ]
    ring

end ChernShift

namespace ChernShift
open PowerSeries Finset

noncomputable def W : PS := PowerSeries.mk fun i => coeff (i+1) T

lemma T_eq_XW : T = X * W := by
  refine PowerSeries.ext (fun n => ?_)
  cases n with
  | zero => rw [coeff_zero_X_mul, coeff_zero_eq_constantCoeff_apply, Tzero]
  | succ n => rw [coeff_succ_X_mul, W, coeff_mk]

lemma Wconst : constantCoeff W = 1 := by
  have h := Uconst
  rw [← coeff_zero_eq_constantCoeff_apply, U, coeff_derivative, Nat.cast_zero,
    zero_add, zero_add, mul_one] at h
  rw [← coeff_zero_eq_constantCoeff_apply, W, coeff_mk]
  exact h

lemma prod_row (n : ℕ) (t : R) :
    (n.factorial : R) * coeff n (Erow t) =
      ∏ i : Fin n, (t + (i.val : R) + ((n-1-i.val : ℕ) : R)*Y) := by
  induction n generalizing t with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply, Erow, map_mul, Vconst, Econst]
    simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Fin.prod_univ_castSucc]
    calc
      _ = (n.factorial : R) * (coeff (n+1) (Erow t) * ((n : R)+1)) := by ring
      _ = (n.factorial : R) * coeff n (Erow (t+Y)) * (t+n) := by rw [coeff_rowS]; ring
      _ = _ := by
        rw [ih, Fin.val_last, Nat.add_sub_cancel, Nat.sub_self, Nat.cast_zero,
          zero_mul, add_zero]
        congr 1
        refine prod_congr rfl (fun i _ => ?_)
        rw [Fin.val_castSucc, show n - i.val = (n-1-i.val)+1 by omega, Nat.cast_add]
        ring

lemma coeff_T_pow (s n : ℕ) (hs : n < s) : coeff n (T^s) = 0 := by
  rw [T_eq_XW, mul_pow, coeff_X_pow_mul', if_neg (not_le.mpr hs)]

lemma coeff_E_sum (n m : ℕ) (hm : m ≤ n) (t : R) :
    coeff m (E t) = ∑ s ∈ range (n+1), t^s * factorialCoeff s * coeff m (T^s) := by
  rw [E, coeff_subst' Tsubst]
  simp only [coeff_plain, smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro s hs
  simp only [Function.mem_support] at hs
  change s ∈ range (n+1)
  rw [mem_range]
  by_contra h
  rw [coeff_T_pow s m (by omega), mul_zero] at hs
  exact hs rfl

lemma coeff_row_sum (n : ℕ) (t : R) :
    coeff n (Erow t) = ∑ s ∈ range (n+1),
      t^s * factorialCoeff s * coeff (n-s) (V * W^s) := by
  rw [Erow, coeff_mul]
  calc
    _ = ∑ p ∈ antidiagonal n, ∑ s ∈ range (n+1),
          coeff p.1 V * (t^s * factorialCoeff s * coeff p.2 (T^s)) := by
      refine sum_congr rfl (fun p hp => ?_)
      have e := mem_antidiagonal.mp hp
      rw [coeff_E_sum n p.2 (by omega), mul_sum]
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl (fun s hs => ?_)
      have he : coeff n (V * T^s) = coeff (n-s) (V * W^s) := by
        rw [T_eq_XW, mul_pow, mul_left_comm, coeff_X_pow_mul',
          if_pos (by have := mem_range.mp hs; omega)]
      rw [← he, coeff_mul, mul_sum]
      refine sum_congr rfl (fun p _ => ?_)
      ring

end ChernShift

namespace ChernShift
open PowerSeries Finset
open OMA.S_arxiv_2611_24563 (chernAtOne schurCoefficient)

lemma prod_linear_coeff (n k s : ℕ) (h : n = k+s) (a : Fin n → R) :
    (∏ i : Fin n, (Polynomial.C (a i) + Polynomial.X)).coeff s =
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ I, a i := by
  have he : (univ : Finset (Fin n)).powersetCard k =
      (univ : Finset (Fin n)).powerset.filter (fun I => I.card = k) := by
    ext I
    simp [Finset.mem_powersetCard]
  rw [prod_add (fun i => Polynomial.C (a i)) (fun _ => Polynomial.X),
    Polynomial.finsetSum_coeff, he, sum_filter]
  refine sum_congr rfl (fun I hI => ?_)
  have hsub := mem_powerset.mp hI
  have hcard := card_le_card hsub
  rw [card_univ, Fintype.card_fin] at hcard
  rw [← map_prod, prod_const, card_sdiff_of_subset hsub, card_univ, Fintype.card_fin,
    Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> first | omega | ring

lemma product_polynomial (n : ℕ) :
    (∏ i : Fin n, (Polynomial.C ((i.val : R) + ((n-1-i.val : ℕ) : R)*Y) +
      Polynomial.X)) =
    ∑ s ∈ range (n+1), Polynomial.C ((n.factorial : R) * factorialCoeff s *
      coeff (n-s) (V * W^s)) * Polynomial.X^s := by
  apply Polynomial.funext
  intro t
  simp only [Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_pow]
  calc
    _ = (n.factorial : R) * coeff n (Erow t) := by
      rw [prod_row]
      refine prod_congr rfl (fun i _ => ?_)
      ring
    _ = _ := by
      rw [coeff_row_sum, mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      ring

lemma series_row_coeff (n k s : ℕ) (h : n = k+s) :
    (∑ I ∈ (univ : Finset (Fin n)).powersetCard k,
      ∏ i ∈ I, ((i.val : R) + ((n-1-i.val : ℕ) : R)*Y)) =
    (n.factorial : R) * factorialCoeff s * coeff k (V * W^s) := by
  rw [← prod_linear_coeff n k s h (fun i => (i.val : R) + ((n-1-i.val : ℕ) : R)*Y),
    product_polynomial, Polynomial.finsetSum_coeff, sum_eq_single_of_mem s
      (mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one,
      show n-s=k by omega]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (by omega), mul_zero]

lemma product_quotient (n k s : ℕ) (h : n = k+s) :
    (n.factorial : R) * factorialCoeff s =
      Polynomial.C (∏ i ∈ range k, ((n : ℚ) - i)) := by
  induction k generalizing s with
  | zero =>
    simp only [zero_add] at h
    rw [h, mul_comm, factorial_cancel, range_zero, prod_empty, map_one]
  | succ k ih =>
    rw [prod_range_succ, map_mul, ← ih (s+1) (by omega),
      show (n : ℚ) - (k : ℚ) = s+1 by rw [h]; push_cast; ring,
      map_add, map_one, map_natCast, mul_assoc, coeff_factorial]

lemma chern_quotient (d k s : ℕ) (h : d+1 = k+s) :
    (chernAtOne k d).map (Int.castRingHom ℚ) =
      Polynomial.C (∏ i ∈ range k, ((d : ℚ)+1-i)) * coeff k (V * W^s) := by
  have e := series_row_coeff (d+1) k s h
  rw [product_quotient _ _ _ h, Nat.cast_add, Nat.cast_one] at e
  rw [← e, chernAtOne, Polynomial.map_sum]
  refine sum_congr rfl (fun I _ => ?_)
  rw [Polynomial.map_prod]
  refine prod_congr rfl (fun i _ => ?_)
  simp [Y]

noncomputable def ringSchur (j : ℕ) (p : R) : ℚ :=
  p.coeff j - p.coeff (j-1)

private lemma falling_cancel (d k : ℕ) (h : k ≤ d + 1) :
    (∏ i ∈ range k, ((d : ℚ) + 1 - (i : ℚ))) ≠ 0 := by
  refine Finset.prod_ne_zero_iff.mpr ?_
  intro i hi
  have hi' : i < d + 1 := lt_of_lt_of_le (mem_range.mp hi) h
  exact sub_ne_zero.mpr (ne_of_gt (by exact_mod_cast hi' : (i : ℚ) < (d : ℚ) + 1))

lemma schur_eval_shifted (k j : ℕ) (hj : 1 ≤ j) (F : R)
    (hF : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ range k, ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-k)) (u : ℕ) :
    F.eval ((u : ℚ)+1) = ringSchur j (coeff k (V * W^(u+1))) := by
  have h := hF (k+u)
  rw [show ((k+u : ℕ) : ℚ)+1-k = (u : ℚ)+1 by push_cast; ring,
    schurCoefficient, if_neg (by omega)] at h
  apply mul_left_cancel₀ (falling_cancel (k+u) k (by omega))
  rw [← h, Int.cast_sub, ringSchur]
  have he := chern_quotient (k+u) k (u+1) (by omega)
  have hh (i : ℕ) := congrArg (fun p : R => p.coeff i) he
  simp only [Polynomial.coeff_map, Int.coe_castRingHom, Polynomial.coeff_C_mul] at hh
  rw [hh j, hh (j-1), mul_sub]

end ChernShift

namespace ChernShift
open PowerSeries Finset

noncomputable def euler (f : PS) := X * derivative R f

lemma euler_coeff (f : PS) (n : ℕ) : coeff n (euler f) = n * coeff n f := by
  cases n with
  | zero => rw [euler, coeff_zero_X_mul, Nat.cast_zero, zero_mul]
  | succ n => rw [euler, coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

lemma euler_prod (f g : PS) : euler (f*g) = euler f * g + f * euler g := by
  rw [euler, series_prod_rule, euler, euler]
  ring

lemma euler_X : euler X = X := by rw [euler, derivative_X, mul_one]
lemma euler_C (t : R) : euler (C t) = 0 := by rw [euler, derivative_C, mul_zero]
lemma euler_add (f g : PS) : euler (f+g) = euler f + euler g := by
  simp only [euler, map_add, mul_add]

noncomputable def D : PS := C Y * X * X * (U * U)
noncomputable def Z : PS := C (1+Y) * X * U + D
noncomputable def L : PS := U * invOfUnit W 1 - 1
noncomputable def B : PS := Z - L

lemma Dzero : constantCoeff D = 0 := by simp [D]
lemma Zzero : constantCoeff Z = 0 := by simp [Z, Dzero]
lemma L_mul_W : (1+L) * W = U := by
  have hw : W * invOfUnit W 1 = 1 := mul_invOfUnit W 1 Wconst
  rw [L, add_sub_cancel, mul_assoc, mul_comm (invOfUnit W 1), hw, mul_one]

lemma Lzero : constantCoeff L = 0 := by
  have h := congrArg constantCoeff L_mul_W
  rw [map_mul, map_add, map_one, Wconst, Uconst, mul_one] at h
  exact add_left_cancel (h.trans (add_zero 1).symm)

lemma Bzero : constantCoeff B = 0 := by rw [B, map_sub, Zzero, Lzero, sub_zero]

lemma euler_U : euler U = U * Z := by rw [euler, Uprime, Z, D]; ring

lemma euler_V : euler V = D * V := by rw [euler, Vprime, D]; ring

lemma euler_W : euler W = L * W := by
  have h : U = W + euler W := by
    rw [U, T_eq_XW, series_prod_rule, derivative_X, one_mul, euler]
  exact add_left_cancel (a := W) (h.symm.trans (by rw [← L_mul_W, add_mul, one_mul]))

lemma euler_Z : euler Z = (Z+D) * (1+Z) := by
  have h : euler D = D * (2+2*Z) := by
    unfold D
    rw [euler_prod, euler_prod, euler_prod, euler_C, euler_X, euler_prod, euler_U]
    ring
  rw [show euler Z = euler (C (1+Y) * X * U + D) from rfl, euler_add, h,
    euler_prod, euler_prod, euler_C, euler_X, euler_U]
  unfold Z
  ring

lemma euler_L : euler L = (1+L) * B := by
  have hw : W ≠ 0 := by
    intro h
    have h0 := Wconst
    rw [h, map_zero] at h0
    exact zero_ne_one h0
  apply mul_right_cancel₀ hw
  have h := congrArg euler L_mul_W
  rw [euler_prod, euler_add, show euler 1 = 0 by rw [euler, derivative_one, mul_zero],
    zero_add, euler_W, euler_U, ← L_mul_W] at h
  rw [B]
  linear_combination h

lemma L_recur : euler L + L = Z + L * B := by rw [euler_L, B]; ring

lemma B_recur : euler B + B = Z + L * L + B * Z + D + D * Z := by
  have h : euler B = euler Z - euler L := by rw [B, euler, map_sub, mul_sub]; rfl
  rw [h, euler_Z, euler_L, B]
  ring

lemma euler_pow (s : ℕ) : euler (W^s) = C (s : R) * L * W^s := by
  induction s with
  | zero => rw [pow_zero, euler, derivative_one, mul_zero, Nat.cast_zero, map_zero, zero_mul, zero_mul]
  | succ s ih =>
    rw [pow_succ, euler_prod, ih, euler_W, Nat.cast_succ, map_add, map_one]
    ring

lemma euler_family (s : ℕ) :
    euler (V * W^s) = (V * W^s) * (D + C (s : R) * L) := by
  rw [euler_prod, euler_V, euler_pow]
  ring

end ChernShift

namespace ChernShift
open Finset

/- The grading counts 1+Y with weight one and Y with weight two.
Strictness means that the pure (1+Y)^n term occurs. -/

inductive Graded : ℕ → R → Prop where
  | zero (n) : Graded n 0
  | atom (a b : ℕ) : Graded (a+2*b) ((1+Y)^a * Y^b)
  | add {n p q} : Graded n p → Graded n q → Graded n (p+q)
  | scale {n p} (c : ℚ) : 0 < c → Graded n p → Graded n (Polynomial.C c * p)

def StrictG (n : ℕ) (p : R) : Prop := Graded n p ∧ 0 < p.eval 0

variable {n m : ℕ} {p q : R}

lemma Graded.mul_atom (hp : Graded n p) (a b : ℕ) :
    Graded (n+(a+2*b)) (p * ((1+Y)^a * Y^b)) := by
  induction hp with
  | zero n => rw [zero_mul]; exact .zero _
  | atom i j =>
    rw [show i+2*j+(a+2*b) = i+a+2*(j+b) by omega]
    convert Graded.atom (i+a) (j+b) using 1
    rw [pow_add, pow_add]
    ring
  | add _ _ ih ih' => rw [add_mul]; exact .add ih ih'
  | scale c hc _ ih => rw [mul_assoc]; exact .scale c hc ih

lemma Graded.mul (hp : Graded n p) (hq : Graded m q) : Graded (n+m) (p*q) := by
  induction hq with
  | zero m => rw [mul_zero]; exact .zero _
  | atom a b => exact hp.mul_atom a b
  | add _ _ ih ih' => rw [mul_add]; exact .add ih ih'
  | scale c hc _ ih => rw [mul_left_comm]; exact .scale c hc ih

lemma Graded.eval0 (hp : Graded n p) : 0 ≤ p.eval 0 := by
  induction hp with
  | zero n => simp
  | atom a b => simp [Y]
  | add _ _ ih ih' => rw [Polynomial.eval_add]; exact add_nonneg ih ih'
  | scale c hc _ ih => rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_nonneg hc.le ih

lemma StrictG.one : StrictG 0 1 := by
  exact ⟨by simpa using Graded.atom 0 0, by simp⟩

lemma StrictG.sigma : StrictG 1 (1+Y) := by
  exact ⟨by simpa using Graded.atom 1 0, by simp [Y]⟩

lemma Graded.rho : Graded 2 Y := by simpa using Graded.atom 0 1

lemma StrictG.add (hp : StrictG n p) (hq : Graded n q) : StrictG n (p+q) :=
  ⟨.add hp.1 hq, by rw [Polynomial.eval_add]; exact add_pos_of_pos_of_nonneg hp.2 hq.eval0⟩

lemma StrictG.add_right (hq : StrictG n q) (hp : Graded n p) : StrictG n (p+q) := by
  rw [add_comm]
  exact hq.add hp

lemma StrictG.mul (hp : StrictG n p) (hq : StrictG m q) : StrictG (n+m) (p*q) :=
  ⟨.mul hp.1 hq.1, by rw [Polynomial.eval_mul]; exact mul_pos hp.2 hq.2⟩

lemma StrictG.scale (hp : StrictG n p) (c : ℚ) (hc : 0 < c) :
    StrictG n (Polynomial.C c * p) :=
  ⟨.scale c hc hp.1, by rw [Polynomial.eval_mul, Polynomial.eval_C]; exact mul_pos hc hp.2⟩

lemma Graded.sum {ι : Type} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, Graded n (f i)) : Graded n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact .zero _
  | @insert i s hi ih =>
    rw [sum_insert hi]
    exact .add (h i (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

lemma StrictG.sum {ι : Type} (s : Finset ι) (f : ι → R)
    (h : ∀ i ∈ s, Graded n (f i)) (i : ι) (hi : i ∈ s) (hp : StrictG n (f i)) :
    StrictG n (∑ j ∈ s, f j) := by
  classical
  rw [← add_sum_erase s f hi]
  exact hp.add (Graded.sum _ _ fun j hj => h j (mem_of_mem_erase hj))

lemma divCoeff_mul (m : ℕ) (hm : 0 < m) (p : R) :
    Polynomial.C (1/(m : ℚ)) * ((m : R) * p) = p := by
  rw [← mul_assoc, ← map_natCast (Polynomial.C : ℚ →+* R) m, ← map_mul, one_div,
    inv_mul_cancel₀ (by positivity : (m : ℚ) ≠ 0), map_one, one_mul]

lemma StrictG.natdiv (hm : 0 < m) (h : StrictG n ((m : R) * p)) : StrictG n p := by
  have hs := h.scale (1/(m : ℚ)) (by positivity)
  rwa [divCoeff_mul m hm] at hs

end ChernShift

namespace ChernShift
open PowerSeries Finset

lemma graded_prod (f g : PS) (n : ℕ)
    (h : ∀ i j : ℕ, i+j=n → Graded n (coeff i f * coeff j g)) :
    Graded n (coeff n (f*g)) := by
  rw [coeff_mul]
  exact Graded.sum _ _ fun p hp => h p.1 p.2 (mem_antidiagonal.mp hp)

lemma graded_prod_zero (f g : PS) (n : ℕ) (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0)
    (h : ∀ i, 0 < i → i < n → Graded i (coeff i f))
    (h' : ∀ i, 0 < i → i < n → Graded i (coeff i g)) :
    Graded n (coeff n (f*g)) := by
  apply graded_prod
  intro i j hij
  by_cases hi : i=0
  · rw [hi, coeff_zero_eq_constantCoeff_apply, hf, zero_mul]; exact .zero _
  by_cases hj : j=0
  · rw [hj, coeff_zero_eq_constantCoeff_apply, hg, mul_zero]; exact .zero _
  exact hij ▸ (h i (by omega) (by omega)).mul (h' j (by omega) (by omega))

lemma graded_D (n : ℕ) (h : ∀ i, i < n → StrictG i (coeff i U)) :
    Graded n (coeff n D) := by
  rw [show D = X * (X * (C Y * (U*U))) by unfold D; ring]
  match n with
  | 0 => rw [coeff_zero_X_mul]; exact .zero _
  | 1 => rw [coeff_succ_X_mul, coeff_zero_X_mul]; exact .zero _
  | n+2 =>
    rw [coeff_succ_X_mul, coeff_succ_X_mul, coeff_C_mul]
    have hp : Graded n (coeff n (U*U)) := by
      apply graded_prod
      intro i j hij
      exact hij ▸ (h i (by omega)).1.mul (h j (by omega)).1
    rw [Nat.add_comm n 2]
    exact Graded.rho.mul hp

lemma strict_Z (n : ℕ) (hn : 0 < n) (h : ∀ i, i < n → StrictG i (coeff i U)) :
    StrictG n (coeff n Z) := by
  have hd := graded_D n h
  obtain _ | n := n
  · omega
  rw [Z, map_add]
  refine StrictG.add ?_ hd
  rw [mul_comm (C (1+Y)), mul_assoc, coeff_succ_X_mul, coeff_C_mul]
  exact Nat.add_comm 1 n ▸ StrictG.sigma.mul (h n (by omega))

lemma strict_U (n : ℕ) : StrictG n (coeff n U) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, coeff_zero_eq_constantCoeff_apply, Uconst]
      exact StrictG.one
    have hz (j : ℕ) (hj : 0 < j) (hle : j ≤ n) : StrictG j (coeff j Z) :=
      strict_Z j hj (fun i hi => ih i (by omega))
    apply StrictG.natdiv (show 0 < n by omega)
    rw [← euler_coeff, euler_U, coeff_mul]
    refine StrictG.sum _ _ ?_ (0,n) (by simp) ?_
    · rintro ⟨i,j⟩ hp
      have hij : i+j=n := mem_antidiagonal.mp hp
      change Graded n (coeff i U * coeff j Z)
      by_cases hj : j=0
      · rw [hj, coeff_zero_eq_constantCoeff_apply, Zzero, mul_zero]; exact .zero _
      exact hij ▸ (ih i (by omega)).1.mul (hz j (by omega) (by omega)).1
    · change StrictG n (coeff 0 U * coeff n Z)
      rw [coeff_zero_eq_constantCoeff_apply, Uconst, one_mul]
      exact hz n (by omega) (le_refl _)

lemma strict_recur (f : PS) (n : ℕ) (h : StrictG n (coeff n (euler f + f))) :
    StrictG n (coeff n f) := by
  rw [map_add, euler_coeff, ← add_one_mul, ← Nat.cast_succ] at h
  exact StrictG.natdiv (Nat.succ_pos n) h

lemma strict_LB (n : ℕ) (hn : 0 < n) :
    StrictG n (coeff n L) ∧ StrictG n (coeff n B) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hl (i : ℕ) (hi : 0 < i) (hin : i < n) := (ih i hin hi).1.1
    have hb (i : ℕ) (hi : 0 < i) (hin : i < n) := (ih i hin hi).2.1
    have hz (i : ℕ) (hi : 0 < i) := strict_Z i hi (fun j _ => strict_U j)
    have hd (i : ℕ) := graded_D i (fun j _ => strict_U j)
    constructor
    · apply strict_recur
      rw [L_recur, map_add]
      exact (hz n hn).add (graded_prod_zero L B n Lzero Bzero hl hb)
    · apply strict_recur
      rw [B_recur, map_add, map_add, map_add, map_add]
      have hZ (i : ℕ) (hi : 0 < i) (_ : i < n) := (hz i hi).1
      have hD (i : ℕ) (_ : 0 < i) (_ : i < n) := hd i
      exact ((((hz n hn).add (graded_prod_zero L L n Lzero Lzero hl hl)).add
        (graded_prod_zero B Z n Bzero Zzero hb hZ)).add (hd n)).add
        (graded_prod_zero D Z n Dzero Zzero hD hZ)

end ChernShift

namespace ChernShift
open PowerSeries Finset

lemma family_recur (n s : ℕ) :
    (n : R) * coeff n (V * W^s) =
    ∑ i ∈ range n, (coeff (n-i) D + s * coeff (n-i) L) * coeff i (V * W^s) := by
  rw [← euler_coeff, euler_family, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i (V * W^s) * coeff j (D + C (s : R) * L)),
    sum_range_succ, Nat.sub_self, coeff_zero_eq_constantCoeff_apply,
    map_add, map_mul constantCoeff, Dzero, Lzero, mul_zero, add_zero, mul_zero, add_zero]
  refine sum_congr rfl (fun i _ => ?_)
  rw [map_add, coeff_C_mul, mul_comm]

def FitRows (n : ℕ) (P : Polynomial R) : Prop :=
  (∀ s : ℕ, P.eval (s : R) = coeff n (V * W^s)) ∧
  (∀ r : ℕ, Graded n (P.coeff r)) ∧
  (∀ r : ℕ, r ≤ n → (0 < r ∨ n = 0) → StrictG n (P.coeff r))

lemma fit_zero : FitRows 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro s
    rw [Polynomial.eval_one, coeff_zero_eq_constantCoeff_apply, map_mul, map_pow, Vconst, Wconst,
      one_pow, mul_one]
  · intro r
    cases r with
    | zero => simpa using StrictG.one.1
    | succ r => rw [Polynomial.coeff_one, if_neg (by omega)]; exact .zero _
  · intro r hr _
    rw [show r=0 by omega, Polynomial.coeff_one_zero]
    exact StrictG.one

noncomputable def row_term (n i : ℕ) (P : Polynomial R) : Polynomial R :=
  (Polynomial.C (coeff (n-i) D) + Polynomial.X * Polynomial.C (coeff (n-i) L)) * P

lemma row_term_zero (n i : ℕ) (P : Polynomial R) :
    (row_term n i P).coeff 0 = coeff (n-i) D * P.coeff 0 := by
  rw [row_term, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul_zero, add_zero]

lemma row_term_succ (n i : ℕ) (P : Polynomial R) (r : ℕ) :
    (row_term n i P).coeff (r+1) =
    coeff (n-i) D * P.coeff (r+1) + coeff (n-i) L * P.coeff r := by
  rw [row_term, add_mul, mul_assoc, Polynomial.coeff_add, Polynomial.coeff_C_mul,
    Polynomial.coeff_X_mul, Polynomial.coeff_C_mul]

lemma row_graded (n i : ℕ) (hi : i < n) (P : Polynomial R) (hp : FitRows i P) (r : ℕ) :
    Graded n ((row_term n i P).coeff r) := by
  have he : n-i+i=n := by omega
  have hd := graded_D (n-i) fun j _ => strict_U j
  have hl := (strict_LB (n-i) (by omega)).1.1
  cases r with
  | zero =>
    rw [row_term_zero]
    have hy := hd.mul (hp.2.1 0)
    rwa [he] at hy
  | succ r =>
    rw [row_term_succ]
    have hy := (hd.mul (hp.2.1 (r+1))).add (hl.mul (hp.2.1 r))
    rwa [he] at hy

lemma row_strict (n r : ℕ) (hr : r < n) (P : Polynomial R) (hp : FitRows r P) :
    StrictG n ((row_term n r P).coeff (r+1)) := by
  rw [row_term_succ]
  have he : n-r+r=n := by omega
  have hd := graded_D (n-r) fun j _ => strict_U j
  have hl := (strict_LB (n-r) (by omega)).1
  have ht := hp.2.2 r (le_refl _) (by omega)
  have hy := (hl.mul ht).add_right (hd.mul (hp.2.1 (r+1)))
  rwa [he] at hy

lemma row_exists (n : ℕ) : ∃ P, FitRows n P := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · exact hn ▸ Exists.intro 1 fit_zero
    have h : ∀ i, ∃ P, i < n → FitRows i P := by
      intro i
      by_cases hi : i < n
      · obtain ⟨P,hp⟩ := ih i hi
        exact ⟨P, fun _ => hp⟩
      · exact ⟨0, fun h => (hi h).elim⟩
    choose P hp using h
    let a := (1 : ℚ) / (n : ℚ)
    have ha : 0 < a := by unfold a; positivity
    refine ⟨Polynomial.C (Polynomial.C a) *
      (∑ i ∈ range n, row_term n i (P i)), ?_, ?_, ?_⟩
    · intro s
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum]
      have hx : (∑ i ∈ range n, (row_term n i (P i)).eval (s : R)) =
          (n : R) * coeff n (V * W^s) := by
        rw [family_recur]
        refine sum_congr rfl (fun i hi => ?_)
        rw [row_term, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C,
          Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C,
          (hp i (mem_range.mp hi)).1]
      rw [hx]
      exact divCoeff_mul n (by omega) _
    · intro r
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      apply Graded.scale a ha
      exact Graded.sum _ _ fun i hi =>
        row_graded n i (mem_range.mp hi) (P i) (hp i (mem_range.mp hi)) r
    · intro r hr hpos
      obtain _ | r := r
      · omega
      rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
      have h' : r < n := by omega
      apply StrictG.scale _ a ha
      exact StrictG.sum _ _ (fun i hi =>
        row_graded n i (mem_range.mp hi) (P i) (hp i (mem_range.mp hi)) (r+1))
        r (mem_range.mpr h') (row_strict n r h' (P r) (hp r h'))

end ChernShift

namespace ChernShift
open Finset
open OMA.S_arxiv_2611_24563 (schurCoefficient)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e98b32baedde303062a4e43b9f9a25e7ed8784f4/reductions/mo-307165.R1.lean#L50-L60 (via LTS Wiki)
-- Adapted from the adjacent step in choose_strictMonoOn_half by @bigdegenenergy.
lemma strict_choose_adjacent (n k : ℕ) (hk : 2*(k+1) ≤ n) :
    n.choose k < n.choose (k+1) := by
  have hpos : 0 < n.choose k := Nat.choose_pos (by omega)
  have hfactor : k + 1 < n - k := by omega
  by_contra! h
  have hmul := Nat.mul_le_mul_right (k + 1) h
  rw [Nat.choose_succ_right_eq] at hmul
  exact (not_lt_of_ge hmul) (Nat.mul_lt_mul_of_pos_left hfactor hpos)

lemma schur_atom (a b j : ℕ) (hj : 1 ≤ j) (h : 2*j ≤ a+2*b) :
    0 ≤ ringSchur j ((1+Y)^a * Y^b) ∧
    (0 < ((1+Y)^a * Y^b).eval 0 → 0 < ringSchur j ((1+Y)^a * Y^b)) := by
  by_cases hb : b ≤ j
  · suffices ht : 0 < ringSchur j ((1+Y)^a * Y^b) from ⟨ht.le, fun _ => ht⟩
    rw [ringSchur, mul_comm, Y, Polynomial.coeff_X_pow_mul',
      Polynomial.coeff_X_pow_mul', if_pos hb, Polynomial.coeff_one_add_X_pow]
    by_cases hb' : b ≤ j-1
    · rw [if_pos hb', Polynomial.coeff_one_add_X_pow,
        show j-b = (j-1-b)+1 by omega, sub_pos]
      exact_mod_cast strict_choose_adjacent a (j-1-b) (by omega)
    · rw [if_neg hb', show j-b=0 by omega, Nat.choose_zero_right, Nat.cast_one, sub_zero]
      exact zero_lt_one
  · have hb' : b ≠ 0 := by omega
    have ht : ringSchur j ((1+Y)^a * Y^b) = 0 := by
      rw [ringSchur, mul_comm, Y, Polynomial.coeff_X_pow_mul',
        Polynomial.coeff_X_pow_mul', if_neg hb, if_neg (by omega), sub_zero]
    rw [ht]
    simp [Y, zero_pow hb']

lemma graded_schur {n : ℕ} {p : R} (hp : Graded n p) (j : ℕ) (hj : 1 ≤ j) (h : 2*j ≤ n) :
    0 ≤ ringSchur j p ∧ (0 < p.eval 0 → 0 < ringSchur j p) := by
  induction hp with
  | zero n => simp [ringSchur]
  | atom a b => exact schur_atom a b j hj h
  | @add n p q _ _ ih ih' =>
    have ha : ringSchur j (p+q) = ringSchur j p + ringSchur j q := by
      simp only [ringSchur, Polynomial.coeff_add]
      ring
    rw [ha, Polynomial.eval_add]
    obtain ⟨hn,hs⟩ := ih h
    obtain ⟨hn',hs'⟩ := ih' h
    refine ⟨add_nonneg hn hn', fun he => ?_⟩
    by_cases h0 : 0 < p.eval 0
    · exact add_pos_of_pos_of_nonneg (hs h0) hn'
    · exact add_pos_of_nonneg_of_pos hn (hs' (by linarith))
  | @scale n p c hc _ ih =>
    have ha : ringSchur j (Polynomial.C c * p) = c * ringSchur j p := by
      rw [ringSchur, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ringSchur, mul_sub]
    rw [ha, Polynomial.eval_mul, Polynomial.eval_C]
    obtain ⟨hn,hs⟩ := ih h
    exact ⟨mul_nonneg hc.le hn, fun he => mul_pos hc (hs (pos_of_mul_pos_right he hc.le))⟩

noncomputable def schur_map (j : ℕ) (P : Polynomial R) : R :=
  ∑ i ∈ P.support, Polynomial.C (ringSchur j (P.coeff i)) * Polynomial.X^i

lemma schur_map_coeff (j r : ℕ) (P : Polynomial R) :
    (schur_map j P).coeff r = ringSchur j (P.coeff r) := by
  rw [schur_map, Polynomial.finsetSum_coeff, sum_eq_single r]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]
  · intro i _ hi
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg (Ne.symm hi), mul_zero]
  · intro h
    rw [Polynomial.mem_support_iff, not_not] at h
    simp [h, ringSchur]

lemma schur_map_eval (j s : ℕ) (P : Polynomial R) :
    (schur_map j P).eval (s : ℚ) = ringSchur j (P.eval (s : R)) := by
  rw [schur_map, Polynomial.eval_finsetSum, Polynomial.eval_eq_sum, Polynomial.sum_def,
    ringSchur, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, ← sum_sub_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    ← map_natCast (Polynomial.C : ℚ →+* R) s, ← map_pow,
    mul_comm (P.coeff i), Polynomial.coeff_C_mul, Polynomial.coeff_C_mul, ringSchur]
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fa62ce543e873bec36c21ab25d224581e746a758/reductions/arxiv-2611.24563.R1.H2.R1.lean
-- Adapted from the natural evaluation lemma in PR #279695, shifting the samples by one.
private lemma shifted_eval (F G : Polynomial ℚ)
    (h : ∀ u : ℕ, F.eval ((u : ℚ) + 1) = G.eval ((u : ℚ) + 1)) : F = G := by
  by_contra hne
  have hdiff : F - G ≠ 0 := sub_ne_zero.mpr hne
  have hsub : (Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ) + 1) ⊆
      (F - G).roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨u, _, rfl⟩ := hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff, Polynomial.IsRoot.def,
      Polynomial.eval_sub, h u, sub_self]
  have hcard1 : ((Finset.range ((F - G).natDegree + 1)).image (fun u : ℕ => (u : ℚ) + 1)).card =
      (F - G).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ (show Function.Injective (fun u : ℕ => (u : ℚ) + 1) from fun _ _ h => Nat.cast_injective (add_right_cancel h)), Finset.card_range]
  have hcard2 : (F - G).roots.toFinset.card ≤ (F - G).natDegree :=
    (Multiset.toFinset_card_le _).trans (Polynomial.card_roots' (F - G))
  have hle := Finset.card_le_card hsub
  omega

lemma shift_positive (k j : ℕ) (hj : 1 ≤ j) (h : 2*j ≤ k) (F : R)
    (hF : ∀ d : ℕ, (schurCoefficient k j d : ℚ) =
      (∏ i ∈ range k, ((d : ℚ)+1-i)) * F.eval ((d : ℚ)+1-k))
    (r : ℕ) (hr : 1 ≤ r) (hrk : r ≤ k) : 0 < F.coeff r := by
  obtain ⟨P, hP⟩ := row_exists k
  have eq : F = schur_map j P := by
    apply shifted_eval
    intro u
    rw [schur_eval_shifted k j hj F hF u, ← Nat.cast_succ, schur_map_eval, hP.1]
  rw [eq, schur_map_coeff]
  have hp := hP.2.2 r hrk (Or.inl hr)
  exact (graded_schur hp.1 j hj h).2 hp.2

end ChernShift

theorem OMA.solution : OMA.R_arxiv_2611_24563_R1_H1_R1.H2 := by
  intro k j _ hj h F hF r hr hrk
  exact ChernShift.shift_positive k j (by omega) h F hF r hr hrk.le
