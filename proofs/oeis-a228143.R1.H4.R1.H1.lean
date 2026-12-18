import OMAReductions.R_oeis_a228143_R1_H4_R1
import Mathlib

/-!
# Two skew-adjoint square-zero generators for the Apéry Hankel pairing

This addresses the separate arithmetic target H1 of the reduction in #181970.
The arithmetic and binary-form lemmas below, and the construction of J and G,
are adapted from the H4 proof by xor2k, #181805, in this repository under
Apache-2.0, file proofs/oeis-a228143.R1.H4.lean at a34e56a4f5d8799a9706864e65f8b266f1041ca6.

Changes for this proof by yxchen-leo with Codex:
We use no eigenspace decomposition or factorization of the Gram matrix.
We normalize G to an involution T. The two endomorphisms T + J and
(T - J)/4 give the requested pair directly, including for singular forms.
The final step conjugates them by the binary monomial coordinate map.
-/

open scoped BigOperators Matrix
open Finset Module OMA.S_oeis_a228143

namespace OMA.AperyGenerators

private def term (n k : ℕ) : ℚ := (n.choose k : ℚ)^2 * ((n + k).choose k : ℚ)

private lemma term_eq_zero {n k : ℕ} (h : n < k) : term n k = 0 := by
  simp [term, Nat.choose_eq_zero_of_lt h]

private lemma term_up (n k : ℕ) (hk : k ≤ n + 1) :
    ((n : ℚ) + 1 - k)^2 * term (n + 1) k = (n + 1) * (n + k + 1) * term n k := by
  have h₁ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq n k)
  have h₂ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_mul_succ_eq (n+k) k)
  rw [show n + k + 1 - k = n + 1 by omega, Nat.add_right_comm n k 1] at h₂
  push_cast [Nat.cast_sub hk] at h₁ h₂
  apply mul_left_cancel₀ (by positivity : (n : ℚ) + 1 ≠ 0)
  calc
    _ = (((n+1).choose k : ℚ) * (n+1-k))^2 *
        (((n+1+k).choose k : ℚ) * (n+1)) := by unfold term; ring
    _ = _ := by rw [← h₁, ← h₂]; unfold term; ring

private lemma term_right (n k : ℕ) (hk : k ≤ n) :
    ((k : ℚ)+1)^3 * term n (k+1) = ((n : ℚ)+k+1) * (n-k)^2 * term n k := by
  have h₁ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.choose_succ_right_eq n k)
  have h₂ := congrArg (fun x : ℕ => (x : ℚ)) (Nat.add_one_mul_choose_eq (n+k) k)
  push_cast [Nat.cast_sub hk] at h₁ h₂
  unfold term
  rw [← Nat.add_assoc]
  calc
    _ = ((n.choose (k+1) : ℚ) * (k+1))^2 * ((k+1) * ((n+k+1).choose (k+1) : ℚ)) := by ring
    _ = _ := by
      rw [h₁, mul_comm ((k : ℚ)+1), ← h₂]
      ring

/-- A telescoping certificate for the Apéry recurrence. -/
private def cert (n k : ℕ) : ℚ :=
  (k : ℚ)^3 * ((k : ℚ)^2 + (6*n+1)*k - (11*(n : ℚ)^2+15*n+4)) *
    term (n+1) k / ((n+1)*(n+k)*(n+k+1))

private lemma cert_step (n k : ℕ) (hn : 0 < n) (hk : k ≤ n+1) :
    ((n : ℚ)+1)^2 * term (n+1) k - (11*(n : ℚ)^2+11*n+3)*term n k -
      (n : ℚ)^2 * term (n-1) k = cert n (k+1) - cert n k := by
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hn1 : (n : ℚ)+1 ≠ 0 := by positivity
  have hnk : (n : ℚ)+k ≠ 0 := by positivity
  have hnk1 : (n : ℚ)+k+1 ≠ 0 := by positivity
  have hnk2 : (n : ℚ)+(k+1)+1 ≠ 0 := by positivity
  rcases le_or_gt k n with h | h
  · have u := term_up n k hk
    have v := term_up (n-1) k (by omega)
    rw [show n-1+1 = n by omega] at v
    push_cast [Nat.cast_sub (show 1 ≤ n by omega)] at v
    ring_nf at v
    have v' : ((n : ℚ)-k)^2 * term n k = (n : ℚ)*(n+k)*term (n-1) k := by
      linear_combination v
    have t := term_right (n+1) k hk
    push_cast at t
    have d : ((n : ℚ)+1-k) ≠ 0 := by
      have hh : (k : ℚ) ≤ n := by exact_mod_cast h
      linarith
    have k1 : (k : ℚ)+1 ≠ 0 := by positivity
    rw [show term (n+1) k = (n+1)*(n+k+1)*term n k / ((n : ℚ)+1-k)^2 by
          apply (eq_div_iff (pow_ne_zero _ d)).2; simpa [mul_comm] using u,
        show term (n-1) k = ((n : ℚ)-k)^2*term n k / (n*(n+k)) by
          apply (eq_div_iff (mul_ne_zero hnq hnk)).2; simpa [mul_comm, mul_left_comm] using v'.symm]
    unfold cert
    push_cast
    rw [show term (n+1) (k+1) = ((n+1)+k+1)*(n+1-k)^2*term (n+1) k / ((k : ℚ)+1)^3 by
          apply (eq_div_iff (pow_ne_zero _ k1)).2; simpa [mul_comm] using t,
        show term (n+1) k = (n+1)*(n+k+1)*term n k / ((n : ℚ)+1-k)^2 by
          apply (eq_div_iff (pow_ne_zero _ d)).2; simpa [mul_comm] using u]
    have hnka : (n : ℚ)+(k+1) ≠ 0 := by positivity
    field_simp [hnq, hn1, hnk, hnk1, hnk2, hnka, k1, d]; ring
  · have ek : k = n+1 := by omega
    subst k
    rw [term_eq_zero (by omega : n < n+1), term_eq_zero (by omega : n-1 < n+1)]
    unfold cert
    rw [term_eq_zero (by omega : n+1 < n+1+1)]
    push_cast
    have h₁ : (n : ℚ)+(n+1) ≠ 0 := by positivity
    have h₂ : (n : ℚ)+(n+1)+1 ≠ 0 := by positivity
    simp only [mul_zero, zero_div, sub_zero, zero_sub]
    field_simp [hn1, h₁, h₂]; ring

private lemma sum_term (n m : ℕ) (h : n+1 ≤ m) :
    ∑ k ∈ range m, term n k = (apery' n : ℚ) := by
  unfold apery'
  push_cast
  symm
  apply sum_subset (range_mono h)
  intro k hk hk'
  exact term_eq_zero (by simpa using hk')

private lemma apery_rec_rat (n : ℕ) (hn : 0 < n) :
    ((n : ℚ)+1)^2 * (apery' (n+1) : ℚ) =
      (11*(n : ℚ)^2+11*n+3)*(apery' n : ℚ) + (n : ℚ)^2*(apery' (n-1) : ℚ) := by
  have h := sum_congr (rfl : range (n+2) = range (n+2))
    (fun k hk => cert_step n k hn (by have := mem_range.mp hk; omega))
  simp only [sum_sub_distrib, ← mul_sum, sum_term _ _ (by omega : n+1+1 ≤ n+2),
    sum_term _ _ (by omega : n+1 ≤ n+2), sum_term _ _ (by omega : n-1+1 ≤ n+2)] at h
  have htel := sum_range_sub (cert n) (n+2)
  rw [sum_sub_distrib] at htel
  rw [htel] at h
  simp [cert, term_eq_zero (by omega : n+1 < n+2)] at h
  linear_combination h

private lemma apery_rec {K : Type*} [Ring K] (n : ℕ) :
    ((n : K)+1)^2 * (apery' (n+1) : K) =
      (11*(n : K)^2+11*n+3)*(apery' n : K) + (n : K)^2*(apery' (n-1) : K) := by
  cases n with
  | zero => norm_num [apery', sum_range_succ]
  | succ n =>
    have h : (n+1+1)^2 * apery' (n+1+1) =
        (11*(n+1)^2+11*(n+1)+3)*apery' (n+1) + (n+1)^2*apery' (n+1-1) := by
      exact_mod_cast apery_rec_rat (n+1) (by omega)
    simpa using congrArg (fun x : ℕ => (x : K)) h

section Moments

open Polynomial

variable {K : Type*} [Field K]

private noncomputable def moment : K[X] →ₗ[K] K :=
  Polynomial.lsum fun n => (LinearMap.id : K →ₗ[K] K).smulRight (apery' n : K)

@[simp] private lemma moment_X_pow (n : ℕ) : moment (X^n : K[X]) = (apery' n : K) := by
  rw [X_pow_eq_monomial]
  simp [moment, Polynomial.sum_monomial_index]

@[simp] private lemma moment_one : moment (1 : K[X]) = 1 := by
  simpa [apery'] using (moment_X_pow (K := K) 0)

private noncomputable def shifted (a : K) (n : ℕ) : K :=
  moment ((X - C a)^n)

private lemma moment_C_mul (c : K) (f : K[X]) : moment (C c * f) = c * moment f := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

/-- The Apéry recurrence says that the moment functional vanishes on the image of this operator. -/
private noncomputable def differential : K[X] →ₗ[K] K[X] :=
  Polynomial.derivative ∘ₗ (Algebra.lmul K K[X] (X * (X^2 - 11 * X - 1))) ∘ₗ
    Polynomial.derivative + Algebra.lmul K K[X] (X - 3)

private lemma differential_apply (f : K[X]) :
    differential f = (X * (X^2 - 11 * X - 1) * f.derivative).derivative + (X - 3)*f := rfl

private lemma differential_shift (a : K) (ha : a*(a^2-11*a-1) = 0) (n : ℕ) :
    let Y : K[X] := X-C a
    differential (Y^n) =
      C (((n : K)+1)^2) * Y^(n+1) +
        C ((3*a-11)*n*(n+1)+(a-3)) * Y^n +
        C ((3*a^2-22*a-1)*(n : K)^2) * Y^(n-1) := by
  intro Y
  have hc : X = Y + C a := by dsimp [Y]; ring
  have hF : X * (X^2 - 11*X - 1) =
      Y^3 + C (3*a-11)*Y^2 + C (3*a^2-22*a-1)*Y := by
    have e := congrArg (C : K →+* K[X]) ha
    simp only [map_mul, map_sub, map_pow, map_ofNat, map_one, map_zero] at e ⊢
    conv_lhs => rw [hc]
    linear_combination e
  have hq : X - 3 = Y + C (a-3) := by rw [hc, map_sub, map_ofNat]; ring
  have der (i : ℕ) : (Y^i).derivative = C (i : K)*Y^(i-1) :=
    derivative_X_sub_C_pow a i
  cases n with
  | zero =>
    simp [differential_apply, hq]
  | succ n =>
    have inner : X * (X^2-11*X-1) * (Y^(n+1)).derivative =
        C ((n : K)+1)*Y^(n+3) +
        C (((n : K)+1)*(3*a-11))*Y^(n+2) +
        C (((n : K)+1)*(3*a^2-22*a-1))*Y^(n+1) := by
      rw [der, hF]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_pow,
        map_ofNat, map_one, pow_add]
      ring
    rw [differential_apply, inner, hq]
    simp only [map_add, derivative_mul, derivative_C, zero_mul, zero_add, der,
      Nat.add_sub_cancel, show n+3-1 = n+2 by omega, show n+2-1 = n+1 by omega]
    simp only [Nat.cast_add, Nat.cast_one, map_add, map_sub, map_mul, map_pow,
      map_ofNat, map_natCast, map_one, pow_add]
    ring

private lemma moment_differential (f : K[X]) : moment (differential f) = 0 := by
  have h : (moment : K[X] →ₗ[K] K).comp differential = 0 := by
    apply Polynomial.lhom_ext'
    intro n
    ext1
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [← C_mul_X_pow_eq_monomial, map_one, one_mul]
    have hn := differential_shift (K := K) 0 (by simp) n
    simp only [map_zero, sub_zero, zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_sub, neg_mul] at hn
    rw [hn]
    simp only [map_add, add_mul, moment_C_mul, moment_X_pow]
    have hrec := apery_rec (K := K) n
    linear_combination hrec
  exact LinearMap.congr_fun h f

private lemma shifted_rec (a : K) (ha : a*(a^2-11*a-1) = 0) (n : ℕ) :
    (((n : K)+1)^2) * shifted a (n+1) +
      ((3*a-11)*n*(n+1)+(a-3)) * shifted a n +
      (3*a^2-22*a-1)*(n : K)^2 * shifted a (n-1) = 0 := by
  have h := moment_differential ((X-C a)^n)
  rw [differential_shift a ha] at h
  simpa only [map_add, add_mul, moment_C_mul, shifted] using h

/-- Reversing the recurrence and multiplying the term at index `i` by `w^i`
gives another solution with initial value `b m`. -/
private lemma reversal {m : ℕ} (hm : (m : K) = -1)
    (hnz : ∀ n : ℕ, n < m → (n : K)+1 ≠ 0)
    (b : ℕ → K) (v q w : K) (hb : b 0 = 1)
    (rec : ∀ n : ℕ, ((n : K)+1)^2*b (n+1) +
      (v*n*(n+1)+q)*b n + w*(n : K)^2*b (n-1) = 0) :
    ∀ n ≤ m, w^n*b (m-n) = b m*b n := by
  let g (n : ℕ) := w^n*b (m-n)
  have gr (n : ℕ) (hn : n < m) :
      ((n : K)+1)^2*g (n+1) + (v*n*(n+1)+q)*g n + w*(n : K)^2*g (n-1) = 0 := by
    have h := rec (m-n)
    have hcast : ((m-n : ℕ) : K) = -1-(n : K) := by
      rw [Nat.cast_sub (by omega), hm]
    rw [hcast, show m - n - 1 = m-(n+1) by omega] at h
    cases n with
    | zero =>
      simp only [Nat.cast_zero, Nat.sub_zero, zero_add, zero_mul, mul_zero, pow_zero,
        pow_one, one_mul, g] at h ⊢
      linear_combination h
    | succ n =>
      have he : m - (n+1) + 1 = m - n := by omega
      simp only [g, Nat.add_sub_cancel, Nat.cast_succ, he, pow_succ' w (n+1), pow_succ' w n]
        at h ⊢
      linear_combination (w * w^n) * h
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    cases n with
    | zero => simp [hb]
    | succ n =>
      change g (n+1) = b m*b (n+1)
      have hr := gr n (by omega)
      have hv := rec n
      simp only [show g n = b m*b n from ih n (by omega) (by omega),
        show g (n-1) = b m*b (n-1) from ih (n-1) (by omega) (by omega)] at hr
      apply mul_left_cancel₀ (pow_ne_zero 2 (hnz n (by omega)))
      linear_combination hr - b m * hv

end Moments

section ConstantTerm

open Polynomial

variable {K : Type*} [Field K]

/-- The coefficient of degree `m` in each variable of the `m`th power gives
the shifted moment of order `m`. -/
private noncomputable def kernel (a : K) : K[X][X] :=
  (1+C X)*(1+X)*(1+C X+X) - C (C a * X)*X

private lemma kernel_zero_coeff (n : ℕ) :
    (((kernel (0 : K))^n).coeff n).coeff n = (apery' n : K) := by
  let B : K[X] := X+1
  have he : kernel (0 : K) = C B * ((X+1)*(X+C B)) := by
    simp [kernel, B]
    ring
  rw [he, mul_pow, mul_pow, ← map_pow, coeff_C_mul, add_pow (X : K[X][X]) (C B),
    mul_sum, finsetSum_coeff, mul_sum, finsetSum_coeff]
  unfold apery'
  push_cast
  let f (k : ℕ) : K := (n.choose k : K)^2 * ((n+k).choose k : K)
  change _ = ∑ k ∈ range (n+1), f k
  rw [← sum_range_reflect f]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by simpa using mem_range.mp hk
  have e : ((X+1 : K[X][X])^n * (X^k * C B^(n-k) * (n.choose k : K[X][X]))).coeff n =
      (n.choose k : K[X])^2 * B^(n-k) := by
    rw [← map_pow, ← C_eq_natCast]
    have eq : (X+1 : K[X][X])^n * (X^k * C (B^(n-k)) * C (n.choose k : K[X])) =
        C (B^(n-k) * (n.choose k : K[X])) * ((X+1)^n * X^k) := by rw [map_mul]; ring
    rw [eq, coeff_C_mul, coeff_mul_X_pow', if_pos hk', coeff_X_add_one_pow,
      Nat.choose_symm hk']
    ring
  rw [e]
  have e' : B^n * ((n.choose k : K[X])^2 * B^(n-k)) =
      C ((n.choose k : K)^2) * (X+1)^(n+(n-k)) := by
    rw [map_pow, C_eq_natCast, pow_add]
    dsimp [B]
    ring
  rw [e', coeff_C_mul, coeff_X_add_one_pow, show n+1-1-k = n-k by omega]
  dsimp [f]
  rw [Nat.choose_symm hk', Nat.choose_symm_of_eq_add (a := n) (b := n-k) rfl]

private lemma shifted_coeff (a : K) (m : ℕ) :
    shifted a m = (((kernel a)^m).coeff m).coeff m := by
  have e : kernel a = kernel 0 + C (-C a) * (C X * X) := by
    simp [kernel, map_mul]
    ring
  unfold shifted
  rw [sub_eq_add_neg, ← map_neg, add_pow, map_sum, e, add_pow]
  simp only [finsetSum_coeff]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by simpa using mem_range.mp hk
  have e' : (X : K[X])^k * C (-a)^(m-k) * (m.choose k : K[X]) =
      C ((-a)^(m-k)*(m.choose k : K))*X^k := by
    rw [map_mul, map_pow, C_eq_natCast]
    ring
  rw [e', moment_C_mul, moment_X_pow]
  have em : (kernel (0 : K))^k * (C (-C a) * (C X * X))^(m-k) * (m.choose k : K[X][X]) =
      C (C ((-a)^(m-k)*(m.choose k : K)) * X^(m-k)) * ((kernel 0)^k * X^(m-k)) := by
    simp only [mul_pow, map_mul, map_pow, C_eq_natCast, map_neg]
    ring
  rw [em, coeff_C_mul, coeff_mul_X_pow', if_pos (Nat.sub_le _ _), Nat.sub_sub_self hk']
  simp only [mul_assoc, coeff_C_mul, coeff_X_pow_mul', if_pos (Nat.sub_le _ _),
    Nat.sub_sub_self hk', kernel_zero_coeff]

end ConstantTerm

section Characteristic

open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

omit hp in
private lemma cast_lt_ne_zero (R : Type*) [Ring R] [CharP R p]
    {j : ℕ} (hj : 0 < j) (hlt : j < p) : (j : R) ≠ 0 :=
  fun h => (Nat.not_le_of_lt hlt) (Nat.le_of_dvd hj ((CharP.cast_eq_zero_iff R p _).mp h))

private lemma cast_pred (R : Type*) [Ring R] [CharP R p] : ((p-1 : ℕ) : R) = -1 := by
  rw [Nat.cast_sub hp.out.one_le, CharP.cast_eq_zero R p, Nat.cast_one, zero_sub]

private lemma choose_cast_zero (R : Type*) [Ring R] [CharP R p]
    {n k : ℕ} (h : n%p < k) (hk : k < p) : (n.choose k : R) = 0 := by
  apply (CharP.cast_eq_zero_iff R p _).mpr
  apply Nat.modEq_zero_iff_dvd.mp
  simpa [Nat.mod_eq_of_lt hk, Nat.choose_eq_zero_of_lt h] using
    (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := n) (k := k))

private lemma choose_cast_pred (R : Type*) [CommRing R] [IsDomain R] [CharP R p] :
    ∀ k ≤ p-1, ((p-1).choose k : R) = (-1)^k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    intro hk
    have e := congrArg (fun x : ℕ => (x : R)) (Nat.choose_succ_right_eq (p-1) k)
    push_cast [Nat.cast_sub (show k ≤ p-1 by omega)] at e
    rw [cast_pred R (p := p), ih (by omega)] at e
    apply mul_right_cancel₀ (show (k : R)+1 ≠ 0 by
      simpa using cast_lt_ne_zero (p := p) R (j := k+1) (by omega) (by omega))
    rw [pow_succ]
    linear_combination e

/-- Lucas's theorem makes the coefficient of degree `p - 1` translation-invariant
up to degree `2 * (p - 1)`. -/
private lemma translate_coeff (R : Type*) [CommRing R] [CharP R p] (c : R)
    (f : R[X]) (hf : f.natDegree ≤ 2*(p-1)) :
    (taylor c f).coeff (p-1) = f.coeff (p-1) := by
  refine induction_with_natDegree_le (fun q : R[X] => (taylor c q).coeff (p-1) = q.coeff (p-1))
    _ (by simp) ?_ ?_ f hf
  · intro j a _ hj
    rw [taylor_mul, taylor_C, taylor_X_pow, coeff_C_mul, coeff_X_add_C_pow,
      coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy j (p-1) with hj' | rfl | hj'
    · simp [Nat.choose_eq_zero_of_lt hj', hj'.ne']
    · simp
    · have hmod : j % p = j-p := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      rw [choose_cast_zero (p := p) R (by omega) (by omega), mul_zero, mul_zero,
        if_neg hj'.ne, mul_zero]
  · intro f g _ _ hf hg
    simp [hf, hg]

private lemma two_pow_pred (R : Type*) [CommRing R] [CharP R p] (hp2 : 2 < p) :
    (2 : R)^(p-1) = 1 := by
  have hn : (2 : ZMod p) ≠ 0 := cast_lt_ne_zero (p := p) (ZMod p) (by decide : 0 < 2) hp2
  have h := ZMod.pow_card_sub_one_eq_one hn
  simpa only [map_pow, map_ofNat, map_one] using
    congrArg (ZMod.castHom (dvd_rfl : p ∣ p) R) h

private lemma quadratic_coeff {R : Type*} [CommRing R] [IsDomain R] [CharP R p]
    {h : ℕ} (hh : 2*h = p-1) (hp2 : 2 < p) (a b c : R) (ha : a ≠ 0) :
    ((C a * X^2 + C b * X + C c)^ (p-1)).coeff (p-1) = (b^2-4*a*c)^h := by
  let D := b^2-4*a*c
  let F : R[X] := X^2-C D
  let Q : R[X] := C a*X^2+C b*X+C c
  have hF : F.natDegree ≤ 2 := by
    refine (natDegree_sub_le _ _).trans ?_
    simp
  have dF : (F^(p-1)).natDegree ≤ 2*(p-1) :=
    natDegree_pow_le.trans (by simpa [Nat.mul_comm] using Nat.mul_le_mul_left (p-1) hF)
  have hc : (F^(p-1)).coeff (p-1) = D^h := by
    unfold F
    rw [sub_eq_add_neg, ← map_neg, add_pow, finsetSum_coeff, sum_eq_single h]
    · have hm : p-1-h = h := by omega
      simp only [← pow_mul, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_X_pow, hh,
        if_true, hm, one_mul, choose_cast_pred (p := p) R h (by omega)]
      rw [neg_eq_neg_one_mul, mul_pow, mul_right_comm, ← pow_add, ← two_mul, pow_mul]
      simp
    · intro k hk hk'
      simp only [← pow_mul, ← map_pow, ← C_eq_natCast, coeff_mul_C, coeff_X_pow,
        if_neg (show p-1 ≠ 2*k by omega), zero_mul]
    · intro hh'
      exact (hh' (mem_range.mpr (by omega))).elim
  have he : (taylor b F).comp (C (2*a)*X) = C (4*a)*Q := by
    simp only [F, Q, taylor_apply, sub_comp, pow_comp, X_comp, C_comp, add_comp]
    simp only [D, map_sub, map_pow, map_mul, map_ofNat]
    ring
  have e := congrArg (fun f : R[X] => (f^(p-1)).coeff (p-1)) he
  change (((taylor b F).comp (C (2*a)*X))^(p-1)).coeff (p-1) =
    ((C (4*a)*Q)^(p-1)).coeff (p-1) at e
  rw [← pow_comp, comp_C_mul_X_coeff, ← taylor_pow, translate_coeff (p := p) R b _ dF, hc,
    mul_pow (C (4*a)), ← map_pow, coeff_C_mul] at e
  have e₄ : (4*a)^(p-1) = (2*a)^(p-1) := by
    rw [show 4*a = 2*(2*a) by ring, mul_pow (2 : R), two_pow_pred (p := p) R hp2, one_mul]
  rw [e₄] at e
  change (Q^(p-1)).coeff (p-1) = D^h
  have h₂ : (2 : R) ≠ 0 := cast_lt_ne_zero (p := p) R (by decide : 0 < 2) hp2
  apply mul_left_cancel₀ (pow_ne_zero (p-1) (mul_ne_zero h₂ ha))
  rw [mul_comm ((2*a)^(p-1)) (D^h)]
  exact e.symm

private lemma apery_pred (K : Type*) [Field K] [CharP K p] : (apery' (p-1) : K) = 1 := by
  unfold apery'
  push_cast
  rw [sum_eq_single 0]
  · simp
  · intro k hk hkn
    have hk' : k < p := by have := mem_range.mp hk; omega
    have hmod : (p-1+k)%p = k-1 := by
      rw [Nat.mod_eq_sub_mod (by omega), show p-1+k-p = k-1 by omega,
        Nat.mod_eq_of_lt (by omega)]
    rw [choose_cast_zero (p := p) K (n := p-1+k) (by omega) hk', mul_zero]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

private lemma five_pow_half (K : Type*) [CommRing K] [CharP K p] (hp2 : 2 < p)
    (hmod : p%5 = 1 ∨ p%5 = 4) : (5 : K)^(p/2) = 1 := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hc : (p : ZMod 5) = 1 ∨ (p : ZMod 5) = 4 := by
    rcases hmod with h | h
    · exact Or.inl ((ZMod.natCast_eq_natCast_iff' p 1 5).mpr (by simpa using h))
    · exact Or.inr ((ZMod.natCast_eq_natCast_iff' p 4 5).mpr (by simpa using h))
  have hz : legendreSym 5 p = 1 := by
    apply (legendreSym.eq_one_iff' 5 (a := p) (by rcases hc with h|h <;> rw [h] <;> decide)).2
    rcases hc with h | h
    · rw [h]; exact ⟨1, by simp⟩
    · rw [h]; exact ⟨2, by decide⟩
  have e := legendreSym.quadratic_reciprocity_one_mod_four (p := 5) (q := p)
    (by decide : 5%4 = 1) (by omega)
  rw [← e] at hz
  have h := (legendreSym.eq_pow p 5).symm.trans (congrArg (fun z : ℤ => (z : ZMod p)) hz)
  have h' : (5 : ZMod p)^(p/2) = 1 := by exact_mod_cast h
  simpa only [map_pow, map_ofNat, map_one] using
    congrArg (ZMod.castHom (dvd_rfl : p ∣ p) K) h'

/-- At the root `a = 5 * u + 3`, the discriminant in the second variable has a double
root at `u`. Translating that root to zero gives the highest shifted moment. -/
private lemma shifted_at_root {K : Type*} [Field K] [CharP K p] {h : ℕ}
    (hh : 2*h = p-1) (hp2 : 2 < p) (hfive : (5 : K)^h = 1)
    (u : K) (hu : u^2-u-1 = 0) :
    let a := 5*u+3
    shifted a (p-1) = (-(3*a^2-22*a-1))^h := by
  intro a
  let v : K := 8*u+4
  let A : K[X] := X+1
  let B : K[X] := (X+1)*(X+2)-C a*X
  have eq : kernel a = C A*X^2 + C B*X + C (A^2) := by
    simp only [kernel, A, B, map_add, map_sub, map_mul, map_pow, map_one, map_ofNat]
    ring
  have e : B^2-4*A*A^2 = (X : K[X])*(X-C u)^2*(X-C v) := by
    have hu' := congrArg (C : K →+* K[X]) hu
    simp only [map_sub, map_pow, map_one, map_zero] at hu'
    simp only [A, B, a, v, map_mul, map_add, map_ofNat]
    linear_combination (8*C u*X+8*X^2+12*X) * hu'
  have nz : A ≠ 0 := by
    dsimp [A]
    rw [← C_1]
    exact X_add_C_ne_zero 1
  rw [shifted_coeff, eq, quadratic_coeff (p := p) hh hp2 A B (A^2) nz, e]
  have deg : (((X : K[X])*(X-C u)^2*(X-C v))^h).natDegree ≤ 2*(p-1) := by
    have xu : ((X - C u : K[X])^2).natDegree ≤ 2 :=
      natDegree_pow_le.trans (by simp)
    have hd := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (show (X : K[X]).natDegree ≤ 1 by simp) xu)
      (show (X-C v : K[X]).natDegree ≤ 1 by simp)
    exact natDegree_pow_le.trans ((Nat.mul_le_mul_left h hd).trans (by omega))
  rw [← translate_coeff (p := p) K u _ deg]
  have h₁ : taylor u (X - C u : K[X]) = X := by simp
  have h₂ : taylor u (X - C v : K[X]) = X+C (u-v) := by
    simp only [map_sub, taylor_X, taylor_C]
    ring
  simp only [taylor_pow, taylor_mul, taylor_X, h₁, h₂, mul_pow, ← pow_mul, hh]
  rw [mul_right_comm, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self]
  simp only [coeff_zero_eq_eval_zero, eval_mul, eval_pow, eval_add, eval_X, eval_C, zero_add]
  rw [← mul_pow]
  have eq' : 5*(u*(u-v)) = -(3*a^2-22*a-1) := by
    dsimp only [v, a]
    linear_combination 40*hu
  rw [← eq', mul_pow (5 : K), hfive, one_mul]

end Characteristic

section BinaryForms

open Polynomial

variable {K : Type*} [Field K]

private abbrev Binary (K : Type*) [Field K] := MvPolynomial (Fin 2) K

private noncomputable abbrev xCoord (K : Type*) [Field K] : Binary K := MvPolynomial.X 0
private noncomputable abbrev yCoord (K : Type*) [Field K] : Binary K := MvPolynomial.X 1

private noncomputable def dehom : Binary K →ₐ[K] K[X] := MvPolynomial.aeval ![X, 1]

@[simp] private lemma dehom_X₀ : dehom (xCoord K) = (X : K[X]) := by simp [dehom]
@[simp] private lemma dehom_X₁ : dehom (yCoord K) = (1 : K[X]) := by simp [dehom]
@[simp] private lemma dehom_C (c : K) : dehom (MvPolynomial.C c) = C c := by
  simp [dehom]

private lemma binary_expand {n : ℕ} {f : Binary K} (hf : f.IsHomogeneous n) :
    f = ∑ i ∈ range (n+1), MvPolynomial.C ((dehom f).coeff i) * (xCoord K)^i * (yCoord K)^(n-i) := by
  calc
    f = (dehom f).homogenize n := (homogenize_eq_of_isHomogeneous hf rfl).symm
    _ = _ := by
      rw [homogenize, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      apply sum_congr rfl
      intro i _
      rw [Finsupp.update_eq_add_single (by simp), MvPolynomial.monomial_single_add,
        ← MvPolynomial.C_mul_X_pow_eq_monomial]
      ring

private noncomputable def subst (u v : Binary K) : Binary K →ₐ[K] Binary K :=
  MvPolynomial.aeval ![u,v]

@[simp] private lemma subst_X₀ (u v : Binary K) : subst u v (xCoord K) = u := by simp [subst]
@[simp] private lemma subst_X₁ (u v : Binary K) : subst u v (yCoord K) = v := by simp [subst]
@[simp] private lemma subst_C (u v : Binary K) (c : K) :
    subst u v (MvPolynomial.C c) = MvPolynomial.C c := by simp [subst]

private lemma subst_homog {u v f : Binary K} {n : ℕ}
    (hu : u.IsHomogeneous 1) (hv : v.IsHomogeneous 1) (hf : f.IsHomogeneous n) :
    (subst u v f).IsHomogeneous n := by
  apply (one_mul n) ▸ hf.aeval ![u,v] ?_
  intro i
  fin_cases i
  · exact hu
  · exact hv

private noncomputable def shiftSubst (a : K) : Binary K →ₐ[K] Binary K :=
  subst ((xCoord K)-MvPolynomial.C a*(yCoord K)) (yCoord K)

private lemma shiftSubst_homog (a : K) {f : Binary K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (shiftSubst a f).IsHomogeneous n :=
  subst_homog ((MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _))
    (MvPolynomial.isHomogeneous_X _ _) hf

private lemma shiftSubst_inv (a : K) (f : Binary K) : shiftSubst a (shiftSubst (-a) f) = f := by
  have he : (shiftSubst a).comp (shiftSubst (-a)) = AlgHom.id K (Binary K) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [shiftSubst, map_neg]
  exact DFunLike.congr_fun he f

private noncomputable def invol (a b : K) : Binary K →ₐ[K] Binary K :=
  subst (MvPolynomial.C a*(xCoord K)+MvPolynomial.C b*(yCoord K)) ((xCoord K)-MvPolynomial.C a*(yCoord K))

private lemma invol_homog (a b : K) {f : Binary K} {n : ℕ} (hf : f.IsHomogeneous n) :
    (invol a b f).IsHomogeneous n :=
  subst_homog ((MvPolynomial.isHomogeneous_C_mul_X _ _).add (MvPolynomial.isHomogeneous_C_mul_X _ _))
    ((MvPolynomial.isHomogeneous_X _ _).sub (MvPolynomial.isHomogeneous_C_mul_X _ _)) hf

private noncomputable def dilation (a : K) : Binary K →ₐ[K] Binary K :=
  subst (MvPolynomial.C a*(xCoord K)) (MvPolynomial.C a*(yCoord K))

private lemma dilation_apply (a : K) {f : Binary K} {n : ℕ} (hf : f.IsHomogeneous n) :
    dilation a f = a^n • f := by
  rw [binary_expand hf]
  simp only [dilation, map_sum, map_mul, map_pow, subst_C, subst_X₀, subst_X₁,
    Finset.smul_sum, MvPolynomial.smul_eq_C_mul]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ n := by simpa using mem_range.mp hi
  have he : (MvPolynomial.C a : Binary K)^n =
      MvPolynomial.C a^i * MvPolynomial.C a^(n-i) := by
    rw [← pow_add, Nat.add_sub_of_le hi']
  rw [he, mul_pow, mul_pow]
  ring

private lemma invol_sq (a b : K) (f : Binary K) {n : ℕ} (hf : f.IsHomogeneous n) :
    invol a b (invol a b f) = (a^2+b)^n • f := by
  have he : (invol a b).comp (invol a b) = dilation (a^2+b) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [invol, dilation, map_add, map_sub, map_mul, map_pow] <;> ring
  exact (DFunLike.congr_fun he f).trans (dilation_apply _ hf)

private lemma invol_anticomm (a : K) (f : Binary K) {n : ℕ} (hf : f.IsHomogeneous n)
    (hn : Odd n) : invol 0 (-1) (invol a 1 f) = -invol a 1 (invol 0 (-1) f) := by
  have he : (invol 0 (-1)).comp (invol a 1) =
      (dilation (-1)).comp ((invol a 1).comp (invol 0 (-1))) := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [invol, dilation, sub_eq_add_neg, add_comm]
  have hh := DFunLike.congr_fun he f
  change _ = dilation (-1) (invol a 1 (invol 0 (-1) f)) at hh
  rwa [dilation_apply _ (invol_homog _ _ (invol_homog _ _ hf)), hn.neg_one_pow, neg_one_smul] at hh

private noncomputable def binaryMoment : Binary K →ₗ[K] K := moment.comp dehom.toLinearMap

private lemma binaryMoment_mul (a : K) (m : ℕ) {f : Binary K} (hf : f.IsHomogeneous m)
    (b lam : K)
    (hr : ∀ i ≤ m, (a^2+b)^i * shifted a (m-i) = lam * shifted a i) :
    binaryMoment (invol a b f) = lam * binaryMoment f := by
  have hx : invol a b ((xCoord K) - MvPolynomial.C a*(yCoord K)) = MvPolynomial.C (a^2+b)*(yCoord K) := by
    simp only [invol, map_sub, map_mul, subst_X₀, subst_X₁, subst_C, map_add, map_pow]
    ring
  have hy : invol a b (yCoord K) = (xCoord K)-MvPolynomial.C a*(yCoord K) := by simp [invol]
  let g := shiftSubst (-a) f
  have hg : g.IsHomogeneous m := shiftSubst_homog _ hf
  have he : f = shiftSubst a g := (shiftSubst_inv a f).symm
  rw [he, binary_expand hg]
  simp only [map_sum, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ m := by simpa using mem_range.mp hi
  have hc (c : K) : invol a b (MvPolynomial.C c) = MvPolynomial.C c := by simp [invol]
  simp only [shiftSubst, map_mul, map_pow, subst_C, subst_X₀, subst_X₁, hx, hy, hc]
  simp only [binaryMoment, LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, map_pow,
    map_sub, dehom_C, dehom_X₀, dehom_X₁, mul_one, one_pow]
  simp only [← Polynomial.C_pow, mul_assoc, moment_C_mul]
  have h := hr i hi'
  simp only [shifted] at h
  linear_combination ((dehom g).coeff i) * h

private abbrev Forms (K : Type*) [Field K] (n : ℕ) :=
  MvPolynomial.homogeneousSubmodule (Fin 2) K n

private noncomputable def invLinear (n : ℕ) (a b : K) : Forms K n →ₗ[K] Forms K n :=
  (invol a b).toLinearMap.domRestrict (Forms K n) |>.codRestrict (Forms K n)
    (fun f => invol_homog a b f.property)

private noncomputable def binaryBasis (n : ℕ) : Basis (Fin (n+1)) K (Forms K n) := by
  let L : Polynomial.degreeLT K (n+1) →ₗ[K] Forms K n :=
    ((homogenizeLM n).domRestrict _).codRestrict _ (fun f => isHomogeneous_homogenize f.val)
  apply (Polynomial.degreeLT.basis K (n+1)).map
  refine LinearEquiv.ofBijective L ⟨?_, ?_⟩
  · intro x y he
    have hdeg (z : Polynomial.degreeLT K (n+1)) : z.val.natDegree ≤ n := by
      by_cases hz : (z.val : K[X]) = 0
      · simp [hz]
      · rw [← Nat.lt_succ_iff, natDegree_lt_iff_degree_lt hz]
        exact mem_degreeLT.mp z.property
    apply Subtype.ext
    have eq := congrArg (fun z : Forms K n => dehom z.val) he
    change dehom (x.val.homogenize n) = dehom (y.val.homogenize n) at eq
    simpa [dehom, aeval_homogenize_X_one, hdeg] using eq
  · intro f
    have hf : (dehom f.val).natDegree ≤ n := by
      conv_lhs => rw [binary_expand (show f.val.IsHomogeneous n from f.property)]
      simp only [map_sum, map_mul, map_pow, dehom_C, dehom_X₀, dehom_X₁, one_pow, mul_one]
      refine natDegree_sum_le_of_forall_le _ _ (fun i hi => ?_)
      exact (natDegree_C_mul_X_pow_le _ _).trans (by simpa using mem_range.mp hi)
    refine ⟨⟨dehom f.val, mem_degreeLT.mpr ?_⟩, Subtype.ext (homogenize_eq_of_isHomogeneous f.property rfl)⟩
    exact (natDegree_le_iff_degree_le.mp hf).trans_lt (by exact_mod_cast Nat.lt_succ_self n)

private lemma binaryBasis_val (n : ℕ) (i : Fin (n+1)) :
    (binaryBasis (K := K) n i).val = (X^(i : ℕ) : K[X]).homogenize n := by
  unfold binaryBasis
  rw [Basis.map_apply]
  change (((Polynomial.degreeLT.basis K (n+1)) i).val.homogenize n) = _
  rw [Polynomial.degreeLT.basis_val]

private noncomputable def hankelForm (n : ℕ) : LinearMap.BilinForm K (Forms K n) :=
  LinearMap.mk₂ K (fun x y => binaryMoment (x.val*y.val))
    (fun x y z => by simp [add_mul]) (fun c x y => by simp)
    (fun x y z => by simp [mul_add]) (fun c x y => by simp)

private lemma hankelForm_apply (n : ℕ) (x y : Forms K n) :
    hankelForm n x y = binaryMoment (x.val*y.val) := rfl

private lemma hankelForm_matrix (n : ℕ) :
    (hankelForm (K := K) n).toMatrix (binaryBasis n) =
      Matrix.of (fun i j : Fin (n+1) => (apery' (i.val+j.val) : K)) := by
  ext i j
  simp only [LinearMap.BilinForm.toMatrix_apply, hankelForm_apply, binaryBasis_val, binaryMoment,
    LinearMap.comp_apply, AlgHom.toLinearMap_apply, map_mul, Matrix.of_apply]
  have hi : (i : ℕ) ≤ n := by omega
  have hj : (j : ℕ) ≤ n := by omega
  have di : ((X : K[X])^(i : ℕ)).natDegree ≤ n := by simpa using hi
  have dj : ((X : K[X])^(j : ℕ)).natDegree ≤ n := by simpa using hj
  simp only [dehom, aeval_homogenize_X_one _ di,
    aeval_homogenize_X_one _ dj, ← pow_add, moment_X_pow]

private lemma form_covariance (n : ℕ) (a b lam : K)
    (hr : ∀ i ≤ n+n, (a^2+b)^i * shifted a (n+n-i) = lam * shifted a i)
    (x y : Forms K n) :
    hankelForm n (invLinear n a b x) (invLinear n a b y) = lam * hankelForm n x y := by
  change binaryMoment (invol a b x.val * invol a b y.val) = lam * binaryMoment (x.val*y.val)
  rw [← map_mul]
  exact binaryMoment_mul a (n+n) (x.property.mul y.property) b lam hr

end BinaryForms

section Generators

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- Normalize the second substitution, then take the two isotropic directions
in the span of the substitutions. No nondegeneracy of the pairing is used. -/
private lemma make_pair [IsAlgClosed K] (B : LinearMap.BilinForm K V)
    (J G : Module.End K V) (c : K) (ht : (2 : K) ≠ 0) (hc : c ≠ 0)
    (jsq : ∀ x, J (J x) = -x) (gsq : ∀ x, G (G x) = c • x)
    (anti : ∀ x, J (G x) = -G (J x))
    (jiso : ∀ x y, B (J x) (J y) = B x y)
    (gadj : ∀ x y, B (G x) y = -B x (G y)) :
    ∃ u v : Module.End K V,
      (∀ x, u (u x) = 0) ∧ (∀ x, v (v x) = 0) ∧
      (∀ x, u (v x) + v (u x) = x) ∧
      (∀ x y, B (u x) y = -B x (u y)) ∧
      (∀ x y, B (v x) y = -B x (v y)) := by
  obtain ⟨t, ht'⟩ := IsAlgClosed.exists_pow_nat_eq c⁻¹ (by decide : 0 < 2)
  let T : Module.End K V := t • G
  have tsq (x : V) : T (T x) = x := by
    simp only [T, LinearMap.smul_apply, map_smul, gsq, smul_smul]
    rw [← mul_assoc, ← pow_two, ht', inv_mul_cancel₀ hc, one_smul]
  have comm (x : V) : J (T x) = -T (J x) := by
    simp [T, anti]
  have tadj (x y : V) : B (T x) y = -B x (T y) := by
    simp [T, gadj]
  have jadj (x y : V) : B (J x) y = -B x (J y) := by
    have h := jiso x (J y)
    rw [jsq, map_neg] at h
    exact neg_eq_iff_eq_neg.mp h
  let L : Module.End K V := T + J
  let R : Module.End K V := T - J
  have ll (x : V) : L (L x) = 0 := by
    simp only [L, LinearMap.add_apply, map_add, tsq, jsq, comm]
    abel
  have rr (x : V) : R (R x) = 0 := by
    simp only [R, LinearMap.sub_apply, map_sub, tsq, jsq, comm]
    abel
  have lr (x : V) : L (R x) + R (L x) = (4 : K) • x := by
    simp only [L, R, LinearMap.add_apply, LinearMap.sub_apply, map_add, map_sub, tsq, jsq, comm]
    rw [show (4 : K) = 1 + 1 + 1 + 1 by norm_num, add_smul, add_smul, add_smul, one_smul]
    abel
  have four : (4 : K) ≠ 0 := by
    rw [show (4 : K) = 2 * 2 by norm_num]
    exact mul_ne_zero ht ht
  refine ⟨L, (4 : K)⁻¹ • R, ll, ?_, ?_, ?_, ?_⟩
  · intro x
    simp only [LinearMap.smul_apply, map_smul, rr, smul_zero]
  · intro x
    simp only [LinearMap.smul_apply, map_smul]
    rw [← smul_add, lr, smul_smul, inv_mul_cancel₀ four, one_smul]
  · intro x y
    simp only [L, LinearMap.add_apply, map_add, tadj, jadj]
    abel
  · intro x y
    simp only [R, LinearMap.smul_apply, map_smul, LinearMap.sub_apply, map_sub, tadj,
      jadj, smul_eq_mul]
    ring

/-- Move both operators to the coefficient vectors of the binary forms. -/
private lemma move_pair {d : ℕ} (b : Basis (Fin d) K V)
    (B : LinearMap.BilinForm K V) (u v : Module.End K V)
    (hu : ∀ x, u (u x) = 0) (hv : ∀ x, v (v x) = 0)
    (huv : ∀ x, u (v x) + v (u x) = x)
    (bu : ∀ x y, B (u x) y = -B x (u y))
    (bv : ∀ x y, B (v x) y = -B x (v y)) :
    let H := B.toMatrix b
    ∃ U V : Module.End K (Fin d → K),
      (∀ x, U (U x) = 0) ∧ (∀ x, V (V x) = 0) ∧
      (∀ x, U (V x) + V (U x) = x) ∧
      (∀ x y, H.toBilin' (U x) y = -H.toBilin' x (U y)) ∧
      (∀ x y, H.toBilin' (V x) y = -H.toBilin' x (V y)) := by
  intro H
  let e := b.equivFun.symm
  let transport (a : Module.End K V) : Module.End K (Fin d → K) :=
    e.symm.toLinearMap.comp (a.comp e.toLinearMap)
  have apply_op (a : Module.End K V) (x : Fin d → K) :
      e (transport a x) = a (e x) := e.apply_symm_apply _
  have gram (x y : Fin d → K) : H.toBilin' x y = B (e x) (e y) := by
    rw [Matrix.toBilin'_apply']
    exact B.dotProduct_toMatrix_mulVec b x y
  refine ⟨transport u, transport v, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    apply e.injective
    rw [apply_op, apply_op, hu, map_zero]
  · intro x
    apply e.injective
    rw [apply_op, apply_op, hv, map_zero]
  · intro x
    apply e.injective
    simp only [map_add, apply_op, huv]
  · intro x y
    rw [gram, gram, apply_op, apply_op, bu]
  · intro x y
    rw [gram, gram, apply_op, apply_op, bv]

end Generators

private lemma build_pair (p : ℕ) [Fact p.Prime] (hmod : p%40=11 ∨ p%40=19)
    (K : Type*) [Field K] [CharP K p] [IsAlgClosed K] :
    let n := (p-1)/2
    let H : Matrix (Fin (n+1)) (Fin (n+1)) K :=
      Matrix.of fun i j => (apery' (i.val+j.val) : K)
    ∃ U V : Module.End K (Fin (n+1) → K),
      (∀ x, U (U x) = 0) ∧ (∀ x, V (V x) = 0) ∧
      (∀ x, U (V x) + V (U x) = x) ∧
      (∀ x y, H.toBilin' (U x) y = -H.toBilin' x (U y)) ∧
      (∀ x y, H.toBilin' (V x) y = -H.toBilin' x (V y)) := by
  intro n H
  have hp5 : 5 < p := by omega
  have hp2 : 2 < p := by omega
  have hm : n+n = p-1 := by dsimp [n]; omega
  have ho : Odd n := Nat.odd_iff.mpr (by dsimp [n]; omega)
  have ht : (2 : K) ≠ 0 := cast_lt_ne_zero (p := p) K (j := 2) (by decide) hp2
  have hf : (5 : K) ≠ 0 := cast_lt_ne_zero (p := p) K (by decide : 0 < 5) hp5
  have hfp : (5 : K)^n = 1 := by
    have e : n = p/2 := by dsimp [n]; omega
    rw [e]
    exact five_pow_half (p := p) K (by omega) (by omega)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (5 : K) (by decide : 0 < 2)
  let u := (1+s)/2
  have h2u : u * (2 : K) = 1+s := div_mul_cancel₀ _ ht
  have hu : u^2-u-1 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hs + (2*u+s-1)*h2u
  let a := 5*u+3
  let w := a^2+1
  have ha : a^2-11*a-1 = 0 := by
    dsimp [a]
    linear_combination 25*hu
  have haw : 3*a^2-22*a-1 = w := by
    dsimp only [w]
    linear_combination 2*ha
  have hw : w ≠ 0 := by
    have ha' : a ≠ 0 := by
      intro h
      simp [h] at ha
    have hs' : s ≠ 0 := by
      intro h
      exact hf (by simpa [h] using hs.symm)
    have e : a*(2*a-11) = w := by
      dsimp only [w]
      linear_combination ha
    have e' : 2*a-11 = 5*s := by
      dsimp only [a]
      linear_combination 5*h2u
    rw [← e, e']
    exact mul_ne_zero ha' (mul_ne_zero hf hs')
  have hnz (i : ℕ) (hi : i < p-1) : (i : K)+1 ≠ 0 := by
    simpa using cast_lt_ne_zero (p := p) K (j := i+1) (by omega) (by omega)
  have hz : shifted (0 : K) (p-1) = 1 := by simp [shifted, apery_pred K (p := p)]
  have hrev₀ : ∀ i ≤ n+n, ((0 : K)^2+(-1))^i * shifted 0 (n+n-i) = 1 * shifted 0 i := by
    rw [hm]
    have h := reversal (cast_pred K (p := p)) hnz (shifted (0 : K))
      (3*0-11) (0-3) (3*0^2-22*0-1) (by simp [shifted]) (shifted_rec (0 : K) (by simp))
    simpa [hz] using h
  have htop : shifted a (p-1) = -(w^n) := by
    have h := shifted_at_root (p := p) (h := n) (by omega) (by omega) hfp u hu
    change shifted a (p-1) = (-(3*a^2-22*a-1))^n at h
    rw [haw, neg_eq_neg_one_mul, mul_pow, ho.neg_one_pow, neg_one_mul] at h
    exact h
  have hrev₁ : ∀ i ≤ n+n, (a^2+1)^i * shifted a (n+n-i) = -(w^n) * shifted a i := by
    rw [hm]
    have h := reversal (cast_pred K (p := p)) hnz (shifted a)
      (3*a-11) (a-3) (3*a^2-22*a-1) (by simp [shifted])
      (shifted_rec a (by rw [ha, mul_zero]))
    rw [haw, htop] at h
    exact h
  let B := hankelForm (K := K) n
  let J := invLinear n (0 : K) (-1)
  let G := invLinear n a 1
  have jsq (x : Forms K n) : J (J x) = -x := by
    apply Subtype.ext
    change invol 0 (-1) (invol 0 (-1) x.val) = -x.val
    rw [invol_sq _ _ _ x.property]
    simp [ho.neg_one_pow]
  have gsq (x : Forms K n) : G (G x) = w^n • x :=
    Subtype.ext (invol_sq a 1 x.val x.property)
  have anti (x : Forms K n) : J (G x) = -G (J x) :=
    Subtype.ext (invol_anticomm a x.val x.property ho)
  have jiso (x y : Forms K n) : B (J x) (J y) = B x y := by
    simpa only [one_mul] using form_covariance n 0 (-1) 1 hrev₀ x y
  have gadj (x y : Forms K n) : B (G x) y = -B x (G y) := by
    have h : B (G x) (G (G y)) = -(w^n) * B x (G y) :=
      form_covariance n a 1 (-(w^n)) hrev₁ x (G y)
    rw [gsq, map_smul, smul_eq_mul] at h
    apply mul_left_cancel₀ (pow_ne_zero n hw)
    simpa only [neg_mul, mul_neg] using h
  obtain ⟨U, V, hu, hv, huv, bu, bv⟩ := make_pair B J G (w^n) ht (pow_ne_zero n hw)
    jsq gsq anti jiso gadj
  have pair := move_pair (binaryBasis n) B U V hu hv huv bu bv
  dsimp only [B] at pair
  rw [hankelForm_matrix] at pair
  exact pair

end OMA.AperyGenerators

open OMA.AperyGenerators in
theorem OMA.solution : OMA.R_oeis_a228143_R1_H4_R1.H1 := by
  intro p _ hmod
  exact build_pair p hmod (AlgebraicClosure (ZMod p))
