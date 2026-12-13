import OMAReductions.R_oeis_a347928_R1_H4_R1
import Mathlib

-- Step H1 of reduction oeis-a347928.R1.H4.R1 (A347928): Theorem B for the prime 7, index 2 * m + 1.
-- Credit: @MK-Henry
-- Claim: if K = v2(m) + 1 is divisible by 3 but not by 7, and 2 * m + 1 is not 0 or 1 modulo 7,
-- then 7 does not divide the content of P(2 * m + 1).
-- Proof. V R h n a is the refinement of P(n) with one variable a_j per 2-adic level (normalised like
-- N_n = P(n)(2t)/2^(2n-1), h = 1/2). It has the symmetry V(g^(2^j) a_j) = g^n V(a) for every g, and
-- V(-1, -1, ...) = 0 for n >= 2. In F_7[X]/(X^3) the element u = 1 + X satisfies u^7 = 1, and the
-- curve a_j = -(1+X)^((2^j - 1) mod 7) is mapped by g = u^6 to the diagonal, so 7 | content forces
-- the X^2-coefficient of V(n, curve) to vanish. Truncating to finitely many levels, the first and
-- second order coefficient series in w are solved explicitly ((1 - w) Y, (1 - w) Z with sums of
-- O(w^(2^e)) and the telescoped sum Pi_e = sum_(i<=e) 2^i P(w^(2^i)), P = (1-w)/(1+w)), and a support
-- argument leaves only the diagonal levels e < K, e not divisible by 3, each contributing
-- 2 b_e^2 n (n - 1). The total is +-6 (K/3) n (n - 1), which is non-zero modulo 7.

namespace OMA.ZB

open OMA.S_oeis_a347928

open Polynomial OMA.S_oeis_a347928

lemma P_zero : P 0 = 0 := by rw [P.eq_1]

lemma P_one : P 1 = X := by rw [P.eq_2]

lemma P_rec (n : ℕ) : P (n + 2) =
    (if Even (n + 2) then (2 : ℤ[X]) ^ (n + 1) * P ((n + 2) / 2) else 0)
      + ∑ k ∈ Finset.range (n + 1), P (k + 1) * P (n + 1 - k) := by
  rw [P.eq_3]
  congr 1
  exact Fin.sum_univ_eq_sum_range (fun k => P (k + 1) * P (n + 1 - k)) (n + 1)

/-- The full refinement (one variable `a j` for the symmetry cycles of length `2^j`), normalised
like `N_n`, with `h` playing the role of `1/2`. -/
def V (R : Type) [CommRing R] (h : R) : ℕ → (ℕ → R) → R
  | 0 => fun _ => 0
  | 1 => fun a => a 0
  | (n+2) => fun a =>
      h * ((if Even (n+2) then V R h ((n+2)/2) (fun j => a (j+1)) else 0)
        + ∑ k : Fin (n+1), V R h (k.1+1) a * V R h (n+1-k.1) a)
decreasing_by
  all_goals (try have := k.2)
  all_goals omega

section basics

variable {R : Type} [CommRing R]

lemma V_zero (h : R) (a : ℕ → R) : V R h 0 a = 0 := by rw [V.eq_1]

lemma V_one (h : R) (a : ℕ → R) : V R h 1 a = a 0 := by rw [V.eq_2]

lemma V_rec (h : R) (n : ℕ) (a : ℕ → R) : V R h (n + 2) a =
    h * ((if Even (n + 2) then V R h ((n + 2) / 2) (fun j => a (j + 1)) else 0)
      + ∑ k ∈ Finset.range (n + 1), V R h (k + 1) a * V R h (n + 1 - k) a) := by
  rw [V.eq_3]
  beta_reduce
  congr 2
  exact Fin.sum_univ_eq_sum_range (fun k => V R h (k + 1) a * V R h (n + 1 - k) a) (n + 1)

lemma V_map {S : Type} [CommRing S] (f : R →+* S) (h : R) (n : ℕ) : ∀ a : ℕ → R,
    f (V R h n a) = V S (f h) n (fun j => f (a j)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec, map_mul, map_add, map_sum]
      congr 2
      · split_ifs with hev
        · exact ih ((n+2)/2) (by omega) (fun j => a (j + 1))
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]

/-- The diagonal is `P` itself: `P(n)(2t) = 2^(2n-1) V(n)(t, t, ...)`. -/
lemma V_diag (h : R) (h2 : (2 : R) * h = 1) (n : ℕ) : ∀ t : R,
    aeval (2 * t) (P n) = 2 ^ (2 * n - 1) * V R h n (fun _ => t) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro t
    match n, ih with
    | 0, _ => simp [V_zero, P_zero]
    | 1, _ => simp [V_one, P_one]
    | (n+2), ih =>
      rw [P_rec, V_rec, map_add, map_sum]
      have hpow : (2 : R) ^ (2 * (n + 2) - 1) * h = 2 ^ (2 * n + 2) := by
        have : 2 * (n + 2) - 1 = (2 * n + 2) + 1 := by omega
        rw [this, pow_succ, mul_assoc, h2, mul_one]
      rw [← mul_assoc, hpow, mul_add, Finset.mul_sum]
      congr 1
      · split_ifs with hev
        · obtain ⟨r, hr⟩ := hev
          have hhalf : (n + 2) / 2 = r := by omega
          rw [map_mul, map_pow, map_ofNat, hhalf, ih r (by omega)]
          have : 2 * n + 2 = (n + 1) + (2 * r - 1) := by omega
          rw [this, pow_add]
          ring
        · simp
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [map_mul, ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : 2 * n + 2 = (2 * (k + 1) - 1) + (2 * (n + 1 - k) - 1) := by omega
        rw [this, pow_add]
        ring

/-- The symmetry, valid for every `γ`. -/
lemma V_sym (h : R) (n : ℕ) : ∀ (γ : R) (a : ℕ → R),
    V R h n (fun j => γ ^ (2 ^ j) * a j) = γ ^ n * V R h n a := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro γ a
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      have hsum : ∀ k ∈ Finset.range (n + 1),
          V R h (k + 1) (fun j => γ ^ (2 ^ j) * a j) * V R h (n + 1 - k) (fun j => γ ^ (2 ^ j) * a j)
            = γ ^ (n + 2) * (V R h (k + 1) a * V R h (n + 1 - k) a) := by
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
        have : n + 2 = (k + 1) + (n + 1 - k) := by omega
        rw [this, pow_add]
        ring
      rw [Finset.sum_congr rfl hsum, ← Finset.mul_sum]
      split_ifs with hev
      · obtain ⟨r, hr⟩ := hev
        have hhalf : (n + 2) / 2 = r := by omega
        rw [hhalf]
        have hshift : (fun j => (fun j => γ ^ (2 ^ j) * a j) (j + 1))
            = (fun j => (γ ^ 2) ^ (2 ^ j) * a (j + 1)) := by
          funext j
          simp only
          rw [← pow_mul, pow_succ, mul_comm 2 (2 ^ j)]
        rw [hshift, ih r (by omega) (γ ^ 2) (fun j => a (j + 1))]
        have : γ ^ (n + 2) = (γ ^ 2) ^ r := by rw [← pow_mul]; congr 1; omega
        rw [this]
        ring
      · ring

/-- `V n a` only depends on the levels `j` with `2^j ≤ n`. -/
lemma V_local (h : R) (n : ℕ) : ∀ (a b : ℕ → R), (∀ j, 2 ^ j ≤ n → a j = b j) →
    V R h n a = V R h n b := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro a b hab
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one, hab 0 (by norm_num)]
    | (n+2), ih =>
      rw [V_rec, V_rec]
      congr 2
      · split_ifs with hev
        · apply ih ((n+2)/2) (by omega)
          intro j hj
          apply hab (j + 1)
          rw [pow_succ]
          omega
        · rfl
      · apply Finset.sum_congr rfl
        intro k hk
        have hk' := Finset.mem_range.mp hk
        rw [ih (k+1) (by omega) a b (fun j hj => hab j (by omega)),
          ih (n+1-k) (by omega) a b (fun j hj => hab j (by omega))]

/-- The base point: all variables `-1`. -/
lemma V_neg_one (h : R) (n : ℕ) :
    V R h n (fun _ => -1) = if n = 1 then -1 else 0 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => simp [V_zero]
    | 1, _ => simp [V_one]
    | (n+2), ih =>
      rw [V_rec]
      rcases Nat.eq_zero_or_pos n with h0 | hpos
      · subst h0
        have h22 : (0 + 2) / 2 = 1 := rfl
        have hev : Even (0 + 2) := by decide
        rw [if_pos hev, h22, Finset.sum_range_one]
        simp [V_one]
      · have hsum : ∑ k ∈ Finset.range (n+1),
            V R h (k+1) (fun _ => -1) * V R h (n+1-k) (fun _ => -1) = 0 := by
          apply Finset.sum_eq_zero
          intro k hk
          have hk' := Finset.mem_range.mp hk
          rw [ih (k+1) (by omega), ih (n+1-k) (by omega)]
          by_cases h1 : k + 1 = 1
          · have h2 : ¬ (n + 1 - k = 1) := by omega
            rw [if_neg h2, mul_zero]
          · rw [if_neg h1, zero_mul]
        have h2 : ¬ (n + 2 = 1) := by omega
        rw [hsum, if_neg h2, add_zero]
        by_cases hev : Even (n + 2)
        · obtain ⟨r, hr⟩ := hev
          have h1 : ¬ ((n+2)/2 = 1) := by omega
          rw [if_pos ⟨r, hr⟩]
          have := ih ((n+2)/2) (by omega)
          rw [this, if_neg h1, mul_zero]
        · rw [if_neg hev, mul_zero]

end basics

/-- Coefficient series of level `j`: `n ↦` the `k`-th coefficient of `V n` at the shifted curve. -/
noncomputable def Gs (a : ℕ → Polynomial (ZMod 7)) (j k : ℕ) : PowerSeries (ZMod 7) :=
  PowerSeries.mk (fun n => (V (Polynomial (ZMod 7)) 4 n (fun i => a (i + j))).coeff k)

lemma sum_antidiag_shift {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → M) (n : ℕ)
    (h0 : ∀ b, f 0 b = 0) (h0' : ∀ a, f a 0 = 0) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2), f p.1 p.2
      = ∑ j ∈ Finset.range (n+1), f (j+1) (n+1-j) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ f (n+2), Finset.sum_range_succ',
    Finset.sum_range_succ, h0, add_zero]
  have hlast : f (n + 1 + 1) (n + 2 - (n + 1 + 1)) = 0 := by
    have : n + 2 - (n + 1 + 1) = 0 := by omega
    rw [this]; exact h0' _
  rw [hlast, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have : n + 2 - (j + 1) = n + 1 - j := by omega
  rw [this]

lemma poly_coeff_mul_range {A : Type} [CommRing A] (p q : Polynomial A) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k+1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * q.coeff j) k

lemma two_mul_four : (2 : ZMod 7) * 4 = 1 := by decide

lemma coeff_four_mul (p : Polynomial (ZMod 7)) (k : ℕ) : (4 * p).coeff k = 4 * p.coeff k := by
  have h4 : (4 : Polynomial (ZMod 7)) = Polynomial.C 4 := by
    rw [show (4 : ZMod 7) = ((4 : ℕ) : ZMod 7) by norm_num, Polynomial.C_eq_natCast]; norm_num
  rw [h4, Polynomial.coeff_C_mul]

lemma C_two : PowerSeries.C (2 : ZMod 7) = 2 := map_ofNat _ 2

lemma Gs_eq (a : ℕ → Polynomial (ZMod 7)) (j k : ℕ) :
    PowerSeries.C (2 : ZMod 7) * Gs a j k
      = PowerSeries.C (2 * (a j).coeff k) * PowerSeries.X
        + PowerSeries.expand 2 two_ne_zero (Gs a (j + 1) k)
        + ∑ i ∈ Finset.range (k+1), Gs a j i * Gs a j (k - i) := by
  ext n
  rw [PowerSeries.coeff_C_mul, map_add, map_add, map_sum, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X, PowerSeries.coeff_expand]
  simp only [PowerSeries.coeff_mul, Gs, PowerSeries.coeff_mk]
  match n with
  | 0 =>
    simp [V_zero]
  | 1 =>
    have hodd : ¬ (2 ∣ 1) := by decide
    rw [if_neg hodd, add_zero, if_pos rfl, mul_one, V_one, zero_add]
    have hz : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal 1,
        (V (Polynomial (ZMod 7)) 4 p.1 (fun i => a (i + j))).coeff i
          * (V (Polynomial (ZMod 7)) 4 p.2 (fun i => a (i + j))).coeff (k - i) = 0 := by
      intro i _
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun x y => (V (Polynomial (ZMod 7)) 4 x (fun i => a (i + j))).coeff i
          * (V (Polynomial (ZMod 7)) 4 y (fun i => a (i + j))).coeff (k - i)) 1]
      simp [Finset.sum_range_succ, V_zero]
    rw [Finset.sum_eq_zero hz, add_zero]
  | (n+2) =>
    have hne : ¬ (n + 2 = 1) := by omega
    rw [if_neg hne, mul_zero, zero_add]
    rw [V_rec]
    rw [coeff_four_mul, ← mul_assoc, two_mul_four, one_mul]
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (V (Polynomial (ZMod 7)) 4 (i + 1) (fun i => a (i + j))
          * V (Polynomial (ZMod 7)) 4 (n + 1 - i) (fun i => a (i + j))).coeff k
        = ∑ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (V (Polynomial (ZMod 7)) 4 p.1 (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod 7)) 4 p.2 (fun i => a (i + j))).coeff (k - i) := by
      have h1 : ∀ i ∈ Finset.range (k+1), ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n+2),
          (V (Polynomial (ZMod 7)) 4 p.1 (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod 7)) 4 p.2 (fun i => a (i + j))).coeff (k - i)
          = ∑ t ∈ Finset.range (n+1), (V (Polynomial (ZMod 7)) 4 (t+1) (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod 7)) 4 (n+1-t) (fun i => a (i + j))).coeff (k - i) := by
        intro i _
        exact sum_antidiag_shift (fun x y => (V (Polynomial (ZMod 7)) 4 x (fun i => a (i + j))).coeff i
            * (V (Polynomial (ZMod 7)) 4 y (fun i => a (i + j))).coeff (k - i)) n
          (fun b => by simp [V_zero]) (fun a' => by simp [V_zero])
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t _
      exact poly_coeff_mul_range _ _ k
    rw [hsum]
    congr 1
    by_cases hev : Even (n + 2)
    · have hdvd : 2 ∣ n + 2 := even_iff_two_dvd.mp hev
      rw [if_pos hev, if_pos hdvd]
      have hf : (fun i => (fun i => a (i + j)) (i + 1)) = (fun i => a (i + (j + 1))) := by
        funext i
        simp only
        congr 1
        omega
      rw [hf]
    · have hdvd : ¬ (2 ∣ n + 2) := fun h => hev (even_iff_two_dvd.mpr h)
      rw [if_neg hev, if_neg hdvd]
      simp

/-- Order zero: along a curve through the base point, the zeroth coefficient series is `-X`. -/
lemma Gs_zero (a : ℕ → Polynomial (ZMod 7)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Gs a j 0 = - PowerSeries.X := by
  ext n
  rw [Gs, PowerSeries.coeff_mk, map_neg, PowerSeries.coeff_X]
  have hc : (V (Polynomial (ZMod 7)) 4 n (fun i => a (i + j))).coeff 0
      = Polynomial.constantCoeff (V (Polynomial (ZMod 7)) 4 n (fun i => a (i + j))) := by
    rw [Polynomial.constantCoeff_apply]
  rw [hc, V_map]
  have hf : (fun i => Polynomial.constantCoeff (a (i + j))) = (fun _ => (-1 : ZMod 7)) := by
    funext i
    rw [Polynomial.constantCoeff_apply, ha]
  have h4 : Polynomial.constantCoeff (4 : Polynomial (ZMod 7)) = 4 := by simp
  rw [hf, h4, V_neg_one]
  split_ifs <;> simp

/-- The linear operator of the linearised equations. -/
noncomputable def Lop (U : ℕ → PowerSeries (ZMod 7)) (j : ℕ) : PowerSeries (ZMod 7) :=
  PowerSeries.C (2 : ZMod 7) * (1 + PowerSeries.X) * U j - PowerSeries.expand 2 two_ne_zero (U (j + 1))

lemma Gs_one_eq (a : ℕ → Polynomial (ZMod 7)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop (fun j => Gs a j 1) j = PowerSeries.C (2 * (a j).coeff 1) * PowerSeries.X := by
  have h := Gs_eq a j 1
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_self,
    Nat.sub_zero, Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

lemma Gs_two_eq (a : ℕ → Polynomial (ZMod 7)) (ha : ∀ j, (a j).coeff 0 = -1) (j : ℕ) :
    Lop (fun j => Gs a j 2) j = PowerSeries.C (2 * (a j).coeff 2) * PowerSeries.X
      + Gs a j 1 * Gs a j 1 := by
  have h := Gs_eq a j 2
  have e0 : (2 : ℕ) - 0 = 2 := rfl
  have e1 : (2 : ℕ) - 1 = 1 := rfl
  have e2 : (2 : ℕ) - 2 = 0 := rfl
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, e0, e1, e2,
    Gs_zero a ha] at h
  rw [Lop]
  rw [C_two] at h ⊢
  linear_combination h

/-- Uniqueness for the linearised equations. -/
lemma Lop_unique (U W : ℕ → PowerSeries (ZMod 7))
    (hU : ∀ j, PowerSeries.constantCoeff (U j) = 0) (hW : ∀ j, PowerSeries.constantCoeff (W j) = 0)
    (hL : ∀ j, Lop U j = Lop W j) : ∀ j, U j = W j := by
  have key : ∀ n j, PowerSeries.coeff n (U j) = PowerSeries.coeff n (W j) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro j
      match n, ih with
      | 0, _ =>
        rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_zero_eq_constantCoeff_apply,
          hU, hW]
      | (m+1), ih =>
        have hc := congrArg (PowerSeries.coeff (m+1)) (hL j)
        simp only [Lop, map_sub, mul_add, mul_one, add_mul, map_add, PowerSeries.coeff_C_mul,
          mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_expand] at hc
        have hprev := ih m (by omega) j
        have hhalf : (if 2 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 2) (U (j + 1)) else 0)
            = (if 2 ∣ m + 1 then PowerSeries.coeff ((m + 1) / 2) (W (j + 1)) else 0) := by
          split_ifs with hd
          · exact ih ((m+1)/2) (by omega) (j+1)
          · rfl
        rw [hprev, hhalf] at hc
        have h2 : (2 : ZMod 7) * PowerSeries.coeff (m + 1) (U j)
            = 2 * PowerSeries.coeff (m + 1) (W j) := by linear_combination hc
        have hu : IsUnit (2 : ZMod 7) := by decide
        exact hu.mul_left_cancel h2
  intro j
  ext n
  exact key n j

lemma pow2_ne (e : ℕ) : 2 ^ e ≠ 0 := pow_ne_zero e two_ne_zero

lemma expand_congr {p q : ℕ} (hpq : p = q) (hp : p ≠ 0) (hq : q ≠ 0) (f : PowerSeries (ZMod 7)) :
    PowerSeries.expand p hp f = PowerSeries.expand q hq f := by
  subst hpq; rfl

lemma expand_two_pow_succ (e : ℕ) (f : PowerSeries (ZMod 7)) :
    PowerSeries.expand 2 two_ne_zero (PowerSeries.expand (2 ^ e) (pow2_ne e) f)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr (by rw [pow_succ']) _ _ f

lemma expand_pow_two (e : ℕ) (f : PowerSeries (ZMod 7)) :
    PowerSeries.expand (2 ^ e) (pow2_ne e) (PowerSeries.expand 2 two_ne_zero f)
      = PowerSeries.expand (2 ^ (e + 1)) (pow2_ne (e + 1)) f := by
  rw [← PowerSeries.expand_mul]
  exact expand_congr (by rw [pow_succ]) _ _ f

lemma expand_pow_zero (f : PowerSeries (ZMod 7)) :
    PowerSeries.expand (2 ^ 0) (pow2_ne 0) f = f := by
  rw [expand_congr (by norm_num : 2 ^ 0 = 1) _ one_ne_zero, PowerSeries.expand_one_apply]

noncomputable def Os : PowerSeries (ZMod 7) := PowerSeries.mk (fun N => if N % 2 = 1 then 1 else 0)
noncomputable def Rs : PowerSeries (ZMod 7) := PowerSeries.mk (fun N => if N = 0 then 0 else 1)
noncomputable def Ps : PowerSeries (ZMod 7) :=
  PowerSeries.mk (fun N => if N = 0 then 1 else 2 * (-1) ^ N)

noncomputable def Oe (e : ℕ) : PowerSeries (ZMod 7) := PowerSeries.expand (2 ^ e) (pow2_ne e) Os
noncomputable def ExR (e : ℕ) : PowerSeries (ZMod 7) := PowerSeries.expand (2 ^ e) (pow2_ne e) Rs

/-- The closed form of `Σ_{i ≤ m} 2^i P(w^(2^i))`. -/
noncomputable def Pi (m : ℕ) : PowerSeries (ZMod 7) :=
  ((2 : PowerSeries (ZMod 7)) ^ (m + 1) - 1) - 2 * Rs + (2 : PowerSeries (ZMod 7)) ^ (m + 2) * ExR (m + 1)

lemma Oe_zero : Oe 0 = Os := expand_pow_zero Os
lemma ExR_zero : ExR 0 = Rs := expand_pow_zero Rs
lemma Oe_succ (e : ℕ) : PowerSeries.expand 2 two_ne_zero (Oe e) = Oe (e + 1) :=
  expand_two_pow_succ e Os
lemma ExR_succ (e : ℕ) : PowerSeries.expand 2 two_ne_zero (ExR e) = ExR (e + 1) :=
  expand_two_pow_succ e Rs

lemma constantCoeff_Os : PowerSeries.constantCoeff Os = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Os, PowerSeries.coeff_mk]; simp

lemma constantCoeff_Rs : PowerSeries.constantCoeff Rs = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Rs, PowerSeries.coeff_mk]; simp

lemma constantCoeff_ExR (e : ℕ) : PowerSeries.constantCoeff (ExR e) = 0 := by
  rw [ExR, PowerSeries.constantCoeff_expand, constantCoeff_Rs]

lemma constantCoeff_Oe (e : ℕ) : PowerSeries.constantCoeff (Oe e) = 0 := by
  rw [Oe, PowerSeries.constantCoeff_expand, constantCoeff_Os]

lemma coeff_X_sq_mul (f : PowerSeries (ZMod 7)) (N : ℕ) :
    PowerSeries.coeff (N + 2) ((PowerSeries.X : PowerSeries (ZMod 7)) ^ 2 * f) = PowerSeries.coeff N f := by
  rw [PowerSeries.coeff_X_pow_mul', if_pos (by omega)]; congr 1

lemma one_sub_X_sq_mul_Os : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * Os = (PowerSeries.X : PowerSeries (ZMod 7)) := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  match N with
  | 0 => simp [Os, PowerSeries.coeff_X_pow_mul']
  | 1 => simp [Os, PowerSeries.coeff_X_pow_mul']
  | (N+2) =>
    rw [coeff_X_sq_mul, Os, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
      if_neg (show ¬ (N + 2 = 1) by omega), show (N + 2) % 2 = N % 2 by omega, sub_self]

lemma one_sub_X_mul_Rs : (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Rs = (PowerSeries.X : PowerSeries (ZMod 7)) := by
  ext N
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X]
  match N with
  | 0 => simp [Rs]
  | (N+1) =>
    rw [PowerSeries.coeff_succ_X_mul, Rs, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    · rw [if_neg (by omega), if_neg (by omega), sub_self]

lemma one_add_X_mul_Ps : (1 + (PowerSeries.X : PowerSeries (ZMod 7))) * Ps = 1 - (PowerSeries.X : PowerSeries (ZMod 7)) := by
  ext N
  rw [add_mul, one_mul, map_add, map_sub, PowerSeries.coeff_X, PowerSeries.coeff_one]
  match N with
  | 0 => simp [Ps]
  | (N+1) =>
    rw [PowerSeries.coeff_succ_X_mul, Ps, PowerSeries.coeff_mk, PowerSeries.coeff_mk, if_neg (by omega)]
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp; decide
    · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), pow_succ]; ring

lemma Ps_eq : Ps = 1 - 2 * Rs + 4 * ExR 1 := by
  ext N
  have h2 : (2 : PowerSeries (ZMod 7)) = PowerSeries.C 2 := (map_ofNat _ 2).symm
  have h4 : (4 : PowerSeries (ZMod 7)) = PowerSeries.C 4 := (map_ofNat _ 4).symm
  rw [h2, h4, map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_one,
    ExR, PowerSeries.coeff_expand]
  simp only [Ps, Rs, PowerSeries.coeff_mk, pow_one]
  rcases Nat.even_or_odd N with ⟨r, hr⟩ | ⟨r, hr⟩
  · subst hr
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h; simp
    · have h1 : r + r ≠ 0 := by omega
      have h2 : 2 ∣ r + r := ⟨r, by ring⟩
      have h3 : (r + r) / 2 ≠ 0 := by omega
      simp only [h1, h2, h3, if_false, if_true]
      rw [show r + r = 2 * r by ring, pow_mul]; norm_num
  · subst hr
    have h1 : 2 * r + 1 ≠ 0 := by omega
    have h2 : ¬ 2 ∣ 2 * r + 1 := by omega
    simp only [h1, h2, if_false]
    rw [pow_succ, pow_mul]; norm_num

lemma Pi_zero : Pi 0 = Ps := by
  rw [Pi, Ps_eq]; ring

lemma Pi_succ (m : ℕ) : Pi (m + 1) = Ps + 2 * PowerSeries.expand 2 two_ne_zero (Pi m) := by
  have e2 : PowerSeries.expand 2 two_ne_zero (2 : PowerSeries (ZMod 7)) = 2 := by
    rw [← map_ofNat PowerSeries.C 2, PowerSeries.expand_C]
  have eR : PowerSeries.expand 2 two_ne_zero Rs = ExR 1 := by
    rw [← ExR_zero, ExR_succ]
  rw [Pi, Pi, Ps_eq, map_add, map_sub, map_sub, map_mul, map_mul, map_pow, map_pow, map_one, e2, eR,
    ExR_succ]
  ring

/-- `O(w)^2 = Σ x w^(2x)`. -/
noncomputable def Q2 : PowerSeries (ZMod 7) := Os * Os

lemma one_sub_X_sq_mul_Q2 : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * Q2 = (PowerSeries.X : PowerSeries (ZMod 7)) * Os := by
  rw [Q2, ← mul_assoc, one_sub_X_sq_mul_Os]

lemma coeff_rec (F G : PowerSeries (ZMod 7)) (hFG : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * F = G) (N : ℕ) :
    PowerSeries.coeff (N + 2) F = PowerSeries.coeff (N + 2) G + PowerSeries.coeff N F := by
  have h := congrArg (PowerSeries.coeff (N + 2)) hFG
  rw [sub_mul, one_mul, map_sub, coeff_X_sq_mul] at h
  linear_combination h

lemma Q2_coeff (x : ℕ) :
    PowerSeries.coeff (2 * x) Q2 = (x : (ZMod 7)) ∧ PowerSeries.coeff (2 * x + 1) Q2 = 0 := by
  induction x with
  | zero =>
    constructor
    · simp [Q2, constantCoeff_Os]
    · rw [Q2, PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, Os]
  | succ x ih =>
    constructor
    · rw [show 2 * (x + 1) = 2 * x + 2 by ring, coeff_rec Q2 _ one_sub_X_sq_mul_Q2,
        show 2 * x + 2 = (2 * x + 1) + 1 by ring, PowerSeries.coeff_succ_X_mul, ih.1, Os,
        PowerSeries.coeff_mk, if_pos (by omega)]
      push_cast; ring
    · rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring, coeff_rec Q2 _ one_sub_X_sq_mul_Q2,
        show 2 * x + 1 + 2 = (2 * x + 2) + 1 by ring, PowerSeries.coeff_succ_X_mul, ih.2, Os,
        PowerSeries.coeff_mk, if_neg (by omega), add_zero]

/-- `R(w^2) O(w)^2`, coefficients `x(x-1)/2` at `2x`. -/
noncomputable def T2 : PowerSeries (ZMod 7) := ExR 1 * Q2

lemma one_sub_X_sq_mul_ExR1 : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * ExR 1 = (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2 := by
  have h := congrArg (PowerSeries.expand 2 two_ne_zero) one_sub_X_mul_Rs
  rw [map_mul, map_sub, map_one, PowerSeries.expand_X, ← ExR_zero, ExR_succ] at h
  exact h

lemma one_sub_X_sq_mul_T2 : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * T2 = (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2 * Q2 := by
  rw [T2, ← mul_assoc, one_sub_X_sq_mul_ExR1]

lemma seven_eq_zero : (7 : (ZMod 7)) = 0 := by decide

lemma T2_coeff (x : ℕ) :
    PowerSeries.coeff (2 * x) T2 = (x : (ZMod 7)) * ((x : (ZMod 7)) - 1) * 4
      ∧ PowerSeries.coeff (2 * x + 1) T2 = 0 := by
  induction x with
  | zero =>
    constructor
    · simp [T2, Q2, constantCoeff_Os]
    · rw [T2, PowerSeries.coeff_mul]
      simp [Finset.Nat.antidiagonal_succ, Q2, constantCoeff_Os, constantCoeff_ExR]
  | succ x ih =>
    constructor
    · rw [show 2 * (x + 1) = 2 * x + 2 by ring, coeff_rec T2 _ one_sub_X_sq_mul_T2,
        coeff_X_sq_mul, (Q2_coeff x).1, ih.1]
      push_cast
      linear_combination (-(x : (ZMod 7))) * seven_eq_zero
    · rw [show 2 * (x + 1) + 1 = (2 * x + 1) + 2 by ring, coeff_rec T2 _ one_sub_X_sq_mul_T2,
        coeff_X_sq_mul, (Q2_coeff x).2, ih.2, add_zero]

lemma Oe_sq (e : ℕ) : Oe e * Oe e = PowerSeries.expand (2 ^ e) (pow2_ne e) Q2 := by
  rw [Oe, Q2, map_mul]

lemma ExR_one : ExR 1 = PowerSeries.expand 2 two_ne_zero Rs := expand_congr (by norm_num) _ _ Rs

lemma ExR_Oe_sq (e : ℕ) :
    ExR (e + 1) * (Oe e * Oe e) = PowerSeries.expand (2 ^ e) (pow2_ne e) T2 := by
  rw [Oe_sq, T2, map_mul, ExR_one, expand_pow_two, ExR]

/-- Coefficients of `O_e`: `1` exactly at the `N` with 2-adic valuation `e`. -/
lemma coeff_Oe (e N : ℕ) :
    PowerSeries.coeff N (Oe e) = if 2 ^ e ∣ N ∧ ¬ 2 ^ (e + 1) ∣ N then 1 else 0 := by
  rw [Oe, PowerSeries.coeff_expand]
  by_cases h1 : 2 ^ e ∣ N
  · obtain ⟨q, rfl⟩ := h1
    rw [if_pos (dvd_mul_right _ _), Os, PowerSeries.coeff_mk, Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (e + 1) ∣ 2 ^ e * q ↔ 2 ∣ q := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    by_cases hq : 2 ∣ q
    · rw [if_neg (by omega), if_neg (fun h => h.2 (hiff.mpr hq))]
    · rw [if_pos (by omega), if_pos ⟨dvd_mul_right _ _, fun h => hq (hiff.mp h)⟩]
  · rw [if_neg h1, if_neg (fun h => h1 h.1)]

/-- One term of the first order solution at level `j`. -/
noncomputable def Yt (b : ℕ → (ZMod 7)) (j E : ℕ) : PowerSeries (ZMod 7) :=
  if j ≤ E then (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * 4 ^ (E - j)) * Oe (E - j) else 0

noncomputable def Ysol (L : ℕ) (b : ℕ → (ZMod 7)) (j : ℕ) : PowerSeries (ZMod 7) :=
  ∑ E ∈ Finset.range (L + 1), Yt b j E

/-- One pair term of the second order solution at level `j`. -/
noncomputable def Zq (b : ℕ → (ZMod 7)) (j E E' : ℕ) : PowerSeries (ZMod 7) :=
  if j ≤ E ∧ j ≤ E' then
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * b E' * 4 ^ (E + E' - 2 * j + 1)) * Oe (E - j) * Oe (E' - j) * Pi (min E E' - j)
  else 0

noncomputable def Zsol (L : ℕ) (b c : ℕ → (ZMod 7)) (j : ℕ) : PowerSeries (ZMod 7) :=
  ∑ E ∈ Finset.range (L + 1), Yt c j E
    + ∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), Zq b j E E'

lemma expand_C7 (r : (ZMod 7)) : (PowerSeries.expand 2 two_ne_zero) ((PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r := PowerSeries.expand_C 2 two_ne_zero r

lemma ex2_C_mul (r : (ZMod 7)) (F : PowerSeries (ZMod 7)) : (PowerSeries.expand 2 two_ne_zero) ((PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * F) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * (PowerSeries.expand 2 two_ne_zero) F := by
  rw [map_mul, expand_C7]

lemma ex2_C_mul3 (r : (ZMod 7)) (F G H : PowerSeries (ZMod 7)) :
    (PowerSeries.expand 2 two_ne_zero) ((PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * F * G * H) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * (PowerSeries.expand 2 two_ne_zero) F * (PowerSeries.expand 2 two_ne_zero) G * (PowerSeries.expand 2 two_ne_zero) H := by
  rw [map_mul, map_mul, map_mul, expand_C7]

lemma Yt_step (b : ℕ → (ZMod 7)) (j E : ℕ) :
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * Yt b j E - (PowerSeries.expand 2 two_ne_zero) (Yt b (j + 1) E) = if E = j then (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * b j) * Os else 0 := by
  unfold Yt
  rcases lt_trichotomy E j with hlt | heq | hgt
  · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), map_zero]; ring
  · rw [heq, if_pos le_rfl, if_neg (show ¬ (j + 1 ≤ j) by omega), if_pos rfl, map_zero,
      Nat.sub_self, pow_zero, mul_one, Oe_zero, map_mul]; ring
  · obtain ⟨d, rfl⟩ : ∃ d, E = j + 1 + d := ⟨E - (j + 1), by omega⟩
    rw [if_pos (show j ≤ j + 1 + d by omega), if_pos (show j + 1 ≤ j + 1 + d by omega),
      if_neg (show ¬ (j + 1 + d = j) by omega), ex2_C_mul, Oe_succ,
      show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    have hconst : (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * 4 ^ (d + 1)) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * 4 ^ d) := by
      rw [← map_mul]; congr 1
      linear_combination (b (j + 1 + d) * 4 ^ d) * seven_eq_zero
    linear_combination (Oe (d + 1)) * hconst

lemma Ysol_step (L : ℕ) (b : ℕ → (ZMod 7)) (hb : ∀ j, L < j → b j = 0) (j : ℕ) :
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * Ysol L b j - (PowerSeries.expand 2 two_ne_zero) (Ysol L b (j + 1)) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * b j) * Os := by
  unfold Ysol
  rw [map_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Yt_step]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [hb j (by simp at h; omega), mul_zero, map_zero, zero_mul]

lemma Zq_step (b : ℕ → (ZMod 7)) (j E E' : ℕ) :
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * Zq b j E E' - (PowerSeries.expand 2 two_ne_zero) (Zq b (j + 1) E E') = Ps * (Yt b j E * Yt b j E') := by
  unfold Zq Yt
  by_cases hc : j ≤ E ∧ j ≤ E'
  · rw [if_pos hc, if_pos hc.1, if_pos hc.2]
    by_cases hc1 : j + 1 ≤ E ∧ j + 1 ≤ E'
    · rw [if_pos hc1]
      obtain ⟨d, rfl⟩ : ∃ d, E = j + 1 + d := ⟨E - (j + 1), by omega⟩
      obtain ⟨d', rfl⟩ : ∃ d', E' = j + 1 + d' := ⟨E' - (j + 1), by omega⟩
      rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d' - j = d' + 1 by omega,
        show j + 1 + d - (j + 1) = d by omega, show j + 1 + d' - (j + 1) = d' by omega,
        show j + 1 + d + (j + 1 + d') - 2 * j + 1 = d + d' + 3 by omega,
        show j + 1 + d + (j + 1 + d') - 2 * (j + 1) + 1 = d + d' + 1 by omega,
        show min (j + 1 + d) (j + 1 + d') - j = min d d' + 1 by omega,
        show min (j + 1 + d) (j + 1 + d') - (j + 1) = min d d' by omega,
        Pi_succ, ex2_C_mul3, Oe_succ, Oe_succ]
      have h1 : (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * b (j + 1 + d') * 4 ^ (d + d' + 3))
          = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * 4 ^ (d + 1)) * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d') * 4 ^ (d' + 1)) := by
        rw [← map_mul, ← map_mul]; congr 1
        linear_combination (b (j + 1 + d) * b (j + 1 + d') * 4 ^ (d + d') * 16) * seven_eq_zero
      have h2 : (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * b (j + 1 + d') * 4 ^ (d + d' + 3)) * 2
          = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b (j + 1 + d) * b (j + 1 + d') * 4 ^ (d + d' + 1)) := by
        rw [← map_mul, show (2 : PowerSeries (ZMod 7)) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 from (map_ofNat _ 2).symm, ← map_mul]
        congr 1
        linear_combination (b (j + 1 + d) * b (j + 1 + d') * 4 ^ (d + d') * 36) * seven_eq_zero
      linear_combination (Oe (d + 1) * Oe (d' + 1) * Ps) * h1
        + (Oe (d + 1) * Oe (d' + 1) * (PowerSeries.expand 2 two_ne_zero) (Pi (min d d'))) * h2
    · rw [if_neg hc1, map_zero, sub_zero]
      have hm : min E E' - j = 0 := by omega
      rw [hm, Pi_zero]
      have h1 : (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * b E' * 4 ^ (E + E' - 2 * j + 1))
          = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * 4 ^ (E - j)) * (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E' * 4 ^ (E' - j)) := by
        rw [← map_mul, ← map_mul]; congr 1
        rw [show E + E' - 2 * j + 1 = (E - j) + (E' - j) + 1 by omega, pow_succ, pow_add]
        linear_combination (b E * b E' * 4 ^ (E - j) * 4 ^ (E' - j)) * seven_eq_zero
      linear_combination (Oe (E - j) * Oe (E' - j) * Ps) * h1
  · have hc1 : ¬ (j + 1 ≤ E ∧ j + 1 ≤ E') := by omega
    rw [if_neg hc, if_neg hc1, map_zero]
    rcases not_and_or.mp hc with h | h <;> simp [h]

lemma Zsum_step (L : ℕ) (b : ℕ → (ZMod 7)) (j : ℕ) :
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), Zq b j E E')
      - (PowerSeries.expand 2 two_ne_zero) (∑ E ∈ Finset.range (L + 1), ∑ E' ∈ Finset.range (L + 1), Zq b (j + 1) E E')
      = Ps * (Ysol L b j * Ysol L b j) := by
  rw [Ysol, Finset.sum_mul_sum]
  simp only [Finset.mul_sum, map_sum]
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E _
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro E' _
  exact Zq_step b j E E'

lemma Zsol_step (L : ℕ) (b c : ℕ → (ZMod 7)) (hc : ∀ j, L < j → c j = 0) (j : ℕ) :
    (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * Zsol L b c j - (PowerSeries.expand 2 two_ne_zero) (Zsol L b c (j + 1))
      = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * c j) * Os + Ps * (Ysol L b j * Ysol L b j) := by
  have hY := Ysol_step L c hc j
  unfold Ysol at hY
  have hZ := Zsum_step L b j
  unfold Zsol
  rw [map_add]
  linear_combination hY + hZ

lemma one_sub_X_mul_Ps_sq : (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * Ps = (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * (1 - (PowerSeries.X : PowerSeries (ZMod 7))) := by
  rw [show (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) = (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * (1 + (PowerSeries.X : PowerSeries (ZMod 7))) by ring, mul_assoc, one_add_X_mul_Ps]

lemma expand_one_sub_X (F : PowerSeries (ZMod 7)) : (PowerSeries.expand 2 two_ne_zero) ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * F) = (1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2) * (PowerSeries.expand 2 two_ne_zero) F := by
  rw [map_mul, map_sub, map_one, PowerSeries.expand_X]

lemma constantCoeff_Yt (b : ℕ → (ZMod 7)) (j E : ℕ) : PowerSeries.constantCoeff (Yt b j E) = 0 := by
  unfold Yt; split_ifs <;> simp [constantCoeff_Oe]

lemma constantCoeff_Zq (b : ℕ → (ZMod 7)) (j E E' : ℕ) : PowerSeries.constantCoeff (Zq b j E E') = 0 := by
  unfold Zq; split_ifs <;> simp [constantCoeff_Oe]

/-- First order: the coefficient series is `(1 - X) Y`. -/
lemma Gs_one_sol (a : ℕ → Polynomial (ZMod 7)) (L : ℕ) (b : ℕ → (ZMod 7))
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (hb : ∀ j, L < j → b j = 0) (j : ℕ) :
    Gs a j 1 = (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b j := by
  refine Lop_unique (fun j => Gs a j 1) (fun j => (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b j) ?_ ?_ ?_ j
  · intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
  · intro j
    rw [map_mul, Ysol, map_sum]; simp [constantCoeff_Yt]
  · intro j
    rw [Gs_one_eq a ha0 j, ha1]
    show (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * b j) * (PowerSeries.X : PowerSeries (ZMod 7)) = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (1 + (PowerSeries.X : PowerSeries (ZMod 7))) * ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b j)
      - (PowerSeries.expand 2 two_ne_zero) ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b (j + 1))
    rw [expand_one_sub_X]
    have h := Ysol_step L b hb j
    have hO := one_sub_X_sq_mul_Os
    linear_combination (-(1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2)) * h - (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * b j) * hO

/-- Second order: the coefficient series is `(1 - X) Z`. -/
lemma Gs_two_sol (a : ℕ → Polynomial (ZMod 7)) (L : ℕ) (b c : ℕ → (ZMod 7))
    (ha0 : ∀ j, (a j).coeff 0 = -1) (ha1 : ∀ j, (a j).coeff 1 = b j)
    (ha2 : ∀ j, (a j).coeff 2 = c j)
    (hb : ∀ j, L < j → b j = 0) (hc : ∀ j, L < j → c j = 0) (j : ℕ) :
    Gs a j 2 = (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Zsol L b c j := by
  refine Lop_unique (fun j => Gs a j 2) (fun j => (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Zsol L b c j) ?_ ?_ ?_ j
  · intro j
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, Gs, PowerSeries.coeff_mk, V_zero]; simp
  · intro j
    rw [map_mul, Zsol, map_add, map_sum, map_sum]
    simp [constantCoeff_Yt, constantCoeff_Zq]
  · intro j
    rw [Gs_two_eq a ha0 j, ha2, Gs_one_sol a L b ha0 ha1 hb j]
    show (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * c j) * (PowerSeries.X : PowerSeries (ZMod 7)) + (1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b j * ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Ysol L b j)
      = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (1 + (PowerSeries.X : PowerSeries (ZMod 7))) * ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Zsol L b c j) - (PowerSeries.expand 2 two_ne_zero) ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * Zsol L b c (j + 1))
    rw [expand_one_sub_X]
    have h := Zsol_step L b c hc j
    have hO := one_sub_X_sq_mul_Os
    have hP := one_sub_X_mul_Ps_sq
    linear_combination (-(1 - (PowerSeries.X : PowerSeries (ZMod 7)) ^ 2)) * h - (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (2 * c j) * hO
      - (Ysol L b j * Ysol L b j) * hP

/-- `eps m F` is the coefficient of `w^(m+1)` in `(1 - w) F`. -/
noncomputable def eps (m : ℕ) (F : PowerSeries (ZMod 7)) : (ZMod 7) := PowerSeries.coeff (m + 1) ((1 - (PowerSeries.X : PowerSeries (ZMod 7))) * F)

lemma eps_eq (m : ℕ) (F : PowerSeries (ZMod 7)) :
    eps m F = PowerSeries.coeff (m + 1) F - PowerSeries.coeff m F := by
  rw [eps, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]

lemma eps_add (m : ℕ) (F G : PowerSeries (ZMod 7)) : eps m (F + G) = eps m F + eps m G := by
  simp only [eps, mul_add, map_add]

lemma eps_sub (m : ℕ) (F G : PowerSeries (ZMod 7)) : eps m (F - G) = eps m F - eps m G := by
  simp only [eps, mul_sub, map_sub]

lemma eps_C_mul (m : ℕ) (r : (ZMod 7)) (F : PowerSeries (ZMod 7)) : eps m ((PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * F) = r * eps m F := by
  rw [eps, eps, mul_left_comm, PowerSeries.coeff_C_mul]

lemma eps_sum (m : ℕ) (s : Finset ℕ) (F : ℕ → PowerSeries (ZMod 7)) :
    eps m (∑ i ∈ s, F i) = ∑ i ∈ s, eps m (F i) := by
  simp only [eps, Finset.mul_sum, map_sum]

lemma eps_mul_Rs (m : ℕ) (F : PowerSeries (ZMod 7)) : eps m (F * Rs) = PowerSeries.coeff m F := by
  rw [eps, mul_comm F Rs, ← mul_assoc, one_sub_X_mul_Rs, PowerSeries.coeff_succ_X_mul]

/-- Valuation predicate: `N` has 2-adic valuation exactly `E`. -/
def Val (E N : ℕ) : Prop := 2 ^ E ∣ N ∧ ¬ 2 ^ (E + 1) ∣ N

/-- `F` is supported on indices of 2-adic valuation exactly `E`. -/
def Supp (E : ℕ) (F : PowerSeries (ZMod 7)) : Prop := ∀ N, PowerSeries.coeff N F ≠ 0 → Val E N

/-- `G` is supported on multiples of `2^k`. -/
def Mult (k : ℕ) (G : PowerSeries (ZMod 7)) : Prop := ∀ N, PowerSeries.coeff N G ≠ 0 → 2 ^ k ∣ N

lemma Supp_Oe (E : ℕ) : Supp E (Oe E) := by
  intro N hN
  rw [coeff_Oe] at hN
  by_contra h
  exact hN (if_neg h)

lemma Mult_Oe (E k : ℕ) (hk : k ≤ E) : Mult k (Oe E) := by
  intro N hN
  rw [coeff_Oe] at hN
  by_cases h : 2 ^ E ∣ N ∧ ¬ 2 ^ (E + 1) ∣ N
  · exact (pow_dvd_pow 2 hk).trans h.1
  · exact absurd (if_neg h) hN

lemma Mult_ExR (k : ℕ) : Mult k (ExR k) := by
  intro N hN
  rw [ExR, PowerSeries.coeff_expand] at hN
  by_contra h
  exact hN (if_neg h)

lemma Supp_mul (E : ℕ) (F G : PowerSeries (ZMod 7)) (hF : Supp E F) (hG : Mult (E + 1) G) :
    Supp E (F * G) := by
  intro N hN
  rw [PowerSeries.coeff_mul] at hN
  obtain ⟨p, hp, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
  have h1 : PowerSeries.coeff p.1 F ≠ 0 := left_ne_zero_of_mul hne
  have h2 : PowerSeries.coeff p.2 G ≠ 0 := right_ne_zero_of_mul hne
  have hv := hF _ h1
  have hm := hG _ h2
  have hsum : p.1 + p.2 = N := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [← hsum]
  refine ⟨dvd_add hv.1 ((pow_dvd_pow 2 (Nat.le_succ E)).trans hm), fun h => hv.2 ?_⟩
  rw [Nat.add_comm p.1 p.2] at h
  exact (Nat.dvd_add_right hm).mp h

lemma Supp_C_mul (E : ℕ) (r : (ZMod 7)) (F : PowerSeries (ZMod 7)) (hF : Supp E F) : Supp E ((PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) r * F) := by
  intro N hN
  rw [PowerSeries.coeff_C_mul] at hN
  exact hF N (right_ne_zero_of_mul hN)

/-- Admissible index: valuation divisible by 3 (for `N ≥ 1`). -/
def Adm (N : ℕ) : Prop := ∀ E, E % 3 ≠ 0 → ¬ Val E N

lemma eps_Supp_zero (m E : ℕ) (hE : E % 3 ≠ 0) (hm1 : Adm (m + 1)) (hm : Adm m)
    (F : PowerSeries (ZMod 7)) (hF : Supp E F) : eps m F = 0 := by
  rw [eps_eq]
  have a1 : PowerSeries.coeff (m + 1) F = 0 := by
    by_contra h; exact hm1 E hE (hF _ h)
  have a2 : PowerSeries.coeff m F = 0 := by
    by_contra h; exact hm E hE (hF _ h)
  rw [a1, a2, sub_zero]

lemma coeff_Supp_zero (m E : ℕ) (hE : E % 3 ≠ 0) (hm : Adm m)
    (F : PowerSeries (ZMod 7)) (hF : Supp E F) : PowerSeries.coeff m F = 0 := by
  by_contra h; exact hm E hE (hF _ h)

/-- Off-diagonal pairs vanish. -/
lemma eps_cross (m E E' : ℕ) (hlt : E < E') (hE : E % 3 ≠ 0) (hm1 : Adm (m + 1)) (hm : Adm m) :
    eps m (Oe E * Oe E' * Pi E) = 0 := by
  have hS : Supp E (Oe E * Oe E') := Supp_mul E _ _ (Supp_Oe E) (Mult_Oe E' (E + 1) (by omega))
  have hS2 : Supp E (Oe E * Oe E' * ExR (E + 1)) := Supp_mul E _ _ hS (Mult_ExR (E + 1))
  have hPi : Oe E * Oe E' * Pi E
      = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) ((2 : (ZMod 7)) ^ (E + 1) - 1) * (Oe E * Oe E') - (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * ((Oe E * Oe E') * Rs)
        + (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) ((2 : (ZMod 7)) ^ (E + 2)) * (Oe E * Oe E' * ExR (E + 1)) := by
    rw [Pi]; simp only [map_sub, map_pow, map_ofNat, map_one]; ring
  rw [hPi, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs,
    eps_Supp_zero m E hE hm1 hm _ hS, eps_Supp_zero m E hE hm1 hm _ hS2,
    coeff_Supp_zero m E hE hm _ hS]
  ring

lemma coeff_expand_Q2 (E N : ℕ) :
    PowerSeries.coeff N (PowerSeries.expand (2 ^ E) (pow2_ne E) Q2)
      = if 2 ^ (E + 1) ∣ N then ((N / 2 ^ (E + 1) : ℕ) : (ZMod 7)) else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases h : 2 ^ E ∣ N
  · obtain ⟨q, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (E + 1) ∣ 2 ^ E * q ↔ 2 ∣ q := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    rcases Nat.even_or_odd' q with ⟨x, rfl | rfl⟩
    · rw [if_pos (hiff.mpr (dvd_mul_right 2 x)), (Q2_coeff x).1,
        show 2 ^ E * (2 * x) = 2 ^ (E + 1) * x by ring, Nat.mul_div_cancel_left _ (by positivity)]
    · rw [(Q2_coeff x).2, if_neg (fun h => by have := hiff.mp h; omega)]
  · rw [if_neg h, if_neg (fun h' => h ((pow_dvd_pow 2 (Nat.le_succ E)).trans h'))]

lemma coeff_expand_T2 (E N : ℕ) :
    PowerSeries.coeff N (PowerSeries.expand (2 ^ E) (pow2_ne E) T2)
      = if 2 ^ (E + 1) ∣ N then ((N / 2 ^ (E + 1) : ℕ) : (ZMod 7)) * (((N / 2 ^ (E + 1) : ℕ) : (ZMod 7)) - 1) * 4
        else 0 := by
  rw [PowerSeries.coeff_expand]
  by_cases h : 2 ^ E ∣ N
  · obtain ⟨q, rfl⟩ := h
    rw [if_pos (dvd_mul_right _ _), Nat.mul_div_cancel_left _ (by positivity)]
    have hiff : 2 ^ (E + 1) ∣ 2 ^ E * q ↔ 2 ∣ q := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_iff_left (by positivity)
    rcases Nat.even_or_odd' q with ⟨x, rfl | rfl⟩
    · rw [if_pos (hiff.mpr (dvd_mul_right 2 x)), (T2_coeff x).1,
        show 2 ^ E * (2 * x) = 2 ^ (E + 1) * x by ring, Nat.mul_div_cancel_left _ (by positivity)]
    · rw [(T2_coeff x).2, if_neg (fun h => by have := hiff.mp h; omega)]
  · rw [if_neg h, if_neg (fun h' => h ((pow_dvd_pow 2 (Nat.le_succ E)).trans h'))]

lemma Pi_diag (E : ℕ) : Oe E * Oe E * Pi E
    = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) ((2 : (ZMod 7)) ^ (E + 1) - 1) * PowerSeries.expand (2 ^ E) (pow2_ne E) Q2
      - (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) 2 * (PowerSeries.expand (2 ^ E) (pow2_ne E) Q2 * Rs)
      + (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) ((2 : (ZMod 7)) ^ (E + 2)) * PowerSeries.expand (2 ^ E) (pow2_ne E) T2 := by
  rw [← Oe_sq, ← ExR_Oe_sq, Pi]; simp only [map_sub, map_pow, map_ofNat, map_one]; ring

/-- Diagonal term, index `n = 2^(E+1) x` (so `m + 1 = n`). -/
lemma eps_diag_even (E x : ℕ) (hx : 1 ≤ x) :
    eps (2 ^ (E + 1) * x - 1) (Oe E * Oe E * Pi E)
      = (x : (ZMod 7)) * ((2 : (ZMod 7)) ^ (E + 1) * x - 1) := by
  have hpos : 1 ≤ 2 ^ (E + 1) * x := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hm : 2 ^ (E + 1) * x - 1 + 1 = 2 ^ (E + 1) * x := by omega
  have hnd : ¬ 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x - 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ (E + 1) * x - 1 := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h
    have h3 : 2 ∣ 2 ^ (E + 1) * x := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans (dvd_mul_right _ _)
    omega
  have hd : 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x := dvd_mul_right _ _
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq, hm,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2]
  simp only [if_pos hd, if_neg hnd, Nat.mul_div_cancel_left x (Nat.pos_of_ne_zero (pow2_ne (E + 1)))]
  linear_combination ((2 : (ZMod 7)) ^ (E + 1) * (x : (ZMod 7)) * ((x : (ZMod 7)) - 1)) * seven_eq_zero

/-- Diagonal term, index `n = 2^(E+1) x + 1` (so `m = n - 1 = 2^(E+1) x`). -/
lemma eps_diag_odd (E x : ℕ) (hx : 1 ≤ x) :
    eps (2 ^ (E + 1) * x) (Oe E * Oe E * Pi E)
      = -((x : (ZMod 7)) * ((2 : (ZMod 7)) ^ (E + 1) * x + 1)) := by
  have hnd : ¬ 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x + 1 := by
    intro h
    have h2 : 2 ∣ 2 ^ (E + 1) * x + 1 := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h
    have h3 : 2 ∣ 2 ^ (E + 1) * x := (dvd_pow_self 2 (Nat.succ_ne_zero E)).trans (dvd_mul_right _ _)
    omega
  have hd : 2 ^ (E + 1) ∣ 2 ^ (E + 1) * x := dvd_mul_right _ _
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2]
  simp only [if_pos hd, if_neg hnd, Nat.mul_div_cancel_left x (Nat.pos_of_ne_zero (pow2_ne (E + 1)))]
  linear_combination (-(2 : (ZMod 7)) ^ (E + 1) * (x : (ZMod 7)) * ((x : (ZMod 7)) - 1)) * seven_eq_zero

/-- Diagonal term vanishes if neither `n` nor `n - 1` is a multiple of `2^(E+1)`. -/
lemma eps_diag_zero (E m : ℕ) (h1 : ¬ 2 ^ (E + 1) ∣ m + 1) (h0 : ¬ 2 ^ (E + 1) ∣ m) :
    eps m (Oe E * Oe E * Pi E) = 0 := by
  rw [Pi_diag, eps_add, eps_sub, eps_C_mul, eps_C_mul, eps_C_mul, eps_mul_Rs, eps_eq, eps_eq,
    coeff_expand_Q2, coeff_expand_Q2, coeff_expand_T2, coeff_expand_T2,
    if_neg h1, if_neg h0, if_neg h1, if_neg h0]
  ring

/-- The `w^(m+1)` coefficient of the second order series at an admissible index. -/
lemma eps_Zsol (L : ℕ) (b c : ℕ → (ZMod 7)) (hb0 : ∀ E, E % 3 = 0 → b E = 0)
    (hc0 : ∀ E, E % 3 = 0 → c E = 0) (m : ℕ) (hm1 : Adm (m + 1)) (hm : Adm m) :
    eps m (Zsol L b c 0)
      = ∑ E ∈ Finset.range (L + 1), b E * b E * 4 ^ (E + E + 1) * eps m (Oe E * Oe E * Pi E) := by
  unfold Zsol
  rw [eps_add, eps_sum, eps_sum]
  have hY : ∀ E ∈ Finset.range (L + 1), eps m (Yt c 0 E) = 0 := by
    intro E _
    unfold Yt
    rw [if_pos (Nat.zero_le E), Nat.sub_zero, eps_C_mul]
    by_cases hE : E % 3 = 0
    · rw [hc0 E hE]; ring
    · rw [eps_Supp_zero m E hE hm1 hm _ (Supp_Oe E), mul_zero]
  rw [Finset.sum_eq_zero hY, zero_add]
  apply Finset.sum_congr rfl
  intro E hEr
  rw [eps_sum]
  have hterm : ∀ E', eps m (Zq b 0 E E')
      = b E * b E' * 4 ^ (E + E' + 1) * eps m (Oe E * Oe E' * Pi (min E E')) := by
    intro E'
    unfold Zq
    simp only [Nat.zero_le, and_self, ↓reduceIte, Nat.sub_zero, Nat.mul_zero]
    rw [show (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * b E' * 4 ^ (E + E' + 1)) * Oe E * Oe E' * Pi (min E E')
        = (PowerSeries.C : ZMod 7 →+* PowerSeries (ZMod 7)) (b E * b E' * 4 ^ (E + E' + 1)) * (Oe E * Oe E' * Pi (min E E')) by ring, eps_C_mul]
  simp only [hterm]
  rw [Finset.sum_eq_single E]
  · rw [min_self]
  · intro E' _ hne
    by_cases hb : E % 3 = 0
    · rw [hb0 E hb]; ring
    by_cases hb' : E' % 3 = 0
    · rw [hb0 E' hb']; ring
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · rw [min_eq_right hlt.le, mul_comm (Oe E) (Oe E'), eps_cross m E' E hlt hb' hm1 hm]; ring
    · rw [min_eq_left hgt.le, eps_cross m E E' hgt hb hm1 hm]; ring
  · intro h; exact absurd hEr h

/-- The curve modulo `X^3`: `-(1+X)^((2^E - 1) mod 7)`. -/
noncomputable def Acurve (E : ℕ) : Polynomial (ZMod 7) :=
  if E % 3 = 0 then -1 else if E % 3 = 1 then -1 - X else -1 - C 3 * X - C 3 * X ^ 2 - X ^ 3

def bA (E : ℕ) : (ZMod 7) := if E % 3 = 0 then 0 else if E % 3 = 1 then -1 else -3
def cA (E : ℕ) : (ZMod 7) := if E % 3 = 2 then -3 else 0

noncomputable def AL (L E : ℕ) : Polynomial (ZMod 7) := if E ≤ L then Acurve E else -1
def bL (L E : ℕ) : (ZMod 7) := if E ≤ L then bA E else 0
def cL (L E : ℕ) : (ZMod 7) := if E ≤ L then cA E else 0

lemma mod3_cases (E : ℕ) : E % 3 = 0 ∨ E % 3 = 1 ∨ E % 3 = 2 := by omega

lemma Acurve_coeff (E : ℕ) : (Acurve E).coeff 0 = -1 ∧ (Acurve E).coeff 1 = bA E
    ∧ (Acurve E).coeff 2 = cA E := by
  rcases mod3_cases E with h | h | h <;>
    simp [Acurve, bA, cA, h, Polynomial.coeff_X, Polynomial.coeff_one, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]

lemma AL_coeff (L E : ℕ) : (AL L E).coeff 0 = -1 ∧ (AL L E).coeff 1 = bL L E
    ∧ (AL L E).coeff 2 = cL L E := by
  unfold AL bL cL
  split_ifs with h
  · exact Acurve_coeff E
  · simp [Polynomial.coeff_one]

-- The quotient ring F_7[X]/(X^3).

abbrev BB := Polynomial (ZMod 7) ⧸ Ideal.span {(X : Polynomial (ZMod 7)) ^ 3}

noncomputable def mkB : Polynomial (ZMod 7) →+* BB := Ideal.Quotient.mk _

noncomputable def uB : BB := mkB (1 + X)

instance fact_prime_seven : Fact (Nat.Prime 7) := ⟨by norm_num⟩

lemma uB_pow7 : uB ^ 7 = 1 := by
  have h : (1 + X : Polynomial (ZMod 7)) ^ 7 = 1 + X ^ 7 := by
    rw [add_pow_char]; simp
  rw [uB, ← map_pow, h, map_add, map_one]
  have : mkB (X ^ 7) = 0 := by
    rw [mkB, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨X ^ 4, by ring⟩
  rw [this, add_zero]

lemma uB_pow_mod (k : ℕ) : uB ^ k = uB ^ (k % 7) := by
  conv_lhs => rw [← Nat.div_add_mod k 7, pow_add, pow_mul, uB_pow7, one_pow, one_mul]

lemma u12 : uB ^ 12 = uB ^ 5 := by rw [uB_pow_mod 12]
lemma u10 : uB ^ 10 = uB ^ 3 := by rw [uB_pow_mod 10]

lemma gamma_pow (j : ℕ) : (uB ^ 6) ^ (2 ^ j)
    = if j % 3 = 0 then uB ^ 6 else if j % 3 = 1 then uB ^ 5 else uB ^ 3 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show (2 : ℕ) ^ (j + 1) = 2 ^ j * 2 from pow_succ 2 j, pow_mul, ih]
    rcases mod3_cases j with h | h | h
    · rw [if_pos h, if_neg (show ¬ (j + 1) % 3 = 0 by omega), if_pos (show (j + 1) % 3 = 1 by omega),
        ← pow_mul]
      exact u12
    · rw [if_neg (show ¬ j % 3 = 0 by omega), if_pos h, if_neg (show ¬ (j + 1) % 3 = 0 by omega),
        if_neg (show ¬ (j + 1) % 3 = 1 by omega), ← pow_mul]
      exact u10
    · rw [if_neg (show ¬ j % 3 = 0 by omega), if_neg (show ¬ j % 3 = 1 by omega),
        if_pos (show (j + 1) % 3 = 0 by omega), ← pow_mul]

lemma gamma_curve (j : ℕ) : (uB ^ 6) ^ (2 ^ j) * mkB (Acurve j) = -(uB ^ 6) := by
  rw [gamma_pow, Acurve]
  rcases mod3_cases j with h | h | h
  · rw [if_pos h, if_pos h, map_neg, map_one]; ring
  · rw [if_neg (show ¬ j % 3 = 0 by omega), if_pos h, if_neg (show ¬ j % 3 = 0 by omega), if_pos h]
    have : mkB (-1 - X) = -uB := by rw [uB, ← map_neg]; congr 1; ring
    rw [this]; ring
  · rw [if_neg (show ¬ j % 3 = 0 by omega), if_neg (show ¬ j % 3 = 1 by omega),
      if_neg (show ¬ j % 3 = 0 by omega), if_neg (show ¬ j % 3 = 1 by omega)]
    have : mkB (-1 - C 3 * X - C 3 * X ^ 2 - X ^ 3) = -uB ^ 3 := by
      rw [uB, ← map_pow, ← map_neg]; congr 1
      rw [show (C 3 : Polynomial (ZMod 7)) = 3 from map_ofNat C 3]; ring
    rw [this]; ring

lemma two_mul_four_B : (2 : BB) * 4 = 1 := by
  have h := congrArg (fun r : (ZMod 7) => mkB (C r)) two_mul_four
  simp only [map_mul, map_one] at h
  rwa [show mkB (C (2 : (ZMod 7))) = 2 by rw [map_ofNat C 2, map_ofNat],
    show mkB (C (4 : (ZMod 7))) = 4 by rw [map_ofNat C 4, map_ofNat]] at h

/-- If 7 divides the content, the `X^2`-coefficient along the curve vanishes. -/
lemma coeff2_zero (n : ℕ) (h7 : (7 : ℤ) ∣ (P n).content) :
    (V (Polynomial (ZMod 7)) 4 n Acurve).coeff 2 = 0 := by
  have hmap : Polynomial.map (algebraMap ℤ (ZMod 7)) (P n) = 0 := by
    ext k
    rw [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast h7.trans (Polynomial.content_dvd_coeff k)
  have haev : ∀ t : BB, aeval t (P n) = 0 := by
    intro t
    rw [← Polynomial.aeval_map_algebraMap (ZMod 7), hmap, map_zero]
  have hd := V_diag (4 : BB) two_mul_four_B n (-(uB ^ 6))
  have hd' : (2 : BB) ^ (2 * n - 1) * V BB 4 n (fun _ => -(uB ^ 6)) = 0 := by
    rw [← hd]; exact haev _
  have h2u : IsUnit ((2 : BB) ^ (2 * n - 1)) := (IsUnit.of_mul_eq_one 4 two_mul_four_B).pow _
  have hc : V BB 4 n (fun _ => -(uB ^ 6)) = 0 := h2u.mul_right_eq_zero.mp hd'
  have hs := V_sym (4 : BB) n (uB ^ 6) (fun j => mkB (Acurve j))
  have hf : (fun j => (uB ^ 6) ^ (2 ^ j) * mkB (Acurve j)) = (fun _ => -(uB ^ 6)) := by
    funext j; exact gamma_curve j
  rw [hf, hc] at hs
  have hgu : IsUnit ((uB ^ 6) ^ n) := by
    apply IsUnit.pow
    exact IsUnit.of_mul_eq_one uB (by rw [← pow_succ, uB_pow7])
  have hV : V BB 4 n (fun j => mkB (Acurve j)) = 0 := (hgu.mul_right_eq_zero.mp hs.symm)
  have hm := V_map mkB (4 : Polynomial (ZMod 7)) n Acurve
  rw [map_ofNat] at hm
  rw [← hm, mkB, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hV
  obtain ⟨q, hq⟩ := hV
  rw [hq, Polynomial.coeff_X_pow_mul', if_neg (by norm_num)]

lemma lt_two_pow' (K : ℕ) : K < 2 ^ K := by
  induction K with
  | zero => norm_num
  | succ K ih => rw [pow_succ]; omega

/-- The `X^2`-coefficient along the curve is the explicit second order coefficient. -/
lemma coeff2_eq (m : ℕ) :
    (V (Polynomial (ZMod 7)) 4 (m + 1) Acurve).coeff 2 = eps m (Zsol (m + 1) (bL (m + 1)) (cL (m + 1)) 0) := by
  have hloc : V (Polynomial (ZMod 7)) 4 (m + 1) Acurve = V (Polynomial (ZMod 7)) 4 (m + 1) (AL (m + 1)) := by
    apply V_local
    intro j hj
    have : j ≤ m + 1 := by have := lt_two_pow' j; omega
    rw [AL, if_pos this]
  have hG := Gs_two_sol (AL (m + 1)) (m + 1) (bL (m + 1)) (cL (m + 1))
    (fun j => (AL_coeff (m + 1) j).1) (fun j => (AL_coeff (m + 1) j).2.1)
    (fun j => (AL_coeff (m + 1) j).2.2)
    (fun j hj => by rw [bL, if_neg (by omega)]) (fun j hj => by rw [cL, if_neg (by omega)]) 0
  have hc := congrArg (PowerSeries.coeff (m + 1)) hG
  rw [Gs, PowerSeries.coeff_mk] at hc
  simp only [Nat.add_zero] at hc
  rw [hloc, hc, eps]

lemma four_pow_eq (E : ℕ) : (4 : (ZMod 7)) ^ (E + E + 1) = 2 ^ (E + 2) := by
  rw [show (4 : (ZMod 7)) = 2 ^ 2 by norm_num, ← pow_mul,
    show 2 * (E + E + 1) = 3 * E + (E + 2) by ring, pow_add, pow_mul,
    show (2 : (ZMod 7)) ^ 3 = 1 by decide, one_pow, one_mul]

lemma sum_bA_sq (k : ℕ) : ∑ E ∈ Finset.range (3 * k), bA E * bA E = 3 * (k : (ZMod 7)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 3 * (k + 1) = 3 * k + 1 + 1 + 1 by ring, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    simp only [bA, show (3 * k) % 3 = 0 by omega, show (3 * k + 1) % 3 = 1 by omega,
      show (3 * k + 1 + 1) % 3 = 2 by omega, ↓reduceIte]
    push_cast
    linear_combination seven_eq_zero

lemma Val_iff (E N : ℕ) (hN : N ≠ 0) : Val E N ↔ padicValNat 2 N = E := by
  unfold Val
  rw [padicValNat_dvd_iff_le hN, padicValNat_dvd_iff_le hN]
  omega

lemma Adm_of (N : ℕ) (hN : N ≠ 0) (h : padicValNat 2 N % 3 = 0) : Adm N := by
  intro E hE hv
  rw [Val_iff E N hN] at hv
  omega

lemma sum_filter_lt (K n : ℕ) (hK : K ≤ n + 1) (f : ℕ → (ZMod 7)) :
    ∑ E ∈ Finset.range (n + 1 + 1), (if E < K then f E else 0) = ∑ E ∈ Finset.range K, f E := by
  rw [← Finset.sum_filter]
  congr 1
  ext E
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Evaluation of the second order coefficient. `σ = 1` for even, `σ = -1` for odd `n`. -/
lemma eps_value (n K : ℕ) (hn : 2 ≤ n) (σ : (ZMod 7))
    (hK : 3 ∣ K) (hKn : K ≤ n)
    (hm1 : Adm n) (hm : Adm (n - 1))
    (hdiag : ∀ E, E % 3 ≠ 0 → E ≤ n →
      bA E * bA E * 4 ^ (E + E + 1) * eps (n - 1) (Oe E * Oe E * Pi E)
        = if E < K then σ * 2 * (bA E * bA E) * ((n : (ZMod 7)) * ((n : (ZMod 7)) - 1)) else 0) :
    eps (n - 1) (Zsol n (bL n) (cL n) 0) = σ * 2 * (3 * ((K / 3 : ℕ) : (ZMod 7))) * ((n : (ZMod 7)) * ((n : (ZMod 7)) - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hm hdiag ⊢
  rw [eps_Zsol (m + 1) (bL (m + 1)) (cL (m + 1))
    (fun E hE => by unfold bL bA; split_ifs <;> simp_all)
    (fun E hE => by unfold cL cA; split_ifs <;> simp_all <;> omega) m hm1 hm]
  have hterm : ∀ E ∈ Finset.range (m + 1 + 1),
      bL (m + 1) E * bL (m + 1) E * 4 ^ (E + E + 1) * eps m (Oe E * Oe E * Pi E)
        = if E < K then σ * 2 * (bA E * bA E) * (((m + 1 : ℕ) : (ZMod 7)) * (((m + 1 : ℕ) : (ZMod 7)) - 1)) else 0 := by
    intro E hE
    have hEle : E ≤ m + 1 := by simp at hE; omega
    rw [bL, if_pos hEle]
    by_cases h0 : E % 3 = 0
    · have : bA E = 0 := by simp [bA, h0]
      rw [this]; split_ifs <;> ring
    · exact hdiag E h0 hEle
  rw [Finset.sum_congr rfl hterm, sum_filter_lt K m hKn]
  obtain ⟨k, rfl⟩ := hK
  rw [← Finset.sum_mul, ← Finset.mul_sum, sum_bA_sq, Nat.mul_div_cancel_left k (by norm_num)]

/-- Theorem B, even index `n = 2m`. -/
lemma satzB_even (m : ℕ) (hm : 1 ≤ m) (h3 : 3 ∣ padicValNat 2 m + 1)
    (h7 : ¬ 7 ∣ padicValNat 2 m + 1) (h70 : (2 * m) % 7 ≠ 0) (h71 : (2 * m) % 7 ≠ 1) :
    ¬ (7 : ℤ) ∣ (P (2 * m)).content := by
  intro hc
  set n := 2 * m with hn
  set K := padicValNat 2 m + 1 with hKdef
  have hn0 : n ≠ 0 := by omega
  have hvn : padicValNat 2 n = K := by
    rw [hn, padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]; omega
  have hodd : ¬ 2 ∣ n - 1 := by omega
  have hv1 : padicValNat 2 (n - 1) = 0 := padicValNat.eq_zero_of_not_dvd hodd
  have hK2 : 2 ^ K ∣ n := by rw [← hvn]; exact pow_padicValNat_dvd
  have hKn : K ≤ n := by have := Nat.le_of_dvd (by omega) hK2; have := lt_two_pow' K; omega
  have hz := coeff2_zero n hc
  obtain ⟨m', hm'⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [hm', coeff2_eq m', ← hm', show m' = n - 1 by omega] at hz
  have hval := eps_value n K (by omega) 1 h3 hKn
    (Adm_of n hn0 (by rw [hvn]; omega)) (Adm_of (n - 1) (by omega) (by rw [hv1]))
    (by
      intro E hE hEn
      split_ifs with hlt
      · have hd : 2 ^ (E + 1) ∣ n := by
          rw [padicValNat_dvd_iff_le hn0, hvn]; omega
        obtain ⟨x, hx⟩ := hd
        have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; omega)
        rw [hx, eps_diag_even E x hx1, four_pow_eq]
        push_cast
        ring
      · have hEK : K < E := by
          rcases Nat.lt_or_ge K E with h | h
          · exact h
          · have : E ≠ K := by intro he; rw [he] at hE; omega
            omega
        have h1 : ¬ 2 ^ (E + 1) ∣ n - 1 + 1 := by
          rw [show n - 1 + 1 = n by omega, padicValNat_dvd_iff_le hn0, hvn]; omega
        have h0 : ¬ 2 ^ (E + 1) ∣ n - 1 := by
          intro h; exact hodd ((dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h)
        rw [eps_diag_zero E (n - 1) h1 h0, mul_zero])
  rw [hval] at hz
  obtain ⟨k, hk⟩ := h3
  have hk7 : ((K / 3 : ℕ) : (ZMod 7)) ≠ 0 := by
    rw [hk, Nat.mul_div_cancel_left k (by norm_num), Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact h7 (by rw [hk]; exact Dvd.dvd.mul_left h 3)
  have hn7 : (n : (ZMod 7)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; omega
  have hn71 : (n : (ZMod 7)) - 1 ≠ 0 := by
    rw [Ne, sub_eq_zero, show (1 : (ZMod 7)) = ((1 : ℕ) : (ZMod 7)) by norm_num, ZMod.natCast_eq_natCast_iff']
    omega
  have : (1 : (ZMod 7)) * 2 * (3 * ((K / 3 : ℕ) : (ZMod 7))) * ((n : (ZMod 7)) * ((n : (ZMod 7)) - 1)) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (by decide) hk7)) (mul_ne_zero hn7 hn71)
  exact this hz

/-- Theorem B, odd index `n = 2m + 1`. -/
lemma satzB_odd (m : ℕ) (hm : 1 ≤ m) (h3 : 3 ∣ padicValNat 2 m + 1)
    (h7 : ¬ 7 ∣ padicValNat 2 m + 1) (h70 : (2 * m + 1) % 7 ≠ 0) (h71 : (2 * m + 1) % 7 ≠ 1) :
    ¬ (7 : ℤ) ∣ (P (2 * m + 1)).content := by
  intro hc
  set n := 2 * m + 1 with hn
  set K := padicValNat 2 m + 1 with hKdef
  have hn0 : n ≠ 0 := by omega
  have hvn1 : padicValNat 2 (n - 1) = K := by
    rw [show n - 1 = 2 * m by omega, padicValNat.mul (by norm_num) (by omega),
      padicValNat.self (by norm_num)]; omega
  have hodd : ¬ 2 ∣ n := by omega
  have hv : padicValNat 2 n = 0 := padicValNat.eq_zero_of_not_dvd hodd
  have hK2 : 2 ^ K ∣ n - 1 := by rw [← hvn1]; exact pow_padicValNat_dvd
  have hKn : K ≤ n := by
    have := Nat.le_of_dvd (by omega) hK2; have := lt_two_pow' K; omega
  have hz := coeff2_zero n hc
  obtain ⟨m', hm'⟩ : ∃ m', n = m' + 1 := ⟨n - 1, by omega⟩
  rw [hm', coeff2_eq m', ← hm', show m' = n - 1 by omega] at hz
  have hval := eps_value n K (by omega) (-1) h3 hKn
    (Adm_of n hn0 (by rw [hv])) (Adm_of (n - 1) (by omega) (by rw [hvn1]; omega))
    (by
      intro E hE hEn
      split_ifs with hlt
      · have hd : 2 ^ (E + 1) ∣ n - 1 := by
          rw [padicValNat_dvd_iff_le (by omega), hvn1]; omega
        obtain ⟨x, hx⟩ := hd
        have hx1 : 1 ≤ x := Nat.pos_of_ne_zero (by rintro rfl; simp at hx; omega)
        have hnx : n = 2 ^ (E + 1) * x + 1 := by omega
        rw [hx, eps_diag_odd E x hx1, four_pow_eq, hnx]
        push_cast
        ring
      · have hEK : K < E := by
          rcases Nat.lt_or_ge K E with h | h
          · exact h
          · have : E ≠ K := by intro he; rw [he] at hE; omega
            omega
        have h1 : ¬ 2 ^ (E + 1) ∣ n - 1 + 1 := by
          rw [show n - 1 + 1 = n by omega]
          intro h; exact hodd ((dvd_pow_self 2 (Nat.succ_ne_zero E)).trans h)
        have h0 : ¬ 2 ^ (E + 1) ∣ n - 1 := by
          rw [padicValNat_dvd_iff_le (by omega), hvn1]; omega
        rw [eps_diag_zero E (n - 1) h1 h0, mul_zero])
  rw [hval] at hz
  obtain ⟨k, hk⟩ := h3
  have hk7 : ((K / 3 : ℕ) : (ZMod 7)) ≠ 0 := by
    rw [hk, Nat.mul_div_cancel_left k (by norm_num), Ne, ZMod.natCast_eq_zero_iff]
    intro h; exact h7 (by rw [hk]; exact Dvd.dvd.mul_left h 3)
  have hn7 : (n : (ZMod 7)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]; omega
  have hn71 : (n : (ZMod 7)) - 1 ≠ 0 := by
    rw [Ne, sub_eq_zero, show (1 : (ZMod 7)) = ((1 : ℕ) : (ZMod 7)) by norm_num, ZMod.natCast_eq_natCast_iff']
    omega
  have : (-1 : (ZMod 7)) * 2 * (3 * ((K / 3 : ℕ) : (ZMod 7))) * ((n : (ZMod 7)) * ((n : (ZMod 7)) - 1)) ≠ 0 := by
    apply mul_ne_zero (mul_ne_zero (by decide) (mul_ne_zero (by decide) hk7)) (mul_ne_zero hn7 hn71)
  exact this hz

end OMA.ZB

theorem OMA.solution : OMA.R_oeis_a347928_R1_H4_R1.H1 := by
  intro m hm h3 h7 h70 h71
  exact OMA.ZB.satzB_odd m hm h3 h7 h70 h71
