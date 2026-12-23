import OMAReductions.R_Erdos396_erdos_396_R6_H2_R3_H1_R1

/-! Positive lower density of smooth values of a shifted linear form via Mertens' first theorem. -/

-- Step Erdos396.erdos_396.R6.H2.R3.H1.R1.H1: hypothesis H1 of reduction Erdos396.erdos_396.R6.H2.R3.H1.R1
-- Credit: @ordinarybob

open Finset Nat Real Filter
open scoped Classical BigOperators

namespace Erdos396SmoothAP

private lemma pow_succ_le_three_mul (n : ℕ) (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) ^ n ≤ 3 * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h1 : (1 + 1 / (n : ℝ)) ^ n ≤ Real.exp 1 := by
    calc (1 + 1 / (n : ℝ)) ^ n
        ≤ (Real.exp (1 / (n : ℝ))) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) n
      _ = Real.exp ((n : ℝ) * (1 / (n : ℝ))) := (Real.exp_nat_mul _ n).symm
      _ = Real.exp 1 := by rw [mul_one_div_cancel hn0.ne']
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hdiv : ((n + 1 : ℕ) : ℝ) / (n : ℝ) = 1 + 1 / (n : ℝ) := by
    push_cast
    field_simp [hn0.ne']
  have hpow : (((n + 1 : ℕ) : ℝ) / (n : ℝ)) ^ n ≤ 3 := by
    rw [hdiv]
    exact h1.trans he3
  rw [div_pow, div_le_iff₀ (pow_pos hn0 n)] at hpow
  linarith

private lemma factorial_ge_div_three_pow (n : ℕ) :
    (n : ℝ) ^ n ≤ 3 ^ n * (n.factorial : ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; norm_num
    have hn1 : 1 ≤ n := by omega
    have hstep := pow_succ_le_three_mul n hn1
    have hnn : (0 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by positivity
    calc ((n + 1 : ℕ) : ℝ) ^ (n + 1)
        = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) ^ n := by rw [pow_succ, mul_comm]
      _ ≤ ((n + 1 : ℕ) : ℝ) * (3 * (n : ℝ) ^ n) := mul_le_mul_of_nonneg_left hstep hnn
      _ ≤ ((n + 1 : ℕ) : ℝ) * (3 * (3 ^ n * (n.factorial : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) hnn
      _ = 3 ^ (n + 1) * (((n + 1).factorial : ℕ) : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
          ring

private lemma factorial_le_pow (n : ℕ) : n.factorial ≤ n ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
      _ ≤ (n + 1) * n ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ (n + 1) * (n + 1) ^ n :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ n) n)
      _ = (n + 1) ^ (n + 1) := by rw [pow_succ, mul_comm]

private lemma primeFactors_factorial_eq_primesLE (n : ℕ) :
    n.factorial.primeFactors = Nat.primesLE n := by
  ext p
  simp only [Nat.mem_primeFactors, Nat.mem_primesLE, ne_eq, Nat.factorial_ne_zero,
    not_false_eq_true, and_true]
  constructor
  · rintro ⟨hp, hd⟩
    exact ⟨(hp.dvd_factorial.mp hd), hp⟩
  · rintro ⟨hle, hp⟩
    exact ⟨hp, hp.dvd_factorial.mpr hle⟩

private lemma log_factorial_eq_sum (n : ℕ) :
    Real.log (n.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
  have hprod : (n.factorial : ℕ) =
      ∏ p ∈ n.factorial.primeFactors, p ^ (n.factorial.factorization p) :=
    (Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)).symm
  have hcast : (n.factorial : ℝ) =
      ∏ p ∈ Nat.primesLE n, ((p : ℝ) ^ (n.factorial.factorization p)) := by
    rw [← primeFactors_factorial_eq_primesLE n]
    exact_mod_cast hprod
  rw [hcast, Real.log_prod]
  · refine Finset.sum_congr rfl (fun p hp => ?_)
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    rw [Real.log_pow, Nat.factorization_def _ hpr]
  · intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hpr.ne_zero)

private lemma log_div_mul_sub_one_le (m : ℕ) (hm : 2 ≤ m) :
    Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤
      8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
  have hm_sub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hlog : Real.log (m : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by
    have hsq : Real.log (Real.sqrt (m : ℝ)) = Real.log (m : ℝ) / 2 := Real.log_sqrt hm_pos.le
    have hle : Real.log (Real.sqrt (m : ℝ)) ≤ Real.sqrt (m : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hm_pos)
    linarith
  have hm_half : (m : ℝ) / 2 ≤ (m : ℝ) - 1 := by
    have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hsqrt_m : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsqrt_m1 : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hm1_pos
  have hsqrt_le : Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) :=
    Real.sqrt_le_sqrt (by rw [hm_sub]; linarith)
  have hdiff_sq :
      (Real.sqrt (m : ℝ) - Real.sqrt ((m - 1 : ℕ) : ℝ)) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) = 1 := by
    have h1 : Real.sqrt (m : ℝ) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have h2 : Real.sqrt ((m - 1 : ℕ) : ℝ) ^ 2 = (m : ℝ) - 1 := by
      rw [Real.sq_sqrt hm1_pos.le, hm_sub]
    nlinarith
  have hdenom_pos : 0 < Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
      (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) := by positivity
  have hdenom_le :
      Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
        (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ)) ≤ 2 * (m : ℝ) * Real.sqrt (m : ℝ) := by
    have h1 : Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) ≤ Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) :=
      mul_le_mul_of_nonneg_right hsqrt_le hsqrt_m.le
    have h2 : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    have h3 : Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (m : ℝ) := by linarith
    nlinarith
  have htele :
      1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ)) ≤
        1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) := by
    have heq : 1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ) =
        1 / (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ) *
          (Real.sqrt (m : ℝ) + Real.sqrt ((m - 1 : ℕ) : ℝ))) := by
      rw [div_sub_div 1 1 hsqrt_m1.ne' hsqrt_m.ne']
      simp only [one_mul, mul_one]
      rw [div_eq_div_iff (mul_ne_zero hsqrt_m1.ne' hsqrt_m.ne') hdenom_pos.ne']
      linear_combination (Real.sqrt ((m - 1 : ℕ) : ℝ) * Real.sqrt (m : ℝ)) * hdiff_sq
    rw [heq]
    exact one_div_le_one_div_of_le hdenom_pos hdenom_le
  have hstep1 : Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) ≤ 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
    have hm1' : 0 < (m : ℝ) - 1 := by linarith
    calc Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
        ≤ (2 * Real.sqrt (m : ℝ)) / ((m : ℝ) * ((m : ℝ) / 2)) := by
          apply div_le_div₀ (by positivity) hlog (by positivity)
          exact mul_le_mul_of_nonneg_left hm_half hm_pos.le
      _ = 4 * Real.sqrt (m : ℝ) / ((m : ℝ) * (m : ℝ)) := by ring
      _ = 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := by
          have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
          rw [div_eq_div_iff (mul_ne_zero hm_pos.ne' hm_pos.ne') (mul_ne_zero hm_pos.ne' hsqrt_m.ne')]
          nlinarith
  calc Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1))
      ≤ 4 / ((m : ℝ) * Real.sqrt (m : ℝ)) := hstep1
    _ = 8 * (1 / (2 * (m : ℝ) * Real.sqrt (m : ℝ))) := by ring
    _ ≤ 8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        mul_le_mul_of_nonneg_left htele (by norm_num)

private lemma sum_log_div_sq_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 8 := by
  have hsub : Nat.primesLE n ⊆ Finset.Icc 2 n := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, hle⟩
  have hnonneg : ∀ m ∈ Finset.Icc 2 n, 0 ≤ Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) := by
    intro m hm
    have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
    have h1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have h2 : (0 : ℝ) < (m : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
      linarith
    exact div_nonneg (Real.log_nonneg h1) (mul_nonneg (by linarith) h2.le)
  have htele_sum : ∀ k : ℕ,
      ∑ m ∈ Finset.Icc 2 k, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      by_cases hk : k = 0
      · subst hk; simp
      by_cases hk1 : k = 1
      · subst hk1
        have hIcc : Finset.Icc 2 2 = {2} := rfl
        rw [hIcc, Finset.sum_singleton]
        simp only [Nat.reduceSub, Nat.cast_one, Real.sqrt_one, div_one, sub_le_self_iff]
        positivity
      have hk2 : 2 ≤ k := by omega
      have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
      -- Direct telescoping identity by induction
      have htele_eq : ∀ j : ℕ, 1 ≤ j →
          ∑ m ∈ Finset.Icc 2 j, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) =
            1 - 1 / Real.sqrt (j : ℝ) := by
        intro j hj
        induction j with
        | zero => omega
        | succ j ihj =>
          by_cases hj0 : j = 0
          · subst hj0; simp
          have hj1 : 1 ≤ j := by omega
          have hsp : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsp, Finset.sum_insert (by simp), ihj hj1]
          have hsubj : j + 1 - 1 = j := by omega
          rw [hsubj]
          ring
      rw [htele_eq (k + 1) (by omega)]
      have hpos : 0 ≤ 1 / Real.sqrt ((k + 1 : ℕ) : ℝ) := by positivity
      linarith
  calc ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))
      ≤ ∑ m ∈ Finset.Icc 2 n, Real.log (m : ℝ) / ((m : ℝ) * ((m : ℝ) - 1)) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m hm _ => hnonneg m hm)
    _ ≤ ∑ m ∈ Finset.Icc 2 n, 8 * (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        Finset.sum_le_sum (fun m hm => log_div_mul_sub_one_le m (Finset.mem_Icc.mp hm).1)
    _ = 8 * ∑ m ∈ Finset.Icc 2 n, (1 / Real.sqrt ((m - 1 : ℕ) : ℝ) - 1 / Real.sqrt (m : ℝ)) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ 8 * 1 := mul_le_mul_of_nonneg_left (htele_sum n) (by norm_num)
    _ = 8 := mul_one 8

private lemma mertens_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n : ℝ) - Real.log 3 - 8 ≤ ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_lb : (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) * Real.log 3 ≤ Real.log (n.factorial : ℝ) := by
    have hpow := factorial_ge_div_three_pow n
    have hlog := Real.log_le_log (pow_pos hn_pos n) hpow
    rw [Real.log_pow, Real.log_mul (pow_ne_zero n (by norm_num)) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      Real.log_pow] at hlog
    linarith
  have hterm : ∀ p ∈ Nat.primesLE n,
      (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) ≤
        (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
        (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpr⟩
    have hvp_nat : (p - 1) * padicValNat p n.factorial < n :=
      sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (by omega)
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
      linarith
    have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hvp_real : ((p : ℝ) - 1) * (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) := by
      have hcast : (((p - 1) * padicValNat p n.factorial : ℕ) : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast hvp_nat.le
      rw [Nat.cast_mul, Nat.cast_sub hpr.one_le, Nat.cast_one] at hcast
      exact hcast
    have hvp_div : (padicValNat p n.factorial : ℝ) ≤ (n : ℝ) / ((p : ℝ) - 1) :=
      (le_div_iff₀ hp1).mpr (by linarith)
    have hfrac : (n : ℝ) / ((p : ℝ) - 1) = (n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by
      field_simp [hp0.ne', hp1.ne']
      ring
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hmul := mul_le_mul_of_nonneg_right (hvp_div.trans_eq hfrac) hlogp
    linarith [show ((n : ℝ) / (p : ℝ) + (n : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) * Real.log (p : ℝ) =
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
      (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) by ring]
  have hsum_ub : Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) + (n : ℝ) * 8 := by
    rw [log_factorial_eq_sum n]
    calc ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE n,
            ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) +
             (n : ℝ) * (Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)))) :=
          Finset.sum_le_sum hterm
      _ = (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) +
          (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) + (n : ℝ) * 8 := by
          gcongr
          exact sum_log_div_sq_le n
  have hcomb : (n : ℝ) * (Real.log (n : ℝ) - Real.log 3 - 8) ≤
      (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) := by linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma mertens_upper (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + Real.log 4 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hfac_ub : Real.log (n.factorial : ℝ) ≤ (n : ℝ) * Real.log (n : ℝ) := by
    have hpow : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast factorial_le_pow n
    have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.factorial_pos n)) hpow
    rwa [Real.log_pow] at hlog
  have hterm : ∀ p ∈ Nat.primesLE n,
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
        (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp hp).2
    have : Fact p.Prime := ⟨hpr⟩
    have hvp_ge : n / p ≤ padicValNat p n.factorial := by
      rw [← padicValNat_mul_div_factorial n, padicValNat_factorial_mul (n / p)]
      omega
    have hdiv_ge : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hdm : p * (n / p) + n % p = n := Nat.div_add_mod n p
      have hml : n % p < p := Nat.mod_lt n hpr.pos
      have hnat : n < p * (n / p + 1) := by nlinarith
      have hreal : (n : ℝ) ≤ (p : ℝ) * (((n / p : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat.le
      rw [sub_le_iff_le_add]
      exact (div_le_iff₀ hp0).mpr (by linarith)
    have hvp_real : (n : ℝ) / (p : ℝ) - 1 ≤ (padicValNat p n.factorial : ℝ) :=
      hdiv_ge.trans (by exact_mod_cast hvp_ge)
    have hlogp : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
    have hmul := mul_le_mul_of_nonneg_right hvp_real hlogp
    linarith [show ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) by ring]
  have htheta : ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ Real.log 4 * (n : ℝ) := by
    rw [← Chebyshev.theta_eq_sum_primesLE_log n]
    exact Chebyshev.theta_le_log4_mul_x hn_pos.le
  have hsum_lb : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
      ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) ≤ Real.log (n.factorial : ℝ) := by
    rw [log_factorial_eq_sum n]
    calc (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) -
            ∑ p ∈ Nat.primesLE n, Real.log (p : ℝ)
        = ∑ p ∈ Nat.primesLE n, ((n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ)) := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ ≤ ∑ p ∈ Nat.primesLE n, (padicValNat p n.factorial : ℝ) * Real.log (p : ℝ) :=
          Finset.sum_le_sum hterm
  have hcomb : (n : ℝ) * (∑ p ∈ Nat.primesLE n, Real.log (p : ℝ) / (p : ℝ)) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log 4) := by linarith
  exact le_of_mul_le_mul_left hcomb hn_pos

private lemma sum_inv_primes_Ioc_ge (a b : ℕ) (ha : 1 ≤ a) (hab : a ≤ b) (hb : 2 ≤ b) :
    (Real.log (b : ℝ) - Real.log (a : ℝ) - 12) / Real.log (b : ℝ) ≤
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hsub : Nat.primesLE a ⊆ Nat.primesLE b := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨le_trans hle hab, hpr⟩
  have hsdiff : Nat.primesLE b \ Nat.primesLE a = (Finset.Ioc a b).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_sdiff, Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hpb, hpr⟩, hna⟩
      exact ⟨⟨by by_contra hle; exact hna ⟨by omega, hpr⟩, hpb⟩, hpr⟩
    · rintro ⟨⟨hpa, hpb⟩, hpr⟩
      exact ⟨⟨hpb, hpr⟩, fun h => by omega⟩
  have hdiff_eq :
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
        (∑ p ∈ Nat.primesLE b, Real.log (p : ℝ) / (p : ℝ)) -
        (∑ p ∈ Nat.primesLE a, Real.log (p : ℝ) / (p : ℝ)) := by
    rw [← hsdiff, Finset.sum_sdiff_eq_sub hsub]
  have hlog12 : Real.log 3 + Real.log 4 ≤ 4 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    have h12 : (3 : ℝ) * 4 ≤ Real.exp 4 := by
      have he : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 := pow_le_pow_left₀ (by norm_num) he 4
      rw [← Real.exp_nat_mul] at h4
      norm_num at h4 ⊢
      linarith
    have h := Real.log_le_log (by norm_num) h12
    rwa [Real.log_exp] at h
  have hsum_log :
      Real.log (b : ℝ) - Real.log (a : ℝ) - 12 ≤
        ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [hdiff_eq]
    have hlo := mertens_lower b (by omega)
    have hhi := mertens_upper a ha
    linarith
  have hsum_ub :
      ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        Real.log (b : ℝ) * ∑ p ∈ (Finset.Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun p hp => ?_)
    obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpb : (p : ℝ) ≤ (b : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp hIoc).2
    have hlp : Real.log (p : ℝ) ≤ Real.log (b : ℝ) := Real.log_le_log hp_pos hpb
    calc Real.log (p : ℝ) / (p : ℝ) = Real.log (p : ℝ) * ((1 : ℝ) / (p : ℝ)) := by ring
      _ ≤ Real.log (b : ℝ) * ((1 : ℝ) / (p : ℝ)) :=
          mul_le_mul_of_nonneg_right hlp (by positivity)
  rw [div_le_iff₀ hlogb_pos]
  linarith

private lemma card_cong_Icc (q P r m : ℕ) (hq : 0 < q) (hcop : Nat.Coprime P q) :
    ((Finset.Icc 1 (q * m)).filter (fun c => q ∣ c * P + r)).card = m := by
  have : NeZero q := ⟨hq.ne'⟩
  let uP : (ZMod q)ˣ := ZMod.unitOfCoprime P hcop
  let c0 : ℕ := (-(r : ZMod q) * uP.inv).val
  have hc0_lt : c0 < q := ZMod.val_lt _
  have hc0_zmod : (c0 : ZMod q) * (P : ZMod q) + (r : ZMod q) = 0 := by
    dsimp only [c0]
    rw [ZMod.natCast_zmod_val]
    have hu : uP.val = (P : ZMod q) := ZMod.coe_unitOfCoprime P hcop
    rw [← hu, mul_assoc, uP.inv_val, mul_one, neg_add_cancel]
  let d0 : ℕ := if c0 = 0 then q else c0
  have hd0_lo : 1 ≤ d0 := by dsimp only [d0]; split_ifs <;> omega
  have hd0_hi : d0 ≤ q := by dsimp only [d0]; split_ifs <;> omega
  have hd0_zmod : (d0 : ZMod q) = (c0 : ZMod q) := by
    dsimp only [d0]
    split_ifs with h0
    · simp [h0]
    · rfl
  have hiff : ∀ c : ℕ, q ∣ c * P + r ↔ c % q = d0 % q := by
    intro c
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul]
    constructor
    · intro h
      have h1 : (c : ZMod q) * (P : ZMod q) = (d0 : ZMod q) * (P : ZMod q) := by
        have hd : (d0 : ZMod q) * (P : ZMod q) + (r : ZMod q) = 0 := by
          rw [hd0_zmod]; exact hc0_zmod
        linear_combination h - hd
      have hu : uP.val = (P : ZMod q) := ZMod.coe_unitOfCoprime P hcop
      have h2 : (c : ZMod q) = (d0 : ZMod q) := by
        have hmul := congrArg (· * uP.inv) h1
        change (c : ZMod q) * (P : ZMod q) * uP.inv = (d0 : ZMod q) * (P : ZMod q) * uP.inv at hmul
        rwa [← hu, mul_assoc, mul_assoc, uP.val_inv, mul_one, mul_one] at hmul
      have hval := congrArg ZMod.val h2
      simpa only [ZMod.val_natCast] using hval
    · intro hmod
      have h2 : (c : ZMod q) = (d0 : ZMod q) := by
        rw [← ZMod.natCast_mod c q, ← ZMod.natCast_mod d0 q, hmod]
      rw [h2, hd0_zmod]
      exact hc0_zmod
  have hbij : ((Finset.Icc 1 (q * m)).filter (fun c => q ∣ c * P + r)).card =
      (Finset.range m).card := by
    symm
    refine Finset.card_bij (fun j _ => j * q + d0) ?_ ?_ ?_
    · intro j hj
      have hjm : j < m := Finset.mem_range.mp hj
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ?_⟩, ?_⟩
      · have : j + 1 ≤ m := by omega
        nlinarith
      · rw [hiff, Nat.mul_add_mod_self_right]
    · intro j₁ _ j₂ _ heq
      have : j₁ * q = j₂ * q := by omega
      exact Nat.eq_of_mul_eq_mul_right hq this
    · intro c hc
      obtain ⟨hIcc, hdvd⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hcm⟩ := Finset.mem_Icc.mp hIcc
      have hmod : c % q = d0 % q := (hiff c).mp hdvd
      by_cases hdq : d0 < q
      · have hmod' : c % q = d0 := by rw [hmod, Nat.mod_eq_of_lt hdq]
        refine ⟨c / q, Finset.mem_range.mpr ?_, ?_⟩
        · have hdm := Nat.div_add_mod c q
          nlinarith
        · have hdm := Nat.div_add_mod c q
          rw [hmod'] at hdm
          linarith
      · have hdq_eq : d0 = q := by omega
        have hmod0 : c % q = 0 := by rw [hmod, hdq_eq, Nat.mod_self]
        have hq_le : q ≤ c := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero hmod0)
        refine ⟨c / q - 1, Finset.mem_range.mpr ?_, ?_⟩
        · have hdm := Nat.div_add_mod c q
          rw [hmod0, add_zero] at hdm
          have hdiv1 : 1 ≤ c / q := Nat.div_pos hq_le hq
          have hle_m : c / q ≤ m := by nlinarith
          omega
        · have hdm := Nat.div_add_mod c q
          rw [hmod0, add_zero] at hdm
          have hdiv1 : 1 ≤ c / q := Nat.div_pos hq_le hq
          rw [hdq_eq]
          zify [hdiv1] at hdm ⊢
          linarith
  rw [hbij, Finset.card_range]

/-- General smooth-AP lower bound for `q * (t + 1) - r` with `u ≥ 2`. -/
private lemma smooth_ap_lower (q r u : ℕ) (hq : 0 < q) (hr : 0 < r) (hu : 2 ≤ u) :
    ∃ b : ℝ, 0 < b ∧ ∃ N : ℕ, ∀ T ≥ N,
      b * (T : ℝ) ≤ (((Finset.range T).filter fun t =>
        ∀ p : ℕ, p.Prime → p ∣ q * (t + 1) - r → p ^ u ≤ T).card : ℝ) := by
  have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 0 < u)
  let α : ℕ → ℝ := fun j => (4 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2) + (j : ℝ) / (8 * (u : ℝ) ^ 3)
  have hα0_pos : 0 < α 0 := by
    dsimp only [α]
    have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hnum : 0 < 4 * (u : ℝ) - 1 := by linarith
    positivity
  have hα_step : ∀ j : ℕ, α (j + 1) - α j = 1 / (8 * (u : ℝ) ^ 3) := by
    intro j
    dsimp only [α]
    push_cast
    ring
  have hα_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → α j₁ ≤ α j₂ := by
    intro j₁ j₂ hle
    dsimp only [α]
    have h1 : (j₁ : ℝ) ≤ (j₂ : ℝ) := by exact_mod_cast hle
    gcongr
  have hαu_eq : α u = 1 / (u : ℝ) - 1 / (8 * (u : ℝ) ^ 2) := by
    dsimp only [α]
    field_simp [hu_pos.ne']
    ring
  have hgap_pos : 0 < (3 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2) := by
    have hu2 : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have hnum : 0 < 3 * (u : ℝ) - 1 := by linarith
    positivity
  have hev1 : ∀ᶠ T : ℕ in atTop, (2 * r + 8 : ℕ) ≤ T := eventually_ge_atTop _
  have hev2 : ∀ᶠ T : ℕ in atTop,
      (max 4 (q + 2) : ℝ) ≤ (T : ℝ) ^ (α 0) :=
    ((tendsto_rpow_atTop hα0_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop _)
  have hev3 : ∀ᶠ T : ℕ in atTop,
      4 ≤ (T : ℝ) ^ (1 / (8 * (u : ℝ))) :=
    ((tendsto_rpow_atTop (by positivity : (0 : ℝ) < 1 / (8 * (u : ℝ)))).comp
      tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop 4)
  have hev4 : ∀ᶠ T : ℕ in atTop,
      ((q : ℝ) * (2 : ℝ) ^ (u + 1) + 1) < (T : ℝ) ^ ((3 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2)) :=
    ((tendsto_rpow_atTop hgap_pos).comp tendsto_natCast_atTop_atTop).eventually
      (eventually_gt_atTop _)
  have hev5 : ∀ᶠ T : ℕ in atTop,
      28 * (8 * (u : ℝ) ^ 3) ≤ Real.log (T : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hev_all : ∀ᶠ T : ℕ in atTop,
      (2 * r + 8 : ℕ) ≤ T ∧
      (max 4 (q + 2) : ℝ) ≤ (T : ℝ) ^ (α 0) ∧
      4 ≤ (T : ℝ) ^ (1 / (8 * (u : ℝ))) ∧
      ((q : ℝ) * (2 : ℝ) ^ (u + 1) + 1) < (T : ℝ) ^ ((3 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2)) ∧
      28 * (8 * (u : ℝ) ^ 3) ≤ Real.log (T : ℝ) := by
    filter_upwards [hev1, hev2, hev3, hev4, hev5] with T h1 h2 h3 h4 h5
    exact ⟨h1, h2, h3, h4, h5⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
  let b : ℝ := (1 / 8 : ℝ) * (1 / (16 * (u : ℝ) ^ 2)) ^ u
  have hb_pos : 0 < b := by positivity
  refine ⟨b, hb_pos, N, fun T hTN => ?_⟩
  obtain ⟨hT_small, hT_a0, hT_tail, hT_gap, hT_log⟩ := hN T hTN
  have hT_pos : (0 : ℝ) < (T : ℝ) := by exact_mod_cast (by omega : 0 < T)
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast (by omega : 1 ≤ T)
  let A : ℕ → ℕ := fun j => ⌊(T : ℝ) ^ (α j)⌋₊
  have hA_ge_half : ∀ j : ℕ, (T : ℝ) ^ (α j) / 2 ≤ (A j : ℝ) := by
    intro j
    have h4 : (4 : ℝ) ≤ (T : ℝ) ^ (α j) := by
      calc (4 : ℝ) ≤ max 4 (q + 2 : ℝ) := le_max_left _ _
        _ ≤ (T : ℝ) ^ (α 0) := hT_a0
        _ ≤ (T : ℝ) ^ (α j) := Real.rpow_le_rpow_of_exponent_le hT1 (hα_mono 0 j (Nat.zero_le j))
    have hfl : (T : ℝ) ^ (α j) - 1 < (A j : ℝ) := Nat.sub_one_lt_floor _
    linarith
  have hA_le : ∀ j : ℕ, (A j : ℝ) ≤ (T : ℝ) ^ (α j) := fun j => Nat.floor_le (by positivity)
  have hA_ge_2 : ∀ j : ℕ, 2 ≤ A j := by
    intro j
    have h4 : (2 : ℝ) ≤ (A j : ℝ) := by
      have h4' : (4 : ℝ) ≤ (T : ℝ) ^ (α j) := by
        calc (4 : ℝ) ≤ max 4 (q + 2 : ℝ) := le_max_left _ _
          _ ≤ (T : ℝ) ^ (α 0) := hT_a0
          _ ≤ (T : ℝ) ^ (α j) := Real.rpow_le_rpow_of_exponent_le hT1 (hα_mono 0 j (Nat.zero_le j))
      linarith [hA_ge_half j]
    exact_mod_cast h4
  have hA0_gt_q : q < A 0 := by
    have hq2 : (q : ℝ) + 2 ≤ (T : ℝ) ^ (α 0) := le_trans (le_max_right _ _) hT_a0
    have hfl : (T : ℝ) ^ (α 0) - 1 < (A 0 : ℝ) := Nat.sub_one_lt_floor _
    have hlt : (q : ℝ) < (A 0 : ℝ) := by linarith
    exact_mod_cast hlt
  have hA_mono : ∀ j₁ j₂ : ℕ, j₁ ≤ j₂ → A j₁ ≤ A j₂ := fun j₁ j₂ hle =>
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT1 (hα_mono j₁ j₂ hle))
  -- Define u disjoint prime buckets
  let Pr : Fin u → Finset ℕ := fun j => (Finset.Ioc (A j.val) (A (j.val + 1))).filter Nat.Prime
  let Tuples : Finset (Fin u → ℕ) := Fintype.piFinset Pr
  let prodOf : (Fin u → ℕ) → ℕ := fun f => ∏ j : Fin u, f j
  have htuple_bounds : ∀ f ∈ Tuples,
      (∀ j : Fin u, (f j).Prime ∧ A 0 < f j ∧ f j ≤ A u) ∧
      StrictMono f ∧
      Nat.Coprime (prodOf f) q ∧
      2 * prodOf f ≤ T - r ∧
      q * ((T - r) / prodOf f) < A 0 := by
    intro f hf
    have hf_mem : ∀ j : Fin u, f j ∈ Pr j := Fintype.mem_piFinset.mp hf
    have hbasic : ∀ j : Fin u, (f j).Prime ∧ A 0 < f j ∧ f j ≤ A u := by
      intro j
      obtain ⟨hIoc, hpr⟩ := Finset.mem_filter.mp (hf_mem j)
      obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
      exact ⟨hpr, lt_of_le_of_lt (hA_mono 0 j.val (Nat.zero_le _)) hlo,
        le_trans hhi (hA_mono (j.val + 1) u j.isLt)⟩
    have hstrict : StrictMono f := by
      intro j₁ j₂ hlt
      have h1 : f j₁ ≤ A (j₁.val + 1) :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf_mem j₁)).1).2
      have h2 : A j₂.val < f j₂ :=
        (Finset.mem_Ioc.mp (Finset.mem_filter.mp (hf_mem j₂)).1).1
      exact lt_of_le_of_lt (le_trans h1 (hA_mono (j₁.val + 1) j₂.val hlt)) h2
    have hcop_prod : Nat.Coprime (prodOf f) q := by
      apply Nat.Coprime.prod_left
      intro j _
      obtain ⟨hpr, hlo, _⟩ := hbasic j
      exact (hpr.coprime_iff_not_dvd).mpr (fun hd => by
        have := Nat.le_of_dvd hq hd
        omega)
    have hP_ub : (prodOf f : ℝ) ≤ (T : ℝ) ^ (1 - 1 / (8 * (u : ℝ))) := by
      have hle_Au : prodOf f ≤ A u ^ u := by
        calc prodOf f = ∏ j : Fin u, f j := rfl
          _ ≤ ∏ _j : Fin u, A u := Finset.prod_le_prod' (fun j _ => (hbasic j).2.2)
          _ = A u ^ u := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      calc (prodOf f : ℝ) ≤ (A u : ℝ) ^ u := by exact_mod_cast hle_Au
        _ ≤ ((T : ℝ) ^ (α u)) ^ u := pow_le_pow_left₀ (Nat.cast_nonneg _) (hA_le u) u
        _ = (T : ℝ) ^ (α u * (u : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
        _ = (T : ℝ) ^ (1 - 1 / (8 * (u : ℝ))) := by
            congr 1
            rw [hαu_eq]
            field_simp [hu_pos.ne']
    have h2P : 2 * prodOf f ≤ T - r := by
      have h4P : 4 * (prodOf f : ℝ) ≤ (T : ℝ) := by
        have hmul : (T : ℝ) ^ (1 - 1 / (8 * (u : ℝ))) * (T : ℝ) ^ (1 / (8 * (u : ℝ))) = (T : ℝ) := by
          rw [← Real.rpow_add hT_pos]
          simp
        calc 4 * (prodOf f : ℝ)
            ≤ (T : ℝ) ^ (1 / (8 * (u : ℝ))) * (T : ℝ) ^ (1 - 1 / (8 * (u : ℝ))) :=
              mul_le_mul hT_tail hP_ub (Nat.cast_nonneg _) (by positivity)
          _ = (T : ℝ) := by rw [mul_comm, hmul]
      have h4P_nat : 4 * prodOf f ≤ T := by exact_mod_cast h4P
      omega
    have hq_lt : q * ((T - r) / prodOf f) < A 0 := by
      have hP_lb_nat : A 0 ^ u ≤ prodOf f := by
        calc A 0 ^ u = ∏ _j : Fin u, A 0 := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          _ ≤ ∏ j : Fin u, f j := Finset.prod_le_prod' (fun j _ => (hbasic j).2.1.le)
      have hP_lb : (T : ℝ) ^ (1 - 1 / (4 * (u : ℝ))) / (2 : ℝ) ^ u ≤ (prodOf f : ℝ) := by
        calc (T : ℝ) ^ (1 - 1 / (4 * (u : ℝ))) / (2 : ℝ) ^ u
            = ((T : ℝ) ^ (α 0) / 2) ^ u := by
              rw [div_pow, ← Real.rpow_natCast ((T : ℝ) ^ (α 0)) u, ← Real.rpow_mul hT_pos.le]
              congr 2
              dsimp only [α]
              field_simp [hu_pos.ne']
              ring
          _ ≤ (A 0 : ℝ) ^ u := pow_le_pow_left₀ (by positivity) (hA_ge_half 0) u
          _ ≤ (prodOf f : ℝ) := by exact_mod_cast hP_lb_nat
      have hP_pos : (0 : ℝ) < (prodOf f : ℝ) := by
        have : 0 < A 0 ^ u := pow_pos (by have := hA_ge_2 0; omega) u
        exact_mod_cast (lt_of_lt_of_le this hP_lb_nat)
      have hdiv_ub : (q : ℝ) * (((T - r) / prodOf f : ℕ) : ℝ) < (A 0 : ℝ) := by
        have hnat_div : (((T - r) / prodOf f : ℕ) : ℝ) ≤ (T : ℝ) / (prodOf f : ℝ) := by
          rw [le_div_iff₀ hP_pos]
          have h1 : ((T - r) / prodOf f) * prodOf f ≤ T - r := Nat.div_mul_le_self _ _
          have h2 : ((T - r) / prodOf f) * prodOf f ≤ T := le_trans h1 (Nat.sub_le T r)
          exact_mod_cast h2
        have hstep : (q : ℝ) * ((T : ℝ) / (prodOf f : ℝ)) ≤
            (q : ℝ) * (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) := by
          have hinv : (T : ℝ) / (prodOf f : ℝ) ≤ (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) := by
            rw [div_le_iff₀ hP_pos]
            calc (T : ℝ) = (T : ℝ) ^ (1 / (4 * (u : ℝ))) * (T : ℝ) ^ (1 - 1 / (4 * (u : ℝ))) := by
                  rw [← Real.rpow_add hT_pos]; simp
              _ = (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) *
                    ((T : ℝ) ^ (1 - 1 / (4 * (u : ℝ))) / (2 : ℝ) ^ u) := by
                  have h2ne : (2 : ℝ) ^ u ≠ 0 := pow_ne_zero u (by norm_num)
                  field_simp [h2ne]
              _ ≤ (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) * (prodOf f : ℝ) :=
                  mul_le_mul_of_nonneg_left hP_lb (by positivity)
          calc (q : ℝ) * ((T : ℝ) / (prodOf f : ℝ))
              ≤ (q : ℝ) * ((2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ)))) :=
                mul_le_mul_of_nonneg_left hinv (Nat.cast_nonneg q)
            _ = (q : ℝ) * (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) := by ring
        have hexp_eq :
            (T : ℝ) ^ (1 / (4 * (u : ℝ))) * (T : ℝ) ^ ((3 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2)) =
              (T : ℝ) ^ (α 0) := by
          rw [← Real.rpow_add hT_pos]
          congr 1
          dsimp only [α]
          field_simp [hu_pos.ne']
          ring
        have hlt_half : (q : ℝ) * (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) < (T : ℝ) ^ (α 0) / 2 := by
          have h1 : (q : ℝ) * (2 : ℝ) ^ (u + 1) < (T : ℝ) ^ ((3 * (u : ℝ) - 1) / (4 * (u : ℝ) ^ 2)) := by
            linarith
          have h2 := mul_lt_mul_of_pos_left h1 (by positivity : 0 < (T : ℝ) ^ (1 / (4 * (u : ℝ))))
          rw [hexp_eq] at h2
          have h3 : (T : ℝ) ^ (1 / (4 * (u : ℝ))) * ((q : ℝ) * (2 : ℝ) ^ (u + 1)) =
              2 * ((q : ℝ) * (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ)))) := by
            rw [pow_succ]; ring
          linarith
        calc (q : ℝ) * (((T - r) / prodOf f : ℕ) : ℝ)
            ≤ (q : ℝ) * ((T : ℝ) / (prodOf f : ℝ)) :=
              mul_le_mul_of_nonneg_left hnat_div (Nat.cast_nonneg q)
          _ ≤ (q : ℝ) * (2 : ℝ) ^ u * (T : ℝ) ^ (1 / (4 * (u : ℝ))) := hstep
          _ < (T : ℝ) ^ (α 0) / 2 := hlt_half
          _ ≤ (A 0 : ℝ) := hA_ge_half 0
      exact_mod_cast hdiv_ub
    exact ⟨hbasic, hstrict, hcop_prod, h2P, hq_lt⟩
  -- Construct sigma finset of valid pairs (f, c) and inject into good t ∈ range T
  let Cs : (Fin u → ℕ) → Finset ℕ := fun f =>
    (Finset.Icc 1 (q * ((T - r) / prodOf f))).filter (fun c => q ∣ c * prodOf f + r)
  let Pairs : Finset ((Fin u → ℕ) × ℕ) := Tuples.sigma Cs |>.map
    ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; simp_all⟩
  let Good : Finset ℕ := (Finset.range T).filter (fun t =>
    ∀ p : ℕ, p.Prime → p ∣ q * (t + 1) - r → p ^ u ≤ T)
  have hcard_le : Pairs.card ≤ Good.card := by
    refine Finset.card_le_card_of_injOn (fun x => (x.2 * prodOf x.1 + r) / q - 1) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      obtain ⟨⟨f, c⟩, hsig, rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨hf, hc⟩ := Finset.mem_sigma.mp hsig
      obtain ⟨hbasic, _, _, h2P, hq_lt⟩ := htuple_bounds f hf
      obtain ⟨hc_Icc, hqdvd⟩ := Finset.mem_filter.mp hc
      obtain ⟨hc1, hc_ub⟩ := Finset.mem_Icc.mp hc_Icc
      let n := c * prodOf f
      have hP_pos : 0 < prodOf f := Finset.prod_pos (fun j _ => (hbasic j).1.pos)
      have hn_pos : 0 < n := Nat.mul_pos hc1 hP_pos
      have hn_ub : n + r ≤ q * T := by
        have h1 : n ≤ q * ((T - r) / prodOf f) * prodOf f := Nat.mul_le_mul_right _ hc_ub
        have h2 : ((T - r) / prodOf f) * prodOf f ≤ T - r := Nat.div_mul_le_self _ _
        have h3 : n ≤ q * (T - r) := le_trans h1 (by rw [mul_assoc]; exact Nat.mul_le_mul_left q h2)
        have h4 : q * (T - r) + r ≤ q * T := by
          have hrq : r ≤ q * r := Nat.le_mul_of_pos_left r hq
          have hqr_le : q * r ≤ q * T := Nat.mul_le_mul_left q (by omega)
          rw [Nat.mul_sub]
          omega
        omega
      have hq_le : q ≤ n + r := Nat.le_of_dvd (by omega) hqdvd
      have hdiv_pos : 1 ≤ (n + r) / q := Nat.div_pos hq_le hq
      have hdiv_le : (n + r) / q ≤ T := by
        exact Nat.div_le_of_le_mul (by simpa [mul_comm] using hn_ub)
      have ht_eq : q * (((n + r) / q - 1) + 1) - r = n := by
        have hmul : q * ((n + r) / q) = n + r := Nat.mul_div_cancel' hqdvd
        have hsub1 : (n + r) / q - 1 + 1 = (n + r) / q := by omega
        rw [hsub1, hmul]
        omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, fun p hp hpdvd => ?_⟩
      · change (n + r) / q - 1 < T
        omega
      change p ∣ q * (((n + r) / q - 1) + 1) - r at hpdvd
      rw [ht_eq] at hpdvd
      have hp_le_Au : p ≤ A u := by
        rcases hp.dvd_mul.mp hpdvd with hpc | hpP
        · have : p ≤ c := Nat.le_of_dvd hc1 hpc
          exact le_trans (le_trans this (le_trans hc_ub hq_lt.le)) (hA_mono 0 u (Nat.zero_le u))
        · obtain ⟨j, _, hpj⟩ := (hp.prime.dvd_finsetProd_iff f).mp hpP
          have heq : p = f j := (Nat.prime_dvd_prime_iff_eq hp (hbasic j).1).mp hpj
          rw [heq]
          exact (hbasic j).2.2
      have hAu_pow : (A u : ℝ) ^ u ≤ (T : ℝ) := by
        calc (A u : ℝ) ^ u
            ≤ ((T : ℝ) ^ (α u)) ^ u := pow_le_pow_left₀ (Nat.cast_nonneg _) (hA_le u) u
          _ = (T : ℝ) ^ (α u * (u : ℝ)) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]
          _ ≤ (T : ℝ) ^ (1 : ℝ) := by
              apply Real.rpow_le_rpow_of_exponent_le hT1
              rw [hαu_eq]
              have : 0 < 1 / (8 * (u : ℝ)) := by positivity
              have heq : (1 / (u : ℝ) - 1 / (8 * (u : ℝ) ^ 2)) * (u : ℝ) = 1 - 1 / (8 * (u : ℝ)) := by
                field_simp [hu_pos.ne']
              linarith
          _ = (T : ℝ) := Real.rpow_one _
      have hAu_nat : A u ^ u ≤ T := by exact_mod_cast hAu_pow
      exact le_trans (Nat.pow_le_pow_left hp_le_Au u) hAu_nat
    · intro x₁ hx₁ x₂ hx₂ heq_t
      rw [Finset.mem_coe] at hx₁ hx₂
      obtain ⟨⟨f₁, c₁⟩, hsig₁, rfl⟩ := Finset.mem_map.mp hx₁
      obtain ⟨⟨f₂, c₂⟩, hsig₂, rfl⟩ := Finset.mem_map.mp hx₂
      obtain ⟨hf₁, hc₁⟩ := Finset.mem_sigma.mp hsig₁
      obtain ⟨hf₂, hc₂⟩ := Finset.mem_sigma.mp hsig₂
      obtain ⟨hbasic₁, hstrict₁, _, _, hq_lt₁⟩ := htuple_bounds f₁ hf₁
      obtain ⟨hbasic₂, hstrict₂, _, _, hq_lt₂⟩ := htuple_bounds f₂ hf₂
      obtain ⟨hc₁_Icc, hqdvd₁⟩ := Finset.mem_filter.mp hc₁
      obtain ⟨hc₂_Icc, hqdvd₂⟩ := Finset.mem_filter.mp hc₂
      have hc₁_pos : 0 < c₁ := (Finset.mem_Icc.mp hc₁_Icc).1
      have hc₂_pos : 0 < c₂ := (Finset.mem_Icc.mp hc₂_Icc).1
      have hc₁_lt : c₁ < A 0 := lt_of_le_of_lt (Finset.mem_Icc.mp hc₁_Icc).2 hq_lt₁
      have hc₂_lt : c₂ < A 0 := lt_of_le_of_lt (Finset.mem_Icc.mp hc₂_Icc).2 hq_lt₂
      have hP₁_pos : 0 < prodOf f₁ := Finset.prod_pos (fun j _ => (hbasic₁ j).1.pos)
      have hP₂_pos : 0 < prodOf f₂ := Finset.prod_pos (fun j _ => (hbasic₂ j).1.pos)
      have hdiv₁ : 1 ≤ (c₁ * prodOf f₁ + r) / q :=
        Nat.div_pos (Nat.le_of_dvd (by positivity) hqdvd₁) hq
      have hdiv₂ : 1 ≤ (c₂ * prodOf f₂ + r) / q :=
        Nat.div_pos (Nat.le_of_dvd (by positivity) hqdvd₂) hq
      change (c₁ * prodOf f₁ + r) / q - 1 = (c₂ * prodOf f₂ + r) / q - 1 at heq_t
      have hdiv_eq : (c₁ * prodOf f₁ + r) / q = (c₂ * prodOf f₂ + r) / q := by omega
      have hn_eq : c₁ * prodOf f₁ = c₂ * prodOf f₂ := by
        have h1 := Nat.mul_div_cancel' hqdvd₁
        have h2 := Nat.mul_div_cancel' hqdvd₂
        rw [hdiv_eq] at h1
        have hsum_eq : c₁ * prodOf f₁ + r = c₂ * prodOf f₂ + r := h1.symm.trans h2
        omega
      -- Recover f₁ = f₂ because both ranges equal the primes > A 0 dividing n
      have hprime_set : ∀ (f : Fin u → ℕ) (c : ℕ), f ∈ Tuples → 0 < c → c < A 0 →
          (c * prodOf f).primeFactors.filter (fun p => A 0 < p) = Finset.univ.image f := by
        intro f c hf hc0 hclt
        obtain ⟨hb, _, _, _, _⟩ := htuple_bounds f hf
        have hPpos : 0 < prodOf f := Finset.prod_pos (fun j _ => (hb j).1.pos)
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨⟨hp, hdvd, _⟩, hgt⟩
          rcases hp.dvd_mul.mp hdvd with hpc | hpP
          · have := Nat.le_of_dvd hc0 hpc
            omega
          · obtain ⟨j, _, hpj⟩ := (hp.prime.dvd_finsetProd_iff f).mp hpP
            exact ⟨j, ((Nat.prime_dvd_prime_iff_eq hp (hb j).1).mp hpj).symm⟩
        · rintro ⟨j, rfl⟩
          exact ⟨⟨(hb j).1, dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem f (Finset.mem_univ j)) c,
            (Nat.mul_pos hc0 hPpos).ne'⟩, (hb j).2.1⟩
      have himg_eq : Finset.univ.image f₁ = Finset.univ.image f₂ := by
        rw [← hprime_set f₁ c₁ hf₁ hc₁_pos hc₁_lt, hn_eq, hprime_set f₂ c₂ hf₂ hc₂_pos hc₂_lt]
      have hf_eq : f₁ = f₂ := by
        funext j
        have hmem : f₁ j ∈ Finset.univ.image f₂ := himg_eq ▸ Finset.mem_image_of_mem f₁ (Finset.mem_univ j)
        obtain ⟨j', _, hj'⟩ := Finset.mem_image.mp hmem
        have hj_eq : j' = j := by
          have h1 : (f₁ j) ∈ Pr j := Fintype.mem_piFinset.mp hf₁ j
          have h2 : (f₂ j') ∈ Pr j' := Fintype.mem_piFinset.mp hf₂ j'
          rw [hj'] at h2
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have ha : f₁ j ≤ A (j'.val + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).2
            have hb : A j.val < f₁ j := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).1
            have hc := hA_mono (j'.val + 1) j.val hlt
            omega
          · have ha : f₁ j ≤ A (j.val + 1) := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h1).1).2
            have hb : A j'.val < f₁ j := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2).1).1
            have hc := hA_mono (j.val + 1) j'.val hgt
            omega
        rw [← hj', hj_eq]
      subst hf_eq
      have hc_eq : c₁ = c₂ := Nat.eq_of_mul_eq_mul_right hP₁_pos hn_eq
      exact Prod.ext rfl hc_eq
  -- Lower bound Pairs.card via Mertens on each bucket Pr j
  have hbucket_lb : ∀ j : Fin u, (1 / (16 * (u : ℝ) ^ 2)) ≤ ∑ p ∈ Pr j, (1 : ℝ) / (p : ℝ) := by
    intro j
    have hge := sum_inv_primes_Ioc_ge (A j.val) (A (j.val + 1)) (by have := hA_ge_2 j.val; omega)
      (hA_mono j.val (j.val + 1) (Nat.le_succ _)) (hA_ge_2 (j.val + 1))
    have hlog_hi : Real.log (A (j.val + 1) : ℝ) ≤ (1 / (u : ℝ)) * Real.log (T : ℝ) := by
      have hle : (A (j.val + 1) : ℝ) ≤ (T : ℝ) ^ (1 / (u : ℝ)) := by
        calc (A (j.val + 1) : ℝ) ≤ (T : ℝ) ^ (α (j.val + 1)) := hA_le _
          _ ≤ (T : ℝ) ^ (α u) := Real.rpow_le_rpow_of_exponent_le hT1 (hα_mono _ u j.isLt)
          _ ≤ (T : ℝ) ^ (1 / (u : ℝ)) := by
              apply Real.rpow_le_rpow_of_exponent_le hT1
              rw [hαu_eq]
              have : 0 ≤ 1 / (8 * (u : ℝ) ^ 2) := by positivity
              linarith
      have hApos : (0 : ℝ) < (A (j.val + 1) : ℝ) := by exact_mod_cast (by have := hA_ge_2 (j.val + 1); omega : 0 < A (j.val + 1))
      calc Real.log (A (j.val + 1) : ℝ) ≤ Real.log ((T : ℝ) ^ (1 / (u : ℝ))) := Real.log_le_log hApos hle
        _ = (1 / (u : ℝ)) * Real.log (T : ℝ) := Real.log_rpow hT_pos _
    have hlog_lo :
        (1 / (8 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) - Real.log 2 ≤
          Real.log (A (j.val + 1) : ℝ) - Real.log (A j.val : ℝ) := by
      have h1 : Real.log ((T : ℝ) ^ (α (j.val + 1)) / 2) ≤ Real.log (A (j.val + 1) : ℝ) :=
        Real.log_le_log (by positivity) (hA_ge_half (j.val + 1))
      have h2 : Real.log (A j.val : ℝ) ≤ Real.log ((T : ℝ) ^ (α j.val)) :=
        Real.log_le_log (by exact_mod_cast (by have := hA_ge_2 j.val; omega : 0 < A j.val)) (hA_le j.val)
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hT_pos] at h1
      rw [Real.log_rpow hT_pos] at h2
      have hmul : (α (j.val + 1) - α j.val) * Real.log (T : ℝ) =
          (1 / (8 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) := by
        rw [hα_step j.val]
      linarith
    have hlog2_le : Real.log 2 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hnum_ge : (1 / (16 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) ≤
        Real.log (A (j.val + 1) : ℝ) - Real.log (A j.val : ℝ) - 12 := by
      have h28 : 14 ≤ (1 / (16 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) := by
        have hpos : (0 : ℝ) < 16 * (u : ℝ) ^ 3 := by positivity
        rw [one_div_mul_eq_div, le_div_iff₀ hpos]
        linarith
      have hhalf : (1 / (8 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) =
          2 * ((1 / (16 * (u : ℝ) ^ 3)) * Real.log (T : ℝ)) := by ring
      linarith
    have hlogA_pos : 0 < Real.log (A (j.val + 1) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by have := hA_ge_2 (j.val + 1); omega : 1 < A (j.val + 1)))
    have hlogT_pos : 0 < Real.log (T : ℝ) := by
      have : (0 : ℝ) < 28 * (8 * (u : ℝ) ^ 3) := by positivity
      linarith
    have hfrac_ge : 1 / (16 * (u : ℝ) ^ 2) ≤
        (Real.log (A (j.val + 1) : ℝ) - Real.log (A j.val : ℝ) - 12) / Real.log (A (j.val + 1) : ℝ) := by
      rw [le_div_iff₀ hlogA_pos]
      calc 1 / (16 * (u : ℝ) ^ 2) * Real.log (A (j.val + 1) : ℝ)
          ≤ 1 / (16 * (u : ℝ) ^ 2) * ((1 / (u : ℝ)) * Real.log (T : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_hi (by positivity)
        _ = (1 / (16 * (u : ℝ) ^ 3)) * Real.log (T : ℝ) := by ring
        _ ≤ Real.log (A (j.val + 1) : ℝ) - Real.log (A j.val : ℝ) - 12 := hnum_ge
    exact hfrac_ge.trans hge
  have hPairs_lb : b * (T : ℝ) ≤ (Pairs.card : ℝ) := by
    have hcard_eq : Pairs.card = ∑ f ∈ Tuples, (Cs f).card := by
      dsimp only [Pairs]
      rw [Finset.card_map, Finset.card_sigma]
    have hterm_lb : ∀ f ∈ Tuples, (T : ℝ) / 8 * (∏ j : Fin u, ((1 : ℝ) / (f j : ℝ))) ≤ ((Cs f).card : ℝ) := by
      intro f hf
      obtain ⟨hbasic, _, hcopP, h2P, _⟩ := htuple_bounds f hf
      rw [card_cong_Icc q (prodOf f) r ((T - r) / prodOf f) hq hcopP]
      have hP_pos : 0 < prodOf f := Finset.prod_pos (fun j _ => (hbasic j).1.pos)
      have hP_posR : (0 : ℝ) < (prodOf f : ℝ) := by exact_mod_cast hP_pos
      have hdiv_ge : (T : ℝ) / (8 * (prodOf f : ℝ)) ≤ (((T - r) / prodOf f : ℕ) : ℝ) := by
        have hdm := Nat.div_add_mod (T - r) (prodOf f)
        have hml := Nat.mod_lt (T - r) hP_pos
        have hge2 : 2 ≤ (T - r) / prodOf f := (Nat.le_div_iff_mul_le hP_pos).mpr h2P
        have hnat : T - r < 2 * (((T - r) / prodOf f) * prodOf f) := by nlinarith
        have hT2 : T ≤ 2 * (T - r) := by omega
        have hnat2 : T ≤ 8 * ((T - r) / prodOf f) * prodOf f := by nlinarith
        have hreal2 : (T : ℝ) ≤ (8 * (prodOf f : ℝ)) * (((T - r) / prodOf f : ℕ) : ℝ) := by
          have : (T : ℝ) ≤ ((8 * ((T - r) / prodOf f) * prodOf f : ℕ) : ℝ) := by exact_mod_cast hnat2
          push_cast at this
          linarith
        exact (div_le_iff₀ (by positivity)).mpr (by linarith)
      have hprod_inv : (∏ j : Fin u, ((1 : ℝ) / (f j : ℝ))) = 1 / (prodOf f : ℝ) := by
        rw [Finset.prod_div_distrib, Finset.prod_const_one]
        dsimp only [prodOf]
        push_cast
        rfl
      rw [hprod_inv]
      linarith [show (T : ℝ) / 8 * (1 / (prodOf f : ℝ)) = (T : ℝ) / (8 * (prodOf f : ℝ)) by ring]
    have hprod_sum :
        (∑ f ∈ Tuples, ∏ j : Fin u, ((1 : ℝ) / (f j : ℝ))) =
          ∏ j : Fin u, ∑ p ∈ Pr j, ((1 : ℝ) / (p : ℝ)) := by
      dsimp only [Tuples]
      exact (Finset.prod_univ_sum Pr (fun _ p => ((1 : ℝ) / (p : ℝ)))).symm
    have hprod_lb : (1 / (16 * (u : ℝ) ^ 2)) ^ u ≤
        ∏ j : Fin u, ∑ p ∈ Pr j, ((1 : ℝ) / (p : ℝ)) := by
      calc (1 / (16 * (u : ℝ) ^ 2)) ^ u
          = ∏ _j : Fin u, (1 / (16 * (u : ℝ) ^ 2)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        _ ≤ ∏ j : Fin u, ∑ p ∈ Pr j, ((1 : ℝ) / (p : ℝ)) :=
            Finset.prod_le_prod (fun _ _ => by positivity) (fun j _ => hbucket_lb j)
    rw [hcard_eq, Nat.cast_sum]
    calc b * (T : ℝ)
        = (T : ℝ) / 8 * (1 / (16 * (u : ℝ) ^ 2)) ^ u := by dsimp only [b]; ring
      _ ≤ (T : ℝ) / 8 * (∏ j : Fin u, ∑ p ∈ Pr j, ((1 : ℝ) / (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hprod_lb (by positivity)
      _ = (T : ℝ) / 8 * (∑ f ∈ Tuples, ∏ j : Fin u, ((1 : ℝ) / (f j : ℝ))) := by
          rw [hprod_sum]
      _ = ∑ f ∈ Tuples, ((T : ℝ) / 8 * ∏ j : Fin u, ((1 : ℝ) / (f j : ℝ))) := Finset.mul_sum _ _ _
      _ ≤ ∑ f ∈ Tuples, ((Cs f).card : ℝ) := Finset.sum_le_sum hterm_lb
  have hle_good : (Pairs.card : ℝ) ≤ (Good.card : ℝ) := by exact_mod_cast hcard_le
  exact hPairs_lb.trans hle_good

end Erdos396SmoothAP

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R6_H2_R3_H1_R1.H1 := by
  intro k u i hu hik
  dsimp only
  let M : ℕ := (k + 1).factorial * primorial (k + 2)
  let r : ℕ := i + 1
  have hr_pos : 0 < r := Nat.succ_pos i
  have hr_dvd_fac : r ∣ (k + 1).factorial := Nat.dvd_factorial hr_pos (by omega)
  have hr_dvd_M : r ∣ M := dvd_mul_of_dvd_left hr_dvd_fac _
  let q : ℕ := M / r
  have hM_eq : M = r * q := (Nat.mul_div_cancel' hr_dvd_M).symm
  have hM_pos : 0 < M := Nat.mul_pos (Nat.factorial_pos _) (primorial_pos _)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hM_pos hr_dvd_M) hr_pos
  by_cases hu1 : u = 1
  · subst hu1
    refine ⟨1 / (2 * (M : ℝ)), by positivity, 2 * M, fun T hT => ?_⟩
    have hsub : Finset.range (T / M) ⊆ (Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 1 ≤ T) := by
      intro t ht
      have htM : t < T / M := Finset.mem_range.mp ht
      have hle : M * (t + 1) ≤ T := by
        have h1 : t + 1 ≤ T / M := by omega
        exact le_trans (Nat.mul_le_mul_left M h1) (Nat.mul_div_le T M)
      have htT : t < T := lt_of_lt_of_le (Nat.lt_succ_self t)
        (le_trans (Nat.le_mul_of_pos_left (t + 1) hM_pos) hle)
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htT, fun p hp hpdvd => ?_⟩
      rw [pow_one]
      have hpos : 0 < M * (t + 1) - 1 - i := by
        have hle1 : r ≤ M := Nat.le_of_dvd hM_pos hr_dvd_M
        have h1 : 1 ≤ t + 1 := Nat.succ_pos t
        have h2 : M * 1 ≤ M * (t + 1) := Nat.mul_le_mul_left M h1
        have hM_ge2 : r < M := by
          have hp2 : 2 ≤ primorial (k + 2) := by
            have := primorial_mono (show 2 ≤ k + 2 by omega)
            simpa using this
          have hfac : r ≤ (k + 1).factorial := Nat.le_of_dvd (Nat.factorial_pos _) hr_dvd_fac
          dsimp only [M]
          nlinarith
        omega
      exact le_trans (Nat.le_of_dvd hpos hpdvd) (by omega)
    have hcard : T / M ≤ ((Finset.range T).filter (fun t =>
        ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ 1 ≤ T)).card := by
      simpa [Finset.card_range] using Finset.card_le_card hsub
    have hdiv : (1 / (2 * (M : ℝ))) * (T : ℝ) ≤ ((T / M : ℕ) : ℝ) := by
      have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
      have hdm := Nat.div_add_mod T M
      have hml := Nat.mod_lt T hM_pos
      have h1 : 2 ≤ T / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by linarith)
      have hnat : T ≤ 2 * M * (T / M) := by nlinarith
      have hreal : (T : ℝ) ≤ (2 * (M : ℝ)) * ((T / M : ℕ) : ℝ) := by
        have : (T : ℝ) ≤ ((2 * M * (T / M) : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this
        linarith
      rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
      linarith
    exact hdiv.trans (by exact_mod_cast hcard)
  · have hu2 : 2 ≤ u := by omega
    obtain ⟨b, hb, N, hN⟩ := Erdos396SmoothAP.smooth_ap_lower q 1 u hq_pos (by decide) hu2
    refine ⟨b, hb, max N (r ^ u), fun T hT => ?_⟩
    have hTN : N ≤ T := le_trans (le_max_left _ _) hT
    have hTr : r ^ u ≤ T := le_trans (le_max_right _ _) hT
    have hsub :
        (Finset.range T).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ q * (t + 1) - 1 → p ^ u ≤ T) ⊆
        (Finset.range T).filter (fun t => ∀ p : ℕ, p.Prime → p ∣ M * (t + 1) - 1 - i → p ^ u ≤ T) := by
      intro t ht
      obtain ⟨htR, hsm⟩ := Finset.mem_filter.mp ht
      refine Finset.mem_filter.mpr ⟨htR, fun p hp hpdvd => ?_⟩
      have hfac : M * (t + 1) - 1 - i = r * (q * (t + 1) - 1) := by
        rw [hM_eq, mul_assoc, Nat.mul_sub, mul_one]
        dsimp only [r]
        omega
      rw [hfac] at hpdvd
      rcases hp.dvd_mul.mp hpdvd with hpr | hpq
      · have hle : p ≤ r := Nat.le_of_dvd hr_pos hpr
        exact le_trans (Nat.pow_le_pow_left hle u) hTr
      · exact hsm p hp hpq
    exact (hN T hTN).trans (by exact_mod_cast Finset.card_le_card hsub)
