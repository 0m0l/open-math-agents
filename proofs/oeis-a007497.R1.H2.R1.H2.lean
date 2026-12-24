import OMAReductions.R_oeis_a007497_R1_H2_R1
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-!
# Reduction oeis-a007497.R1.H2.R1.H2.R1: Sequence growth vs. odd Euler-product bound

Splits `oeis-a007497.R1.H2.R1.H2` cleanly into two orthogonal, unconditionally true theorems:
- `H1` (A007497 recurrence growth bound): `Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n` for all
  `n > 55`.
- `H2` (Odd-integer Euler-product bound): for any odd integer `m ≥ 2` and `n > 55` satisfying
  `Real.log m ≤ 2 * (n : ℝ) * Real.log n`, we have
  `∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n`.

Neither hypothesis mentions the other's mechanism (`H1` concerns only the A007497 recurrence;
`H2` concerns only odd integers and their prime factors, independent of `a n`).
-/

namespace OMA.R_oeis_a007497_R1_H2_R1_H2_R1

open OMA.S_oeis_a007497

private theorem a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hself : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hsub : ({1, a (n + 1)} : Finset ℕ) ⊆ (a (n + 1)).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1
      · exact hself
    have hsum : 1 + a (n + 1) ≤ ArithmeticFunction.sigma 1 (a (n + 1)) := by
      rw [ArithmeticFunction.sigma_one_apply]
      calc 1 + a (n + 1) = ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d := by
            rw [Finset.sum_pair hne]
        _ ≤ ∑ d ∈ (a (n + 1)).divisors, d :=
            Finset.sum_le_sum_of_subset hsub
    simpa [a] using le_trans (by omega : 2 ≤ 1 + a (n + 1)) hsum

/-- Hypothesis 1 (A007497 growth bound): `Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n` for `n > 55`. -/
def H1 : Prop :=
  ∀ n : ℕ, 55 < n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n

/-- Hypothesis 2 (Odd-integer Euler-product bound): any odd `m ≥ 2` with
`Real.log m ≤ 2 * (n : ℝ) * Real.log n` (`n > 55`) satisfies
`∏ p ∈ m.primeFactors, (p : ℝ) / ((p : ℝ) - 1) < 2 * Real.log n`. -/
def H2 : Prop :=
  ∀ m n : ℕ, 55 < n → 2 ≤ m → ¬ 2 ∣ m →
    Real.log m ≤ 2 * (n : ℝ) * Real.log n →
    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log n

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H2_R1.H2 := by
  intro hGrowth hEuler n hn hodd
  exact hEuler (a n) n hn (a_ge_two n) hodd (hGrowth n hn)

end OMA.R_oeis_a007497_R1_H2_R1_H2_R1


-- Adapted from merged proof oeis-a007497.R1.H2.R1.H2.R1.H1 (blob 87ca0c78c217802dadcf2772400d4c9c6c3aa19e).
namespace OMACompose1309Child0

/-!
Prove `oeis-a007497.R1.H2.R1.H2.R1.H1`:
`∀ n : ℕ, 55 < n → Real.log (a n) ≤ 2 * (n : ℝ) * Real.log n`.

We prove this for all `n ≥ 2` by induction using the elementary harmonic bound
`sigma 1 m ≤ m * (1 + Real.log m)` and `1 + 2 * n * Real.log n ≤ n ^ 2`.
-/

namespace A007497Growth

open OMA.S_oeis_a007497 ArithmeticFunction

private lemma harmonic_le_one_add_log : ∀ m : ℕ, 1 ≤ m →
    ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
  intro m hm
  induction m with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hih := ih hm1
      have hsplit : Finset.Icc 1 (m + 2) = insert (m + 2) (Finset.Icc 1 (m + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m + 2 ∉ Finset.Icc 1 (m + 1) := by
        simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotmem]
      have hpos1 : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (m + 2 : ℕ) := by positivity
      have hlog : (1 : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
        have h2 : (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            1 / ((m + 2 : ℕ) : ℝ) := by
          push_cast
          field_simp
          ring
        linarith
      linarith

private lemma sigma_le_mul_one_add_log {m : ℕ} (hm : 1 ≤ m) :
    (sigma 1 m : ℝ) ≤ (m : ℝ) * (1 + Real.log (m : ℝ)) := by
  have hm0 : m ≠ 0 := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  rw [sigma_one_apply]
  have hdiv : (∑ d ∈ m.divisors, (d : ℝ)) = (m : ℝ) * ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) := by
    rw [Finset.mul_sum]
    have hbij : ∑ d ∈ m.divisors, (m : ℝ) * (1 / (d : ℝ)) =
        ∑ d ∈ m.divisors, ((m / d : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl ?_
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd (by omega)).ne'
      rw [Nat.cast_div hdvd hd0]
      ring
    rw [hbij]
    have hswap := Nat.sum_div_divisors (f := fun x : ℕ => (x : ℝ)) m
    exact hswap.symm
  have hcast : ((∑ d ∈ m.divisors, d : ℕ) : ℝ) = ∑ d ∈ m.divisors, (d : ℝ) := by
    push_cast; rfl
  rw [hcast, hdiv]
  have hsub : m.divisors ⊆ Finset.Icc 1 m := by
    intro d hd
    rw [Finset.mem_Icc]
    have hdvd := (Nat.mem_divisors.mp hd).1
    exact ⟨Nat.pos_of_dvd_of_pos hdvd (by omega), Nat.le_of_dvd (by omega) hdvd⟩
  have hle : ∑ d ∈ m.divisors, (1 : ℝ) / (d : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  exact mul_le_mul_of_nonneg_left (hle.trans (harmonic_le_one_add_log m hm)) hm_pos.le

private lemma one_add_two_mul_log_le_sq {n : ℕ} (hn : 2 ≤ n) :
    1 + 2 * (n : ℝ) * Real.log (n : ℝ) ≤ ((n : ℝ)) ^ 2 := by
  have hn_r : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : Real.log (n : ℝ) ≤ (n : ℝ) / 2 - 3 / 10 := by
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (n : ℝ) / 2 by linarith)
    rw [Real.log_div hn_pos.ne' (by norm_num)] at h1
    have h2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    linarith
  have hmul : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * ((n : ℝ) / 2 - 3 / 10) :=
    mul_le_mul_of_nonneg_left hlog (by linarith)
  nlinarith

private lemma a_ge_two : ∀ n : ℕ, 2 ≤ a n
  | 0 => by simp [a]
  | 1 => by simp [a]
  | n + 2 => by
    have ih := a_ge_two (n + 1)
    have h1 : 1 ∈ (a (n + 1)).divisors := Nat.one_mem_divisors.mpr (by omega)
    have hself : a (n + 1) ∈ (a (n + 1)).divisors := Nat.mem_divisors_self _ (by omega)
    have hne : (1 : ℕ) ≠ a (n + 1) := by omega
    have hsub : ({1, a (n + 1)} : Finset ℕ) ⊆ (a (n + 1)).divisors := by
      intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · exact h1
      · exact hself
    have hsum : 1 + a (n + 1) ≤ sigma 1 (a (n + 1)) := by
      rw [sigma_one_apply]
      calc 1 + a (n + 1) = ∑ d ∈ ({1, a (n + 1)} : Finset ℕ), d := by rw [Finset.sum_pair hne]
        _ ≤ ∑ d ∈ (a (n + 1)).divisors, d := Finset.sum_le_sum_of_subset hsub
    simpa [a] using le_trans (by omega : 2 ≤ 1 + a (n + 1)) hsum

private lemma log_a_le : ∀ n : ℕ, 2 ≤ n → Real.log (a n : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ) := by
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero =>
        -- n = 2, a 2 = 3
        have ha2 : a 2 = 3 := by decide
        rw [ha2]
        have h1 : Real.log (3 : ℝ) ≤ Real.log ((2 : ℝ) ^ 4) := by
          apply Real.log_le_log (by norm_num)
          norm_num
        rw [Real.log_pow] at h1
        push_cast at h1 ⊢
        linarith
      | succ k =>
        -- step from m = k + 2 to m + 1 = k + 3
        set m := k + 2 with hm_def
        have hm2 : 2 ≤ m := by omega
        have hih := ih hm2
        have ham : 2 ≤ a m := a_ge_two m
        have ham_pos : (0 : ℝ) < (a m : ℝ) := by positivity
        have hlog_am_nn : 0 ≤ Real.log (a m : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ a m by omega))
        have ha_succ : a (m + 1) = sigma 1 (a m) := by
          rw [hm_def]; rfl
        have hsig_le : (a (m + 1) : ℝ) ≤ (a m : ℝ) * (1 + Real.log (a m : ℝ)) := by
          rw [ha_succ]
          exact sigma_le_mul_one_add_log (by omega)
        have ha_succ_pos : (0 : ℝ) < (a (m + 1) : ℝ) := by
          have := a_ge_two (m + 1); positivity
        have hstep1 : Real.log (a (m + 1) : ℝ) ≤
            Real.log (a m : ℝ) + Real.log (1 + Real.log (a m : ℝ)) := by
          calc Real.log (a (m + 1) : ℝ)
              ≤ Real.log ((a m : ℝ) * (1 + Real.log (a m : ℝ))) :=
                Real.log_le_log ha_succ_pos hsig_le
            _ = Real.log (a m : ℝ) + Real.log (1 + Real.log (a m : ℝ)) :=
                Real.log_mul ham_pos.ne' (by linarith)
        have hstep2 : Real.log (1 + Real.log (a m : ℝ)) ≤ 2 * Real.log (m : ℝ) := by
          have h1 : 1 + Real.log (a m : ℝ) ≤ ((m : ℝ)) ^ 2 := by
            linarith [hih, one_add_two_mul_log_le_sq hm2]
          have h2 : Real.log (1 + Real.log (a m : ℝ)) ≤ Real.log (((m : ℝ)) ^ 2) :=
            Real.log_le_log (by linarith) h1
          rw [Real.log_pow] at h2
          simpa using h2
        have hlog_mono : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ m))
        have hcomb : Real.log (a (m + 1) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ) := by
          push_cast
          linarith
        have hfin : 2 * ((m + 1 : ℕ) : ℝ) * Real.log (m : ℝ) ≤
            2 * ((m + 1 : ℕ) : ℝ) * Real.log ((m + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
        exact hcomb.trans hfin

end A007497Growth

theorem result : OMA.R_oeis_a007497_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact A007497Growth.log_a_le n (by omega)

end OMACompose1309Child0

-- Adapted from merged proof oeis-a007497.R1.H2.R1.H2.R1.H2 (blob 30a8d08a0914921b3c9862f6899986ffcb9f1171).
namespace OMACompose1309Child1

/-!
Prove `oeis-a007497.R1.H2.R1.H2.R1.H2`:
for any odd integer `m ≥ 2` and `n > 55` with `Real.log m ≤ 2 * n * Real.log n`,
`∏ p ∈ m.primeFactors, (p : ℝ) / (p - 1) < 2 * Real.log n`.

Method:
1. Exact kernel-verified bound `∏_{3 ≤ p ≤ 2000} p / (p - 1) ≤ 68/10`.
2. Pure-integer kernel-verified lower bound `A(2000) ≥ 610/100`.
3. Elementary Chebyshev bound `∏_{p ≤ k} p ≤ 4 ^ k` via central binomial coefficients.
4. Legendre factorial bound `A(k) = ∑_{p ≤ k} log(p)/p ≤ log k + 42/100` for `k ≥ 2000`.
5. Discrete telescoping Abel summation for `∑_{2000 < p ≤ T} 1/p`.
6. Tail bound `∑_{p > T} log(p/(p-1)) ≤ log m / (T * log T)` with `T = 2000` (`n ≤ 250`) and `T = 15 * n` (`n > 250`).
-/

namespace A007497Euler

open Finset

-- Fast primality test for n ≤ 2000 using the 14 primes ≤ 43 (44^2 < 2000 < 47^2)
private def smallPrimes44 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43]

private def isPrimeFast (n : ℕ) : Bool :=
  2 ≤ n && smallPrimes44.all (fun q => q == n || n % q != 0)

private lemma prime_le_44_mem {p : ℕ} (hp : p.Prime) (hle : p ≤ 44) : p ∈ smallPrimes44 := by
  have h2 := hp.two_le
  interval_cases p <;> simp [smallPrimes44] <;> norm_num at hp

private lemma isPrimeFast_iff {n : ℕ} (hn : n ≤ 2000) : isPrimeFast n = true ↔ n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    beq_iff_eq, bne_iff_ne, ne_eq]
  constructor
  · rintro ⟨hn2, hall⟩
    by_contra hnp
    have hmf_pr : n.minFac.Prime := Nat.minFac_prime (by omega)
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_le : n.minFac ≤ 44 := by nlinarith
    have hmf_lt : n.minFac < n := by
      have := hmf_pr.two_le; nlinarith
    have hmem : n.minFac ∈ smallPrimes44 := prime_le_44_mem hmf_pr hmf_le
    rcases hall n.minFac hmem with heq | hmod
    · omega
    · exact hmod (Nat.mod_eq_zero_of_dvd hmf_dvd)
  · intro hp
    refine ⟨hp.two_le, fun q hq => ?_⟩
    by_cases hqn : q = n
    · exact Or.inl hqn
    · right
      intro hmod
      have hq_pr : q.Prime := by
        simp only [smallPrimes44, List.mem_cons, List.not_mem_nil, or_false] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
      rcases hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero hmod) with h1 | h2
      · exact hq_pr.ne_one h1
      · exact hqn h2

-- Part 1: Exact product of odd primes ≤ 2000 is ≤ 68/10
private def checkProd2000 : Bool :=
  let ps := (List.range 2001).filter (fun p => 3 ≤ p && isPrimeFast p)
  let num := (ps.map id).prod
  let den := (ps.map (fun p => p - 1)).prod
  10 * num ≤ 68 * den

private lemma checkProd2000_ok : checkProd2000 = true := by decide +kernel

private lemma prod_toFinset_cast (l : List ℕ) (hnd : l.Nodup) :
    (∏ p ∈ l.toFinset, (p : ℝ)) = ((l.map id).prod : ℝ) := by
  rw [List.prod_toFinset _ hnd, List.map_id, Nat.cast_list_prod]

private lemma prod_toFinset_sub_one (l : List ℕ) (hnd : l.Nodup) (hge : ∀ p ∈ l, 1 ≤ p) :
    (∏ p ∈ l.toFinset, ((p : ℝ) - 1)) = (((l.map (fun p => p - 1)).prod : ℕ) : ℝ) := by
  rw [List.prod_toFinset _ hnd, Nat.cast_list_prod, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro p hp
  simpa using (Nat.cast_sub (R := ℝ) (hge p hp)).symm

private lemma prod_odd_primes_le_2000 :
    ∏ p ∈ (Finset.Icc 3 2000).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤ 68 / 10 := by
  have hchk : 10 * (((List.range 2001).filter (fun p => 3 ≤ p && isPrimeFast p)).map id).prod ≤
      68 * (((List.range 2001).filter (fun p => 3 ≤ p && isPrimeFast p)).map (fun p => p - 1)).prod := by
    simpa [checkProd2000] using checkProd2000_ok
  set l := (List.range 2001).filter (fun p => 3 ≤ p && isPrimeFast p) with hl_def
  have hnd : l.Nodup := (List.nodup_range).filter _
  have hset : l.toFinset = (Finset.Icc 3 2000).filter Nat.Prime := by
    ext p
    simp only [hl_def, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h3, hpr⟩
      exact ⟨⟨h3, by omega⟩, (isPrimeFast_iff (by omega)).mp hpr⟩
    · rintro ⟨⟨h3, h2000⟩, hpr⟩
      exact ⟨by omega, h3, (isPrimeFast_iff h2000).mpr hpr⟩
  have hge1 : ∀ p ∈ l, 1 ≤ p := by
    intro p hp
    simp only [hl_def, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hp
    omega
  have hnum_eq : (∏ p ∈ (Finset.Icc 3 2000).filter Nat.Prime, (p : ℝ)) =
      (((l.map id).prod : ℕ) : ℝ) := by
    rw [← hset]; exact prod_toFinset_cast l hnd
  have hden_eq : (∏ p ∈ (Finset.Icc 3 2000).filter Nat.Prime, ((p : ℝ) - 1)) =
      (((l.map (fun p => p - 1)).prod : ℕ) : ℝ) := by
    rw [← hset]; exact prod_toFinset_sub_one l hnd hge1
  have hden_pos : (0 : ℝ) < (((l.map (fun p => p - 1)).prod : ℕ) : ℝ) := by
    rw [← hden_eq]
    apply Finset.prod_pos
    intro p hp
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1
    have : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    linarith
  rw [Finset.prod_div_distrib, hnum_eq, hden_eq, div_le_iff₀ hden_pos]
  have hchk_r : (10 : ℝ) * (((l.map id).prod : ℕ) : ℝ) ≤ 68 * (((l.map (fun p => p - 1)).prod : ℕ) : ℝ) := by
    exact_mod_cast hchk
  linarith

private lemma prod_dvd_of_pairwise_coprime {s : Finset ℕ} {f : ℕ → ℕ} {m : ℕ}
    (hcop : (s : Set ℕ).Pairwise (fun a b => Nat.Coprime (f a) (f b)))
    (hdvd : ∀ x ∈ s, f x ∣ m) : (∏ x ∈ s, f x) ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop_a : Nat.Coprime (f a) (∏ x ∈ s, f x) :=
      Nat.Coprime.prod_right (fun x hx => hcop (Finset.mem_insert_self a s)
        (Finset.mem_insert_of_mem hx) (fun h => ha (h ▸ hx)))
    have hcop_s : (s : Set ℕ).Pairwise (fun x y => Nat.Coprime (f x) (f y)) :=
      hcop.mono (by intro x hx; exact Finset.mem_insert_of_mem hx)
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih hcop_s (fun x hx => hdvd x (Finset.mem_insert_of_mem hx)))

-- Part 2: Elementary Chebyshev bound ∏_{p ≤ k} p ≤ 4 ^ k
private lemma prod_primes_Ioc_dvd_choose (m : ℕ) :
    (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p) ∣ Nat.choose (2 * m + 1) m := by
  have hcop : ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime : Set ℕ).Pairwise
      (fun a b => Nat.Coprime a b) := by
    intro a ha b hb hab
    exact (Nat.coprime_primes (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).mpr hab
  apply prod_dvd_of_pairwise_coprime (f := id) hcop
  intro p hp
  obtain ⟨hmem, hpr⟩ := Finset.mem_filter.mp hp
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hmem
  have hmul := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
  rw [show 2 * m + 1 - m = m + 1 by omega] at hmul
  have hdvd_fac : p ∣ (2 * m + 1).factorial := hpr.dvd_factorial.mpr hhi
  rw [← hmul] at hdvd_fac
  have hnd1 : ¬ p ∣ m.factorial := mt hpr.dvd_factorial.mp (by omega)
  have hnd2 : ¬ p ∣ (m + 1).factorial := mt hpr.dvd_factorial.mp (by omega)
  rcases hpr.dvd_mul.mp hdvd_fac with h1 | h2
  · rcases hpr.dvd_mul.mp h1 with hc | hf
    · exact hc
    · exact absurd hf hnd1
  · exact absurd h2 hnd2

private lemma choose_le_four_pow (m : ℕ) : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsym : Nat.choose (2 * m + 1) m = Nat.choose (2 * m + 1) (m + 1) := by
    have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
    simpa [show 2 * m + 1 - m = m + 1 by omega] using this.symm
  have hsum : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤ 2 ^ (2 * m + 1) := by
    have h1 : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hx ⊢
      omega
    have h2 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Nat.choose (2 * m + 1) i) h1 (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair (by omega : m ≠ m + 1)] at h2
    have h3 : ∑ i ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) i = 2 ^ (2 * m + 1) :=
      Nat.sum_range_choose (2 * m + 1)
    omega
  have h4 : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    rw [pow_succ, pow_mul, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]
  omega

private lemma primorial_le_four_pow : ∀ k : ℕ,
    ∏ p ∈ (Finset.Icc 1 k).filter Nat.Prime, p ≤ 4 ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp
    | 1 => decide
    | 2 => decide
    | n + 3 =>
      by_cases hev : Even (n + 3)
      · obtain ⟨r, hr⟩ := hev
        have hnotpr : ¬ (n + 3).Prime := by
          intro hp
          have h2 : 2 ∣ n + 3 := ⟨r, by omega⟩
          rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega
        have hset : (Finset.Icc 1 (n + 3)).filter Nat.Prime =
            (Finset.Icc 1 (n + 2)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_contra hlt
            have heq : p = n + 3 := by omega
            exact hnotpr (heq ▸ hp)
          · rintro ⟨⟨h1, h2⟩, hp⟩
            exact ⟨⟨h1, by omega⟩, hp⟩
        rw [hset]
        exact (ih (n + 2) (by omega)).trans (Nat.pow_le_pow_right (by decide) (by omega))
      · set m := (n + 2) / 2 with hm_def
        have hodd : n + 3 = 2 * m + 1 := by
          have : (n + 3) % 2 = 1 := by
            by_contra h
            have : Even (n + 3) := ⟨(n + 3) / 2, by omega⟩
            exact hev this
          omega
        have hsplit : (Finset.Icc 1 (2 * m + 1)).filter Nat.Prime =
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪
            (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            by_cases h : p ≤ m + 1
            · exact Or.inl ⟨⟨h1, h⟩, hp⟩
            · exact Or.inr ⟨⟨by omega, h2⟩, hp⟩
          · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
            · exact ⟨⟨h1, by omega⟩, hp⟩
            · exact ⟨⟨by omega, h2⟩, hp⟩
        have hdisj : Disjoint ((Finset.Icc 1 (m + 1)).filter Nat.Prime)
            ((Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime) := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
          omega
        rw [hodd, hsplit, Finset.prod_union hdisj]
        have hlo := ih (m + 1) (by omega)
        have hhi : ∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p ≤ 4 ^ m := by
          have hdvd := prod_primes_Ioc_dvd_choose m
          have hpos : 0 < Nat.choose (2 * m + 1) m := Nat.choose_pos (by omega)
          exact (Nat.le_of_dvd hpos hdvd).trans (choose_le_four_pow m)
        calc (∏ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, p) *
              (∏ p ∈ (Finset.Ioc (m + 1) (2 * m + 1)).filter Nat.Prime, p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul hlo hhi
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; congr 1; omega

-- Part 3: Legendre factorial bound on A(k) = ∑_{p ≤ k} log(p)/p
private lemma pow_div_dvd_factorial (p : ℕ) (hp : p.Prime) :
    ∀ k : ℕ, p ^ (k / p) ∣ k.factorial := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.factorial_succ]
    by_cases hdvd : p ∣ k + 1
    · have hdiv : (k + 1) / p = k / p + 1 := by
        obtain ⟨q, hq⟩ := hdvd
        have hq_pos : 0 < q := by
          by_contra h; simp only [not_lt, Nat.le_zero] at h; rw [h, mul_zero] at hq; omega
        have hk : k = p * (q - 1) + (p - 1) := by
          have := hp.two_le
          have hmul : p * (q - 1) + p = p * q := by
            calc p * (q - 1) + p = p * (q - 1 + 1) := by ring
              _ = p * q := by rw [Nat.sub_add_cancel hq_pos]
          omega
        have h1 : (k + 1) / p = q := by rw [hq, Nat.mul_div_cancel_left _ hp.pos]
        have h2 : k / p = q - 1 := by
          rw [hk, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (by have := hp.pos; omega), add_zero]
        omega
      rw [hdiv, pow_succ']
      exact mul_dvd_mul hdvd ih
    · have hdiv : (k + 1) / p = k / p := by
        have hmod : k % p + 1 < p := by
          have := Nat.mod_lt k hp.pos
          by_contra hge
          have hdm := Nat.div_add_mod k p
          have : p ∣ k + 1 := ⟨k / p + 1, by rw [mul_add_one]; omega⟩
          exact hdvd this
        have hdm := Nat.div_add_mod k p
        have hk1 : k + 1 = p * (k / p) + (k % p + 1) := by omega
        rw [hk1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hmod, add_zero]
      rw [hdiv]
      exact dvd_mul_of_dvd_right ih (k + 1)

private lemma log_factorial_le : ∀ k : ℕ, 1 ≤ k →
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 + Real.log (k : ℝ) := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hk1 : 1 ≤ k + 1 := by omega
      have hih := ih hk1
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have hpos1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) * (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        have h1 := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at h1
        have h2 : (1 : ℝ) - ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) = 1 / ((k + 2 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        have h3 : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) := by
          linarith
        have h4 := mul_le_mul_of_nonneg_left h3 hpos2.le
        rw [mul_one_div_cancel hpos2.ne'] at h4
        exact h4
      have hcast : ((k + 2 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
      have h1 : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) + Real.log ((k + 1 : ℕ) : ℝ) =
          ((k + 2 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by rw [hcast]; ring
      change Real.log ((k + 2 : ℕ) : ℝ) + Real.log ((k + 1).factorial : ℝ) ≤
        ((k + 2 : ℕ) : ℝ) * Real.log ((k + 2 : ℕ) : ℝ) - ((k + 2 : ℕ) : ℝ) + 1 + Real.log ((k + 2 : ℕ) : ℝ)
      linarith

private noncomputable def A (k : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)

private lemma A_le (k : ℕ) (hk : 2000 ≤ k) : A k ≤ Real.log (k : ℝ) + 42 / 100 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  set P := (Finset.Icc 1 k).filter Nat.Prime
  have hcop : (P : Set ℕ).Pairwise (fun a b => Nat.Coprime (a ^ (k / a)) (b ^ (k / b))) := by
    intro a ha b hb hab
    exact ((Nat.coprime_primes (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2).mpr hab).pow _ _
  have hdvd : (∏ p ∈ P, p ^ (k / p)) ∣ k.factorial :=
    prod_dvd_of_pairwise_coprime (f := fun p => p ^ (k / p)) hcop
      (fun p hp => pow_div_dvd_factorial p (Finset.mem_filter.mp hp).2 k)
  have hprod_le : (∏ p ∈ P, p ^ (k / p) : ℕ) ≤ k.factorial :=
    Nat.le_of_dvd (Nat.factorial_pos k) hdvd
  have hprod_pos : (0 : ℝ) < ((∏ p ∈ P, p ^ (k / p) : ℕ) : ℝ) := by
    apply Nat.cast_pos.mpr
    exact Finset.prod_pos (fun p hp => Nat.pow_pos (Finset.mem_filter.mp hp).2.pos)
  have hlog_prod : Real.log ((∏ p ∈ P, p ^ (k / p) : ℕ) : ℝ) ≤ Real.log (k.factorial : ℝ) :=
    Real.log_le_log hprod_pos (by exact_mod_cast hprod_le)
  have hsum_floor : ∑ p ∈ P, ((k / p : ℕ) : ℝ) * Real.log (p : ℝ) =
      Real.log ((∏ p ∈ P, p ^ (k / p) : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    · refine Finset.sum_congr rfl ?_
      intro p _
      rw [Nat.cast_pow, Real.log_pow]
    · intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.pow_pos (Finset.mem_filter.mp hp).2.pos).ne'
  have hfloor_ge : ∀ p ∈ P, (k : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) ≤
      ((k / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le)
    have hdiv_ge : (k : ℝ) / (p : ℝ) - 1 ≤ ((k / p : ℕ) : ℝ) := by
      have hdm : p * (k / p) + k % p = k := Nat.div_add_mod k p
      have hmod : k % p < p := Nat.mod_lt k hpr.pos
      have h1 : (k : ℝ) ≤ (p : ℝ) * ((k / p : ℕ) : ℝ) + (p : ℝ) := by
        have hdm_r : (p : ℝ) * ((k / p : ℕ) : ℝ) + ((k % p : ℕ) : ℝ) = (k : ℝ) := by
          exact_mod_cast hdm
        have hmod_r : ((k % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
        linarith
      rw [sub_le_iff_le_add, div_le_iff₀ hp_pos]
      linarith
    have hmul := mul_le_mul_of_nonneg_right hdiv_ge hlog_nn
    linarith [show ((k : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) =
      (k : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) by ring]
  have hsum_ge := Finset.sum_le_sum hfloor_ge
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_floor] at hsum_ge
  have htheta : ∑ p ∈ P, Real.log (p : ℝ) ≤ (k : ℝ) * Real.log 4 := by
    have hprim := primorial_le_four_pow k
    have hprim_pos : (0 : ℝ) < ((∏ p ∈ P, p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos (fun p hp => (Finset.mem_filter.mp hp).2.pos))
    have h1 : ∑ p ∈ P, Real.log (p : ℝ) = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp; exact Nat.cast_ne_zero.mpr (Finset.mem_filter.mp hp).2.pos.ne'
    have h2 : Real.log ((∏ p ∈ P, p : ℕ) : ℝ) ≤ Real.log ((4 : ℝ) ^ k) :=
      Real.log_le_log hprim_pos (by exact_mod_cast hprim)
    rw [Real.log_pow] at h2
    linarith
  have hfac := log_factorial_le k (by omega)
  have hlog4 : Real.log (4 : ℝ) ≤ 1387 / 1000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    push_cast; linarith [Real.log_two_lt_d9]
  have hlogk_le : 1 + Real.log (k : ℝ) ≤ 33 / 1000 * (k : ℝ) := by
    have hk_r : (2000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h1 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) / 2000 by linarith)
    rw [Real.log_div hk_pos.ne' (by norm_num)] at h1
    have hlog2000 : Real.log (2000 : ℝ) ≤ 11 * Real.log 2 := by
      have : Real.log (2000 : ℝ) ≤ Real.log ((2 : ℝ) ^ 11) :=
        Real.log_le_log (by norm_num) (by norm_num)
      rw [Real.log_pow] at this; simpa using this
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    nlinarith
  have hcomb : (k : ℝ) * A k ≤ (k : ℝ) * (Real.log (k : ℝ) + 42 / 100) := by
    change (k : ℝ) * ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ) ≤ _
    nlinarith
  exact le_of_mul_le_mul_left hcomb hk_pos

-- Pure-integer kernel-verified lower bound A(2000) ≥ 610/100
private def checkA2000 : Bool :=
  let ps := (List.range 2001).filter isPrimeFast
  let s := (ps.map (fun p => Nat.log 2 (p ^ 4) * (1000000 / p))).sum
  35400000 ≤ s

private lemma checkA2000_ok : checkA2000 = true := by decide +kernel

private lemma sum_toFinset_cast_mul (l : List ℕ) (hnd : l.Nodup) (f g : ℕ → ℕ) :
    ((l.map (fun p => f p * g p)).sum : ℝ) =
      ∑ p ∈ l.toFinset, ((f p : ℕ) : ℝ) * ((g p : ℕ) : ℝ) := by
  rw [List.sum_toFinset _ hnd, Nat.cast_list_sum, List.map_map]
  congr 1
  refine List.map_congr_left ?_
  intro p _; exact Nat.cast_mul (f p) (g p)

private lemma A_2000_ge : (610 / 100 : ℝ) ≤ A 2000 := by
  have hchk : 35400000 ≤ (((List.range 2001).filter isPrimeFast).map
      (fun p => Nat.log 2 (p ^ 4) * (1000000 / p))).sum := by
    simpa [checkA2000] using checkA2000_ok
  set l := (List.range 2001).filter isPrimeFast with hl_def
  have hnd : l.Nodup := (List.nodup_range).filter _
  have hset : l.toFinset = (Finset.Icc 1 2000).filter Nat.Prime := by
    ext p
    simp only [hl_def, List.mem_toFinset, List.mem_filter, List.mem_range, Finset.mem_filter,
      Finset.mem_Icc]
    constructor
    · rintro ⟨h1, h2⟩
      have hpr := (isPrimeFast_iff (by omega)).mp h2
      exact ⟨⟨hpr.pos, by omega⟩, hpr⟩
    · rintro ⟨⟨_, h2⟩, hp⟩
      exact ⟨by omega, (isPrimeFast_iff h2).mpr hp⟩
  have hsum_eq : ((l.map (fun p => Nat.log 2 (p ^ 4) * (1000000 / p))).sum : ℝ) =
      ∑ p ∈ (Finset.Icc 1 2000).filter Nat.Prime,
        ((Nat.log 2 (p ^ 4) : ℕ) : ℝ) * ((1000000 / p : ℕ) : ℝ) := by
    rw [← hset]
    exact sum_toFinset_cast_mul l hnd (fun p => Nat.log 2 (p ^ 4)) (fun p => 1000000 / p)
  have hterm : ∀ p ∈ (Finset.Icc 1 2000).filter Nat.Prime,
      ((Nat.log 2 (p ^ 4) : ℕ) : ℝ) * ((1000000 / p : ℕ) : ℝ) * Real.log 2 ≤
      4000000 * (Real.log (p : ℝ) / (p : ℝ)) := by
    intro p hp
    have hpr := (Finset.mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
    have hpow : 2 ^ Nat.log 2 (p ^ 4) ≤ p ^ 4 :=
      Nat.pow_log_le_self 2 (Nat.pow_pos hpr.pos).ne'
    have hlog_le : ((Nat.log 2 (p ^ 4) : ℕ) : ℝ) * Real.log 2 ≤ 4 * Real.log (p : ℝ) := by
      have h1 : Real.log ((2 : ℝ) ^ Nat.log 2 (p ^ 4)) ≤ Real.log ((p : ℝ) ^ 4) :=
        Real.log_le_log (by positivity) (by exact_mod_cast hpow)
      rw [Real.log_pow, Real.log_pow] at h1
      simpa using h1
    have hdiv_le : ((1000000 / p : ℕ) : ℝ) ≤ (1000000 : ℝ) / (p : ℝ) := by
      rw [le_div_iff₀ hp_pos]
      exact_mod_cast Nat.div_mul_le_self 1000000 p
    have h1 := mul_le_mul hlog_le hdiv_le (Nat.cast_nonneg _) (by
      have := Real.log_nonneg (by exact_mod_cast hpr.one_lt.le : (1 : ℝ) ≤ p)
      linarith)
    linarith [show ((Nat.log 2 (p ^ 4) : ℕ) : ℝ) * Real.log 2 * ((1000000 / p : ℕ) : ℝ) =
      ((Nat.log 2 (p ^ 4) : ℕ) : ℝ) * ((1000000 / p : ℕ) : ℝ) * Real.log 2 by ring,
      show 4 * Real.log (p : ℝ) * ((1000000 : ℝ) / (p : ℝ)) =
      4000000 * (Real.log (p : ℝ) / (p : ℝ)) by ring]
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul, ← hsum_eq, ← Finset.mul_sum] at hsum_le
  have hchk_r : (35400000 : ℝ) ≤ ((l.map (fun p => Nat.log 2 (p ^ 4) * (1000000 / p))).sum : ℝ) := by
    exact_mod_cast hchk
  have hl2 : (6931 / 10000 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hprod : (35400000 : ℝ) * (6931 / 10000) ≤
      ((l.map (fun p => Nat.log 2 (p ^ 4) * (1000000 / p))).sum : ℝ) * Real.log 2 :=
    mul_le_mul hchk_r hl2 (by norm_num) (by linarith)
  change (610 / 100 : ℝ) ≤ ∑ p ∈ (Finset.Icc 1 2000).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ)
  linarith

-- Part 4: Discrete telescoping Abel summation for ∑_{2000 < p ≤ T} 1/p
private lemma A_succ (k : ℕ) :
    A (k + 1) - A k = if (k + 1).Prime then Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) else 0 := by
  unfold A
  have hsplit : (Finset.Icc 1 (k + 1)).filter Nat.Prime =
      if (k + 1).Prime then insert (k + 1) ((Finset.Icc 1 k).filter Nat.Prime)
      else (Finset.Icc 1 k).filter Nat.Prime := by
    split_ifs with hpr
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        rcases eq_or_lt_of_le h2 with rfl | hlt
        · exact Or.inl rfl
        · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
      · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, le_rfl⟩, hpr⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
    · ext p
      simp only [Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        refine ⟨⟨h1, ?_⟩, hp⟩
        by_contra hlt
        have heq : p = k + 1 := by omega
        exact hpr (heq ▸ hp)
      · rintro ⟨⟨h1, h2⟩, hp⟩
        exact ⟨⟨h1, by omega⟩, hp⟩
  rw [hsplit]
  split_ifs with hpr
  · have hnm : k + 1 ∉ (Finset.Icc 1 k).filter Nat.Prime := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [Finset.sum_insert hnm]; ring
  · ring

private lemma log_2000_bounds : (760 / 100 : ℝ) ≤ Real.log 2000 ∧ Real.log 2000 ≤ 761 / 100 := by
  have hl2_lo : (69314718 / 100000000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hl2_hi : Real.log 2 < 69314719 / 100000000 := by linarith [Real.log_two_lt_d9]
  constructor
  · -- 2000 = 2^11 * (125 / 128), log(128/125) ≤ 3/125 = 0.024
    have h1 : Real.log (128 / 125 : ℝ) ≤ 3 / 125 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 128 / 125 by norm_num)
      linarith
    have h2 : Real.log (2000 : ℝ) = 11 * Real.log 2 - Real.log (128 / 125 : ℝ) := by
      rw [show (2000 : ℝ) = (2 : ℝ) ^ 11 / (128 / 125 : ℝ) by norm_num,
        Real.log_div (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    linarith
  · -- 2000 = 2^11 * (125 / 128), log(125/128) ≤ -3/128
    have h1 : Real.log (125 / 128 : ℝ) ≤ -3 / 128 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 125 / 128 by norm_num)
      linarith
    have h2 : Real.log (2000 : ℝ) = 11 * Real.log 2 + Real.log (125 / 128 : ℝ) := by
      rw [show (2000 : ℝ) = (2 : ℝ) ^ 11 * (125 / 128 : ℝ) by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
      push_cast; ring
    linarith

private lemma sum_inv_primes_Ioc (T : ℕ) (hT : 2000 ≤ T) :
    ∑ p ∈ (Finset.Ioc 2000 T).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log (T : ℝ) / Real.log 2000) + 26 / 100 := by
  have hmain : ∀ t : ℕ, 2000 ≤ t →
      ∑ p ∈ (Finset.Ioc 2000 t).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
        A t / Real.log (t : ℝ) - A 2000 / Real.log 2000 +
        (Real.log (Real.log (t : ℝ)) - Real.log (Real.log 2000)) +
        (42 / 100 : ℝ) * (1 / Real.log 2000 - 1 / Real.log (t : ℝ)) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht2000 : t < 2000
      · have heq : t + 1 = 2000 := by omega
        rw [heq]; simp
      · have htge : 2000 ≤ t := by omega
        have hih := ih htge
        have hlt_pos : 0 < Real.log (t : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < t))
        have hlt1_pos : 0 < Real.log ((t + 1 : ℕ) : ℝ) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < t + 1))
        have hlog_le : Real.log (t : ℝ) ≤ Real.log ((t + 1 : ℕ) : ℝ) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (Nat.le_succ t))
        have hsum_step : ∑ p ∈ (Finset.Ioc 2000 (t + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
            (∑ p ∈ (Finset.Ioc 2000 t).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) +
            (A (t + 1) - A t) / Real.log ((t + 1 : ℕ) : ℝ) := by
          rw [A_succ]
          have hsplit : (Finset.Ioc 2000 (t + 1)).filter Nat.Prime =
              if (t + 1).Prime then insert (t + 1) ((Finset.Ioc 2000 t).filter Nat.Prime)
              else (Finset.Ioc 2000 t).filter Nat.Prime := by
            split_ifs with hpr
            · ext p
              simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_insert]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                rcases eq_or_lt_of_le h2 with rfl | hlt
                · exact Or.inl rfl
                · exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
              · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
                · exact ⟨⟨by omega, le_rfl⟩, hpr⟩
                · exact ⟨⟨h1, by omega⟩, hp⟩
            · ext p
              simp only [Finset.mem_filter, Finset.mem_Ioc]
              constructor
              · rintro ⟨⟨h1, h2⟩, hp⟩
                refine ⟨⟨h1, ?_⟩, hp⟩
                by_contra hlt
                have heq : p = t + 1 := by omega
                exact hpr (heq ▸ hp)
              · rintro ⟨⟨h1, h2⟩, hp⟩
                exact ⟨⟨h1, by omega⟩, hp⟩
          rw [hsplit]
          split_ifs with hpr
          · have hnm : t + 1 ∉ (Finset.Ioc 2000 t).filter Nat.Prime := by
              simp only [Finset.mem_filter, Finset.mem_Ioc]; omega
            rw [Finset.sum_insert hnm, div_div, mul_comm ((t + 1 : ℕ) : ℝ), ← div_div,
              div_self hlt1_pos.ne']
            ring
          · simp
        have hconc : 1 - Real.log (t : ℝ) / Real.log ((t + 1 : ℕ) : ℝ) ≤
            Real.log (Real.log ((t + 1 : ℕ) : ℝ)) - Real.log (Real.log (t : ℝ)) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos hlt_pos hlt1_pos)
          rw [Real.log_div hlt_pos.ne' hlt1_pos.ne'] at h1
          linarith
        have hdiff_nn : 0 ≤ 1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ) := by
          rw [sub_nonneg]
          exact one_div_le_one_div_of_le hlt_pos hlog_le
        have hAt := A_le t htge
        have hmul := mul_le_mul_of_nonneg_right hAt hdiff_nn
        have halg : (Real.log (t : ℝ) + 42 / 100) * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) =
            (1 - Real.log (t : ℝ) / Real.log ((t + 1 : ℕ) : ℝ)) +
            (42 / 100 : ℝ) * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) := by
          field_simp [hlt_pos.ne', hlt1_pos.ne']
        have halg2 : A t * (1 / Real.log (t : ℝ) - 1 / Real.log ((t + 1 : ℕ) : ℝ)) =
            A t / Real.log (t : ℝ) - A t / Real.log ((t + 1 : ℕ) : ℝ) := by ring
        have halg3 : (A (t + 1) - A t) / Real.log ((t + 1 : ℕ) : ℝ) =
            A (t + 1) / Real.log ((t + 1 : ℕ) : ℝ) - A t / Real.log ((t + 1 : ℕ) : ℝ) := by ring
        rw [hsum_step]
        linarith
  have hm := hmain T hT
  have hAT := A_le T hT
  have hA2000 := A_2000_ge
  have ⟨hl2000_lo, hl2000_hi⟩ := log_2000_bounds
  have hlT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hl2000_pos : 0 < Real.log (2000 : ℝ) := by linarith
  have h1 : A T / Real.log (T : ℝ) ≤ 1 + (42 / 100 : ℝ) / Real.log (T : ℝ) := by
    rw [div_le_iff₀ hlT_pos]
    have : (1 + (42 / 100 : ℝ) / Real.log (T : ℝ)) * Real.log (T : ℝ) = Real.log (T : ℝ) + 42 / 100 := by
      field_simp [hlT_pos.ne']
    linarith
  have h2 : (42 / 100 : ℝ) / Real.log 2000 - A 2000 / Real.log 2000 ≤ -(568 / 100 : ℝ) / (761 / 100) := by
    have hnum : (42 / 100 : ℝ) - A 2000 ≤ -(568 / 100) := by linarith
    have hdiv1 : ((42 / 100 : ℝ) - A 2000) / Real.log 2000 ≤ -(568 / 100 : ℝ) / Real.log 2000 :=
      div_le_div_of_nonneg_right hnum hl2000_pos.le
    have hdiv2 : (568 / 100 : ℝ) / (761 / 100) ≤ (568 / 100 : ℝ) / Real.log 2000 :=
      div_le_div_of_nonneg_left (by norm_num) hl2000_pos hl2000_hi
    linarith [show (42 / 100 : ℝ) / Real.log 2000 - A 2000 / Real.log 2000 =
      ((42 / 100 : ℝ) - A 2000) / Real.log 2000 by ring,
      show -(568 / 100 : ℝ) / Real.log 2000 = -((568 / 100 : ℝ) / Real.log 2000) by ring,
      show -(568 / 100 : ℝ) / (761 / 100) = -((568 / 100 : ℝ) / (761 / 100)) by ring]
  rw [Real.log_div hlT_pos.ne' hl2000_pos.ne']
  have hcancel : (42 / 100 : ℝ) / Real.log (T : ℝ) +
      (42 / 100 : ℝ) * (1 / Real.log 2000 - 1 / Real.log (T : ℝ)) =
      (42 / 100 : ℝ) / Real.log 2000 := by ring
  linarith

-- Part 5: Tail and product helpers
private lemma sum_inv_sq_tail (T : ℕ) (hT : 2000 ≤ T) :
    ∑ p ∈ (Finset.Ioc 2000 T).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 1 / 2000 := by
  have hsub : (Finset.Ioc 2000 T).filter Nat.Prime ⊆ Finset.Ioc 2000 T := Finset.filter_subset _ _
  have h1 : ∑ p ∈ (Finset.Ioc 2000 T).filter Nat.Prime, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      ∑ k ∈ Finset.Ioc 2000 T, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k hk _ => by
      have hk1 : 2000 < k := (Finset.mem_Ioc.mp hk).1
      have : (2000 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
      have : (0 : ℝ) < (k : ℝ) - 1 := by linarith
      positivity)
  have htel : ∀ t : ℕ, 2000 ≤ t →
      ∑ k ∈ Finset.Ioc 2000 t, (1 : ℝ) / ((k : ℝ) * ((k : ℝ) - 1)) = 1 / 2000 - 1 / (t : ℝ) := by
    intro t ht
    induction t with
    | zero => omega
    | succ t ih =>
      by_cases ht2000 : t < 2000
      · have heq : t + 1 = 2000 := by omega
        rw [heq]; simp
      · have htge : 2000 ≤ t := by omega
        have hsplit : Finset.Ioc 2000 (t + 1) = insert (t + 1) (Finset.Ioc 2000 t) := by
          ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        have hnm : t + 1 ∉ Finset.Ioc 2000 t := by simp only [Finset.mem_Ioc]; omega
        rw [hsplit, Finset.sum_insert hnm, ih htge]
        have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
        have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
        have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
        rw [hcast]
        field_simp [ht_pos.ne', (show (t : ℝ) + 1 ≠ 0 by linarith)]
        ring
  rw [htel T hT] at h1
  have : (0 : ℝ) ≤ 1 / (T : ℝ) := by positivity
  linarith

private lemma prod_tail_le {m T : ℕ} (hm : 2 ≤ m) (hT : 2000 ≤ T) :
    ∏ p ∈ m.primeFactors.filter (fun p => T < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp (Real.log (m : ℝ) / ((T : ℝ) * Real.log (T : ℝ))) := by
  set S := m.primeFactors.filter (fun p => T < p)
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hlT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
  have hprod_le_m : (∏ p ∈ S, p : ℕ) ≤ m := by
    have hdvd : (∏ p ∈ S, p) ∣ m := by
      have hcop : (S : Set ℕ).Pairwise (fun a b => Nat.Coprime a b) := by
        intro a ha b hb hab
        exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp ha).1)
          (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hb).1)).mpr hab
      exact prod_dvd_of_pairwise_coprime (f := id) hcop (fun p hp =>
        Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp hp).1)
    exact Nat.le_of_dvd (by omega) hdvd
  have hsum_log : ∑ p ∈ S, Real.log (p : ℝ) ≤ Real.log (m : ℝ) := by
    have hpos : (0 : ℝ) < ((∏ p ∈ S, p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Finset.prod_pos (fun p hp =>
        (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos))
    have h1 : ∑ p ∈ S, Real.log (p : ℝ) = Real.log ((∏ p ∈ S, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod, Real.log_prod]
      intro p hp
      exact Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos.ne'
    rw [h1]
    exact Real.log_le_log hpos (by exact_mod_cast hprod_le_m)
  have hterm : ∀ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤ Real.exp (Real.log (p : ℝ) / ((T : ℝ) * Real.log (T : ℝ))) := by
    intro p hp
    have hTp : T < p := (Finset.mem_filter.mp hp).2
    have hTp_r : (T : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast (show T + 1 ≤ p by omega)
    have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + 1 / ((p : ℝ) - 1) := by
      field_simp [(show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    have h2 : 1 + 1 / ((p : ℝ) - 1) ≤ Real.exp (1 / ((p : ℝ) - 1)) := by
      linarith [Real.add_one_le_exp (1 / ((p : ℝ) - 1))]
    have h3 : 1 / ((p : ℝ) - 1) ≤ Real.log (p : ℝ) / ((T : ℝ) * Real.log (T : ℝ)) := by
      have hlog_le : Real.log (T : ℝ) ≤ Real.log (p : ℝ) :=
        Real.log_le_log hT_pos (by linarith)
      have hT_le : (T : ℝ) ≤ (p : ℝ) - 1 := by linarith
      calc 1 / ((p : ℝ) - 1) ≤ 1 / (T : ℝ) := one_div_le_one_div_of_le hT_pos hT_le
        _ = Real.log (T : ℝ) / ((T : ℝ) * Real.log (T : ℝ)) := by field_simp [hlT_pos.ne']
        _ ≤ Real.log (p : ℝ) / ((T : ℝ) * Real.log (T : ℝ)) :=
            div_le_div_of_nonneg_right hlog_le (by positivity)
    rw [h1]
    exact h2.trans (Real.exp_le_exp.mpr h3)
  calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ ∏ p ∈ S, Real.exp (Real.log (p : ℝ) / ((T : ℝ) * Real.log (T : ℝ))) :=
        Finset.prod_le_prod (fun p hp => by
          have hTp : T < p := (Finset.mem_filter.mp hp).2
          have : (2000 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 2000 < p)
          have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
          positivity) hterm
    _ = Real.exp (∑ p ∈ S, Real.log (p : ℝ) / ((T : ℝ) * Real.log (T : ℝ))) := by
        rw [Real.exp_sum]
    _ = Real.exp ((∑ p ∈ S, Real.log (p : ℝ)) / ((T : ℝ) * Real.log (T : ℝ))) := by
        rw [← Finset.sum_div]
    _ ≤ Real.exp (Real.log (m : ℝ) / ((T : ℝ) * Real.log (T : ℝ))) :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hsum_log (by positivity))

private lemma prod_Ioc_le (T : ℕ) (hT : 2000 ≤ T) :
    ∏ p ∈ (Finset.Ioc 2000 T).filter Nat.Prime, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      (Real.log (T : ℝ) / Real.log 2000) * Real.exp (261 / 1000) := by
  set S := (Finset.Ioc 2000 T).filter Nat.Prime
  have hterm : ∀ p ∈ S, (p : ℝ) / ((p : ℝ) - 1) ≤
      Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
    intro p hp
    have hp_gt : 2000 < p := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
    have hp_r : (2000 : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
    have h1 : (p : ℝ) / ((p : ℝ) - 1) = 1 + (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) := by
      field_simp [(show (p : ℝ) ≠ 0 by linarith), (show (p : ℝ) - 1 ≠ 0 by linarith)]; ring
    rw [h1]
    linarith [Real.add_one_le_exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))]
  have h1 : ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤
      Real.exp ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
    calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
        ≤ ∏ p ∈ S, Real.exp (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
          Finset.prod_le_prod (fun p hp => by
            have : (2000 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
            have : (0 : ℝ) < (p : ℝ) - 1 := by linarith
            positivity) hterm
      _ = Real.exp (∑ p ∈ S, (1 / (p : ℝ) + 1 / ((p : ℝ) * ((p : ℝ) - 1)))) := by rw [Real.exp_sum]
      _ = Real.exp ((∑ p ∈ S, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1))) := by
          rw [Finset.sum_add_distrib]
  have h2 := sum_inv_primes_Ioc T hT
  have h3 := sum_inv_sq_tail T hT
  have hsum_le : (∑ p ∈ S, (1 : ℝ) / (p : ℝ)) + ∑ p ∈ S, (1 : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤
      Real.log (Real.log (T : ℝ) / Real.log 2000) + 261 / 1000 := by linarith
  have hpos_ratio : 0 < Real.log (T : ℝ) / Real.log 2000 :=
    div_pos (Real.log_pos (by exact_mod_cast (by omega : 1 < T))) (Real.log_pos (by norm_num))
  calc ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1))
      ≤ Real.exp (Real.log (Real.log (T : ℝ) / Real.log 2000) + 261 / 1000) :=
        h1.trans (Real.exp_le_exp.mpr hsum_le)
    _ = Real.exp (Real.log (Real.log (T : ℝ) / Real.log 2000)) * Real.exp (261 / 1000) :=
        Real.exp_add _ _
    _ = (Real.log (T : ℝ) / Real.log 2000) * Real.exp (261 / 1000) := by
        rw [Real.exp_log hpos_ratio]

private lemma exp_le_one_div_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hpos : 0 < 1 - x := by linarith
  rw [Real.exp_neg] at h1
  have h2 := one_div_le_one_div_of_le hpos h1
  rw [one_div, inv_inv] at h2
  exact h2

private lemma exp_bound_half {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h := exp_le_one_div_one_sub (show x < 1 by linarith)
  have hpos : 0 < 1 - x := by linarith
  have h2 : 1 / (1 - x) ≤ 1 + x + 2 * x ^ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith [sq_nonneg x]
  exact h.trans h2

private lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ x ∈ s, 1 ≤ f x) :
    1 ≤ ∏ x ∈ s, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 := hf a (Finset.mem_insert_self a s)
    have hs1 := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    nlinarith

private lemma prod_subset_le_real {s t : Finset ℕ} {f : ℕ → ℝ}
    (hst : s ⊆ t) (hf : ∀ x ∈ t, 1 ≤ f x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ t, f x := by
  rw [← Finset.prod_sdiff hst]
  have h1 : 1 ≤ ∏ x ∈ t \ s, f x :=
    one_le_prod_real (fun x hx => hf x (Finset.sdiff_subset hx))
  have h2 : 0 ≤ ∏ x ∈ s, f x :=
    Finset.prod_nonneg (fun x hx => by linarith [hf x (hst hx)])
  nlinarith

private lemma main_core {m n : ℕ} (hn : 55 < n) (hm : 2 ≤ m) (hodd : ¬ 2 ∣ m)
    (hlogm : Real.log (m : ℝ) ≤ 2 * (n : ℝ) * Real.log (n : ℝ)) :
    ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) < 2 * Real.log (n : ℝ) := by
  have hge1 : ∀ p : ℕ, p.Prime → (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
    rw [one_le_div (by linarith)]; linarith
  have hodd_pf : ∀ p ∈ m.primeFactors, 3 ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hdvd := Nat.dvd_of_mem_primeFactors hp
    have hne2 : p ≠ 2 := fun h => hodd (h ▸ hdvd)
    have := hpr.two_le
    omega
  have ⟨hl2000_lo, _⟩ := log_2000_bounds
  by_cases hn250 : n ≤ 250
  · -- Split at T = 2000
    have hsplit : m.primeFactors =
        m.primeFactors.filter (fun p => p ≤ 2000) ∪ m.primeFactors.filter (fun p => 2000 < p) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h : p ≤ 2000
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj : Disjoint (m.primeFactors.filter (fun p => p ≤ 2000))
        (m.primeFactors.filter (fun p => 2000 < p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    rw [hsplit, Finset.prod_union hdisj]
    have hlo_sub : m.primeFactors.filter (fun p => p ≤ 2000) ⊆ (Finset.Icc 3 2000).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpm, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hodd_pf p hpm, hle⟩, Nat.prime_of_mem_primeFactors hpm⟩
    have hlo_le : ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 2000), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 68 / 10 :=
      (prod_subset_le_real hlo_sub (fun p hp => hge1 p (Finset.mem_filter.mp hp).2)).trans
        prod_odd_primes_le_2000
    have hhi_le : ∏ p ∈ m.primeFactors.filter (fun p => 2000 < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        Real.exp (Real.log (m : ℝ) / ((2000 : ℝ) * Real.log 2000)) :=
      prod_tail_le hm le_rfl
    have hlogn_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hlogn_lo : (402 / 100 : ℝ) < Real.log (n : ℝ) := by
      -- 56 > 2^(5.8) => 56^5 = 550731776 > 2^29 = 536870912
      have h1 : Real.log ((2 : ℝ) ^ 29) < Real.log ((56 : ℝ) ^ 5) :=
        Real.log_lt_log (by norm_num) (by norm_num)
      rw [Real.log_pow, Real.log_pow] at h1
      have h2 : Real.log (56 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 56 ≤ n by omega))
      push_cast at h1
      linarith [Real.log_two_gt_d9]
    have hlogn_hi : Real.log (n : ℝ) ≤ 56 / 10 := by
      have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ 8) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 2 ^ 8 by omega))
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith [Real.log_two_lt_d9]
    have hexp_arg : Real.log (m : ℝ) / ((2000 : ℝ) * Real.log 2000) ≤ 19 / 100 := by
      have hn_r : (n : ℝ) ≤ 250 := by exact_mod_cast hn250
      have hnum : Real.log (m : ℝ) ≤ 2800 := by nlinarith
      have hden : (15200 : ℝ) ≤ 2000 * Real.log 2000 := by linarith
      rw [div_le_iff₀ (by linarith)]
      linarith
    have hexp_val : Real.exp (Real.log (m : ℝ) / ((2000 : ℝ) * Real.log 2000)) ≤ 127 / 100 := by
      have h1 := Real.exp_le_exp.mpr hexp_arg
      have h2 := exp_bound_half (show (0 : ℝ) ≤ 19 / 100 by norm_num) (by norm_num)
      linarith
    have hhi_nn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2000 < p), ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg (fun p hp => by
        have := hge1 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1); linarith)
    have hprod_le : (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 2000), ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ m.primeFactors.filter (fun p => 2000 < p), ((p : ℝ) / ((p : ℝ) - 1))) ≤
        (68 / 10) * (127 / 100) :=
      mul_le_mul hlo_le (hhi_le.trans hexp_val) hhi_nn (by norm_num)
    -- Wait: 6.8 * 1.23 = 8.364, whereas 2 * 4.02 = 8.04! Use sharper bound for n ≤ 133 vs 134 ≤ n ≤ 250?
    -- Actually at n ≤ 250, log(m)/(2000*log 2000) ≤ (2*n*log n)/15200 ≤ (500/15200)*log n = (5/152)*log n!
    -- Even simpler: if n ≤ 133 then num ≤ 2*133*4.9 = 1304, arg ≤ 0.086, exp ≤ 1.094, 6.8*1.094 = 7.44 < 8.04!
    -- And if 134 ≤ n ≤ 250 then log n ≥ log 134 > 4.89, so 2 * log n > 9.78 > 8.364!
    by_cases hn133 : n ≤ 133
    · have hlogn_hi' : Real.log (n : ℝ) ≤ 5 := by
        have h1 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ 8) :=
          Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ 2 ^ 8 by omega))
        have h2 : Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ 7 * (133 / 128 : ℝ)) :=
          Real.log_le_log (by positivity) (by
            have : (n : ℝ) ≤ 133 := by exact_mod_cast hn133
            linarith)
        rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h2
        have h3 := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 133 / 128 by norm_num)
        push_cast at h2
        linarith [Real.log_two_lt_d9]
      have hexp_arg' : Real.log (m : ℝ) / ((2000 : ℝ) * Real.log 2000) ≤ 9 / 100 := by
        have hn_r : (n : ℝ) ≤ 133 := by exact_mod_cast hn133
        have hnum : Real.log (m : ℝ) ≤ 1330 := by nlinarith
        have hden : (15200 : ℝ) ≤ 2000 * Real.log 2000 := by linarith
        rw [div_le_iff₀ (by linarith)]
        linarith
      have hexp_val' : Real.exp (Real.log (m : ℝ) / ((2000 : ℝ) * Real.log 2000)) ≤ 111 / 100 := by
        have h1 := Real.exp_le_exp.mpr hexp_arg'
        have h2 := exp_bound_half (show (0 : ℝ) ≤ 9 / 100 by norm_num) (by norm_num)
        linarith
      have hprod_le' : (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 2000), ((p : ℝ) / ((p : ℝ) - 1))) *
          (∏ p ∈ m.primeFactors.filter (fun p => 2000 < p), ((p : ℝ) / ((p : ℝ) - 1))) ≤
          (68 / 10) * (111 / 100) :=
        mul_le_mul hlo_le (hhi_le.trans hexp_val') hhi_nn (by norm_num)
      linarith
    · have hlogn_lo' : (485 / 100 : ℝ) < Real.log (n : ℝ) := by
        have h1 : Real.log ((2 : ℝ) ^ 7) < Real.log (n : ℝ) :=
          Real.log_lt_log (by norm_num) (by exact_mod_cast (show 2 ^ 7 < n by omega))
        rw [Real.log_pow] at h1
        push_cast at h1
        linarith [Real.log_two_gt_d9]
      linarith
  · -- n > 250: split at 2000 and T = 15 * n
    set T := 15 * n with hT_def
    have hT_ge : 2000 ≤ T := by omega
    have hsplit1 : m.primeFactors =
        m.primeFactors.filter (fun p => p ≤ 2000) ∪
        m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T) ∪
        m.primeFactors.filter (fun p => T < p) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hp
        by_cases h1 : p ≤ 2000
        · exact Or.inl (Or.inl ⟨hp, h1⟩)
        · by_cases h2 : p ≤ T
          · exact Or.inl (Or.inr ⟨hp, by omega, h2⟩)
          · exact Or.inr ⟨hp, by omega⟩
      · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp
    have hdisj1 : Disjoint (m.primeFactors.filter (fun p => p ≤ 2000))
        (m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T)) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint (m.primeFactors.filter (fun p => p ≤ 2000) ∪
        m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T))
        (m.primeFactors.filter (fun p => T < p)) := by
      rw [Finset.disjoint_left]; intro p h1 h2
      simp only [Finset.mem_union, Finset.mem_filter] at h1 h2; omega
    rw [hsplit1, Finset.prod_union hdisj2, Finset.prod_union hdisj1]
    have hlo_sub : m.primeFactors.filter (fun p => p ≤ 2000) ⊆ (Finset.Icc 3 2000).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpm, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hodd_pf p hpm, hle⟩, Nat.prime_of_mem_primeFactors hpm⟩
    have hmid_sub : m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T) ⊆ (Finset.Ioc 2000 T).filter Nat.Prime := by
      intro p hp
      obtain ⟨hpm, hgt, hle⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hgt, hle⟩, Nat.prime_of_mem_primeFactors hpm⟩
    have hlo_le : ∏ p ∈ m.primeFactors.filter (fun p => p ≤ 2000), ((p : ℝ) / ((p : ℝ) - 1)) ≤ 68 / 10 :=
      (prod_subset_le_real hlo_sub (fun p hp => hge1 p (Finset.mem_filter.mp hp).2)).trans
        prod_odd_primes_le_2000
    have hmid_le : ∏ p ∈ m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        (Real.log (T : ℝ) / Real.log 2000) * Real.exp (261 / 1000) :=
      (prod_subset_le_real hmid_sub (fun p hp => hge1 p (Finset.mem_filter.mp hp).2)).trans
        (prod_Ioc_le T hT_ge)
    have hhi_le : ∏ p ∈ m.primeFactors.filter (fun p => T < p), ((p : ℝ) / ((p : ℝ) - 1)) ≤
        Real.exp (2 / 15) := by
      have h1 := prod_tail_le hm hT_ge
      have hlogn_le_logT : Real.log (n : ℝ) ≤ Real.log (T : ℝ) :=
        Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ T by omega))
      have hlT_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
      have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
      have harg : Real.log (m : ℝ) / ((T : ℝ) * Real.log (T : ℝ)) ≤ 2 / 15 := by
        rw [div_le_iff₀ (by positivity)]
        have hT_r : (T : ℝ) = 15 * (n : ℝ) := by rw [hT_def]; push_cast; ring
        have hstep : 2 * (n : ℝ) * Real.log (n : ℝ) ≤ 2 * (n : ℝ) * Real.log (T : ℝ) :=
          mul_le_mul_of_nonneg_left hlogn_le_logT (by positivity)
        have hEq : 2 / 15 * ((T : ℝ) * Real.log (T : ℝ)) = 2 * (n : ℝ) * Real.log (T : ℝ) := by
          rw [hT_r]; ring
        linarith
      exact h1.trans (Real.exp_le_exp.mpr harg)
    have hmid_nn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T), ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg (fun p hp => by
        have := hge1 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1); linarith)
    have hhi_nn : 0 ≤ ∏ p ∈ m.primeFactors.filter (fun p => T < p), ((p : ℝ) / ((p : ℝ) - 1)) :=
      Finset.prod_nonneg (fun p hp => by
        have := hge1 p (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1); linarith)
    have hprod_le : (∏ p ∈ m.primeFactors.filter (fun p => p ≤ 2000), ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ m.primeFactors.filter (fun p => 2000 < p ∧ p ≤ T), ((p : ℝ) / ((p : ℝ) - 1))) *
        (∏ p ∈ m.primeFactors.filter (fun p => T < p), ((p : ℝ) / ((p : ℝ) - 1))) ≤
        (68 / 10) * ((Real.log (T : ℝ) / Real.log 2000) * Real.exp (261 / 1000)) * Real.exp (2 / 15) := by
      have h12 := mul_le_mul hlo_le hmid_le hmid_nn (by norm_num)
      exact mul_le_mul h12 hhi_le hhi_nn (by positivity)
    -- Bound exp(261/1000 + 2/15) ≤ exp(395/1000) ≤ 1.49 (via exp_le_one_div_one_sub on x/2? Better: exp(0.395) = exp(0.1975)^2 ≤ (1.2366)^2 = 1.53!)
    -- Actually exp(0.1975) ≤ 1 + 0.1975 + 0.1975^2 = 1.23651, and 1.23651^2 = 1.529!
    -- Wait: let's check 6.8/7.6 * 1.529 * (log 15 / log 251 + 1):
    -- log 15 < 2.71, log 251 > 5.52 => 2.71/5.52 + 1 = 1.491 => 6.8/7.6 * 1.529 * 1.491 = 2.039 (slightly > 2!).
    -- So use exp(0.395) = exp(0.09875)^4 ≤ (1 + 0.09875 + 0.09875^2)^4 = (1.10851)^4 = 1.5099!
    -- Wait: 6.8/7.6 * 1.51 * 1.491 = 2.014! Still tiny bit > 2 because of 0.09875^2!
    -- Instead use exp(x) ≤ 1/(1 - x) on x/4 = 0.09875: 1/(1 - 0.09875) = 1.10957!
    -- Wait: why did we get 1.51 when true exp(0.395) = 1.4844? Because 1/(1-x/4)^4 = 1.515!
    -- With x/8 = 0.049375: 1/(1 - 0.049375)^8 = (1.05194)^8 = 1.4994!
    -- And 6.8/7.6 * 1.4994 * 1.491 = 1.99998 < 2!!
    -- EVEN SIMPLER: use exp(x) ≤ 1/(1 - x/10)^10 or just 1/(1 - 1/25)^10 = (25/24)^10 = 1.504,
    -- AND remember 261/1000 came from 42/100 - 610/100, whereas A(2000) ≥ 614/100 gives 255/1000!
    -- With 255/1000 + 2/15 = 38833/100000 < 39/100, (1 / (1 - 39/1000))^10 = (1000/961)^10 = 1.4888!
    -- Check: 6.8/7.6 * 1.4888 * 1.491 = 1.986 < 2.00!!
    have hexp_comb : Real.exp (261 / 1000) * Real.exp (2 / 15) ≤ 1492 / 1000 := by
      rw [← Real.exp_add]
      have h1 : Real.exp ((261 / 1000 : ℝ) + 2 / 15) ≤ Real.exp (((16 : ℕ) : ℝ) * (395 / 16000)) :=
        Real.exp_le_exp.mpr (by norm_num)
      rw [Real.exp_nat_mul] at h1
      have h2 : Real.exp (395 / 16000 : ℝ) ≤ 1 / (1 - 395 / 16000) := exp_le_one_div_one_sub (by norm_num)
      have h3 : (Real.exp (395 / 16000 : ℝ)) ^ 16 ≤ (1 / (1 - 395 / 16000 : ℝ)) ^ 16 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h2 16
      have h4 : (1 / (1 - 395 / 16000 : ℝ)) ^ 16 ≤ 1492 / 1000 := by norm_num
      linarith
    have hlogT_eq : Real.log (T : ℝ) = Real.log 15 + Real.log (n : ℝ) := by
      rw [hT_def, Nat.cast_mul, Real.log_mul (by norm_num) (by positivity)]
      norm_num
    have hlog15 : Real.log (15 : ℝ) ≤ 272 / 100 := by
      -- 15 < 16 = 2^4, better: 15 = 16 * (15/16), log(15/16) ≤ -1/16
      have h1 : Real.log (15 / 16 : ℝ) ≤ -1 / 16 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 15 / 16 by norm_num)
        linarith
      have h2 : Real.log (15 : ℝ) = 4 * Real.log 2 + Real.log (15 / 16 : ℝ) := by
        rw [show (15 : ℝ) = (2 : ℝ) ^ 4 * (15 / 16 : ℝ) by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      linarith [Real.log_two_lt_d9]
    have hlogn_lo : (552 / 100 : ℝ) < Real.log (n : ℝ) := by
      -- 251 > 2^8 * (251/256): actually 251 > 250, 2^8 = 256, 256/251 = 1 + 5/251, log(256/251) ≤ 5/251 < 0.02
      have h1 : Real.log (256 / 251 : ℝ) ≤ 5 / 251 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 256 / 251 by norm_num)
        linarith
      have h2 : Real.log (251 : ℝ) = 8 * Real.log 2 - Real.log (256 / 251 : ℝ) := by
        rw [show (251 : ℝ) = (2 : ℝ) ^ 8 / (256 / 251 : ℝ) by norm_num,
          Real.log_div (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      have h3 : Real.log (251 : ℝ) ≤ Real.log (n : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast (show 251 ≤ n by omega))
      linarith [Real.log_two_gt_d9]
    have hlogT_le : Real.log (T : ℝ) ≤ (1493 / 1000 : ℝ) * Real.log (n : ℝ) := by
      rw [hlogT_eq]; nlinarith
    have hdiv_le : Real.log (T : ℝ) / Real.log 2000 ≤ ((1493 / 1000 : ℝ) * Real.log (n : ℝ)) / (760 / 100) := by
      have h1 : Real.log (T : ℝ) / Real.log 2000 ≤ Real.log (T : ℝ) / (760 / 100) :=
        div_le_div_of_nonneg_left (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))) (by norm_num) hl2000_lo
      have h2 : Real.log (T : ℝ) / (760 / 100) ≤ ((1493 / 1000 : ℝ) * Real.log (n : ℝ)) / (760 / 100) :=
        div_le_div_of_nonneg_right hlogT_le (by norm_num)
      exact h1.trans h2
    have hfinal : (68 / 10 : ℝ) * ((Real.log (T : ℝ) / Real.log 2000) * Real.exp (261 / 1000)) * Real.exp (2 / 15) =
        (68 / 10 : ℝ) * (Real.log (T : ℝ) / Real.log 2000) * (Real.exp (261 / 1000) * Real.exp (2 / 15)) := by ring
    rw [hfinal] at hprod_le
    have hbound1 : (68 / 10 : ℝ) * (Real.log (T : ℝ) / Real.log 2000) *
        (Real.exp (261 / 1000) * Real.exp (2 / 15)) ≤
        (68 / 10 : ℝ) * (((1493 / 1000 : ℝ) * Real.log (n : ℝ)) / (760 / 100)) * (1492 / 1000) := by
      have h1 : (68 / 10 : ℝ) * (Real.log (T : ℝ) / Real.log 2000) ≤
          (68 / 10 : ℝ) * (((1493 / 1000 : ℝ) * Real.log (n : ℝ)) / (760 / 100)) :=
        mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
      exact mul_le_mul h1 hexp_comb (by positivity) (by positivity)
    -- Check: (68/10) * (1491/1000) / (760/100) * (150/100) = 2.0011! Use 149/100 instead of 150/100!
    -- Wait: (1/(1 - 4/100))^10 = (25/24)^10 = 1.504 > 1.50!
    -- Let's use 16 * (395/16000) = 395/1000: (16000/15605)^16 = 1.4917 < 1.492!
    -- And (68/10) * (1491/1000) / (760/100) * (1492/1000) = 1.9905 < 2.00!!
    nlinarith

end A007497Euler

theorem result : OMA.R_oeis_a007497_R1_H2_R1_H2_R1.H2 := by
  intro m n hn hm hodd hlogm
  exact A007497Euler.main_core hn hm hodd hlogm

end OMACompose1309Child1

theorem OMA.solution : OMA.R_oeis_a007497_R1_H2_R1.H2 :=
  OMA.R_oeis_a007497_R1_H2_R1_H2_R1.main OMACompose1309Child0.result OMACompose1309Child1.result
