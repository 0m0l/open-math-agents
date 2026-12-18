import OMAReductions.R_erdos_374_R1
import Mathlib

/-!
# Proof of erdos-374.R1.H2

Yudin Lemma 7.2 & Proposition 7.3: Given `A ⊆ {a ≥ 2}` with positive lower density `κ > 0`,
we take `ε₀ = min (1 / 100) (C_main / 16000)` where `C_main = κ * log 2 / 32`. For any
`0 < ε ≤ ε₀` and large `n`:
1. Pairing `a ∈ A ∩ [2, ⌊n^{ε/3}⌋]` with primes `p ∈ (n^{1 - ε/2}, n/a]` yields at least
   `C_main * ε * n` distinct products `m = a * p ∈ [1, n]` with `a + 1 < p` (uniqueness of `p`
   holds since `p > √n`, and ∑ 1/a ≥ (κ/2) log(n^{ε/3}) by partial summation).
2. The bad `m` whose `m - 1 = s * r^2` has `y`-smooth squarefree part `s` (`y = ⌊n^{3ε}⌋`) split
   into `r > R₀` (at most `n / R₀` multiples) and `1 ≤ r ≤ R₀` (at most `O(R₀ n^{1/3}) + 3888 ε^2 n`,
   proved via bounding `∑_{s ∈ SmoothSF (n/r^2) y} (log s)^2` with Chebyshev's `θ(x) ≤ log 4 * x`).
   By our choice of `ε₀` and `R₀`, the bad set removes at most `(3/4) C_main * ε * n + o(n)`.
-/
-- Credit: @longvvy

open scoped Classical
open Finset Filter

namespace OMA.R_erdos_374_R1

private lemma inv_eq_inv_add_sum_Ico {x N : ℕ} (_hx1 : 1 ≤ x) (hxN : x ≤ N) :
    (1 : ℝ) / (x : ℝ) = (1 : ℝ) / (N : ℝ) +
      ∑ k ∈ Finset.Ico x N, ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  induction N, hxN using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm]
    linarith

private lemma sum_mul_inv_eq {S : Finset ℕ} {N : ℕ} (hS1 : ∀ x ∈ S, 1 ≤ x)
    (hSN : ∀ x ∈ S, x ≤ N) (w : ℕ → ℝ) :
    ∑ x ∈ S, w x / (x : ℝ) =
      (∑ x ∈ S, w x) / (N : ℝ) +
        ∑ k ∈ Finset.Ico 1 N,
          (∑ x ∈ S with x ≤ k, w x) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
  have h1 : ∀ x ∈ S, w x / (x : ℝ) = w x / (N : ℝ) +
      ∑ k ∈ Finset.Ico 1 N, (if x ≤ k then w x * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) else 0) := by
    intro x hx
    have hinv := inv_eq_inv_add_sum_Ico (hS1 x hx) (hSN x hx)
    have hmul : w x / (x : ℝ) = w x / (N : ℝ) +
        ∑ k ∈ Finset.Ico x N, w x * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      calc w x / (x : ℝ) = w x * (1 / (x : ℝ)) := by ring
        _ = w x * (1 / (N : ℝ) + ∑ k ∈ Finset.Ico x N, _) := by rw [hinv]
        _ = w x / (N : ℝ) + ∑ k ∈ Finset.Ico x N, w x * _ := by rw [mul_add, Finset.mul_sum]; ring_nf
    rw [hmul]
    congr 1
    have hsub : Finset.Ico x N ⊆ Finset.Ico 1 N := Finset.Ico_subset_Ico_left (hS1 x hx)
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun k _ => rfl
    ext k
    simp only [Finset.mem_filter, Finset.mem_Ico]
    have hx1 := hS1 x hx
    omega
  rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_filter, Finset.sum_mul]

private lemma inv_succ_le_log_diff {k : ℕ} (hk : 1 ≤ k) :
    (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
  rw [Real.log_div hk_pos.ne' hkp1_pos.ne'] at hlog
  push_cast at hlog ⊢
  have heq : (k : ℝ) / ((k : ℝ) + 1) - 1 = -((1 : ℝ) / ((k : ℝ) + 1)) := by
    field_simp; ring
  linarith

private lemma log_diff_le_inv_succ (k : ℕ) :
    Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ) ≤ (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hkp2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hlog := Real.log_le_sub_one_of_pos (div_pos hkp2_pos hkp1_pos)
  rw [Real.log_div hkp2_pos.ne' hkp1_pos.ne'] at hlog
  push_cast at hlog ⊢
  have heq : ((k : ℝ) + 2) / ((k : ℝ) + 1) - 1 = (1 : ℝ) / ((k : ℝ) + 1) := by
    field_simp; ring
  linarith

private lemma sum_Ico_inv_succ_le_log {y : ℕ} (hy : 1 ≤ y) :
    ∑ k ∈ Finset.Ico 1 y, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (y : ℝ) := by
  calc ∑ k ∈ Finset.Ico 1 y, (1 : ℝ) / ((k + 1 : ℕ) : ℝ)
      ≤ ∑ k ∈ Finset.Ico 1 y, (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) :=
        Finset.sum_le_sum fun k hk => inv_succ_le_log_diff (Finset.mem_Ico.mp hk).1
    _ = Real.log (y : ℝ) := by
        induction y, hy using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ih]
          ring

private lemma log_diff_le_sum_Ico_inv_succ {a b : ℕ} (hab : a ≤ b) :
    Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ) ≤
      ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  calc Real.log ((b + 1 : ℕ) : ℝ) - Real.log ((a + 1 : ℕ) : ℝ)
      = ∑ k ∈ Finset.Ico a b, (Real.log ((k + 2 : ℕ) : ℝ) - Real.log ((k + 1 : ℕ) : ℝ)) := by
        induction b, hab using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          rw [Finset.sum_Ico_succ_top hm, ← ih]
          have : m + 1 + 1 = m + 2 := by omega
          rw [this]; ring
    _ ≤ ∑ k ∈ Finset.Ico a b, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        Finset.sum_le_sum fun k _ => log_diff_le_inv_succ k

private lemma sum_primesLE_log_div {y : ℕ} (hy : 1 ≤ y) :
    ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log 4 * (1 + Real.log (y : ℝ)) := by
  have hS1 : ∀ p ∈ Nat.primesLE y, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primesLE hp).one_le
  have hSN : ∀ p ∈ Nat.primesLE y, p ≤ y := fun p hp => Nat.le_of_mem_primesLE hp
  rw [sum_mul_inv_eq hS1 hSN (fun p => Real.log (p : ℝ))]
  have hy_pos : (0 : ℝ) < y := by exact_mod_cast hy
  have hth_y : Chebyshev.theta (y : ℝ) = ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) :=
    Chebyshev.theta_eq_sum_primesLE_log y
  have h1 : (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ)) / (y : ℝ) ≤ Real.log 4 := by
    rw [← hth_y, div_le_iff₀ hy_pos]
    exact Chebyshev.theta_le_log4_mul_x hy_pos.le
  have hfilt : ∀ k : ℕ, ((Nat.primesLE y).filter (· ≤ k)) ⊆ Nat.primesLE k := by
    intro k p hp
    rcases Finset.mem_filter.mp hp with ⟨hp_y, hpk⟩
    exact Nat.mem_primesLE.mpr ⟨hpk, Nat.prime_of_mem_primesLE hp_y⟩
  have h2 : ∑ k ∈ Finset.Ico 1 y,
      (∑ p ∈ Nat.primesLE y with p ≤ k, Real.log (p : ℝ)) *
        ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      Real.log 4 * ∑ k ∈ Finset.Ico 1 y, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hdiff_nn : 0 ≤ (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
      rw [sub_nonneg]
      exact one_div_le_one_div_of_le hk_pos (by exact_mod_cast (by omega : k ≤ k + 1))
    have hsum_le : ∑ p ∈ Nat.primesLE y with p ≤ k, Real.log (p : ℝ) ≤ Real.log 4 * (k : ℝ) := by
      calc ∑ p ∈ Nat.primesLE y with p ≤ k, Real.log (p : ℝ)
          ≤ ∑ p ∈ Nat.primesLE k, Real.log (p : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (hfilt k) fun p _ _ => Real.log_natCast_nonneg p
        _ = Chebyshev.theta (k : ℝ) := (Chebyshev.theta_eq_sum_primesLE_log k).symm
        _ ≤ Real.log 4 * (k : ℝ) := Chebyshev.theta_le_log4_mul_x hk_pos.le
    have hmul := mul_le_mul_of_nonneg_right hsum_le hdiff_nn
    have heq : Real.log 4 * (k : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
        Real.log 4 * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; ring
    exact hmul.trans_eq heq
  have h3 := sum_Ico_inv_succ_le_log hy
  have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  nlinarith

private lemma four_mul_log_four_lt_six : 4 * Real.log 4 < 6 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
  have h2 := Real.log_two_lt_d9
  linarith

private noncomputable def sfPart (u : ℕ) : ℕ :=
  ∏ q ∈ u.primeFactors.filter (fun q => Odd (u.factorization q)), q

private noncomputable def sqPart (u : ℕ) : ℕ :=
  ∏ q ∈ u.primeFactors, q ^ (u.factorization q / 2)

private lemma sfPart_pos (u : ℕ) : 0 < sfPart u :=
  Finset.prod_pos fun _ hq => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).pos

private lemma sqPart_pos (u : ℕ) : 0 < sqPart u :=
  Finset.prod_pos fun _ hq => pow_pos (Nat.prime_of_mem_primeFactors hq).pos _

private lemma sfPart_mul_sqPart_sq {u : ℕ} (hu : u ≠ 0) :
    sfPart u * (sqPart u) ^ 2 = u := by
  unfold sfPart sqPart
  have hsq : (∏ q ∈ u.primeFactors, q ^ (u.factorization q / 2)) ^ 2 =
      ∏ q ∈ u.primeFactors, q ^ (2 * (u.factorization q / 2)) := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun q _ => by rw [← pow_mul, mul_comm]
  have hsf : ∏ q ∈ u.primeFactors.filter (fun q => Odd (u.factorization q)), q =
      ∏ q ∈ u.primeFactors, q ^ (if Odd (u.factorization q) then 1 else 0) := by
    rw [Finset.prod_filter]
    refine Finset.prod_congr rfl fun q _ => ?_
    split_ifs <;> simp
  rw [hsf, hsq, ← Finset.prod_mul_distrib]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hu, Nat.prod_factorization_eq_prod_primeFactors]
  refine Finset.prod_congr rfl fun q _ => ?_
  rw [← pow_add]
  congr 1
  rcases Nat.even_or_odd (u.factorization q) with hev | hodd
  · rw [if_neg (Nat.not_odd_iff_even.mpr hev), zero_add]
    rcases hev with ⟨k, hk⟩
    omega
  · rw [if_pos hodd]
    rcases hodd with ⟨k, hk⟩
    omega

private lemma factorization_sfPart (u q : ℕ) :
    (sfPart u).factorization q =
      if q ∈ u.primeFactors ∧ Odd (u.factorization q) then 1 else 0 := by
  classical
  unfold sfPart
  have hne : ∀ p ∈ u.primeFactors.filter (fun p => Odd (u.factorization p)), p ≠ 0 :=
    fun p hp => (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  rw [Nat.factorization_prod hne]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply]
  have hterm : ∀ p ∈ u.primeFactors.filter (fun p => Odd (u.factorization p)),
      p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
    rw [hp_prime.factorization]
    by_cases hpq : p = q
    · subst hpq; simp
    · simp [hpq, Finsupp.single_eq_of_ne (Ne.symm hpq)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp only [Finset.mem_filter]

private lemma squarefree_sfPart (u : ℕ) : Squarefree (sfPart u) := by
  rw [Nat.squarefree_iff_factorization_le_one (sfPart_pos u).ne']
  intro q
  rw [factorization_sfPart]
  split_ifs <;> omega

private lemma sfPart_smooth_of_no_large_odd {u : ℕ} (_hu : u ≠ 0) {Y : ℝ}
    (hno : ¬ ∃ q : ℕ, q.Prime ∧ Y < (q : ℝ) ∧ Odd (padicValNat q u)) :
    ∀ q : ℕ, q.Prime → q ∣ sfPart u → q ≤ Nat.floor Y := by
  intro q hq hdvd
  have hpos : (sfPart u).factorization q ≠ 0 :=
    (hq.factorization_pos_of_dvd (sfPart_pos u).ne' hdvd).ne'
  rw [factorization_sfPart] at hpos
  split_ifs at hpos with hmem
  · have hodd_padic : Odd (padicValNat q u) := by
      rw [← Nat.factorization_def u hq]
      exact hmem.2
    have hq_le : (q : ℝ) ≤ Y := by
      by_contra hlt
      exact hno ⟨q, hq, not_le.mp hlt, hodd_padic⟩
    exact Nat.le_floor hq_le
  · contradiction

private noncomputable def SmoothSF (X y : ℕ) : Finset ℕ :=
  (Finset.Icc 1 X).filter fun s => Squarefree s ∧ ∀ q : ℕ, q.Prime → q ∣ s → q ≤ y

private lemma sum_log_sq_smoothSF {X y : ℕ} (hX : 1 ≤ X) (_hy : 2 ≤ y) :
    ∑ s ∈ SmoothSF X y, (Real.log (s : ℝ)) ^ 2 ≤
      (X : ℝ) * (Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
        (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2) := by
  set S := SmoothSF X y
  set P := Nat.primesLE y
  set My := ∑ p ∈ P, Real.log (p : ℝ) / (p : ℝ)
  have hs_sub : ∀ s ∈ S, s.primeFactors ⊆ P := by
    intro s hs p hp
    have hs_mem := (Finset.mem_filter.mp hs).2
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.mem_primesLE.mpr ⟨hs_mem.2 p hp_prime (Nat.dvd_of_mem_primeFactors hp), hp_prime⟩
  have hlog_eq : ∀ s ∈ S,
      (Real.log (s : ℝ)) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P,
          if p ∈ s.primeFactors ∧ q ∈ s.primeFactors then Real.log (p : ℝ) * Real.log (q : ℝ) else 0 := by
    intro s hs
    have hs_icc := (Finset.mem_filter.mp hs).1
    have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hs_icc).1
    have hs_ne : s ≠ 0 := by omega
    have hs_sf : Squarefree s := (Finset.mem_filter.mp hs).2.1
    have hs_le1 : ∀ p, s.factorization p ≤ 1 :=
      (Nat.squarefree_iff_factorization_le_one hs_ne).mp hs_sf
    have hs_prod : s = ∏ p ∈ s.primeFactors, p := by
      conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hs_ne, Nat.prod_factorization_eq_prod_primeFactors]
      refine Finset.prod_congr rfl fun p hp => ?_
      have hpos := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hs_ne
        (Nat.dvd_of_mem_primeFactors hp)
      have h1 := hs_le1 p
      rw [show s.factorization p = 1 by omega, pow_one]
    have hlog_s : Real.log (s : ℝ) = ∑ p ∈ s.primeFactors, Real.log (p : ℝ) := by
      conv_lhs => rw [hs_prod]
      push_cast
      rw [Real.log_prod fun p hp => by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero]
    rw [hlog_s, sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_subset (hs_sub s hs)]
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_subset (hs_sub s hs)]
      · refine Finset.sum_congr rfl fun q hq => by simp [hp, hq]
      · intro q _ hq_not
        simp [hq_not]
    · intro p _ hp_not
      simp [hp_not]
  rw [Finset.sum_congr rfl hlog_eq]
  rw [Finset.sum_comm]
  have hswap2 : ∀ p ∈ P,
      ∑ s ∈ S, ∑ q ∈ P,
        (if p ∈ s.primeFactors ∧ q ∈ s.primeFactors then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) =
      ∑ q ∈ P, ∑ s ∈ S,
        (if p ∈ s.primeFactors ∧ q ∈ s.primeFactors then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) :=
    fun _ _ => Finset.sum_comm
  rw [Finset.sum_congr rfl hswap2]
  have hterm : ∀ p ∈ P, ∀ q ∈ P,
      ∑ s ∈ S, (if p ∈ s.primeFactors ∧ q ∈ s.primeFactors then Real.log (p : ℝ) * Real.log (q : ℝ) else 0) ≤
        (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2
          else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) := by
    intro p hp q hq
    have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp
    have hq_prime : q.Prime := Nat.prime_of_mem_primesLE hq
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
    have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
    by_cases hpq : p = q
    · subst hpq
      rw [if_pos rfl]
      have hsub : S.filter (fun s => p ∈ s.primeFactors ∧ p ∈ s.primeFactors) ⊆
          (Finset.Icc 1 (X / p)).image (p * ·) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsS, hmem, _⟩
        have hs_icc := (Finset.mem_filter.mp hsS).1
        rcases Finset.mem_Icc.mp hs_icc with ⟨hs1, hsX⟩
        rcases Nat.dvd_of_mem_primeFactors hmem with ⟨b, rfl⟩
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases b with _ | b; simp at hs1; omega
        · exact (Nat.le_div_iff_mul_le hp_prime.pos).mpr (by linarith)
      have hcard_le : ((S.filter (fun s => p ∈ s.primeFactors ∧ p ∈ s.primeFactors)).card : ℝ) ≤
          (X : ℝ) / (p : ℝ) := by
        have hnat : (S.filter (fun s => p ∈ s.primeFactors ∧ p ∈ s.primeFactors)).card ≤ X / p := by
          calc (S.filter (fun s => p ∈ s.primeFactors ∧ p ∈ s.primeFactors)).card
              ≤ ((Finset.Icc 1 (X / p)).image (p * ·)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (X / p)).card := Finset.card_image_le
            _ = X / p := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have hcast : ((S.filter (fun s => p ∈ s.primeFactors ∧ p ∈ s.primeFactors)).card : ℝ) ≤
            (X / p : ℕ) := by exact_mod_cast hnat
        refine hcast.trans ?_
        rw [le_div_iff₀ (Nat.cast_pos.mpr hp_prime.pos)]
        exact_mod_cast Nat.div_mul_le_self X p
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← sq]
      exact mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    · rw [if_neg hpq]
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_prime hq_prime).mpr hpq
      have hpq_pos : 0 < p * q := mul_pos hp_prime.pos hq_prime.pos
      have hsub : S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors) ⊆
          (Finset.Icc 1 (X / (p * q))).image (p * q * ·) := by
        intro s hs
        rcases Finset.mem_filter.mp hs with ⟨hsS, hmp, hmq⟩
        have hs_icc := (Finset.mem_filter.mp hsS).1
        rcases Finset.mem_Icc.mp hs_icc with ⟨hs1, hsX⟩
        have hdvd : p * q ∣ s := hcop.mul_dvd_of_dvd_of_dvd
          (Nat.dvd_of_mem_primeFactors hmp) (Nat.dvd_of_mem_primeFactors hmq)
        rcases hdvd with ⟨b, rfl⟩
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases b with _ | b; simp at hs1; omega
        · exact (Nat.le_div_iff_mul_le hpq_pos).mpr (by linarith)
      have hcard_le : ((S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors)).card : ℝ) ≤
          (X : ℝ) / ((p : ℝ) * (q : ℝ)) := by
        have hnat : (S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors)).card ≤ X / (p * q) := by
          calc (S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors)).card
              ≤ ((Finset.Icc 1 (X / (p * q))).image (p * q * ·)).card := Finset.card_le_card hsub
            _ ≤ (Finset.Icc 1 (X / (p * q))).card := Finset.card_image_le
            _ = X / (p * q) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
        have hcast : ((S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors)).card : ℝ) ≤
            (X / (p * q) : ℕ) := by exact_mod_cast hnat
        refine hcast.trans ?_
        rw [le_div_iff₀ (mul_pos (Nat.cast_pos.mpr hp_prime.pos) (Nat.cast_pos.mpr hq_prime.pos))]
        exact_mod_cast Nat.div_mul_le_self X (p * q)
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      calc ((S.filter (fun s => p ∈ s.primeFactors ∧ q ∈ s.primeFactors)).card : ℝ) *
            (Real.log (p : ℝ) * Real.log (q : ℝ))
          ≤ ((X : ℝ) / ((p : ℝ) * (q : ℝ))) * (Real.log (p : ℝ) * Real.log (q : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard_le (mul_nonneg hlogp_nn hlogq_nn)
        _ = (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) := by ring
  have hsum_split : ∑ p ∈ P, ∑ q ∈ P,
      (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2
        else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) ≤
      ∑ p ∈ P, (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 +
        ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) := by
    have hdiag : ∑ p ∈ P, ∑ q ∈ P,
        (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 else 0) ≤
        ∑ p ∈ P, (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 := by
      refine Finset.sum_le_sum fun p hp => ?_
      simp [Finset.sum_ite_eq, hp]
    have hoff : ∑ p ∈ P, ∑ q ∈ P,
        (if p = q then (0 : ℝ)
          else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) ≤
        ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) := by
      refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
      split_ifs
      · positivity
      · exact le_rfl
    have hite : ∀ p q : ℕ,
        (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2
          else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) =
        (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 else 0) +
        (if p = q then (0 : ℝ)
          else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) := by
      intro p q; split_ifs <;> ring
    simp_rw [hite, Finset.sum_add_distrib]
    exact add_le_add hdiag hoff
  have hdiag_le : ∑ p ∈ P, (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤
      (X : ℝ) * Real.log (y : ℝ) * My := by
    have h1 : ∑ p ∈ P, (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 ≤
        ∑ p ∈ P, (X : ℝ) * Real.log (y : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by
      refine Finset.sum_le_sum fun p hp => ?_
      have hp_le : p ≤ y := Nat.le_of_mem_primesLE hp
      have hp_pos : (0 : ℝ) < p := by exact_mod_cast (Nat.prime_of_mem_primesLE hp).pos
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (y : ℝ) :=
        Real.log_le_log hp_pos (by exact_mod_cast hp_le)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_natCast_nonneg p
      calc (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2
          = (X : ℝ) * Real.log (p : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ ≤ (X : ℝ) * Real.log (y : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) := by gcongr
    refine h1.trans_eq ?_
    rw [← Finset.mul_sum]
  have hoff_eq : ∑ p ∈ P, ∑ q ∈ P,
      (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) = (X : ℝ) * My ^ 2 := by
    have hrew : ∀ p q : ℕ,
        (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) =
        (X : ℝ) * ((Real.log (p : ℝ) / (p : ℝ)) * (Real.log (q : ℝ) / (q : ℝ))) := fun p q => by ring
    simp_rw [hrew, ← Finset.mul_sum, ← Finset.sum_mul, ← sq]
    rfl
  calc ∑ p ∈ P, ∑ q ∈ P, ∑ s ∈ S,
          (if p ∈ s.primeFactors ∧ q ∈ s.primeFactors then Real.log (p : ℝ) * Real.log (q : ℝ) else 0)
      ≤ ∑ p ∈ P, ∑ q ∈ P,
          (if p = q then (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2
            else (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ)) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq => hterm p hp q hq
    _ ≤ ∑ p ∈ P, (X : ℝ) / (p : ℝ) * (Real.log (p : ℝ)) ^ 2 +
          ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * (q : ℝ)) * Real.log (p : ℝ) * Real.log (q : ℝ) := hsum_split
    _ ≤ (X : ℝ) * Real.log (y : ℝ) * My + (X : ℝ) * My ^ 2 := add_le_add hdiag_le hoff_eq.le
    _ = (X : ℝ) * (Real.log (y : ℝ) * My + My ^ 2) := by ring

private lemma card_smoothSF_le {X y : ℕ} (hX : 2 ≤ X) (hy : 2 ≤ y) :
    ((SmoothSF X y).card : ℝ) ≤
      (X : ℝ) ^ (1 / 3 : ℝ) +
        9 * (X : ℝ) * (Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
          (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2) / (Real.log (X : ℝ)) ^ 2 := by
  let S_small : Finset ℕ := (SmoothSF X y).filter fun s : ℕ => (s : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ)
  let S_large : Finset ℕ := (SmoothSF X y).filter fun s : ℕ => (X : ℝ) ^ (1 / 3 : ℝ) < (s : ℝ)
  have hsplit : (SmoothSF X y).card = S_small.card + S_large.card := by
    have hS_large_eq : S_large = (SmoothSF X y).filter (fun s : ℕ => ¬ (s : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ)) := by
      ext s; simp only [S_large, Finset.mem_filter, not_le]
    rw [hS_large_eq]
    exact ((SmoothSF X y).card_filter_add_card_filter_not
      (fun s : ℕ => (s : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ))).symm
  have hsmall_le : (S_small.card : ℝ) ≤ (X : ℝ) ^ (1 / 3 : ℝ) := by
    let T := Nat.floor ((X : ℝ) ^ (1 / 3 : ℝ))
    have hsub : S_small ⊆ Finset.Icc 1 T := by
      intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsS, hs_le⟩
      rw [SmoothSF, Finset.mem_filter, Finset.mem_Icc] at hsS
      exact Finset.mem_Icc.mpr ⟨hsS.1.1, Nat.le_floor hs_le⟩
    have hnat : S_small.card ≤ T := (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
    have hcast : (S_small.card : ℝ) ≤ (T : ℝ) := by exact_mod_cast hnat
    exact hcast.trans (Nat.floor_le (by positivity))
  have hX_pos : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlarge_le : (S_large.card : ℝ) ≤
      9 * (X : ℝ) * (Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
        (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2) / (Real.log (X : ℝ)) ^ 2 := by
    have hterm : ∀ s ∈ S_large, ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 2 ≤ (Real.log (s : ℝ)) ^ 2 := by
      intro s hs
      have hgt := (Finset.mem_filter.mp hs).2
      have hlog_ge : (1 / 3 : ℝ) * Real.log (X : ℝ) ≤ Real.log (s : ℝ) := by
        have h1 : Real.log ((X : ℝ) ^ (1 / 3 : ℝ)) ≤ Real.log (s : ℝ) :=
          Real.log_le_log (by positivity) hgt.le
        rwa [Real.log_rpow hX_pos] at h1
      have hnn : 0 ≤ (1 / 3 : ℝ) * Real.log (X : ℝ) := by positivity
      exact pow_le_pow_left₀ hnn hlog_ge 2
    have hsum1 : (S_large.card : ℝ) * ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 2 ≤
        ∑ s ∈ SmoothSF X y, (Real.log (s : ℝ)) ^ 2 := by
      calc (S_large.card : ℝ) * ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 2
          = ∑ _s ∈ S_large, ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ s ∈ S_large, (Real.log (s : ℝ)) ^ 2 := Finset.sum_le_sum hterm
        _ ≤ ∑ s ∈ SmoothSF X y, (Real.log (s : ℝ)) ^ 2 := by
            dsimp only [S_large]
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
    have hsum2 := sum_log_sq_smoothSF (by omega : 1 ≤ X) hy
    have hcomb := hsum1.trans hsum2
    have hden_pos : 0 < ((1 / 3 : ℝ) * Real.log (X : ℝ)) ^ 2 := by positivity
    rw [le_div_iff₀ (sq_pos_of_pos hlogX_pos)]
    linarith
  have hcast_eq : ((SmoothSF X y).card : ℝ) = (S_small.card : ℝ) + (S_large.card : ℝ) := by
    exact_mod_cast hsplit
  linarith

private lemma sum_A_inv_eventually_ge (A : Set ℕ) {κ : ℝ} (hκ : 0 < κ)
    (hA_dens : ∀ᶠ Z : ℕ in atTop, κ * (Z : ℝ) ≤ (((Finset.Icc 2 Z).filter (· ∈ A)).card : ℝ)) :
    ∀ᶠ M : ℕ in atTop,
      (κ / 2) * Real.log (M : ℝ) ≤ ∑ a ∈ (Finset.Icc 2 M).filter (· ∈ A), (1 : ℝ) / (a : ℝ) := by
  rw [Filter.eventually_atTop] at hA_dens
  rcases hA_dens with ⟨Z₀', hZ₀'⟩
  let Z₀ := max Z₀' 2
  have hZ₀_ge : 2 ≤ Z₀ := le_max_right _ _
  have h_log : ∀ᶠ M : ℕ in atTop,
      (1 / 2 : ℝ) * Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((Z₀ + 1 : ℕ) : ℝ) := by
    have htend : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop (2 * Real.log ((Z₀ + 1 : ℕ) : ℝ)),
      eventually_ge_atTop 2] with M hM hM2
    have hM_le : Real.log (M : ℝ) ≤ Real.log ((M + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast (by omega : M ≤ M + 1))
    linarith
  filter_upwards [h_log, eventually_ge_atTop Z₀] with M hM_log hMZ₀
  let S := (Finset.Icc 2 M).filter (· ∈ A)
  have hS1 : ∀ a ∈ S, 1 ≤ a := fun a ha => by
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).1; omega
  have hSM : ∀ a ∈ S, a ≤ M := fun a ha => (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
  have heq := sum_mul_inv_eq hS1 hSM (fun _ => (1 : ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at heq
  have h1_nn : 0 ≤ (S.card : ℝ) / (M : ℝ) := by positivity
  have hIco_sub : Finset.Ico Z₀ M ⊆ Finset.Ico 1 M := Finset.Ico_subset_Ico_left (by omega)
  have hsum_nn : ∀ k ∈ Finset.Ico 1 M,
      0 ≤ ((S.filter (· ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    intro k hk
    have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hdiff_nn : 0 ≤ (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
      sub_nonneg.mpr (one_div_le_one_div_of_le hk_pos (by exact_mod_cast (by omega : k ≤ k + 1)))
    exact mul_nonneg (Nat.cast_nonneg _) hdiff_nn
  have htail_ge : κ * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((Z₀ + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico Z₀ M,
        ((S.filter (· ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
    have hterm : ∀ k ∈ Finset.Ico Z₀ M,
        κ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
          ((S.filter (· ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      intro k hk
      rcases Finset.mem_Ico.mp hk with ⟨hkZ, hkM⟩
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hdiff_nn : 0 ≤ (1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hk_pos (by exact_mod_cast (by omega : k ≤ k + 1)))
      have hfilt_eq : S.filter (· ≤ k) = (Finset.Icc 2 k).filter (· ∈ A) := by
        ext a
        simp only [S, Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨⟨ha2, _⟩, haA⟩, hak⟩; exact ⟨⟨ha2, hak⟩, haA⟩
        · rintro ⟨⟨ha2, hak⟩, haA⟩; exact ⟨⟨⟨ha2, hak.trans hkM.le⟩, haA⟩, hak⟩
      have hcard_ge : κ * (k : ℝ) ≤ ((S.filter (· ≤ k)).card : ℝ) := by
        rw [hfilt_eq]
        exact hZ₀' k (le_trans (le_max_left _ _) hkZ)
      have hmul := mul_le_mul_of_nonneg_right hcard_ge hdiff_nn
      have heq_k : κ * (k : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) =
          κ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
        push_cast; field_simp; ring
      exact heq_k.symm.trans_le hmul
    calc κ * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((Z₀ + 1 : ℕ) : ℝ))
        ≤ κ * ∑ k ∈ Finset.Ico Z₀ M, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left (log_diff_le_sum_Ico_inv_succ hMZ₀) hκ.le
      _ = ∑ k ∈ Finset.Ico Z₀ M, κ * ((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := Finset.mul_sum ..
      _ ≤ ∑ k ∈ Finset.Ico Z₀ M, _ := Finset.sum_le_sum hterm
  have hsum_sub : ∑ k ∈ Finset.Ico Z₀ M,
      ((S.filter (· ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤
      ∑ k ∈ Finset.Ico 1 M,
        ((S.filter (· ≤ k)).card : ℝ) * ((1 : ℝ) / (k : ℝ) - (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun k hk _ => hsum_nn k hk
  calc (κ / 2) * Real.log (M : ℝ) = κ * ((1 / 2 : ℝ) * Real.log (M : ℝ)) := by ring
    _ ≤ κ * (Real.log ((M + 1 : ℕ) : ℝ) - Real.log ((Z₀ + 1 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hM_log hκ.le
    _ ≤ ∑ k ∈ Finset.Ico Z₀ M, _ := htail_ge
    _ ≤ ∑ k ∈ Finset.Ico 1 M, _ := hsum_sub
    _ ≤ (S.card : ℝ) / (M : ℝ) + ∑ k ∈ Finset.Ico 1 M, _ := le_add_of_nonneg_left h1_nn
    _ = ∑ a ∈ S, (1 : ℝ) / (a : ℝ) := heq.symm

private lemma goodProd_eventually_ge (A : Set ℕ) (_hA2 : ∀ a ∈ A, 2 ≤ a) {κ : ℝ} (hκ : 0 < κ)
    (hA_dens : ∀ᶠ Z : ℕ in atTop, κ * (Z : ℝ) ≤ (((Finset.Icc 2 Z).filter (· ∈ A)).card : ℝ))
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ 1 / 100) :
    ∀ᶠ n : ℕ in atTop,
      (κ * Real.log 2 / 32) * ε * (n : ℝ) ≤
        (((Finset.Icc 1 n).filter fun m =>
          ∃ a p : ℕ, a ∈ A ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧
            (n : ℝ) ^ (1 - ε / 2) < (p : ℝ)).card : ℝ) := by
  have hlog_o : Real.log =o[atTop] (fun x : ℝ => x ^ (ε / 6 : ℝ)) :=
    isLittleO_log_rpow_atTop (by positivity)
  have hlog1_o : (fun x : ℝ => Real.log (x + 1)) =o[atTop] (fun x : ℝ => x) := by
    have hcomp := (isLittleO_log_rpow_atTop one_pos).comp_tendsto
      (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_id)
    have hO : (fun x : ℝ => (x + 1) ^ (1 : ℝ)) =O[atTop] (fun x : ℝ => x) := by
      refine Asymptotics.IsBigO.of_bound 2 ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      simp only [Real.rpow_one, Real.norm_of_nonneg (by linarith : 0 ≤ x + 1),
        Real.norm_of_nonneg (by linarith : 0 ≤ x)]
      linarith
    exact hcomp.trans_isBigO hO
  have hX_log1 : ∀ᶠ X : ℝ in atTop, Real.log (X + 1) ≤ (Real.log 2 / 4) * X := by
    have he := hlog1_o.bound (by positivity : 0 < Real.log 2 / 4)
    filter_upwards [he, eventually_ge_atTop (1 : ℝ)] with X hX hX1
    have := le_trans (le_abs_self _) hX
    simpa [Real.norm_of_nonneg (by linarith : 0 ≤ X)] using this
  rw [Filter.eventually_atTop] at hX_log1
  rcases hX_log1 with ⟨X₀', hX₀'⟩
  let X₀ := max X₀' 4
  have hn_log : ∀ᶠ n : ℕ in atTop, Real.log (n : ℝ) ≤ (Real.log 2 / 8) * (n : ℝ) ^ (ε / 6 : ℝ) := by
    have h1 := tendsto_natCast_atTop_atTop.eventually (hlog_o.bound (by positivity : 0 < Real.log 2 / 8))
    filter_upwards [h1, eventually_ge_atTop 2] with n hn _
    have := le_trans (le_abs_self _) hn
    simpa [Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ) ^ (ε / 6 : ℝ))] using this
  have hn_X0 : ∀ᶠ n : ℕ in atTop, X₀ ≤ (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ε / 3 : ℝ) := by
    have htend : Tendsto (fun n : ℕ => (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ε / 3 : ℝ)) atTop atTop :=
      ((tendsto_rpow_atTop (by linarith : 0 < 1 - ε / 3)).comp tendsto_natCast_atTop_atTop).const_mul_atTop
        (by norm_num)
    exact htend.eventually_ge_atTop X₀
  have hMa_tend : Tendsto (fun n : ℕ => Nat.floor ((n : ℝ) ^ (ε / 3 : ℝ))) atTop atTop :=
    tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  have h_sumA := hMa_tend.eventually (sum_A_inv_eventually_ge A hκ hA_dens)
  have h_Ma_ge : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ε / 4 : ℝ) ≤ (Nat.floor ((n : ℝ) ^ (ε / 3 : ℝ)) : ℝ) := by
    have htend2 : Tendsto (fun n : ℕ => (n : ℝ) ^ (ε / 12 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend2.eventually_ge_atTop 2, eventually_ge_atTop 4] with n hn2 hn4
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hpow_ge : 2 * (n : ℝ) ^ (ε / 4 : ℝ) ≤ (n : ℝ) ^ (ε / 3 : ℝ) := by
      calc 2 * (n : ℝ) ^ (ε / 4 : ℝ) ≤ (n : ℝ) ^ (ε / 12 : ℝ) * (n : ℝ) ^ (ε / 4 : ℝ) := by
            gcongr
        _ = (n : ℝ) ^ (ε / 3 : ℝ) := by
            rw [← Real.rpow_add hn_pos]; congr 1; ring
    have hfl := Nat.sub_one_lt_floor ((n : ℝ) ^ (ε / 3 : ℝ))
    have h1_le : (1 : ℝ) ≤ (n : ℝ) ^ (ε / 4 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    linarith
  have h_gap : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (ε / 3 : ℝ) + 1 ≤ (n : ℝ) ^ (1 - ε / 2 : ℝ) := by
    have htend3 : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - 5 * ε / 6 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < 1 - 5 * ε / 6)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend3.eventually_ge_atTop 2, eventually_ge_atTop 4] with n hn2 hn4
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hge1 : 1 ≤ (n : ℝ) ^ (ε / 3 : ℝ) :=
      Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by positivity)
    calc (n : ℝ) ^ (ε / 3 : ℝ) + 1 ≤ 2 * (n : ℝ) ^ (ε / 3 : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ (1 - 5 * ε / 6 : ℝ) * (n : ℝ) ^ (ε / 3 : ℝ) := by gcongr
      _ = (n : ℝ) ^ (1 - ε / 2 : ℝ) := by rw [← Real.rpow_add hn_pos]; congr 1; ring
  filter_upwards [hn_log, hn_X0, h_sumA, h_Ma_ge, h_gap, eventually_ge_atTop 16]
    with n hn_log hn_X0 h_sumA h_Ma_ge h_gap hn16
  let M_a := Nat.floor ((n : ℝ) ^ (ε / 3 : ℝ))
  let L := Nat.floor ((n : ℝ) ^ (1 - ε / 2 : ℝ))
  let A_set := (Finset.Icc 2 M_a).filter (· ∈ A)
  let Pairs := A_set.sigma fun a => (Finset.Ioc L (n / a)).filter Nat.Prime
  let Target := (Finset.Icc 1 n).filter fun m =>
    ∃ a p : ℕ, a ∈ A ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧ (n : ℝ) ^ (1 - ε / 2) < (p : ℝ)
  have h_gt_sqrt : ∀ p : ℕ, L < p → (n : ℝ) ^ (1 / 2 : ℝ) < (p : ℝ) := by
    intro p hp
    have hp_r : (n : ℝ) ^ (1 - ε / 2 : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hp
    have h12_le : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ (1 - ε / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by linarith)
    exact h12_le.trans_lt hp_r
  have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ => x.1 * x.2) (Pairs : Set (Σ _ : ℕ, ℕ)) := by
    intro ⟨a1, p1⟩ h1 ⟨a2, p2⟩ h2 heq
    rw [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_filter,
      Finset.mem_Ioc] at h1 h2
    dsimp only at h1 h2 heq
    have hp1_prime := h1.2.2
    have hp2_prime := h2.2.2
    have hp1_sqrt := h_gt_sqrt p1 h1.2.1.1
    have hp2_sqrt := h_gt_sqrt p2 h2.2.1.1
    have hprod_gt : (n : ℝ) < (p1 : ℝ) * (p2 : ℝ) := by
      have hn_pos_r : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
      have hsq : (n : ℝ) = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
        rw [← Real.rpow_add hn_pos_r]; norm_num
      rw [hsq]
      exact mul_lt_mul' hp1_sqrt.le hp2_sqrt
        (Real.rpow_pos_of_pos hn_pos_r _).le (Nat.cast_pos.mpr hp1_prime.pos)
    have hp_eq : p1 = p2 := by
      by_contra hne
      have hcop := (Nat.coprime_primes hp1_prime hp2_prime).mpr hne
      have hdvd : p1 * p2 ∣ a1 * p1 := hcop.mul_dvd_of_dvd_of_dvd (dvd_mul_left p1 a1)
        (heq ▸ dvd_mul_left p2 a2)
      have ha1_pos : 0 < a1 := by omega
      have hle_n : p1 * p2 ≤ n := (Nat.le_of_dvd (mul_pos ha1_pos hp1_prime.pos) hdvd).trans
        ((Nat.mul_le_mul_left a1 h1.2.1.2).trans (Nat.mul_div_le n a1))
      have hle_nr : (p1 : ℝ) * (p2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle_n
      linarith
    subst hp_eq
    have ha_eq : a1 = a2 := Nat.eq_of_mul_eq_mul_right hp1_prime.pos heq
    subst ha_eq
    rfl
  have him_sub : Pairs.image (fun x : Σ _ : ℕ, ℕ => x.1 * x.2) ⊆ Target := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨⟨a, p⟩, hap, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc,
      Pairs, A_set] at hap
    have ha2 : 2 ≤ a := hap.1.1.1
    have haM : a ≤ M_a := hap.1.1.2
    have haA : a ∈ A := hap.1.2
    have hLp : L < p := hap.2.1.1
    have hp_le : p ≤ n / a := hap.2.1.2
    have hp_prime : p.Prime := hap.2.2
    have hp_gt : (n : ℝ) ^ (1 - ε / 2 : ℝ) < (p : ℝ) := Nat.lt_of_floor_lt hLp
    have hm1 : 1 ≤ a * p := by nlinarith [hp_prime.two_le]
    have hm_le : a * p ≤ n := (Nat.mul_le_mul_left a hp_le).trans (Nat.mul_div_le n a)
    have ha_le_r : (a : ℝ) ≤ (n : ℝ) ^ (ε / 3 : ℝ) :=
      (by exact_mod_cast haM : (a : ℝ) ≤ (M_a : ℝ)).trans (Nat.floor_le (by positivity))
    have ha_lt_p : a + 1 < p := by
      have : ((a + 1 : ℕ) : ℝ) < (p : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, a, p, haA, hp_prime, rfl, ha_lt_p, hp_gt⟩
  have hcard_eq : Pairs.card = (Pairs.image (fun x : Σ _ : ℕ, ℕ => x.1 * x.2)).card :=
    (Finset.card_image_of_injOn hinj).symm
  have hcard_target : (Pairs.card : ℝ) ≤ (Target.card : ℝ) := by
    rw [hcard_eq]
    exact_mod_cast Finset.card_le_card him_sub
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hfib_ge : ∀ a ∈ A_set,
      (Real.log 2 / 4) * (n : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) ≤
        (((Finset.Ioc L (n / a)).filter Nat.Prime).card : ℝ) := by
    intro a ha
    have ha_icc := (Finset.mem_filter.mp ha).1
    have ha2 : 2 ≤ a := (Finset.mem_Icc.mp ha_icc).1
    have haM : a ≤ M_a := (Finset.mem_Icc.mp ha_icc).2
    have ha_pos_r : (0 : ℝ) < a := by exact_mod_cast (by omega : 0 < a)
    have ha_le_r : (a : ℝ) ≤ (n : ℝ) ^ (ε / 3 : ℝ) :=
      (by exact_mod_cast haM : (a : ℝ) ≤ (M_a : ℝ)).trans (Nat.floor_le (by positivity))
    have hdiv_r_ge : (n : ℝ) ^ (1 - ε / 3 : ℝ) ≤ (n : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ ha_pos_r]
      calc (n : ℝ) ^ (1 - ε / 3 : ℝ) * (a : ℝ)
          ≤ (n : ℝ) ^ (1 - ε / 3 : ℝ) * (n : ℝ) ^ (ε / 3 : ℝ) := by gcongr
        _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
    have hX_ge_half : (1 / 2 : ℝ) * (n : ℝ) ^ (1 - ε / 3 : ℝ) ≤ ((n / a : ℕ) : ℝ) := by
      have h4_le_X0 : (4 : ℝ) ≤ X₀ := le_max_right _ _
      have h2_le_div : 2 ≤ (n : ℝ) ^ (1 - ε / 3 : ℝ) := by linarith
      have hsub1 : (n : ℝ) / (a : ℝ) - 1 < ((n / a : ℕ) : ℝ) := by
        have hrem : n < (n / a + 1) * a := by
          have := Nat.lt_div_mul_add (by omega : 0 < a) (a := n); nlinarith
        have hrem_r : (n : ℝ) < ((n / a : ℕ) : ℝ) * (a : ℝ) + (a : ℝ) := by
          have : (n : ℝ) < (((n / a + 1) * a : ℕ) : ℝ) := by exact_mod_cast hrem
          push_cast at this; linarith
        rw [sub_lt_iff_lt_add, div_lt_iff₀ ha_pos_r]
        linarith
      linarith
    have hX_ge_X0 : X₀ ≤ ((n / a : ℕ) : ℝ) := hn_X0.trans hX_ge_half
    have hX_ge4 : 4 ≤ n / a := by
      have h4 : (4 : ℝ) ≤ ((n / a : ℕ) : ℝ) := (le_max_right _ _).trans hX_ge_X0
      exact_mod_cast h4
    have hpi_ge := Chebyshev.pi_ge (n / a)
    have hlogX_le : Real.log ((n / a : ℕ) : ℝ) ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n / a)) (by
        exact_mod_cast (Nat.div_le_self n a))
    have hlogX_pos : 0 < Real.log ((n / a : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (by omega : 1 < n / a))
    have hlogX1 : Real.log (((n / a : ℕ) : ℝ) + 1) ≤ (Real.log 2 / 4) * ((n / a : ℕ) : ℝ) :=
      hX₀' ((n / a : ℕ) : ℝ) (le_trans (le_max_left _ _) hX_ge_X0)
    have hpi_X : (3 * Real.log 2 / 4) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ) ≤
        (Nat.primeCounting (n / a) : ℝ) := by
      have hnum : (3 * Real.log 2 / 4) * ((n / a : ℕ) : ℝ) ≤
          ((n / a : ℕ) : ℝ) * Real.log 2 - Real.log (((n / a : ℕ) : ℝ) + 1) := by linarith
      calc (3 * Real.log 2 / 4) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ)
          ≤ (3 * Real.log 2 / 4) * ((n / a : ℕ) : ℝ) / Real.log ((n / a : ℕ) : ℝ) := by gcongr
        _ ≤ (((n / a : ℕ) : ℝ) * Real.log 2 - Real.log (((n / a : ℕ) : ℝ) + 1)) /
              Real.log ((n / a : ℕ) : ℝ) := by gcongr
        _ ≤ (Nat.primeCounting (n / a) : ℝ) := by
            simpa [Nat.cast_add, Nat.cast_one] using hpi_ge
    have hpiL_le : (Nat.primeCounting L : ℝ) ≤
        (Real.log 2 / 4) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ) := by
      have hL_le : Nat.primeCounting L ≤ L := by
        rw [← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_range]
        have hsub : (Finset.range (L + 1)).filter Nat.Prime ⊆ Finset.Icc 1 L := by
          intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hp_r, hp_p⟩
          exact Finset.mem_Icc.mpr ⟨hp_p.one_le, Nat.lt_succ_iff.mp (Finset.mem_range.mp hp_r)⟩
        exact (Finset.card_le_card hsub).trans (by rw [Nat.card_Icc]; omega)
      have hpiL_r : (Nat.primeCounting L : ℝ) ≤ (n : ℝ) ^ (1 - ε / 2 : ℝ) :=
        (by exact_mod_cast hL_le : (Nat.primeCounting L : ℝ) ≤ (L : ℝ)).trans (Nat.floor_le (by positivity))
      have hpow_mul : (n : ℝ) ^ (1 - ε / 2 : ℝ) * (n : ℝ) ^ (ε / 6 : ℝ) = (n : ℝ) ^ (1 - ε / 3 : ℝ) := by
        rw [← Real.rpow_add hn_pos]; congr 1; ring
      have h1 : (n : ℝ) ^ (1 - ε / 2 : ℝ) * Real.log (n : ℝ) ≤
          (Real.log 2 / 8) * (n : ℝ) ^ (1 - ε / 3 : ℝ) := by
        calc (n : ℝ) ^ (1 - ε / 2 : ℝ) * Real.log (n : ℝ)
            ≤ (n : ℝ) ^ (1 - ε / 2 : ℝ) * ((Real.log 2 / 8) * (n : ℝ) ^ (ε / 6 : ℝ)) := by
              gcongr
          _ = (Real.log 2 / 8) * ((n : ℝ) ^ (1 - ε / 2 : ℝ) * (n : ℝ) ^ (ε / 6 : ℝ)) := by ring
          _ = (Real.log 2 / 8) * (n : ℝ) ^ (1 - ε / 3 : ℝ) := by rw [hpow_mul]
      have h2 : (Real.log 2 / 8) * (n : ℝ) ^ (1 - ε / 3 : ℝ) ≤
          (Real.log 2 / 4) * ((n / a : ℕ) : ℝ) := by
        have hlog2_pos := Real.log_pos (by norm_num : (1 : ℝ) < 2)
        nlinarith [hX_ge_half]
      refine hpiL_r.trans ?_
      rw [le_div_iff₀ hlog_n_pos]
      exact h1.trans h2
    have hcard_diff : (Nat.primeCounting (n / a) : ℝ) - (Nat.primeCounting L : ℝ) ≤
        (((Finset.Ioc L (n / a)).filter Nat.Prime).card : ℝ) := by
      have hset : (Finset.Ioc L (n / a)).filter Nat.Prime =
          Nat.primesLE (n / a) \ Nat.primesLE L := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Nat.mem_primesLE]
        constructor
        · rintro ⟨⟨hp1, hp2⟩, hp3⟩; exact ⟨⟨hp2, hp3⟩, fun h => by omega⟩
        · rintro ⟨⟨hp1, hp2⟩, hnot⟩
          refine ⟨⟨?_, hp1⟩, hp2⟩
          by_contra hle
          exact hnot ⟨not_lt.mp hle, hp2⟩
      have hnat_le : Nat.primeCounting (n / a) - Nat.primeCounting L ≤
          ((Finset.Ioc L (n / a)).filter Nat.Prime).card := by
        rw [hset, ← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
        have hsdiff := Finset.card_sdiff_add_card_inter (Nat.primesLE (n / a)) (Nat.primesLE L)
        have hinter : (Nat.primesLE (n / a) ∩ Nat.primesLE L).card ≤ (Nat.primesLE L).card :=
          Finset.card_le_card Finset.inter_subset_right
        omega
      have hle_L_div : L ≤ n / a := by
        by_contra hlt
        have h1 : n / a ≤ L := by omega
        have hmono_r : (Nat.primeCounting (n / a) : ℝ) ≤ (Nat.primeCounting L : ℝ) := by
          exact_mod_cast Nat.monotone_primeCounting h1
        have hpos_m : 0 < (Real.log 2 / 4) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ) := by
          have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
          positivity
        ring_nf at hpi_X hpiL_le hpos_m
        linarith
      have hmono : Nat.primeCounting L ≤ Nat.primeCounting (n / a) :=
        Nat.monotone_primeCounting hle_L_div
      have hsub_cast : (Nat.primeCounting (n / a) : ℝ) - (Nat.primeCounting L : ℝ) =
          ((Nat.primeCounting (n / a) - Nat.primeCounting L : ℕ) : ℝ) := (Nat.cast_sub hmono).symm
      rw [hsub_cast]
      exact_mod_cast hnat_le
    have hdiv_ge_half : (n : ℝ) / (2 * (a : ℝ)) ≤ ((n / a : ℕ) : ℝ) := by
      have hrem : n < (n / a + 1) * a := by
        have := Nat.lt_div_mul_add (by omega : 0 < a) (a := n); nlinarith
      have h2div : n ≤ 2 * (n / a) * a := by nlinarith
      have h2div_r : (n : ℝ) ≤ 2 * ((n / a : ℕ) : ℝ) * (a : ℝ) := by exact_mod_cast h2div
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hpi_diff : (Real.log 2 / 2) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ) ≤
        (Nat.primeCounting (n / a) : ℝ) - (Nat.primeCounting L : ℝ) := by
      ring_nf at hpi_X hpiL_le ⊢
      linarith
    calc (Real.log 2 / 4) * (n : ℝ) / ((a : ℝ) * Real.log (n : ℝ))
        = (Real.log 2 / 2) * ((n : ℝ) / (2 * (a : ℝ))) / Real.log (n : ℝ) := by ring
      _ ≤ (Real.log 2 / 2) * ((n / a : ℕ) : ℝ) / Real.log (n : ℝ) := by
          gcongr
      _ ≤ (Nat.primeCounting (n / a) : ℝ) - (Nat.primeCounting L : ℝ) := hpi_diff
      _ ≤ (((Finset.Ioc L (n / a)).filter Nat.Prime).card : ℝ) := hcard_diff
  have hPairs_card : (Pairs.card : ℝ) = ∑ a ∈ A_set,
      (((Finset.Ioc L (n / a)).filter Nat.Prime).card : ℝ) := by
    have : Pairs.card = ∑ a ∈ A_set, ((Finset.Ioc L (n / a)).filter Nat.Prime).card :=
      Finset.card_sigma (s := A_set) (t := fun a => (Finset.Ioc L (n / a)).filter Nat.Prime)
    exact_mod_cast this
  have hlog_Ma : (ε / 4 : ℝ) * Real.log (n : ℝ) ≤ Real.log (M_a : ℝ) := by
    have hpow_le : (n : ℝ) ^ (ε / 4 : ℝ) ≤ (M_a : ℝ) := h_Ma_ge
    have hlog := Real.log_le_log (by positivity) hpow_le
    rwa [Real.log_rpow hn_pos] at hlog
  calc (κ * Real.log 2 / 32) * ε * (n : ℝ)
      = ((Real.log 2 / 4) * (n : ℝ) / Real.log (n : ℝ)) * ((κ / 2) * ((ε / 4 : ℝ) * Real.log (n : ℝ))) := by
        field_simp; ring
    _ ≤ ((Real.log 2 / 4) * (n : ℝ) / Real.log (n : ℝ)) * ((κ / 2) * Real.log (M_a : ℝ)) := by
        gcongr
    _ ≤ ((Real.log 2 / 4) * (n : ℝ) / Real.log (n : ℝ)) * (∑ a ∈ A_set, (1 : ℝ) / (a : ℝ)) := by
        gcongr
    _ = ∑ a ∈ A_set, (Real.log 2 / 4) * (n : ℝ) / ((a : ℝ) * Real.log (n : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => by ring
    _ ≤ ∑ a ∈ A_set, (((Finset.Ioc L (n / a)).filter Nat.Prime).card : ℝ) :=
        Finset.sum_le_sum hfib_ge
    _ = (Pairs.card : ℝ) := hPairs_card.symm
    _ ≤ (Target.card : ℝ) := hcard_target

private lemma sum_Ioc_inv_sq_le (A B : ℕ) (hA : 1 ≤ A) :
    ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (A : ℝ) := by
  by_cases hAB : A ≤ B
  · have hsub : ∀ k ∈ Finset.Ioc A B,
        (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) := by
      intro k hk
      rcases Finset.mem_Ioc.mp hk with ⟨hkA, _⟩
      have hk2 : 2 ≤ k := by omega
      have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      rw [hkm1]
      have hk_pos : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hkm_pos : (0 : ℝ) < (k : ℝ) - 1 := by
        have : (1 : ℝ) < k := by exact_mod_cast hk2
        linarith
      rw [div_sub_div _ _ hkm_pos.ne' hk_pos.ne', div_le_div_iff₀ (pow_pos hk_pos 2) (mul_pos hkm_pos hk_pos)]
      nlinarith
    calc ∑ k ∈ Finset.Ioc A B, (1 : ℝ) / (k : ℝ) ^ 2
        ≤ ∑ k ∈ Finset.Ioc A B, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := Finset.sum_le_sum hsub
      _ = ∑ i ∈ Finset.Ico A B, (1 / (i : ℝ) - 1 / ((i + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; rcases Finset.mem_Ioc.mp hk with ⟨h1, h2⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro k1 hk1 k2 hk2 heq
            rcases Finset.mem_Ioc.mp hk1 with ⟨h1, _⟩
            rcases Finset.mem_Ioc.mp hk2 with ⟨h2, _⟩
            omega
          · intro i hi; rcases Finset.mem_Ico.mp hi with ⟨h1, h2⟩
            exact ⟨i + 1, Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk
            rcases Finset.mem_Ioc.mp hk with ⟨h1, _⟩
            rw [show k - 1 + 1 = k by omega]
      _ = 1 / (A : ℝ) - 1 / (B : ℝ) := by
          clear hsub
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ m hm ih =>
            rw [Finset.sum_Ico_succ_top hm, ih]
            ring
      _ ≤ 1 / (A : ℝ) := by
          have hB_nn : (0 : ℝ) ≤ 1 / (B : ℝ) := by positivity
          linarith
  · rw [Finset.Ioc_eq_empty (by omega), Finset.sum_empty]
    positivity

private lemma badSmooth_eventually_le {C_main ε : ℝ} (hC : 0 < C_main)
    (hε_pos : 0 < ε) (_hε_le : ε ≤ 1 / 100) (hε_small : 3888 * ε ^ 2 ≤ (1 / 4) * C_main * ε) :
    ∀ᶠ n : ℕ in atTop,
      (((Finset.Icc 1 n).filter fun u =>
        ¬ ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧ Odd (padicValNat q u)).card : ℝ) ≤
      (3 / 4 : ℝ) * C_main * ε * (n : ℝ) := by
  let R₀ : ℕ := Nat.ceil (4 / (C_main * ε)) + 1
  have hR₀_pos : 0 < R₀ := by omega
  have hR₀_ge : 4 / (C_main * ε) ≤ (R₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (4 / (C_main * ε)) ≤ R₀))
  have hn_y2 : ∀ᶠ n : ℕ in atTop, 2 ≤ Nat.floor ((n : ℝ) ^ (3 * ε : ℝ)) := by
    have htend : Tendsto (fun n : ℕ => Nat.floor ((n : ℝ) ^ (3 * ε : ℝ))) atTop atTop :=
      tendsto_nat_floor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
    exact htend.eventually_ge_atTop 2
  have hn_log1 : ∀ᶠ n : ℕ in atTop, 1 ≤ ε * Real.log (n : ℝ) := by
    have htend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [htend.eventually_ge_atTop (1 / ε)] with n hn
    have h1 := mul_le_mul_of_nonneg_left hn hε_pos.le
    rw [mul_one_div_cancel hε_pos.ne'] at h1
    exact h1
  have hn_n3 : ∀ᶠ n : ℕ in atTop, (R₀ : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) ≤ (1 / 4 : ℝ) * C_main * ε * (n : ℝ) := by
    have htend_23 : Tendsto (fun n : ℕ => (n : ℝ) ^ (2 / 3 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop
    filter_upwards [htend_23.eventually_ge_atTop ((4 * (R₀ : ℝ)) / (C_main * ε)),
      eventually_ge_atTop 1] with n hn hn1
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hmul : (R₀ : ℝ) ≤ (1 / 4 : ℝ) * C_main * ε * (n : ℝ) ^ (2 / 3 : ℝ) := by
      have := mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ (1 / 4 : ℝ) * C_main * ε)
      field_simp at this ⊢
      linarith
    calc (R₀ : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)
        ≤ ((1 / 4 : ℝ) * C_main * ε * (n : ℝ) ^ (2 / 3 : ℝ)) * (n : ℝ) ^ (1 / 3 : ℝ) := by
          gcongr
      _ = (1 / 4 : ℝ) * C_main * ε * ((n : ℝ) ^ (2 / 3 : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ)) := by ring
      _ = (1 / 4 : ℝ) * C_main * ε * (n : ℝ) := by
          rw [← Real.rpow_add hn_pos]; norm_num
  filter_upwards [hn_y2, hn_log1, hn_n3, eventually_ge_atTop (4 * R₀ ^ 4 + 16)]
    with n hn_y2 hn_log1 hn_n3 hn_big
  let y := Nat.floor ((n : ℝ) ^ (3 * ε : ℝ))
  let Bad := (Finset.Icc 1 n).filter fun u =>
    ¬ ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧ Odd (padicValNat q u)
  let Bad_hi := (Finset.Ioc R₀ (Nat.sqrt n)).biUnion fun r =>
    (Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)
  let Bad_lo := (Finset.Icc 1 R₀).biUnion fun r =>
    (SmoothSF (n / r ^ 2) y).image (fun s => s * r ^ 2)
  have hBad_sub : Bad ⊆ Bad_hi ∪ Bad_lo := by
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨hu_icc, hno⟩
    rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hun⟩
    have hu_ne : u ≠ 0 := by omega
    set r := sqPart u
    set s := sfPart u
    have hur : s * r ^ 2 = u := sfPart_mul_sqPart_sq hu_ne
    have hs1 : 1 ≤ s := sfPart_pos u
    have hr1 : 1 ≤ r := sqPart_pos u
    have hr2_le : r ^ 2 ≤ n := by nlinarith
    have hr_sqrt : r ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by nlinarith)
    by_cases hr_le : r ≤ R₀
    · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Icc.mpr ⟨hr1, hr_le⟩,
        Finset.mem_image.mpr ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hs1, ?_⟩,
          squarefree_sfPart u, sfPart_smooth_of_no_large_odd hu_ne hno⟩, hur⟩⟩)
      exact (Nat.le_div_iff_mul_le (pow_pos hr1 2)).mpr (by linarith)
    · refine Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨r, Finset.mem_Ioc.mpr ⟨not_le.mp hr_le, hr_sqrt⟩,
        Finset.mem_filter.mpr ⟨hu_icc, s, by linarith⟩⟩)
  have hBad_hi_le : (Bad_hi.card : ℝ) ≤ (1 / 4 : ℝ) * C_main * ε * (n : ℝ) := by
    have hnat : Bad_hi.card ≤ ∑ r ∈ Finset.Ioc R₀ (Nat.sqrt n),
        ((Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)).card := Finset.card_biUnion_le
    have hterm : ∀ r ∈ Finset.Ioc R₀ (Nat.sqrt n),
        (((Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)).card : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 2 := by
      intro r hr
      have hr_pos : 0 < r := by rcases Finset.mem_Ioc.mp hr with ⟨hR, _⟩; omega
      have hr2_pos : 0 < r ^ 2 := pow_pos hr_pos 2
      have hsub : (Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u) ⊆
          (Finset.Icc 1 (n / r ^ 2)).image (r ^ 2 * ·) := by
        intro u hu
        rcases Finset.mem_filter.mp hu with ⟨hu_icc, b, rfl⟩
        rcases Finset.mem_Icc.mp hu_icc with ⟨hu1, hun⟩
        refine Finset.mem_image.mpr ⟨b, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · rcases b with _ | b; simp at hu1; omega
        · exact (Nat.le_div_iff_mul_le hr2_pos).mpr (by linarith)
      have hcard_r : ((Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)).card ≤ n / r ^ 2 := by
        calc ((Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)).card
            ≤ ((Finset.Icc 1 (n / r ^ 2)).image (r ^ 2 * ·)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (n / r ^ 2)).card := Finset.card_image_le
          _ = n / r ^ 2 := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hcast : (((Finset.Icc 1 n).filter (fun u => r ^ 2 ∣ u)).card : ℝ) ≤ (n / r ^ 2 : ℕ) := by
        exact_mod_cast hcard_r
      refine hcast.trans ?_
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self n (r ^ 2)
    have hcard_r : (Bad_hi.card : ℝ) ≤ ∑ r ∈ Finset.Ioc R₀ (Nat.sqrt n), (n : ℝ) / (r : ℝ) ^ 2 :=
      (by exact_mod_cast hnat : (Bad_hi.card : ℝ) ≤ _).trans (Finset.sum_le_sum hterm)
    have hinv_le : (1 : ℝ) / (R₀ : ℝ) ≤ (1 / 4 : ℝ) * C_main * ε := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr hR₀_pos)]
      have hmul := mul_le_mul_of_nonneg_right hR₀_ge (by positivity : 0 ≤ C_main * ε)
      field_simp at hmul
      linarith
    calc (Bad_hi.card : ℝ)
        ≤ (n : ℝ) * ∑ r ∈ Finset.Ioc R₀ (Nat.sqrt n), (1 : ℝ) / (r : ℝ) ^ 2 := by
          refine hcard_r.trans_eq ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (n : ℝ) * (1 / (R₀ : ℝ)) := by gcongr; exact sum_Ioc_inv_sq_le R₀ (Nat.sqrt n) hR₀_pos
      _ ≤ (n : ℝ) * ((1 / 4 : ℝ) * C_main * ε) := by gcongr
      _ = (1 / 4 : ℝ) * C_main * ε * (n : ℝ) := by ring
  have hBad_lo_le : (Bad_lo.card : ℝ) ≤ (n : ℝ) * (0 : ℝ) +
      ((R₀ : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) + 3888 * ε ^ 2 * (n : ℝ)) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog_n_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hy_le : Real.log (y : ℝ) ≤ 3 * ε * Real.log (n : ℝ) := by
      have hy_r : (y : ℝ) ≤ (n : ℝ) ^ (3 * ε : ℝ) := Nat.floor_le (by positivity)
      have h1 := Real.log_le_log (by exact_mod_cast (by omega : 0 < y)) hy_r
      rwa [Real.log_rpow hn_pos] at h1
    have hMy_le : ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ) ≤ 6 * ε * Real.log (n : ℝ) := by
      have h1 := sum_primesLE_log_div (by omega : 1 ≤ y)
      have h2 : 1 + Real.log (y : ℝ) ≤ 4 * ε * Real.log (n : ℝ) := by linarith
      have h3 : Real.log 4 * (1 + Real.log (y : ℝ)) ≤ Real.log 4 * (4 * ε * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (Real.log_nonneg (by norm_num))
      have h4 : Real.log 4 * (4 * ε * Real.log (n : ℝ)) = (4 * Real.log 4) * (ε * Real.log (n : ℝ)) := by ring
      have h5 : (4 * Real.log 4) * (ε * Real.log (n : ℝ)) ≤ 6 * (ε * Real.log (n : ℝ)) :=
        mul_le_mul_of_nonneg_right four_mul_log_four_lt_six.le (by positivity)
      linarith
    have hfib_le : ∀ r ∈ Finset.Icc 1 R₀,
        ((SmoothSF (n / r ^ 2) y).card : ℝ) ≤
          (n : ℝ) ^ (1 / 3 : ℝ) + 1944 * ε ^ 2 * (n : ℝ) / (r : ℝ) ^ 2 := by
      intro r hr
      rcases Finset.mem_Icc.mp hr with ⟨hr1, hrR⟩
      have hr2_pos : 0 < r ^ 2 := pow_pos hr1 2
      have hX_ge_2 : 2 ≤ n / r ^ 2 := by
        have h1 : r ^ 2 ≤ R₀ ^ 2 := Nat.pow_le_pow_left hrR 2
        have h2 : 2 * r ^ 2 ≤ n := by nlinarith
        exact (Nat.le_div_iff_mul_le hr2_pos).mpr h2
      have hX_sqrt : (n : ℝ) ^ (1 / 2 : ℝ) ≤ ((n / r ^ 2 : ℕ) : ℝ) := by
        have hr_r : (r : ℝ) ≤ R₀ := by exact_mod_cast hrR
        have hX_div : (n : ℝ) / (r : ℝ) ^ 2 - 1 < ((n / r ^ 2 : ℕ) : ℝ) := by
          have hrem : n < (n / r ^ 2 + 1) * r ^ 2 := by
            have := Nat.lt_div_mul_add hr2_pos (a := n); nlinarith
          have hrem_r : (n : ℝ) < ((n / r ^ 2 : ℕ) : ℝ) * (r : ℝ) ^ 2 + (r : ℝ) ^ 2 := by
            have : (n : ℝ) < (((n / r ^ 2 + 1) * r ^ 2 : ℕ) : ℝ) := by exact_mod_cast hrem
            push_cast at this; linarith
          rw [sub_lt_iff_lt_add, div_lt_iff₀ (by positivity)]
          linarith
        have hn_4R4 : 4 * (R₀ : ℝ) ^ 4 ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 * R₀ ^ 4 ≤ n)
        have hn_sqrt_ge : 2 * (R₀ : ℝ) ^ 2 ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
          have h4 : (2 * (R₀ : ℝ) ^ 2) ^ (2 : ℝ) ≤ (n : ℝ) := by
            rw [Real.rpow_ofNat]; linarith
          calc 2 * (R₀ : ℝ) ^ 2 = ((2 * (R₀ : ℝ) ^ 2) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                rw [← Real.rpow_mul (by positivity)]; norm_num
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
        have hr2_le_R2 : (r : ℝ) ^ 2 ≤ (R₀ : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hr_r 2
        have hstep1 : 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ 2 ≤ (n : ℝ) := by
          calc 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (r : ℝ) ^ 2
              ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) * (R₀ : ℝ) ^ 2 := by gcongr
            _ = (n : ℝ) ^ (1 / 2 : ℝ) * (2 * (R₀ : ℝ) ^ 2) := by ring
            _ ≤ (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by gcongr
            _ = (n : ℝ) := by rw [← Real.rpow_add hn_pos]; norm_num
        have hstep2 : 2 * (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 2 :=
          (le_div_iff₀ (by positivity)).mpr hstep1
        have h1_le_sqrt : (1 : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) :=
          Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
        linarith
      have hlogX_ge : (1 / 2 : ℝ) * Real.log (n : ℝ) ≤ Real.log ((n / r ^ 2 : ℕ) : ℝ) := by
        have h1 := Real.log_le_log (by positivity) hX_sqrt
        rwa [Real.log_rpow hn_pos] at h1
      have hX_le_n : ((n / r ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.div_le_self n (r ^ 2)
      have hX_le_div : ((n / r ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) / (r : ℝ) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast Nat.div_mul_le_self n (r ^ 2)
      have hX13_le : ((n / r ^ 2 : ℕ) : ℝ) ^ (1 / 3 : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hX_le_n (by norm_num)
      have hMy_nn : 0 ≤ ∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ) :=
        Finset.sum_nonneg fun p _ => div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hprod_le : Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
          (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤
          54 * ε ^ 2 * (Real.log (n : ℝ)) ^ 2 := by
        have h1 : Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ≤
            (3 * ε * Real.log (n : ℝ)) * (6 * ε * Real.log (n : ℝ)) :=
          mul_le_mul hy_le hMy_le hMy_nn (by positivity)
        have h2 : (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2 ≤
            (6 * ε * Real.log (n : ℝ)) ^ 2 := pow_le_pow_left₀ hMy_nn hMy_le 2
        linarith
      have hden_ge : (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 ≤ (Real.log ((n / r ^ 2 : ℕ) : ℝ)) ^ 2 := by
        calc (1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2 = ((1 / 2 : ℝ) * Real.log (n : ℝ)) ^ 2 := by ring
          _ ≤ (Real.log ((n / r ^ 2 : ℕ) : ℝ)) ^ 2 := pow_le_pow_left₀ (by positivity) hlogX_ge 2
      have hcard_sf := card_smoothSF_le hX_ge_2 hn_y2
      have hnum_le : 9 * ((n / r ^ 2 : ℕ) : ℝ) *
            (Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
              (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2) ≤
          9 * ((n : ℝ) / (r : ℝ) ^ 2) * (54 * ε ^ 2 * (Real.log (n : ℝ)) ^ 2) := by
        gcongr
      have hfrac_le : 9 * ((n / r ^ 2 : ℕ) : ℝ) *
            (Real.log (y : ℝ) * (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) +
              (∑ p ∈ Nat.primesLE y, Real.log (p : ℝ) / (p : ℝ)) ^ 2) /
            (Real.log ((n / r ^ 2 : ℕ) : ℝ)) ^ 2 ≤
          1944 * ε ^ 2 * (n : ℝ) / (r : ℝ) ^ 2 := by
        calc _ ≤ (9 * ((n : ℝ) / (r : ℝ) ^ 2) * (54 * ε ^ 2 * (Real.log (n : ℝ)) ^ 2)) /
                ((1 / 4 : ℝ) * (Real.log (n : ℝ)) ^ 2) := by
              gcongr
          _ = 1944 * ε ^ 2 * (n : ℝ) / (r : ℝ) ^ 2 := by
              field_simp [hlog_n_pos.ne']; ring
      linarith
    have hnat : Bad_lo.card ≤ ∑ r ∈ Finset.Icc 1 R₀,
        ((SmoothSF (n / r ^ 2) y).image (fun s => s * r ^ 2)).card := Finset.card_biUnion_le
    have hcard_r : (Bad_lo.card : ℝ) ≤ ∑ r ∈ Finset.Icc 1 R₀, ((SmoothSF (n / r ^ 2) y).card : ℝ) := by
      have hnat2 : Bad_lo.card ≤ ∑ r ∈ Finset.Icc 1 R₀, (SmoothSF (n / r ^ 2) y).card :=
        hnat.trans (Finset.sum_le_sum fun _ _ => Finset.card_image_le)
      exact_mod_cast hnat2
    have hsum_inv2 : ∑ r ∈ Finset.Icc 1 R₀, (1 : ℝ) / (r : ℝ) ^ 2 ≤ 2 := by
      have hpart : Finset.Icc 1 R₀ = insert 1 (Finset.Ioc 1 R₀) := by
        ext r; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
      rw [hpart, Finset.sum_insert (by simp)]
      have hrest := sum_Ioc_inv_sq_le 1 R₀ le_rfl
      norm_num at hrest ⊢
      linarith
    calc (Bad_lo.card : ℝ)
        ≤ ∑ r ∈ Finset.Icc 1 R₀, ((n : ℝ) ^ (1 / 3 : ℝ) + 1944 * ε ^ 2 * (n : ℝ) / (r : ℝ) ^ 2) :=
          hcard_r.trans (Finset.sum_le_sum hfib_le)
      _ = ((Finset.Icc 1 R₀).card : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) +
            1944 * ε ^ 2 * (n : ℝ) * ∑ r ∈ Finset.Icc 1 R₀, (1 : ℝ) / (r : ℝ) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun r _ => by ring
      _ ≤ (R₀ : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) + 1944 * ε ^ 2 * (n : ℝ) * 2 := by
          rw [Nat.card_Icc, Nat.add_sub_cancel]
          gcongr
      _ = (n : ℝ) * 0 + ((R₀ : ℝ) * (n : ℝ) ^ (1 / 3 : ℝ) + 3888 * ε ^ 2 * (n : ℝ)) := by ring
  have hBad_card : (Bad.card : ℝ) ≤ (Bad_hi.card : ℝ) + (Bad_lo.card : ℝ) := by
    have : Bad.card ≤ Bad_hi.card + Bad_lo.card :=
      (Finset.card_le_card hBad_sub).trans (Finset.card_union_le _ _)
    exact_mod_cast this
  nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]

private theorem h2_proof : H2 := by
  intro A hA2 ⟨κ, hκ, hA_dens⟩
  let C_main : ℝ := κ * Real.log 2 / 32
  have hC_pos : 0 < C_main := by positivity
  let ε₀ : ℝ := min (1 / 100) (C_main / 16000)
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  refine ⟨ε₀, hε₀_pos, fun ε hε_pos hε_le => ?_⟩
  have hε_100 : ε ≤ 1 / 100 := hε_le.trans (min_le_left _ _)
  have hε_C : ε ≤ C_main / 16000 := hε_le.trans (min_le_right _ _)
  have hε_small : 3888 * ε ^ 2 ≤ (1 / 4) * C_main * ε := by
    nlinarith
  refine ⟨(1 / 4 : ℝ) * C_main * ε, by positivity, ?_⟩
  filter_upwards [goodProd_eventually_ge A hA2 hκ hA_dens hε_pos hε_100,
    badSmooth_eventually_le hC_pos hε_pos hε_100 hε_small, eventually_ge_atTop 4]
    with n hGood_ge hBad_le _
  let GoodProd := (Finset.Icc 1 n).filter fun m =>
    ∃ a p : ℕ, a ∈ A ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧ (n : ℝ) ^ (1 - ε / 2) < (p : ℝ)
  let Bad := (Finset.Icc 1 n).filter fun u =>
    ¬ ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧ Odd (padicValNat q u)
  let Target := (Finset.Icc 1 n).filter fun m =>
    ∃ a p : ℕ, a ∈ A ∧ p.Prime ∧ m = a * p ∧ a + 1 < p ∧ (n : ℝ) ^ (1 - ε / 2) < (p : ℝ) ∧
      ∃ q : ℕ, q.Prime ∧ (n : ℝ) ^ (3 * ε) < (q : ℝ) ∧ Odd (padicValNat q (m - 1))
  have hsub : GoodProd \ (Bad.image (· + 1)) ⊆ Target := by
    intro m hm
    rcases Finset.mem_sdiff.mp hm with ⟨hmG, hmNot⟩
    rcases Finset.mem_filter.mp hmG with ⟨hm_icc, a, p, haA, hp_prime, rfl, hap, hp_gt⟩
    refine Finset.mem_filter.mpr ⟨hm_icc, a, p, haA, hp_prime, rfl, hap, hp_gt, ?_⟩
    by_contra hno
    have ha2 : 2 ≤ a := hA2 a haA
    have hm4 : 4 ≤ a * p := by nlinarith [hp_prime.two_le]
    have hm1_icc : a * p - 1 ∈ Finset.Icc 1 n := by
      have hm_le := (Finset.mem_Icc.mp hm_icc).2
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hm1_bad : a * p - 1 ∈ Bad := Finset.mem_filter.mpr ⟨hm1_icc, hno⟩
    exact hmNot (Finset.mem_image.mpr ⟨a * p - 1, hm1_bad, by omega⟩)
  have hcard_1 : GoodProd.card ≤ Target.card + Bad.card := by
    have h1 := Finset.card_le_card_sdiff_add_card (s := GoodProd) (t := Bad.image (· + 1))
    have h2 : (GoodProd \ Bad.image (· + 1)).card ≤ Target.card := Finset.card_le_card hsub
    have h3 : (Bad.image (· + 1)).card ≤ Bad.card := Finset.card_image_le
    omega
  have hcard_r : (GoodProd.card : ℝ) ≤ (Target.card : ℝ) + (Bad.card : ℝ) := by exact_mod_cast hcard_1
  change C_main * ε * (n : ℝ) ≤ (GoodProd.card : ℝ) at hGood_ge
  change (Bad.card : ℝ) ≤ (3 / 4 : ℝ) * C_main * ε * (n : ℝ) at hBad_le
  change (1 / 4 : ℝ) * C_main * ε * (n : ℝ) ≤ (Target.card : ℝ)
  linarith

end OMA.R_erdos_374_R1

theorem OMA.solution : OMA.R_erdos_374_R1.H2 :=
  OMA.R_erdos_374_R1.h2_proof
