import OMAReductions.R_Erdos288_erdos_288_R3_H2_R4_H2_R1
import Mathlib

/-!
# A prime in (x, 6x/5] for x ≥ 25

The factorial estimates, Chebyshev identity and prime chain argument are adapted from
`reductions/Erdos699.erdos_699.R3.lean` by @goldjoshua81-dev, based on work by
@TheLittleOne1234. We keep the terms with floor quotients 7 through 9 as well as
1 through 5 in the lower estimate for the Chebyshev combination. This yields an
upper bound on ψ with leading coefficient 1.17 A, compared with A in the lower
bound. For x below 2^26 a chain of primes covers the range by trial division.
-/

section
open Real Finset ArithmeticFunction

namespace OMA.E288PrimeInterval

/-- `T N = log N!`. -/
private noncomputable def T (N : ℕ) : ℝ := Real.log (N.factorial : ℝ)

/-- `S N = ψ(N) = ∑_{0 < n ≤ N} Λ n`. -/
private noncomputable def S (N : ℕ) : ℝ := ∑ n ∈ Ioc 0 N, Λ n

theorem psi_nat (N : ℕ) : Chebyshev.psi N = S N := by
  simp [Chebyshev.psi, S]

theorem divisors_eq_filter (m : ℕ) (hm : m ≠ 0) :
    m.divisors = (Ioc 0 m).filter (· ∣ m) := by
  ext d
  simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨h, -⟩
    exact ⟨⟨Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero hm), Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h⟩, h⟩
  · rintro ⟨-, h⟩
    exact ⟨h, hm⟩

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * ((N / n : ℕ) : ℝ) := by
  induction N with
  | zero => simp [T]
  | succ N ih =>
    have h1 : T (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) + T N := by
      simp only [T, Nat.factorial_succ, Nat.cast_mul]
      rw [Real.log_mul (by positivity) (by positivity)]
    have h2 : ∀ n ∈ Ioc 0 (N + 1), Λ n * (((N + 1) / n : ℕ) : ℝ)
        = Λ n * ((N / n : ℕ) : ℝ) + (if n ∣ N + 1 then Λ n else 0) := by
      intro n _
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> ring
    rw [h1, ih, Finset.sum_congr rfl h2, Finset.sum_add_distrib, ← Finset.sum_filter,
      ← divisors_eq_filter (N + 1) (Nat.succ_ne_zero N), ArithmeticFunction.vonMangoldt_sum,
      Finset.sum_Ioc_succ_top (Nat.zero_le N), Nat.div_eq_of_lt (Nat.lt_succ_self N)]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    ring

theorem T_div (N d : ℕ) (_hd : 0 < d) :
    T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (((N / n) / d : ℕ) : ℝ) := by
  rw [T_eq]
  have hc : ∀ n, (N / d) / n = (N / n) / d := by
    intro n; rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm]
  simp_rw [hc]
  apply Finset.sum_subset
  · intro n hn
    simp only [Finset.mem_Ioc] at hn ⊢
    exact ⟨hn.1, le_trans hn.2 (Nat.div_le_self N d)⟩
  · intro n hn hn'
    simp only [Finset.mem_Ioc, not_and, not_le] at hn hn'
    have : N / d < n := hn' hn.1
    rw [← hc, Nat.div_eq_of_lt this]
    simp

/-- Chebyshev's weight function. -/
private def fC (k : ℕ) : ℤ := (k : ℤ) - ((k / 2 : ℕ) : ℤ) - ((k / 3 : ℕ) : ℤ) - ((k / 5 : ℕ) : ℤ)
  + ((k / 30 : ℕ) : ℤ)

theorem fC_le_one (k : ℕ) : fC k ≤ 1 := by unfold fC; omega
theorem fC_cast (k : ℕ) : ((fC k : ℤ) : ℝ) = (k : ℝ) - ((k / 2 : ℕ) : ℝ) - ((k / 3 : ℕ) : ℝ)
    - ((k / 5 : ℕ) : ℝ) + ((k / 30 : ℕ) : ℝ) := by
  unfold fC
  rw [Int.cast_add, Int.cast_sub, Int.cast_sub, Int.cast_sub, Int.cast_natCast, Int.cast_natCast,
    Int.cast_natCast, Int.cast_natCast, Int.cast_natCast]

/-- Chebyshev's combination. -/
private noncomputable def C (N : ℕ) : ℝ := T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30)

theorem C_eq (N : ℕ) : C N = ∑ n ∈ Ioc 0 N, Λ n * (fC (N / n) : ℝ) := by
  rw [C, T_eq N, T_div N 2 (by norm_num), T_div N 3 (by norm_num), T_div N 5 (by norm_num),
    T_div N 30 (by norm_num), ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro n _
  rw [fC_cast]
  simp only [Nat.div_div_eq_div_mul]
  ring

theorem C_le_S (N : ℕ) : C N ≤ S N := by
  rw [C_eq, S]
  apply Finset.sum_le_sum
  intro n _
  have h1 : (fC (N / n) : ℝ) ≤ 1 := by exact_mod_cast fC_le_one (N / n)
  have h2 : 0 ≤ Λ n := vonMangoldt_nonneg
  nlinarith

theorem sum_split (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc a c, f n = ∑ n ∈ Ioc a b, f n + ∑ n ∈ Ioc b c, f n :=
  (Finset.sum_Ioc_consecutive f hab hbc).symm

theorem S_sub (a b : ℕ) (hab : a ≤ b) : S b - S a = ∑ n ∈ Ioc a b, Λ n := by
  rw [S, S, sum_split 0 a b (Nat.zero_le a) hab]; ring

/-- `g y = y log y - y`. -/
private noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

/-- Tangent-line inequality for the convex function `g`. -/
theorem g_tangent {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : g a + Real.log a * (b - a) ≤ g b := by
  unfold g
  rcases hb.eq_or_lt with rfl | hb
  · simp; nlinarith [Real.log_le_sub_one_of_pos ha]
  · have h := Real.one_sub_inv_le_log_of_pos (div_pos hb ha)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h
    have h2 : b * (1 - a / b) = b - a := by field_simp
    have h3 : b * (1 - a / b) ≤ b * (Real.log b - Real.log a) := mul_le_mul_of_nonneg_left h hb.le
    nlinarith

theorem g_ge_neg_one (y : ℝ) (hy : 0 ≤ y) : -1 ≤ g y := by
  have := g_tangent (a := 1) one_pos hy
  simp [g] at this ⊢; linarith

theorem T_zero : T 0 = 0 := by simp [T]

theorem T_ge (M : ℕ) : g M ≤ T M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [g, T]
  · have h := Stirling.le_log_factorial_stirling (Nat.pos_iff_ne_zero.mp hM)
    have h1 : 0 ≤ Real.log (M : ℝ) := Real.log_nonneg (by exact_mod_cast hM)
    have h2 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.two_le_pi])
    unfold g T; linarith

theorem T_le (M : ℕ) (hM : 1 ≤ M) : T M ≤ g M + Real.log M / 2 + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add, Stirling.stirlingSeq_one] at h
  rw [Stirling.log_stirlingSeq_formula, Real.log_div (Real.exp_pos 1).ne' (by positivity),
    Real.log_exp, Real.log_sqrt (by norm_num)] at h
  have hk : (0 : ℝ) < (k + 1 : ℕ) := by positivity
  rw [Real.log_mul (by norm_num) hk.ne', Real.log_div hk.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  unfold g T
  push_cast at h ⊢
  linarith

theorem log_nat_mono {m N : ℕ} (h : m ≤ N) : Real.log m ≤ Real.log N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp only [Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg N
  · exact Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast h)

theorem T_div_ge (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    g ((N : ℝ) / d) - Real.log N ≤ T (N / d) := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hyN : y ≤ N := by
    rw [hy]; exact div_le_self (by positivity) (by exact_mod_cast hd)
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hMge : y - 1 < ((N / d : ℕ) : ℝ) := by
    have := Nat.sub_one_lt_floor y
    rwa [hy, Nat.floor_div_eq_div] at this
  have ht := g_tangent hy0 (Nat.cast_nonneg (N / d))
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  have key : -Real.log N ≤ Real.log y * (((N / d : ℕ) : ℝ) - y) := by
    rcases le_or_gt 1 y with h1 | h1
    · have hl : 0 ≤ Real.log y := Real.log_nonneg h1
      have hl2 : Real.log y ≤ Real.log N := Real.log_le_log hy0 hyN
      nlinarith
    · have hl : Real.log y < 0 := Real.log_neg hy0 h1
      nlinarith
  have := T_ge (N / d)
  linarith

theorem T_div_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    T (N / d) ≤ g ((N : ℝ) / d) + Real.log N / 2 + 1 := by
  set y : ℝ := (N : ℝ) / d with hy
  have hy0 : 0 < y := by rw [hy]; positivity
  have hMle : ((N / d : ℕ) : ℝ) ≤ y := Nat.cast_div_le
  have hlogN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rcases Nat.eq_zero_or_pos (N / d) with h0 | hpos
  · rw [h0, T_zero]
    have := g_ge_neg_one y hy0.le
    linarith
  · have hM : (0 : ℝ) < ((N / d : ℕ) : ℝ) := by exact_mod_cast hpos
    have ht := g_tangent hM hy0.le
    have hl : 0 ≤ Real.log ((N / d : ℕ) : ℝ) := Real.log_nonneg (by exact_mod_cast hpos)
    have hl2 : Real.log ((N / d : ℕ) : ℝ) ≤ Real.log N := log_nat_mono (Nat.div_le_self N d)
    have h1 := T_le (N / d) hpos
    nlinarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
private noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
  unfold g A
  rw [Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num),
    Real.log_div hN.ne' (by norm_num), Real.log_div hN.ne' (by norm_num), h30]
  ring

theorem C_ge (N : ℕ) (hN : 1 ≤ N) : A * N - 5 / 2 * Real.log N - 3 ≤ C N := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_ge N
  have a2 := T_div_le N 2 hN (by norm_num)
  have a3 := T_div_le N 3 hN (by norm_num)
  have a5 := T_div_le N 5 hN (by norm_num)
  have a30 := T_div_ge N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

/-- Chebyshev's lower bound, explicit: `ψ(N) ≥ A N - (5/2) log N - 3`. -/
theorem S_ge (N : ℕ) : A * N - 5 / 2 * Real.log N - 3 ≤ S N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [S]
  · exact (C_ge N hN).trans (C_le_S N)

theorem sqrt_le_mul (m : ℝ) (N : ℝ) (k : ℝ) (hk : 0 ≤ k) (h : m ≤ k ^ 2 * N) :
    Real.sqrt m ≤ k * Real.sqrt N := by
  rcases le_or_gt 0 N with hN | hN
  · rw [show k * Real.sqrt N = Real.sqrt (k ^ 2 * N) by
      rw [Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq hk]]
    exact Real.sqrt_le_sqrt h
  · have : m ≤ 0 := by nlinarith [sq_nonneg k]
    rw [Real.sqrt_eq_zero'.mpr this]
    exact mul_nonneg hk (Real.sqrt_nonneg _)

theorem cast_div_gt (N d : ℕ) : (N : ℝ) / d - 1 < ((N / d : ℕ) : ℝ) := by
  have := Nat.sub_one_lt_floor ((N : ℝ) / d)
  rwa [Nat.floor_div_eq_div] at this

theorem theta_eq_of_no_prime (N M : ℕ) (hNM : N ≤ M) (h : ∀ p, p.Prime → N < p → M < p) :
    Chebyshev.theta M = Chebyshev.theta N := by
  unfold Chebyshev.theta
  simp only [Nat.floor_natCast]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨h0, hpM⟩, hp⟩
    refine ⟨⟨h0, ?_⟩, hp⟩
    by_contra hc
    push Not at hc
    exact absurd hpM (not_le.mpr (h p hp hc))
  · rintro ⟨⟨h0, hpN⟩, hp⟩
    exact ⟨⟨h0, hpN.trans hNM⟩, hp⟩

theorem run_sum (α β N : ℕ) (h1 : 1 ≤ α) (h2 : α ≤ β) :
    ∑ n ∈ Ioc 0 N, Λ n * (if α ≤ N / n ∧ N / n < β then (1 : ℝ) else 0) = S (N / α) - S (N / β) := by
  rw [S_sub _ _ (Nat.div_le_div_left h2 (by omega))]
  simp_rw [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  · apply Finset.sum_congr _ (fun _ _ => rfl)
    ext n
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hn0, hnN⟩, hα, hβ⟩
      refine ⟨?_, ?_⟩
      · exact (Nat.div_lt_iff_lt_mul (by omega)).mpr
          (by have := (Nat.div_lt_iff_lt_mul hn0).mp hβ; linarith)
      · exact (Nat.le_div_iff_mul_le (by omega)).mpr
          (by have := (Nat.le_div_iff_mul_le hn0).mp hα; linarith)
    · rintro ⟨hlo, hhi⟩
      have hn0 : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
      have hnN : n ≤ N := hhi.trans (Nat.div_le_self N α)
      refine ⟨⟨hn0, hnN⟩, ?_, ?_⟩
      · exact (Nat.le_div_iff_mul_le hn0).mpr
          (by have := (Nat.le_div_iff_mul_le (by omega)).mp hhi; linarith)
      · exact (Nat.div_lt_iff_lt_mul hn0).mpr
          (by have := (Nat.div_lt_iff_lt_mul (by omega)).mp hlo; linarith)

/-- The weight is nonnegative everywhere and is 1 on both [1,5] and [7,9]. -/
theorem weight_runs (k : ℕ) :
    (if 1 ≤ k ∧ k < 6 then (1 : ℝ) else 0) +
    (if 7 ≤ k ∧ k < 10 then (1 : ℝ) else 0) ≤ (fC k : ℝ) := by
  split_ifs <;> exact_mod_cast (by unfold fC; omega : _ ≤ fC k)

theorem two_runs (N : ℕ) :
    S N - S (N / 6) + (S (N / 7) - S (N / 10)) ≤ C N := by
  have h := run_sum 1 6 N (by decide) (by decide)
  rw [Nat.div_one] at h
  rw [← h, ← run_sum 7 10 N (by decide) (by decide), C_eq, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (weight_runs _) vonMangoldt_nonneg

theorem C_le (N : ℕ) (hN : 1 ≤ N) : C N ≤ A * N + 4 * Real.log N + 2 := by
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have e := g_comb N h0
  have a1 := T_le N hN
  have a2 := T_div_ge N 2 hN (by norm_num)
  have a3 := T_div_ge N 3 hN (by norm_num)
  have a5 := T_div_ge N 5 hN (by norm_num)
  have a30 := T_div_le N 30 hN (by norm_num)
  push_cast at a2 a3 a5 a30
  unfold C
  linarith

theorem A_low : 3 / 5 ≤ A := by
  unfold A
  linarith [Real.log_two_gt_d9, Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5)]

theorem A_high : A ≤ 2 := by
  unfold A
  linarith [Real.log_two_lt_d9, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3),
    Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)]

theorem log_bound (N : ℕ) (hN : 1 ≤ N) (a : ℝ) (ha : 0 < a) :
    Real.log N ≤ 2 * (Real.log a + Real.sqrt N / a - 1) := by
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have h := Real.log_le_sub_one_of_pos (div_pos hs ha)
  rw [Real.log_div hs.ne' ha.ne'] at h
  rw [Real.log_sqrt (by positivity)] at h
  linarith

/-- Retaining the second run gives a leading coefficient smaller than 6A/5.
The induction uses 1 + (1/6 + 1/10) * 1.17 - 1/7 < 1.17. -/
theorem S_le (N : ℕ) : S N ≤ 117 / 100 * (A * N) + 60 * Real.sqrt N := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · simp [S]
    have ha : 0 ≤ A := by linarith [A_low]
    have hn : (0 : ℝ) ≤ N := by positivity
    have h6 : ((N / 6 : ℕ) : ℝ) ≤ (N : ℝ) / 6 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := 6))
    have h10 : ((N / 10 : ℕ) : ℝ) ≤ (N : ℝ) / 10 := by
      simpa using (Nat.cast_div_le (α := ℝ) (m := N) (n := 10))
    have h7 := cast_div_gt N 7
    push_cast at h7
    have hs6 : Real.sqrt (N / 6 : ℕ) ≤ 5 / 12 * Real.sqrt N :=
      sqrt_le_mul _ _ _ (by norm_num) (by linarith only [h6, hn])
    have hs10 : Real.sqrt (N / 10 : ℕ) ≤ 1 / 3 * Real.sqrt N :=
      sqrt_le_mul _ _ _ (by norm_num) (by linarith only [h10, hn])
    have hs : 1 ≤ Real.sqrt N := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    have hl : Real.log N ≤ Real.sqrt N := by
      linarith only [log_bound N hN 2 (by norm_num), Real.log_two_lt_d9]
    have hu6 := ih (N / 6) (by omega)
    have hu10 := ih (N / 10) (by omega)
    have ha7 := mul_le_mul_of_nonneg_left h7.le ha
    linarith only [two_runs N, C_le N hN, hu6, hu10, S_ge (N / 7),
      log_nat_mono (Nat.div_le_self N 7), hs, hl, hs6, hs10,
      mul_le_mul_of_nonneg_left h6 ha, mul_le_mul_of_nonneg_left h10 ha,
      ha7, mul_nonneg ha hn, A_high]

theorem sqrt_bound (N : ℕ) (hN : 67108864 ≤ N) :
    8192 ≤ Real.sqrt N ∧ 8192 * Real.sqrt N ≤ (N : ℝ) := by
  have hn : (67108864 : ℝ) ≤ N := by exact_mod_cast hN
  have h : 8192 ≤ Real.sqrt N := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  exact ⟨h, (mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg _)).trans_eq
    (Real.mul_self_sqrt (by positivity))⟩

theorem theta_lower (M : ℕ) (hM : 67108864 ≤ M) :
    A * M - 6 / 1000 * M ≤ Chebyshev.theta M := by
  obtain ⟨hs, hs'⟩ := sqrt_bound M hM
  have hlog : Real.log 8192 = 13 * Real.log 2 := by
    rw [show (8192 : ℝ) = 2 ^ 13 by norm_num, Real.log_pow]
    norm_num
  have hl : Real.log M ≤ Real.sqrt M / 400 := by
    linarith [log_bound M (by omega) 8192 (by norm_num), Real.log_two_lt_d9]
  have h1 : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have h := Chebyshev.psi_sub_theta_le h1
  rw [psi_nat] at h
  have hp := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg (M : ℝ))
  rw [← mul_div_assoc, Real.mul_self_sqrt (by positivity)] at hp
  linarith [S_ge M]

theorem large (N : ℕ) (hN : 67108864 ≤ N) :
    ∃ p, p.Prime ∧ N < p ∧ 5 * p ≤ 6 * N := by
  by_contra hcon
  push Not at hcon
  set M := 6 * N / 5
  have hNM : N ≤ M := by omega
  have heq := theta_eq_of_no_prime N M hNM (fun p hp hlt => by
    have := hcon p hp hlt
    omega)
  have hu := Chebyshev.theta_le_psi (N : ℝ)
  rw [psi_nat] at hu
  have hl := theta_lower M (hN.trans hNM)
  rw [heq] at hl
  have hn : (67108864 : ℝ) ≤ N := by exact_mod_cast hN
  have hm : (6 : ℝ) * N ≤ 5 * M + 4 := by
    exact_mod_cast (show 6 * N ≤ 5 * M + 4 by omega)
  have hm' : (5 : ℝ) * M ≤ 6 * N := by
    exact_mod_cast (show 5 * M ≤ 6 * N by omega)
  have ha : 0 ≤ A := by linarith [A_low]
  linarith only [hu, hl, S_le N, (sqrt_bound N hN).2, hn, hm',
    mul_le_mul_of_nonneg_left hm ha, A_high,
    mul_le_mul_of_nonneg_right A_low (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]

/-- Generic prime chain with ratio `u / v`. -/
private def chainR (u v : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: t => decide (v * b ≤ u * a) && chainR u v b t

theorem chainR_cover (u v : ℕ) (l : List ℕ) : ∀ a : ℕ, (∀ p ∈ l, p.Prime) → chainR u v a l = true →
    ∀ x, a ≤ x → (∃ p ∈ l, x < p) → ∃ p, p.Prime ∧ x < p ∧ v * p ≤ u * x := by
  induction l with
  | nil => intro a _ _ x _ ⟨p, hp, _⟩; simp at hp
  | cons b t ih =>
    intro a hpr hch x hax hex
    simp only [chainR, Bool.and_eq_true, decide_eq_true_eq] at hch
    by_cases hxb : x < b
    · exact ⟨b, hpr b (by simp), hxb, le_trans hch.1 (Nat.mul_le_mul_left u hax)⟩
    · push Not at hxb
      apply ih b (fun p hp => hpr p (by simp [hp])) hch.2 x hxb
      obtain ⟨p, hp, hxp⟩ := hex
      rcases List.mem_cons.mp hp with rfl | hp
      · omega
      · exact ⟨p, hp, hxp⟩

/-- Check divisors from 2 through k+1. -/
private def checkDivisors (p : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (p % (k + 2) != 0) && checkDivisors p k

theorem checkDivisors_sound (p k : ℕ) (h : checkDivisors p k = true) :
    ∀ m, 2 ≤ m → m ≤ k + 1 → ¬ m ∣ p := by
  induction k with
  | zero => intro m hm hm'; omega
  | succ k ih =>
    simp only [checkDivisors, Bool.and_eq_true, bne_iff_ne] at h
    intro m hm hm' hd
    by_cases e : m = k + 2
    · subst m
      exact h.1 (Nat.mod_eq_zero_of_dvd hd)
    exact ih h.2 m hm (by omega) hd

private def primeB (p : ℕ) : Bool :=
  decide (2 ≤ p) && checkDivisors p (Nat.sqrt p - 1)

theorem primeB_sound {p : ℕ} (h : primeB p = true) : p.Prime := by
  simp only [primeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [Nat.prime_def_le_sqrt]
  exact ⟨h.1, fun m hm hms => checkDivisors_sound p _ h.2 m hm (by omega)⟩

private def witnesses : List ℕ :=
  [29, 31, 37, 43, 47, 53, 61, 73, 83,
   97, 113, 131, 157, 181, 211, 251, 293, 349,
   409, 487, 577, 691, 829, 991, 1187, 1423, 1699,
   2029, 2423, 2903, 3469, 4159, 4987, 5981, 7177, 8609,
   10321, 12379, 14851, 17807, 21347, 25609, 30727, 36871, 44221,
   53051, 63659, 76387, 91639, 109961, 131947, 158329, 189989, 227977,
   273569, 328277, 393931, 472711, 567209, 680633, 816743, 980081, 1176089,
   1411297, 1693553, 2032253, 2438693, 2926421, 3511693, 4214009, 5056781, 6068137,
   7281751, 8738101, 10485721, 12582853, 15099419, 18119291, 21743131, 26091727, 31310047,
   37572053, 45086453, 54103739, 64924481, 77909357]

set_option maxRecDepth 20000 in
theorem witnesses_prime : witnesses.all primeB = true := by decide +kernel

theorem small (x : ℕ) (hx : 25 ≤ x) (h : x < 67108864) :
    ∃ p, p.Prime ∧ x < p ∧ 5 * p ≤ 6 * x :=
  chainR_cover 6 5 witnesses 25
    (fun p hm => primeB_sound (List.all_eq_true.1 witnesses_prime p hm))
    (by decide +kernel) x hx ⟨77909357, by decide +kernel, by omega⟩

end OMA.E288PrimeInterval
end

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R3_H2_R4_H2_R1.H1 := by
  intro x hx
  rcases lt_or_ge x 67108864 with h | h
  · exact OMA.E288PrimeInterval.small x hx h
  · exact OMA.E288PrimeInterval.large x h
