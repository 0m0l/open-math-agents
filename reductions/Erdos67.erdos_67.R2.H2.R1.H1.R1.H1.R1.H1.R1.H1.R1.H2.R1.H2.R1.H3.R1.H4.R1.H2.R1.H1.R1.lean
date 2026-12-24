import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
import Mathlib

open Finset Real MeasureTheory
open scoped Classical ArithmeticFunction.vonMangoldt

/-!
# Reduction of `Erdos67.erdos_67.R2.H2.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H4.R1.H2.R1.H1`
(Standard Quantitative Halász Theorem, Montgomery–Vaughan Theorem 6.2)

We reduce the sharp quantitative Halász theorem
`‖∑_{n ≤ x} h(n)‖ ≤ C * x * (exp (-M) * (M + 1) + 1 / T)` (for `1 ≤ T ≤ log x`)
to two self-contained subgoals:
1. (`H1`) Brun–Titchmarsh prime count in short intervals (Selberg upper-bound sieve):
   `#{p prime : u < p ≤ u + h} ≤ C * h / log h` for `u ≥ 2`, `h ≥ 2`.
2. (`H2`) Integral Halász bound for multiplicative functions supported on `gcd(n, 6) = 1`:
   `∫_{e^2}^x ‖S(y)‖ / y^2 dy ≤ C * log x * (exp (-M) * (M + 1) + 1 / T)`.
-/

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1

/-- Brun–Titchmarsh prime upper bound in short intervals `(u, u + h]`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u h : ℝ, 2 ≤ u → 2 ≤ h →
    (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
      C * h / Real.log h

/-- Integral Halász bound for 1-bounded multiplicative functions vanishing on multiples of 2 or 3. -/
def H2 : Prop :=
  ∃ C x₀ : ℝ, 0 < C ∧ ∀ x T M : ℝ, x₀ ≤ x → 1 ≤ T → T ≤ Real.log x → 0 ≤ M →
    ∀ h : ℕ → ℂ, h 1 = 1 →
    (∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n) →
    (∀ n : ℕ, ‖h n‖ ≤ 1) →
    (∀ n : ℕ, 2 ∣ n ∨ 3 ∣ n → h n = 0) →
    (∀ τ : ℝ, |τ| ≤ T →
      M ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∫ y in Set.Icc (Real.exp 2) x,
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n‖ / y ^ 2 ≤
        C * Real.log x * (Real.exp (-M) * (M + 1) + 1 / T)

/-! ### Part 1: Elementary Chebyshev and Harmonic Bounds -/

lemma prod_primes_Ioc_dvd_choose (m : ℕ) :
    ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
  have hsq : ∀ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ∣ Nat.choose (2 * m) m := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp
    have h1 : p ∣ (2 * m).factorial := hp.2.dvd_factorial.2 hp.1.2
    have h2 : ¬ p ∣ m.factorial := fun h => by
      have := hp.2.dvd_factorial.1 h; omega
    have h3 : Nat.choose (2 * m) m * (m.factorial * m.factorial) = (2 * m).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
      have hsub : 2 * m - m = m := by omega
      rw [hsub] at this
      linarith
    rw [← h3] at h1
    rcases hp.2.dvd_mul.1 h1 with h | h
    · exact h
    · exfalso
      rcases hp.2.dvd_mul.1 h with h' | h' <;> exact h2 h'
  exact Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) hsq

lemma sum_log_primes_Ioc_le (m : ℕ) :
    ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) ≤ (2 * m : ℝ) * Real.log 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have hdvd := prod_primes_Ioc_dvd_choose m
    have hle_nat : ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ Nat.choose (2 * m) m :=
      Nat.le_of_dvd hpos hdvd
    have hchoose_le : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
      have h := Nat.sum_range_choose (2 * m)
      have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans h.le
    have hprod_le : ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast hle_nat.trans hchoose_le
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_pos fun p hp => by
        have := (Finset.mem_filter.mp hp).2.pos
        positivity
    have hlog := Real.log_le_log hprod_pos hprod_le
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.pos; positivity), Real.log_pow] at hlog
    simpa [Nat.cast_mul] using hlog

lemma chebyshev_theta_le (N : ℕ) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) ≤ 4 * (N : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_le : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  suffices ∀ n : ℕ, ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ 4 * Real.log 2 * (n : ℝ) by
    have h := this N
    have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    nlinarith
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n ≤ 1
    · have hempty : (Finset.Icc 1 n).filter Nat.Prime = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false, not_and]
        intro _ hp; have := hp.two_le; omega
      rw [hempty, Finset.sum_empty]
      positivity
    · push_neg at hn
      set m := n / 2 with hm_def
      have hm_lt : m < n := by omega
      have hlog_nonneg : ∀ p : ℕ, 0 ≤ Real.log (p : ℝ) := fun p => by
        by_cases hp0 : p = 0
        · subst hp0; simp
        · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      by_cases heven : Even n
      · have hn2m : n = 2 * m := by rcases heven with ⟨k, rfl⟩; omega
        have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆
            (Finset.Icc 1 m).filter Nat.Prime ∪ (Finset.Ioc m (2 * m)).filter Nat.Prime := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
          by_cases hpm : p ≤ m
          · left; exact ⟨⟨hp.1.1, hpm⟩, hp.2⟩
          · right; exact ⟨⟨by omega, by omega⟩, hp.2⟩
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hlog_nonneg p)
        have h2 : ∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime ∪ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) =
            (∑ p ∈ (Finset.Icc 1 m).filter Nat.Prime, Real.log (p : ℝ)) +
            (∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ)) :=
          Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2 => by
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)
        have hih := ih m hm_lt
        have hioc := sum_log_primes_Ioc_le m
        have hcast : (n : ℝ) = 2 * (m : ℝ) := by exact_mod_cast hn2m
        nlinarith
      · have hn2m1 : n = 2 * m + 1 := by
          rw [Nat.not_even_iff_odd, Nat.odd_iff] at heven; omega
        have hsub : (Finset.Icc 1 n).filter Nat.Prime ⊆
            (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) (2 * (m + 1))).filter Nat.Prime := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc] at hp ⊢
          by_cases hpm : p ≤ m + 1
          · left; exact ⟨⟨hp.1.1, hpm⟩, hp.2⟩
          · right; exact ⟨⟨by omega, by omega⟩, hp.2⟩
        have hm1_lt : m + 1 < n := by omega
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hlog_nonneg p)
        have h2 : ∑ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime ∪ (Finset.Ioc (m + 1) (2 * (m + 1))).filter Nat.Prime, Real.log (p : ℝ) =
            (∑ p ∈ (Finset.Icc 1 (m + 1)).filter Nat.Prime, Real.log (p : ℝ)) +
            (∑ p ∈ (Finset.Ioc (m + 1) (2 * (m + 1))).filter Nat.Prime, Real.log (p : ℝ)) :=
          Finset.sum_union (Finset.disjoint_left.2 fun p h1 h2 => by
            simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega)
        have hih := ih (m + 1) hm1_lt
        have hioc := sum_log_primes_Ioc_le (m + 1)
        have hcast : (n : ℝ) = 2 * (m : ℝ) + 1 := by exact_mod_cast hn2m1
        push_cast at hih hioc
        have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
        nlinarith

lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ≤ Real.log (N : ℝ) + 1 := by
  induction N with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := by omega
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have hih := ih hm1
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hlog : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hm_pos hm1_pos)
      rw [Real.log_div hm_pos.ne' hm1_pos.ne'] at hlog
      have hdiff : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(1 / ((m : ℝ) + 1)) := by
        field_simp [hm1_pos.ne']; ring
      push_cast
      linarith

lemma sum_log_prime_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
      4 * (Real.log (N : ℝ) + 2) := by
  let a : ℕ → ℝ := fun n => if Nat.Prime n then Real.log (n : ℝ) else 0
  let A : ℕ → ℝ := fun k => ∑ n ∈ Finset.Icc 1 k, a n
  have hA_eq : ∀ k : ℕ, A k = ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ) := by
    intro k; simp only [A, a, Finset.sum_filter]
  have hA_le : ∀ k : ℕ, A k ≤ 4 * (k : ℝ) := fun k => by rw [hA_eq]; exact chebyshev_theta_le k
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) =
      ∑ n ∈ Finset.Icc 1 N, a n / (n : ℝ) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun n _ => ?_
    simp only [a]; split_ifs <;> simp
  rw [hsum_eq]
  have habel : ∀ M : ℕ, 1 ≤ M →
      ∑ n ∈ Finset.Icc 1 M, a n / (n : ℝ) =
        A M / (M : ℝ) + ∑ n ∈ Finset.Icc 1 (M - 1), A n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) := by
    intro M hM
    induction M with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; simp [A]
      · have hm1 : 1 ≤ m := by omega
        have hIcc1 : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hIcc2 : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hm1]
        have hAm : A (m + 1) = A m + a (m + 1) := by
          simp only [A]; rw [hIcc1, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]; ring
        have hsub : m + 1 - 1 = m := by omega
        rw [hsub, hIcc2, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hAm]
        push_cast; ring
  rw [habel N hN]
  have h1 : A N / (N : ℝ) ≤ 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < N)]
    exact hA_le N
  have h2 : ∑ n ∈ Finset.Icc 1 (N - 1), A n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1)) ≤
      4 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by
    calc ∑ n ∈ Finset.Icc 1 (N - 1), A n * (1 / (n : ℝ) - 1 / ((n : ℝ) + 1))
        ≤ ∑ n ∈ Finset.Icc 1 (N - 1), (4 * (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
          have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp [hn1.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]; ring
          rw [hdiff]
          exact mul_le_mul_of_nonneg_right (hA_le n) (by positivity)
      _ ≤ ∑ n ∈ Finset.Icc 1 (N - 1), 4 * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hn1 : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
          have hmul : (4 * (n : ℝ)) * (1 / ((n : ℝ) * ((n : ℝ) + 1))) = 4 / ((n : ℝ) + 1) := by
            field_simp [hn1.ne', (by positivity : (n : ℝ) + 1 ≠ 0)]
          rw [hmul]
          have : 4 / ((n : ℝ) + 1) ≤ 4 / (n : ℝ) := by gcongr; linarith
          rwa [mul_one_div]
      _ ≤ ∑ n ∈ Finset.Icc 1 N, 4 * (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro n hn; simp only [Finset.mem_Icc] at hn ⊢; omega
      _ = 4 * ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) := by rw [← Finset.mul_sum]
  have hharm := harmonic_le_log_add_one N hN
  linarith

lemma sum_inv_prime_tail_le (x y : ℝ) (hx : Real.exp 4 ≤ x)
    (hy : x ^ (3 / 4 : ℝ) ≤ y) :
    ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤ 16 := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 4) hx
  have hlogx_ge : 4 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 4) hx
    rwa [Real.log_exp] at this
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by norm_num; linarith [Real.add_one_le_exp 4])
  have hlogy_ge : (3 / 4 : ℝ) * Real.log x ≤ Real.log y := by
    have h1 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy
    rwa [Real.log_rpow hx_pos] at h1
  have hstep : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ) ≤
      (1 / ((3 / 4 : ℝ) * Real.log x)) *
        ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) := by
    rw [Finset.mul_sum]
    calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
        ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)),
            (1 / ((3 / 4 : ℝ) * Real.log x)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [Finset.mem_filter] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
          have hlogp_ge : (3 / 4 : ℝ) * Real.log x ≤ Real.log (p : ℝ) := by
            have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy
            exact hlogy_ge.trans (Real.log_le_log hy_pos hp.2.2.le)
          have hden : 0 < (3 / 4 : ℝ) * Real.log x := by linarith
          calc (1 : ℝ) / (p : ℝ) = (1 / ((3 / 4 : ℝ) * Real.log x)) * (((3 / 4 : ℝ) * Real.log x) / (p : ℝ)) := by
                field_simp [hden.ne', hp_pos.ne']
            _ ≤ (1 / ((3 / 4 : ℝ) * Real.log x)) * (Real.log (p : ℝ) / (p : ℝ)) := by gcongr
      _ ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
            (1 / ((3 / 4 : ℝ) * Real.log x)) * (Real.log (p : ℝ) / (p : ℝ)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => ?_)
          · intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
          · have := (Finset.mem_filter.mp hp).2.one_le
            have : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast this)
            positivity
  have hlogN_le : Real.log (⌊x⌋₊ : ℝ) ≤ Real.log x :=
    Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hx_pos.le)
  have hprime := sum_log_prime_div_le ⌊x⌋₊ hN1
  have hden : 0 < (3 / 4 : ℝ) * Real.log x := by linarith
  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)), (1 : ℝ) / (p : ℝ)
      ≤ (1 / ((3 / 4 : ℝ) * Real.log x)) * (4 * (Real.log x + 2)) :=
        hstep.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
    _ ≤ 16 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hden]
        linarith

lemma sum_log_div_sq_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ 4 := by
  have hterm : ∀ n : ℕ, 2 ≤ n →
      Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn_pos
    have hsqm1_pos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) := Real.sqrt_pos.2 hnm1_pos
    have hlog_le : Real.log (n : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
      have h1 : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos hsq_pos
      have h2 : Real.log (n : ℝ) = 2 * Real.log (Real.sqrt (n : ℝ)) := by
        conv_lhs => rw [← Real.sq_sqrt hn_pos.le]
        rw [Real.log_pow]; ring
      linarith
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have hdiff_ge : 1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ)) ≤
        1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) := by
      have hnum : Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ) =
          1 / (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) := by
        rw [eq_div_iff (by positivity)]
        have hsq1 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hn_pos.le
        have hsq2 : Real.sqrt ((n - 1 : ℕ) : ℝ) ^ 2 = (n : ℝ) - 1 := by
          rw [Real.sq_sqrt hnm1_pos.le, hcast]
        nlinarith
      have hsum_le : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by
        have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by rw [hcast]; linarith)
        linarith
      have hprod_le : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        have : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by rw [hcast]; linarith)
        calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
          _ = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have hrew : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
          (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
        field_simp [hsq_pos.ne', hsqm1_pos.ne']
      rw [hrew, hnum, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      calc (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) *
              (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) * (n : ℝ) := by gcongr
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
    have hsq_eq : (n : ℝ) ^ 2 = (n : ℝ) * Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by
      rw [mul_assoc, Real.mul_self_sqrt hn_pos.le]; ring
    have hstep1 : Real.log (n : ℝ) / ((n : ℝ) ^ 2) ≤ 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
      calc Real.log (n : ℝ) / ((n : ℝ) ^ 2)
          ≤ (2 * Real.sqrt (n : ℝ)) / ((n : ℝ) ^ 2) := by gcongr
        _ = 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) := by
            rw [hsq_eq]; field_simp [hn_pos.ne', hsq_pos.ne']
    have hstep2 : 2 / ((n : ℝ) * Real.sqrt (n : ℝ)) = 4 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) := by
      field_simp [hn_pos.ne', hsq_pos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hdiff_ge (by norm_num : (0 : ℝ) ≤ 4)]
  calc ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 2 N, 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    _ = 4 * ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 := by
        have htel : ∀ k : ℕ, 1 ≤ k →
            ∑ n ∈ Finset.Icc 2 k, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
              1 - 1 / Real.sqrt (k : ℝ) := by
          intro k hk
          induction k with
          | zero => omega
          | succ j ihj =>
            by_cases hj : j = 0
            · subst hj; simp
            · have hj1 : 1 ≤ j := by omega
              have hI : Finset.Icc 2 (j + 1) = insert (j + 1) (Finset.Icc 2 j) := by
                ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihj hj1]
              simp only [Nat.add_sub_cancel]; ring
        by_cases hN1 : 1 ≤ N
        · rw [htel N hN1]
          have : 0 ≤ 1 / Real.sqrt (N : ℝ) := by positivity
          linarith
        · have hN0 : N = 0 := by omega
          subst hN0; simp

lemma sum_log_div_le (N : ℕ) (hN : 1 ≤ N) :
    ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) ≤ (N : ℝ) := by
  have hstep : ∀ k : ℕ, 1 ≤ k →
      ((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) -
        (((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ)) ≤ Real.log (k : ℝ) := by
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
      have hlog : Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
      have hmul : ((k - 1 : ℕ) : ℝ) * Real.log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
        have h1 := mul_le_mul_of_nonneg_left hlog hkm1_pos.le
        have h2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1) = 1 := by
          field_simp [hkm1_pos.ne']; linarith [hcast]
        linarith
      rw [Real.log_div hk_pos.ne' hkm1_pos.ne'] at hmul
      rw [hcast] at hmul ⊢
      linarith
  have htel : (N : ℝ) * Real.log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    have hsum := Finset.sum_le_sum (s := Finset.Icc 1 N) fun k hk => hstep k (Finset.mem_Icc.mp hk).1
    have hleft : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M,
        (((k : ℝ) * Real.log (k : ℝ) - (k : ℝ)) -
          (((k - 1 : ℕ) : ℝ) * Real.log ((k - 1 : ℕ) : ℝ) - ((k - 1 : ℕ) : ℝ))) =
        (M : ℝ) * Real.log (M : ℝ) - (M : ℝ) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        have hI : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
          ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
        simp only [Nat.add_sub_cancel]; ring
    rw [hleft N] at hsum
    exact hsum
  have hrew : ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) =
      (N : ℝ) * Real.log (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    calc ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ))
        = ∑ n ∈ Finset.Icc 1 N, (Real.log (N : ℝ) - Real.log (n : ℝ)) :=
          Finset.sum_congr rfl fun n hn =>
            Real.log_div hN_pos.ne' (by have := (Finset.mem_Icc.mp hn).1; positivity)
      _ = (Finset.Icc 1 N).card * Real.log (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
          rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = (N : ℝ) * Real.log (N : ℝ) - ∑ n ∈ Finset.Icc 1 N, Real.log (n : ℝ) := by
          simp
  linarith

/-! ### Part 2: Logarithmic Weighting Identity -/

lemma norm_Ssum_le (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1) (y : ℝ) (hy : 0 ≤ y) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n)‖ ≤ y := by
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n)‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, ‖h n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊y⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => hh_bd n
    _ = (⌊y⌋₊ : ℝ) := by simp
    _ ≤ y := Nat.floor_le hy

lemma norm_Ssum_sub_le (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1) {w v : ℝ}
    (hw : 0 ≤ w) (hwv : w ≤ v) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ + (v - w) + 1 := by
  have hsub : Finset.Icc 1 ⌊w⌋₊ ⊆ Finset.Icc 1 ⌊v⌋₊ := by
    intro n hn; simp only [Finset.mem_Icc] at hn ⊢
    exact ⟨hn.1, hn.2.trans (Nat.floor_mono hwv)⟩
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n) = ∑ n ∈ Finset.Ioc ⌊w⌋₊ ⌊v⌋₊, h n := by
    
    rw [← Finset.sum_sdiff hsub]
    have hsdiff : Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊ = Finset.Ioc ⌊w⌋₊ ⌊v⌋₊ := by
      ext n; simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hsdiff]; ring
  have hnorm : ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ ≤ (v - w) + 1 := by
    rw [hdiff]
    calc ‖∑ n ∈ Finset.Ioc ⌊w⌋₊ ⌊v⌋₊, h n‖
        ≤ ∑ n ∈ Finset.Ioc ⌊w⌋₊ ⌊v⌋₊, ‖h n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Ioc ⌊w⌋₊ ⌊v⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => hh_bd n
      _ = ((⌊v⌋₊ - ⌊w⌋₊ : ℕ) : ℝ) := by simp
      _ = (⌊v⌋₊ : ℝ) - (⌊w⌋₊ : ℝ) := by rw [Nat.cast_sub (Nat.floor_mono hwv)]
      _ ≤ (v - w) + 1 := by
          have h1 : (⌊v⌋₊ : ℝ) ≤ v := Nat.floor_le (hw.trans hwv)
          have h2 : w - 1 < (⌊w⌋₊ : ℝ) := by linarith [Nat.lt_floor_add_one w]
          linarith
  have htri : ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ + ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ := by
    have : (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n) = (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - ((∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)) := by ring
    calc ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ = ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - ((∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n))‖ := by conv_lhs => rw [this]
      _ ≤ ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ + ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ := norm_sub_le _ _
  linarith

lemma norm_Ssum_mul_log_le (h : ℕ → ℂ)
    (hh_mul : ∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n)
    (hh_bd : ∀ n : ℕ, ‖h n‖ ≤ 1)
    (y : ℝ) (hy : 2 ≤ y) :
    ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n)‖ * Real.log y ≤
      ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ + 18 * y := by
  set N := ⌊y⌋₊ with hN_def
  have hN2 : 2 ≤ N := Nat.le_floor hy
  have hN1 : 1 ≤ N := by omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hN_le : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
  have hstep1 : ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ) - ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ)‖ ≤ 2 * y := by
    have hrew : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ) - ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, h n * ((Real.log (y / (n : ℝ)) : ℝ) : ℂ) := by
      rw [← hN_def, Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
      rw [Real.log_div (by linarith) hn_pos.ne']; push_cast; ring
    rw [hrew]
    calc ‖∑ n ∈ Finset.Icc 1 N, h n * ((Real.log (y / (n : ℝ)) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖h n * ((Real.log (y / (n : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, Real.log (y / (n : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have hlog_nn : 0 ≤ Real.log (y / (n : ℝ)) := Real.log_nonneg (by
            rw [one_le_div (by have := (Finset.mem_Icc.mp hn).1; positivity)]
            exact (Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans hN_le)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
          calc ‖h n‖ * Real.log (y / (n : ℝ)) ≤ 1 * Real.log (y / (n : ℝ)) :=
                mul_le_mul_of_nonneg_right (hh_bd n) hlog_nn
            _ = Real.log (y / (n : ℝ)) := one_mul _
      _ = ∑ n ∈ Finset.Icc 1 N, (Real.log (y / (N : ℝ)) + Real.log ((N : ℝ) / (n : ℝ))) := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hn_pos : (0 : ℝ) < (n : ℝ) := by have := (Finset.mem_Icc.mp hn).1; positivity
          rw [← Real.log_mul (div_pos (by linarith) hN_pos).ne' (div_pos hN_pos hn_pos).ne']
          congr 1; field_simp [hN_pos.ne', hn_pos.ne']
      _ = (N : ℝ) * Real.log (y / (N : ℝ)) + ∑ n ∈ Finset.Icc 1 N, Real.log ((N : ℝ) / (n : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; simp
      _ ≤ (N : ℝ) * (y / (N : ℝ) - 1) + (N : ℝ) := by
          have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith) hN_pos)
          have h2 := mul_le_mul_of_nonneg_left h1 hN_pos.le
          linarith [sum_log_div_le N hN1]
      _ = y := by field_simp [hN_pos.ne']; ring
      _ ≤ 2 * y := by linarith
  have hstep2 : ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ) =
      ∑ d ∈ Finset.Icc 1 N, (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m) := by
    have h1 : ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 N, if d ∣ n then (Λ d : ℂ) * h n else 0 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [← ArithmeticFunction.vonMangoldt_sum, Complex.ofReal_sum, Finset.mul_sum]
      conv_rhs => rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun d _ => mul_comm _ _
      ext d; simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨hdn, _⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, (Nat.le_of_dvd hn_pos hdn).trans hn_le⟩, hdn⟩,
             fun ⟨_, hdn⟩ => ⟨hdn, hn_pos.ne'⟩⟩
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
    rw [← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hd_pos, Nat.div_le_div_right hn.1.2⟩
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
    · intro m hm
      simp only [Finset.mem_Icc] at hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨Nat.mul_pos hd_pos hm.1, (Nat.mul_le_mul_left d hm.2).trans (Nat.mul_div_le N d)⟩, dvd_mul_right d m⟩
    · intro n hn
      simp only [Finset.mem_filter] at hn
      rw [Nat.mul_div_cancel' hn.2]
  have hfloor_div : ∀ d : ℕ, 0 < d → N / d = ⌊y / (d : ℝ)⌋₊ := by
    intro d hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
    rw [eq_comm, Nat.floor_eq_iff (by positivity)]
    constructor
    · rw [le_div_iff₀ hd_pos]
      have h1 : (N / d : ℕ) * d ≤ N := Nat.div_mul_le_self N d
      have h2 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
      exact h2.trans hN_le
    · rw [div_lt_iff₀ hd_pos]
      have h1 : N < (N / d + 1) * d := by
        have := Nat.lt_div_mul_add (a := N) hd; linarith
      have h2 : (N : ℝ) + 1 ≤ ((N / d + 1) * d : ℕ) := by exact_mod_cast h1
      push_cast at h2
      linarith
  have hprime_err : ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / p), h (p * m) - h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))‖ ≤ 8 * y := by
    calc ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            (Real.log (p : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / p), h (p * m) - h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))‖
        ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
            Real.log (p : ℝ) * ‖∑ m ∈ Finset.Icc 1 (N / p), h (p * m) - h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_nonneg (by
            have := (Finset.mem_filter.mp hp).2.one_le; exact_mod_cast this))]
      _ ≤ ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * (2 * y / ((p : ℝ) ^ 2)) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          have hp_pos : 0 < p := hp_pr.pos
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
          refine mul_le_mul_of_nonneg_left ?_ hlog_nn
          simp only [← hfloor_div p hp_pos, Finset.mul_sum, ← Finset.sum_sub_distrib]
          have hfilt : ∑ m ∈ Finset.Icc 1 (N / p), (h (p * m) - h p * h m) =
              ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), (h (p * m) - h p * h m) := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs with hdvd
            · rfl
            · have hcop : Nat.Coprime p m := hp_pr.coprime_iff_not_dvd.2 hdvd
              rw [hh_mul p m hcop, sub_self]
          rw [hfilt]
          calc ‖∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), (h (p * m) - h p * h m)‖
              ≤ ∑ m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), ‖h (p * m) - h p * h m‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _m ∈ (Finset.Icc 1 (N / p)).filter (fun m => p ∣ m), (2 : ℝ) := by
                refine Finset.sum_le_sum fun m _ => ?_
                calc ‖h (p * m) - h p * h m‖ ≤ ‖h (p * m)‖ + ‖h p * h m‖ := norm_sub_le _ _
                  _ = ‖h (p * m)‖ + ‖h p‖ * ‖h m‖ := by rw [norm_mul]
                  _ ≤ 1 + 1 * 1 := by gcongr; exact hh_bd _; exact hh_bd _; exact hh_bd _
                  _ = 2 := by norm_num
            _ = 2 * (((Finset.Icc 1 (N / p)).filter (fun m => p ∣ m)).card : ℝ) := by
                rw [Finset.sum_const, nsmul_eq_mul]; ring
            _ ≤ 2 * ((N / (p * p) : ℕ) : ℝ) := by
                have hcard : ((Finset.Icc 1 (N / p)).filter (fun m => p ∣ m)).card ≤ N / (p * p) := by
                  have hbij : ((Finset.Icc 1 (N / p)).filter (fun m => p ∣ m)).card ≤
                      (Finset.Icc 1 (N / (p * p))).card := by
                    refine Finset.card_le_card_of_injOn (fun m => m / p) ?_ ?_
                    · intro m hm
                      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hm ⊢
                      refine ⟨Nat.div_pos (Nat.le_of_dvd hm.1.1 hm.2) hp_pos, ?_⟩
                      rw [← Nat.div_div_eq_div_mul]
                      exact Nat.div_le_div_right hm.1.2
                    · intro m₁ hm₁ m₂ hm₂ heq
                      simp only [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
                      dsimp only at heq
                      rw [← Nat.mul_div_cancel' hm₁.2, ← Nat.mul_div_cancel' hm₂.2, heq]
                  simpa using hbij
                gcongr
            _ ≤ 2 * y / ((p : ℝ) ^ 2) := by
                rw [mul_div_assoc]
                gcongr
                rw [le_div_iff₀ (by positivity)]
                have h1 : (N / (p * p)) * (p * p) ≤ N := Nat.div_mul_le_self N (p * p)
                have h2 : ((N / (p * p) : ℕ) : ℝ) * ((p : ℝ) ^ 2) ≤ (N : ℝ) := by
                  have : ((N / (p * p) * (p * p) : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast h1
                  push_cast at this; linarith
                linarith
      _ = 2 * y * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * y * ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2) := by
          gcongr
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.2.two_le, hp.1.2⟩
      _ ≤ 2 * y * 4 := by gcongr; exact sum_log_div_sq_le N
      _ = 8 * y := by ring
  have hnonprime_err : ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d),
      (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m)‖ ≤ 8 * y := by
    calc ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d),
            (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m)‖
        ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d),
            Λ d * ((N / d : ℕ) : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          calc ‖∑ m ∈ Finset.Icc 1 (N / d), h (d * m)‖
              ≤ ∑ m ∈ Finset.Icc 1 (N / d), ‖h (d * m)‖ := norm_sum_le _ _
            _ ≤ ∑ _m ∈ Finset.Icc 1 (N / d), (1 : ℝ) := Finset.sum_le_sum fun m _ => hh_bd _
            _ = ((N / d : ℕ) : ℝ) := by simp
      _ ≤ ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d), Λ d * (y / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd => ?_
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
          rw [le_div_iff₀ (by positivity)]
          have h1 : (N / d) * d ≤ N := Nat.div_mul_le_self N d
          exact (by exact_mod_cast h1 : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans hN_le
      _ ≤ 2 * y * ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) / ((p : ℝ) ^ 2) := by
          have hfilt_pp : ∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d), Λ d * (y / (d : ℝ)) =
              ∑ d ∈ (Finset.Icc 1 N).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d), Λ d * (y / (d : ℝ)) := by
            rw [Finset.sum_filter, Finset.sum_filter]
            refine Finset.sum_congr rfl fun d _ => ?_
            by_cases hnp : ¬ Nat.Prime d
            · by_cases hpp : IsPrimePow d
              · simp [hnp, hpp]
              · simp [hnp, hpp, ArithmeticFunction.vonMangoldt_eq_zero_iff.2 hpp]
            · simp [hnp]
          rw [hfilt_pp, Finset.mul_sum]
          have hfiber := Finset.sum_fiberwise_of_maps_to
            (s := (Finset.Icc 1 N).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d))
            (t := (Finset.Icc 1 N).filter Nat.Prime)
            (g := Nat.minFac)
            (fun d hd => by
              simp only [Finset.mem_filter, Finset.mem_Icc] at hd ⊢
              have hd_ne1 : d ≠ 1 := hd.2.1.ne_one
              have hmf : Nat.Prime d.minFac := Nat.minFac_prime hd_ne1
              exact ⟨⟨hmf.pos, (Nat.minFac_le hd.1.1).trans hd.1.2⟩, hmf⟩)
            (fun d => Λ d * (y / (d : ℝ)))
          rw [← hfiber]
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
          set Fp := ((Finset.Icc 1 N).filter (fun d => IsPrimePow d ∧ ¬ Nat.Prime d)).filter
            (fun d => d.minFac = p) with hFp_def
          have hFp_struct : ∀ d ∈ Fp, ∃ k : ℕ, 2 ≤ k ∧ k ≤ N ∧ d = p ^ k ∧ Λ d = Real.log (p : ℝ) := by
            intro d hd
            simp only [Fp, Finset.mem_filter, Finset.mem_Icc] at hd
            rcases (isPrimePow_nat_iff d).1 hd.1.2.1 with ⟨q, k, hq, hk_pos, rfl⟩
            have hq_eq : q = p := by
              have hmf : (q ^ k).minFac = q := by
                have hne1 : q ^ k ≠ 1 := (Nat.one_lt_pow hk_pos.ne' hq.one_lt).ne'
                have hpr := Nat.minFac_prime hne1
                have hdvd : (q ^ k).minFac ∣ q := hpr.dvd_of_dvd_pow (Nat.minFac_dvd _)
                exact (Nat.prime_dvd_prime_iff_eq hpr hq).1 hdvd
              rw [← hd.2, hmf]
            subst hq_eq
            have hk2 : 2 ≤ k := by
              by_contra hlt
              have hk1 : k = 1 := by omega
              subst hk1; simp at hd; exact hd.1.2.2 hp_pr
            have hkN : k ≤ N := by
              have h1 : k ≤ q ^ k := by
                calc k ≤ 2 ^ k := Nat.lt_two_pow_self.le
                  _ ≤ q ^ k := Nat.pow_le_pow_left hp_pr.two_le k
              exact h1.trans hd.1.1.2
            refine ⟨k, hk2, hkN, rfl, ?_⟩
            rw [ArithmeticFunction.vonMangoldt_apply_pow hk_pos.ne',
                ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
          have hsum_le_pow : ∑ d ∈ Fp, Λ d * (y / (d : ℝ)) ≤
              ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) * (y / ((p : ℝ) ^ k)) := by
            let e : ℕ → ℕ := fun d => d.factorization p
            have hinj : Set.InjOn e (Fp : Set ℕ) := by
              intro d₁ hd₁ d₂ hd₂ heq
              rcases hFp_struct d₁ hd₁ with ⟨k₁, _, _, rfl, _⟩
              rcases hFp_struct d₂ hd₂ with ⟨k₂, _, _, rfl, _⟩
              simp only [e, hp_pr.factorization_pow, Finsupp.single_eq_same] at heq
              rw [heq]
            have hmaps : Fp.image e ⊆ Finset.Icc 2 N := by
              intro k hk
              rcases Finset.mem_image.1 hk with ⟨d, hd, rfl⟩
              rcases hFp_struct d hd with ⟨k', hk2, hkN, rfl, _⟩
              simp only [e, hp_pr.factorization_pow, Finsupp.single_eq_same, Finset.mem_Icc]
              exact ⟨hk2, hkN⟩
            have hrew_img : ∑ d ∈ Fp, Λ d * (y / (d : ℝ)) =
                ∑ k ∈ Fp.image e, Real.log (p : ℝ) * (y / ((p : ℝ) ^ k)) := by
              rw [Finset.sum_image (fun d₁ hd₁ d₂ hd₂ h => hinj hd₁ hd₂ h)]
              refine Finset.sum_congr rfl fun d hd => ?_
              rcases hFp_struct d hd with ⟨k, _, _, rfl, hLam⟩
              simp only [e, hp_pr.factorization_pow, Finsupp.single_eq_same, hLam, Nat.cast_pow]
            rw [hrew_img]
            refine Finset.sum_le_sum_of_subset_of_nonneg hmaps (fun k _ _ => ?_)
            have : (0 : ℝ) ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
            positivity
          have hgeom : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) ≤ 2 / ((p : ℝ) ^ 2) := by
            have hsub_r : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) ≤
                (1 / ((p : ℝ) ^ 2)) * ∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
              rw [Finset.mul_sum]
              have hrew : ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) =
                  ∑ j ∈ Finset.range (N - 1), (1 / ((p : ℝ) ^ 2)) * ((1 : ℝ) / (p : ℝ)) ^ j := by
                refine Finset.sum_bij (fun k _ => k - 2) ?_ ?_ ?_ ?_
                · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; omega
                · intro k₁ hk₁ k₂ hk₂ heq; simp only [Finset.mem_Icc] at hk₁ hk₂; omega
                · intro j hj; simp only [Finset.mem_range] at hj
                  refine ⟨j + 2, by simp only [Finset.mem_Icc]; omega, by omega⟩
                · intro k hk
                  simp only [Finset.mem_Icc] at hk
                  have hk_eq : k = 2 + (k - 2) := by omega
                  conv_lhs => rw [hk_eq, pow_add]
                  rw [one_div_pow]; field_simp [hp_pos.ne']
              rw [hrew]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
              intro j hj; simp only [Finset.mem_range] at hj ⊢; omega
            have hgp : ∑ j ∈ Finset.range (N + 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
              rw [geom_sum_eq (by
                have : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
                linarith)]
              have hr_le : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by
                rw [div_le_div_iff₀ hp_pos (by norm_num)]; linarith
              have hden_neg : (1 : ℝ) / (p : ℝ) - 1 ≤ -(1 / 2) := by linarith
              have hnum_ge : -1 ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) - 1 := by
                have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
                linarith
              rw [div_le_iff_of_neg (by linarith)]
              have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (N + 1) := by positivity
              linarith
            calc ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k)
                ≤ (1 / ((p : ℝ) ^ 2)) * 2 := hsub_r.trans (mul_le_mul_of_nonneg_left hgp (by positivity))
              _ = 2 / ((p : ℝ) ^ 2) := by ring
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
          calc ∑ d ∈ Fp, Λ d * (y / (d : ℝ))
              ≤ ∑ k ∈ Finset.Icc 2 N, Real.log (p : ℝ) * (y / ((p : ℝ) ^ k)) := hsum_le_pow
            _ = Real.log (p : ℝ) * y * ∑ k ∈ Finset.Icc 2 N, (1 : ℝ) / ((p : ℝ) ^ k) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
            _ ≤ Real.log (p : ℝ) * y * (2 / ((p : ℝ) ^ 2)) :=
                mul_le_mul_of_nonneg_left hgeom (by positivity)
            _ = 2 * y * (Real.log (p : ℝ) / ((p : ℝ) ^ 2)) := by ring
      _ ≤ 2 * y * ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2) := by
          gcongr
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
          exact ⟨hp.2.two_le, hp.1.2⟩
      _ ≤ 2 * y * 4 := by gcongr; exact sum_log_div_sq_le N
      _ = 8 * y := by ring
  -- Combine Steps 1-4
  have hsplit : ∑ d ∈ Finset.Icc 1 N, (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m) =
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * (h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))) +
      (∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
        (Real.log (p : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / p), h (p * m) - h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))) +
      (∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d),
        (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m)) := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 N) Nat.Prime]
    congr 1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hp_pr := (Finset.mem_filter.mp hp).2
    rw [ArithmeticFunction.vonMangoldt_apply_prime hp_pr]
    ring
  have hmain_norm : ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime,
      (Real.log (p : ℝ) : ℂ) * (h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))‖ ≤
      ∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_pr := (Finset.mem_filter.mp hp).2
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp_pr.one_le)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog_nn]
    calc Real.log (p : ℝ) * (‖h p‖ * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖)
        ≤ Real.log (p : ℝ) * (1 * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖) := by gcongr; exact hh_bd p
      _ = Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ := by ring
  have hlogy_nn : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  have hlhs : ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n)‖ * Real.log y = ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ)‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlogy_nn]
  rw [hlhs]
  have htri1 : ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ)‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ) - ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ)‖ +
      ‖∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ)‖ := by
    have : (∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ) =
        ((∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n) * (Real.log y : ℂ) - ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ)) +
        ∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ) := by ring
    conv_lhs => rw [this]
    exact norm_add_le _ _
  have htri2 : ‖∑ n ∈ Finset.Icc 1 N, h n * (Real.log (n : ℝ) : ℂ)‖ ≤
      ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * (h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))‖ +
      ‖∑ p ∈ (Finset.Icc 1 N).filter Nat.Prime, (Real.log (p : ℝ) : ℂ) * (∑ m ∈ Finset.Icc 1 (N / p), h (p * m) - h p * (∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n))‖ +
      ‖∑ d ∈ (Finset.Icc 1 N).filter (fun d => ¬ Nat.Prime d), (Λ d : ℂ) * ∑ m ∈ Finset.Icc 1 (N / d), h (d * m)‖ := by
    rw [hstep2, hsplit]
    exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-! ### Part 3: Short-Interval Smoothing with Brun–Titchmarsh (`H1`) -/

lemma measurable_norm_Ssum (h : ℕ → ℂ) :
    Measurable (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) := by
  have hf : (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) = (fun k : ℕ => ‖∑ n ∈ Finset.Icc 1 k, h n‖) ∘ Nat.floor := rfl
  rw [hf]
  exact (measurable_of_countable _).comp Nat.measurable_floor

lemma integrableOn_norm_Ssum (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1) (a b : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) (Set.Icc a b) := by
  refine IntegrableOn.of_bound (measure_Icc_lt_top) (measurable_norm_Ssum h).aestronglyMeasurable (max 0 b) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_Ssum_le h hh_bd v (ha.trans hv.1)).trans (hv.2.trans (le_max_right 0 b))

lemma integrableOn_norm_Ssum_div_sq (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1) (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) (Set.Icc a b) := by
  have hm : Measurable (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) :=
    (measurable_norm_Ssum h).div (measurable_id.pow_const 2)
  refine IntegrableOn.of_bound (measure_Icc_lt_top) hm.aestronglyMeasurable (1 / a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv_pos : 0 < v := lt_of_lt_of_le ha hv.1
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤ v / v ^ 2 := by gcongr; exact norm_Ssum_le h hh_bd v hv_pos.le
    _ = 1 / v := by field_simp [hv_pos.ne']
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hv.1

set_option maxHeartbeats 800000 in
lemma sum_primes_gt_p0_le
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hBT : ∀ u h : ℝ, 2 ≤ u → 2 ≤ h →
      (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
        C₁ * h / Real.log h)
    (h : ℕ → ℂ) (hh_bd : ∀ n, ‖h n‖ ≤ 1)
    {y δ : ℝ} (hy : Real.exp 4 ≤ y) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hp0_le : (2 / δ) ^ 2 ≤ y / Real.exp 2) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ (2 / δ) ^ 2 < (p : ℝ)),
      Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ ≤
      (24 * C₁) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) +
        (24 * C₁ + 8) * δ * y * Real.log y + 36 * y := by
  set p₀ := (2 / δ) ^ 2 with hp0_def
  have hp0_ge16 : 16 ≤ p₀ := by
    have : 4 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
    nlinarith
  have hy_pos : 0 < y := lt_of_lt_of_le (Real.exp_pos 4) hy
  have hlogy_ge : 4 ≤ Real.log y := by
    have := Real.log_le_log (Real.exp_pos 4) hy
    rwa [Real.log_exp] at this
  have he2_pos : 0 < Real.exp 2 := Real.exp_pos 2
  have he2_le : Real.exp 2 ≤ 8 := by
    have h1 : Real.exp 1 ≤ 2.72 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  -- Split primes > p₀ into p ≤ y / exp 2 and p > y / exp 2
  set S_mid := (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ) ∧ (p : ℝ) ≤ y / Real.exp 2)
  set S_hi := (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ) ∧ y / Real.exp 2 < (p : ℝ))
  have hsplit_p : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ)),
        Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ =
      (∑ p ∈ S_mid, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖) +
      (∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖) := by
    rw [← Finset.sum_union]
    · congr 1; ext p
      simp only [S_mid, S_hi, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ⟨h1, h2, h3⟩
        by_cases h4 : (p : ℝ) ≤ y / Real.exp 2
        · exact Or.inl ⟨h1, h2, h3, h4⟩
        · exact Or.inr ⟨h1, h2, h3, lt_of_not_ge h4⟩
      · rintro (⟨h1, h2, h3, _⟩ | ⟨h1, h2, h3, _⟩) <;> exact ⟨h1, h2, h3⟩
    · refine Finset.disjoint_filter.2 fun p _ h1 h2 => by linarith
  rw [hsplit_p]
  -- Bound S_hi trivially: y / p < exp 2 ≤ 8, so ∑ log p * 8 ≤ 32 * y
  have hhi_le : ∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ ≤ 32 * y := by
    calc ∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖
        ≤ ∑ p ∈ S_hi, Real.log (p : ℝ) * 8 := by
          refine Finset.sum_le_sum fun p hp => ?_
          simp only [S_hi, Finset.mem_filter] at hp
          have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
          have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
          refine mul_le_mul_of_nonneg_left ?_ hlog_nn
          have hdiv_lt : y / (p : ℝ) ≤ Real.exp 2 := by
            rw [div_le_iff₀ hp_pos]
            have : y < (p : ℝ) * Real.exp 2 := by
              have := (div_lt_iff₀ he2_pos).1 hp.2.2.2; linarith
            linarith
          exact (norm_Ssum_le h hh_bd (y / (p : ℝ)) (by positivity)).trans (hdiv_lt.trans he2_le)
      _ = 8 * ∑ p ∈ S_hi, Real.log (p : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 8 * ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
          gcongr
          intro p hp; simp only [S_hi, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      _ ≤ 8 * (4 * (⌊y⌋₊ : ℝ)) := by gcongr; exact chebyshev_theta_le ⌊y⌋₊
      _ ≤ 32 * y := by linarith [Nat.floor_le hy_pos.le]
  -- Bound S_mid by averaging over [w, (1+δ)*w] where w = y / p
  have hmid_pt : ∀ p ∈ S_mid,
      Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ ≤
        (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
          Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
            (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v) +
        δ * y * (Real.log (p : ℝ) / (p : ℝ)) + Real.log (p : ℝ) := by
    intro p hp
    simp only [S_mid, Finset.mem_filter] at hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.1.pos
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
    set w := y / (p : ℝ) with hw_def
    have hw_ge : Real.exp 2 ≤ w := by
      rw [hw_def, le_div_iff₀ hp_pos]
      have := (le_div_iff₀ he2_pos).1 hp.2.2.2; linarith
    have hw_pos : 0 < w := lt_of_lt_of_le he2_pos hw_ge
    have hsub_Icc : Set.Icc w ((1 + δ) * w) ⊆ Set.Icc (Real.exp 2) ((1 + δ) * y) := by
      intro v hv
      refine ⟨hw_ge.trans hv.1, hv.2.trans ?_⟩
      have hw_le_y : w ≤ y := by
        rw [hw_def, div_le_iff₀ hp_pos]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.1.one_le
        nlinarith
      gcongr
    have hint_le : (δ * w) * ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ ≤
        (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) + (δ * w) * (δ * w + 1) := by
      have hconst : ∫ _v in Set.Icc w ((1 + δ) * w), (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ - (δ * w + 1)) =
          (δ * w) * (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ - (δ * w + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by nlinarith)]
        ring
      have hmono : ∫ _v in Set.Icc w ((1 + δ) * w), (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ - (δ * w + 1)) ≤
          ∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrableOn_norm_Ssum h hh_bd w ((1 + δ) * w) hw_pos.le) measurableSet_Icc ?_
        intro v hv
        have := norm_Ssum_sub_le h hh_bd hw_pos.le hv.1
        linarith [hv.2]
      rw [hconst] at hmono
      linarith
    have havg : ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, h n)‖ ≤ (1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) + δ * w + 1 := by
      have hdw : 0 < δ * w := mul_pos hδ_pos hw_pos
      have h1 := (le_div_iff₀' hdw).2 hint_le
      rw [add_div, mul_div_cancel_left₀ _ hdw.ne'] at h1
      linarith [show (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) / (δ * w) =
        (1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) by ring]
    have hind_eq : (Real.log (p : ℝ) / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) =
        ∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
          Set.indicator (Set.Icc w ((1 + δ) * w))
            (fun v => (Real.log (p : ℝ) / (δ * w)) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v := by
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub_Icc,
          integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left havg hlog_nn
    have hrew1 : Real.log (p : ℝ) * ((1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖)) =
        (Real.log (p : ℝ) / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) := by ring
    have hrew2 : Real.log (p : ℝ) * (δ * w) = δ * y * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [hw_def]; ring
    linarith [hind_eq, hrew1, hrew2]
  have hmid_sum := Finset.sum_le_sum hmid_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hmid_sum
  -- Swap finite sum and integral via integral_finset_sum
  have hint_ind : ∀ p ∈ S_mid,
      IntegrableOn (fun v => Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
        (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v)
        (Set.Icc (Real.exp 2) ((1 + δ) * y)) := by
    intro p hp
    rw [integrableOn_indicator_iff measurableSet_Icc]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
    exact IntegrableOn.mono_set
      ((integrableOn_norm_Ssum h hh_bd (Real.exp 2) ((1 + δ) * y) he2_pos.le).const_mul _)
      Set.inter_subset_right
  rw [← integral_finset_sum S_mid hint_ind] at hmid_sum
  -- Pointwise bound on the integrand using H1 (Brun-Titchmarsh)!
  have hBT_sum : ∀ v ∈ Set.Icc (Real.exp 2) ((1 + δ) * y),
      (∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
          (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v) ≤
        (24 * C₁) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le he2_pos hv.1
    set Av : Finset ℕ := S_mid.filter (fun p : ℕ => v ∈ Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
    have hsum_eq : (∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
          (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v) =
        ∑ p ∈ Av, (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Set.indicator]
    rw [hsum_eq]
    by_cases hAv_empty : Av = ∅
    · rw [hAv_empty, Finset.sum_empty]; positivity
    · -- For every p ∈ Av, p > p₀, y / v ≤ p ≤ (1 + δ) * y / v, and y / p ≥ v / (1 + δ) ≥ (2 / 3) * v
      set u₀ := max (p₀ / (1 + δ)) (y / v) with hu0_def
      have hu0_ge : 2 ≤ u₀ := by
        have h1 : 2 ≤ p₀ / (1 + δ) := by
          rw [le_div_iff₀ (by linarith)]; linarith
        exact h1.trans (le_max_left _ _)
      have hstep_len : 2 ≤ 2 * δ * u₀ := by
        have h1 : p₀ / (1 + δ) ≤ u₀ := le_max_left _ _
        have h2 : 2 ≤ 2 * δ * (p₀ / (1 + δ)) := by
          rw [hp0_def]
          have hrew : 2 * δ * ((2 / δ) ^ 2 / (1 + δ)) = 8 / (δ * (1 + δ)) := by
            field_simp [hδ_pos.ne', (by linarith : 1 + δ ≠ 0)]; ring
          rw [hrew, le_div_iff₀ (mul_pos hδ_pos (by linarith))]
          nlinarith
        have h3 : 2 * δ * (p₀ / (1 + δ)) ≤ 2 * δ * u₀ := by gcongr
        linarith
      -- Every p ∈ Av lies in (Icc 1 ⌊u₀ + 2 * δ * u₀⌋₊).filter (Prime ∧ u₀ / 2? No, u₀ < p? Careful: if p₀ < p and y/v ≤ p, then max(p₀, y/v) ≤ p!)
      -- Actually set u₁ = max (p₀ / 2) (y / v - 1)? Even cleaner: if p ∈ Av, then p₀ < p and y/v ≤ p ≤ (1+δ)y/v.
      -- Set u₁ := max p₀ (y / v) - 1? Better: if y/v ≤ p₀, then p ∈ (p₀, (1+δ)*p₀]; if y/v > p₀, then p ∈ (y/v - 1? No, y/v ≤ p ≤ (1+δ)*y/v!).
      -- To handle the endpoint `y / v = p` strictly (`u < p`), use `u₁ := (1 - δ/2) * max p₀ (y / v)` and `h₁ := 2 * δ * max p₀ (y / v)`!
      set Mv := max p₀ (y / v) with hMv_def
      have hMv_ge : p₀ ≤ Mv := le_max_left _ _
      set u₁ := (1 - δ / 2) * Mv with hu1_def
      set h₁ := 2 * δ * Mv with hh1_def
      have hu1_ge2 : 2 ≤ u₁ := by nlinarith
      have hh1_ge2 : 2 ≤ h₁ := by
        have h1 : 2 * δ * p₀ = 8 / δ := by rw [hp0_def]; field_simp [hδ_pos.ne']; ring
        have h2 : 8 / δ ≥ 16 := by rw [ge_iff_le, le_div_iff₀ hδ_pos]; linarith
        nlinarith [mul_le_mul_of_nonneg_left hMv_ge (by linarith : 0 ≤ 2 * δ)]
      have hAv_sub : Av ⊆ (Finset.Icc 1 ⌊u₁ + h₁⌋₊).filter (fun p => Nat.Prime p ∧ u₁ < (p : ℝ)) := by
        intro p hp
        simp only [Av, S_mid, Finset.mem_filter, Finset.mem_Icc, Set.mem_Icc] at hp ⊢
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.1.2.1.pos
        have hp_ge_yv : y / v ≤ (p : ℝ) := by
          rw [div_le_iff₀ hv_pos]
          have := (div_le_iff₀ hp_pos).1 hp.2.1; linarith
        have hp_le_yv : (p : ℝ) ≤ (1 + δ) * (y / v) := by
          have h1 : v * (p : ℝ) ≤ (1 + δ) * y := by
            have h2 : v ≤ (1 + δ) * y / (p : ℝ) := by rw [mul_div_assoc]; exact hp.2.2
            exact (le_div_iff₀ hp_pos).1 h2
          rw [← mul_div_assoc, le_div_iff₀ hv_pos]; linarith
        have hp_ge_Mv : Mv ≤ (p : ℝ) := max_le hp.1.2.2.1.le hp_ge_yv
        have hu1_lt_p : u₁ < (p : ℝ) := by
          have : 0 < δ / 2 * Mv := by positivity
          nlinarith
        have hp_le_sum : (p : ℝ) ≤ u₁ + h₁ := by
          have hsum_eq : u₁ + h₁ = (1 + 3 * δ / 2) * Mv := by simp only [u₁, h₁]; ring
          rw [hsum_eq]
          have hy_le_Mv : y / v ≤ Mv := le_max_right _ _
          nlinarith
        exact ⟨⟨hp.1.1.1, Nat.le_floor hp_le_sum⟩, hp.1.2.1, hu1_lt_p⟩
      have hAv_ne : ∃ p₀' ∈ Av, True := by
        rcases Finset.nonempty_iff_ne_empty.2 hAv_empty with ⟨p₀', hp₀'⟩
        exact ⟨p₀', hp₀', trivial⟩
      rcases hAv_ne with ⟨p_wit, hp_wit, _⟩
      have hMv_le_yv : Mv ≤ (1 + δ) * (y / v) := by
        simp only [Av, S_mid, Finset.mem_filter, Set.mem_Icc] at hp_wit
        have hp_pos : (0 : ℝ) < (p_wit : ℝ) := by exact_mod_cast hp_wit.1.2.1.pos
        have hp_le_yv : (p_wit : ℝ) ≤ (1 + δ) * (y / v) := by
          have h1 : v * (p_wit : ℝ) ≤ (1 + δ) * y := by
            have h2 : v ≤ (1 + δ) * y / (p_wit : ℝ) := by rw [mul_div_assoc]; exact hp_wit.2.2
            exact (le_div_iff₀ hp_pos).1 h2
          rw [← mul_div_assoc, le_div_iff₀ hv_pos]; linarith
        exact max_le (hp_wit.1.2.2.1.le.trans hp_le_yv) (by nlinarith [div_pos hy_pos hv_pos])
      -- Compare log(u₁ + h₁) / log h₁ ≤ 4!
      -- Since Mv ≥ p₀ = 4/δ², h₁ = 2δ Mv ≥ 2δ (4/δ²)^{1/2} Mv^{1/2} = 4 Mv^{1/2}, so h₁² ≥ 16 Mv ≥ 4 (u₁ + h₁)!
      -- Wait: u₁ + h₁ = (1 + 3δ/2) Mv ≤ 2 Mv, and h₁² = 4 δ² Mv² ≥ 4 δ² p₀ Mv = 16 Mv ≥ 8 (u₁ + h₁) > (u₁ + h₁)!
      -- Therefore 2 * log h₁ = log(h₁²) ≥ log(u₁ + h₁), so log(u₁ + h₁) / log h₁ ≤ 2!!
      have hlog_ratio : Real.log (u₁ + h₁) ≤ 2 * Real.log h₁ := by
        have hh1_sq : u₁ + h₁ ≤ h₁ ^ 2 := by
          have h1 : h₁ ^ 2 = 4 * δ ^ 2 * Mv ^ 2 := by simp only [h₁]; ring
          have h2 : 4 * δ ^ 2 * p₀ = 16 := by rw [hp0_def]; field_simp [hδ_pos.ne']; ring
          have h3 : 16 * Mv ≤ 4 * δ ^ 2 * Mv ^ 2 := by
            calc 16 * Mv = (4 * δ ^ 2 * p₀) * Mv := by rw [h2]
              _ ≤ (4 * δ ^ 2 * Mv) * Mv := by gcongr
              _ = 4 * δ ^ 2 * Mv ^ 2 := by ring
          have h4 : u₁ + h₁ ≤ 2 * Mv := by
            have : u₁ + h₁ = (1 + 3 * δ / 2) * Mv := by simp only [u₁, h₁]; ring
            nlinarith
          nlinarith
        have hpos1 : 0 < u₁ + h₁ := by linarith
        have hlog_le := Real.log_le_log hpos1 hh1_sq
        rwa [Real.log_pow] at hlog_le
      have hlogh1_pos : 0 < Real.log h₁ := Real.log_pos (by linarith)
      have hcard_le : (Av.card : ℝ) ≤ C₁ * h₁ / Real.log h₁ := by
        have h1 : (Av.card : ℝ) ≤
            (((Finset.Icc 1 ⌊u₁ + h₁⌋₊).filter (fun p => Nat.Prime p ∧ u₁ < (p : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAv_sub
        exact h1.trans (hBT u₁ h₁ hu1_ge2 hh1_ge2)
      -- Bound each term in Av: log p ≤ log(u₁ + h₁), and 1 / (y / p) ≤ (1 + δ) / v ≤ 2 / v
      calc ∑ p ∈ Av, (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖
          ≤ ∑ _p ∈ Av, (Real.log (u₁ + h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_sub := hAv_sub hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp_sub
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_sub.2.1.pos
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log (u₁ + h₁) :=
              Real.log_le_log hp_pos ((Nat.floor_le (by linarith)).trans' (by exact_mod_cast hp_sub.1.2))
            have hp_mem := (Finset.mem_filter.mp hp).2
            have hw_ge_v : v / (1 + δ) ≤ y / (p : ℝ) := by
              rw [div_le_iff₀ (by linarith)]; linarith [hp_mem.2]
            have hinv_le : 1 / (δ * (y / (p : ℝ))) ≤ (1 + δ) / (δ * v) := by
              rw [div_le_div_iff₀ (mul_pos hδ_pos (div_pos hy_pos hp_pos)) (mul_pos hδ_pos hv_pos)]
              have : v ≤ (1 + δ) * (y / (p : ℝ)) := hp_mem.2
              nlinarith
            have hlog_nn : 0 ≤ Real.log (u₁ + h₁) := Real.log_nonneg (by linarith)
            have h1 : Real.log (p : ℝ) / (δ * (y / (p : ℝ))) ≤ Real.log (u₁ + h₁) * ((1 + δ) / (δ * v)) := by
              calc Real.log (p : ℝ) / (δ * (y / (p : ℝ)))
                  = Real.log (p : ℝ) * (1 / (δ * (y / (p : ℝ)))) := by ring
                _ ≤ Real.log (u₁ + h₁) * ((1 + δ) / (δ * v)) :=
                    mul_le_mul hlogp_le hinv_le (by positivity) hlog_nn
            exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
        _ = (Av.card : ℝ) * (Real.log (u₁ + h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (C₁ * h₁ / Real.log h₁) * ((2 * Real.log h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
            have hlog_nn : 0 ≤ Real.log (u₁ + h₁) := Real.log_nonneg (by linarith)
            gcongr
        _ = (2 * C₁ * (1 + δ) * (h₁ / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ := by
            field_simp [hlogh1_pos.ne', hδ_pos.ne', hv_pos.ne']
        _ ≤ (24 * C₁) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) := by
            have hh1_div : h₁ / (δ * v) ≤ 2 * (1 + δ) * y / v ^ 2 := by
              rw [hh1_def, div_le_div_iff₀ (mul_pos hδ_pos hv_pos) (sq_pos_of_pos hv_pos)]
              have hMv_v : Mv * v ≤ (1 + δ) * y := (le_div_iff₀ hv_pos).1 (by rwa [← mul_div_assoc] at hMv_le_yv)
              calc 2 * δ * Mv * v ^ 2 = (2 * δ * v) * (Mv * v) := by ring
                _ ≤ (2 * δ * v) * ((1 + δ) * y) := mul_le_mul_of_nonneg_left hMv_v (by positivity)
                _ = 2 * (1 + δ) * y * (δ * v) := by ring
            have hcoeff : 2 * C₁ * (1 + δ) * (h₁ / (δ * v)) ≤ (24 * C₁) * y / v ^ 2 := by
              calc 2 * C₁ * (1 + δ) * (h₁ / (δ * v))
                  ≤ 2 * C₁ * (1 + δ) * (2 * (1 + δ) * y / v ^ 2) := by gcongr
                _ = 4 * (1 + δ) ^ 2 * C₁ * y / v ^ 2 := by ring
                _ ≤ (24 * C₁) * y / v ^ 2 := by
                    gcongr
                    have : (1 + δ) ^ 2 ≤ 9 / 4 := by nlinarith
                    nlinarith
            calc (2 * C₁ * (1 + δ) * (h₁ / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖
                ≤ ((24 * C₁) * y / v ^ 2) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
              _ = (24 * C₁) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) := by ring
  -- Integrate hBT_sum over [exp 2, (1+δ)*y]
  have hint_bound : (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
      ∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
        (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖) v) ≤
      (24 * C₁) * y * (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_finset_sum S_mid hint_ind)
      ((integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) ((1 + δ) * y) he2_pos).const_mul _)
      measurableSet_Icc hBT_sum
  -- Split ∫_{e^2}^{(1+δ)*y} = ∫_{e^2}^y + ∫_y^{(1+δ)*y}
  have hint_split : (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) ≤
      (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) + δ := by
    have he2_le_y : Real.exp 2 ≤ y := (Real.exp_le_exp.2 (by norm_num : (2 : ℝ) ≤ 4)).trans hy
    have hy_le_dy : y ≤ (1 + δ) * y := by nlinarith
    have hunion : Set.Icc (Real.exp 2) ((1 + δ) * y) = Set.Icc (Real.exp 2) y ∪ Set.Ioc y ((1 + δ) * y) := by
      ext v; simp only [Set.mem_Icc, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro ⟨h1, h2⟩
        by_cases hvy : v ≤ y
        · exact Or.inl ⟨h1, hvy⟩
        · exact Or.inr ⟨lt_of_not_ge hvy, h2⟩
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨h1, h2.trans hy_le_dy⟩
        · exact ⟨he2_le_y.trans h1.le, h2⟩
    have hdisj : Disjoint (Set.Icc (Real.exp 2) y) (Set.Ioc y ((1 + δ) * y)) := by
      rw [Set.disjoint_left]; intro v h1 h2; linarith [h1.2, h2.1]
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc
      (integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) y he2_pos)
      ((integrableOn_norm_Ssum_div_sq h hh_bd y ((1 + δ) * y) hy_pos).mono_set Set.Ioc_subset_Icc_self)]
    have htail : ∫ v in Set.Ioc y ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤ δ := by
      calc ∫ v in Set.Ioc y ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2
          ≤ ∫ _v in Set.Ioc y ((1 + δ) * y), (1 / y) := by
            refine setIntegral_mono_on
              ((integrableOn_norm_Ssum_div_sq h hh_bd y ((1 + δ) * y) hy_pos).mono_set Set.Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc fun v hv => ?_
            have hv_pos : 0 < v := lt_trans hy_pos hv.1
            calc ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤ v / v ^ 2 := by gcongr; exact norm_Ssum_le h hh_bd v hv_pos.le
              _ = 1 / v := by field_simp [hv_pos.ne']
              _ ≤ 1 / y := one_div_le_one_div_of_le hy_pos hv.1.le
        _ = δ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy_le_dy]
            field_simp [hy_pos.ne']; ring
    linarith
  -- Bound the remaining two sums in hmid_sum
  have hN1 : 1 ≤ ⌊y⌋₊ := Nat.le_floor (by norm_num; linarith [Real.add_one_le_exp 4])
  have hsum2_le : ∑ p ∈ S_mid, δ * y * (Real.log (p : ℝ) / (p : ℝ)) ≤ 8 * δ * y * Real.log y := by
    rw [← Finset.mul_sum]
    have hsub : S_mid ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := fun p hp => by
      simp only [S_mid, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ)) hsub (fun p hp _ => by
      have := (Finset.mem_filter.mp hp).2.one_le
      have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast this)
      positivity)
    have h2 := sum_log_prime_div_le ⌊y⌋₊ hN1
    have h3 : Real.log (⌊y⌋₊ : ℝ) ≤ Real.log y :=
      Real.log_le_log (by exact_mod_cast hN1) (Nat.floor_le hy_pos.le)
    have h4 : 4 * (Real.log (⌊y⌋₊ : ℝ) + 2) ≤ 8 * Real.log y := by linarith
    calc δ * y * ∑ p ∈ S_mid, Real.log (p : ℝ) / (p : ℝ)
        ≤ δ * y * (8 * Real.log y) := mul_le_mul_of_nonneg_left (h1.trans (h2.trans h4)) (by positivity)
      _ = 8 * δ * y * Real.log y := by ring
  have hsum3_le : ∑ p ∈ S_mid, Real.log (p : ℝ) ≤ 4 * y := by
    have hsub : S_mid ⊆ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime := fun p hp => by
      simp only [S_mid, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log (p : ℝ)) hsub (fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le))
    exact h1.trans ((chebyshev_theta_le ⌊y⌋₊).trans (by linarith [Nat.floor_le hy_pos.le]))
  have hδy_le : (24 * C₁) * y * δ ≤ (24 * C₁) * δ * y * Real.log y := by
    have : 0 ≤ (24 * C₁) * δ * y := by positivity
    nlinarith
  have hmid_final : ∑ p ∈ S_mid, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ ≤
      (24 * C₁) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) +
        (24 * C₁ + 8) * δ * y * Real.log y + 4 * y := by
    have h1 := hint_bound.trans (mul_le_mul_of_nonneg_left hint_split (by positivity))
    linarith
  linarith

/-! ### Part 4: One-Iteration Bound for `h₆` (vanishing on multiples of 2 or 3) -/

set_option maxHeartbeats 1600000 in
lemma halasz_coprime6
    (hH1 : H1) (hH2 : H2) :
    ∃ C x₀ : ℝ, 0 < C ∧ Real.exp 16 ≤ x₀ ∧ ∀ x T M : ℝ, x₀ ≤ x → 1 ≤ T → T ≤ Real.log x → 0 ≤ M →
      ∀ h : ℕ → ℂ, h 1 = 1 →
      (∀ m n : ℕ, Nat.Coprime m n → h (m * n) = h m * h n) →
      (∀ n : ℕ, ‖h n‖ ≤ 1) →
      (∀ n : ℕ, 2 ∣ n ∨ 3 ∣ n → h n = 0) →
      (∀ τ : ℝ, |τ| ≤ T →
        M ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
      ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n)‖ ≤ C * x * (Real.exp (-M) * (M + 1) + 1 / T) := by
  rcases hH1 with ⟨C₁, hC₁, hBT⟩
  rcases hH2 with ⟨C₂, x₂, hC₂, hInt⟩
  set C_big := (24 * C₁) * C₂ + (24 * C₁ + 8) + 1000
  refine ⟨100 * C_big + 100, max (max x₂ (Real.exp 32)) (Real.exp (Real.exp 10)),
    by positivity, (Real.exp_le_exp.2 (by norm_num : (16 : ℝ) ≤ 32)).trans
      ((le_max_right _ _).trans (le_max_left _ _)), ?_⟩
  intro x T M hx hT1 hTlog hM0 h hh1 hh_mul hh_bd hh6 hM
  have hx_ge_x2 : x₂ ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_ge_e32 : Real.exp 32 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_ge_ee10 : Real.exp (Real.exp 10) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 32) hx_ge_e32
  have hlogx_ge : Real.exp 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (Real.exp 10)) hx_ge_ee10
    rwa [Real.log_exp] at this
  have he10_ge : (1000 : ℝ) ≤ Real.exp 10 := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h2]; calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
      _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
  have hlogx_ge1000 : 1000 ≤ Real.log x := he10_ge.trans hlogx_ge
  set B := Real.exp (-M) * (M + 1) + 1 / T with hB_def
  have hB_pos : 0 < B := by positivity
  by_cases hB_large : 1 / 2 ≤ B
  · calc ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n)‖ ≤ x := norm_Ssum_le h hh_bd x hx_pos.le
      _ ≤ 2 * x * B := by nlinarith
      _ ≤ (100 * C_big + 100) * x * B := by
          have : 0 ≤ x * B := by positivity
          have : 0 ≤ C_big := by positivity
          nlinarith
  · push_neg at hB_large
    set δ := B with hδ_def
    have hδ_pos : 0 < δ := hB_pos
    have hδ_le : δ ≤ 1 / 2 := hB_large.le
    have hδ_ge_invlog : 1 / Real.log x ≤ δ := by
      have h1 : 1 / Real.log x ≤ 1 / T := one_div_le_one_div_of_le (by linarith) hTlog
      have h2 : 0 ≤ Real.exp (-M) * (M + 1) := by positivity
      linarith
    set p₀ := (2 / δ) ^ 2 with hp0_def
    have hp0_le_logsq : p₀ ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : 2 / δ ≤ 2 * Real.log x := by
        rw [div_le_iff₀ hδ_pos]
        have := (div_le_iff₀ (by linarith : 0 < Real.log x)).1 hδ_ge_invlog
        linarith
      have h2 : 0 ≤ 2 / δ := by positivity
      calc p₀ = (2 / δ) ^ 2 := rfl
        _ ≤ (2 * Real.log x) ^ 2 := sq_le_sq' (by linarith) h1
        _ = 4 * (Real.log x) ^ 2 := by ring
    -- Elementary bound: log x ≤ x^(1/16), so 4 * (log x)^2 ≤ x^(1/4)
    have hlogx_le_rpow : Real.log x ≤ x ^ (1 / 16 : ℝ) := by
      have h1 : Real.log (x ^ (1 / 16 : ℝ)) ≤ x ^ (1 / 16 : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos _)
      rw [Real.log_rpow hx_pos] at h1
      -- Actually (1/16) log x ≤ x^(1/16) gives log x ≤ 16 * x^(1/16) ≤ x^(1/8) for log x ≥ 1000!
      -- Use (1/32) log x ≤ x^(1/32) and 32 ≤ x^(1/32) since log x ≥ 1000 implies (1/32) log x ≥ 31 > log 32!
      have h2 : Real.log (x ^ (1 / 32 : ℝ)) ≤ x ^ (1 / 32 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 32 : ℝ))]
      rw [Real.log_rpow hx_pos] at h2
      have h3 : (32 : ℝ) ≤ x ^ (1 / 32 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have h32 : Real.log 32 ≤ 32 * (1 / 32 : ℝ) * 1000 / 32 := by
          have : Real.log 32 ≤ 32 - 1 := Real.log_le_sub_one_of_pos (by norm_num)
          linarith
        have hexp : Real.exp (Real.log 32) ≤ Real.exp (Real.log x * (1 / 32)) :=
          Real.exp_le_exp.2 (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 32)])
        rwa [Real.exp_log (by norm_num)] at hexp
      have h4 : x ^ (1 / 32 : ℝ) * x ^ (1 / 32 : ℝ) = x ^ (1 / 16 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 32 : ℝ)]
    have hp0_le_xquarter : p₀ ≤ x ^ (1 / 4 : ℝ) := by
      have h1 : 4 * (Real.log x) ^ 2 ≤ 4 * (x ^ (1 / 16 : ℝ)) ^ 2 := by gcongr
      have h2 : (x ^ (1 / 16 : ℝ)) ^ 2 = x ^ (1 / 8 : ℝ) := by
        rw [sq, ← Real.rpow_add hx_pos]; norm_num
      have h3 : (4 : ℝ) ≤ x ^ (1 / 8 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have : Real.exp (Real.log 4) ≤ Real.exp (Real.log x * (1 / 8)) :=
          Real.exp_le_exp.2 (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)])
        rwa [Real.exp_log (by norm_num)] at this
      have h4 : x ^ (1 / 8 : ℝ) * x ^ (1 / 8 : ℝ) = x ^ (1 / 4 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      have hpos8 : 0 < x ^ (1 / 8 : ℝ) := Real.rpow_pos_of_pos hx_pos _
      nlinarith
    -- Invoke H2 once for x!
    have hInt_x : ∫ v in Set.Icc (Real.exp 2) x, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤ C₂ * Real.log x * δ :=
      hInt x T M hx_ge_x2 hT1 hTlog hM0 h hh1 hh_mul hh_bd hh6 hM
    -- Helper: for any y ∈ [x^(3/4), x], bound ∑_{p > p₀} log p * ‖(∑ n ∈ Finset.Icc 1 ⌊(y/p)⌋₊, h n)‖ ≤ C_big * δ * y * log y
    have hgt_bound : ∀ y : ℝ, x ^ (3 / 4 : ℝ) ≤ y → y ≤ x →
        ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ)),
          Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, h n)‖ ≤ (2 * C_big) * δ * y * Real.log y := by
      intro y hy_lo hy_hi
      have hy_pos : 0 < y := lt_of_lt_of_le (Real.rpow_pos_of_pos hx_pos _) hy_lo
      have hlogy_lo : (3 / 4 : ℝ) * Real.log x ≤ Real.log y := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
        rwa [Real.log_rpow hx_pos] at this
      have hlogy_hi : Real.log y ≤ Real.log x := Real.log_le_log hy_pos hy_hi
      have hy_ge_e4 : Real.exp 4 ≤ y := by
        have : Real.exp 4 ≤ Real.exp (Real.log y) := Real.exp_le_exp.2 (by linarith)
        rwa [Real.exp_log hy_pos] at this
      have hp0_le_ye2 : p₀ ≤ y / Real.exp 2 := by
        rw [le_div_iff₀ (Real.exp_pos 2)]
        have he2_le_x4 : Real.exp 2 ≤ x ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_def_of_pos hx_pos]
          exact Real.exp_le_exp.2 (by linarith)
        have hmul : x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) = x ^ (3 / 4 : ℝ) := by
          rw [← Real.rpow_add hx_pos]; norm_num
        calc p₀ * Real.exp 2 ≤ x ^ (1 / 4 : ℝ) * x ^ (1 / 2 : ℝ) := by gcongr
          _ = x ^ (3 / 4 : ℝ) := hmul
          _ ≤ y := hy_lo
      have hInt_y : ∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤ C₂ * Real.log x * δ := by
        have hmono : ∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 ≤
            ∫ v in Set.Icc (Real.exp 2) x, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2 :=
          setIntegral_mono_set (integrableOn_norm_Ssum_div_sq h hh_bd (Real.exp 2) x (Real.exp_pos 2))
            (Filter.Eventually.of_forall fun v => by positivity)
            (Filter.Eventually.of_forall fun v hv => ⟨hv.1, hv.2.trans hy_hi⟩)
        exact hmono.trans hInt_x
      have hsm := sum_primes_gt_p0_le hC₁ hBT h hh_bd hy_ge_e4 hδ_pos hδ_le hp0_le_ye2
      have h36y : 36 * y ≤ 48 * δ * y * Real.log y := by
        have h1 : 1 ≤ δ * Real.log x := (div_le_iff₀ (by linarith)).1 hδ_ge_invlog
        have h2 : 3 / 4 ≤ δ * Real.log y := by nlinarith
        nlinarith
      have hterm1 : (24 * C₁) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2) ≤
          2 * ((24 * C₁) * C₂) * δ * y * Real.log y := by
        have h1 := mul_le_mul_of_nonneg_left hInt_y (by positivity : 0 ≤ (24 * C₁) * y)
        have h2 : Real.log x ≤ 2 * Real.log y := by linarith
        have h3 : 0 ≤ (24 * C₁) * C₂ * δ * y := by positivity
        calc (24 * C₁) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, h n)‖ / v ^ 2)
            ≤ (24 * C₁) * y * (C₂ * Real.log x * δ) := h1
          _ = ((24 * C₁) * C₂ * δ * y) * Real.log x := by ring
          _ ≤ ((24 * C₁) * C₂ * δ * y) * (2 * Real.log y) := mul_le_mul_of_nonneg_left h2 h3
          _ = 2 * ((24 * C₁) * C₂) * δ * y * Real.log y := by ring
      have hlogy_nn : 0 ≤ Real.log y := by linarith
      have hterm2 : (24 * C₁ + 8) * δ * y * Real.log y ≤ 2 * (24 * C₁ + 8) * δ * y * Real.log y := by
        have : 0 ≤ (24 * C₁ + 8) * δ * y * Real.log y := by positivity
        linarith
      have hcb : 2 * C_big * δ * y * Real.log y =
          (2 * ((24 * C₁) * C₂) + 2 * (24 * C₁ + 8) + 2000) * δ * y * Real.log y := by
        simp only [C_big]; ring
      have : 0 ≤ δ * y * Real.log y := by positivity
      linarith
    -- Bound ∑_{p ≤ p₀} (log p) / p ≤ 16 * log(log x)
    have hp0_ge1 : 1 ≤ ⌊p₀⌋₊ := by
      have : (16 : ℝ) ≤ p₀ := by
        have : 4 ≤ 2 / δ := by rw [le_div_iff₀ hδ_pos]; linarith
        nlinarith
      exact Nat.le_floor (by norm_num; linarith)
    have hlogp0_le : Real.log (⌊p₀⌋₊ : ℝ) + 2 ≤ 4 * Real.log (Real.log x) := by
      have h1 : Real.log (⌊p₀⌋₊ : ℝ) ≤ Real.log (4 * (Real.log x) ^ 2) :=
        Real.log_le_log (by exact_mod_cast hp0_ge1) ((Nat.floor_le (by positivity)).trans hp0_le_logsq)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h1
      push_cast at h1
      have hlog4 : Real.log 4 ≤ 2 := by
        have : Real.log 4 = 2 * Real.log 2 := by
          have : (4 : ℝ) = 2 ^ 2 := by norm_num
          rw [this, Real.log_pow]; ring
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      have hllx : 10 ≤ Real.log (Real.log x) := by
        have := Real.log_le_log (Real.exp_pos 10) hlogx_ge
        rwa [Real.log_exp] at this
      linarith
    have hsmall_sum_le : ∑ p ∈ (Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ≤
        16 * Real.log (Real.log x) := by
      have h1 := sum_log_prime_div_le ⌊p₀⌋₊ hp0_ge1
      linarith
    -- Bound (log log x) / log x ≤ 1/100 and (log log x)^2 / (log x)^2 ≤ 1 / log x
    have hllx_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 10) hlogx_ge
      rw [Real.log_exp] at this; linarith
    have hllx_le_sq : Real.log (Real.log x) ≤ Real.sqrt (Real.log x) := by
      have h1 : Real.log (Real.sqrt (Real.log x)) ≤ Real.sqrt (Real.log x) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 (by linarith))
      have h2 : Real.log (Real.log x) = 2 * Real.log (Real.sqrt (Real.log x)) := by
        conv_lhs => rw [← Real.sq_sqrt (by linarith : 0 ≤ Real.log x)]
        rw [Real.log_pow]; ring
      -- Actually log(u^(1/4)) ≤ u^(1/4), so log u ≤ 4 u^(1/4) ≤ √u for u ≥ 1000 (since 4 ≤ u^(1/4) for u ≥ 256)!
      have h3 : Real.log ((Real.log x) ^ (1 / 4 : ℝ)) ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (1 / 4 : ℝ))]
      rw [Real.log_rpow (by linarith)] at h3
      have h4 : (4 : ℝ) ≤ (Real.log x) ^ (1 / 4 : ℝ) := by
        have : (4 : ℝ) ^ (4 : ℝ) ≤ Real.log x := by norm_num; linarith
        calc (4 : ℝ) = ((4 : ℝ) ^ (4 : ℝ)) ^ (1 / 4 : ℝ) := by
              rw [← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ (Real.log x) ^ (1 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) this (by norm_num)
      have h5 : (Real.log x) ^ (1 / 4 : ℝ) * (Real.log x) ^ (1 / 4 : ℝ) = Real.sqrt (Real.log x) := by
        rw [← Real.rpow_add (by linarith), Real.sqrt_eq_rpow]; norm_num
      nlinarith [Real.rpow_pos_of_pos (by linarith : 0 < Real.log x) (1 / 4 : ℝ)]
    have hllx_div : Real.log (Real.log x) / Real.log x ≤ 1 / 16 := by
      rw [div_le_iff₀ (by linarith)]
      have hsq : 16 * Real.sqrt (Real.log x) ≤ Real.log x := by
        have h1 : (16 : ℝ) ≤ Real.sqrt (Real.log x) := by
          rw [Real.le_sqrt (by norm_num) (by linarith)]; norm_num; linarith
        have h2 : Real.sqrt (Real.log x) * Real.sqrt (Real.log x) = Real.log x :=
          Real.mul_self_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg (Real.log x)]
      linarith
    -- Now iterate once: for each prime p ≤ p₀, bound ‖(∑ n ∈ Finset.Icc 1 ⌊(x / p)⌋₊, h n)‖
    have hiter_p : ∀ p ∈ (Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime,
        ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖ ≤ (x / (p : ℝ)) * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.2.pos
      have hp_le_p0 : (p : ℝ) ≤ p₀ := (Nat.cast_le.2 hp.1.2).trans (Nat.floor_le (by positivity))
      set y := x / (p : ℝ) with hy_def
      have hy_lo : x ^ (3 / 4 : ℝ) ≤ y := by
        rw [hy_def, le_div_iff₀ hp_pos]
        have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
          rw [← Real.rpow_add hx_pos]; norm_num
        calc x ^ (3 / 4 : ℝ) * (p : ℝ) ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
              mul_le_mul_of_nonneg_left (hp_le_p0.trans hp0_le_xquarter) (by positivity)
          _ = x := hmul
      have hy_hi : y ≤ x := by
        rw [hy_def, div_le_iff₀ hp_pos]
        have : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.2.one_le
        nlinarith
      have hy_pos : 0 < y := div_pos hx_pos hp_pos
      have hlogy_lo : (3 / 4 : ℝ) * Real.log x ≤ Real.log y := by
        have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_lo
        rwa [Real.log_rpow hx_pos] at this
      have hy2 : 2 ≤ y := by
        have : Real.exp 4 ≤ y := by
          have := Real.exp_le_exp.2 (show (4 : ℝ) ≤ Real.log y by linarith)
          rwa [Real.exp_log hy_pos] at this
        linarith [Real.add_one_le_exp 4]
      have hlogw := norm_Ssum_mul_log_le h hh_mul hh_bd y hy2
      -- Split primes q ≤ y into q ≤ p₀ and q > p₀
      have hsplit_q : ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖ =
          (∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ (q : ℝ) ≤ p₀),
            Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖) +
          (∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ p₀ < (q : ℝ)),
            Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖) := by
        rw [← Finset.sum_union]
        · congr 1; ext q; simp only [Finset.mem_union, Finset.mem_filter]; constructor
          · intro ⟨h1, h2⟩
            by_cases hq : (q : ℝ) ≤ p₀
            · exact Or.inl ⟨h1, h2, hq⟩
            · exact Or.inr ⟨h1, h2, lt_of_not_ge hq⟩
          · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
        · refine Finset.disjoint_filter.2 fun q _ h1 h2 => by linarith
      rw [hsplit_q] at hlogw
      have hq_small : ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ (q : ℝ) ≤ p₀),
            Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖ ≤ y * (16 * Real.log (Real.log x)) := by
        calc ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ (q : ℝ) ≤ p₀),
                Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖
            ≤ ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ (q : ℝ) ≤ p₀),
                y * (Real.log (q : ℝ) / (q : ℝ)) := by
              refine Finset.sum_le_sum fun q hq => ?_
              simp only [Finset.mem_filter] at hq
              have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.2.1.pos
              have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg (by exact_mod_cast hq.2.1.one_le)
              calc Real.log (q : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (q : ℝ))⌋₊, h n)‖
                  ≤ Real.log (q : ℝ) * (y / (q : ℝ)) :=
                    mul_le_mul_of_nonneg_left (norm_Ssum_le h hh_bd _ (by positivity)) hlogq_nn
                _ = y * (Real.log (q : ℝ) / (q : ℝ)) := by ring
          _ = y * ∑ q ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun q => Nat.Prime q ∧ (q : ℝ) ≤ p₀),
                Real.log (q : ℝ) / (q : ℝ) := by rw [← Finset.mul_sum]
          _ ≤ y * ∑ q ∈ (Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime, Real.log (q : ℝ) / (q : ℝ) := by
              gcongr
              intro q hq
              simp only [Finset.mem_filter, Finset.mem_Icc] at hq ⊢
              exact ⟨⟨hq.1.1, Nat.le_floor hq.2.2⟩, hq.2.1⟩
          _ ≤ y * (16 * Real.log (Real.log x)) := by gcongr
      have hq_big := hgt_bound y hy_lo hy_hi
      have hlogy_pos : 0 < Real.log y := by linarith
      have h18y : 18 * y ≤ 24 * δ * y * Real.log y := by
        have h1 : 1 ≤ δ * Real.log x := (div_le_iff₀ (by linarith)).1 hδ_ge_invlog
        have h2 : 3 / 4 ≤ δ * Real.log y := by nlinarith
        nlinarith
      have htot : ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h n)‖ * Real.log y ≤
          (2 * C_big + 24) * δ * y * Real.log y + y * (16 * Real.log (Real.log x)) := by linarith
      have hdiv := (le_div_iff₀ hlogy_pos).2 htot
      have hrew1 : ((2 * C_big + 24) * δ * y * Real.log y + y * (16 * Real.log (Real.log x))) / Real.log y =
          y * ((2 * C_big + 24) * δ + 16 * Real.log (Real.log x) / Real.log y) := by
        field_simp [hlogy_pos.ne']
      rw [hrew1] at hdiv
      have h24 : (2 * C_big + 24) * δ ≤ 3 * C_big * δ := by
        have : (24 : ℝ) ≤ C_big := by simp only [C_big]; linarith [mul_pos hC₁ hC₂]
        nlinarith
      have h16 : 16 * Real.log (Real.log x) / Real.log y ≤ 32 * Real.log (Real.log x) / Real.log x := by
        rw [div_le_div_iff₀ hlogy_pos (by linarith)]
        have hmul : 16 * Real.log x ≤ 32 * Real.log y := by linarith
        calc 16 * Real.log (Real.log x) * Real.log x = Real.log (Real.log x) * (16 * Real.log x) := by ring
          _ ≤ Real.log (Real.log x) * (32 * Real.log y) := mul_le_mul_of_nonneg_left hmul hllx_pos.le
          _ = 32 * Real.log (Real.log x) * Real.log y := by ring
      exact hdiv.trans (mul_le_mul_of_nonneg_left (by linarith) hy_pos.le)
    -- Final assembly for x!
    have hx2 : 2 ≤ x := by linarith [Real.add_one_le_exp 32]
    have hlogx_main := norm_Ssum_mul_log_le h hh_mul hh_bd x hx2
    have hsplit_x : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖ =
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ p₀),
          Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖) +
        (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ)),
          Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖) := by
      rw [← Finset.sum_union]
      · congr 1; ext p; simp only [Finset.mem_union, Finset.mem_filter]; constructor
        · intro ⟨h1, h2⟩
          by_cases hp : (p : ℝ) ≤ p₀
          · exact Or.inl ⟨h1, h2, hp⟩
          · exact Or.inr ⟨h1, h2, lt_of_not_ge hp⟩
        · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩) <;> exact ⟨h1, h2⟩
      · refine Finset.disjoint_filter.2 fun p _ h1 h2 => by linarith
    rw [hsplit_x] at hlogx_main
    have hx_big := hgt_bound x (by
      calc x ^ (3 / 4 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = x := Real.rpow_one x) le_rfl
    have hx_small : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ p₀),
          Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖ ≤
        x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x)) := by
      calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ p₀),
              Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖
          ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ p₀),
              (x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x)) * (Real.log (p : ℝ) / (p : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp
            have hp_mem : p ∈ (Finset.Icc 1 ⌊p₀⌋₊).filter Nat.Prime := by
              simp only [Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hp.1.1, Nat.le_floor hp.2.2⟩, hp.2.1⟩
            have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.2.1.one_le)
            calc Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(x / (p : ℝ))⌋₊, h n)‖
                ≤ Real.log (p : ℝ) * ((x / (p : ℝ)) * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x)) :=
                  mul_le_mul_of_nonneg_left (hiter_p p hp_mem) hlogp_nn
              _ = (x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x)) * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        _ = (x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x)) *
              ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ (p : ℝ) ≤ p₀), Real.log (p : ℝ) / (p : ℝ) := by
            rw [← Finset.mul_sum]
        _ ≤ (x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x)) * (16 * Real.log (Real.log x)) := by
            have hcoeff_nn : 0 ≤ x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x) := by positivity
            refine mul_le_mul_of_nonneg_left ?_ hcoeff_nn
            refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ => by
              have := (Finset.mem_filter.mp hp).2.one_le
              have : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast this)
              positivity)).trans hsmall_sum_le
            intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
            exact ⟨⟨hp.1.1, Nat.le_floor hp.2.2⟩, hp.2.1⟩
    -- Divide by log x
    have hlogx_pos : 0 < Real.log x := by linarith
    have hdiv := (le_div_iff₀ hlogx_pos).2 (by linarith : ‖(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, h n)‖ * Real.log x ≤
      x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x)) +
        2 * C_big * δ * x * Real.log x + 18 * x)
    have hterm_a : (x * (3 * C_big * δ) * (16 * Real.log (Real.log x))) / Real.log x ≤ 3 * C_big * δ * x := by
      have hrew : (x * (3 * C_big * δ) * (16 * Real.log (Real.log x))) / Real.log x =
          (3 * C_big * δ * x) * (16 * (Real.log (Real.log x) / Real.log x)) := by ring
      rw [hrew]
      have : 16 * (Real.log (Real.log x) / Real.log x) ≤ 1 := by linarith
      have : 0 ≤ 3 * C_big * δ * x := by positivity
      nlinarith
    have hterm_b : (x * (32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x))) / Real.log x ≤
        512 * x * δ := by
      have hsq : (Real.log (Real.log x)) ^ 2 ≤ Real.log x := by
        calc (Real.log (Real.log x)) ^ 2 ≤ (Real.sqrt (Real.log x)) ^ 2 :=
              sq_le_sq' (by linarith) hllx_le_sq
          _ = Real.log x := Real.sq_sqrt hlogx_pos.le
      have hrew : (x * (32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x))) / Real.log x =
          512 * x * ((Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2) := by ring
      rw [hrew]
      have hrat : (Real.log (Real.log x)) ^ 2 / (Real.log x) ^ 2 ≤ 1 / Real.log x := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hlogx_pos) hlogx_pos]
        nlinarith
      have : 0 ≤ 512 * x := by positivity
      nlinarith [hrat.trans hδ_ge_invlog]
    have hterm_c : (2 * C_big * δ * x * Real.log x) / Real.log x = 2 * C_big * δ * x := by
      field_simp [hlogx_pos.ne']
    have hterm_d : 18 * x / Real.log x ≤ 18 * x * δ := by
      have : 18 * x / Real.log x = 18 * x * (1 / Real.log x) := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left hδ_ge_invlog (by positivity)
    have hsum_div :
        (x * (3 * C_big * δ + 32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x)) +
          2 * C_big * δ * x * Real.log x + 18 * x) / Real.log x =
        (x * (3 * C_big * δ) * (16 * Real.log (Real.log x))) / Real.log x +
        (x * (32 * Real.log (Real.log x) / Real.log x) * (16 * Real.log (Real.log x))) / Real.log x +
        (2 * C_big * δ * x * Real.log x) / Real.log x +
        18 * x / Real.log x := by ring
    rw [hsum_div] at hdiv
    have hcb_ge : 1000 ≤ C_big := by simp only [C_big]; linarith [mul_pos hC₁ hC₂]
    have : 0 ≤ x * δ := by positivity
    nlinarith

/-! ### Part 5: Factoring out `2^a * 3^b` and Main Reduction Theorem -/

lemma geom_half_sum_le (K : ℕ) :
    ∑ a ∈ Finset.range K, ((1 : ℝ) / 2) ^ a ≤ 2 := by
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  have : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ K := by positivity
  linarith

lemma geom_third_sum_le (K : ℕ) :
    ∑ b ∈ Finset.range K, ((1 : ℝ) / 3) ^ b ≤ 3 / 2 := by
  rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
  have : (0 : ℝ) ≤ ((1 : ℝ) / 3) ^ K := by positivity
  linarith

lemma geom_sqrt_half_sum_le (K : ℕ) :
    ∑ a ∈ Finset.range K, (1 / Real.sqrt 2) ^ a ≤ 4 := by
  have hsq : Real.sqrt 2 ≥ 4 / 3 := by
    rw [ge_iff_le, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr : 1 / Real.sqrt 2 ≤ 3 / 4 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]; linarith
  calc ∑ a ∈ Finset.range K, (1 / Real.sqrt 2) ^ a
      ≤ ∑ a ∈ Finset.range K, ((3 : ℝ) / 4) ^ a :=
        Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (by positivity) hr a
    _ ≤ 4 := by
        rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
        have : (0 : ℝ) ≤ ((3 : ℝ) / 4) ^ K := by positivity
        linarith

lemma geom_sqrt_third_sum_le (K : ℕ) :
    ∑ b ∈ Finset.range K, (1 / Real.sqrt 3) ^ b ≤ 3 := by
  have hsq : Real.sqrt 3 ≥ 3 / 2 := by
    rw [ge_iff_le, Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hr : 1 / Real.sqrt 3 ≤ 2 / 3 := by
    rw [div_le_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) (by norm_num)]; linarith
  calc ∑ b ∈ Finset.range K, (1 / Real.sqrt 3) ^ b
      ≤ ∑ b ∈ Finset.range K, ((2 : ℝ) / 3) ^ b :=
        Finset.sum_le_sum fun b _ => pow_le_pow_left₀ (by positivity) hr b
    _ ≤ 3 := by
        rw [geom_sum_eq (by norm_num), div_le_iff_of_neg (by norm_num)]
        have : (0 : ℝ) ≤ ((2 : ℝ) / 3) ^ K := by positivity
        linarith

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H1 := by
  intro hH1 hH2
  rcases halasz_coprime6 hH1 hH2 with ⟨C₆, x₆, hC₆, hx₆_ge, hHal6⟩
  set x₀ := max (max (x₆ ^ (4 / 3 : ℝ)) (Real.exp 32)) (Real.exp (Real.exp 10))
  refine ⟨3 * C₆ * Real.exp 40 + 36, x₀, by positivity, ?_⟩
  intro x T M hx hT1 hTlog hM0 h hh1 hh_mul hh_bd hM
  have hx_ge_x6 : x₆ ^ (4 / 3 : ℝ) ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have hx_ge_e32 : Real.exp 32 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have hx_ge_ee10 : Real.exp (Real.exp 10) ≤ x := (le_max_right _ _).trans hx
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 32) hx_ge_e32
  have hx₆_pos : 0 < x₆ := lt_of_lt_of_le (Real.exp_pos 16) hx₆_ge
  have hx_ge_e4 : Real.exp 4 ≤ x := (Real.exp_le_exp.2 (by norm_num : (4 : ℝ) ≤ 32)).trans hx_ge_e32
  have hlogx_ge : Real.exp 10 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos (Real.exp 10)) hx_ge_ee10
    rwa [Real.log_exp] at this
  have hlogx_ge1000 : 1000 ≤ Real.log x := by
    have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have h2 : Real.exp 10 = (Real.exp 1) ^ 10 := by rw [← Real.exp_nat_mul]; norm_num
    have h3 : (1000 : ℝ) ≤ Real.exp 10 := by
      rw [h2]; calc (1000 : ℝ) ≤ 2 ^ 10 := by norm_num
        _ ≤ (Real.exp 1) ^ 10 := pow_le_pow_left₀ (by norm_num) h1 10
    linarith
  -- T^2 ≤ (log x)^2 ≤ x^(1/4)
  have hTsq_le : T ^ 2 ≤ x ^ (1 / 4 : ℝ) := by
    have hlogx_le : Real.log x ≤ x ^ (1 / 8 : ℝ) := by
      have h1 : Real.log (x ^ (1 / 16 : ℝ)) ≤ x ^ (1 / 16 : ℝ) := by
        linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ))]
      rw [Real.log_rpow hx_pos] at h1
      have h2 : (16 : ℝ) ≤ x ^ (1 / 16 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        have : Real.exp (Real.log 16) ≤ Real.exp (Real.log x * (1 / 16)) :=
          Real.exp_le_exp.2 (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 16)])
        rwa [Real.exp_log (by norm_num)] at this
      have h3 : x ^ (1 / 16 : ℝ) * x ^ (1 / 16 : ℝ) = x ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ)]
    have h1 : T ^ 2 ≤ (Real.log x) ^ 2 := sq_le_sq' (by linarith) hTlog
    have h2 : (Real.log x) ^ 2 ≤ (x ^ (1 / 8 : ℝ)) ^ 2 := sq_le_sq' (by linarith [Real.rpow_pos_of_pos hx_pos (1 / 8 : ℝ)]) hlogx_le
    have h3 : (x ^ (1 / 8 : ℝ)) ^ 2 = x ^ (1 / 4 : ℝ) := by
      rw [sq, ← Real.rpow_add hx_pos]; norm_num
    linarith
  -- Define h₆(n) = 0 if 2 ∣ n ∨ 3 ∣ n else h(n)
  let h₆ : ℕ → ℂ := fun n => if 2 ∣ n ∨ 3 ∣ n then 0 else h n
  have hh₆_1 : h₆ 1 = 1 := by simp [h₆, hh1]
  have hh₆_mul : ∀ m n : ℕ, Nat.Coprime m n → h₆ (m * n) = h₆ m * h₆ n := by
    intro m n hcop
    simp only [h₆]
    by_cases hm : 2 ∣ m ∨ 3 ∣ m
    · have hmn : 2 ∣ m * n ∨ 3 ∣ m * n := hm.imp (fun h => dvd_mul_of_dvd_left h n) (fun h => dvd_mul_of_dvd_left h n)
      simp [hm, hmn]
    · by_cases hn : 2 ∣ n ∨ 3 ∣ n
      · have hmn : 2 ∣ m * n ∨ 3 ∣ m * n := hn.imp (fun h => dvd_mul_of_dvd_right h m) (fun h => dvd_mul_of_dvd_right h m)
        simp [hm, hn, hmn]
      · have hmn : ¬ (2 ∣ m * n ∨ 3 ∣ m * n) := by
          rintro (h2 | h3)
          · rcases Nat.Prime.dvd_mul Nat.prime_two |>.1 h2 with h | h
            · exact hm (Or.inl h)
            · exact hn (Or.inl h)
          · rcases Nat.Prime.dvd_mul Nat.prime_three |>.1 h3 with h | h
            · exact hm (Or.inr h)
            · exact hn (Or.inr h)
        simp [hm, hn, hmn, hh_mul m n hcop]
  have hh₆_bd : ∀ n : ℕ, ‖h₆ n‖ ≤ 1 := by
    intro n; simp only [h₆]; split_ifs
    · simp
    · exact hh_bd n
  have hh₆_zero : ∀ n : ℕ, 2 ∣ n ∨ 3 ∣ n → h₆ n = 0 := by
    intro n hn; simp [h₆, hn]
  -- Factor ∑_{n ≤ N} h n by 2^a * 3^b
  set N := ⌊x⌋₊ with hN_def
  set AB := Finset.range (N + 1) ×ˢ Finset.range (N + 1) with hAB_def
  have hfactor : ∑ n ∈ Finset.Icc 1 N, h n =
      ∑ ab ∈ AB, h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n) := by
    -- Partition Icc 1 N by fiber g(n) = (n.factorization 2, n.factorization 3)
    have hfiber := Finset.sum_fiberwise_of_maps_to
      (s := Finset.Icc 1 N) (t := AB)
      (g := fun n => (n.factorization 2, n.factorization 3))
      (fun n hn => by
        simp only [Finset.mem_Icc] at hn
        simp only [AB, Finset.mem_product, Finset.mem_range]
        have ha : n.factorization 2 ≤ n := Nat.le_of_lt (Nat.lt_two_pow_self.trans_le
          (Nat.le_of_dvd hn.1 (Nat.ordProj_dvd n 2)))
        have hb : n.factorization 3 ≤ n := by
          have h1 : 3 ^ (n.factorization 3) ≤ n := Nat.le_of_dvd hn.1 (Nat.ordProj_dvd n 3)
          have h2 : n.factorization 3 < 2 ^ (n.factorization 3) := Nat.lt_two_pow_self
          have h3 : 2 ^ (n.factorization 3) ≤ 3 ^ (n.factorization 3) := Nat.pow_le_pow_left (by norm_num) _
          omega
        omega)
      h
    rw [← hfiber]
    refine Finset.sum_congr rfl fun ab hab => ?_
    set d := 2 ^ ab.1 * 3 ^ ab.2 with hd_def
    have hd_pos : 0 < d := by positivity
    have hfl : N / d = ⌊x / (d : ℝ)⌋₊ := by
      have hd_rpos : (0 : ℝ) < (d : ℝ) := by positivity
      rw [eq_comm, Nat.floor_eq_iff (by positivity)]
      constructor
      · rw [le_div_iff₀ hd_rpos]
        exact (by exact_mod_cast Nat.div_mul_le_self N d : ((N / d : ℕ) : ℝ) * (d : ℝ) ≤ (N : ℝ)).trans (Nat.floor_le hx_pos.le)
      · rw [div_lt_iff₀ hd_rpos]
        have h1 : N < (N / d + 1) * d := by have := Nat.lt_div_mul_add (a := N) hd_pos; linarith
        have h2 : (N : ℝ) + 1 ≤ ((N / d + 1) * d : ℕ) := by exact_mod_cast h1
        push_cast at h2
        linarith [Nat.lt_floor_add_one x]
    simp only [← hfl, Finset.mul_sum]
    have hsum_h6 : ∑ m ∈ Finset.Icc 1 (N / d), h (2 ^ ab.1) * h (3 ^ ab.2) * h₆ m =
        ∑ m ∈ (Finset.Icc 1 (N / d)).filter (fun m => ¬ (2 ∣ m ∨ 3 ∣ m)),
          h (2 ^ ab.1) * h (3 ^ ab.2) * h m := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [h₆]; split_ifs <;> simp
    rw [hsum_h6]
    refine Finset.sum_bij (fun n _ => n / d) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
      have ⟨hfac2, hfac3⟩ : n.factorization 2 = ab.1 ∧ n.factorization 3 = ab.2 := by
        rcases ab with ⟨a, b⟩; exact Prod.mk.inj hn.2
      have h2dvd : 2 ^ ab.1 ∣ n := by rw [← hfac2]; exact Nat.ordProj_dvd n 2
      have h3dvd : 3 ^ ab.2 ∣ n := by rw [← hfac3]; exact Nat.ordProj_dvd n 3
      have hcop23 : Nat.Coprime (2 ^ ab.1) (3 ^ ab.2) :=
        (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
      have hddvd : d ∣ n := hcop23.mul_dvd_of_dvd_of_dvd h2dvd h3dvd
      refine ⟨⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hddvd) hd_pos, Nat.div_le_div_right hn.1.2⟩, ?_⟩
      rintro (h2m | h3m)
      · have h2pow : 2 ^ (ab.1 + 1) ∣ n := by
          rcases h2m with ⟨k, hk⟩
          refine ⟨3 ^ ab.2 * k, ?_⟩
          have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hddvd).symm
          rw [hmul, hk, hd_def, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : n ≠ 0)).1 h2pow
        omega
      · have h3pow : 3 ^ (ab.2 + 1) ∣ n := by
          rcases h3m with ⟨k, hk⟩
          refine ⟨2 ^ ab.1 * k, ?_⟩
          have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hddvd).symm
          rw [hmul, hk, hd_def, pow_succ]; ring
        have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega : n ≠ 0)).1 h3pow
        omega
    · intro n₁ hn₁ n₂ hn₂ heq
      simp only [Finset.mem_filter] at hn₁ hn₂
      have ⟨hfac12, hfac13⟩ : n₁.factorization 2 = ab.1 ∧ n₁.factorization 3 = ab.2 := by
        rcases ab with ⟨a, b⟩; exact Prod.mk.inj hn₁.2
      have ⟨hfac22, hfac23⟩ : n₂.factorization 2 = ab.1 ∧ n₂.factorization 3 = ab.2 := by
        rcases ab with ⟨a, b⟩; exact Prod.mk.inj hn₂.2
      have hcop23 : Nat.Coprime (2 ^ ab.1) (3 ^ ab.2) :=
        (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
      have hd₁ : d ∣ n₁ := hcop23.mul_dvd_of_dvd_of_dvd
        (by rw [← hfac12]; exact Nat.ordProj_dvd n₁ 2)
        (by rw [← hfac13]; exact Nat.ordProj_dvd n₁ 3)
      have hd₂ : d ∣ n₂ := hcop23.mul_dvd_of_dvd_of_dvd
        (by rw [← hfac22]; exact Nat.ordProj_dvd n₂ 2)
        (by rw [← hfac23]; exact Nat.ordProj_dvd n₂ 3)
      rw [← Nat.mul_div_cancel' hd₁, ← Nat.mul_div_cancel' hd₂, heq]
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      refine ⟨d * m, ?_, Nat.mul_div_cancel_left m hd_pos⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hm_ne : m ≠ 0 := by omega
      have hfac2 : (d * m).factorization 2 = ab.1 := by
        rw [Nat.factorization_mul hd_pos.ne' hm_ne, Finsupp.add_apply, hd_def,
            Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
            Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by norm_num),
            Nat.factorization_eq_zero_of_not_dvd (fun h => hm.2 (Or.inl h))]
        omega
      have hfac3 : (d * m).factorization 3 = ab.2 := by
        rw [Nat.factorization_mul hd_pos.ne' hm_ne, Finsupp.add_apply, hd_def,
            Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
            Nat.Prime.factorization_pow Nat.prime_two, Nat.Prime.factorization_pow Nat.prime_three,
            Finsupp.single_eq_of_ne (by norm_num), Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd (fun h => hm.2 (Or.inr h))]
        omega
      exact ⟨⟨Nat.mul_pos hd_pos hm.1.1, (Nat.mul_le_mul_left d hm.1.2).trans (Nat.mul_div_le N d)⟩,
        Prod.ext hfac2 hfac3⟩
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_Icc] at hn
      have hcop23 : Nat.Coprime (2 ^ ab.1) (3 ^ ab.2) :=
        (Nat.prime_two.coprime_iff_not_dvd.2 (by norm_num)).pow ab.1 ab.2
      have ⟨hfac2, hfac3⟩ : n.factorization 2 = ab.1 ∧ n.factorization 3 = ab.2 := by
        rcases ab with ⟨a, b⟩; exact Prod.mk.inj hn.2
      have hddvd : d ∣ n := hcop23.mul_dvd_of_dvd_of_dvd
        (by rw [← hfac2]; exact Nat.ordProj_dvd n 2)
        (by rw [← hfac3]; exact Nat.ordProj_dvd n 3)
      have hcop_dm : Nat.Coprime d (n / d) := by
        refine Nat.Coprime.mul_left ?_ ?_
        · refine (Nat.prime_two.coprime_iff_not_dvd.2 ?_).pow_left ab.1
          intro h2m
          have h2pow : 2 ^ (ab.1 + 1) ∣ n := by
            rcases h2m with ⟨k, hk⟩
            refine ⟨3 ^ ab.2 * k, ?_⟩
            have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hddvd).symm
            rw [hmul, hk, hd_def, pow_succ]; ring
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by omega : n ≠ 0)).1 h2pow
          omega
        · refine (Nat.prime_three.coprime_iff_not_dvd.2 ?_).pow_left ab.2
          intro h3m
          have h3pow : 3 ^ (ab.2 + 1) ∣ n := by
            rcases h3m with ⟨k, hk⟩
            refine ⟨2 ^ ab.1 * k, ?_⟩
            have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hddvd).symm
            rw [hmul, hk, hd_def, pow_succ]; ring
          have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (by omega : n ≠ 0)).1 h3pow
          omega
      conv_lhs => rw [← Nat.mul_div_cancel' hddvd]
      rw [hh_mul d (n / d) hcop_dm, hd_def, hh_mul (2 ^ ab.1) (3 ^ ab.2) hcop23]
  -- Split AB into 2^a * 3^b ≤ T^2 and 2^a * 3^b > T^2
  rw [hfactor]
  have hsplit_AB : ∑ ab ∈ AB, h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n) =
      (∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
        h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)) +
      (∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
        h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)) := by
    rw [← Finset.sum_union]
    · congr 1; ext ab; simp only [Finset.mem_union, Finset.mem_filter]; constructor
      · intro hab; by_cases hle : ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2
        · exact Or.inl ⟨hab, hle⟩
        · exact Or.inr ⟨hab, lt_of_not_ge hle⟩
      · rintro (⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
    · refine Finset.disjoint_filter.2 fun ab _ h1 h2 => by linarith
  rw [hsplit_AB]
  -- Part A: 2^a * 3^b ≤ T^2
  have hpartA : ‖∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
      h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)‖ ≤
      3 * C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T) := by
    calc ‖∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
            h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)‖
        ≤ ∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
            ‖(∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => ?_)
          rw [norm_mul, norm_mul]
          calc ‖h (2 ^ ab.1)‖ * ‖h (3 ^ ab.2)‖ * ‖(∑ n ∈ Finset.Icc 1 ⌊_⌋₊, h₆ n)‖
              ≤ 1 * 1 * ‖(∑ n ∈ Finset.Icc 1 ⌊_⌋₊, h₆ n)‖ := by gcongr; exact hh_bd _; exact hh_bd _
            _ = ‖(∑ n ∈ Finset.Icc 1 ⌊_⌋₊, h₆ n)‖ := by ring
      _ ≤ ∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
            (C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T)) *
              (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hab_le : ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2 := (Finset.mem_filter.mp hab).2
          set d := ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) with hd_def
          have hd_pos : 0 < d := by positivity
          set y := x / d with hy_def
          have hy_ge_x34 : x ^ (3 / 4 : ℝ) ≤ y := by
            rw [hy_def, le_div_iff₀ hd_pos]
            have hmul : x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) = x := by
              rw [← Real.rpow_add hx_pos]; norm_num
            calc x ^ (3 / 4 : ℝ) * d ≤ x ^ (3 / 4 : ℝ) * x ^ (1 / 4 : ℝ) :=
                  mul_le_mul_of_nonneg_left (hab_le.trans hTsq_le) (by positivity)
              _ = x := hmul
          have hy_ge_x6 : x₆ ≤ y := by
            calc x₆ = (x₆ ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
                  rw [← Real.rpow_mul hx₆_pos.le]; norm_num
              _ ≤ x ^ (3 / 4 : ℝ) := Real.rpow_le_rpow (by positivity) hx_ge_x6 (by norm_num)
              _ ≤ y := hy_ge_x34
          -- Check T' := min T (Real.log y): since log y ≥ (3/4) log x ≥ (3/4) T, T' ≥ (3/4) T!
          have hy_pos : 0 < y := lt_of_lt_of_le hx₆_pos hy_ge_x6
          have hlogy_ge : (3 / 4 : ℝ) * Real.log x ≤ Real.log y := by
            have := Real.log_le_log (Real.rpow_pos_of_pos hx_pos _) hy_ge_x34
            rwa [Real.log_rpow hx_pos] at this
          set T' := min T (Real.log y) with hT'_def
          have hT'_ge1 : 1 ≤ T' := le_min hT1 (by linarith)
          have hT'_le_logy : T' ≤ Real.log y := min_le_right _ _
          have hT'_le_T : T' ≤ T := min_le_left _ _
          have hT'_ge_34T : (3 / 4 : ℝ) * T ≤ T' := le_min (by linarith) (by linarith)
          -- Lower bound M' := max 0 (M - 36) for h₆ on [1, ⌊y⌋₊]
          set M' := max 0 (M - 36) with hM'_def
          have hM'_hyp : ∀ τ : ℝ, |τ| ≤ T' →
              M' ≤ ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                (1 - (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
            intro τ hτ
            by_cases hM36 : M ≤ 36
            · have hM'0 : M' = 0 := max_eq_left (by linarith)
              rw [hM'0]
              refine Finset.sum_nonneg fun p hp => ?_
              have hp_pr := (Finset.mem_filter.mp hp).2
              have hre : (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re ≤ 1 := by
                calc (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re
                    ≤ ‖h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.re_le_norm _
                  _ = ‖h₆ p‖ * ‖Complex.exp ((-τ * Real.log (p : ℝ) : ℝ) * Complex.I)‖ := by
                      rw [norm_mul]; congr 3; push_cast; ring
                  _ = ‖h₆ p‖ * 1 := by rw [Complex.norm_exp_ofReal_mul_I]
                  _ ≤ 1 := by linarith [hh₆_bd p]
              exact div_nonneg (by linarith) (Nat.cast_nonneg p)
            · push_neg at hM36
              have hM'_eq : M' = M - 36 := max_eq_right (by linarith)
              rw [hM'_eq]
              have hMτ := hM τ (hτ.trans hT'_le_T)
              -- Compare ∑_{p ≤ x} (1 - Re(h p p^{-iτ}))/p with ∑_{p ≤ y} (1 - Re(h₆ p p^{-iτ}))/p
              have hdiff_le :
                  (∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime,
                    (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) -
                  (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                    (1 - (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) ≤ 36 := by
                have hy_le_x : y ≤ x := by
                  rw [hy_def, div_le_iff₀ hd_pos]
                  have : (1 : ℝ) ≤ d := by
                    rw [hd_def]
                    exact_mod_cast Nat.mul_pos (pow_pos (by norm_num : 0 < 2) ab.1) (pow_pos (by norm_num : 0 < 3) ab.2)
                  nlinarith
                have hsub_y : (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime ⊆ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime := by
                  intro p hp; simp only [Finset.mem_filter, Finset.mem_Icc] at hp ⊢
                  exact ⟨⟨hp.1.1, hp.1.2.trans (Nat.floor_mono hy_le_x)⟩, hp.2⟩
                rw [← Finset.sum_sdiff hsub_y]
                have htail_le : ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                    (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) ≤ 32 := by
                  calc ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                          (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)
                      ≤ ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                          2 * ((1 : ℝ) / (p : ℝ)) := by
                        refine Finset.sum_le_sum fun p hp => ?_
                        have hre : -1 ≤ (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re := by
                          have h1 : |(h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re| ≤ 1 := by
                            calc |(h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re|
                                ≤ ‖h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.abs_re_le_norm _
                              _ = ‖h p‖ * ‖Complex.exp ((-τ * Real.log (p : ℝ) : ℝ) * Complex.I)‖ := by
                                  rw [norm_mul]; congr 3; push_cast; ring
                              _ = ‖h p‖ * 1 := by rw [Complex.norm_exp_ofReal_mul_I]
                              _ ≤ 1 := by linarith [hh_bd p]
                          linarith [(abs_le.1 h1).1]
                        have : 0 ≤ (p : ℝ) := Nat.cast_nonneg p
                        rw [mul_one_div]; exact div_le_div_of_nonneg_right (by linarith) this
                    _ = 2 * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime \ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                          (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
                    _ ≤ 2 * ∑ p ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun p => Nat.Prime p ∧ y < (p : ℝ)),
                          (1 : ℝ) / (p : ℝ) := by
                        gcongr
                        intro p hp
                        simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp ⊢
                        refine ⟨hp.1.1, hp.1.2, ?_⟩
                        have hnot : ¬ p ≤ ⌊y⌋₊ := fun hle => hp.2 ⟨⟨hp.1.1.1, hle⟩, hp.1.2⟩
                        have : ⌊y⌋₊ < p := by omega
                        have h1 : (⌊y⌋₊ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast this
                        linarith [Nat.lt_floor_add_one y]
                    _ ≤ 2 * 16 := by gcongr; exact sum_inv_prime_tail_le x y hx_ge_e4 hy_ge_x34
                    _ = 32 := by ring
                have h23_le :
                    (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                      (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) -
                    (∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime,
                      (1 - (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) ≤ 4 := by
                  rw [← Finset.sum_sub_distrib]
                  let diff_term : ℕ → ℝ := fun p =>
                    (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) -
                    (1 - (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)
                  have hsub23 : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, diff_term p ≤
                      ∑ _p ∈ ({2, 3} : Finset ℕ), (2 : ℝ) := by
                    calc ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, diff_term p
                        = ∑ p ∈ ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p => p = 2 ∨ p = 3), diff_term p := by
                          conv_rhs => rw [Finset.sum_filter]
                          refine Finset.sum_congr rfl fun p hp => ?_
                          have hp_pr := (Finset.mem_filter.mp hp).2
                          split_ifs with h23
                          · rfl
                          · have hndvd : ¬ (2 ∣ p ∨ 3 ∣ p) := by
                              rintro (h2 | h3)
                              · exact h23 (Or.inl ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_pr).1 h2).symm)
                              · exact h23 (Or.inr ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp_pr).1 h3).symm)
                            simp [diff_term, h₆, hndvd]
                      _ ≤ ∑ _p ∈ ((Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime).filter (fun p => p = 2 ∨ p = 3), (2 : ℝ) := by
                          refine Finset.sum_le_sum fun p hp => ?_
                          have hp_pr := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
                          have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.one_le
                          have h1 : (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) ≤ 2 := by
                            have hab : |(h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re| ≤ 1 := by
                              calc |(h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re|
                                  ≤ ‖h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.abs_re_le_norm _
                                _ = ‖h p‖ * ‖Complex.exp ((-τ * Real.log (p : ℝ) : ℝ) * Complex.I)‖ := by
                                    rw [norm_mul]; congr 3; push_cast; ring
                                _ = ‖h p‖ * 1 := by rw [Complex.norm_exp_ofReal_mul_I]
                                _ ≤ 1 := by linarith [hh_bd p]
                            linarith [(abs_le.1 hab).1]
                          have h2 : 0 ≤ (1 - (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) := by
                            have hab : (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re ≤ 1 := by
                              calc (h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re
                                  ≤ ‖h₆ p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))‖ := Complex.re_le_norm _
                                _ = ‖h₆ p‖ * ‖Complex.exp ((-τ * Real.log (p : ℝ) : ℝ) * Complex.I)‖ := by
                                    rw [norm_mul]; congr 3; push_cast; ring
                                _ = ‖h₆ p‖ * 1 := by rw [Complex.norm_exp_ofReal_mul_I]
                                _ ≤ 1 := by linarith [hh₆_bd p]
                            exact div_nonneg (by linarith) (by linarith)
                          have h3 : (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ) ≤ 2 := by
                            rw [div_le_iff₀ (by linarith)]; linarith
                          simp only [diff_term]; linarith
                      _ ≤ ∑ _p ∈ ({2, 3} : Finset ℕ), (2 : ℝ) := by
                          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by norm_num)
                          intro p hp
                          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hp ⊢
                          exact hp.2
                  calc ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, diff_term p
                      ≤ ∑ _p ∈ ({2, 3} : Finset ℕ), (2 : ℝ) := hsub23
                    _ = 4 := by norm_num
                linarith
              linarith
          have hbound_y := hHal6 y T' M' hy_ge_x6 hT'_ge1 hT'_le_logy (le_max_left _ _)
            h₆ hh₆_1 hh₆_mul hh₆_bd hh₆_zero hM'_hyp
          have hshift : Real.exp (-M') * (M' + 1) + 1 / T' ≤
              Real.exp 40 * (Real.exp (-M) * (M + 1) + 1 / T) := by
            have hM'_ge : M - 36 ≤ M' := le_max_right _ _
            have hM'_le : M' ≤ M := max_le hM0 (by linarith)
            have hexp_le : Real.exp (-M') ≤ Real.exp 36 * Real.exp (-M) := by
              rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
            have h1 : Real.exp (-M') * (M' + 1) ≤ Real.exp 36 * (Real.exp (-M) * (M + 1)) := by
              have hM'_nn : 0 ≤ M' + 1 := by linarith [le_max_left 0 (M - 36)]
              calc Real.exp (-M') * (M' + 1) ≤ (Real.exp 36 * Real.exp (-M)) * (M + 1) := by
                    gcongr
                _ = Real.exp 36 * (Real.exp (-M) * (M + 1)) := by ring
            have h2 : 1 / T' ≤ (4 / 3) * (1 / T) := by
              rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
            have he36_40 : Real.exp 36 ≤ Real.exp 40 := Real.exp_le_exp.2 (by norm_num)
            have h43_40 : (4 / 3 : ℝ) ≤ Real.exp 40 := by linarith [Real.add_one_le_exp 40]
            have hpos1 : 0 ≤ Real.exp (-M) * (M + 1) := by positivity
            have hpos2 : 0 ≤ 1 / T := by positivity
            nlinarith
          have hd_inv : x / d = x * (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2) := by
            simp only [hd_def, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
            field_simp [hd_pos.ne']
          calc ‖(∑ n ∈ Finset.Icc 1 ⌊y⌋₊, h₆ n)‖ ≤ C₆ * y * (Real.exp (-M') * (M' + 1) + 1 / T') := hbound_y
            _ ≤ C₆ * y * (Real.exp 40 * (Real.exp (-M) * (M + 1) + 1 / T)) := by gcongr
            _ = (C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T)) *
                  (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2) := by rw [hy_def, hd_inv]; ring
      _ = (C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T)) *
            ∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
              (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2) := by rw [← Finset.mul_sum]
      _ ≤ (C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T)) * 3 := by
          gcongr
          calc ∑ ab ∈ AB.filter (fun ab => ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) ≤ T ^ 2),
                  (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2)
              ≤ ∑ ab ∈ AB, (((1 : ℝ) / 2) ^ ab.1 * ((1 : ℝ) / 3) ^ ab.2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ a ∈ Finset.range (N + 1), ((1 : ℝ) / 2) ^ a) *
                (∑ b ∈ Finset.range (N + 1), ((1 : ℝ) / 3) ^ b) := by
                simp only [AB]; rw [Finset.sum_product, Finset.sum_mul_sum]
            _ ≤ 2 * (3 / 2) := mul_le_mul (geom_half_sum_le (N + 1)) (geom_third_sum_le (N + 1))
                (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
            _ = 3 := by norm_num
      _ = 3 * C₆ * Real.exp 40 * x * (Real.exp (-M) * (M + 1) + 1 / T) := by ring
  -- Part B: 2^a * 3^b > T^2 (Rankin's trick!)
  have hpartB : ‖∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
      h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)‖ ≤
      12 * x * (1 / T) := by
    calc ‖∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
            h (2 ^ ab.1) * h (3 ^ ab.2) * (∑ n ∈ Finset.Icc 1 ⌊(x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ))⌋₊, h₆ n)‖
        ≤ ∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
            x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun ab _ => ?_)
          rw [norm_mul, norm_mul]
          calc ‖h (2 ^ ab.1)‖ * ‖h (3 ^ ab.2)‖ * ‖(∑ n ∈ Finset.Icc 1 ⌊_⌋₊, h₆ n)‖
              ≤ 1 * 1 * (x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)) := by
                gcongr
                · exact hh_bd _
                · exact hh_bd _
                · exact norm_Ssum_le h₆ hh₆_bd _ (by positivity)
            _ = x / ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) := by ring
      _ ≤ ∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
            (x / T) * ((1 / Real.sqrt 2) ^ ab.1 * (1 / Real.sqrt 3) ^ ab.2) := by
          refine Finset.sum_le_sum fun ab hab => ?_
          have hgt : T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) := (Finset.mem_filter.mp hab).2
          set d := ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ) with hd_def
          have hd_pos : 0 < d := by positivity
          have hT_le_sqd : T ≤ Real.sqrt d := by
            rw [Real.le_sqrt (by linarith) hd_pos.le]; exact hgt.le
          have hsqrt_pow : ∀ (a : ℝ), 0 ≤ a → ∀ k : ℕ, Real.sqrt (a ^ k) = (Real.sqrt a) ^ k := by
            intro a ha k
            induction k with
            | zero => simp
            | succ m ih => rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg ha m), ih]
          have hsqd : Real.sqrt d = (Real.sqrt 2) ^ ab.1 * (Real.sqrt 3) ^ ab.2 := by
            simp only [d, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
            rw [Real.sqrt_mul (by positivity), hsqrt_pow 2 (by norm_num), hsqrt_pow 3 (by norm_num)]
          have h1 : x / d ≤ (x / T) * (1 / Real.sqrt d) := by
            rw [mul_one_div, div_div, div_le_div_iff₀ hd_pos (mul_pos (by linarith) (Real.sqrt_pos.2 hd_pos))]
            have hmul : Real.sqrt d * Real.sqrt d = d := Real.mul_self_sqrt hd_pos.le
            have hTd : T * Real.sqrt d ≤ d := by nlinarith [Real.sqrt_pos.2 hd_pos]
            exact mul_le_mul_of_nonneg_left hTd hx_pos.le
          rw [hsqd] at h1
          have h2 : 1 / ((Real.sqrt 2) ^ ab.1 * (Real.sqrt 3) ^ ab.2) =
              (1 / Real.sqrt 2) ^ ab.1 * (1 / Real.sqrt 3) ^ ab.2 := by
            rw [one_div_pow, one_div_pow]; field_simp
          rwa [h2] at h1
      _ = (x / T) * ∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
            ((1 / Real.sqrt 2) ^ ab.1 * (1 / Real.sqrt 3) ^ ab.2) := by rw [← Finset.mul_sum]
      _ ≤ (x / T) * 12 := by
          gcongr
          calc ∑ ab ∈ AB.filter (fun ab => T ^ 2 < ((2 ^ ab.1 * 3 ^ ab.2 : ℕ) : ℝ)),
                  ((1 / Real.sqrt 2) ^ ab.1 * (1 / Real.sqrt 3) ^ ab.2)
              ≤ ∑ ab ∈ AB, ((1 / Real.sqrt 2) ^ ab.1 * (1 / Real.sqrt 3) ^ ab.2) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
            _ = (∑ a ∈ Finset.range (N + 1), (1 / Real.sqrt 2) ^ a) *
                (∑ b ∈ Finset.range (N + 1), (1 / Real.sqrt 3) ^ b) := by
                simp only [AB]; rw [Finset.sum_product, Finset.sum_mul_sum]
            _ ≤ 4 * 3 := mul_le_mul (geom_sqrt_half_sum_le (N + 1)) (geom_sqrt_third_sum_le (N + 1))
                (Finset.sum_nonneg fun _ _ => by positivity) (by norm_num)
            _ = 12 := by norm_num
      _ = 12 * x * (1 / T) := by ring
  refine (norm_add_le _ _).trans ?_
  have hposM : 0 ≤ Real.exp (-M) * (M + 1) := by positivity
  have hposT : 0 ≤ 1 / T := by positivity
  nlinarith [hpartA, hpartB]

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1
