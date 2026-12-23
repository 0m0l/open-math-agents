import OMAReductions.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
import Mathlib

/-!
# Reduction of `logRough_Y`-weighted Halász bound (`...H3.R1.H2.R1.H2`)

Reduces `H3.R1.H2.R1.H2` (`‖∑_{n ≤ u} 1_{Scond}(n) h(n) * logRough_Y(n)‖ ≤ C * C₁ * u * log u * (exp(-M₀/2) + (log X)^(-1/16))`)
to two self-contained subgoals:
1. (`H1`) Brun–Titchmarsh prime count in short intervals `(u, u + h]`:
   `#{p prime : u < p ≤ u + h} ≤ C * h / log h` for `u ≥ 2`, `h ≥ 2`.
2. (`H2`) Integral Halász bound for `1_{Scond} h`:
   `∫_{e^2}^u ‖∑_{n ≤ y} 1_{Scond}(n) h(n)‖ / y^2 dy ≤ C * C₁ * log u * (exp(-M₀/2) + (log X)^(-1/16))`.

Since `Scond` depends only on prime divisors `q ≤ Y` and `h` is completely multiplicative,
for every prime `p > Y` we have `1_{Scond}(p * m) h(p * m) = h(p) * 1_{Scond}(m) h(m)`.
Separating prime powers `p^k` (`k ≥ 2`) gives an `O(u)` error, and because
`p₀ = (2 / δ)^2 ≤ 4 * (log X)^(1/8) < Y = exp(sqrt(log X))`, EVERY prime `p > Y`
satisfies `p > p₀` and is handled directly by Brun–Titchmarsh short-interval smoothing.
-/

open Finset Real MeasureTheory
open scoped Classical BigOperators

namespace OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1

/-- Brun–Titchmarsh prime upper bound in short intervals `(u, u + h]`. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ u h : ℝ, 2 ≤ u → 2 ≤ h →
    (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
      C * h / Real.log h

/-- Integral Halász bound for `1_{Scond} h`, assuming a `Y`-smooth Euler-product bound. -/
def H2 : Prop :=
  ∃ C P₀ X₁ : ℝ, 0 < C ∧ ∀ X P₁ Q₁ u : ℝ, X₁ ≤ X → P₀ ≤ P₁ → Real.log Q₁ ^ (480 : ℕ) ≤ P₁ →
    P₁ ≤ Q₁ → Q₁ ≤ Real.exp (Real.sqrt (Real.log X)) → X / 2 ≤ u → u ≤ 2 * X →
    let Y : ℝ := Real.exp (Real.sqrt (Real.log X))
    let Scond : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ Y →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ (p : ℝ) ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∀ h : ℕ → ℂ, h 1 = 1 → (∀ m n : ℕ, h (m * n) = h m * h n) → (∀ n : ℕ, ‖h n‖ ≤ 1) →
    ∀ C₁ : ℝ, 1 ≤ C₁ →
    (∀ σ τ : ℝ, 1 + 1 / (2 * Real.log X) ≤ σ → σ ≤ 1 + 1 / (10 * Real.sqrt (Real.log X)) → |τ| ≤ X / 4 →
      let D_le : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)
      ‖∑' a : ℕ, if 1 ≤ a ∧ (∀ p : ℕ, p.Prime → p ∣ a → (p : ℝ) ≤ Y) ∧ a ∈ Scond
          then h a * (a : ℂ) ^ (-((σ : ℂ) + Complex.I * (τ : ℂ))) else 0‖ ≤
        C₁ * Real.log Y * Real.exp (-D_le / 2)) →
    let M₀ : ℝ := ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime, (1 - (h p).re) / (p : ℝ)
    M₀ < (1 / 8 : ℝ) * Real.log (Real.log X) →
    (∀ τ : ℝ, |τ| ≤ X / 4 →
      M₀ ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
        (1 - (h p * Complex.exp (-Complex.I * τ * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∫ y in Set.Icc (Real.exp 2) u,
      ‖∑ n ∈ Finset.Icc 1 ⌊y⌋₊, Scond.indicator h n‖ / y ^ 2 ≤
        C * C₁ * Real.log u * (Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ))

section Helpers

/-! ### Part 1: Elementary Chebyshev, Harmonic, and Prime-Power Bounds -/

private lemma prod_primes_Ioc_dvd_choose (m : ℕ) :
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
    · exfalso; rcases hp.2.dvd_mul.1 h with h' | h' <;> exact h2 h'
  exact Finset.prod_primes_dvd _ (fun p hp => (Finset.mem_filter.mp hp).2.prime) hsq

private lemma sum_log_primes_Ioc_le (m : ℕ) :
    ∑ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, Real.log (p : ℝ) ≤ (2 * m : ℝ) * Real.log 2 := by
  by_cases hm : m = 0
  · subst hm; simp
  · have hpos : 0 < Nat.choose (2 * m) m := Nat.choose_pos (by omega)
    have hle_nat : ∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p ≤ Nat.choose (2 * m) m :=
      Nat.le_of_dvd hpos (prod_primes_Ioc_dvd_choose m)
    have hchoose_le : Nat.choose (2 * m) m ≤ 2 ^ (2 * m) := by
      have h := Nat.sum_range_choose (2 * m)
      have hmem : m ∈ Finset.range (2 * m + 1) := Finset.mem_range.2 (by omega)
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem).trans h.le
    have hprod_le : ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
      exact_mod_cast hle_nat.trans hchoose_le
    have hprod_pos : (0 : ℝ) < ((∏ p ∈ (Finset.Ioc m (2 * m)).filter Nat.Prime, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod]
      exact Finset.prod_pos fun p hp => by
        have := (Finset.mem_filter.mp hp).2.pos; positivity
    have hlog := Real.log_le_log hprod_pos hprod_le
    rw [Nat.cast_prod, Real.log_prod (fun p hp => by
      have := (Finset.mem_filter.mp hp).2.pos; positivity), Real.log_pow] at hlog
    simpa [Nat.cast_mul] using hlog

private lemma chebyshev_theta_le (N : ℕ) :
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

private lemma harmonic_le_log_add_one (N : ℕ) (hN : 1 ≤ N) :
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

private lemma sum_log_prime_div_le (N : ℕ) (hN : 1 ≤ N) :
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

private lemma sum_log_div_sq_le (N : ℕ) :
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
      have hdiff_eq : 1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ) =
          (Real.sqrt (n : ℝ) - Real.sqrt ((n - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)) := by
        field_simp [hsq_pos.ne', hsqm1_pos.ne']
      rw [hdiff_eq, hnum, div_div]
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hsq_le : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
      have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
      have h1 : Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (n : ℝ) := by linarith
      have h2 : Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
        calc Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ)
            ≤ Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) := by gcongr
          _ = (n : ℝ) := hsq_sq
      calc (Real.sqrt (n : ℝ) + Real.sqrt ((n - 1 : ℕ) : ℝ)) * (Real.sqrt ((n - 1 : ℕ) : ℝ) * Real.sqrt (n : ℝ))
          ≤ (2 * Real.sqrt (n : ℝ)) * (n : ℝ) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = 2 * (n : ℝ) * Real.sqrt (n : ℝ) := by ring
    calc Real.log (n : ℝ) / ((n : ℝ) ^ 2)
        ≤ (2 * Real.sqrt (n : ℝ)) / ((n : ℝ) ^ 2) := by gcongr
      _ = 4 * (1 / (2 * (n : ℝ) * Real.sqrt (n : ℝ))) := by
          have hsq_sq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
          field_simp [hn_pos.ne', hsq_pos.ne']
          nlinarith
      _ ≤ 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by gcongr
  calc ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / ((n : ℝ) ^ 2)
      ≤ ∑ n ∈ Finset.Icc 2 N, 4 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) :=
        Finset.sum_le_sum fun n hn => hterm n (Finset.mem_Icc.mp hn).1
    _ = 4 * ∑ n ∈ Finset.Icc 2 N, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * 1 := by
        gcongr
        clear hterm
        induction N with
        | zero => simp
        | succ m ih =>
          by_cases hm : m < 1
          · have : m = 0 := by omega
            subst this; simp
          · by_cases hm1 : m = 1
            · subst hm1; norm_num
            · have hm2 : 2 ≤ m := by omega
              have hIcc : Finset.Icc 2 (m + 1) = insert (m + 1) (Finset.Icc 2 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              -- Telescoping sum equals 1 - 1 / sqrt(m+1) ≤ 1
              have htelesc : ∀ M : ℕ, 1 ≤ M →
                  ∑ n ∈ Finset.Icc 2 M, (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) =
                    1 - 1 / Real.sqrt (M : ℝ) := by
                intro M hM
                induction M with
                | zero => omega
                | succ k ihk =>
                  by_cases hk : k = 0
                  · subst hk; simp
                  · have hk1 : 1 ≤ k := by omega
                    have hI : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
                      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
                    rw [hI, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ihk hk1]
                    simp only [Nat.add_sub_cancel]; ring
              rw [htelesc (m + 1) (by omega)]
              have : 0 ≤ 1 / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
              linarith
    _ = 4 := by ring

private lemma norm_Ssum_le (g : ℕ → ℂ) (hg_bd : ∀ n, ‖g n‖ ≤ 1) (v : ℝ) (hv : 0 ≤ v) :
    ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n‖ ≤ v := by
  calc ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n‖
      ≤ ∑ n ∈ Finset.Icc 1 ⌊v⌋₊, ‖g n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊v⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_bd n
    _ = (⌊v⌋₊ : ℝ) := by simp
    _ ≤ v := Nat.floor_le hv

private lemma norm_Ssum_sub_le (g : ℕ → ℂ) (hg_bd : ∀ n, ‖g n‖ ≤ 1) {w v : ℝ} (hw : 0 ≤ w) (hwv : w ≤ v) :
    ‖∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n‖ - ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n‖ ≤ v - w + 1 := by
  have hsub : Finset.Icc 1 ⌊w⌋₊ ⊆ Finset.Icc 1 ⌊v⌋₊ :=
    Finset.Icc_subset_Icc_right (Nat.floor_mono hwv)
  have hdiff : (∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n) =
      ∑ n ∈ Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊, g n := by
    rw [← Finset.sum_sdiff hsub]; ring
  have h1 : ‖∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n‖ - ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n‖ ≤
      ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n) - (∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ := by
    rw [norm_sub_rev]; exact norm_sub_norm_le _ _
  have hcard : (Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊).card = ⌊v⌋₊ - ⌊w⌋₊ := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Nat.card_Icc, Nat.card_Icc]; omega
  have h2 : ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊, g n‖ ≤ ((⌊v⌋₊ - ⌊w⌋₊ : ℕ) : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊, g n‖
        ≤ ∑ n ∈ Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊, ‖g n‖ := norm_sum_le _ _
      _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊v⌋₊ \ Finset.Icc 1 ⌊w⌋₊, (1 : ℝ) := Finset.sum_le_sum fun n _ => hg_bd n
      _ = ((⌊v⌋₊ - ⌊w⌋₊ : ℕ) : ℝ) := by rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have h3 : ((⌊v⌋₊ - ⌊w⌋₊ : ℕ) : ℝ) ≤ v - w + 1 := by
    rw [Nat.cast_sub (Nat.floor_mono hwv)]
    have := Nat.floor_le (hw.trans hwv)
    have := Nat.lt_floor_add_one w
    linarith
  rw [hdiff] at h1
  linarith

/-! ### Part 2: Short-Interval Smoothing with Brun–Titchmarsh (`H1`) -/

private lemma measurable_norm_Ssum (g : ℕ → ℂ) :
    Measurable (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) := by
  have hf : (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) = (fun k : ℕ => ‖∑ n ∈ Finset.Icc 1 k, g n‖) ∘ Nat.floor := rfl
  rw [hf]
  exact (measurable_of_countable _).comp Nat.measurable_floor

private lemma integrableOn_norm_Ssum (g : ℕ → ℂ) (hg_bd : ∀ n, ‖g n‖ ≤ 1) (a b : ℝ) (ha : 0 ≤ a) :
    IntegrableOn (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) (Set.Icc a b) := by
  refine IntegrableOn.of_bound (measure_Icc_lt_top) (measurable_norm_Ssum g).aestronglyMeasurable (max 0 b) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  exact (norm_Ssum_le g hg_bd v (ha.trans hv.1)).trans (hv.2.trans (le_max_right 0 b))

private lemma integrableOn_norm_Ssum_div_sq (g : ℕ → ℂ) (hg_bd : ∀ n, ‖g n‖ ≤ 1) (a b : ℝ) (ha : 0 < a) :
    IntegrableOn (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) (Set.Icc a b) := by
  have hm : Measurable (fun v : ℝ => ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) :=
    (measurable_norm_Ssum g).div (measurable_id.pow_const 2)
  refine IntegrableOn.of_bound (measure_Icc_lt_top) hm.aestronglyMeasurable (1 / a) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with v hv
  have hv_pos : 0 < v := lt_of_lt_of_le ha hv.1
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2 ≤ v / v ^ 2 := by gcongr; exact norm_Ssum_le g hg_bd v hv_pos.le
    _ = 1 / v := by field_simp [hv_pos.ne']
    _ ≤ 1 / a := one_div_le_one_div_of_le ha hv.1

set_option maxHeartbeats 800000 in
private lemma sum_primes_gt_p0_le
    {C_BT : ℝ} (hC_BT : 0 < C_BT)
    (hBT : ∀ u h : ℝ, 2 ≤ u → 2 ≤ h →
      (((Finset.Icc 1 ⌊u + h⌋₊).filter (fun p => Nat.Prime p ∧ u < (p : ℝ))).card : ℝ) ≤
        C_BT * h / Real.log h)
    (g : ℕ → ℂ) (hg_bd : ∀ n, ‖g n‖ ≤ 1)
    {y δ : ℝ} (hy : Real.exp 4 ≤ y) (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1 / 2)
    (hp0_le : (2 / δ) ^ 2 ≤ y / Real.exp 2) :
    ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ (2 / δ) ^ 2 < (p : ℝ)),
      Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖ ≤
      (24 * C_BT) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) +
        (24 * C_BT + 8) * δ * y * Real.log y + 36 * y := by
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
  set S_mid := (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ) ∧ (p : ℝ) ≤ y / Real.exp 2)
  set S_hi := (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ) ∧ y / Real.exp 2 < (p : ℝ))
  have hsplit_p : ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter (fun p => Nat.Prime p ∧ p₀ < (p : ℝ)),
        Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖ =
      (∑ p ∈ S_mid, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖) +
      (∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖) := by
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
  have hhi_le : ∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖ ≤ 32 * y := by
    calc ∑ p ∈ S_hi, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖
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
          exact (norm_Ssum_le g hg_bd (y / (p : ℝ)) (by positivity)).trans (hdiv_lt.trans he2_le)
      _ = 8 * ∑ p ∈ S_hi, Real.log (p : ℝ) := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ 8 * ∑ p ∈ (Finset.Icc 1 ⌊y⌋₊).filter Nat.Prime, Real.log (p : ℝ) := by
          gcongr
          intro p hp; simp only [S_hi, Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.1⟩
      _ ≤ 8 * (4 * (⌊y⌋₊ : ℝ)) := by gcongr; exact chebyshev_theta_le ⌊y⌋₊
      _ ≤ 32 * y := by linarith [Nat.floor_le hy_pos.le]
  have hmid_pt : ∀ p ∈ S_mid,
      Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖ ≤
        (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
          Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
            (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v) +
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
    have hint_le : (δ * w) * ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ ≤
        (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) + (δ * w) * (δ * w + 1) := by
      have hconst : ∫ _v in Set.Icc w ((1 + δ) * w), (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ - (δ * w + 1)) =
          (δ * w) * (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ - (δ * w + 1)) := by
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by nlinarith)]
        ring
      have hmono : ∫ _v in Set.Icc w ((1 + δ) * w), (‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ - (δ * w + 1)) ≤
          ∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
        refine setIntegral_mono_on (integrableOn_const (by simp))
          (integrableOn_norm_Ssum g hg_bd w ((1 + δ) * w) hw_pos.le) measurableSet_Icc ?_
        intro v hv
        have := norm_Ssum_sub_le g hg_bd hw_pos.le hv.1
        linarith [hv.2]
      rw [hconst] at hmono
      linarith
    have havg : ‖(∑ n ∈ Finset.Icc 1 ⌊w⌋₊, g n)‖ ≤ (1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) + δ * w + 1 := by
      have hdw : 0 < δ * w := mul_pos hδ_pos hw_pos
      have h1 := (le_div_iff₀' hdw).2 hint_le
      rw [add_div, mul_div_cancel_left₀ _ hdw.ne'] at h1
      linarith [show (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) / (δ * w) =
        (1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) by ring]
    have hind_eq : (Real.log (p : ℝ) / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) =
        ∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
          Set.indicator (Set.Icc w ((1 + δ) * w))
            (fun v => (Real.log (p : ℝ) / (δ * w)) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v := by
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.2 hsub_Icc,
          integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left havg hlog_nn
    have hrew1 : Real.log (p : ℝ) * ((1 / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖)) =
        (Real.log (p : ℝ) / (δ * w)) * (∫ v in Set.Icc w ((1 + δ) * w), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) := by ring
    have hrew2 : Real.log (p : ℝ) * (δ * w) = δ * y * (Real.log (p : ℝ) / (p : ℝ)) := by
      rw [hw_def]; ring
    linarith [hind_eq, hrew1, hrew2]
  have hmid_sum := Finset.sum_le_sum hmid_pt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hmid_sum
  have hint_ind : ∀ p ∈ S_mid,
      IntegrableOn (fun v => Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
        (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v)
        (Set.Icc (Real.exp 2) ((1 + δ) * y)) := by
    intro p hp
    rw [integrableOn_indicator_iff measurableSet_Icc]
    have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.pos
    exact IntegrableOn.mono_set
      ((integrableOn_norm_Ssum g hg_bd (Real.exp 2) ((1 + δ) * y) he2_pos.le).const_mul _)
      Set.inter_subset_right
  rw [← integral_finset_sum S_mid hint_ind] at hmid_sum
  have hBT_sum : ∀ v ∈ Set.Icc (Real.exp 2) ((1 + δ) * y),
      (∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
          (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v) ≤
        (24 * C_BT) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) := by
    intro v hv
    have hv_pos : 0 < v := lt_of_lt_of_le he2_pos hv.1
    set Av : Finset ℕ := S_mid.filter (fun p : ℕ => v ∈ Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
    have hsum_eq : (∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
          (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v) =
        ∑ p ∈ Av, (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
      conv_rhs => rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Set.indicator]
    rw [hsum_eq]
    by_cases hAv_empty : Av = ∅
    · rw [hAv_empty, Finset.sum_empty]; positivity
    · set Mv := max p₀ (y / v) with hMv_def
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
      rcases Finset.nonempty_iff_ne_empty.2 hAv_empty with ⟨p_wit, hp_wit⟩
      have hMv_le_yv : Mv ≤ (1 + δ) * (y / v) := by
        simp only [Av, S_mid, Finset.mem_filter, Set.mem_Icc] at hp_wit
        have hp_pos : (0 : ℝ) < (p_wit : ℝ) := by exact_mod_cast hp_wit.1.2.1.pos
        have hp_le_yv : (p_wit : ℝ) ≤ (1 + δ) * (y / v) := by
          have h1 : v * (p_wit : ℝ) ≤ (1 + δ) * y := by
            have h2 : v ≤ (1 + δ) * y / (p_wit : ℝ) := by rw [mul_div_assoc]; exact hp_wit.2.2
            exact (le_div_iff₀ hp_pos).1 h2
          rw [← mul_div_assoc, le_div_iff₀ hv_pos]; linarith
        exact max_le (hp_wit.1.2.2.1.le.trans hp_le_yv) (by nlinarith [div_pos hy_pos hv_pos])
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
      have hcard_le : (Av.card : ℝ) ≤ C_BT * h₁ / Real.log h₁ := by
        have h1 : (Av.card : ℝ) ≤
            (((Finset.Icc 1 ⌊u₁ + h₁⌋₊).filter (fun p => Nat.Prime p ∧ u₁ < (p : ℝ))).card : ℝ) := by
          exact_mod_cast Finset.card_le_card hAv_sub
        exact h1.trans (hBT u₁ h₁ hu1_ge2 hh1_ge2)
      calc ∑ p ∈ Av, (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖
          ≤ ∑ _p ∈ Av, (Real.log (u₁ + h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_sub := hAv_sub hp
            simp only [Finset.mem_filter, Finset.mem_Icc] at hp_sub
            have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_sub.2.1.pos
            have hlogp_le : Real.log (p : ℝ) ≤ Real.log (u₁ + h₁) :=
              Real.log_le_log hp_pos ((Nat.floor_le (by linarith)).trans' (by exact_mod_cast hp_sub.1.2))
            have hp_mem := (Finset.mem_filter.mp hp).2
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
        _ = (Av.card : ℝ) * (Real.log (u₁ + h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ (C_BT * h₁ / Real.log h₁) * ((2 * Real.log h₁) * ((1 + δ) / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
            have hlog_nn : 0 ≤ Real.log (u₁ + h₁) := Real.log_nonneg (by linarith)
            gcongr
        _ = (2 * C_BT * (1 + δ) * (h₁ / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ := by
            field_simp [hlogh1_pos.ne', hδ_pos.ne', hv_pos.ne']
        _ ≤ (24 * C_BT) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) := by
            have hh1_div : h₁ / (δ * v) ≤ 2 * (1 + δ) * y / v ^ 2 := by
              rw [hh1_def, div_le_div_iff₀ (mul_pos hδ_pos hv_pos) (sq_pos_of_pos hv_pos)]
              have hMv_v : Mv * v ≤ (1 + δ) * y := (le_div_iff₀ hv_pos).1 (by rwa [← mul_div_assoc] at hMv_le_yv)
              calc 2 * δ * Mv * v ^ 2 = (2 * δ * v) * (Mv * v) := by ring
                _ ≤ (2 * δ * v) * ((1 + δ) * y) := mul_le_mul_of_nonneg_left hMv_v (by positivity)
                _ = 2 * (1 + δ) * y * (δ * v) := by ring
            have hcoeff : 2 * C_BT * (1 + δ) * (h₁ / (δ * v)) ≤ (24 * C_BT) * y / v ^ 2 := by
              calc 2 * C_BT * (1 + δ) * (h₁ / (δ * v))
                  ≤ 2 * C_BT * (1 + δ) * (2 * (1 + δ) * y / v ^ 2) := by gcongr
                _ = 4 * (1 + δ) ^ 2 * C_BT * y / v ^ 2 := by ring
                _ ≤ (24 * C_BT) * y / v ^ 2 := by
                    gcongr
                    have : (1 + δ) ^ 2 ≤ 9 / 4 := by nlinarith
                    nlinarith
            calc (2 * C_BT * (1 + δ) * (h₁ / (δ * v))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖
                ≤ ((24 * C_BT) * y / v ^ 2) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ :=
                  mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
              _ = (24 * C_BT) * y * (‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) := by ring
  have hint_bound : (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y),
      ∑ p ∈ S_mid, Set.indicator (Set.Icc (y / (p : ℝ)) ((1 + δ) * (y / (p : ℝ))))
        (fun v => (Real.log (p : ℝ) / (δ * (y / (p : ℝ)))) * ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖) v) ≤
      (24 * C_BT) * y * (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrable_finset_sum S_mid hint_ind)
      ((integrableOn_norm_Ssum_div_sq g hg_bd (Real.exp 2) ((1 + δ) * y) he2_pos).const_mul _)
      measurableSet_Icc hBT_sum
  have hint_split : (∫ v in Set.Icc (Real.exp 2) ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) ≤
      (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) + δ := by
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
      (integrableOn_norm_Ssum_div_sq g hg_bd (Real.exp 2) y he2_pos)
      ((integrableOn_norm_Ssum_div_sq g hg_bd y ((1 + δ) * y) hy_pos).mono_set Set.Ioc_subset_Icc_self)]
    have htail : ∫ v in Set.Ioc y ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2 ≤ δ := by
      calc ∫ v in Set.Ioc y ((1 + δ) * y), ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2
          ≤ ∫ _v in Set.Ioc y ((1 + δ) * y), (1 / y) := by
            refine setIntegral_mono_on
              ((integrableOn_norm_Ssum_div_sq g hg_bd y ((1 + δ) * y) hy_pos).mono_set Set.Ioc_subset_Icc_self)
              (integrableOn_const (by simp)) measurableSet_Ioc fun v hv => ?_
            have hv_pos : 0 < v := lt_trans hy_pos hv.1
            calc ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2 ≤ v / v ^ 2 := by gcongr; exact norm_Ssum_le g hg_bd v hv_pos.le
              _ = 1 / v := by field_simp [hv_pos.ne']
              _ ≤ 1 / y := one_div_le_one_div_of_le hy_pos hv.1.le
        _ = δ := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hy_le_dy]
            field_simp [hy_pos.ne']; ring
    linarith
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
  have hδy_le : (24 * C_BT) * y * δ ≤ (24 * C_BT) * δ * y * Real.log y := by
    have : 0 ≤ (24 * C_BT) * δ * y := by positivity
    nlinarith
  have hmid_final : ∑ p ∈ S_mid, Real.log (p : ℝ) * ‖(∑ n ∈ Finset.Icc 1 ⌊(y / (p : ℝ))⌋₊, g n)‖ ≤
      (24 * C_BT) * y * (∫ v in Set.Icc (Real.exp 2) y, ‖(∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n)‖ / v ^ 2) +
        (24 * C_BT + 8) * δ * y * Real.log y + 4 * y := by
    have h1 := hint_bound.trans (mul_le_mul_of_nonneg_left hint_split (by positivity))
    linarith
  linarith

/-! ### Part 3: Splitting `logRough_Y` into Primes (`k = 1`) and Prime Powers (`k ≥ 2`) -/

private lemma floor_div_eq_nat_div (u : ℝ) (hu : 0 ≤ u) (d : ℕ) (hd : 0 < d) :
    ⌊u / (d : ℝ)⌋₊ = ⌊u⌋₊ / d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hd_pos]
    have h1 : ((⌊u⌋₊ / d : ℕ) : ℝ) * (d : ℝ) ≤ (⌊u⌋₊ : ℝ) := by exact_mod_cast Nat.div_mul_le_self ⌊u⌋₊ d
    exact h1.trans (Nat.floor_le hu)
  · rw [div_lt_iff₀ hd_pos]
    have h1 : ⌊u⌋₊ < (⌊u⌋₊ / d + 1) * d := by
      have := Nat.lt_div_mul_add (a := ⌊u⌋₊) hd; linarith
    have h2 : (⌊u⌋₊ : ℝ) + 1 ≤ (((⌊u⌋₊ / d + 1) * d : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast at h2
    linarith [Nat.lt_floor_add_one u]

private lemma sum_logRough_decomp
    (u Y : ℝ) (hu : 2 ≤ u) (hY : 0 ≤ Y)
    (h : ℕ → ℂ) (hhmul : ∀ m n : ℕ, h (m * n) = h m * h n) (hhbnd : ∀ n : ℕ, ‖h n‖ ≤ 1)
    (Scond : Set ℕ)
    (hScond_mul : ∀ p m : ℕ, p.Prime → Y < (p : ℝ) → (p * m ∈ Scond ↔ m ∈ Scond)) :
    ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
      Scond.indicator h n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤
    (∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ)),
      Real.log (p : ℝ) * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, Scond.indicator h m‖) + 8 * u := by
  set N := ⌊u⌋₊
  set g : ℕ → ℂ := Scond.indicator h
  have hg_bd : ∀ n, ‖g n‖ ≤ 1 := fun n => by
    by_cases hn : n ∈ Scond
    · simp only [g, Set.indicator_of_mem hn]; exact hhbnd n
    · simp only [g, Set.indicator_of_notMem hn, norm_zero]; norm_num
  have hg_mul : ∀ p m : ℕ, p.Prime → Y < (p : ℝ) → g (p * m) = h p * g m := by
    intro p m hp hpY
    by_cases hm : m ∈ Scond
    · have hpm : p * m ∈ Scond := (hScond_mul p m hp hpY).2 hm
      simp only [g, Set.indicator_of_mem hm, Set.indicator_of_mem hpm, hhmul]
    · have hpm : p * m ∉ Scond := fun h1 => hm ((hScond_mul p m hp hpY).1 h1)
      simp only [g, Set.indicator_of_notMem hm, Set.indicator_of_notMem hpm, mul_zero]
  -- Split factorization p = 1 + (factorization p - 1) for p ∈ n.primeFactors
  have hsplit_n : ∀ n ∈ Finset.Icc 1 N,
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
        (n.factorization p : ℝ) * Real.log (p : ℝ)) =
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)), Real.log (p : ℝ)) +
      (∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
        ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)) := by
    intro n _
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hmem : p ∈ n.primeFactors := (Finset.mem_filter.mp hp).1
    have hpos : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem)
    rw [Nat.cast_sub hpos, Nat.cast_one]; ring
  have hsum_split :
      (∑ n ∈ Finset.Icc 1 N, g n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) =
      (∑ n ∈ Finset.Icc 1 N, g n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)), Real.log (p : ℝ) : ℝ) : ℂ)) +
      (∑ n ∈ Finset.Icc 1 N, g n *
        ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [hsplit_n n hn, Complex.ofReal_add, mul_add]
  rw [hsum_split]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- k = 1 part: swap sum over n and p, use g (p * m) = h p * g m
    have hswap :
        (∑ n ∈ Finset.Icc 1 N, g n *
          ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)), Real.log (p : ℝ) : ℝ) : ℂ)) =
        ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ)),
          (Real.log (p : ℝ) : ℂ) * h p * (∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m) := by
      have h1 : ∀ n ∈ Finset.Icc 1 N,
          g n * ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)), Real.log (p : ℝ) : ℝ) : ℂ) =
          ∑ p ∈ (Finset.Icc 1 N).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ)),
            if p ∣ n then g n * (Real.log (p : ℝ) : ℂ) else 0 := by
        intro n hn
        have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
        have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
        rw [Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext p
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_Icc]
        constructor
        · rintro ⟨⟨hp, hpn, _⟩, hpY⟩
          exact ⟨⟨⟨hp.pos, (Nat.le_of_dvd hn_pos hpn).trans hn_le⟩, hp, hpY⟩, hpn⟩
        · rintro ⟨⟨_, hp, hpY⟩, hpn⟩
          exact ⟨⟨hp, hpn, hn_pos.ne'⟩, hpY⟩
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
      have hpY : Y < (p : ℝ) := (Finset.mem_filter.mp hp).2.2
      rw [← Finset.sum_filter, floor_div_eq_nat_div u (by linarith) p hp_pr.pos, Finset.mul_sum]
      refine Finset.sum_bij (fun n _ => n / p) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hp_pr.pos, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro m hm
        simp only [Finset.mem_Icc] at hm
        refine ⟨p * m, ?_, Nat.mul_div_cancel_left m hp_pr.pos⟩
        simp only [Finset.mem_filter, Finset.mem_Icc]
        exact ⟨⟨Nat.mul_pos hp_pr.pos hm.1, (Nat.mul_le_mul_left p hm.2).trans (Nat.mul_div_le N p)⟩, dvd_mul_right p m⟩
      · intro n hn
        simp only [Finset.mem_filter] at hn
        conv_lhs => rw [← Nat.mul_div_cancel' hn.2]
        rw [hg_mul p (n / p) hp_pr hpY]; ring
    rw [hswap]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_pr : p.Prime := (Finset.mem_filter.mp hp).2.1
    rw [norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))]
    calc Real.log (p : ℝ) * ‖h p‖ * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m‖
        ≤ Real.log (p : ℝ) * 1 * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m‖ := by gcongr; exact hhbnd p
      _ = Real.log (p : ℝ) * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m‖ := by ring
  · -- k ≥ 2 part: bounded by 8 * u via ∑_{p ≤ N} (log p) * ∑_{k ≥ 2} (u / p^k) ≤ 2 * u * ∑ (log p) / p^2 ≤ 8 * u
    set K := Nat.log 2 N + 2
    have hpt : ∀ n ∈ Finset.Icc 1 N,
        ‖g n * ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
          ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤
        ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ n then (1 : ℝ) else 0) := by
      intro n hn
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hn).2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p hp =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
          exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))]
      calc ‖g n‖ * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ)
          ≤ 1 * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
            gcongr; exact hg_bd n
        _ = ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := one_mul _
        _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_le)))
            intro p hp
            have hmem := (Finset.mem_filter.mp hp).1
            have hp_pr := Nat.prime_of_mem_primeFactors hmem
            have hpn := Nat.dvd_of_mem_primeFactors hmem
            exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp_pr.two_le, (Nat.le_of_dvd hn_pos hpn).trans hn_le⟩, hp_pr⟩
        _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
              Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ n then (1 : ℝ) else 0) := by
            refine Finset.sum_le_sum fun p hp => ?_
            have hp_pr := (Finset.mem_filter.mp hp).2
            rw [mul_comm]
            refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by exact_mod_cast hp_pr.one_le))
            have hfac_le_K : n.factorization p ≤ K := by
              have h2pow : 2 ^ (n.factorization p) ≤ N := by
                calc 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) := Nat.pow_le_pow_left hp_pr.two_le _
                  _ ≤ n := Nat.le_of_dvd hn_pos (Nat.ordProj_dvd n p)
                  _ ≤ N := hn_le
              have hlog := Nat.le_log_of_pow_le (by norm_num : 1 < 2) h2pow
              omega
            have hsub_k : Finset.Icc 2 (n.factorization p) ⊆ (Finset.Icc 2 K).filter (fun k => p ^ k ∣ n) := by
              intro k hk
              simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
              exact ⟨⟨hk.1, hk.2.trans hfac_le_K⟩, (hp_pr.pow_dvd_iff_le_factorization hn_pos.ne').2 hk.2⟩
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard_le : n.factorization p - 1 ≤ ((Finset.Icc 2 K).filter (fun k => p ^ k ∣ n)).card := by
              calc n.factorization p - 1 = (Finset.Icc 2 (n.factorization p)).card := by rw [Nat.card_Icc]; omega
                _ ≤ ((Finset.Icc 2 K).filter (fun k => p ^ k ∣ n)).card := Finset.card_le_card hsub_k
            exact_mod_cast hcard_le
    calc ‖∑ n ∈ Finset.Icc 1 N, g n *
            ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 N, ‖g n *
            ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
              ((n.factorization p - 1 : ℕ) : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 N, ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 K, if p ^ k ∣ n then (1 : ℝ) else 0) :=
          Finset.sum_le_sum hpt
      _ = ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
            Real.log (p : ℝ) * (∑ k ∈ Finset.Icc 2 K, ∑ n ∈ Finset.Icc 1 N, if p ^ k ∣ n then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) * (2 * u / (p : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun p hp => ?_
          have hp_pr := (Finset.mem_filter.mp hp).2
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp_pr.two_le
          refine mul_le_mul_of_nonneg_left ?_ (Real.log_nonneg (by linarith))
          have hcount : ∀ k ∈ Finset.Icc 2 K,
              (∑ n ∈ Finset.Icc 1 N, if p ^ k ∣ n then (1 : ℝ) else 0) ≤ u / (p : ℝ) ^ k := by
            intro k _
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
            have hcard : ((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card ≤ N / p ^ k := by
              have hpk_pos : 0 < p ^ k := pow_pos hp_pr.pos k
              have hbij : ((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card ≤ (Finset.Icc 1 (N / p ^ k)).card := by
                refine Finset.card_le_card_of_injOn (fun n => n / p ^ k) ?_ ?_
                · intro n hn
                  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
                  exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hpk_pos, Nat.div_le_div_right hn.1.2⟩
                · intro n₁ hn₁ n₂ hn₂ heq
                  simp only [Finset.mem_coe, Finset.mem_filter] at hn₁ hn₂
                  dsimp only at heq
                  rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
              simpa using hbij
            have hle1 : (((Finset.Icc 1 N).filter (fun n => p ^ k ∣ n)).card : ℝ) ≤ ((N / p ^ k : ℕ) : ℝ) := by
              exact_mod_cast hcard
            have hle2 : ((N / p ^ k : ℕ) : ℝ) ≤ u / (p : ℝ) ^ k := by
              rw [le_div_iff₀ (by positivity)]
              have h1 : ((N / p ^ k : ℕ) : ℝ) * ((p ^ k : ℕ) : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast Nat.div_mul_le_self N (p ^ k)
              push_cast at h1
              exact h1.trans (Nat.floor_le (by linarith))
            exact hle1.trans hle2
          calc ∑ k ∈ Finset.Icc 2 K, ∑ n ∈ Finset.Icc 1 N, (if p ^ k ∣ n then (1 : ℝ) else 0)
              ≤ ∑ k ∈ Finset.Icc 2 K, u / (p : ℝ) ^ k := Finset.sum_le_sum hcount
            _ = u * ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (p : ℝ)) ^ k := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by rw [one_div_pow]; ring
            _ ≤ u * (2 / (p : ℝ) ^ 2) := by
                gcongr
                have hgeom : ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (p : ℝ)) ^ k ≤ 2 / (p : ℝ) ^ 2 := by
                  have hsub : Finset.Icc 2 K ⊆ (Finset.range (K + 1)).image (fun j => j + 2) := by
                    intro k hk
                    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range] at hk ⊢
                    exact ⟨k - 2, by omega, by omega⟩
                  have h1 : ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (p : ℝ)) ^ k ≤
                      ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ (j + 2) := by
                    calc ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (p : ℝ)) ^ k
                        ≤ ∑ k ∈ (Finset.range (K + 1)).image (fun j => j + 2), ((1 : ℝ) / (p : ℝ)) ^ k :=
                          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
                      _ = ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ (j + 2) :=
                          Finset.sum_image (fun _ _ _ _ h => by omega)
                  have h2 : ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ (j + 2) =
                      ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [pow_add]; ring
                  have h3 : ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ j ≤ 2 := by
                    rw [geom_sum_eq (by
                      intro heq
                      have : (1 : ℝ) = (p : ℝ) := by field_simp [(by linarith : (p : ℝ) ≠ 0)] at heq; linarith
                      linarith)]
                    have hpos1 : (0 : ℝ) < 1 - 1 / (p : ℝ) := by
                      have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                      linarith
                    have hnum : ((1 : ℝ) / (p : ℝ)) ^ (K + 1) - 1 = -(1 - ((1 : ℝ) / (p : ℝ)) ^ (K + 1)) := by ring
                    have hden : (1 : ℝ) / (p : ℝ) - 1 = -(1 - 1 / (p : ℝ)) := by ring
                    rw [hnum, hden, neg_div_neg_eq, div_le_iff₀ hpos1]
                    have : 0 ≤ ((1 : ℝ) / (p : ℝ)) ^ (K + 1) := by positivity
                    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
                    linarith
                  calc ∑ k ∈ Finset.Icc 2 K, ((1 : ℝ) / (p : ℝ)) ^ k
                      ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * ∑ j ∈ Finset.range (K + 1), ((1 : ℝ) / (p : ℝ)) ^ j := h1.trans h2.le
                    _ ≤ ((1 : ℝ) / (p : ℝ)) ^ 2 * 2 := by gcongr
                    _ = 2 / (p : ℝ) ^ 2 := by rw [one_div_pow]; ring
                exact hgeom
            _ = 2 * u / (p : ℝ) ^ 2 := by ring
      _ = 2 * u * ∑ p ∈ (Finset.Icc 2 N).filter Nat.Prime, Real.log (p : ℝ) / (p : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by ring
      _ ≤ 2 * u * ∑ n ∈ Finset.Icc 2 N, Real.log (n : ℝ) / (n : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (f := fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ 2)
              (Finset.filter_subset Nat.Prime (Finset.Icc 2 N)) (fun n hn _ => by
                have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by have := (Finset.mem_Icc.mp hn).1; omega : 1 ≤ n)
                exact div_nonneg (Real.log_nonneg this) (by positivity)))
            (by positivity)
      _ ≤ 2 * u * 4 := by gcongr; exact sum_log_div_sq_le N
      _ = 8 * u := by ring

end Helpers

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2
  rcases h1 with ⟨C_BT, hC_BT, hBT⟩
  rcases h2 with ⟨C_Int, P₀, X₂, hC_Int, hInt⟩
  refine ⟨24 * C_BT * C_Int + 24 * C_BT + 100, P₀, max X₂ (Real.exp 10000), by positivity, ?_⟩
  intro X P₁ Q₁ u hX hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi Y Scond h hh1 hhmul hhbnd C₁ hC₁ hSmooth M₀ hM₀_lt hM₀_min
  have hX_ge_X₂ : X₂ ≤ X := (le_max_left _ _).trans hX
  have hX_ge_e10000 : Real.exp 10000 ≤ X := (le_max_right _ _).trans hX
  have hX_pos : 0 < X := lt_of_lt_of_le (Real.exp_pos 10000) hX_ge_e10000
  have hlogX_ge : 10000 ≤ Real.log X := by
    rw [← Real.log_exp 10000]; exact Real.log_le_log (Real.exp_pos 10000) hX_ge_e10000
  have hlogX_pos : 0 < Real.log X := by linarith
  have hsq_ge : 100 ≤ Real.sqrt (Real.log X) := by
    rw [show (100 : ℝ) = Real.sqrt 10000 by norm_num]; exact Real.sqrt_le_sqrt hlogX_ge
  have hu_pos : 0 < u := by linarith
  have hlogu_ge : 5000 ≤ Real.log u := by
    have h1 : Real.log (X / 2) ≤ Real.log u := Real.log_le_log (by linarith) hu_lo
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlogu_ge_half : (1 / 2 : ℝ) * Real.log X ≤ Real.log u := by
    have h1 : Real.log (X / 2) ≤ Real.log u := Real.log_le_log (by linarith) hu_lo
    rw [Real.log_div hX_pos.ne' (by norm_num)] at h1
    have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hu_ge_e4 : Real.exp 4 ≤ u := by
    have := Real.exp_le_exp.2 (show (4 : ℝ) ≤ Real.log u by linarith)
    rwa [Real.exp_log hu_pos] at this
  have hu_ge2 : 2 ≤ u := by linarith [Real.add_one_le_exp (4 : ℝ)]
  set δ : ℝ := Real.exp (-M₀ / 2) + 1 / Real.log X ^ (1 / 16 : ℝ) with hδ_def
  have hδ_pos : 0 < δ := by positivity
  by_cases hδ_large : 1 / 2 ≤ δ
  · -- Trivial bound: logRough_Y(n) ≤ log n ≤ log u
    have htriv : ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
        Scond.indicator h n *
          ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
            (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖ ≤ u * Real.log u := by
      calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
              Scond.indicator h n *
                ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
                  (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖
          ≤ ∑ n ∈ Finset.Icc 1 ⌊u⌋₊, Real.log u := by
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
            have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
            have hn_le : (n : ℝ) ≤ u := (Nat.cast_le.2 (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le hu_pos.le)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun p hp =>
              mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))]
            have hg1 : ‖Scond.indicator h n‖ ≤ 1 := by
              by_cases hmem : n ∈ Scond
              · rw [Set.indicator_of_mem hmem]; exact hhbnd n
              · rw [Set.indicator_of_notMem hmem, norm_zero]; norm_num
            have hlog_le : ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
                (n.factorization p : ℝ) * Real.log (p : ℝ) ≤ Real.log (n : ℝ) := by
              calc ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
                      (n.factorization p : ℝ) * Real.log (p : ℝ)
                  ≤ ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log (p : ℝ) :=
                    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun p hp _ =>
                      mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                        exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le))
                _ = Real.log (n : ℝ) := by
                    have hprod : (n : ℝ) = ∏ p ∈ n.primeFactors, (p : ℝ) ^ (n.factorization p) := by
                      conv_lhs => rw [← Nat.factorization_prod_pow_eq_self hn_pos.ne']
                      rw [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
                      exact Finset.prod_congr rfl fun p _ => by simp
                    conv_rhs => rw [hprod]
                    rw [Real.log_prod fun p hp => by
                      have := (Nat.prime_of_mem_primeFactors hp).pos; positivity]
                    exact Finset.sum_congr rfl fun p _ => by rw [Real.log_pow]
            have hlog_u : Real.log (n : ℝ) ≤ Real.log u :=
              Real.log_le_log (by exact_mod_cast hn_pos) hn_le
            calc ‖Scond.indicator h n‖ * ∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
                    (n.factorization p : ℝ) * Real.log (p : ℝ)
                ≤ 1 * Real.log u := mul_le_mul hg1 (hlog_le.trans hlog_u)
                  (Finset.sum_nonneg fun p hp => mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by
                    exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).one_le)))
                  zero_le_one
              _ = Real.log u := one_mul _
        _ = (⌊u⌋₊ : ℝ) * Real.log u := by simp
        _ ≤ u * Real.log u := mul_le_mul_of_nonneg_right (Nat.floor_le hu_pos.le) (by linarith)
    have hcoeff : 1 ≤ (24 * C_BT * C_Int + 24 * C_BT + 100) * C₁ * δ := by
      have h1 : 2 ≤ 24 * C_BT * C_Int + 24 * C_BT + 100 := by
        linarith [show 0 ≤ 24 * C_BT * C_Int + 24 * C_BT by positivity]
      have h2 : 2 * 1 * (1 / 2 : ℝ) ≤ (24 * C_BT * C_Int + 24 * C_BT + 100) * C₁ * δ := by gcongr
      linarith
    calc ‖∑ n ∈ Finset.Icc 1 ⌊u⌋₊,
            Scond.indicator h n *
              ((∑ p ∈ n.primeFactors.filter (fun p : ℕ => Y < (p : ℝ)),
                (n.factorization p : ℝ) * Real.log (p : ℝ) : ℝ) : ℂ)‖
        ≤ 1 * (u * Real.log u) := by linarith
      _ ≤ ((24 * C_BT * C_Int + 24 * C_BT + 100) * C₁ * δ) * (u * Real.log u) :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
      _ = (24 * C_BT * C_Int + 24 * C_BT + 100) * C₁ * u * Real.log u * δ := by ring
  · push_neg at hδ_large
    have hδ_le : δ ≤ 1 / 2 := hδ_large.le
    -- Verify Scond invariance under multiplying by a prime p > Y
    have hScond_mul : ∀ p m : ℕ, p.Prime → Y < (p : ℝ) → (p * m ∈ Scond ↔ m ∈ Scond) := by
      intro p m hp hpY
      constructor
      · intro hpm j hj hQjY
        obtain ⟨q, hq, hqdvd, hlo, hhi⟩ := hpm j hj hQjY
        have hqp : q ≠ p := fun heq => by subst heq; linarith
        have hqm : q ∣ m := (hq.dvd_mul.1 hqdvd).resolve_left fun hqp_dvd =>
          hqp ((Nat.prime_dvd_prime_iff_eq hq hp).1 hqp_dvd)
        exact ⟨q, hq, hqm, hlo, hhi⟩
      · intro hm j hj hQjY
        obtain ⟨q, hq, hqm, hlo, hhi⟩ := hm j hj hQjY
        exact ⟨q, hq, dvd_mul_of_dvd_right hqm p, hlo, hhi⟩
    -- Step 1: Decompose logRough_Y sum into primes > Y and prime powers
    have hdecomp := sum_logRough_decomp u Y hu_ge2 (Real.exp_pos _).le h hhmul hhbnd Scond hScond_mul
    -- Step 2: Show p₀ = (2 / δ)^2 ≤ Y ≤ u / exp 2
    have hp0_le_Y : (2 / δ) ^ 2 ≤ Y := by
      have hδ_ge : 1 / Real.log X ^ (1 / 16 : ℝ) ≤ δ := by
        have : 0 ≤ Real.exp (-M₀ / 2) := (Real.exp_pos _).le
        linarith
      have hinv_le : 2 / δ ≤ 2 * Real.log X ^ (1 / 16 : ℝ) := by
        rw [div_le_iff₀ hδ_pos]
        have h1 := (div_le_iff₀ (Real.rpow_pos_of_pos hlogX_pos (1 / 16 : ℝ))).1 hδ_ge
        nlinarith
      have hsq_le : (2 / δ) ^ 2 ≤ 4 * Real.log X ^ (1 / 8 : ℝ) := by
        have h1 : (2 / δ) ^ 2 ≤ (2 * Real.log X ^ (1 / 16 : ℝ)) ^ 2 :=
          sq_le_sq' (by linarith [show 0 < 2 / δ by positivity]) hinv_le
        have h2 : (2 * Real.log X ^ (1 / 16 : ℝ)) ^ 2 = 4 * Real.log X ^ (1 / 8 : ℝ) := by
          have hr : (Real.log X ^ (1 / 16 : ℝ)) ^ 2 = Real.log X ^ (1 / 8 : ℝ) := by
            rw [sq, ← Real.rpow_add hlogX_pos]; norm_num
          rw [mul_pow, hr]; norm_num
        linarith
      have hrpow_le : Real.log X ^ (1 / 8 : ℝ) ≤ Real.sqrt (Real.log X) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h4sq_le_Y : 4 * Real.sqrt (Real.log X) ≤ Y := by
        -- t := sqrt(log X) ≥ 100 ⇒ exp(t) ≥ exp(t/2) * exp(t/2) ≥ (1 + t/2)^2 ≥ 4 * t
        set t := Real.sqrt (Real.log X)
        have ht_ge : 100 ≤ t := hsq_ge
        have h1 : 1 + t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
        have h2 : Real.exp t = Real.exp (t / 2) * Real.exp (t / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        have h3 : (1 + t / 2) * (1 + t / 2) ≤ Real.exp t := by
          rw [h2]; exact mul_le_mul h1 h1 (by positivity) (Real.exp_pos _).le
        nlinarith
      linarith
    have hY_le_ue2 : Y ≤ u / Real.exp 2 := by
      rw [le_div_iff₀ (Real.exp_pos 2)]
      have hsq_le_logX : Real.sqrt (Real.log X) + 2 ≤ Real.log u := by
        have hsq_le : Real.sqrt (Real.log X) ≤ (1 / 100 : ℝ) * Real.log X := by
          have h1 : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
            Real.mul_self_sqrt hlogX_pos.le
          nlinarith
        linarith
      have hexp := Real.exp_le_exp.2 hsq_le_logX
      rw [Real.exp_add, Real.exp_log hu_pos] at hexp
      exact hexp
    have hp0_le_ue2 : (2 / δ) ^ 2 ≤ u / Real.exp 2 := hp0_le_Y.trans hY_le_ue2
    -- Step 3: Enlarge p > Y to p > p₀ and apply sum_primes_gt_p0_le
    set g : ℕ → ℂ := Scond.indicator h
    have hg_bd : ∀ n, ‖g n‖ ≤ 1 := fun n => by
      by_cases hn : n ∈ Scond
      · simp only [g, Set.indicator_of_mem hn]; exact hhbnd n
      · simp only [g, Set.indicator_of_notMem hn, norm_zero]; norm_num
    have hsub_p : ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p => Nat.Prime p ∧ Y < (p : ℝ)),
        Real.log (p : ℝ) * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m‖ ≤
        ∑ p ∈ (Finset.Icc 1 ⌊u⌋₊).filter (fun p => Nat.Prime p ∧ (2 / δ) ^ 2 < (p : ℝ)),
        Real.log (p : ℝ) * ‖∑ m ∈ Finset.Icc 1 ⌊u / (p : ℝ)⌋₊, g m‖ := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p hp _ =>
        mul_nonneg (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le)) (norm_nonneg _))
      intro p hp
      simp only [Finset.mem_filter] at hp ⊢
      exact ⟨hp.1, hp.2.1, lt_of_le_of_lt hp0_le_Y hp.2.2⟩
    have hsm := sum_primes_gt_p0_le hC_BT hBT g hg_bd hu_ge_e4 hδ_pos hδ_le hp0_le_ue2
    -- Step 4: Invoke H2 (Integral Halász bound for Scond.indicator h)
    have hInt_u := hInt X P₁ Q₁ u hX_ge_X₂ hP₁ hlogQ hP₁Q₁ hQ₁ hu_lo hu_hi h hh1 hhmul hhbnd C₁ hC₁ hSmooth hM₀_lt hM₀_min
    -- Step 5: Absorb 44 * u into δ * u * log u (since 1 ≤ δ * log u)
    have h1_le_δlogu : 1 ≤ δ * Real.log u := by
      have hδ_ge : 1 / Real.log X ^ (1 / 16 : ℝ) ≤ δ := by
        have : 0 ≤ Real.exp (-M₀ / 2) := (Real.exp_pos _).le
        linarith
      have hpow_le : Real.log X ^ (1 / 16 : ℝ) ≤ Real.log u := by
        have h1 : Real.log X ^ (1 / 16 : ℝ) ≤ Real.sqrt (Real.log X) := by
          rw [Real.sqrt_eq_rpow]
          exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        have h2 : Real.sqrt (Real.log X) ≤ (1 / 100 : ℝ) * Real.log X := by
          have : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X := Real.mul_self_sqrt hlogX_pos.le
          nlinarith
        linarith
      have hinv : 1 / Real.log u ≤ 1 / Real.log X ^ (1 / 16 : ℝ) :=
        one_div_le_one_div_of_le (Real.rpow_pos_of_pos hlogX_pos _) hpow_le
      exact (div_le_iff₀ (by linarith)).1 (hinv.trans hδ_ge)
    have h44u : 44 * u ≤ 44 * C₁ * u * Real.log u * δ := by
      have h1 : u ≤ u * (δ * Real.log u) := by nlinarith
      have h2 : u * (δ * Real.log u) ≤ C₁ * (u * (δ * Real.log u)) := by nlinarith
      nlinarith
    have hterm1 : (24 * C_BT) * u * (∫ v in Set.Icc (Real.exp 2) u, ‖∑ n ∈ Finset.Icc 1 ⌊v⌋₊, g n‖ / v ^ 2) ≤
        (24 * C_BT * C_Int) * C₁ * u * Real.log u * δ := by
      have := mul_le_mul_of_nonneg_left hInt_u (by positivity : 0 ≤ (24 * C_BT) * u)
      linarith [show (24 * C_BT) * u * (C_Int * C₁ * Real.log u * δ) =
        (24 * C_BT * C_Int) * C₁ * u * Real.log u * δ by ring]
    have hterm2 : (24 * C_BT + 8) * δ * u * Real.log u ≤ (24 * C_BT + 8) * C₁ * u * Real.log u * δ := by
      have hpos : 0 ≤ (24 * C_BT + 8) * u * Real.log u * δ := by positivity
      have := mul_le_mul_of_nonneg_right hC₁ hpos
      linarith [show (24 * C_BT + 8) * δ * u * Real.log u = 1 * ((24 * C_BT + 8) * u * Real.log u * δ) by ring,
                show C₁ * ((24 * C_BT + 8) * u * Real.log u * δ) = (24 * C_BT + 8) * C₁ * u * Real.log u * δ by ring]
    have hrest : 0 ≤ 48 * C₁ * u * Real.log u * δ := by positivity
    linarith [hdecomp, hsub_p, hsm, hterm1, hterm2, h44u, hrest]

end OMA.R_Erdos67_erdos_67_R2_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
