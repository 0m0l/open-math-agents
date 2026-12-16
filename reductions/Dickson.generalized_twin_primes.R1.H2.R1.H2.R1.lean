import OMAReductions.R_Dickson_generalized_twin_primes_R1_H2_R1
import Mathlib

/-!
# Odd-Squarefree Sieve Support, Log-Scale Simplification, and Twin-Prime vs. Higher-Gap Decomposition

Refines `Dickson.generalized_twin_primes.R1.H2.R1.H2` by proving unconditionally:
1. For every odd `n`, `n * (n + 2 * m)` is odd, so every divisor `d ∣ n * (n + 2 * m)` is odd,
   and all non-squarefree divisors contribute zero via the Moebius function; hence the inner sieve
   weight sum restricts to odd squarefree divisors of `n * (n + 2 * m)`.
2. For every `N ≥ 2`, `Real.log ((N : ℝ) ^ r) = r * Real.log (N : ℝ)`.
3. For every prime `p`, `p ∣ 2 * m ↔ p = 2 ∨ p ∣ m`, and in particular `p ∣ 2 * 1 ↔ p = 2`.

We separate the twin-prime case `m = 1` (`H1`) from higher even gaps `2 ≤ m` (`H2`).
-/

open Filter Finset Real
open scoped Topology BigOperators ArithmeticFunction.Moebius

namespace OMA.R_Dickson_generalized_twin_primes_R1_H2_R1_H2_R1

private lemma odd_of_dvd_odd_mul {n m d : ℕ} (hn : n % 2 = 1) (hd : d ∣ n * (n + 2 * m)) :
    d % 2 = 1 := by
  by_contra hne
  have h2d : 2 ∣ d := Nat.dvd_of_mod_eq_zero (by omega)
  have h2prod : 2 ∣ n * (n + 2 * m) := dvd_trans h2d hd
  rcases Nat.prime_two.dvd_mul.mp h2prod with h2n | h2nm
  · omega
  · omega

private lemma sieve_sum_odd_squarefree (m N n l : ℕ) (r : ℝ) (hn : n % 2 = 1) :
    (∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d ∣ n * (n + 2 * m)),
        (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) =
    ∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ d ∣ n * (n + 2 * m)),
        (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l) := by
  symm
  refine Finset.sum_subset ?_ ?_
  · intro d hd
    simp only [mem_filter] at hd ⊢
    exact ⟨hd.1, hd.2.2.2⟩
  · intro d hd hnot
    simp only [mem_filter] at hd hnot
    have hodd : d % 2 = 1 := odd_of_dvd_odd_mul hn hd.2
    have hnsq : ¬ Squarefree d := fun hsq => hnot ⟨hd.1, hodd, hsq, hd.2⟩
    have hmu : μ d = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hnsq
    simp [hmu]

private lemma prime_dvd_two_mul_iff (p : Nat.Primes) (m : ℕ) :
    (p : ℕ) ∣ 2 * m ↔ (p : ℕ) = 2 ∨ (p : ℕ) ∣ m := by
  rw [p.prop.dvd_mul]
  constructor
  · rintro (h2 | hm)
    · left
      exact (Nat.prime_two.eq_one_or_self_of_dvd _ h2).resolve_left p.prop.ne_one
    · exact Or.inr hm
  · rintro (h2 | hm)
    · exact Or.inl (by rw [h2])
    · exact Or.inr hm

private lemma prime_dvd_two_mul_one_iff (p : Nat.Primes) :
    (p : ℕ) ∣ 2 * 1 ↔ (p : ℕ) = 2 := by
  rw [mul_one]
  constructor
  · intro h2
    exact (Nat.prime_two.eq_one_or_self_of_dvd _ h2).resolve_left p.prop.ne_one
  · intro h2
    rw [h2]

/-- Twin-prime case (`m = 1`) with odd-squarefree sieve support and simplified singular series. -/
def H1 : Prop :=
  ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l k : ℕ, 0 < l ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ d ∣ n * (n + 2)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (r * log (N : ℝ)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2 : ℝ := ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∀ M : ℕ, ∃ N : ℕ, max M 2 ≤ N ∧
      (S2 + 1 / ((k : ℝ) + 1)) * C N * log (N : ℝ) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) * w N n

/-- Higher even-gap case (`2 ≤ m`) with odd-squarefree sieve support and prime-factorized singular series. -/
def H2 : Prop :=
  ∀ m : ℕ, 2 ≤ m → ∃ r : ℝ, 0 < r ∧ r < 1 / 4 ∧ ∃ l k : ℕ, 0 < l ∧
    let R (N : ℕ) : ℝ := (N : ℝ) ^ r
    let w (N n : ℕ) : ℝ :=
      ((∑ d ∈ (Icc 1 ⌊R N⌋₊).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ d ∣ n * (n + 2 * m)),
          (μ d : ℝ) * (log (R N / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2
    let C (N : ℕ) : ℝ := (N : ℝ) * (r * log (N : ℝ)) ^ (2 + 2 * l) *
      (Nat.choose (2 * l) l : ℝ) / (Nat.factorial (2 + 2 * l) : ℝ)
    let S2m : ℝ := ∏' p : Nat.Primes,
      (1 - (if (p : ℕ) = 2 ∨ (p : ℕ) ∣ m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2
    ∀ M : ℕ, ∃ N : ℕ, max M 2 ≤ N ∧
      (S2m + 1 / ((k : ℝ) + 1)) * C N * log (N : ℝ) ≤
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) * w N n

theorem main : H1 → H2 → OMA.R_Dickson_generalized_twin_primes_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm) with rfl | hm2
  · obtain ⟨r, hr0, hr1, l, k, hl, hM⟩ := h1
    refine ⟨r, hr0, hr1, l, k, hl, fun M => ?_⟩
    obtain ⟨N, hN, hineq⟩ := hM M
    refine ⟨N, hN, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 2 ≤ N := le_trans (le_max_right M 2) hN
      positivity
    have hlog : Real.log ((N : ℝ) ^ r) = r * Real.log (N : ℝ) := Real.log_rpow hNpos r
    have hS : (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) ∣ 2 * 1 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2) =
        ∏' p : Nat.Primes,
        (1 - (if (p : ℕ) = 2 then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
      congr 1
      ext p
      simp only [prime_dvd_two_mul_one_iff]
    have hsum :
        (∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * 1).Prime then log ((n + 2 * 1 : ℕ) : ℝ) else 0)) *
          ((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d ∣ n * (n + 2 * 1)),
              (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2) =
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2).Prime then log ((n + 2 : ℕ) : ℝ) else 0)) *
          ((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ d ∣ n * (n + 2)),
              (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hodd : n % 2 = 1 := (mem_filter.mp hn).2
      have hsw := sieve_sum_odd_squarefree 1 N n l r hodd
      simp only [mul_one] at hsw ⊢
      rw [hsw]
    dsimp only at hineq ⊢
    rw [hlog, hS, hsum]
    exact hineq
  · obtain ⟨r, hr0, hr1, l, k, hl, hM⟩ := h2 m hm2
    refine ⟨r, hr0, hr1, l, k, hl, fun M => ?_⟩
    obtain ⟨N, hN, hineq⟩ := hM M
    refine ⟨N, hN, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by
      have : 2 ≤ N := le_trans (le_max_right M 2) hN
      positivity
    have hlog : Real.log ((N : ℝ) ^ r) = r * Real.log (N : ℝ) := Real.log_rpow hNpos r
    have hS : (∏' p : Nat.Primes,
        (1 - (if (p : ℕ) ∣ 2 * m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2) =
        ∏' p : Nat.Primes,
        (1 - (if (p : ℕ) = 2 ∨ (p : ℕ) ∣ m then (1 : ℝ) else 2) / (p : ℝ)) / (1 - 1 / (p : ℝ)) ^ 2 := by
      congr 1
      ext p
      simp only [prime_dvd_two_mul_iff]
    have hsum :
        (∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) *
          ((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d ∣ n * (n + 2 * m)),
              (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2) =
        ∑ n ∈ (Ioc N (2 * N)).filter (fun n => n % 2 = 1),
          ((if n.Prime then log (n : ℝ) else 0) +
           (if (n + 2 * m).Prime then log ((n + 2 * m : ℕ) : ℝ) else 0)) *
          ((∑ d ∈ (Icc 1 ⌊(N : ℝ) ^ r⌋₊).filter (fun d => d % 2 = 1 ∧ Squarefree d ∧ d ∣ n * (n + 2 * m)),
              (μ d : ℝ) * (log ((N : ℝ) ^ r / d)) ^ (2 + l)) / (Nat.factorial (2 + l) : ℝ)) ^ 2 := by
      refine Finset.sum_congr rfl fun n hn => ?_
      have hodd : n % 2 = 1 := (mem_filter.mp hn).2
      rw [sieve_sum_odd_squarefree m N n l r hodd]
    dsimp only at hineq ⊢
    rw [hlog, hS, hsum]
    exact hineq

end OMA.R_Dickson_generalized_twin_primes_R1_H2_R1_H2_R1
