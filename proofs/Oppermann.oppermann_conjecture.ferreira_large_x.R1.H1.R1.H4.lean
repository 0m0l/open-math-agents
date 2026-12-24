import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H4: hypothesis H4 of reduction
-- Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.
-- With p = p_n and h = floor (p ^ (1/2 - c)): h * h <= p ^ (1 - 2c) <= p, so h <= sqrt p; and a prime q in
-- (p, p + h] gives p_(n+1) <= q, so p_(n+1) - p <= h <= p ^ (1/2 - c) < p ^ (1/2 - c/2) because p > 1.

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H4 := by
  intro c hc0 hc1 n _
  have hP1 : 1 < n.nth Nat.Prime := (Nat.prime_nth_prime n).one_lt
  have hPpos : (0 : ℝ) < (n.nth Nat.Prime : ℝ) := by
    exact_mod_cast (show 0 < n.nth Nat.Prime by omega)
  have hP1r : (1 : ℝ) < (n.nth Nat.Prime : ℝ) := by exact_mod_cast hP1
  have hfl : (⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) ≤
      (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) :=
    Nat.floor_le (Real.rpow_nonneg hPpos.le _)
  refine ⟨?_, ?_⟩
  · rw [Nat.le_sqrt]
    have hsq : (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) * (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) ≤
        (n.nth Nat.Prime : ℝ) := by
      rw [← Real.rpow_add hPpos]
      calc (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c + (1 / (2 : ℝ) - c))
          ≤ (n.nth Nat.Prime : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP1r.le (by linarith)
        _ = (n.nth Nat.Prime : ℝ) := Real.rpow_one _
    have hf0 : (0 : ℝ) ≤ (⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) := Nat.cast_nonneg _
    have hr : (⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) *
        (⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) ≤ (n.nth Nat.Prime : ℝ) :=
      le_trans (mul_le_mul hfl hfl hf0 (Real.rpow_nonneg hPpos.le _)) hsq
    exact_mod_cast hr
  · rintro ⟨q, hqI, hq⟩
    rw [Finset.mem_Ioc] at hqI
    obtain ⟨hlt, hle⟩ := hqI
    have hmono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hq_eq : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
    have hcnt : n + 1 ≤ Nat.count Nat.Prime q := by
      by_contra hc
      have hc' : Nat.count Nat.Prime q ≤ n := Nat.le_of_lt_succ (Nat.lt_of_not_le hc)
      have h' : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime n :=
        hmono.monotone hc'
      rw [hq_eq] at h'
      exact absurd hlt (not_lt.mpr h')
    have hnext : (n + 1).nth Nat.Prime ≤ q := by
      calc (n + 1).nth Nat.Prime ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := hmono.monotone hcnt
        _ = q := hq_eq
    have hnext_r : (((n + 1).nth Nat.Prime : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnext
    have hq_r : (q : ℝ) ≤ (n.nth Nat.Prime : ℝ) +
        (⌊(n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) := by exact_mod_cast hle
    have hstrict : (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c) <
        (n.nth Nat.Prime : ℝ) ^ (1 / (2 : ℝ) - c / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hP1r (by linarith)
    linarith
