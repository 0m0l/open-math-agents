import OMAReductions.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1
import Mathlib

-- Step Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1.H4: hypothesis H4 of reduction Oppermann.oppermann_conjecture.ferreira_large_x.R1.H1.R1
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_ferreira_large_x_R1_H1_R1.H4 := by
  intro c hc0 hc2 n _hn
  set p : ℕ := n.nth Nat.Prime
  have hp : p.Prime := Nat.prime_nth_prime n
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  constructor
  · set k : ℕ := ⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊
    have hk_le : (k : ℝ) ≤ (p : ℝ) ^ (1 / (2 : ℝ) - c) :=
      Nat.floor_le (Real.rpow_nonneg hp0 _)
    have hrpow_le : (p : ℝ) ^ (1 / (2 : ℝ) - c) ≤ (p : ℝ) ^ (1 / (2 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hp1.le (by linarith)
    have hsqrt : (p : ℝ) ^ (1 / (2 : ℝ)) = Real.sqrt (p : ℝ) := (Real.sqrt_eq_rpow (p : ℝ)).symm
    have hkle : (k : ℝ) ≤ Real.sqrt (p : ℝ) := (hk_le.trans hrpow_le).trans hsqrt.le
    have hsq : ((k * k : ℕ) : ℝ) ≤ (p : ℝ) := by
      have h1 : (k : ℝ) * (k : ℝ) ≤ Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) :=
        mul_le_mul hkle hkle (Nat.cast_nonneg k) (Real.sqrt_nonneg _)
      simpa [Nat.cast_mul, Real.mul_self_sqrt hp0] using h1
    exact Nat.le_sqrt.mpr (by exact_mod_cast hsq)
  · rintro ⟨q, hqmem, hqprime⟩
    simp only [Finset.mem_Ioc] at hqmem
    have hq_nth : (Nat.count Nat.Prime q).nth Nat.Prime = q := Nat.nth_count hqprime
    have hlt_idx : n < Nat.count Nat.Prime q := by
      have hlt : n.nth Nat.Prime < (Nat.count Nat.Prime q).nth Nat.Prime := by
        simpa [p, hq_nth] using hqmem.1
      exact (Nat.nth_strictMono Nat.infinite_setOf_prime).lt_iff_lt.mp hlt
    have hnext_le : (n + 1).nth Nat.Prime ≤ q := by
      calc (n + 1).nth Nat.Prime
          ≤ (Nat.count Nat.Prime q).nth Nat.Prime :=
            Nat.nth_monotone Nat.infinite_setOf_prime (by omega)
        _ = q := hq_nth
    have hbound_nat : (n + 1).nth Nat.Prime ≤ p + ⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ :=
      hnext_le.trans hqmem.2
    have hbound_real : ((n + 1).nth Nat.Prime : ℝ) - (p : ℝ) ≤ (⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) := by
      have hcast : ((n + 1).nth Nat.Prime : ℝ) ≤ (p : ℝ) + (⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) := by
        exact_mod_cast hbound_nat
      linarith
    have hfloor_le : (⌊(p : ℝ) ^ (1 / (2 : ℝ) - c)⌋₊ : ℝ) ≤ (p : ℝ) ^ (1 / (2 : ℝ) - c) :=
      Nat.floor_le (Real.rpow_nonneg hp0 _)
    have hrpow_lt : (p : ℝ) ^ (1 / (2 : ℝ) - c) < (p : ℝ) ^ (1 / (2 : ℝ) - c / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
    exact (hbound_real.trans hfloor_le).trans_lt hrpow_lt
