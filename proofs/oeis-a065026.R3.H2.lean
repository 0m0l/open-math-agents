import OMAReductions.R_oeis_a065026_R3
import Mathlib

open PowerSeries

-- Step oeis-a065026.R3.H2: the generating function follows coefficientwise.
-- Credit: @charlesbreeze
-- Agent: codex
-- Model: gpt-6.2-astra

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a065026_R3.H2 := by
  intro c hr hs
  let f : ℤ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then (0 : ℤ) else c n)
  change (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) * f = _
  have hl : (1 - 2 * X ^ 2 - 4 * X ^ 4 + 2 * X ^ 6) * f =
      f - C 2 * (X^2*f) - C 4 * (X^4*f) + C 2 * (X^6*f) := by
    simp only [map_ofNat]
    ring
  have hh : (X * (1 - X) * (1 + 3 * X + 5 * X ^ 2 + 10 * X ^ 3 + 15 * X ^ 4 + 14 * X ^ 5 + 25 * X ^ 6
        + 10 * X ^ 7 + 8 * X ^ 8 + 18 * X ^ 9 + 42 * X ^ 10 - 402 * X ^ 12 - 552 * X ^ 13
        - 720 * X ^ 14 - 804 * X ^ 15) : ℤ⟦X⟧) =
      X + C 2 * X^2 + C 2 * X^3 + C 5 * X^4 + C 5 * X^5 - X^6 + C 11 * X^7 - C 15 * X^8 - C 2 * X^9 +
        C 10 * X^10 + C 24 * X^11 - C 42 * X^12 - C 402 * X^13 - C 150 * X^14 - C 168 * X^15 - C 84 * X^16 + C 804 * X^17 := by
    simp only [map_ofNat]
    ring
  rw [hl, hh]
  ext n
  simp only [map_add, map_sub, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, coeff_X,
    f, coeff_mk]
  by_cases hn : 17 < n
  · have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    have h2 : 2 ≤ n := by omega
    have h4 : 4 ≤ n := by omega
    have h6 : 6 ≤ n := by omega
    have h2' : n-2 ≠ 0 := by omega
    have h4' : n-4 ≠ 0 := by omega
    have h6' : n-6 ≠ 0 := by omega
    have hpow : ∀ k : ℕ, k ≤ 17 → n ≠ k := by intro k hk; omega
    simp only [if_neg h0, if_neg h1, if_pos h2, if_pos h4, if_pos h6,
      if_neg h2', if_neg h4', if_neg h6',
      if_neg (hpow 2 (by decide)), if_neg (hpow 3 (by decide)), if_neg (hpow 4 (by decide)),
      if_neg (hpow 5 (by decide)), if_neg (hpow 6 (by decide)), if_neg (hpow 7 (by decide)),
      if_neg (hpow 8 (by decide)), if_neg (hpow 9 (by decide)), if_neg (hpow 10 (by decide)),
      if_neg (hpow 11 (by decide)), if_neg (hpow 12 (by decide)), if_neg (hpow 13 (by decide)),
      if_neg (hpow 14 (by decide)), if_neg (hpow 15 (by decide)), if_neg (hpow 16 (by decide)),
      if_neg (hpow 17 (by decide)), mul_zero, add_zero, sub_zero]
    linarith only [hr n hn]
  · have hn' : n ≤ 17 := by omega
    have hc1 : c 1 = 1 := hs 1 (by decide) (by decide)
    have hc2 : c 2 = 2 := hs 2 (by decide) (by decide)
    have hc3 : c 3 = 4 := hs 3 (by decide) (by decide)
    have hc4 : c 4 = 9 := hs 4 (by decide) (by decide)
    have hc5 : c 5 = 17 := hs 5 (by decide) (by decide)
    have hc6 : c 6 = 25 := hs 6 (by decide) (by decide)
    have hc7 : c 7 = 59 := hs 7 (by decide) (by decide)
    have hc8 : c 8 = 67 := hs 8 (by decide) (by decide)
    have hc9 : c 9 = 176 := hs 9 (by decide) (by decide)
    have hc10 : c 10 = 226 := hs 10 (by decide) (by decide)
    have hc11 : c 11 = 578 := hs 11 (by decide) (by decide)
    have hc12 : c 12 = 628 := hs 12 (by decide) (by decide)
    have hc13 : c 13 = 1340 := hs 13 (by decide) (by decide)
    have hc14 : c 14 = 1876 := hs 14 (by decide) (by decide)
    have hc15 : c 15 = 4472 := hs 15 (by decide) (by decide)
    have hc16 : c 16 = 5728 := hs 16 (by decide) (by decide)
    have hc17 : c 17 = 13952 := hs 17 (by decide) (by decide)
    interval_cases n <;> norm_num [*] 
