import OMAStatements.S_oeis_a074354
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open OMA.S_oeis_a074354 PowerSeries
open scoped PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a074354.main := by
  let c (j n : ℕ) : ℤ := (nu 1 2 n).coeff j
  let s (j : ℕ) : ℤ⟦X⟧ := mk (c j)
  let d : ℤ⟦X⟧ := 1 - C 1 * X - C 2 * X ^ 2
  have step (j n : ℕ) (hn : j ≤ n) :
      c j (n + 2) = 1 * c j (n + 1) + 2 * ∑ i ∈ Finset.range (j + 1), c (j - i) n := by
    change (Polynomial.C 1 * nu 1 2 (n + 1) + Polynomial.C 2 * (∑ i ∈ Finset.range (n + 1), Polynomial.X ^ i) * nu 1 2 n).coeff j = _
    rw [mul_assoc (Polynomial.C 2), Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
    refine congrArg (fun b : ℤ => 1 * c j (n + 1) + 2 * b) ?_
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    exact Finset.sum_congr rfl fun i hi => by
      simp [(Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hn, c]
  have dm (f : ℤ⟦X⟧) (n : ℕ) : coeff (n + 2) (d * f) = coeff (n + 2) f - 1 * coeff (n + 1) f - 2 * coeff n f := by
    simp only [d, sub_mul, one_mul, mul_assoc, map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_X_pow_mul]
  have cx (f : ℤ⟦X⟧) (n : ℕ) : coeff n (X * f) = if 1 ≤ n then coeff (n - 1) f else 0 := by
    simpa using coeff_X_pow_mul' f 1 n
  have ids : d * s 0 = 1 ∧ d * s 1 = C 2 * (X ^ 2 * (s 0 - 1)) ∧
      d * s 2 = C 2 * (X ^ 2 * (s 1 + s 0 - 1 - C 1 * X)) ∧
      d * s 3 = C 2 * (X ^ 2 * (s 2 + s 1 + s 0 - 1 - C 1 * X - C 3 * X ^ 2)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      ext n
      by_cases h : n < 5
      · interval_cases n <;>
          simp only [d, sub_mul, one_mul, mul_assoc, map_add, map_sub, coeff_C_mul, cx, coeff_X_pow_mul',
            coeff_one, s, coeff_mk, coeff_X, coeff_X_pow] <;>
          norm_num [c, nu, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
            Polynomial.coeff_mul, Finset.sum_range_succ, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      · obtain ⟨k, rfl⟩ : ∃ k, n = (k + 3) + 2 := ⟨n - 5, by omega⟩
        simp (disch := omega) only [if_neg, dm, coeff_C_mul, coeff_X_pow_mul, map_add, map_sub, s, coeff_mk, coeff_one, coeff_X, coeff_X_pow]
        first
          | have hs := step 0 (k + 3) (by omega); simp at hs; omega
          | have hs := step 1 (k + 3) (by omega); norm_num [Finset.sum_range_succ] at hs; omega
          | have hs := step 2 (k + 3) (by omega); norm_num [Finset.sum_range_succ] at hs; omega
          | have hs := step 3 (k + 3) (by omega); norm_num [Finset.sum_range_succ] at hs; omega
  have hgf : ((1 + X) ^ 4 * (1 - 2 * X) ^ 4 : ℤ⟦X⟧) * mk a = 2 * X ^ 5 * (1 + 2 * X) * (7 - 10 * X - 13 * X ^ 2 + 12 * X ^ 3 + 12 * X ^ 4) := by
    change ((1 + X) ^ 4 * (1 - 2 * X) ^ 4 : ℤ⟦X⟧) * s 3 = _
    obtain ⟨h0, h1, h2, h3⟩ := ids
    have hd : d = 1 - X - 2 * X ^ 2 := by simp [d]
    simp only [show (C 1 : ℤ⟦X⟧) = 1 by norm_num, show (C 2 : ℤ⟦X⟧) = 2 by norm_num,
      show (C 3 : ℤ⟦X⟧) = 3 by norm_num, one_mul] at h1 h2 h3
    rw [show ((1 + X) ^ 4 * (1 - 2 * X) ^ 4 : ℤ⟦X⟧) = d ^ 4 by rw [hd]; ring]
    have h01 : d ^ 2 * s 1 = 2 * X ^ 2 * (1 - d) := by linear_combination d * h1 + 2 * X ^ 2 * h0
    have h02 : d ^ 3 * s 2 = 2 * X ^ 2 * (2 * X ^ 2 * (1 - d) + d - d ^ 2 * (1 + X)) := by
      linear_combination d ^ 2 * h2 + 2 * X ^ 2 * h01 + (2 * X ^ 2 * d) * h0
    have h03 : d ^ 4 * s 3 = 2 * X ^ 2 * (2 * X ^ 2 * (2 * X ^ 2 * (1 - d) + d - d ^ 2 * (1 + X)) +
        d * 2 * X ^ 2 * (1 - d) + d ^ 2 - d ^ 3 * (1 + X + 3 * X ^ 2)) := by
      linear_combination d ^ 3 * h3 + 2 * X ^ 2 * h02 + (2 * X ^ 2 * d) * h01 + (2 * X ^ 2 * d ^ 2) * h0
    rw [h03, hd]; ring
  refine ⟨hgf, fun n hn => ?_⟩
  have h := hgf
  rw [show ((1 + X) ^ 4 * (1 - 2 * X) ^ 4 : ℤ⟦X⟧) =
      1 - C 4 * X ^ 1 - C 2 * X ^ 2 + C 20 * X ^ 3 + X ^ 4 - C 40 * X ^ 5 - C 8 * X ^ 6 + C 32 * X ^ 7 + C 16 * X ^ 8 by norm_num; ring,
    show (2 * X ^ 5 * (1 + 2 * X) * (7 - 10 * X - 13 * X ^ 2 + 12 * X ^ 3 + 12 * X ^ 4) : ℤ⟦X⟧) =
      C 14 * X ^ 5 + C 8 * X ^ 6 - C 66 * X ^ 7 - C 28 * X ^ 8 + C 72 * X ^ 9 + C 48 * X ^ 10 by norm_num; ring] at h
  have hc := congrArg (coeff n) h
  simp (disch := omega) only [if_pos, if_neg, sub_mul, add_mul, one_mul, mul_assoc, map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_mk, coeff_X_pow] at hc
  omega
