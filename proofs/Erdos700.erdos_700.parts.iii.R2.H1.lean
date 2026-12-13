import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2
import Mathlib

/-!
Step Erdos700.erdos_700.parts.iii.R2.H1 (credit: @lennyRug).
For composite `n > 1` one has `n ≥ 4`, so `L = Nat.log 2 n ≥ 2` and `log n ≤ (L + 1) log 2 ≤ 2 L`.
Taking `k ≥ A` gives `(log n)^A ≤ 2^k L^k`, which turns the integer bound into the real one.
-/

namespace OMA.E700

theorem transfer (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ C : ℕ, ∀ n : ℕ, ¬ n.Prime → 1 < n → f n * Nat.log 2 n ^ k ≤ C * n) :
    ∀ A : ℝ, 0 < A → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ¬ n.Prime → 1 < n →
      (f n : ℝ) ≤ C * (n : ℝ) / (Real.log n) ^ A := by
  intro A hA
  obtain ⟨k, hk⟩ := exists_nat_ge A
  obtain ⟨C, hC⟩ := h k
  refine ⟨(C : ℝ) * 2 ^ k + 1, by positivity, ?_⟩
  intro n hnp hn1
  have hn4 : 4 ≤ n := by
    by_contra hlt
    have h23 : n = 2 ∨ n = 3 := by omega
    rcases h23 with rfl | rfl
    · exact hnp Nat.prime_two
    · exact hnp Nat.prime_three
  have hL2 : 2 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) (by norm_num; exact hn4)
  have hnlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hmainN := hC n hnp hn1
  generalize Nat.log 2 n = L at *
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hlog_le : Real.log n ≤ 2 * L := by
    have h1 : Real.log n ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_le_log hnpos (by exact_mod_cast hnlt.le)
    rw [Real.log_pow] at h1
    have h2 : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    push_cast at h1
    nlinarith
  have hlogpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn1)
  have hpow : (Real.log n) ^ A ≤ (2 : ℝ) ^ k * (L : ℝ) ^ k := by
    calc (Real.log n) ^ A ≤ (2 * (L : ℝ)) ^ A := Real.rpow_le_rpow hlogpos.le hlog_le hA.le
      _ ≤ (2 * (L : ℝ)) ^ (k : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hk
      _ = (2 * (L : ℝ)) ^ k := Real.rpow_natCast _ _
      _ = _ := mul_pow _ _ _
  have hmain : (f n : ℝ) * (L : ℝ) ^ k ≤ C * n := by exact_mod_cast hmainN
  have hpowpos : 0 < (Real.log n) ^ A := Real.rpow_pos_of_pos hlogpos A
  rw [le_div_iff₀ hpowpos]
  calc (f n : ℝ) * (Real.log n) ^ A ≤ (f n : ℝ) * ((2 : ℝ) ^ k * (L : ℝ) ^ k) :=
        mul_le_mul_of_nonneg_left hpow (by positivity)
    _ = 2 ^ k * ((f n : ℝ) * (L : ℝ) ^ k) := by ring
    _ ≤ 2 ^ k * (C * n) := mul_le_mul_of_nonneg_left hmain (by positivity)
    _ ≤ ((C : ℝ) * 2 ^ k + 1) * n := by nlinarith

end OMA.E700

open OMA.E700 in
theorem OMA.solution : OMA.R_Erdos700_erdos_700_parts_iii_R2.H1 := by
  exact transfer Erdos700.f
