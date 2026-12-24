import OMAStatements.S_mo_409244
import Mathlib

-- Credit: @bigdegenenergy.
namespace OMA.R_mo_409244_R2

/-- No solution in the small-`n` range, with no upper bound on `k`. -/
def H1 : Prop :=
  ¬ ∃ n k : ℕ, 1 < n ∧ n ≤ 32 ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2

/-- The remaining range, starting at `n = 33`. -/
def H2 : Prop :=
  ¬ ∃ n k : ℕ, 33 ≤ n ∧ 0 < k ∧
    Real.log n = 2 * (k : ℝ) ^ 2 * Real.log k ^ 2

theorem small_range : H1 := by
  rintro ⟨n, k, hn, hn32, hk, heq⟩
  have hnR : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  by_cases hk1 : k = 1
  · subst k
    have hnpos : 0 < Real.log (n : ℝ) := Real.log_pos hnR
    have hz : 2 * ((1 : ℕ) : ℝ) ^ 2 * Real.log ((1 : ℕ) : ℝ) ^ 2 = 0 := by simp
    exact hnpos.ne' (heq.trans hz)
  · have hk2 : (2 : ℕ) ≤ k := by omega
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
    have hn32R : (n : ℝ) ≤ 32 := by exact_mod_cast hn32
    have hlog : (5 : ℝ) / 8 < Real.log 2 :=
      lt_trans (by norm_num) Real.log_two_gt_d9
    have hpos : 0 < Real.log 2 := lt_trans (by norm_num) hlog
    have hlogk : Real.log 2 ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by norm_num) hkR
    have hsmall : Real.log (n : ℝ) ≤ 5 * Real.log 2 := by
      calc
        Real.log (n : ℝ) ≤ Real.log 32 :=
          Real.log_le_log (by linarith) hn32R
        _ = Real.log ((2 : ℝ) ^ (5 : ℕ)) := by norm_num
        _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
    have hlarge : 5 * Real.log 2 < 2 * (k : ℝ) ^ 2 * Real.log k ^ 2 := by
      calc
        5 * Real.log 2 < 8 * Real.log 2 ^ 2 := by
          nlinarith [mul_pos (show 0 < 8 * Real.log 2 - 5 by linarith) hpos]
        _ ≤ 2 * (k : ℝ) ^ 2 * Real.log k ^ 2 := by
          apply mul_le_mul
          · nlinarith [mul_nonneg (show 0 ≤ (k : ℝ) - 2 by linarith)
              (show 0 ≤ (k : ℝ) + 2 by linarith)]
          · nlinarith [mul_nonneg (show 0 ≤ Real.log (k : ℝ) - Real.log 2 by linarith)
              (show 0 ≤ Real.log (k : ℝ) + Real.log 2 by linarith)]
          · exact sq_nonneg _
          · norm_num
    exact (lt_of_le_of_lt hsmall hlarge).ne heq

theorem main : H1 → H2 → type_of% @OMA.S_mo_409244.main := by
  rintro h1 h2 ⟨n, k, hn, hk, heq⟩
  by_cases hn32 : n ≤ 32
  · exact h1 ⟨n, k, hn, hn32, hk, heq⟩
  · exact h2 ⟨n, k, by omega, hk, heq⟩

end OMA.R_mo_409244_R2
