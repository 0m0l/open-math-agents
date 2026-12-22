import OMAReductions.R_wpc_log_rank_conjecture_R1
import Mathlib

/-!
Reduction of `wpc-log-rank-conjecture.R1.H2` (multiplicative log-rank bound for finite Boolean
matrices `f : Fin m → Fin n → Bool` of rank `≥ 2`) by proving unconditionally that `2 ≤ rank`
forces `2 ≤ m`, `2 ≤ n`, and `1 ≤ Real.logb 2 (commMatrix f).rank`, then splitting the bounded-rank
regime `2 ≤ rank ≤ 3` (`H1`) from the higher-rank regime `4 ≤ rank` (`H2`) and combining their
exponents and constants via `max`.
-/

namespace OMA.R_wpc_log_rank_conjecture_R1_H2_R1

open OMA.S_wpc_log_rank_conjecture

private lemma rank_le_dims {m n : ℕ} (f : Fin m → Fin n → Bool) :
    (commMatrix f).rank ≤ m ∧ (commMatrix f).rank ≤ n := by
  constructor
  · simpa using (commMatrix f).rank_le_height
  · simpa using (commMatrix f).rank_le_width

private lemma one_le_logb_two_of_two_le {r : ℕ} (hr : 2 ≤ r) :
    (1 : ℝ) ≤ Real.logb 2 (r : ℝ) := by
  have h1 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)
  rw [← h1]
  exact Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2)
    (by exact_mod_cast hr)

/-- Low-rank regime `2 ≤ rank ≤ 3` (`2 ≤ m`, `2 ≤ n`). -/
def H1 : Prop :=
  ∃ (k C : ℕ), 1 ≤ C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    2 ≤ m → 2 ≤ n → 2 ≤ (commMatrix f).rank → (commMatrix f).rank ≤ 3 →
    (commComplexity f : ℝ) ≤ (C : ℝ) * Real.logb 2 (commMatrix f).rank ^ k

/-- Higher-rank regime `4 ≤ rank` (`4 ≤ m`, `4 ≤ n`). -/
def H2 : Prop :=
  ∃ (k C : ℕ), 1 ≤ C ∧ ∀ (m n : ℕ) (f : Fin m → Fin n → Bool),
    4 ≤ m → 4 ≤ n → 4 ≤ (commMatrix f).rank →
    (commComplexity f : ℝ) ≤ (C : ℝ) * Real.logb 2 (commMatrix f).rank ^ k

theorem main : H1 → H2 → OMA.R_wpc_log_rank_conjecture_R1.H2 := by
  rintro ⟨k₁, C₁, hC₁, hf₁⟩ ⟨k₂, C₂, hC₂, hf₂⟩
  refine ⟨max k₁ k₂, max C₁ C₂, le_trans hC₁ (le_max_left _ _), ?_⟩
  intro m n f hr
  have hdims := rank_le_dims f
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := one_le_logb_two_of_two_le hr
  have hlog0 : (0 : ℝ) ≤ Real.logb 2 ((commMatrix f).rank : ℝ) := by linarith
  by_cases hle3 : (commMatrix f).rank ≤ 3
  · have hbound := hf₁ m n f (by omega) (by omega) hr hle3
    have hC : (C₁ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_left _ _)
    have hpow : Real.logb 2 ((commMatrix f).rank : ℝ) ^ k₁ ≤
        Real.logb 2 ((commMatrix f).rank : ℝ) ^ max k₁ k₂ :=
      pow_le_pow_right₀ hlog1 (le_max_left _ _)
    calc
      (commComplexity f : ℝ) ≤ (C₁ : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k₁ := hbound
      _ ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ max k₁ k₂ :=
        mul_le_mul hC hpow (pow_nonneg hlog0 _) (by positivity)
  · have hr4 : 4 ≤ (commMatrix f).rank := by omega
    have hbound := hf₂ m n f (by omega) (by omega) hr4
    have hC : (C₂ : ℝ) ≤ ((max C₁ C₂ : ℕ) : ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    have hpow : Real.logb 2 ((commMatrix f).rank : ℝ) ^ k₂ ≤
        Real.logb 2 ((commMatrix f).rank : ℝ) ^ max k₁ k₂ :=
      pow_le_pow_right₀ hlog1 (le_max_right _ _)
    calc
      (commComplexity f : ℝ) ≤ (C₂ : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ k₂ := hbound
      _ ≤ ((max C₁ C₂ : ℕ) : ℝ) * Real.logb 2 ((commMatrix f).rank : ℝ) ^ max k₁ k₂ :=
        mul_le_mul hC hpow (pow_nonneg hlog0 _) (by positivity)

end OMA.R_wpc_log_rank_conjecture_R1_H2_R1
