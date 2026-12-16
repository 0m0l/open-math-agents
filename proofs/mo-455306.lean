import OMAStatements.S_mo_455306
import Mathlib.Tactic.Ring

open OMA.S_mo_455306

theorem OMA.solution : type_of% @OMA.S_mo_455306.main := by
  constructor
  · intro R _ c x y z
    unfold multFGL
    refine ⟨by ring, by ring, by ring, by ring, by ring⟩
  · intro c
    have hcoeff : ∀ k : ℕ,
        PowerSeries.coeff k (PowerSeries.derivative ℚ (formalLog c)) = (-c) ^ k := by
      intro k
      rw [PowerSeries.coeff_derivative]
      unfold formalLog
      rw [PowerSeries.coeff_mk]
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hne : ((k : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      exact div_mul_cancel₀ _ hne
    refine ⟨hcoeff, ?_⟩
    ext k
    rw [add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul]
    cases k with
    | zero =>
      rw [PowerSeries.coeff_zero_X_mul, mul_zero, add_zero, hcoeff 0, pow_zero,
        PowerSeries.coeff_one]
      simp
    | succ m =>
      rw [PowerSeries.coeff_succ_X_mul, hcoeff (m + 1), hcoeff m, PowerSeries.coeff_one]
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [pow_succ']
      ring
