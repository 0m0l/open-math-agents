import OMAStatements.S_mse_4632595
import Mathlib

namespace OMA.R_mse_4632595_R2

-- Credit: @bigdegenenergy.

/-- The finite part of the conjecture, through `m = 29`. -/
def H1 : Prop :=
  ∀ m : ℕ, 4 < m → m ≤ 29 → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- The unbounded remainder, starting at `m = 30`. -/
def H2 : Prop :=
  ∀ m : ℕ, 30 ≤ m → ¬ 2 ∣ m → ¬ 3 ∣ m →
    ∃ n : ℕ, 1 ≤ n ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-- Each admissible index lies in the finite part or in the unbounded remainder. -/
theorem main : H1 → H2 → type_of% @OMA.S_mse_4632595.main := by
  intro h₁ h₂ m hm h₂m h₃m
  by_cases hb : m ≤ 29
  · exact h₁ m hm hb h₂m h₃m
  · exact h₂ m (by omega) h₂m h₃m

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem finite_case : H1 := by
  intro m hlo hhi h₂ h₃
  have hm₂ : m % 2 ≠ 0 := fun h => h₂ (Nat.dvd_of_mod_eq_zero h)
  have hm₃ : m % 3 ≠ 0 := fun h => h₃ (Nat.dvd_of_mod_eq_zero h)
  have hm : m = 5 ∨ m = 7 ∨ m = 11 ∨ m = 13 ∨ m = 17 ∨ m = 19 ∨
      m = 23 ∨ m = 25 ∨ m = 29 := by omega
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨4, by norm_num, by norm_num⟩
  · exact ⟨5, by norm_num, by norm_num⟩
  · exact ⟨3, by norm_num, by norm_num⟩
  · exact ⟨6, by norm_num, by norm_num⟩
  · exact ⟨12, by norm_num, by norm_num⟩
  · exact ⟨11, by norm_num, by norm_num⟩
  · exact ⟨7, by norm_num, by norm_num⟩

end OMA.R_mse_4632595_R2
