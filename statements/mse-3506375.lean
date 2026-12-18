import Mathlib

/-!
Source: https://math.stackexchange.com/questions/3506375
Scope: A positive answer for the literal integer-slope definition in the post: one slope is negative, as the posted inequalities allow. It does not settle the version with all slopes positive.
-/

namespace OMA.S_mse_3506375

noncomputable section

def step (x : ℤ) : ℤ := if x % 2 = 0 then -3*(x/2) else 3*(x/2)

theorem main :
  Nat.Coprime 2 3 ∧ ((-3:ℚ)/2) * (3/2) < 1 ∧ 1 < (3:ℚ)/2 ∧
  (∀ C : ℕ, ∃ n : ℕ, C < ((step^[n]) 6).natAbs) := by
  sorry

end

end OMA.S_mse_3506375
