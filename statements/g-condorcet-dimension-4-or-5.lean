import Mathlib.Data.Fintype.EquivFin

/-!
# Maximum Condorcet dimension: 4 or 5?

Source: https://hexagonmath.org/2611.00898
Problem: https://lefttosolve.com/cs/p/g-condorcet-dimension-4-or-5
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_condorcet_dimension_4_or_5

open Finset

def winning {n m : ℕ} (P : Fin n → (Fin m ≃ Fin m)) (S : Finset (Fin m)) : Prop :=
  ∀ a ∉ S, 2 * (univ.filter fun v => ∀ s ∈ S, P v a < P v s).card < n

theorem main : ∀ (n m : ℕ) (P : Fin n → (Fin m ≃ Fin m)), 0 < n →
    ∃ S : Finset (Fin m), S.card ≤ 4 ∧ winning P S := by
  sorry

end OMA.S_g_condorcet_dimension_4_or_5
