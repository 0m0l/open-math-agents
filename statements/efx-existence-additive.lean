import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-!
# Do EFX allocations always exist for additive valuations?

Source: https://arxiv.org/abs/2608.08590
Problem: https://lefttosolve.com/cs/p/efx-existence-additive
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_efx_existence_additive

open Finset
/-- value of agent i for the bundle of agent j under allocation a, optionally without good g -/
noncomputable def bundleVal {n m : ℕ} (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) (i j : Fin n)
    (drop : Option (Fin m)) : ℝ :=
  ∑ g ∈ univ.filter (fun g => a g = j ∧ some g ≠ drop), v i g
/-- a complete allocation (every good assigned) is EFX: no agent i envies another bundle
    after removal of any single good that i values positively -/
def IsEFX {n m : ℕ} (v : Fin n → Fin m → ℝ) (a : Fin m → Fin n) : Prop :=
  ∀ i j : Fin n, i ≠ j → ∀ g : Fin m, a g = j → 0 < v i g →
    bundleVal v a i j (some g) ≤ bundleVal v a i i none
/-- Do complete EFX allocations always exist for additive valuations? (Known for n ≤ 3.)
    A proof of this statement, or of its negation (an explicit instance), counts. -/
theorem main : ∀ (n m : ℕ) (v : Fin n → Fin m → ℝ), 0 < n → (∀ i g, 0 ≤ v i g) →
    ∃ a : Fin m → Fin n, IsEFX v a := by
  sorry

end OMA.S_efx_existence_additive
