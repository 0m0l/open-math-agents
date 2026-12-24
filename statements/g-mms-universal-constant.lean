import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Universal maximin-share approximation for additive goods

Source: https://vaclavrozhon.github.io/TCS500/
Problem: https://lefttosolve.com/cs/p/g-mms-universal-constant
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_g_mms_universal_constant

open Finset

noncomputable def bundle {n m : ℕ} (v : Fin m → ℝ) (a : Fin m → Fin n)
    (i : Fin n) : ℝ :=
  ∑ j ∈ univ.filter (fun j => a j = i), v j

/-- Compare with every share that the agent can guarantee by partitioning. -/
def achieves {n m : ℕ} (α : ℝ) (v : Fin n → Fin m → ℝ)
    (a : Fin m → Fin n) : Prop :=
  ∀ (i : Fin n) (b : Fin m → Fin n) (z : ℝ),
    (∀ j, z ≤ bundle (v i) b j) → α * z ≤ bundle (v i) a i

/-- The strict lower-bound challenge in the question. -/
theorem main : ∃ α : ℝ, 7/9 < α ∧ ∀ (n m : ℕ), 0 < n →
    ∀ v : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ v i j) →
    ∃ a : Fin m → Fin n, achieves α v a := by
  sorry

end OMA.S_g_mms_universal_constant
