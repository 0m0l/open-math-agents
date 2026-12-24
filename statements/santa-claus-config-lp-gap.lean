import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-!
# Integrality gap of the configuration LP for restricted Santa Claus

Source: https://arxiv.org/abs/2611.15392
Problem: https://lefttosolve.com/cs/p/santa-claus-config-lp-gap
Adapted from the Left to Solve working text by @thatoneguy006.
-/

namespace OMA.S_santa_claus_config_lp_gap

open Finset

structure SC where
  np : ℕ
  nr : ℕ
  v : Fin nr → ℝ
  W : Fin np → Finset (Fin nr)
def SC.val (I : SC) (A : Finset (Fin I.nr)) : ℝ := ∑ j ∈ A, I.v j
/-- Configuration LP feasible at target T: y i C is the weight of configuration C for player i. -/
def SC.CLP (I : SC) (T : ℝ) : Prop := (∀ j, 0 ≤ I.v j) ∧ ∃ y : Fin I.np → Finset (Fin I.nr) → ℝ,
  (∀ i C, 0 ≤ y i C) ∧ (∀ i C, 0 < y i C → C ⊆ I.W i ∧ T ≤ I.val C) ∧
  (∀ i, ∑ C, y i C = 1) ∧ (∀ j, ∑ i, ∑ C ∈ univ.filter (fun C => j ∈ C), y i C ≤ 1)
/-- An allocation: disjoint wanted bundles. -/
def SC.Alloc (I : SC) (A : Fin I.np → Finset (Fin I.nr)) : Prop :=
  (∀ i, A i ⊆ I.W i) ∧ ∀ i k, i ≠ k → Disjoint (A i) (A k)
/-- Lower bound above 2: an instance, CLP-feasible at T, where every allocation leaves someone below T/2. -/
theorem main : ∃ (I : SC) (T : ℝ), 0 < I.np ∧ 0 < T ∧ I.CLP T ∧ ∀ A, I.Alloc A → ∃ i, 2 * I.val (A i) < T := by
  sorry

end OMA.S_santa_claus_config_lp_gap
