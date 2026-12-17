import Mathlib.Data.Real.Basic

namespace OMA.S_mo_143481

/-- A subset `S ⊆ ℝ` is hereditary (inductive) if it contains `0` and is closed under `x ↦ x + 1`. -/
def IsHereditary (S : Set ℝ) : Prop :=
  (0 : ℝ) ∈ S ∧ ∀ x ∈ S, x + 1 ∈ S

/-- The impredicatively defined set of inductive real numbers: the intersection of all
hereditary subsets of `ℝ`. -/
def InductiveReals : Set ℝ :=
  {r : ℝ | ∀ S : Set ℝ, IsHereditary S → r ∈ S}

/--
Impredicative second-order characterization of `ℕ` inside `ℝ` (MathOverflow 143481):
1. `InductiveReals` is itself a hereditary subset of `ℝ`, and is the least hereditary subset
   of `ℝ` under inclusion.
2. A real number belongs to `InductiveReals` if and only if it is a natural number `(n : ℝ)`.
-/
theorem main :
    IsHereditary InductiveReals ∧
    (∀ S : Set ℝ, IsHereditary S → InductiveReals ⊆ S) ∧
    (∀ r : ℝ, r ∈ InductiveReals ↔ ∃ n : ℕ, (n : ℝ) = r) := by
  sorry

end OMA.S_mo_143481
