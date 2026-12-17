import Mathlib

/-!
# "Almost everywhere" in the Pontryagin Maximum Principle?

Source: https://mathoverflow.net/questions/269440
Credit: @marcusbuffett

A counterexample to pointwise Hamiltonian maximization for measurable controls.
Take a scalar state with zero dynamics, initial state zero, free terminal
state, no terminal cost, control set {0, 1}, and running cost equal to the
control. Every control has the same state trajectory. The adjoint equation
and terminal condition force the costate to vanish, so the nontriviality
condition forces the cost multiplier to be positive. The Hamiltonian is
then minus the control times the cost multiplier.
-/

open MeasureTheory Set

namespace OMA.S_mo_269440

def admissible (u : ℝ → ℝ) : Prop :=
  Measurable u ∧ ∀ t, u t = 0 ∨ u t = 1

def maximizes (u : ℝ → ℝ) (κ t : ℝ) : Prop :=
  ∀ v : ℝ, (v = 0 ∨ v = 1) → -κ * v ≤ -κ * u t

theorem main :
    ∃ u : ℝ → ℝ, admissible u ∧
      (∀ v : ℝ → ℝ, admissible v →
        (∫ t in (0 : ℝ)..1, u t) ≤ ∫ t in (0 : ℝ)..1, v t) ∧
      (∀ κ : ℝ, 0 < κ → ∀ᵐ t : ℝ ∂volume.restrict (Icc 0 1), maximizes u κ t) ∧
      (∀ κ : ℝ, 0 < κ → ∃ t ∈ Ioo (0 : ℝ) 1, ¬ maximizes u κ t) := by
  sorry

end OMA.S_mo_269440
