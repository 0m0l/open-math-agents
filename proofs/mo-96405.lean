import OMAStatements.S_mo_96405
import Mathlib

namespace OMA.MO96405

open OMA.S_mo_96405

open OMA.S_mo_96405

theorem main' : 
    ∀ (L P Q : ℝ → ℝ), DifferentiableAt ℝ L 0 → DifferentiableAt ℝ P 0 →
      DifferentiableAt ℝ Q 0 → P 0 ≠ 0 →
        (fun ε => L ε + Q ε / P ε) 0 = L 0 + Q 0 / P 0 ∧
        deriv (fun ε => L ε + Q ε / P ε) 0 =
          deriv L 0 - (deriv P 0 * Q 0 - P 0 * deriv Q 0) / P 0 ^ 2
    := by
  intro L P Q hL hP hQ h0
  refine ⟨rfl, ?_⟩
  have h : HasDerivAt (fun ε => L ε + Q ε / P ε)
      (deriv L 0 + (deriv Q 0 * P 0 - Q 0 * deriv P 0) / P 0 ^ 2) 0 :=
    hL.hasDerivAt.add (hQ.hasDerivAt.div hP.hasDerivAt h0)
  rw [h.deriv]
  ring

end OMA.MO96405

theorem OMA.solution : type_of% @OMA.S_mo_96405.main := by
  exact OMA.MO96405.main'
