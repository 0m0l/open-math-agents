import OMAStatements.S_mo_194964
import Mathlib

open OMA.S_mo_194964 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194964.main) := by
  intro H
  let f : ℝ → State → State := fun _ u => fun i => if i = 0 then -1 else (u 1) ^ 2
  let x : ℝ → State := fun t i => if i = 0 then -t else 0
  have hfc : Continuous (fun tx : ℝ × State => f tx.1 tx.2) := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [f, hi, if_true]; exact continuous_const
    · simp only [f, hi, if_false]
      exact ((continuous_apply 1).comp continuous_snd).pow 2
  have hnl : Nonlinear f := by
    refine ⟨0, fun _ => 1, fun _ => 1, ?_⟩
    intro h
    have := congrFun h 1
    simp [f] at this
    norm_num at this
  have hxc : Continuous x := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [x, hi, if_true]; exact continuous_neg
    · simp only [x, hi, if_false]; exact continuous_const
  have hsol : ∀ t : ℝ, 0 ≤ t → Caputo 1 x t = f t (x t) := by
    intro t _
    funext i
    simp only [Caputo, if_true]
    by_cases hi : i = 0
    · simp only [x, f, hi, if_true]
      exact deriv_neg'' t
    · simp [x, f, hi]
  have h0 : ∀ i, 0 ≤ x 0 i := by
    intro i
    by_cases hi : i = 0 <;> simp [x, hi]
  have := H 1 one_pos le_rfl f hfc hnl x hxc hsol h0 1 zero_le_one 0
  simp [x] at this
  norm_num at this
