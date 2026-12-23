import OMAStatements.S_mo_406914
import Mathlib

/-!
A holomorphic function with zero imaginary part is constant on the connected
open disk by the open mapping theorem. Continuity extends that value to the
boundary.
-/

open Metric Set

theorem OMA.solution : type_of% @OMA.S_mo_406914.main := by
  intro f hcont hdiff him
  obtain ⟨c, hc⟩ := (hdiff.analyticOnNhd isOpen_ball).eq_const_of_im_eq_const
    (fun z hz => him z (ball_subset_closedBall hz)) isOpen_ball
    (isConnected_ball zero_lt_one)
  have heq : EqOn f (fun _ => c) (ball 0 1) := fun z hz => hc z hz
  have hclosed := heq.of_subset_closure hcont continuousOn_const ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) one_ne_zero])
  exact ⟨c, fun _ hz => hclosed hz⟩
