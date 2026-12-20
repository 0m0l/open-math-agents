import OMAStatements.S_mo_383471
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_383471.main := by
  intro M _ s a
  refine ⟨FreeMonoid.lift (fun n => (⇑s)^[n] a), ⟨by simp, fun n => ?_⟩, ?_⟩
  · simp [Function.iterate_succ_apply']
  · rintro h ⟨h0, hs⟩
    apply FreeMonoid.hom_eq
    intro n
    simp only [FreeMonoid.lift_eval_of]
    induction n with
    | zero => simpa using h0
    | succ n ih => rw [hs, ih, Function.iterate_succ_apply']
