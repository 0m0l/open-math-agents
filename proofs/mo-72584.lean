import OMAStatements.S_mo_72584
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_72584.main := by
  intro E _ _ _ G _ _ _ _ _ _ P Q hP hQ hPQ f g h
  have e := congrArg (fun D => D h) (hPQ.2 f g)
  have eP := congrArg (fun D => D h) (hP.2 f g)
  have eQ := congrArg (fun D => D h) (hQ.2 f g)
  simp only [LinearMap.add_apply, Derivation.add_apply, Derivation.commutator_apply, map_add] at e eP eQ
  unfold OMA.S_mo_72584.tensorLieDerivative
  refine ⟨?_, ?_, ?_⟩
  · linear_combination e - eP - eQ
  · rw [Derivation.commutator_apply]; ring
  · rw [Derivation.commutator_apply]; ring
