import OMAStatements.S_mo_406336
import Mathlib

-- Problem: mo-406336
-- Upstream: https://mathoverflow.net/questions/406336
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_406336

namespace OMA.Aux_mo_406336

variable {R : Type} [CommRing R]

lemma appendEuler (a b : List R) (t : R) :
    eulerPoly (a ++ b) t = eulerPoly a t * eulerPoly b t := by
  induction a with
  | nil => simp [eulerPoly]
  | cons x xs ih => simp only [List.cons_append, eulerPoly, ih, mul_assoc]

lemma factorEuler (s : SplitType) (a : List R) (t : R) :
    baseChangeEuler s a t = eulerPoly a t * eulerPoly (twistParams (quadSign s) a) t := by
  cases s with
  | split => simp [baseChangeEuler, twistParams, quadSign]
  | inert =>
    simp only [baseChangeEuler, twistParams, quadSign]
    induction a with
    | nil => simp [eulerPoly]
    | cons x xs ih =>
      simp only [List.map_cons, eulerPoly, ih]
      ring

end OMA.Aux_mo_406336

open OMA.Aux_mo_406336

theorem OMA.solution : type_of% @OMA.S_mo_406336.main := by
  refine ⟨fun _ _ => factorEuler, ?_, ?_, ?_, ?_⟩
  · intro R _ s a t
    cases s <;> simp [baseChangeEuler, twistParams, quadSign, List.map_map, Function.comp_def]
  · intro R _ a b t
    simp only [automorphicIndEuler, appendEuler, true_and]
    exact mul_comm _ _
  · intro R _ a b g t
    constructor
    · simp [automorphicIndEuler]
    · rintro rfl
      rw [appendEuler]
      exact factorEuler .inert g t
  · intro R _ s a t
    rw [appendEuler, factorEuler]
