import OMAStatements.S_mo_429693
import Mathlib

open OMA.S_mo_429693

noncomputable def OMA.mo429693L : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 0 + D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 1)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 1

noncomputable def OMA.mo429693L' : V →L[ℝ] V :=
  ContinuousLinearMap.pi fun i : Fin 2 =>
    if i = 0 then ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 0 - D.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 1)
    else ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => S) 1

theorem OMA.solution : type_of% @OMA.S_mo_429693.main := by
  refine ⟨!![0, 1; 0, 0], ?_, ?_, ?_⟩
  · intro h
    have := congrFun (congrFun h 0) 1
    simp at this
  · simp [Matrix.det_fin_two]
  · refine ⟨ContinuousLinearEquiv.equivOfInverse OMA.mo429693L OMA.mo429693L' ?_ ?_, ?_⟩
    · intro f
      funext i
      fin_cases i <;> simp [OMA.mo429693L, OMA.mo429693L']
    · intro f
      funext i
      fin_cases i <;> simp [OMA.mo429693L, OMA.mo429693L']
    · intro f
      funext i
      fin_cases i <;> simp [OMA.mo429693L, act, Fin.sum_univ_two]
