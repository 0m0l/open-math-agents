import OMAStatements.S_mo_361212
import Mathlib

open OMA.S_mo_361212

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have hsc : SimplyConnectedSpace (ℝ × ℝ) := inferInstance
  have hns : NonpositiveSpacelike Real.cosh := by
    intro t P hP hpos
    exfalso
    have := hpos (1, 0) (by rw [hP]; trivial) (by simp)
    simp [normSq] at this
    linarith
  have e0 : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := funext (fun s => by simp)
  have eid : deriv (fun y : ℝ => y) = fun _ => 1 := funext (fun s => by simp)
  have e1 : deriv (fun _ : ℝ => (1 : ℝ)) = fun _ => 0 := funext (fun s => by simp)
  have esin : deriv (deriv Real.sin) = fun s => -Real.sin s := by
    rw [Real.deriv_sin, Real.deriv_cos']
  have ecosh : deriv (deriv Real.cosh) = Real.cosh := by
    rw [Real.deriv_cosh, Real.deriv_sinh]
  have hgeo : SpacelikeGeodesic Real.cosh (fun _ => 0) (fun y => y) := by
    refine ⟨contDiff_const, contDiff_id, fun s => ⟨?_, ?_, ?_⟩⟩
    · simp [normSq, e0, eid]
    · simp [e0, Real.deriv_cosh]
    · simp [e0, eid, e1]
  apply h Real.cosh Real.contDiff_cosh Real.cosh_pos hsc hns _ _ hgeo 0 Real.pi Real.pi_pos
  refine ⟨Real.sin, fun _ => 0, ⟨Real.contDiff_sin, contDiff_const, fun s => ⟨?_, ?_⟩⟩, ?_, ?_, ?_⟩
  · simp only [esin, ecosh, e0, eid, Real.deriv_cosh]
    simp
  · simp only [e0, eid, ecosh, Real.deriv_cosh]
    simp
  · simp
  · simp
  · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
    simp
