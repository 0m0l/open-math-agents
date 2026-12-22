import OMAStatements.S_mo_361212
import Mathlib

open OMA.S_mo_361212 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361212.main) := by
  intro h
  have hsc : SimplyConnectedSpace (ℝ × ℝ) := inferInstance
  have hdc : deriv Real.cosh = Real.sinh := Real.deriv_cosh
  have hds : deriv Real.sinh = Real.cosh := Real.deriv_sinh
  have hns : NonpositiveSpacelike Real.cosh := by
    intro t P hP hpos
    exfalso
    have := hpos (1, 0) (by simp [hP]) (by simp)
    simp [normSq] at this
    linarith
  have hgeo : SpacelikeGeodesic Real.cosh (fun _ => 0) id := by
    refine ⟨contDiff_const, contDiff_id, fun s => ?_⟩
    simp [normSq, hdc, hds]
  apply h Real.cosh Real.contDiff_cosh (fun t => Real.cosh_pos t) hsc hns _ _ hgeo 0 Real.pi
    Real.pi_pos
  refine ⟨Real.sin, fun _ => 0, ⟨Real.contDiff_sin, contDiff_const, fun s => ?_⟩, ?_, ?_, ?_⟩
  · simp [hdc, hds, Real.deriv_sin, Real.deriv_cos]
  · simp
  · simp
  · refine ⟨Real.pi / 2, ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, ?_⟩
    simp
