import OMAStatements.S_mo_301132
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_301132.main := by
  intro E M P _ _ _ _ _ _ _ _ _ c x hc
  refine ⟨fun m hm => ?_, ?_, fun g p hg hgp => ?_⟩
  · have : fderiv ℝ c x = 0 := by
      rw [(show c =ᶠ[nhds x] fun _ => m from hm).fderiv_eq]; exact fderiv_const_apply m
    rw [this]; simp
  · rw [fderiv_id]; simp
  · rw [← hgp] at hc
    rw [fderiv_comp p hc hg]
    show LinearMap.range ((fderiv ℝ c (g p)).toLinearMap.comp (fderiv ℝ g p).toLinearMap) = _
    rw [LinearMap.range_comp, hgp]
