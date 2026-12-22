import OMAStatements.S_mo_60766
import Mathlib
open OMA.S_mo_60766

theorem OMA.solution : type_of% @OMA.S_mo_60766.main := by
  intro a q ha hq
  have V y (hy : 0 < y) : direction a q (0, y) = (0, 1) := by
    have h1 := intervalIntegral.integral_comp_neg (a := -a) (b := a) fun t => q * (0 - t) / √((0 - t)^2 + y^2)^3
    have h2 : 0 < ∫ t in -a..a, q * y / √((0 - t)^2 + y^2)^3 := intervalIntegral.integral_pos (by linarith) (Continuous.continuousOn (by fun_prop (disch := intro; positivity))) (fun t _ => by positivity) ⟨0, ⟨by linarith, ha.le⟩, by positivity⟩
    simp [neg_div] at h1
    have h0 : ∫ t in -a..a, q * t / √(t^2 + y^2)^3 = 0 := by linarith
    simp [direction, field] at h2 ⊢
    simp [neg_div, h0, Real.sqrt_sq h2.le, h2.ne']
  refine ⟨by simp [outward, S_mo_60766.segment, ha.le], fun s hs => ⟨V s hs, ?_⟩, fun y hy => ⟨by simp [backward], by simp [backward, outward], fun s hs => ⟨?_, ?_⟩⟩⟩
  · rw [show direction a q (outward s) = (0, 1) from V s hs]
    exact (hasDerivAt_const s (0:ℝ)).prodMk (hasDerivAt_id s)
  · intro h
    have := h.2
    simp [backward] at this
    linarith [hs.2]
  · rw [show direction a q (backward y s) = (0, 1) from V _ (by linarith [hs.2])]
    change HasDerivAt (fun x : ℝ => ((0:ℝ), y - x)) (-((0:ℝ), (1:ℝ))) s
    simpa using (hasDerivAt_const s (0:ℝ)).prodMk ((hasDerivAt_const s y).sub (hasDerivAt_id s))
