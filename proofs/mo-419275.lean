import OMAStatements.S_mo_419275
import Mathlib

/-!
The zero process is constant, hence adapted, and its natural filtration is trivial. If W were
adapted to it, W 1 would be measurable for the trivial sigma-algebra, hence constant, so its
variance would be 0, while the variance of a Brownian motion at time 1 is 1.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_419275.main := by
  intro Ω _ P _ F W hB _ _
  refine ⟨fun _ => stronglyMeasurable_const, fun _ _ => rfl, fun hW => ?_⟩
  have hle : (Filtration.natural (m := inferInstance) (OMA.S_mo_419275.zeroProcess Ω)
      (fun _ => stronglyMeasurable_const)) 1 ≤ ⊥ :=
    iSup₂_le fun _ _ => (MeasurableSpace.comap_const (α := Ω) (0 : ℝ)).le
  obtain ⟨c, hc⟩ := stronglyMeasurable_bot_iff.mp ((hW 1).mono hle)
  have h := hB.toIsPreBrownianReal.covariance_eval 1 1
  rw [hc, covariance_const_left] at h
  simp at h
