import OMAStatements.S_mo_486039
import Mathlib

/-!
Take S a countable dense subset of H. Its image under i is dense (dense range), so its closure is
everything and has μ-measure one. For a nondegenerate Gaussian ν, every singleton is null: pushing
forward by a nonzero functional gives a real Gaussian with positive variance, which has no atoms.
Hence the countable set S is ν-null.
-/

open MeasureTheory ProbabilityTheory in
theorem OMA.solution : type_of% @OMA.S_mo_486039.main := by
  intro H E _ _ _ _ _ _ _ _ _ _ _ _ _ i hi μ _
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense H
  refine ⟨S, hSc, hSc.measurableSet, ?_, ?_⟩
  · intro ν _ hvar
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    let L : StrongDual ℝ H := innerSL ℝ v
    have hL : L ≠ 0 := by
      intro h
      have h1 : L v = 0 := by rw [h]; rfl
      rw [innerSL_apply_apply, inner_self_eq_zero] at h1
      exact hv h1
    have hpos : (Var[L; ν]).toNNReal ≠ 0 := (Real.toNNReal_pos.2 (hvar L hL)).ne'
    have hnull : NullSingletonClass ν := by
      refine ⟨fun x => ?_⟩
      apply measure_mono_null (t := L ⁻¹' {L x})
      · intro y hy
        rw [Set.mem_singleton_iff] at hy
        rw [hy]
        rfl
      · rw [← Measure.map_apply L.measurable (measurableSet_singleton _),
          IsGaussian.map_eq_gaussianReal]
        exact gaussianReal_absolutelyContinuous _ hpos (measure_singleton (L x))
    exact hSc.measure_zero ν
  · rw [(hi.dense_image i.continuous hSd).closure_eq]
    exact measure_univ
