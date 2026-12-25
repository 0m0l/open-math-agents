import OMAReductions.R_wp_spectral_gap_conjecture_R2

-- Step wp-spectral-gap-conjecture.R2.H1: hypothesis H1 of reduction wp-spectral-gap-conjecture.R2
-- Credit: @vavo

open MeasureTheory OMA.S_wp_spectral_gap_conjecture
open scoped Matrix.Norms.L2Operator

noncomputable section

private lemma compactSU : CompactSpace SU2 := by
  let V := Matrix (Fin 2) (Fin 2) ℂ
  have hc : IsClosed (SU2 : Set V) := by
    change IsClosed ((unitary V : Set V) ∩ {A : V | A.det = 1})
    exact isClosed_unitary.inter (isClosed_eq (continuous_id.matrix_det) continuous_const)
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : V) 1).of_isClosed_subset hc ?_
  intro A hA
  have hu : A ∈ unitary V := (Matrix.mem_specialUnitaryGroup_iff.mp hA).1
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary hu).le

local instance : MeasurableSpace SU2 := borel SU2
local instance : BorelSpace SU2 := ⟨rfl⟩

theorem OMA.solution : OMA.R_wp_spectral_gap_conjecture_R2.H1 := by
  let : CompactSpace SU2 := compactSU
  let : IsTopologicalGroup SU2 := {
    continuous_mul := by
      exact (continuous_subtype_val.comp continuous_fst |>.mul
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    continuous_inv := by
      exact continuous_subtype_val.star.subtype_mk _
  }
  let K : TopologicalSpace.PositiveCompacts SU2 :=
    ⟨⟨Set.univ, isCompact_univ⟩, by change (interior (Set.univ : Set SU2)).Nonempty; simp⟩
  exact ⟨compactSU, Measure.haarMeasure K, Measure.isHaarMeasure_haarMeasure K,
    ⟨Measure.haarMeasure_self (K₀ := K)⟩⟩

end
