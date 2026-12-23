import OMAStatements.S_mo_479388
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

open Filter Topology OMA.S_mo_479388

theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  constructor
  · intro Ωs αs βs Ω α β dα dβ _ hβ hdα hdβ
    refine ⟨?_, ?_, ?_⟩
    · intro c
      have hlin : (fun s => ((c * α + β) - (c * αs s + βs s)) / (Ω - Ωs s)) =
          fun s => c * ((α - αs s) / (Ω - Ωs s)) + (β - βs s) / (Ω - Ωs s) := by
        ext s
        ring
      rw [hlin]
      exact (hdα.const_mul c).add hdβ
    · have hprod : (fun s => (α * β - αs s * βs s) / (Ω - Ωs s)) =
          fun s => α * ((β - βs s) / (Ω - Ωs s)) + ((α - αs s) / (Ω - Ωs s)) * βs s := by
        ext s
        ring
      rw [hprod]
      exact (hdβ.const_mul α).add (hdα.mul hβ)
    · intro c
      have hzero : (fun s => (c - c) / (Ω - Ωs s)) = fun _ => (0 : ℝ) := by
        ext s
        simp
      rw [hzero]
      exact tendsto_const_nhds
  · intro αs hsum
    have hcauchy : CauchySeq αs := by
      refine cauchySeq_of_summable_dist ?_
      simpa [Real.dist_eq] using hsum
    exact cauchySeq_tendsto_of_complete hcauchy
