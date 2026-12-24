import OMAStatements.S_arxiv_1903_04594
import Mathlib

-- ID: arxiv-1903.04594
-- UTC: 2026-12-22T14:18:26Z
-- Source: 5017213f5084aaad4862cabb331c7deb0c18a8b4
-- Model: GPT-6

open Set Filter
open scoped NNReal Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_1903_04594.main := by
  intro M _ γ hγ x
  let f : ℝ≥0 → ℝ := fun t => (t : ℝ) - dist x (γ t)
  have ray (s t : ℝ≥0) (h : s ≤ t) : dist (γ s) (γ t) = (t : ℝ) - s := by
    rw [hγ.dist_eq, NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (show (s : ℝ) ≤ (t : ℝ) from h))]
  have origin (t : ℝ≥0) : dist (γ 0) (γ t) = (t : ℝ) := by
    simpa using ray 0 t (bot_le)
  have mono : Monotone f := by
    intro s t h
    dsimp [f]
    linarith [dist_triangle x (γ s) (γ t), ray s t h]
  have bd : BddAbove (range f) := by
    refine ⟨dist (γ 0) x, ?_⟩
    rintro _ ⟨t, rfl⟩
    dsimp [f]
    linarith [dist_triangle (γ 0) x (γ t), origin t]
  refine ⟨⨆ t, f t, tendsto_atTop_ciSup mono bd, ?_⟩
  rw [mul_comm, ← div_le_iff₀ (by norm_num : (0 : ℝ) < 2), Metric.le_infDist (range_nonempty γ)]
  rintro _ ⟨t, rfl⟩
  have ht := le_ciSup bd t
  change (t : ℝ) - dist x (γ t) ≤ _ at ht
  linarith [dist_triangle (γ 0) (γ t) x, origin t, dist_comm x (γ t)]
