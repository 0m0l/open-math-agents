import OMAStatements.S_mo_159093
import Mathlib

open Filter Topology Set

theorem OMA.solution : type_of% @OMA.S_mo_159093.main := by
  intro K fs f hfs hlim
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  refine ⟨?_, ?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have hT : Tendsto (fun n => dist (fs n x) (fs n y)) atTop (𝓝 (dist (f x) (f y))) :=
      (hlim x hx).dist (hlim y hy)
    exact le_of_tendsto' hT fun n => (hfs n).1.dist_le_mul x hx y hy
  · have hT := hlim 0 h0
    have : (fun n => fs n 0) = fun _ => (0 : ℝ) := funext fun n => (hfs n).2
    rw [this] at hT
    exact (tendsto_nhds_unique tendsto_const_nhds hT).symm
