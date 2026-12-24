import OMAReductions.R_arxiv_1802_07309_R2_H3_R1
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_1802_07309_R2_H3_R1.H2 := by
  intro D F M α h ha hh hm hf hb
  have pos : 0 < h * (α/2) := by positivity
  have hu : Tendsto (fun n => (2 * F n) / (h * (α/2))) atTop (𝓝 0) := by
    simpa using (hf.const_mul 2).div_const (h * (α/2))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · exact hb.mono fun _ hx => hx.1
  filter_upwards [hb, hm.eventually (lt_mem_nhds (half_lt_self ha))] with n hn hnM
  apply (le_div_iff₀ pos).mpr
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnM.le hh.le) hn.1).trans hn.2
