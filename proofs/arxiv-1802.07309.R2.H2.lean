import OMAReductions.R_arxiv_1802_07309_R2
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : OMA.R_arxiv_1802_07309_R2.H2 := by
  intro X D B x C hd hb approx
  apply Metric.tendsto_nhds.mpr
  intro ε he
  let a := ε/4
  let b := min a (a^2/4)
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 < b := by unfold b; positivity
  obtain ⟨K,h⟩ := approx a ha b hp
  have hD : Tendsto (fun n => (a + 2*K) * D n) atTop (𝓝 0) := by
    simpa using hd.const_mul (a + 2*K)
  filter_upwards [h, hb b hp, hD.eventually (gt_mem_nhds hp)] with n hn hB hsmall
  obtain ⟨z,hz,hX⟩ := hn
  change (a + 2*K) * D n < b at hsmall
  have hx : |X n - z| ≤ 2*a := by
    apply le_of_mul_le_mul_left _ ha
    linarith only [hX,hB,hsmall,show b ≤ a^2/4 from min_le_right _ _,hp]
  rw [Real.dist_eq]
  have hsum := abs_sub_le (X n) z x
  linarith only [hx,hz,hsum,show b ≤ a from min_le_left _ _,show a = ε/4 from rfl,he]
