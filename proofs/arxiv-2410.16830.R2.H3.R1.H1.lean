import OMAReductions.R_arxiv_2410_16830_R2_H3_R1
import Mathlib

open Filter MeasureTheory Finset
open scoped Topology

theorem OMA.solution : OMA.R_arxiv_2410_16830_R2_H3_R1.H1 := by
  intro N w s t r hw hr hc h
  obtain ⟨x,y,hx,hy,hs,ht,hp⟩ := h
  have ha : (∏ e ∈ s \ t, w e) ≤ x ^ (s \ t).card := by
    rw [← prod_const]
    exact prod_le_prod (fun i _ => (hw i).le) hs
  have hb : y ^ (s \ t).card ≤ (∏ e ∈ t \ s, w e) := by
    rw [hc,← prod_const]
    exact prod_le_prod (fun _ _ => hy.le) ht
  have hm := ha.trans (hp.trans (mul_le_mul_of_nonneg_left hb hr))
  rw [← prod_inter_mul_prod_sdiff s t w,← prod_inter_mul_prod_sdiff t s w,
    inter_comm t s,mul_left_comm r]
  exact mul_le_mul_of_nonneg_left hm (prod_nonneg fun i _ => (hw i).le)
