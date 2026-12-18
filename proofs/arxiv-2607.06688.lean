import OMAStatements.S_arxiv_2607_06688
import Mathlib

open OMA.S_arxiv_2607_06688

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_06688.main := by
  intro E K _ _ _ _ _ _ U hU J hJ ω hω htame μ p t hp df v hd hdual hflow
  have ha := hω (p t) hp (v + J v)
  simp only [map_add, ContinuousLinearMap.add_apply, hω (p t) hp] at ha
  have hc := hd.comp_hasDerivAt t hflow
  have he : df (-(J v)) = -metricSq J (ω (p t) v) (ω (p t) (J v)) v := by
    rw [← hdual, metricSq, hJ, map_neg, map_neg]
    linarith
  rw [← he]
  exact hc
