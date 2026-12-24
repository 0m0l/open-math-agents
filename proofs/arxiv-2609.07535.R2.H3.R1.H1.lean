import OMAReductions.R_arxiv_2609_07535_R2_H3_R1
import Mathlib
open scoped RealInnerProductSpace

theorem OMA.solution : OMA.R_arxiv_2609_07535_R2_H3_R1.H1 := by
  intro P x t a b c d hab h ha hb hc hd
  have hcd := (norm_add_le c d).trans (add_le_add hc hd)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hcd 2
  rw [norm_add_sq_real, norm_add_sq_real a b, h, hab, ha]
  linarith
