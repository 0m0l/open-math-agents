import OMAReductions.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6, Apache-2.0, Copyright OpenAI. -/
open scoped Classical
theorem OMA.solution : OMA.R_wpc_vp_vs_vnp_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k R _ _ _ X I J _ _ _ T _ Y f l c g unit sim primed live
  have e : f ↑Y = (Y : k) := by
    rw [← nsmul_one, map_nsmul, unit, nsmul_one]
  have : (∑ x, ∑ h : I → J, ∑ z : (i : I) → T x i (h i), f (∏ i, l (h i) * g x i (h i) (z i))) = f ↑Y := by
    simp_rw [← map_sum]
    congr
    rw [← primed]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp [← sim, Finset.mul_sum, Fintype.prod_sum]
  grind
