import OMAReductions.R_arxiv_2610_06141_R4_H3_R1
import Mathlib
open OMA.S_arxiv_2610_06141 Finset

theorem OMA.solution : OMA.R_arxiv_2610_06141_R4_H3_R1.H2 := by
  classical
  rintro N V b hb ⟨x,nx,px⟩
  let d := Module.finrank ℝ V
  let S : Set (ℝ × (Fin d → V)) :=
    {z | z.1 ∈ Set.Icc b 1 ∧ (∀ i, ‖z.2 i‖ = 1) ∧
      ∀ j : Fin N, ∑ i, max (|(z.2 i).val j| - (1-z.1)) 0 ≤ z.1}
  have closed : IsClosed S := by
    unfold S
    simp only [Set.ofPred_and,Set.ofPred_forall]
    refine IsClosed.inter (isClosed_Icc.preimage continuous_fst) (IsClosed.inter ?_ ?_)
    · apply isClosed_iInter
      intro i
      exact isClosed_eq (by fun_prop) continuous_const
    · apply isClosed_iInter
      intro j
      refine isClosed_le ?_ continuous_fst
      apply continuous_finsetSum
      intro i _
      have eval : Continuous fun z : ℝ × (Fin d → V) => (z.2 i).val j :=
        (continuous_apply j).comp
          (continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd))
      exact (eval.abs.sub (continuous_const.sub continuous_fst)).max continuous_const
  have comp : IsCompact S := by
    apply (isCompact_Icc.prod (isCompact_closedBall (0 : Fin d → V) 1)).of_isClosed_subset
      closed
    rintro z ⟨hz,unit,_⟩
    refine ⟨hz,?_⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => (unit i).le)
  have start : (b,x) ∈ S := ⟨⟨le_rfl,hb⟩,nx,px⟩
  obtain ⟨⟨c,y⟩,⟨⟨lo,hi⟩,ny,py⟩,best⟩ :=
    comp.exists_isMaxOn ⟨_,start⟩ continuous_fst.continuousOn
  refine ⟨c,lo,hi,⟨y,ny,py⟩,?_⟩
  rintro a ha ⟨z,nz,pz⟩
  rcases le_total a b with h|h
  · exact h.trans lo
  · exact best (show (a,z) ∈ S from ⟨⟨h,ha⟩,nz,pz⟩)
