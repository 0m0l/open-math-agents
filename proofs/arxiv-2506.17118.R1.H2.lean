import OMAReductions.R_arxiv_2506_17118_R1
import Mathlib

open OMA.S_arxiv_2506_17118 Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Topology Classical

theorem OMA.solution : OMA.R_arxiv_2506_17118_R1.H2 := by
  intro X approx
  obtain ⟨r,_,hr,tr⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose d hd using fun m => approx _ (hr m)
  have near (i j : ℕ) : |d i - d j| < r i + r j := by
    have hh := (hd i).add (hd j)
    rw [zero_add] at hh
    obtain ⟨n,hn⟩ := (hh.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
    have : IsProbabilityMeasure (standardLaw n) := by unfold standardLaw; infer_instance
    by_contra! h
    apply hn.not_ge
    refine le_trans ?_ (measure_union_le _ _)
    rw [← this.measure_univ]
    apply measure_mono
    intro A _
    by_cases he : r i ≤ |X n A - d i|
    · exact Or.inl he
    · apply Or.inr
      change r j ≤ |X n A - d j|
      refine le_of_not_gt fun h' => h.not_gt ?_
      rw [abs_sub_comm] at he
      exact (abs_sub_le (d i) (X n A) (d j)).trans_lt (add_lt_add (lt_of_not_ge he) h')
  have hc : CauchySeq d := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N,hN⟩ := eventually_atTop.1 (tr.eventually (gt_mem_nhds (half_pos he)))
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [Real.dist_eq]
    exact (near i j).trans_le ((add_lt_add (hN i hi) (hN j hj)).le.trans (add_halves ε).le)
  obtain ⟨c,tc⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨c,fun ε he => ?_⟩
  obtain ⟨i,hi,hi'⟩ := ((tr.eventually (gt_mem_nhds (half_pos he))).and
    (Metric.tendsto_nhds.mp tc (ε/2) (half_pos he))).exists
  rw [Real.dist_eq] at hi'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hd i) (Eventually.of_forall fun _ => bot_le) (Eventually.of_forall fun n => ?_)
  apply measure_mono
  intro A h
  exact le_of_not_gt fun hlt => (not_lt_of_ge h) ((abs_sub_le (X n A) (d i) c).trans_lt
    ((add_lt_add (hlt.trans hi) hi').trans_le (add_halves ε).le))
