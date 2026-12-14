import OMAStatements.S_arxiv_2411_12652
import Mathlib

open OMA.S_arxiv_2411_12652 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2411_12652.main := by
  intro ι s C g n hg hn ho
  refine ⟨?_, fun i _ => ?_⟩
  · simp only [Component.excess, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  · obtain ⟨L, e, o, N, ha, ht, hno⟩ := C i
    simp only [Component.excess, Component.genus]
    omega
