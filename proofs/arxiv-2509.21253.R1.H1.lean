import OMAReductions.R_arxiv_2509_21253_R1
import Mathlib
open Finset

theorem OMA.solution : OMA.R_arxiv_2509_21253_R1.H1 := by
  intro N E V K hk h0 hn hv step
  have h := sum_le_sum (s := range N) fun i hi => step i (mem_range.mp hi)
  rw [sum_add_distrib,← mul_sum,sum_range_sub',← sum_div,hv,sub_zero] at h
  have hs : ∑ i ∈ range N, E (i+1) = (∑ i ∈ range N, E i) - E 0 := by
    have eq := sum_range_succ' E N
    rw [sum_range_succ,hn] at eq
    linarith
  rw [hs] at h
  linarith
