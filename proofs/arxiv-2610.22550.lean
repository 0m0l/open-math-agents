import OMAStatements.S_arxiv_2610_22550

open OMA.S_arxiv_2610_22550 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2610_22550.main := by
  intro ι _ w x t hw
  set m := mean w x with hm
  have hmean : mean w (fun i => m + t * (x i - m)) = m := by
    unfold mean
    have : ∀ i, w i * (m + t * (x i - m)) = (1 - t) * m * w i + t * (w i * x i) := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hw]
    rw [hm, mean]
    ring
  unfold variance
  rw [hmean, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  ring
