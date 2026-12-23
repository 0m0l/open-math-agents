import OMAStatements.S_arxiv_2111_04401
import Mathlib

open Set Function OMA.S_arxiv_2111_04401 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2111_04401.main := by
  intro n m cells B smooth hcells hpoly hsmooth hsum
  dsimp only
  have hwB : ContDiffOn ℝ 1 (partitionWeight B smooth) (Icc 0 1) := by
    unfold partitionWeight
    exact ContDiffOn.sum fun i hi => hsmooth i hi
  have hpB : PolynomialOnCells cells (partitionWeight B smooth) := by
    intro j
    choose p hp using fun i => hpoly i j
    refine ⟨∑ i ∈ smooth, p i, fun x hx => ?_⟩
    simp [partitionWeight, Polynomial.eval_finsetSum, hp _ hx]
  refine ⟨hwB, contDiffOn_const.sub hwB, hpB, ?_, ?_, ?_, ?_⟩
  · intro j
    obtain ⟨p, hp⟩ := hpB j
    exact ⟨1 - p, fun x hx => by simp [hp hx]⟩
  · refine closure_minimal ?_ ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_tsupport _)
    intro x hx
    rw [mem_support, indicator_apply_ne_zero] at hx
    obtain ⟨hxI, hxs⟩ := hx
    obtain ⟨i, hi, hBi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxs
    refine mem_biUnion (by simpa using hi) (subset_tsupport _ ?_)
    rw [mem_support, indicator_apply_ne_zero]
    exact ⟨hxI, hBi⟩
  · refine closure_minimal ?_ ((Set.toFinite _).isClosed_biUnion fun i _ => isClosed_tsupport _)
    intro x hx
    rw [mem_support, indicator_apply_ne_zero] at hx
    obtain ⟨hxI, hxs⟩ := hx
    have hsplit := Finset.sum_add_sum_compl smooth (fun i => B i x)
    rw [hsum x hxI] at hsplit
    have hxs' : ∑ i ∈ smoothᶜ, B i x ≠ 0 := by
      intro h0
      apply hxs
      show 1 - partitionWeight B smooth x = 0
      unfold partitionWeight
      linarith
    obtain ⟨i, hi, hBi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hxs'
    refine mem_biUnion (by simpa using hi) (subset_tsupport _ ?_)
    rw [mem_support, indicator_apply_ne_zero]
    exact ⟨hxI, hBi⟩
  · intro x _
    ring
