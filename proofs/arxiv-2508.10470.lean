import OMAStatements.S_arxiv_2508_10470
import Mathlib
open Set OMA.S_arxiv_2508_10470
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_10470.main := by
  intro X _ U p a b hc hm
  apply le_antisymm
  · apply iSup_le
    rintro ⟨n, t, ht, hts⟩
    have key : ∀ k, ∑ i ∈ Finset.range k, internalDist U (p (t i)) (p (t (i+1)))
        ≤ eVariationOn p (Icc (t 0) (t k)) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ]
        have h1 : internalDist U (p (t k)) (p (t (k+1))) ≤ eVariationOn p (Icc (t k) (t (k+1))) := by
          have hk := hts k
          have hk1 := hts (k+1)
          have hle : t k ≤ t (k+1) := ht (Nat.le_succ k)
          refine iInf_le_of_le (t k) (iInf_le_of_le (t (k+1)) (iInf_le_of_le p ?_))
          refine iInf_le_of_le ⟨hle, ?_, ?_, rfl, rfl⟩ le_rfl
          · exact hc.mono (Icc_subset_Icc hk.1 hk1.2)
          · exact fun x hx => hm ⟨(hk.1.trans hx.1), hx.2.trans hk1.2⟩
        have h0 : t 0 ≤ t k := ht (Nat.zero_le k)
        have := eVariationOn.Icc_add_Icc p (s := univ) h0 (ht (Nat.le_succ k)) (mem_univ (t k))
        simp only [univ_inter] at this
        calc _ ≤ eVariationOn p (Icc (t 0) (t k)) + eVariationOn p (Icc (t k) (t (k+1))) :=
              add_le_add ih h1
          _ = _ := this
    exact (key n).trans (eVariationOn.mono p (Icc_subset_Icc (hts 0).1 (hts n).2))
  · apply iSup_le
    intro q
    refine le_iSup_of_le q (Finset.sum_le_sum fun i _ => ?_)
    rw [edist_comm]
    refine le_iInf fun a' => le_iInf fun b' => le_iInf fun p' => le_iInf fun h => ?_
    obtain ⟨hab, -, -, h1, h2⟩ := h
    rw [← h1, ← h2]
    exact eVariationOn.edist_le p' (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
