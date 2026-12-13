import OMAStatements.S_arxiv_2103_00102

open OMA.S_arxiv_2103_00102
open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α _ hV _ hU hpos hF htend hcont
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hxF : x ∈ F
  · rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hexp : ContinuousAt Real.exp 0 := Real.continuous_exp.continuousAt
    rw [Metric.continuousAt_iff] at hexp
    obtain ⟨δ, hδpos, hδ⟩ := hexp ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 htend δ hδpos
    let U : Set X := (⋃ n ∈ Finset.range N, V n)ᶜ
    have hUopen : IsOpen U := by
      refine isOpen_compl_iff.2 ?_
      exact isClosed_biUnion_finset fun n _ => (hV n).1.isClosed
    have hxU : x ∈ U := by
      simp only [U, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
      intro n _ hxn
      have : x ∈ ⋃ k, V k := Set.mem_iUnion.2 ⟨n, hxn⟩
      rw [hU] at this
      exact this hxF
    refine Filter.mem_of_superset (hUopen.mem_nhds hxU) ?_
    intro y hyU
    change dist (α y) (α x) < ε
    rw [hF x hxF]
    by_cases hyF : y ∈ F
    · rw [hF y hyF, dist_self]
      exact hε
    · have hyU' : y ∈ ⋃ n, V n := by rw [hU]; exact hyF
      obtain ⟨n, hyn⟩ := Set.mem_iUnion.1 hyU'
      have hnN : N ≤ n := by
        by_contra hlt
        push_neg at hlt
        apply hyU
        exact Set.mem_biUnion (Finset.mem_range.2 hlt) hyn
      have hcompV : IsCompact (V n) := (hV n).1.isClosed.isCompact
      have hcont_log : ContinuousOn (fun z => |Real.log (α z)|) (V n) :=
        ((hcont n).log fun z _ => ne_of_gt (hpos z)).abs
      have hbdd : BddAbove (insert (0 : ℝ) ((fun z => |Real.log (α z)|) '' V n)) :=
        (hcompV.image_of_continuousOn hcont_log).bddAbove.insert 0
      have hle : |Real.log (α y)| ≤ logBound α (V n) :=
        le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨y, hyn, rfl⟩)
      have hlt_δ : |Real.log (α y)| < δ := by
        have hdn := hN n hnN
        rw [Real.dist_eq, sub_zero] at hdn
        exact lt_of_le_of_lt hle (lt_of_le_of_lt (le_abs_self _) hdn)
      have hdist_log : dist (Real.log (α y)) 0 < δ := by
        rw [Real.dist_eq, sub_zero]
        exact hlt_δ
      have hres := hδ hdist_log
      rwa [Real.exp_log (hpos y), Real.exp_zero] at hres
  · have hxU : x ∈ ⋃ n, V n := by rw [hU]; exact hxF
    obtain ⟨n, hxn⟩ := Set.mem_iUnion.1 hxU
    exact (hcont n).continuousAt ((hV n).1.isOpen.mem_nhds hxn)

