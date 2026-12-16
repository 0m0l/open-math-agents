import OMAStatements.S_arxiv_2103_00102
import Mathlib

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V α hF hV hdisj hU hpos h1 hlim hcont
  have hbdd : ∀ n, BddAbove (insert 0 ((fun x => |Real.log (α x)|) '' V n)) := by
    intro n
    refine BddAbove.insert 0 ?_
    have hc : IsCompact (V n) := (hV n).1.isClosed.isCompact
    exact hc.bddAbove_image ((hcont n).log (fun x _ => (hpos x).ne')).abs
  have hle : ∀ n, ∀ y ∈ V n, |Real.log (α y)| ≤ OMA.S_arxiv_2103_00102.logBound α (V n) :=
    fun n y hy => le_csSup (hbdd n) (Set.mem_insert_of_mem _ ⟨y, hy, rfl⟩)
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ F
  · have hlog : Tendsto (fun y => Real.log (α y)) (𝓝 x) (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim ε hε
      have hopen : IsOpen (⋃ n ∈ Finset.range N, V n)ᶜ :=
        (isClosed_biUnion_finset (fun n _ => (hV n).1.isClosed)).isOpen_compl
      have hxmem : x ∈ (⋃ n ∈ Finset.range N, V n)ᶜ := by
        simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro n _ hxn
        have : x ∈ ⋃ n, V n := Set.mem_iUnion.2 ⟨n, hxn⟩
        rw [hU] at this
        exact this hx
      filter_upwards [hopen.mem_nhds hxmem] with y hy
      by_cases hyF : y ∈ F
      · rw [h1 y hyF, Real.log_one, dist_self]; exact hε
      · have : y ∈ ⋃ n, V n := by rw [hU]; exact hyF
        obtain ⟨m, hm⟩ := Set.mem_iUnion.1 this
        have hmN : N ≤ m := by
          by_contra hlt
          push Not at hlt
          simp only [Set.mem_compl_iff, Set.mem_iUnion, not_exists] at hy
          exact hy m (Finset.mem_range.2 hlt) hm
        have h2 := hN m hmN
        rw [Real.dist_eq, sub_zero] at h2 ⊢
        calc |Real.log (α y)| ≤ OMA.S_arxiv_2103_00102.logBound α (V m) := hle m y hm
          _ ≤ |OMA.S_arxiv_2103_00102.logBound α (V m)| := le_abs_self _
          _ < ε := h2
    have := (Real.continuous_exp.tendsto 0).comp hlog
    rw [Real.exp_zero] at this
    rw [ContinuousAt, h1 x hx]
    refine this.congr (fun y => ?_)
    simp [Real.exp_log (hpos y)]
  · have : x ∈ ⋃ n, V n := by rw [hU]; exact hx
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 this
    exact (hcont m).continuousAt ((hV m).1.isOpen.mem_nhds hm)
