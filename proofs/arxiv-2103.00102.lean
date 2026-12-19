import OMAStatements.S_arxiv_2103_00102
import Mathlib

open Filter Set OMA.S_arxiv_2103_00102
open scoped Topology

private lemma bound_piece {X : Type*} [TopologicalSpace X] {V : Set X} {a : X → ℝ}
    (hc : IsCompact V) (ha : ContinuousOn a V) (hp : ∀ x, 0 < a x) {x : X} (hx : x ∈ V) :
    |Real.log (a x)| ≤ logBound a V := by
  have h : ContinuousOn (fun y => |Real.log (a y)|) V := (ha.log fun y _ => (hp y).ne').abs
  apply le_csSup
  · exact ((hc.image_of_continuousOn h).insert 0).bddAbove
  · exact Or.inr ⟨x, hx, rfl⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_00102.main := by
  intro X _ _ F V a _ hv _ hu hp hF ht hc
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ F
  · have hl : Tendsto (fun y => Real.log (a y)) (𝓝 x) (𝓝 0) := by
      apply Metric.tendsto_nhds.mpr
      intro e he
      obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds he))
      have havoid : ∀ i ∈ Finset.range N, ∀ᶠ y in 𝓝 x, y ∉ V i := by
        intro i _
        apply (hv i).1.1.isOpen_compl.mem_nhds
        intro hm
        have hu' : x ∈ ⋃ n, V n := mem_iUnion.mpr ⟨i,hm⟩
        rw [hu] at hu'
        exact hu' hx
      filter_upwards [(Finset.eventually_all (Finset.range N)).2 havoid] with y hy
      rw [Real.dist_eq, sub_zero]
      by_cases hyF : y ∈ F
      · simpa [hF y hyF] using he
      · have hym : y ∈ ⋃ n, V n := hu.symm ▸ hyF
        obtain ⟨i,hi⟩ := mem_iUnion.mp hym
        have hNi : N ≤ i := by
          by_contra! hh
          exact hy i (Finset.mem_range.mpr hh) hi
        exact (bound_piece (hv i).1.1.isCompact (hc i) hp hi).trans_lt (hN i hNi)
    have hex := Real.continuous_exp.continuousAt.tendsto.comp hl
    simpa [ContinuousAt, Function.comp_def, Real.exp_log (hp _), hF x hx] using hex
  · have hym : x ∈ ⋃ n, V n := hu.symm ▸ hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp hym
    exact (hc i x hi).continuousAt ((hv i).1.2.mem_nhds hi)
