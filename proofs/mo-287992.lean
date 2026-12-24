import OMAStatements.S_mo_287992
import Mathlib

-- Problem: mo-287992
-- Upstream: https://mathoverflow.net/questions/287992
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open Set Topology Filter Metric OMA.S_mo_287992

namespace OMA.Aux_mo_287992

lemma exampleFail : ¬ Stein ({0}ᶜ : Set (Point 2)) := by
  let U : Set (Point 2) := {0}ᶜ
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  let K := sphere (0 : Point 2) 1
  have hs : K ⊆ U := by
    intro x hx
    change x ≠ 0
    rintro rfl
    simp [K] at hx
  intro h
  have hc := (h K hs (isCompact_sphere _ _)).isClosed
  let p : ℂ → ℂ → Point 2 := fun t z => ![t,z]
  have hp (t z : ℂ) (ht : t ≠ 0) : p t z ∈ U := by
    exact fun e => ht (congrFun (show p t z = 0 from e) 0)
  have lim : Tendsto (fun t => p t 0) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    fin_cases i
    · exact nhdsWithin_le_nhds
    · exact tendsto_const_nhds
  have bad : (0 : Point 2) ∈ HolHull U K := by
    apply hc.mem_of_tendsto lim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (ball_mem_nhds (0 : ℂ) one_pos)] with t ht hb
    refine ⟨hp t 0 ht, ?_⟩
    intro g hg c hbound
    have dp : Differentiable ℂ (p t) := by
      apply differentiable_pi.mpr
      intro i
      fin_cases i
      · exact differentiable_const _
      · exact differentiable_id
    have dg : Differentiable ℂ (g ∘ p t) := by
      intro z
      obtain ⟨G, hG, he⟩ := hg _ (hp t z ht)
      rw [nhdsWithin_eq_nhds.mpr (ho.mem_nhds (hp t z ht))] at he
      exact (hG.self_of_nhds.congr_of_eventuallyEq he).comp z (dp z)
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_ball (x := (0 : ℂ)) (r := 1)) dg.diffContOnCl ?_
      (subset_closure (mem_ball_self one_pos))
    rw [frontier_ball _ one_ne_zero]
    intro z hz
    apply hbound
    rw [mem_sphere, dist_zero_right] at hz ⊢
    rw [mem_ball, dist_zero_right] at hb
    apply le_antisymm
    · apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro i
      fin_cases i
      · exact hb.le
      · exact hz.le
    · exact hz.ge.trans (norm_le_pi_norm (p t z) 1)
  exact bad.1 rfl

end OMA.Aux_mo_287992

theorem OMA.solution : type_of% @OMA.S_mo_287992.main := by
  constructor
  · refine ⟨2, 0, {0}ᶜ, fun _ _ => 0, isClosed_singleton.isOpen_compl,
      isConnected_compl_singleton_of_one_lt_rank
        (Module.one_lt_rank_of_one_lt_finrank ?_) _, fun i => Fin.elim0 i, ?_⟩
    · simp [Point, Module.finrank_pi_fintype]
    · simp [ZeroLocus]
      exact OMA.Aux_mo_287992.exampleFail
  intro n r U f ho _ hf
  let Z := ZeroLocus U f
  constructor
  · intro h K hK hc
    rw [(h K hK hc).isClosed.closure_eq]
    exact Set.disjoint_left.mpr fun _ hx hy => hy.2 (ho.interior_eq.symm ▸ hx.1.1)
  intro h K hK hc
  let H := HolHull Z K
  have sub : H ⊆ Z := fun _ hx => hx.1
  have hu : H ⊆ U := fun _ hx => hx.1.1
  have closed : IsClosed H := by
    apply isClosed_of_closure_subset
    intro x hx
    have xu : x ∈ U := by
      by_contra hn
      exact Set.disjoint_left.mp (h K hK hc) hx
        ⟨closure_mono hu hx, fun hi => hn (interior_subset hi)⟩
    have xz : x ∈ Z := by
      refine ⟨xu, fun i => ?_⟩
      have ct := ((hf i).continuousOn x xu).mono hu
      have hm : MapsTo (f i) H {0} := fun _ hy => hy.1.2 i
      simpa using ct.mem_closure hx hm
    refine ⟨xz, ?_⟩
    intro g hg c hb
    obtain ⟨G, hd, he⟩ := hg x xz
    have cg : ContinuousWithinAt g Z x :=
      hd.self_of_nhds.continuousAt.continuousWithinAt.congr_of_eventuallyEq he
        (he.eq_of_nhdsWithin xz)
    exact ContinuousWithinAt.closure_le hx (cg.mono sub).norm continuousWithinAt_const
      (fun _ hy => hy.2 g hg c hb)
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn (continuous_id.continuousOn)
  apply (isCompact_closedBall (0 : Point n) (max C 0)).of_isClosed_subset closed
  intro x hx
  rw [mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  have hi : Holomorphic Z (fun y => y i) := by
    intro y _
    exact ⟨_, Eventually.of_forall (differentiable_apply i), EventuallyEq.rfl⟩
  exact (hx.2 _ hi C fun w hw => (norm_le_pi_norm w i).trans (hC w hw)).trans (le_max_left _ _)
