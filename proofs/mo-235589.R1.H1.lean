import OMAReductions.R_mo_235589_R1

-- First step of the planar reduction in PR #196889, from MO 235589.
-- A chart identifies the part beyond any compact core with an exterior
-- of a disk. Those exteriors are connected and accumulate on the entire frontier.

namespace PlanarExterior

open Set Metric Topology

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private theorem exterior_preconnected {r : ℝ} (hr : 0 < r) :
    IsPreconnected {x : Plane | r < ‖x‖} := by
  have dim : 1 < Module.rank ℝ Plane := by
    rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
    norm_num
  let scale : ℝ × Plane → Plane := fun p => p.1 • p.2
  have polar : scale '' (Ioi r ×ˢ sphere (0 : Plane) 1) = {x | r < ‖x‖} := by
    ext x
    constructor
    · rintro ⟨⟨t, y⟩, ⟨ht, hy⟩, rfl⟩
      have hn : ‖y‖ = 1 := by simpa using hy
      change r < ‖t • y‖
      simpa [norm_smul, Real.norm_eq_abs, abs_of_pos (hr.trans ht), hn] using ht
    · intro hx
      have hpos : 0 < ‖x‖ := hr.trans hx
      refine ⟨(‖x‖, ‖x‖⁻¹ • x), ⟨hx, ?_⟩, ?_⟩
      · simp [norm_smul, hpos.ne']
      · simp [scale, smul_smul, hpos.ne']
  rw [← polar]
  exact (isPreconnected_Ioi.prod (isPreconnected_sphere dim 0 1)).image scale
    (continuous_fst.smul continuous_snd).continuousOn

private theorem frontier_preconnected {U : Set Plane} (ho : IsOpen U)
    (hb : Bornology.IsBounded U) (e : U ≃ₜ Plane) : IsPreconnected (frontier U) := by
  let f : Plane → Plane := fun y => e.symm y
  have hf : Continuous f := continuous_subtype_val.comp e.symm.continuous
  have ran : range f = U := by
    ext x
    exact ⟨fun ⟨y, h⟩ => h ▸ (e.symm y).property,
      fun hx => ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).2
  intro a b ha hb' cover sep
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := normal_separation ha hb' sep
  let K := closure U \ (u ∪ v)
  have hK : IsCompact K := hb.isCompact_closure.diff (hu.union hv)
  have inside : K ⊆ range f := by
    rw [ran]
    intro x hx
    by_contra hn
    have hfront : x ∈ frontier U := ho.frontier_eq.symm ▸ ⟨hx.1, hn⟩
    exact hx.2 (union_subset_union hau hbv (cover hfront))
  have inducing : IsInducing f := IsInducing.subtypeVal.comp e.symm.isEmbedding.isInducing
  obtain ⟨M, bound⟩ := (inducing.isCompact_preimage' hK inside).isBounded.exists_norm_le
  let r := max M 0 + 1
  have hr : 0 < r := by dsimp [r]; linarith [le_max_right M 0]
  have hMr : M ≤ r := by dsimp [r]; linarith [le_max_left M 0]
  let tail := f '' {x | r < ‖x‖}
  have tail_cover : tail ⊆ u ∪ v := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact (not_le_of_gt hx) ((bound x ⟨subset_closure (e.symm x).property, hn⟩).trans hMr)
  have tail_side := isPreconnected_iff_subset_of_disjoint.mp
    ((exterior_preconnected hr).image f hf.continuousOn) u v hu hv tail_cover
    (by rw [huv.inter_eq, inter_empty])
  let core := f '' closedBall 0 r
  have hc : IsClosed core := ((isCompact_closedBall 0 r).image hf).isClosed
  have allU : U ⊆ core ∪ tail := by
    rw [← ran]
    rintro _ ⟨x, rfl⟩
    by_cases hx : ‖x‖ ≤ r
    · exact Or.inl ⟨x, by simpa using hx, rfl⟩
    · exact Or.inr ⟨x, lt_of_not_ge hx, rfl⟩
  have limits : frontier U ⊆ closure tail := by
    rw [ho.frontier_eq]
    intro x hx
    have both := closure_mono allU hx.1
    rw [closure_union, hc.closure_eq] at both
    exact both.resolve_left fun ⟨y, _, h⟩ => hx.2 (h ▸ (e.symm y).property)
  rcases tail_side with hu' | hv'
  · left
    have he : closure tail ⊆ vᶜ :=
      closure_minimal (hu'.trans (disjoint_left.mp huv)) hv.isClosed_compl
    exact fun x hx => (cover hx).resolve_right fun h => he (limits hx) (hbv h)
  · right
    have he : closure tail ⊆ uᶜ :=
      closure_minimal (hv'.trans (disjoint_left.mp huv.symm)) hu.isClosed_compl
    exact fun x hx => (cover hx).resolve_left fun h => he (limits hx) (hau h)

private theorem exterior_side {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {U a b : Set X} (ho : IsOpen U) (hn : U.Nonempty) (ha : IsClosed a) (hb : IsClosed b)
    (cover : Uᶜ ⊆ a ∪ b) (sep : Disjoint a b) (side : frontier U ⊆ a) : Uᶜ ⊆ a := by
  have bd (x : X) (hx : x ∈ closure U) (hnx : x ∉ U) : x ∈ a :=
    side (ho.frontier_eq.symm ▸ ⟨hx, hnx⟩)
  have hc : (univ : Set X) ⊆ (a ∪ closure U) ∪ (b ∩ Uᶜ) := by
    intro x _
    by_cases hx : x ∈ U
    · exact Or.inl (Or.inr (subset_closure hx))
    · exact (cover hx).elim (fun h => Or.inl (Or.inl h)) (fun h => Or.inr ⟨h, hx⟩)
  have hd : Disjoint (a ∪ closure U) (b ∩ Uᶜ) := by
    apply disjoint_left.mpr
    intro x hx hy
    exact disjoint_left.mp sep (hx.elim id (fun h => bd x h hy.2)) hy.1
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_univ).1
    isPreconnected_univ _ _ (ha.union isClosed_closure) (hb.inter ho.isClosed_compl) hc hd with h | h
  · exact fun x hx => (h (mem_univ x)).elim id (fun hc' => bd x hc' hx)
  · obtain ⟨x, hx⟩ := hn
    exact ((h (mem_univ x)).2 hx).elim

end PlanarExterior

open Set PlanarExterior

theorem OMA.solution : OMA.R_mo_235589_R1.H1 := by
  intro U ho hb ⟨e⟩
  obtain ⟨M, hM⟩ := hb.exists_norm_le
  obtain ⟨p, hp⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 2)) M
  refine ⟨⟨p, fun h => hp.not_ge (hM p h)⟩, ?_⟩
  apply (isPreconnected_iff_subset_of_fully_disjoint_closed ho.isClosed_compl).2
  intro a b ha hb' cover sep
  have boundary := frontier_preconnected ho hb e
  have outside : frontier U ⊆ Uᶜ := by rw [ho.frontier_eq]; exact fun _ h => h.2
  have hn : U.Nonempty := ⟨_, (e.symm 0).property⟩
  rcases (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_frontier).1
    boundary a b ha hb' (outside.trans cover) sep with h | h
  · exact Or.inl (exterior_side ho hn ha hb' cover sep h)
  · exact Or.inr (exterior_side ho hn hb' ha (union_comm a b ▸ cover) sep.symm h)
