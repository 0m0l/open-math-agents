import OMAStatements.S_mo_103053
import Mathlib

/-!
Compactness gives a finite D/2-net of K inside K; add the net points that are not stations.
Every point of K is then within D/2 of a site, so its nearest site is within D/2, and each
Voronoi cell has diameter at most D by the triangle inequality.
-/

theorem OMA.solution : type_of% @OMA.S_mo_103053.main := by
  classical
  intro X _ K hK stations hst D hD
  obtain ⟨t, htK, htf, hcov⟩ := hK.finite_cover_balls (half_pos hD)
  refine ⟨htf.toFinset \ stations, ?_, ?_, ?_⟩
  · intro x hx
    have hx' := Finset.mem_sdiff.mp (Finset.mem_coe.mp hx)
    exact htK (htf.mem_toFinset.mp hx'.1)
  · rw [Set.disjoint_left]
    intro x hx hx2
    exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp hx2)).2 (Finset.mem_coe.mp hx)
  · intro sites cell
    have hF : ∀ c ∈ t, c ∈ sites := by
      intro c hc
      by_cases hcs : c ∈ stations
      · exact Or.inl (Finset.mem_coe.mpr hcs)
      · exact Or.inr (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨htf.mem_toFinset.mpr hc, hcs⟩))
    have hG : ∀ x ∈ K, ∃ c ∈ sites, dist x c < D / 2 := by
      intro x hx
      obtain ⟨c, hc, hxc⟩ := Set.mem_iUnion₂.mp (hcov hx)
      exact ⟨c, hF c hc, Metric.mem_ball.mp hxc⟩
    have hb : ∀ s ∈ sites, ∀ x ∈ cell s, dist x s ≤ D / 2 := by
      intro s _ x hx
      obtain ⟨c, hc, hxc⟩ := hG x hx.1
      exact le_trans (hx.2 c hc) hxc.le
    refine ⟨?_, hb, ?_⟩
    · intro x hx
      obtain ⟨c, hc, _⟩ := hG x hx
      have hmem : ∀ u, u ∈ stations ∪ (htf.toFinset \ stations) ↔ u ∈ sites := by
        intro u
        rw [Finset.mem_union]
        exact Iff.rfl
      have hne : (stations ∪ (htf.toFinset \ stations)).Nonempty := ⟨c, (hmem c).mpr hc⟩
      obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ (fun s => dist x s) hne
      exact ⟨s, (hmem s).mp hs, hx, fun u hu => hmin u ((hmem u).mpr hu)⟩
    · intro s hs x hx y hy
      have h1 := hb s hs x hx
      have h2 := hb s hs y hy
      have h3 := dist_triangle x s y
      rw [dist_comm s y] at h3
      linarith
