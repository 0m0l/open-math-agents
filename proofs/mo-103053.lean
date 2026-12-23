import OMAStatements.S_mo_103053
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_103053.main := by
  intro X _ K hK stations hst D hD
  classical
  obtain ⟨t, htK, htf, hcov⟩ := finite_cover_balls_of_compact hK (half_pos hD)
  refine ⟨htf.toFinset \ stations, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Finset.coe_sdiff, Set.Finite.coe_toFinset, Set.mem_diff] at hx
    exact htK hx.1
  · rw [Finset.disjoint_coe]; exact Finset.disjoint_sdiff
  · intro sites cell
    have hsites : sites = (stations : Set X) ∪ t := by
      simp only [sites, Finset.coe_sdiff, Set.Finite.coe_toFinset, Set.union_diff_self]
    have hclose : ∀ x ∈ K, ∀ s ∈ sites, x ∈ cell s → dist x s ≤ D / 2 := by
      intro x hx s _ hxs
      obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (hcov hx)
      have hy' : y ∈ sites := by rw [hsites]; exact Or.inr hy
      have := hxs.2 y hy'
      rw [Metric.mem_ball] at hxy
      linarith
    refine ⟨fun x hx => ?_, fun s hs x hx => hclose x hx.1 s hs hx, fun s hs x hx y hy => ?_⟩
    · let F : Finset X := stations ∪ htf.toFinset
      obtain ⟨y, hy, _⟩ := Set.mem_iUnion₂.mp (hcov hx)
      have hne : F.Nonempty := ⟨y, by simp [F, hy]⟩
      obtain ⟨s, hsF, hsmin⟩ := F.exists_min_image (dist x) hne
      have hFs : ∀ z, z ∈ F ↔ z ∈ sites := by
        intro z; rw [hsites]; simp [F]
      refine ⟨s, (hFs s).mp hsF, hx, fun z hz => hsmin z ((hFs z).mpr hz)⟩
    · have h1 := hclose x hx.1 s hs hx
      have h2 := hclose y hy.1 s hs hy
      calc dist x y ≤ dist x s + dist y s := dist_triangle_right _ _ _
        _ ≤ D := by linarith
