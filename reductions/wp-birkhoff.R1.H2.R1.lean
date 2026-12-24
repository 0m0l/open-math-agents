import OMAReductions.R_wp_birkhoff_R1

/-! Propagation of local elliptic descriptions around a connected billiard boundary. -/

open Set Metric OMA.S_wp_birkhoff Filter Topology

namespace OMA.R_wp_birkhoff_R1_H2_R1

/-- Local rigidity at each boundary point, allowing different affine maps. -/
def H1 : Prop :=
  ∀ (Ω : Set (EuclideanSpace ℝ (Fin 2))) (γ : ℝ → EuclideanSpace ℝ (Fin 2)),
    IsCompact Ω → StrictConvex ℝ Ω → (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior Ω →
    ‖γ 0‖ = 1 → SmoothBoundary γ (frontier Ω) →
    (∃ δ > 0, ∀ x ∈ interior Ω, infDist x (frontier Ω) < δ →
      ∃ D, IsCaustic Ω γ D ∧ x ∈ frontier D) →
    ∀ x ∈ frontier Ω, ∃ A : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ A '' closedBall 0 1

/-- Uniqueness of a filled ellipse from its germ at a boundary point. -/
def H2 : Prop :=
  ∀ (A B : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)), x ∈ frontier (A '' closedBall 0 1) →
    (∀ᶠ y in 𝓝 x, y ∈ A '' closedBall 0 1 ↔ y ∈ B '' closedBall 0 1) →
    A '' closedBall 0 1 = B '' closedBall 0 1

private theorem propagate {X : Type} [TopologicalSpace X] {s t : Set X}
    (hs : IsPreconnected s) (ht : IsClosed t) (hne : (s ∩ t).Nonempty)
    (h : ∀ x ∈ s ∩ t, ∀ᶠ y in 𝓝 x, y ∈ s → y ∈ t) : s ⊆ t := by
  let U := interior {y | y ∈ s → y ∈ t}
  have sub : s ∩ t ⊆ U := fun x hx => mem_interior_iff_mem_nhds.mpr (h x hx)
  obtain ⟨x, hx⟩ := hne
  intro y hy
  by_contra hyt
  have cover : s ⊆ U ∪ tᶜ := by
    intro z hz
    by_cases hzt : z ∈ t
    · exact Or.inl (sub ⟨hz, hzt⟩)
    · exact Or.inr hzt
  obtain ⟨z, hz, hu, hn⟩ := hs U tᶜ isOpen_interior ht.isOpen_compl cover
    ⟨x, hx.1, sub hx⟩ ⟨y, hy, hyt⟩
  exact hn ((show z ∈ s → z ∈ t from interior_subset hu) hz)

theorem main : H1 → H2 → OMA.R_wp_birkhoff_R1.H2 := by
  intro patches unique Ω γ hc hs ho hn hγ hi
  have loc := patches Ω γ hc hs ho hn hγ hi
  have fr (t : ℝ) : γ t ∈ frontier Ω := hγ.2.2.2.2 ▸ mem_range_self t
  obtain ⟨A, ha⟩ := loc (γ 0) (fr 0)
  refine ⟨A, ?_⟩
  let E := A '' closedBall 0 1
  have ce : IsClosed E :=
    ((isCompact_closedBall _ _).image A.continuous_of_finiteDimensional).isClosed
  have pe : IsPreconnected E :=
    ((convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).affine_image A.toAffineMap).isPreconnected
  let U := {t : ℝ | ∀ᶠ y in 𝓝 (γ t), y ∈ Ω ↔ y ∈ E}
  have cγ := hγ.1.continuous
  have op : IsOpen U := by
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    exact (cγ.continuousAt (x := t)).eventually (Eventually.eventually_nhds ht)
  have cl : IsClosed U := by
    apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro t ht
    obtain ⟨B, hb⟩ := loc (γ t) (fr t)
    filter_upwards [(cγ.continuousAt (x := t)).eventually hb.eventually_nhds] with r hr
    intro hu
    change ∀ᶠ y in 𝓝 (γ r), y ∈ Ω ↔ y ∈ E at hu
    have hfr := fr r
    rw [hc.isClosed.frontier_eq] at hfr
    have he : γ r ∈ frontier E := by
      rw [ce.frontier_eq]
      refine ⟨hu.self_of_nhds.mp hfr.1, fun hint => hfr.2 ?_⟩
      apply mem_interior_iff_mem_nhds.mpr
      filter_upwards [hu, mem_interior_iff_mem_nhds.mp hint] with y hy hye
      exact hy.mpr hye
    have eq : E = B '' closedBall 0 1 :=
      unique A B (γ r) he ((hu.and hr).mono fun _ h => h.1.symm.trans h.2)
    apply ht
    change ∀ᶠ y in 𝓝 (γ t), y ∈ Ω ↔ y ∈ E
    rwa [eq]
  have allU := (isClopen_iff.mp (show IsClopen U from ⟨cl, op⟩)).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨0, ha⟩)
  have near (x) (hx : x ∈ frontier Ω) : ∀ᶠ y in 𝓝 x, y ∈ Ω ↔ y ∈ E := by
    rw [← hγ.2.2.2.2] at hx
    obtain ⟨t, rfl⟩ := hx
    exact show t ∈ U by rw [allU]; trivial
  have x0 := fr 0
  rw [hc.isClosed.frontier_eq] at x0
  have common : (Ω ∩ E).Nonempty := ⟨γ 0, x0.1, ha.self_of_nhds.mp x0.1⟩
  apply Set.Subset.antisymm
  · have boundary : Ω.extremePoints ℝ ⊆ frontier Ω := by
      intro x hx
      rw [hc.isClosed.frontier_eq]
      refine ⟨hx.1, fun hint => ?_⟩
      have mem : Ω ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hint
      have refl : Tendsto (fun y => x + x - y) (𝓝 x) (𝓝 x) := by
        have h : Tendsto (fun y => x + x - y) (𝓝 x) (𝓝 (x + x - x)) :=
          (continuous_const.sub continuous_id :
            Continuous (fun y => x + x - y)).continuousAt.tendsto
        rw [add_sub_cancel_right] at h
        exact h
      have both : ∀ᶠ y in 𝓝[≠] x, y ≠ x ∧ y ∈ Ω ∧ x + x - y ∈ Ω := by
        exact inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
          (inter_mem mem (refl mem)))
      obtain ⟨y, hy, h₁, h₂⟩ := both.exists
      apply hy
      apply hx.2 h₁ h₂
      have mid : midpoint ℝ y (x + x - y) = x := by
        rw [midpoint_eq_smul_add, show y + (x + x - y) = x + x by abel,
          ← midpoint_eq_smul_add, midpoint_self]
      simpa only [mid] using midpoint_mem_openSegment (𝕜 := ℝ) y (x + x - y)
    apply (closure_convexHull_extremePoints hc hs.convex).ge.trans
    apply closure_minimal _ ce
    apply convexHull_min _ (show Convex ℝ E from
      (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1).affine_image A.toAffineMap)
    apply boundary.trans
    intro x hx
    apply (near x hx).self_of_nhds.mp
    rw [hc.isClosed.frontier_eq] at hx
    exact hx.1
  · rw [Set.inter_comm] at common
    apply propagate pe hc.isClosed common
    intro x hx
    by_cases h : x ∈ interior Ω
    · filter_upwards [mem_interior_iff_mem_nhds.mp h] with y hy using fun _ => hy
    exact (near x (by rw [hc.isClosed.frontier_eq]; exact ⟨hx.2, h⟩)).mono fun _ e => e.mpr

end OMA.R_wp_birkhoff_R1_H2_R1
