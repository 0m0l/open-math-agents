import OMAStatements.S_mo_95287

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_95287_R1

open OMA.S_mo_95287 (Ambient IsTetrahedron IsTetrahedronFace boundaryFaces)

/-- The convex case needs only a nonempty finite collection of tetrahedra, with
no face-to-face, manifold, or boundary hypothesis. -/
def H1 : Prop :=
  ∀ T : Set (Set Ambient),
    T.Finite → T.Nonempty → (∀ D ∈ T, IsTetrahedron D) →
    Convex ℝ (⋃₀ T) →
    Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1)

/-- The remaining case is a nonconvex union under the original geometric and
spherical-boundary hypotheses. -/
def H2 : Prop :=
  ∀ S : Set (Set Ambient),
    S.Finite →
    (∀ D ∈ S, IsTetrahedron D) →
    S.Pairwise (fun A B => (A ∩ B).Nonempty →
      ∃ n : ℕ, IsTetrahedronFace n (A ∩ B) A ∧ IsTetrahedronFace n (A ∩ B) B) →
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (⋃₀ S : Set Ambient)) →
    ∀ T : Set (Set Ambient), T ⊆ S →
      Nonempty ((⋃₀ (boundaryFaces T) : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1) →
      ¬ Convex ℝ (⋃₀ T) →
      Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1)

private theorem tetrahedron_interior_nonempty {D : Set Ambient} (hD : IsTetrahedron D) :
    (interior D).Nonempty := by
  rcases hD with ⟨σ, rfl⟩
  rw [← σ.convexHull_eq_closedInterior, interior_convexHull_nonempty_iff_affineSpan_eq_top]
  apply σ.independent.affineSpan_eq_top_iff_card_eq_finrank_add_one.mpr
  rw [finrank_euclideanSpace_fin, Fintype.card_fin]

/-- A finite union is compact, and any member supplies a full-dimensional
simplex. An ambient homeomorphism taking its closure to the unit ball then
restricts to the desired homeomorphism on the union itself. -/
theorem convex_case : H1 := by
  intro T hfin hne htet hconv
  have hcompact : IsCompact (⋃₀ T) := hfin.isCompact_sUnion (by
    intro D hD
    rcases htet D hD with ⟨σ, rfl⟩
    exact σ.isCompact_closedInterior)
  obtain ⟨D, hD⟩ := hne
  have hint : (interior (⋃₀ T)).Nonempty :=
    (tetrahedron_interior_nonempty (htet D hD)).mono
      (interior_mono (Set.subset_sUnion_of_mem hD))
  obtain ⟨e, _, he, _⟩ :=
    exists_homeomorph_image_interior_closure_frontier_eq_unitBall hconv hint hcompact.isBounded
  rw [hcompact.isClosed.closure_eq] at he
  exact ⟨(e.image _).trans (Homeomorph.setCongr he)⟩

private theorem nonempty_of_spherical_boundary {T : Set (Set Ambient)}
    (h : Nonempty ((⋃₀ (boundaryFaces T) : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1)) :
    T.Nonempty := by
  obtain ⟨e⟩ := h
  obtain ⟨x, hx⟩ := (NormedSpace.sphere_nonempty (x := (0 : Ambient)) (r := 1)).2 zero_le_one
  obtain ⟨F, hF, _⟩ := Set.mem_sUnion.mp (e.symm ⟨x, hx⟩).property
  change ∃! D : Set Ambient, D ∈ T ∧ IsTetrahedronFace 2 F D at hF
  obtain ⟨D, hD, _⟩ := hF
  exact ⟨D, hD.1⟩

/-- A convex union uses the compact convex case; only the nonconvex branch
needs the remaining hypothesis. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_95287.main := by
  intro h1 h2 S hfin htet hfaces hman T hsub hsphere
  by_cases hc : Convex ℝ (⋃₀ T)
  · exact h1 T (hfin.subset hsub) (nonempty_of_spherical_boundary hsphere)
      (fun D hD => htet D (hsub hD)) hc
  · exact h2 S hfin htet hfaces hman T hsub hsphere hc

end OMA.R_mo_95287_R1
