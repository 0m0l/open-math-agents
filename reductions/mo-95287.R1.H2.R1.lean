import OMAReductions.R_mo_95287_R1

namespace OMA.R_mo_95287_R1_H2_R1

open OMA.S_mo_95287 (Ambient IsTetrahedron IsTetrahedronFace boundaryFaces)

/-- Small nonconvex unions (`T.ncard ≤ 2`). -/
def H1 : Prop :=
  ∀ S : Set (Set Ambient),
    S.Finite →
    (∀ D ∈ S, IsTetrahedron D) →
    S.Pairwise (fun A B => (A ∩ B).Nonempty →
      ∃ n : ℕ, IsTetrahedronFace n (A ∩ B) A ∧ IsTetrahedronFace n (A ∩ B) B) →
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (⋃₀ S : Set Ambient)) →
    ∀ T : Set (Set Ambient), T ⊆ S → T.ncard ≤ 2 →
      Nonempty ((⋃₀ (boundaryFaces T) : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1) →
      ¬ Convex ℝ (⋃₀ T) →
      Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1)

/-- Larger nonconvex unions (`3 ≤ T.ncard`). -/
def H2 : Prop :=
  ∀ S : Set (Set Ambient),
    S.Finite →
    (∀ D ∈ S, IsTetrahedron D) →
    S.Pairwise (fun A B => (A ∩ B).Nonempty →
      ∃ n : ℕ, IsTetrahedronFace n (A ∩ B) A ∧ IsTetrahedronFace n (A ∩ B) B) →
    Nonempty (ChartedSpace (EuclideanHalfSpace 3) (⋃₀ S : Set Ambient)) →
    ∀ T : Set (Set Ambient), T ⊆ S → 3 ≤ T.ncard →
      Nonempty ((⋃₀ (boundaryFaces T) : Set Ambient) ≃ₜ Metric.sphere (0 : Ambient) 1) →
      ¬ Convex ℝ (⋃₀ T) →
      Nonempty ((⋃₀ T : Set Ambient) ≃ₜ Metric.closedBall (0 : Ambient) 1)

theorem main : H1 → H2 → OMA.R_mo_95287_R1.H2 := by
  intro h1 h2 S hfin htet hfaces hman T hsub hsphere hnc
  by_cases hcard : T.ncard ≤ 2
  · exact h1 S hfin htet hfaces hman T hsub hcard hsphere hnc
  · exact h2 S hfin htet hfaces hman T hsub (by omega) hsphere hnc

end OMA.R_mo_95287_R1_H2_R1
