import OMAReductions.R_PoincareConjecture_poincare_conjecture_R3
import Mathlib

/-!
# Reduction of `PoincareConjecture.poincare_conjecture.R3.H2` via Compact-Manifold Second-Countability and Smoothability

Proves unconditionally that every compact topological 3-manifold is second-countable via a finite
chart subcover pulling back a countable basis of `ℝ^3`, and transports Hausdorffness, compactness,
second-countability, and simple-connectedness across homeomorphisms to decompose the topological
3D Poincaré theorem into Moise-Munkres smoothability (`H1`) and Perelman's smooth 3D Poincaré
theorem (`H2`).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_R3_H2_R1

open PoincareConjecture Set Topology
open scoped Manifold ContDiff EuclideanGeometry

/-- Every compact topological 3-manifold admits a countable topological basis, obtained by
pulling back a countable basis of `ℝ^3` along a finite covering by coordinate charts. -/
private theorem secondCountable_of_compact_charted (M : Type) [TopologicalSpace M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] :
    SecondCountableTopology M := by
  let E := EuclideanSpace ℝ (Fin 3)
  let c : M → OpenPartialHomeomorph M E := fun x => chartAt E x
  obtain ⟨B, hBc, _, hBb⟩ := TopologicalSpace.exists_countable_basis E
  have hcov_all : (Set.univ : Set M) ⊆ ⋃ x : M, (c x).source := by
    intro x _
    exact Set.mem_iUnion.mpr ⟨x, mem_chart_source E x⟩
  obtain ⟨s, hcov⟩ := isCompact_univ.elim_finite_subcover (fun x : M => (c x).source)
    (fun x => (c x).open_source) hcov_all
  let C : Set (Set M) := ⋃ x ∈ (s : Set M), (fun U => (c x).source ∩ (c x) ⁻¹' U) '' B
  have hCc : C.Countable := s.countable_toSet.biUnion fun x _ => hBc.image _
  have hCopen : ∀ V ∈ C, IsOpen V := by
    intro V hV
    rcases Set.mem_iUnion₂.mp hV with ⟨x, _, U, hU, rfl⟩
    exact (c x).continuousOn_toFun.isOpen_inter_preimage (c x).open_source (hBb.isOpen hU)
  have hCnhds : ∀ (y : M) (W : Set M), y ∈ W → IsOpen W → ∃ V ∈ C, y ∈ V ∧ V ⊆ W := by
    intro y W hyW hW
    rcases Set.mem_iUnion₂.mp (hcov (Set.mem_univ y)) with ⟨x, hx, hy⟩
    let T : Set E := (c x).target ∩ (c x).symm ⁻¹' W
    have hTopen : IsOpen T :=
      (c x).continuousOn_invFun.isOpen_inter_preimage (c x).open_target hW
    have hcy : c x y ∈ T := ⟨(c x).map_source hy, by simpa [(c x).left_inv hy] using hyW⟩
    obtain ⟨U, hUB, hcU, hUT⟩ := hBb.isOpen_iff.mp hTopen (c x y) hcy
    refine ⟨(c x).source ∩ (c x) ⁻¹' U, Set.mem_iUnion₂.mpr ⟨x, hx, U, hUB, rfl⟩,
      ⟨hy, hcU⟩, fun z hz => ?_⟩
    have hzT : c x z ∈ T := hUT hz.2
    have hzw : (c x).symm (c x z) ∈ W := hzT.2
    rwa [(c x).left_inv hz.1] at hzw
  have hCbasis : TopologicalSpace.IsTopologicalBasis C :=
    TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds hCopen hCnhds
  exact ⟨⟨C, hCc, hCbasis.eq_generateFrom⟩⟩

/-- Moise-Munkres smoothability for compact simply connected topological 3-manifolds:
every compact Hausdorff second-countable simply connected topological 3-manifold is
homeomorphic to a smooth (`C^∞`) 3-manifold. -/
def H1 : Prop :=
  ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [SecondCountableTopology M] [SimplyConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M],
    ∃ (N : Type) (_ : TopologicalSpace N) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N)
      (_ : IsManifold (𝓡 3) ∞ N), Nonempty (M ≃ₜ N)

/-- Smooth compact simply connected 3D Poincaré theorem (Perelman): every compact Hausdorff
second-countable simply connected smooth 3-manifold is homeomorphic to `𝕊³`. -/
def H2 : Prop :=
  ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N]
    [SecondCountableTopology N] [SimplyConnectedSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N],
    Nonempty (N ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

theorem main : H1 → H2 → OMA.R_PoincareConjecture_poincare_conjecture_R3.H2 := by
  intro hsmooth hperelman M _ _ _ _ _
  have : SecondCountableTopology M := secondCountable_of_compact_charted M
  obtain ⟨N, tN, cN, sN, ⟨e⟩⟩ := hsmooth M
  let _ : TopologicalSpace N := tN
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) N := cN
  have : IsManifold (𝓡 3) ∞ N := sN
  have : T2Space N := e.symm.isEmbedding.t2Space
  have : CompactSpace N := e.compactSpace
  have : SecondCountableTopology N := e.symm.isInducing.secondCountableTopology
  have : SimplyConnectedSpace N := e.symm.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨hNS⟩ := hperelman N
  exact ⟨e.trans hNS⟩

end OMA.R_PoincareConjecture_poincare_conjecture_R3_H2_R1
