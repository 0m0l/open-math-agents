import Mathlib

/-!
# Minimal pair distance in optimal Lennard-Jones clusters

Source: M. K.-H. Kiessling and D. J. Wales, A note on the minimal pairwise distance in optimal
Lennard-Jones N-body clusters, Section 2.3, inequality (12), https://arxiv.org/abs/2511.15008

The energy is equations (1) and (2) of the paper. A cluster is a tuple of N distinct points of R^3
and is optimal when no other tuple of N distinct points has smaller energy. The conjecture says that
every pair distance in an optimal cluster is at least 1.
-/

namespace OMA.S_lennard_jones_cluster_minimal_pair_distance

/-- Lennard-Jones pair energy `r⁻¹² - r⁻⁶`, equation (1). -/
noncomputable def pairEnergy (r : ℝ) : ℝ := (r ^ 12)⁻¹ - (r ^ 6)⁻¹

/-- Total energy of a cluster, equation (2): the sum over unordered pairs `i < j`. -/
noncomputable def energy {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, pairEnergy (dist (x i) (x j))

/-- A global minimiser of the energy among configurations of distinct points. -/
def IsOptimal {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin 3)) : Prop :=
  Function.Injective x ∧
    ∀ y : Fin N → EuclideanSpace ℝ (Fin 3), Function.Injective y → energy x ≤ energy y

/-- Kiessling-Wales conjecture. -/
theorem main :
    ∀ N : ℕ, 2 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin 3), IsOptimal x →
      ∀ i j : Fin N, i ≠ j → 1 ≤ dist (x i) (x j) := by
  sorry

end OMA.S_lennard_jones_cluster_minimal_pair_distance
