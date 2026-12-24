import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Norm-continuous unitary representations and Lie quotients

MathOverflow question by Sergei Akbarov. <https://mathoverflow.net/questions/449751>

A representation is a group homomorphism to the unitary subgroup of the bounded
complex-linear endomorphisms of a complex Hilbert space. This subgroup has the
subspace topology from the operator norm. We use the formulation about the quotient
by the kernel, with the quotient topology. The conclusion supplies a Hausdorff
smooth Lie group structure modeled on a finite-dimensional real Euclidean space.
The locally Euclidean formulation allows arbitrarily many connected components.
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_449751

abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

theorem main :
    ∀ (G H : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [T2Space G] [LocallyCompactSpace G]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
      ∀ φ : G →* unitary (H →L[ℂ] H), Continuous φ →
        let Q := G ⧸ φ.ker
        T2Space Q ∧
          ∃ (d : ℕ) (atlas : ChartedSpace (Model d) Q),
            letI := atlas
            LieGroup (𝓘(ℝ, Model d)) ((⊤ : ℕ∞) : ℕ∞ω) Q := by
  sorry

end OMA.S_mo_449751
