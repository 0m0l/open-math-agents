import Mathlib

/-!
# Is each good topological 3-orbifold homeomorphic to a CW-complex?

Source: https://mathoverflow.net/questions/420360
Credit: @qadmium
Question 2 of the update. Singular points have nontrivial effective isotropy (Thurston,
The Geometry and Topology of Three-Manifolds, §13.2, pp. 302–303). Use the subspace
topology in the orbit space. For proper discontinuity see Georgakopoulos and
Kontogeorgiou, arXiv:2208.09918, §2.1.
-/

namespace OMA.S_mo_420360

open Topology

def singularLocus (Γ M : Type) [Group Γ] [TopologicalSpace M] [MulAction Γ M] :
    Set (MulAction.orbitRel.Quotient Γ M) :=
  Quotient.mk (MulAction.orbitRel Γ M) ''
    {x : M | ∃ γ : Γ, γ • x = x ∧ ∀ U : Set M, IsOpen U → x ∈ U → ∃ y ∈ U, γ • y ≠ y}

theorem main :
    ∀ (Γ M : Type) [Group Γ] [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [ChartedSpace (Fin 3 → ℝ) M] [MulAction Γ M] [ContinuousConstSMul Γ M]
      [ProperlyDiscontinuousSMul Γ M],
      Nonempty (CWComplex (Set.univ : Set ↥(singularLocus Γ M))) := by
  sorry

end OMA.S_mo_420360
