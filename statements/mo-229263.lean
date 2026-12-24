import Mathlib

/-!
# Essential self-adjointness of the Dirichlet-to-Neumann map

Source: https://mathoverflow.net/questions/229263 (Olorin)
Credit: @samuelkahessay

The question starts with Taylor's result and asks for the implication from
symmetric ellipticity of order one. We use the parametrix formulation on
the closed boundary Γ, with H = L²(Γ) and N initially on C∞(Γ). For an
order −1 parametrix Q, both Q and its adjoint preserve smooth functions
and are bounded on L². The errors in NQ and QN are smoothing, as are
their adjoints. We retain just the mapping properties needed below.
See https://math.mit.edu/~dyatlov/files/2010/psdoer.pdf for the calculus.

Essential self-adjointness means that the graph closure equals the graph
of the Hilbert space adjoint, with no choice of boundary extension.
-/

namespace OMA.S_mo_229263

theorem main : ∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (N : H →ₗ.[ℂ] H), Dense (N.domain : Set H) → N.IsFormalAdjoint N →
    (∃ Q R S : H →L[ℂ] H,
      (∀ u : N.domain, (Q u, (u : H) - R u) ∈ N.graph) ∧
      (∀ u : N.domain, Q (N u) = (u : H) - S u) ∧
      (∀ u : N.domain, ContinuousLinearMap.adjoint Q u ∈ N.domain) ∧
      (∀ x : H, ContinuousLinearMap.adjoint R x ∈ N.domain)) →
    N.graph.topologicalClosure = N.adjoint.graph := by
  sorry

end OMA.S_mo_229263
