import Mathlib

/-!
# Separable C*-algebras embed in B(H) for a separable Hilbert space H
Source: https://mathoverflow.net/questions/102903
The asker wants to know under which assumption an abstract C*-algebra embeds in B(H) for a separable
Hilbert space H. The claim below is the classical sufficient condition: every separable C*-algebra
(possibly non-unital) admits an isometric star-homomorphism into the bounded operators on a separable
complex Hilbert space (a countable direct-sum / convex-combination GNS representation).
This is a known result (Gelfand-Naimark-Segal); it is formalised here from scratch.
-/

namespace OMA.S_mo_102903

theorem main : ∀ (A : Type) [NonUnitalCStarAlgebra A] [TopologicalSpace.SeparableSpace A],
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (π : A →⋆ₙₐ[ℂ] (H →L[ℂ] H)), Isometry π := by
  sorry

end OMA.S_mo_102903
