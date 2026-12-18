import Mathlib

/-!
# Connectivity of invertibles over the two-sphere

Source: https://mathoverflow.net/questions/222417 (Ali Taghavi, 2015-11-02; CC BY-SA).
Credit: @Toolbloxindex

For every complex C*-algebra with a group of invertible elements, the group of invertible
elements of $C(S^{2}) \otimes A$ is connected if and only if the group of invertible elements
of $A$ is connected. The question asks: Is it true to say that $A$ satisfy the above property if and only if the group of invertible elements of $A$ is connected?

Conventions: `CStarAlgebra` supplies the complex unital C*-algebra structure, as required by
the group of invertible elements of $A$. The sphere is the radius-one metric sphere centered
at zero in three-dimensional real Euclidean space, with the subspace topology. $C(S^{2})$
means complex-valued continuous functions. The completed C*-tensor product uses the unique
C*-tensor norm for this pair, since $C(S^{2})$ is nuclear, and is modeled by the canonical
continuous-function algebra `ContinuousMap` into $A$. Its compact-open topology agrees with
the uniform norm topology on this compact domain. In each algebra `IsConnected` is applied
to the subset of elements satisfying `IsUnit`, with the inherited norm topology.

Not stated here: the broader request to classify the algebras with the spherical connectivity
property, the finite-dimensional observation, and the comments about unitaries, K-theory,
path-connectedness, homotopy groups and stabilization.
-/

namespace OMA.S_mo_222417

theorem main :
    ∀ (A : Type*) [CStarAlgebra A],
      (IsConnected { f : ContinuousMap
          ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) A | IsUnit f } ↔
        IsConnected { a : A | IsUnit a }) := by
  sorry

end OMA.S_mo_222417
