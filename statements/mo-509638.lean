import Mathlib

/-!
# Ambient isotopy to finite intersection of nonseparating curves

MathOverflow question 509638 by Lucien Jaccon
https://mathoverflow.net/questions/509638

A surface is a connected, second-countable Hausdorff space charted on the
closed Euclidean half-plane. The model accommodates surfaces with or without
boundary. The simple closed curves are parametrized by the unit additive
circle. We use curves in the manifold interior, since an ambient isotopy
preserves each boundary component. Being nonseparating means that the
complement of the image is connected.

The author clarified the ambient isotopy requirement in the parallel post
at https://math.stackexchange.com/questions/5153497. We use a time-preserving
homeomorphism of the product of the closed unit interval and the surface. It
starts at the identity, and its time-one map moves the second curve while
the first curve serves as the fixed comparison. The conclusion counts
distinct points in the intersection of the images.
-/

namespace OMA.S_mo_509638

open Set Topology
open scoped Manifold unitInterval

universe u

theorem main :
    ∀ (F : Type u) [TopologicalSpace F] [T2Space F] [SecondCountableTopology F]
      [ConnectedSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
      (α β : C(UnitAddCircle, F)),
      IsEmbedding α → IsEmbedding β →
      range α ⊆ (𝓡∂ 2).interior F → range β ⊆ (𝓡∂ 2).interior F →
      IsConnected (range α)ᶜ → IsConnected (range β)ᶜ →
      (range α ∩ range β).Infinite →
      ∃ h : (I × F) ≃ₜ (I × F),
        (∀ (t : I) (x : F), (h (t, x)).1 = t) ∧
        (∀ x : F, h (0, x) = (0, x)) ∧
        (range α ∩ range (fun z : UnitAddCircle => (h (1, β z)).2)).Finite := by
  sorry

end OMA.S_mo_509638
