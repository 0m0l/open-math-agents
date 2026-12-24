import Mathlib.Topology.Homotopy.Equiv

/-!
Source: https://mathoverflow.net/questions/422058
Credit: @Kay0k1

Nonprojective source case: any locally compact space with a contraction
through allowed source maps. In particular on complex affine space take
H(t,x) = t x. Algebraic maps to any nonempty complex variety contain
constants and remain algebraic after precomposition by every such dilation.

We prove in the compact-open subspace topology that evaluation at the
contraction point is a homotopy equivalence with inverse the constant
maps. Thus for affine space as source one gets the homotopy type of
the target itself, in particular a CW type for projective space.
The algebraic input is expressed by the two closure properties; neither
triangulation of the target nor arbitrary smooth affine sources are treated.
-/

namespace OMA.S_mo_422058

open ContinuousMap

theorem main :
    ∀ (X Y : Type) [TopologicalSpace X] [LocallyCompactSpace X] [TopologicalSpace Y]
      (a : X) (H : (ContinuousMap.const X a).Homotopy (ContinuousMap.id X))
      (A : Set C(X,Y)), (∀ y, ContinuousMap.const X y ∈ A) →
      (∀ f ∈ A, ∀ t : unitInterval, f.comp (H.curry t) ∈ A) →
      ∃ e : ContinuousMap.HomotopyEquiv A Y,
        (∀ f, e f = f.val a) ∧ (∀ y, (e.invFun y).val = ContinuousMap.const X y) := by
  sorry

end OMA.S_mo_422058
