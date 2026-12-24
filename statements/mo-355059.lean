import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
Source: https://mathoverflow.net/questions/355059
Credit: @Kay0k1

One candidate invariant of a Hopf star algebra is the second homotopy
group of its star-character space at the counit, with pointwise topology.
For representative functions on a compact group this is motivated by
evaluation at group elements. For the dual quantum group of any discrete
group G, the Hopf algebra is the complex group algebra. Its star characters
are exactly circle-valued multiplicative functions on G; the counit is
constant one. We work directly in these generator coordinates.

Every based continuous family on a simply connected locally path connected
space (in particular a two-sphere) contracts through such characters,
fixing the base point. The homotopy even extends to real time. This
answers the vanishing question for the character-space interpretation
on cocommutative examples, not for an intrinsic quantum homotopy theory.
-/

namespace OMA.S_mo_355059

theorem main :
    ∀ (G X : Type) [Group G] [TopologicalSpace X] [SimplyConnectedSpace X]
      [LocallyPathConnectedSpace X] (o : X) (f : X → G → Circle),
      (∀ g, Continuous (fun x => f x g)) → (∀ g, f o g = 1) →
      (∀ x g h, f x (g*h) = f x g * f x h) →
      ∃ H : ℝ → X → G → Circle,
        (∀ g, Continuous (fun p : ℝ × X => H p.1 p.2 g)) ∧
        (∀ x g, H 0 x g = f x g) ∧ (∀ x g, H 1 x g = 1) ∧
        (∀ t g, H t o g = 1) ∧
        ∀ t x g h, H t x (g*h) = H t x g * H t x h := by
  sorry

end OMA.S_mo_355059
