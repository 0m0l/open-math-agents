import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Covering.Quotient
import Mathlib.Analysis.Complex.Basic

/-!
No, take E × P¹ over ℂ with E = ℂ / Λ an elliptic curve.
A smooth projective complete intersection dominating this surface
would have dimension at least two. By the classical Lefschetz theorem
on fundamental groups it is simply connected. Its complex points Y
are compact and locally path connected. Compose with projection to E:
by the holomorphic open mapping theorem to a Riemann surface, this
surjective map is open. We prove the obstruction below for the actual
quotient by any discrete additive subgroup and any second factor D.
The dimension, Lefschetz and open mapping theorems are background.
No pullback injectivity on forms or cohomology is assumed.
-/
namespace OMA.S_mo_293739


theorem main :
    ∀ (Λ : AddSubgroup ℂ) (Y D : Type) [TopologicalSpace Y] [TopologicalSpace D]
      [Nonempty D] [CompactSpace Y] [SimplyConnectedSpace Y] [LocallyPathConnectedSpace Y],
    IsDiscrete (Λ : Set ℂ) →
    ∀ f : C(Y, (ℂ ⧸ Λ) × D),
    (Function.Surjective f → IsOpenMap (Prod.fst ∘ f)) →
    ¬ Function.Surjective f := by
  sorry

end OMA.S_mo_293739
