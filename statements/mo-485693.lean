import Mathlib

/-!
Source: https://mathoverflow.net/questions/485693
Credit: @Kay0k1

Topological graph-closure step in controlled Chow modifications. For any dense open U and continuous map to a Hausdorff target, the graph closure projects densely and acquires no new points above U. This preserves any prescribed point of U; constructing a quasi-projective scheme model is not addressed.
-/

namespace OMA.S_mo_485693

theorem main :
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]
    (U : Set X), IsOpen U → Dense U → ∀ f : X → Y, ContinuousOn f U →
    let G := closure {p : X × Y | p.1 ∈ U ∧ p.2 = f p.1}
    Dense (Prod.fst '' G) ∧ ∀ x ∈ U, ∀ y, (x,y) ∈ G ↔ y = f x := by
  sorry

end OMA.S_mo_485693
