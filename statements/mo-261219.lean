import Mathlib.Algebra.Algebra.Prod
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UnitInterval

/-!
# Homotopy equivalence of Kasparov's KK-Theory

Source: https://mathoverflow.net/questions/261219
Credit: @yhay81

Transitivity of the homotopy relation on Kasparov cycles (Blackadar 17.2.2)
relies on concatenating two homotopies over `[0, 1]`. Concretely, for any
topological `R`-algebra `B`, the fiber product
`C([0, 1], B) ×_{ev₁ = ev₀} C([0, 1], B)` of pairs of continuous paths whose
endpoints match (`f 1 = g 0`) is isomorphic as an `R`-algebra to
`C([0, 1], B)` via an isomorphism preserving the initial and terminal
evaluations `ev₀` and `ev₁`.
-/

namespace OMA.S_mo_261219

/-- The fiber-product subalgebra of `C([0, 1], B) × C([0, 1], B)` consisting
of pairs `(f, g)` with matching endpoints `f 1 = g 0`. -/
def fiberProd (R B : Type) [CommSemiring R] [Semiring B] [Algebra R B]
    [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousConstSMul R B] :
    Subalgebra R (C(unitInterval, B) × C(unitInterval, B)) where
  carrier := {p | p.1 1 = p.2 0}
  mul_mem' {a b} ha hb := by
    change a.1 1 * b.1 1 = a.2 0 * b.2 0
    rw [ha, hb]
  one_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 1 + b.1 1 = a.2 0 + b.2 0
    rw [ha, hb]
  zero_mem' := rfl
  algebraMap_mem' r := rfl

theorem main :
    ∀ (R B : Type) [CommSemiring R] [Semiring B] [Algebra R B]
      [TopologicalSpace B] [IsTopologicalSemiring B] [ContinuousConstSMul R B],
      ∃ (e : (fiberProd R B) ≃ₐ[R] C(unitInterval, B)),
        (∀ x : fiberProd R B, e x 0 = x.1.1 0) ∧
        (∀ x : fiberProd R B, e x 1 = x.1.2 1) := by
  sorry

end OMA.S_mo_261219
