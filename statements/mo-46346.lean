import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.LinearAlgebra.Basis.Defs

/-!
A multiplication-table test for semisimplicity. Apply it to the finite
dimensional commutative orbifold quantum product at the parameter of
interest, over the chosen coefficient field (over its algebraic closure
for split semisimplicity). Entries of the product are the structure
constants in any basis including the twisted sectors. The test requires
only the simultaneous zeros of n homogeneous quadrics. In particular no
exceptional collection, grading, or idempotents are required as input.
It concerns the ordinary commutative product, not an arbitrary superalgebra.
-/
namespace OMA.S_mo_46346

theorem main :
    ∀ (K A : Type) [Field K] [CommRing A] [Algebra K A] [Module.Finite K A]
      (n : Nat) (b : Module.Basis (Fin n) K A),
      IsSemisimpleRing A ↔
        ∀ x : Fin n → K,
          (∀ k, ∑ i, ∑ j, x i * x j * b.equivFun (b i * b j) k = 0) → x = 0 := by
  sorry

end OMA.S_mo_46346
