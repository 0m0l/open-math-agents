import Mathlib

/-!
# Do algebraic completion/topological completion of fields always terminate? If so, are they unique?

Source: https://mathoverflow.net/questions/383464
Credit: @marcusbuffett
-/

namespace OMA.S_mo_383464

open scoped BigOperators

open UniformSpace

/-- Compare the two orders of closure for a normed field and compatible extensions of its norm.
Here L is a completion of the dense subfield K, A is an algebraic closure of K,
and B is an algebraic closure of L. -/
theorem main :
    (∀ {K L B : Type*} [Field K] [NormedField L] [NormedField B] [CompleteSpace L]
      [Algebra K L] [Algebra K B] [Algebra L B] [IsScalarTower K L B]
      [IsAlgClosed K] [IsAlgClosure L B],
      DenseRange (algebraMap K L) → Isometry (algebraMap L B) → IsAlgClosed L) ∧
    (∀ {K L A B : Type*} [NormedField K] [NormedField L]
    [NormedField A] [NormedField B] [CompleteSpace L]
    [Algebra K L] [Algebra K A] [Algebra K B] [Algebra L B] [Algebra A B]
    [IsScalarTower K L B] [IsScalarTower K A B]
    [IsAlgClosure K A] [IsAlgClosure L B],
    Isometry (algebraMap K L) → DenseRange (algebraMap K L) →
    Isometry (algebraMap K A) → Isometry (algebraMap L B) →
    Isometry (algebraMap A B) →
    DenseRange (algebraMap A B) ∧
      ∃ e : Completion A ≃+* Completion B, Isometry e ∧
        ∀ a : A, e (a : Completion A) = (algebraMap A B a : Completion B)) := by
  sorry

end OMA.S_mo_383464
