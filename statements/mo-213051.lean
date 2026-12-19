import Mathlib

open scoped TensorProduct

namespace OMA.S_mo_213051

theorem main :
    ∀ (k : Type*) (H : Type*) [Field k] [Semiring H] [HopfAlgebra k H],
      Submodule.span k {z : H ⊗[k] H | ∃ a b : H,
        z = Coalgebra.comul a * (1 ⊗ₜ[k] b)} = ⊤ := by
  sorry

end OMA.S_mo_213051
