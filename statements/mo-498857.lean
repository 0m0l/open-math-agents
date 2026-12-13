import Mathlib
/-! # Non-quasitriangular Hopf algebras whose category of modules is lax braided
https://mathoverflow.net/questions/498857

A counit-normalized lax R-matrix satisfying one coproduct hexagon is invertible.
-/
namespace OMA.S_mo_498857
open scoped TensorProduct
variable (k H : Type*) [Field k] [Ring H] [HopfAlgebra k H]
def leg13 := (TensorProduct.mk k H H).flip (1 : H) |>.rTensor H
def leg23 := (TensorProduct.mk k H H (1 : H)).rTensor H
theorem main : ∀ (R : H ⊗[k] H),
    (Coalgebra.comul (R := k)).rTensor H R = leg13 k H R * leg23 k H R →
    TensorProduct.lid k H ((Coalgebra.counit (R := k)).rTensor H R) = 1 → IsUnit R := by sorry
end OMA.S_mo_498857
