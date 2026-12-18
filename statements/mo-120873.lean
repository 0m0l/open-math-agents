import Mathlib.LinearAlgebra.PiTensorProduct.Basic
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.Tactic

namespace OMA.S_mo_120873

/-!
Source: https://mathoverflow.net/questions/120873/
The independent question about the well-definedness of the displayed exterior-power
formula has a negative answer. In degree three, the summand indexed by the
self-transpose partition (2,1) alone fails the required sign rule. Use the tableau
with first row 0,1 and second row 2 on the left, and its transpose on the right.
The two operators are the corresponding unnormalized row-then-column Young
symmetrizers. The counterexample uses V = W = ℂ³.
-/

open scoped TensorProduct

abbrev V := Fin 3 → ℂ
abbrev Cube := ⨂[ℂ] _ : Fin 3, V

def young (a b : Equiv.Perm (Fin 3)) (v : Fin 3 → V) : Cube :=
  PiTensorProduct.tprod ℂ v + PiTensorProduct.tprod ℂ (v ∘ a) -
    PiTensorProduct.tprod ℂ (v ∘ b) - PiTensorProduct.tprod ℂ (v ∘ (a ∘ b))

def component (v w : Fin 3 → V) : Cube ⊗[ℂ] Cube :=
  let a := Equiv.swap (0 : Fin 3) 1
  let b := Equiv.swap (0 : Fin 3) 2
  young a b v ⊗ₜ[ℂ] young b a w

theorem main :
    ¬ ∃ f : AlternatingMap ℂ (V ⊗[ℂ] V) (Cube ⊗[ℂ] Cube) (Fin 3),
      ∀ v w : Fin 3 → V, f (fun i => v i ⊗ₜ[ℂ] w i) = component v w := by sorry

end OMA.S_mo_120873
