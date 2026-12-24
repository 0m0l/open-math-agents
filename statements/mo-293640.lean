import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.LinearAlgebra.Dual.Defs
import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Module algebras and comodule algebras

Source: https://mathoverflow.net/questions/293640
Credit: @indexasuna

By Majid's *Foundations of Quantum Group Theory* (Proposition 1.6.11), for a finite-dimensional
Hopf algebra `H` and algebra `A`, `A` is a right `H`-comodule algebra (`a ↦ ∑ a_(0) ⊗ a_(1)`) if
and only if `A` is a left `H*`-module algebra under the dualized action
`f ▷ a = ∑ ⟨f, a_(1)⟩ a_(0)`.

MO 293640 asks whether "right `H`-comodule algebra" can be replaced by "left `H`-comodule algebra"
in this proposition—that is, whether for a left `H`-comodule algebra `ρ : A → H ⊗ A`
(`a ↦ ∑ a_(-1) ⊗ a_(0)`), the directly dualized pairing `f ▷ a = ∑ ⟨f, a_(-1)⟩ a_(0)` makes `A` a
left `H*`-module algebra (in particular, a left `H*`-module under the convolution product
`(f * g)(h) = ∑ f(h_(1)) g(h_(2))` of the dual Hopf algebra `H*`).

The answer is negative: coassociativity of a left `H`-coaction yields
`(f * g) ▷ a = g ▷ (f ▷ a)` (a right `H*`-module action, or left `(H*)^op`-module action),
which fails the left `H*`-module axiom `(f * g) ▷ a = f ▷ (g ▷ a)` whenever `H` is
non-cocommutative—for instance, `H = Fun(S₃, ℚ)` with its regular left coaction on `A = H`.
-/

open scoped TensorProduct

namespace OMA.S_mo_293640

/-- Convolution product on the dual Hopf algebra `H* = Module.Dual k H`:
`(dualMul f g)(h) = ∑ f(h_(1)) * g(h_(2))`. -/
noncomputable def dualMul {k H : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    (f g : Module.Dual k H) : Module.Dual k H :=
  (LinearMap.mul' k k).comp ((TensorProduct.map f g).comp (Coalgebra.comul (R := k)))

/-- A `k`-algebra homomorphism `ρ : A →ₐ[k] H ⊗[k] A` makes `A` a left `H`-comodule algebra
when it satisfies coassociativity and left counitality. -/
def IsLeftComoduleAlgebra {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A) : Prop :=
  (Coalgebra.comul (R := k)).rTensor A ∘ₗ ρ.toLinearMap =
    (TensorProduct.assoc k H H A).symm.toLinearMap ∘ₗ
      ρ.toLinearMap.lTensor H ∘ₗ ρ.toLinearMap ∧
  (TensorProduct.lid k A).toLinearMap ∘ₗ
      (Coalgebra.counit (R := k)).rTensor A ∘ₗ ρ.toLinearMap = LinearMap.id

/-- The directly dualized action of `H*` on a left `H`-comodule `A`:
`dualAct ρ f a = ∑ ⟨f, a_(-1)⟩ • a_(0)`. -/
noncomputable def dualAct {k H A : Type*} [Field k] [Ring H] [HopfAlgebra k H]
    [Ring A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A) (f : Module.Dual k H) (a : A) : A :=
  TensorProduct.lid k A (f.rTensor A (ρ a))

/-- Positive formalization of MO 293640: for every finite-dimensional Hopf algebra `H` over a
field `k` and every left `H`-comodule algebra `(A, ρ)`, the directly dualized pairing
`dualAct ρ` makes `A` a left `H*`-module (a necessary condition for being a left `H*`-module
algebra). -/
theorem main :
    ∀ (k : Type) [Field k] (H : Type) [Ring H] [HopfAlgebra k H] [Module.Finite k H]
      (A : Type) [Ring A] [Algebra k A] (ρ : A →ₐ[k] H ⊗[k] A),
      IsLeftComoduleAlgebra ρ →
      (∀ a : A, dualAct ρ (Coalgebra.counit (R := k)) a = a) ∧
      (∀ f g : Module.Dual k H, ∀ a : A,
        dualAct ρ (dualMul f g) a = dualAct ρ f (dualAct ρ g a)) := by
  sorry

end OMA.S_mo_293640
