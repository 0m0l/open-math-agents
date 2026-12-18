import Mathlib

/-!
Source: https://mathoverflow.net/questions/38035

The question asks whether a finite-dimensional module algebra A over a finite-dimensional
semisimple and cosemisimple Hopf algebra H over an algebraically closed field K
is a direct summand of the double smash product as an A-bimodule.

The action of H on A is a K-algebra homomorphism into the K-linear endomorphisms of A.
The two module algebra laws use the coalgebra counit and comultiplication.
For finite-dimensional H, cosemisimplicity is semisimplicity of its convolution dual.
The underlying vector space of the iterated smash product is (A ⊗ H) ⊗ H*.
For the embedded copy of A, left multiplication acts on the A factor.
Right multiplication by b sends a ⊗ h ⊗ f to the sum of
a (h₁ acting on b) ⊗ h₂ ⊗ f over the comultiplication of h. This is the
standard double smash product restriction, since the dual acts on the embedded A
through its counit. A split inclusion and retraction commuting with both actions
express the requested A-bimodule direct summand.

The MathOverflow answer points to the double smash product matrix-algebra isomorphism.
The answer proved here is yes. Cosemisimplicity gives a left integral `λ` in the dual with
`λ(1) = 1`. Then `a ⊗ h ⊗ f ↦ λ(h) f(1) a` is an A-bimodule retraction of `a ↦ a ⊗ 1 ⊗ ε`,
because `Σ h₁ λ(h₂) = λ(h) 1`.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_38035

open TensorProduct Coalgebra

variable {K H A : Type} [Field K] [Ring H] [HopfAlgebra K H] [Ring A] [Algebra K A]

/-- Apply the action of each element of H to a fixed element of A. -/
def actAt (ρ : H →ₐ[K] Module.End K A) (a : A) : H →ₗ[K] A :=
  (LinearMap.applyₗ (R := K) a).comp ρ.toLinearMap

/-- The unit and multiplication laws of an H-module algebra. -/
def IsModuleAlgebra (ρ : H →ₐ[K] Module.End K A) : Prop :=
  (∀ h, ρ h 1 = Coalgebra.counit (R := K) h • (1 : A)) ∧
  (∀ h a b, ρ h (a * b) =
    LinearMap.mul' K A (TensorProduct.map (actAt ρ a) (actAt ρ b) (comul h)))

abbrev DoubleSmash (K H A : Type) [Field K] [Ring H] [HopfAlgebra K H]
    [Ring A] [Algebra K A] := (A ⊗[K] H) ⊗[K] Module.Dual K H

/-- Left multiplication by the copy of A in the double smash product. -/
def leftAction (a : A) : Module.End K (DoubleSmash K H A) :=
  ((LinearMap.mulLeft K a).rTensor H).rTensor (Module.Dual K H)

/-- Right multiplication by A on the first two factors of the double smash product. -/
def rightOnFirstTwo (ρ : H →ₐ[K] Module.End K A) (b : A) : Module.End K (A ⊗[K] H) :=
  (LinearMap.mul' K A).rTensor H ∘ₗ
    (TensorProduct.assoc K A A H).symm.toLinearMap ∘ₗ
    ((actAt ρ b).rTensor H ∘ₗ comul).lTensor A

/-- Right multiplication by the copy of A in the double smash product. -/
def rightAction (ρ : H →ₐ[K] Module.End K A) (b : A) : Module.End K (DoubleSmash K H A) :=
  (rightOnFirstTwo ρ b).rTensor (Module.Dual K H)

theorem main : ∀ (K H A : Type) [Field K] [IsAlgClosed K]
    [Ring H] [HopfAlgebra K H] [FiniteDimensional K H] [IsSemisimpleRing H]
    [IsSemisimpleRing (WithConv (Module.Dual K H))]
    [Ring A] [Algebra K A] [FiniteDimensional K A]
    (ρ : H →ₐ[K] Module.End K A), IsModuleAlgebra ρ →
    ∃ (ι : A →ₗ[K] DoubleSmash K H A) (p : DoubleSmash K H A →ₗ[K] A),
      (∀ a, p (ι a) = a) ∧
      (∀ a b, ι (a * b) = leftAction a (ι b)) ∧
      (∀ a b, ι (b * a) = rightAction ρ a (ι b)) ∧
      (∀ a x, p (leftAction a x) = a * p x) ∧
      (∀ a x, p (rightAction ρ a x) = p x * a) := by
  sorry

end OMA.S_mo_38035
