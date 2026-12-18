import Mathlib

/-!
# Independent holomorphic type for commuting Cartan involutions

Source: https://mathoverflow.net/questions/265816

Use the differentials of the group automorphisms. A Cartan involution of a real
semisimple Lie algebra is an involutive Lie automorphism for which the negative
Killing form twisted by the involution is positive definite. The compact Lie
algebra is its fixed subalgebra, with one-dimensional center in the Hermitian
case. The statement works under these Lie-algebraic hypotheses directly.

In the concrete conjugation question, C and D are the differentials of
conjugation by g and by τ(g), respectively, with the orientation implicit in
the question: C intertwines the two Cartan involutions by θ' ∘ C = C ∘ θ.
Thus C.symm (D z) is the action of g⁻¹τ(g) on the original central generator.
-/

namespace OMA.S_mo_265816

variable {L : Type*} [LieRing L] [LieAlgebra ℝ L] [FiniteDimensional ℝ L]

abbrev Aut (L : Type*) [LieRing L] [LieAlgebra ℝ L] := L ≃ₗ⁅ℝ⁆ L

def Cartan (θ : Aut L) : Prop :=
  Function.Involutive θ ∧
    ∀ x : L, x ≠ 0 → 0 < -killingForm ℝ L x (θ x)

def CompactCentral (θ : Aut L) (z : L) : Prop :=
  θ z = z ∧ ∀ x : L, θ x = x → ⁅z, x⁆ = 0

def CenterGenerator (θ : Aut L) (z : L) : Prop :=
  z ≠ 0 ∧ ∀ x : L, CompactCentral θ x ↔ ∃ r : ℝ, x = r • z

theorem main :
    ∀ (θ θ' τ : Aut L) (z z' : L),
      Cartan θ → Cartan θ' → Function.Involutive τ →
      (∀ x, τ (θ x) = θ (τ x)) → (∀ x, τ (θ' x) = θ' (τ x)) →
      CenterGenerator θ z → CenterGenerator θ' z' →
      (∀ r : ℝ, τ z = r • z ↔ τ z' = r • z') ∧
      (∀ C D : Aut L, (∀ x, θ' (C x) = C (θ x)) →
        (∀ x, τ (C x) = D (τ x)) →
        C.symm (D z) = z ∧ τ (C z) = C (τ z)) := by
  sorry

end OMA.S_mo_265816
