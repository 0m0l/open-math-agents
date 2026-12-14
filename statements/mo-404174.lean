import Mathlib

/-!
# Invariant metrics on homogeneous spaces: not all come from bi-invariant ones
Source: https://mathoverflow.net/questions/404174

The asker considers K = (G x T^n)/H and a closed subgroup N, and asks whether every
K-invariant metric on K/N is induced by a bi-invariant metric on K.
Take K = SU(2) (G = SU(2), n = 0, H trivial) and N trivial, so that K/N = K and the
K-invariant (left-invariant) metrics correspond to inner products on the Lie algebra su(2)
(skew-Hermitian traceless 2x2 complex matrices), the bi-invariant ones to the Ad-invariant
inner products.  Claim, answering the first question negatively and describing the
exceptional family: (1) there is an inner product on su(2) that is not Ad(SU(2))-invariant,
so not every left-invariant metric on SU(2) is bi-invariant (Berger-type metrics);
(2) the Ad-invariant inner products exist (the trace form) and are exactly the positive
multiples of the trace form.
A form B is a real bilinear form on all complex 2x2 matrices, only its values on su(2) matter.
-/

namespace OMA.S_mo_404174

/-- Lie algebra su(2): skew-Hermitian traceless complex 2x2 matrices. -/
def IsSu2 (X : Matrix (Fin 2) (Fin 2) ℂ) : Prop := X.conjTranspose = -X ∧ X.trace = 0

/-- Symmetric and positive definite on su(2). -/
def IsInner (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  (∀ X Y, B X Y = B Y X) ∧ ∀ X, IsSu2 X → X ≠ 0 → 0 < B X X

/-- Invariance under the adjoint action of SU(2). -/
def AdInv (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) : Prop :=
  ∀ g ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ, ∀ X Y, IsSu2 X → IsSu2 Y →
    B (g * X * star g) (g * Y * star g) = B X Y

theorem main :
    (∃ B, IsInner B ∧ ¬ AdInv B) ∧
    (∃ B, IsInner B ∧ AdInv B) ∧
    (∀ B, IsInner B → AdInv B →
      ∃ c : ℝ, 0 < c ∧ ∀ X Y, IsSu2 X → IsSu2 Y → B X Y = c * (-(X * Y).trace.re)) := by
  sorry

end OMA.S_mo_404174
