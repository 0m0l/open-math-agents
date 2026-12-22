import Mathlib.RingTheory.Derivation.Basic
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Ideal.Operations

/-!
# The logarithmic derivative and the local affine PVA bracket

Source: https://mathoverflow.net/questions/489886
Credit: @samuelkahessay

There is a locality obstruction to the proposed inclusion. Work in
any commutative differential algebra of coordinates with evaluation ε
at a constant jet, so εD = 0. Write each component of −(DF)F⁻¹ as a
current Σ gᵢ Dfᵢ, with signs and matrix coefficients absorbed into gᵢ.
B x y n denotes the coefficient of λ^n in a local bracket. We require
only the displayed necessary PVA identities, so the obstruction also
holds before imposing Jacobi. The skew formula is the constant term
of −{y_{−λ−D} x}. See https://arxiv.org/abs/1401.2082 for conventions.

For an affine pair of generators the expected coefficients are a
commutator current at order 0 and a scalar κ at order 1. We prove that
κ must vanish. This already rules out any nonzero level pairing,
including the central bracket in the rescaled large level limit.

There is a second obstruction even at level zero. Test the order 0
coefficient on any first velocity at the constant jet. In arc language
this is the coefficient of t on F(z) = 1 + tzV modulo t², for V in the
Lie algebra. It obeys the point derivation rule and kills D², since
translation by s gives 1 + t(z+s)V. The claimed current would evaluate
to the commutator functional on −V, but the proof forces zero on every
such test. Choose V detected by a nonzero commutator. Thus a vertex
algebra with the proposed *local* limit and inclusion is ruled out
as well. For a different setting see the exchange brackets of chiral
WZNW fields, https://arxiv.org/abs/hep-th/9912173.

On the literal polynomial interpretation there is also no asserted
bundle over all connections. The last part rules out even the first
row equations and determinant condition for A = diag(1,−1) in sl₂.
-/

noncomputable section

namespace OMA.S_mo_489886
open Polynomial

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

def current (D : Derivation K R R) {n : ℕ} (f g : Fin n → R) : R :=
  ∑ i, g i * D (f i)

abbrev LambdaBracket (K R : Type*) [Field K] [CommRing R] [Algebra K R] :=
  R →ₗ[K] R →ₗ[K] (ℕ →₀ R)

def localRules (D : Derivation K R R) (B : LambdaBracket K R) : Prop :=
  (∀ x y z n, B x (y*z) n = B x y n * z + y * B x z n) ∧
  (∀ x y, B x (D y) 0 = D (B x y 0)) ∧
  (∀ x y, B x (D y) 1 = B x y 0 + D (B x y 1)) ∧
  (∀ x y, B x y 0 = -∑ j ∈ (B y x).support, (-1:R)^j * (D^[j]) (B y x j))

theorem main : ∀ (K : Type*) [Field K],
    (∀ (R : Type*) [CommRing R] [Algebra K R] (D : Derivation K R R)
      (ε : R →ₐ[K] K) (t : R →ₗ[K] K), (∀ x, ε (D x) = 0) →
      (∀ x y, t (x*y) = ε x * t y + ε y * t x) → (∀ x, t (D (D x)) = 0) →
      ∀ B : LambdaBracket K R, localRules D B →
      ∀ (n m l : ℕ) (f g : Fin n → R) (h k : Fin m → R) (a b : Fin l → R) (κ : K),
        B (current D f g) (current D h k) 0 = current D a b →
        B (current D f g) (current D h k) 1 = algebraMap K R κ →
        κ = 0 ∧ ∑ i, ε (b i) * t (D (a i)) = 0) ∧
    ¬∃ f g h k : K[X], derivative f = -f ∧ derivative g = -g ∧ f*k - g*h = 1 := by
  sorry
end OMA.S_mo_489886
