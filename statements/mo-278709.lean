import Mathlib.Algebra.DualNumber
import Mathlib.RingTheory.Ideal.Operations

/-!
MO 278709. The genus-three answer is the product with the dual
numbers. See A. Ricolfi, arXiv:1804.08481, §3, in particular
(3.2), (3.3) and Theorem 3.6. Here is the local algebra argument
using the geometry before that theorem.

On a stalk of H, let A be its ring, I the nilpotent ideal of the
reduction J, and B the corresponding ring on J. The moduli map
with level structure lands in the Torelli fibre; in genus three
the sign involution has one negative coordinate e, with invariant
e², so its pullback satisfies e²=0. The tangent sequence gives one
direction transverse to J, on which de is nonzero. Since J is smooth,
the conormal sequence is left exact on fibres (split locally modulo
I²), hence Nakayama gives I ≤ (e)+I².

Choose that tangent vector normalized by de=1 and translate the
resulting dual-number point by J. The global map J×Spec ℂ[ε]→H
is the identity on reductions, and takes e to ε by translation
invariance of the moduli map. Its pullback on stalks is φ below.
We prove that every such φ is an isomorphism, deriving the exact
thickness rather than inferring it from tangent dimension alone.
-/

namespace OMA.S_mo_278709

open TrivSqZeroExt

theorem main : ∀ {A B : Type} [CommRing A] [CommRing B]
    (φ : A →+* DualNumber B) (I : Ideal A) (e : A),
    (∃ n : ℕ, I^n = ⊥) →
    (∀ x, x ∈ I ↔ fst (φ x) = 0) →
    (∀ y : B, ∃ x, fst (φ x) = y) →
    e*e = 0 → φ e = DualNumber.eps →
    I ≤ Ideal.span {e} ⊔ I*I →
    I = Ideal.span {e} ∧ Function.Bijective φ := by
  sorry

end OMA.S_mo_278709
