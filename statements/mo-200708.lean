import Mathlib

/-!
# The GIT quotient (L₂ ⊕ L₂ ⊕ L₋₁ ⊕ L₋₃) // 𝔾ₘ is not ℚ-factorial
Source: https://mathoverflow.net/questions/200708

The asker wants to decide ℚ-factoriality of affine GIT quotients of a representation of 𝔾ₘ, and singles out
the example `L₂ ⊕ L₂ ⊕ L₋₁ ⊕ L₋₃ // 𝔾ₘ`, whose coordinate ring is (as the asker says) the weight-zero part of
`k[x₁,x₂,x₃,x₄]` with weights `2, 2, -1, -3`.

A normal variety is ℚ-factorial when every prime Weil divisor has a multiple that is Cartier. On the affine
quotient `Spec R`, prime Weil divisors are the height-one primes `P` of `R`, the divisor `mD` corresponds to the
symbolic power `P⁽ᵐ⁾ = Pᵐ R_P ∩ R`, and `mD` is Cartier at a point `𝔪` exactly when `P⁽ᵐ⁾ R_𝔪` is principal.

We prove that the example is NOT ℚ-factorial: there is a height-one prime `P` of `R` (the image of the divisor
`x₁ = 0`) such that no symbolic power `P⁽ᵐ⁾`, `m ≥ 1`, becomes principal in the local ring of the quotient at the
vertex (the image of the origin, the kernel of `f ↦ f(0)`). This is the toric picture: `R` is the semigroup ring of
the cone `{2a + 2b = c + 3d} ∩ ℝ⁴_{≥0}`, which has four extremal rays in dimension three, so it is not simplicial.
The proof works over every field `k`.
-/

namespace OMA.S_mo_200708

open MvPolynomial

/-- The weights of the 𝔾ₘ-action on `L₂ ⊕ L₂ ⊕ L₋₁ ⊕ L₋₃`. -/
def wt : Fin 4 → ℤ := ![2, 2, -1, -3]

/-- The coordinate ring of the affine GIT quotient: the 𝔾ₘ-invariant (weight-zero) polynomials. -/
def invRing (k : Type) [Field k] : Subalgebra k (MvPolynomial (Fin 4) k) where
  carrier := {f | f.IsWeightedHomogeneous wt 0}
  mul_mem' := by
    intro a b ha hb
    have h := IsWeightedHomogeneous.mul ha hb
    rw [add_zero] at h
    exact h
  add_mem' := by
    intro a b ha hb
    exact IsWeightedHomogeneous.add ha hb
  algebraMap_mem' := by
    intro r
    exact isWeightedHomogeneous_C wt r

/-- Evaluation at the vertex (the image of the origin). -/
noncomputable abbrev evalVertex (k : Type) [Field k] : invRing k →+* k :=
  MvPolynomial.constantCoeff.comp (invRing k).val.toRingHom

/-- The symbolic power `P⁽ᵐ⁾ = Pᵐ A_P ∩ A` of a prime ideal. -/
def symbolicPower {A : Type*} [CommRing A] (P : Ideal A) [P.IsPrime] (m : ℕ) : Ideal A :=
  Ideal.comap (algebraMap A (Localization.AtPrime P))
    (Ideal.map (algebraMap A (Localization.AtPrime P)) (P ^ m))

theorem main : ∀ (k : Type) [Field k], ∃ (P : Ideal (invRing k)) (_ : P.IsPrime), P.height = 1 ∧
    ∀ (𝔪 : Ideal (invRing k)) [𝔪.IsPrime], 𝔪 = RingHom.ker (evalVertex k) →
    ∀ m : ℕ, 0 < m →
      ¬ (Ideal.map (algebraMap (invRing k) (Localization.AtPrime 𝔪)) (symbolicPower P m)).IsPrincipal := by
  sorry

end OMA.S_mo_200708
