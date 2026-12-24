import Mathlib

/-!
# Finite subgroup orders over the ring of integers of a totally real multiquadratic field

Source: https://mathoverflow.net/questions/349106
Credit: @kent234535

The original question asks how to compute all possible orders. The criterion
below uses complex primitive roots of unity and trace membership in the
embedded ring of integers. It gives a test for every positive integer.
The multiquadratic hypothesis is encoded as Galois with Galois group of
exponent dividing two; for a Galois number field, a real embedding gives
total reality. The two exceptional small orders are realized by the scalar
matrices I and -I.

For a finite search, a primitive root with trace in K has degree at most two
over K, so its Euler totient is at most twice the degree of K. For each
candidate m, it suffices to test one primitive trace: the other primitive
traces are integer polynomials in it.
-/

namespace OMA.S_mo_349106

open NumberField

theorem main :
    ∀ (K : Type*) [Field K] [NumberField K] [IsGalois ℚ K],
      (∀ τ : K ≃ₐ[ℚ] K, τ ^ 2 = 1) → ∀ σ : K →+* ℝ,
      ∀ m : ℕ, 0 < m →
        ((∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) (𝓞 K)), Nat.card H = m) ↔
          (m = 1 ∨ m = 2 ∨ ∃ t : 𝓞 K, ∃ ζ : ℂ,
            IsPrimitiveRoot ζ m ∧ ζ + ζ⁻¹ = (σ (algebraMap (𝓞 K) K t) : ℂ))) := by
  sorry

end OMA.S_mo_349106
