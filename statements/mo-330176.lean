import Mathlib

/-!
# A topological property of Noetherian affine schemes that fails for Noetherian spectral spaces
Source: https://mathoverflow.net/questions/330176

The asker wants properties of the underlying space of a Noetherian affine scheme that do not hold
for arbitrary Noetherian spectral spaces. The claim below gives one such property and shows it
really separates the two classes.

(1) In the spectrum of a Noetherian commutative ring, if `x ⤳ y ⤳ z` is a chain of three distinct
points (that is, primes `p < q < r`), then there are infinitely many points `w` strictly between
`x` and `z`. This is a consequence of Krull's principal ideal theorem and prime avoidance.

(2) There is a finite `T0` topological space `X` (a three point chain, with the upper set topology);
it is a Noetherian spectral space, but no Noetherian ring has a prime spectrum homeomorphic to it.
-/

namespace OMA.S_mo_330176

theorem main :
    (∀ (A : Type) [CommRing A] [IsNoetherianRing A] (x y z : PrimeSpectrum A),
      x ⤳ y → y ⤳ z → x ≠ y → y ≠ z →
        {w : PrimeSpectrum A | x ⤳ w ∧ w ⤳ z ∧ w ≠ x ∧ w ≠ z}.Infinite) ∧
    (∃ (X : Type) (_ : TopologicalSpace X),
      Finite X ∧ T0Space X ∧ SpectralSpace X ∧ TopologicalSpace.NoetherianSpace X ∧
      ∀ (A : Type) [CommRing A] [IsNoetherianRing A], IsEmpty (PrimeSpectrum A ≃ₜ X)) := by
  sorry

end OMA.S_mo_330176
