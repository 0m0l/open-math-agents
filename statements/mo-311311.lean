import Mathlib

namespace OMA.S_mo_311311

open TensorProduct

universe u

/-- Coordinate rings of the transverse hyperplane divisors on the two families,
on a connected smooth affine neighborhood of the marked point of the base curve. -/
theorem main : ∀ (k R : Type u) [Field k] [CommRing R] [IsDomain R] [Algebra k R]
    [Algebra.Smooth k R], ringKrullDim R = 1 → ∀ (x : Ideal R), x.IsMaximal →
    ∀ (r : ℕ) (S : Fin (2 * (r + 1)) → Type u)
      [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
      [∀ i, Module.Finite R (S i)] [∀ i, Algebra.Etale R (S i)],
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T)
      (_ : Module.Finite R T) (_ : Algebra.Etale R T) (_ : Module.FaithfullyFlat R T),
      (∃ y : PrimeSpectrum T, (PrimeSpectrum.comap (algebraMap R T) y).asIdeal = x) ∧
      ∀ i, ∃ n : ℕ, Nonempty ((T ⊗[R] S i) ≃ₐ[T] (Fin n → T)) := by
  sorry

end OMA.S_mo_311311
