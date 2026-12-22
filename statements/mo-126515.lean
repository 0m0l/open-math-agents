import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme
import Mathlib.Analysis.Complex.Basic

/-!
# Projective spectra of inverse limits of finite-dimensional complex algebras

Source: https://mathoverflow.net/questions/126515 (Giulio)
Credit: @samuelkahessay

We index the towers starting at zero. The limits are taken in commutative
complex algebras, so their elements are exactly the compatible families.
We form Proj using arbitrary natural-number gradings on the limits.
The question does not require the induced isomorphism to preserve degrees
or give a numerical lower bound on the sizes of the kernels.
-/

namespace OMA.S_mo_126515

open AlgebraicGeometry CategoryTheory

universe u

def IsTowerLimit {A : ℕ → Type u} [∀ n, CommRing (A n)] [∀ n, Algebra ℂ (A n)]
    {R : Type u} [CommRing R] [Algebra ℂ R]
    (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (p : ∀ n, R →ₐ[ℂ] A n) : Prop :=
  (∀ x n, f n (p (n + 1) x) = p n x) ∧
  (∀ x y, (∀ n, p n x = p n y) → x = y) ∧
  ∀ a : ∀ n, A n, (∀ n, f n (a (n + 1)) = a n) → ∃ x, ∀ n, p n x = a n

theorem main :
    ∀ (A B : ℕ → Type u) [∀ n, CommRing (A n)] [∀ n, CommRing (B n)]
      [∀ n, Algebra ℂ (A n)] [∀ n, Algebra ℂ (B n)]
      [∀ n, FiniteDimensional ℂ (A n)] [∀ n, FiniteDimensional ℂ (B n)]
      (f : ∀ n, A (n + 1) →ₐ[ℂ] A n) (g : ∀ n, B (n + 1) →ₐ[ℂ] B n)
      (R S : Type u) [CommRing R] [CommRing S] [Algebra ℂ R] [Algebra ℂ S]
      (p : ∀ n, R →ₐ[ℂ] A n) (q : ∀ n, S →ₐ[ℂ] B n)
      (T : ∀ n, A n →ₐ[ℂ] B n) (e : R ≃ₐ[ℂ] S)
      (𝒜 : ℕ → Submodule ℂ R) [GradedAlgebra 𝒜]
      (ℬ : ℕ → Submodule ℂ S) [GradedAlgebra ℬ],
      IsTowerLimit f p → IsTowerLimit g q →
      ¬ FiniteDimensional ℂ R → ¬ FiniteDimensional ℂ S →
      (∀ n, Function.Surjective (T n)) →
      (∀ n x, T n (f n x) = g n (T (n + 1) x)) →
      (∀ n x, q n (e x) = T n (p n x)) →
      Nonempty (Proj 𝒜 ≅ Proj ℬ) := by
  sorry

end OMA.S_mo_126515
