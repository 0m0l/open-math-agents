import Mathlib

namespace OMA.S_mo_501621

variable {k : Type} [Field k] {n : ℕ}

abbrev S (k : Type) [Field k] (n : ℕ) := MvPolynomial (Fin (n + 1)) k

noncomputable def piece (I : Ideal (S k n)) (t : ℕ) : Submodule k (S k n ⧸ I) :=
  (MvPolynomial.homogeneousSubmodule _ k t).map (Ideal.Quotient.mkₐ k I).toLinearMap

noncomputable def hilbertSeries (I : Ideal (S k n)) : PowerSeries ℤ :=
  PowerSeries.mk fun t => (Module.finrank k (piece I t) : ℤ)

def graded {r : ℕ} (a : Fin r → ℕ) (t : ℕ) (x : Fin r → S k n) : Prop :=
  ∀ j, if a j ≤ t then (x j).IsHomogeneous (t - a j) else x j = 0

structure Resolution (I : Ideal (S k n)) where
  length : ℕ
  rank : ℕ → ℕ
  bounded : ∀ i, length < i → rank i = 0
  shift : ∀ i, Fin (rank i) → ℕ
  aug : (Fin (rank 0) → S k n) →ₗ[S k n] (S k n ⧸ I)
  d : ∀ i, (Fin (rank (i + 1)) → S k n) →ₗ[S k n] (Fin (rank i) → S k n)
  aug_deg : ∀ t x, graded (shift 0) t x → aug x ∈ piece I t
  d_deg : ∀ i t x, graded (shift (i + 1)) t x → graded (shift i) t (d i x)
  onto : Function.Surjective aug
  exact_aug : LinearMap.range (d 0) = LinearMap.ker aug
  exact_d : ∀ i, LinearMap.range (d (i + 1)) = LinearMap.ker (d i)

noncomputable def kPolynomial {I : Ideal (S k n)} (F : Resolution I) : Polynomial ℤ :=
  ∑ i ∈ Finset.range (F.length + 1), (-1 : Polynomial ℤ) ^ i *
    ∑ j : Fin (F.rank i), Polynomial.X ^ (F.shift i j)

-- The K-polynomial uses the ambient n + 1 variables as the denominator exponent.
-- For example, a projective point has dimension zero and Hilbert series 1 / (1 - z).
theorem main : ∀ (k : Type) [Field k] (n : ℕ) (I : Ideal (S k n)),
    (∀ p ∈ I, ∀ t, MvPolynomial.homogeneousComponent t p ∈ I) →
    Nonempty (Resolution I) ∧ ∀ F : Resolution I,
      hilbertSeries I * (1 - PowerSeries.X) ^ (n + 1) =
        (kPolynomial F : PowerSeries ℤ) := by sorry

end OMA.S_mo_501621
