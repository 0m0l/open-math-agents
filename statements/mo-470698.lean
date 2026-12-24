import Mathlib

/-!
# Relation between Fourier series and Schur polynomials

Source: https://mathoverflow.net/questions/470698

The question asks how to express the Fourier series of a symmetric function of
`N` angles in Schur polynomials at `x_j = exp(i θ_j)`, allowing for negative
Fourier frequencies. We give the expansion in Laurent Schur terms. It applies to
symmetric complex Fourier coefficients indexed by all integer frequency vectors.
The convergence hypothesis says exactly that the Fourier terms have a sum over
finite sets of frequencies at the point in question. The formula also holds for
each finite symmetric Fourier truncation.

Add the staircase `(0, 1, …, N-1)` to each frequency vector and replace
its Fourier monomial by the corresponding alternant divided by the Vandermonde.
The same coefficients still give the original sum. The denominator-free identity
holds at every nonzero tuple, including tuples with repeated coordinates. The
quotient identity uses distinct coordinates, where the Vandermonde is nonzero.

Each shifted frequency with repeated entries gives a zero alternant. Otherwise,
sort its entries in increasing order and remove the staircase and a common
integer shift. The result is a nondecreasing vector of natural numbers, which
gives a partition in reverse order, padded with zeroes. The quotient is the
ordinary Schur polynomial times the integer power of the product of the variables
and the sign of the sorting permutation. This uses the original `N` variables.
-/

namespace OMA.S_mo_470698

open scoped BigOperators

/-- The Laurent monomial for the frequency vector `k`. -/
noncomputable def fourierMonomial {n : ℕ} (x : Fin n → ℂ) (k : Fin n → ℤ) : ℂ :=
  ∏ i, x i ^ k i

/-- The determinant whose columns correspond to the integer exponents. -/
noncomputable def alternant {n : ℕ} (x : Fin n → ℂ) (d : Fin n → ℤ) : ℂ :=
  (Matrix.of fun i j => x i ^ d j).det

/-- The bialternant formula for a Schur polynomial on distinct coordinates.
The parts of the partition are in increasing order, including padding zeroes. -/
noncomputable def schur {n : ℕ} (x : Fin n → ℂ) (parts : Fin n → ℕ) : ℂ :=
  alternant x (fun i => (parts i : ℤ) + (i.val : ℤ)) / (Matrix.vandermonde x).det

/-- The determinant formula and its expression in ordinary Schur polynomials. -/
theorem main :
    (∀ (n : ℕ) (c : (Fin n → ℤ) → ℂ),
      (∀ (k : Fin n → ℤ) (σ : Equiv.Perm (Fin n)), c (k ∘ σ) = c k) →
      ∀ (x : Fin n → ℂ), (∀ i, x i ≠ 0) → ∀ f : ℂ,
      HasSum (fun k => c k * fourierMonomial x k) f →
      HasSum (fun k => c k * alternant x (fun i => k i + (i.val : ℤ)))
        (f * (Matrix.vandermonde x).det) ∧
      (Function.Injective x →
        HasSum (fun k => c k *
          (alternant x (fun i => k i + (i.val : ℤ)) / (Matrix.vandermonde x).det)) f)) ∧
    (∀ (n : ℕ) (d : Fin n → ℤ),
      (¬ Function.Injective d → ∀ x : Fin n → ℂ, alternant x d = 0) ∧
      (Function.Injective d →
        ∃ (m : ℤ) (parts : Fin n → ℕ) (σ : Equiv.Perm (Fin n)), Monotone parts ∧
          (∀ i, d i = m + (parts (σ i) : ℤ) + ((σ i).val : ℤ)) ∧
          ∀ (x : Fin n → ℂ), (∀ i, x i ≠ 0) → Function.Injective x →
          alternant x d / (Matrix.vandermonde x).det =
            (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ) * (∏ i, x i) ^ m * schur x parts)) := by
  sorry

end OMA.S_mo_470698
