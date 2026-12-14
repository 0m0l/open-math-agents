import Mathlib

/-!
# Explicit basis of symmetric harmonic polynomials

Source: https://mathoverflow.net/questions/468336
Credit: @bufoproover

Spherical harmonics on the unit sphere give an orthonormal basis for the
harmonic polynomials in `n` variables. Is there a closed expression or a
simple construction for an orthonormal basis of the subspace symmetric in
those variables?

Here `n` ranges over the positive integers, the coefficients are real, and
the variables are indexed by `Fin n`. Symmetry means invariance under every
permutation of the variables, and harmonicity means that the sum of the
second partial derivatives vanishes. Orthonormality uses unnormalized surface
measure on the unit sphere in Euclidean `n`-space, with counting measure on
the two points when `n = 1`. The inner product is expressed below by the
finite monomial-moment formula for the integral of the product.

For each degree `k ≥ 0`, start with all products of the elementary symmetric
polynomials `e₁, …, eₙ` whose weighted degree is `k`, with the exponent of
`e₁` at most one. Coordinate `i` of the exponent tuple refers to `e_(i+1)`.
Use the finite Laplacian projection below to remove the part divisible by
the sum of the squared variables. Form the spherical Gram matrix of the
projected products, and multiply the row of projected products on the right
by the inverse of the positive square root of that matrix. A degree with no
indices contributes no vectors.

The resulting family, indexed by degree and exponent tuple, must be
orthonormal across all degrees, have the indicated homogeneous degrees,
and be an algebraic basis of the full symmetric harmonic polynomial space:
only finite real linear combinations are used.
-/

namespace OMA.S_mo_468336

open scoped BigOperators MatrixOrder

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) ℝ

abbrev SeedIndex (n k : ℕ) :=
  {a : Fin n → Fin (k + 1) //
    (∀ i : Fin n, i.val = 0 → (a i).val ≤ 1) ∧
    (∑ i : Fin n, (i.val + 1) * (a i).val) = k}

noncomputable def laplacian (n : ℕ) (p : Poly n) : Poly n :=
  ∑ i : Fin n, MvPolynomial.pderiv i (MvPolynomial.pderiv i p)

noncomputable def harmonicProjection (n k : ℕ) (p : Poly n) : Poly n :=
  ∑ j ∈ Finset.range (k / 2 + 1),
    (((-1 : ℝ) ^ j) /
      (∏ t ∈ Finset.range j,
        (2 * ((t : ℝ) + 1)) * (2 * (k : ℝ) + (n : ℝ) - 2 * (t : ℝ) - 4))) •
      ((MvPolynomial.psum (Fin n) ℝ 2) ^ j * ((laplacian n)^[j] p))

noncomputable def projectedSeed (n k : ℕ) (a : SeedIndex n k) : Poly n :=
  harmonicProjection n k
    (∏ i : Fin n, (MvPolynomial.esymm (Fin n) ℝ (i.val + 1)) ^ (a.val i).val)

noncomputable def sphereMoment {n : ℕ} (a : Fin n →₀ ℕ) : ℝ :=
  if ∀ i : Fin n, a i % 2 = 0 then
    (2 * ∏ i : Fin n, Real.Gamma (((a i : ℝ) + 1) / 2)) /
      Real.Gamma (((n : ℝ) + ∑ i : Fin n, (a i : ℝ)) / 2)
  else 0

noncomputable def sphereInner {n : ℕ} (p q : Poly n) : ℝ :=
  ∑ a ∈ (p * q).support, MvPolynomial.coeff a (p * q) * sphereMoment a

noncomputable def gram (n k : ℕ) : Matrix (SeedIndex n k) (SeedIndex n k) ℝ :=
  Matrix.of fun i j => sphereInner (projectedSeed n k i) (projectedSeed n k j)

noncomputable def orthonormalPoly (n k : ℕ) (i : SeedIndex n k) : Poly n :=
  let A : Matrix (SeedIndex n k) (SeedIndex n k) ℝ := (CFC.sqrt (gram n k))⁻¹
  ∑ j : SeedIndex n k, A j i • projectedSeed n k j

theorem main :
    ∀ n : ℕ, 0 < n →
      let b : (Σ k : ℕ, SeedIndex n k) → Poly n :=
        fun i => orthonormalPoly n i.1 i.2
      (∀ i, (b i).IsHomogeneous i.1) ∧
      (∀ i, sphereInner (b i) (b i) = 1) ∧
      (∀ i j, i ≠ j → sphereInner (b i) (b j) = 0) ∧
      LinearIndependent ℝ b ∧
      (∀ p : Poly n, p ∈ Submodule.span ℝ (Set.range b) ↔
        laplacian n p = 0 ∧ p.IsSymmetric) := by
  sorry

end OMA.S_mo_468336
