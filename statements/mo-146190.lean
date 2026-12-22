import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.Tuple.NatAntidiagonal

/-!
# Computing intersection of cycles on the product of Grassmannians/Deligne-Lusztig varieties

Source: https://mathoverflow.net/questions/146190

The statement uses the Chern-root presentation of the intersection degree on
`Gr(n,j) × Gr(n,j+1)`. The variables `x` and `y` are the roots of the two
universal subbundles, and `r = n - j - 1` is the rank of the second universal
quotient. Its Chern classes are `q_k = (-1)^k h_k(y)`, where `h_k` is the
complete homogeneous symmetric polynomial. Frobenius multiplies classes of
codimension `k` by `p^k`.

The incidence cycle classes are the top Chern classes of
`Hom(H₁,V/H₂)` and `Hom(H₁,V/F(H₂))`. The first incidence is a regular
zero locus, and the second is its pullback by the flat Frobenius on the
second factor. The two line quotients on the common incidence locus have
first Chern classes `sum y - sum x` and `p * sum y - sum x`. These
expressions extend to the ambient product via determinant line bundles.
In the common zero locus, variations of the first subspace surject onto
the normal space of the second incidence. With the first subspace fixed,
variations of the second subspace surject onto the normal space of the
first incidence and have zero differential for the Frobenius incidence.
Thus the incidence classes intersect in the expected codimension.
The projection formula therefore gives the four factors in `cycleProduct`.

Grassmannian integration multiplies by a Vandermonde in each family and
takes the coefficient with exponents `n-1,n-2,…` in each family. In the
Schur basis, that coefficient extracts the top rectangular partition in
each factor. The variables are roots of the subbundles, so the signed degree includes
`(-1)^dim`. This presentation also defines the polynomial computation
for a positive integral scaling factor in place of Frobenius.

The displayed conjectural sum is read with the last index equal to `j`.
Its displayed half-exponents are taken in ℝ. The statement includes the
two explicit up-to-sign evaluations in the post, with the same quantified
prime parameter as the main conjecture.
-/

namespace OMA.S_mo_146190

open Finset MvPolynomial
open scoped BigOperators

/-- The degree-`k` complete homogeneous symmetric polynomial in the indicated roots. -/
def completeHomogeneous {R : Type*} [CommSemiring R] {s : ℕ}
    (roots : Fin s → R) (k : ℕ) : R :=
  ∑ exponents ∈ Nat.antidiagonalTuple s k, ∏ i, roots i ^ exponents i

/-- The total cycle class expressed in the Chern roots of the universal subbundles. -/
def cycleProduct {R : Type*} [CommRing R] {j : ℕ}
    (x : Fin j → R) (y : Fin (j + 1) → R) (p : R) (r : ℕ) : R :=
  let q : ℕ → R := fun k => (-1) ^ k * completeHomogeneous y k
  let incidence : R → R := fun t =>
    ∏ i, ∑ k ∈ range (r + 1), t ^ k * q k * (-x i) ^ (r - k)
  let line₁ := (∑ i, y i) - (∑ i, x i)
  let line₂ := p * (∑ i, y i) - (∑ i, x i)
  incidence 1 * incidence p *
    (∏ i, (x i - line₁)) *
    (∑ k ∈ range (r + 1), (-p) ^ k * q k * line₂ ^ (r - k))

/-- Vandermonde with the variables ordered by their indices. -/
def vandermonde {R : Type*} [CommRing R] {s : ℕ} (roots : Fin s → R) : R :=
  ∏ i, ∏ k ∈ univ.filter (fun k => i < k), (roots i - roots k)

/-- The two distinct sets of subbundle roots. -/
abbrev Root (j : ℕ) := Fin j ⊕ Fin (j + 1)

/-- The signed degree on the two Grassmannians, given by coefficient extraction. -/
noncomputable def intersectionDegree (n j p : ℕ) : ℤ :=
  let x : Fin j → MvPolynomial (Root j) ℤ := fun i => X (Sum.inl i)
  let y : Fin (j + 1) → MvPolynomial (Root j) ℤ := fun i => X (Sum.inr i)
  let powers : Root j →₀ ℕ :=
    (∑ i : Fin j, Finsupp.single (Sum.inl i) (n - 1 - i.val)) +
      ∑ i : Fin (j + 1), Finsupp.single (Sum.inr i) (n - 1 - i.val)
  (-1) ^ (j * (n - j) + (j + 1) * (n - j - 1)) *
    coeff powers (cycleProduct x y (p : MvPolynomial (Root j) ℤ) (n - j - 1) *
      vandermonde x * vandermonde y)

/-- The Gaussian binomial coefficient, including its value at `p = 1`. -/
def gaussian (p : ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => gaussian p n k + p ^ (k + 1) * gaussian p n (k + 1)

/-- The half-exponent as displayed in the post. -/
noncomputable def d (n k : ℕ) : ℝ :=
  ((2 * (k : ℝ) - 1) * (n : ℝ) - 2 * (k : ℝ) * ((k : ℝ) - 1) - 1) / 2

/-- The conjectural unsigned degree. -/
noncomputable def conjecturedDegree (n j p : ℕ) : ℝ :=
  ∑ i ∈ range (j + 1), ((n : ℝ) - 2 * (i : ℝ)) * (p : ℝ) ^ d (n - i) i *
    (gaussian p n i : ℝ)

theorem main :
    (∀ n j p : ℕ, 0 < j → 2 * j < n → p.Prime →
      |(intersectionDegree n j p : ℝ)| = conjecturedDegree n j p) ∧
    (∀ p : ℕ, p.Prime → |intersectionDegree 3 1 p| = 4 * (p : ℤ) ^ 2 + p + 1) ∧
    (∀ p : ℕ, p.Prime →
      |intersectionDegree 4 1 p| = 6 * (p : ℤ) ^ 3 + 2 * (p : ℤ) ^ 2 + 2 * p + 2) := by
  sorry

end OMA.S_mo_146190
