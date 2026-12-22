import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.Localization.Away.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Dimension of an induced comodule

Source: https://mathoverflow.net/questions/74424

The coordinate superalgebras are the complex ones in Section 3 of Hüffmann's paper.
`EvenCoordinates` is the polynomial ring in the two even matrix blocks with the product
of their determinants inverted. The comultiplication and counit are pullbacks along
matrix multiplication and evaluation at the pair of identity matrices.

The full coordinate algebra is written in the coordinates of the factorization
`(A, B; C, D) = diag(A, D) * (1, ξ; η, 1)`, where `ξ = A⁻¹ B` and `η = D⁻¹ C`.
The inverse change of coordinates is `B = A ξ` and `C = D η`. Both changes are
invertible linear substitutions of the odd generators over the localized even ring,
so the normalized odd coordinates freely generate the same exterior algebra.
Left multiplication by a block diagonal matrix multiplies the first factor and fixes
the second factor. The left coaction `(π ⊗ id) Δ` in these coordinates is therefore
comultiplication in the even factor.
The defining cotensor equation is expressed using the tensor product associator.
The coefficient formula requires no choice of basis of the comodule. Its
basis-free form is to tensor the right coaction with the identity of the exterior
algebra. An element of `W ⊗ OddCoordinates` is the tuple of exterior polynomials `F`
in the question, in any basis of `W`.
-/

namespace OMA.S_mo_74424

open scoped TensorProduct

noncomputable section

abbrev EvenIndex (m n : ℕ) := (Fin m × Fin m) ⊕ (Fin n × Fin n)
abbrev EvenPolynomials (m n : ℕ) := MvPolynomial (EvenIndex m n) ℂ

def polynomialA (m n : ℕ) : Matrix (Fin m) (Fin m) (EvenPolynomials m n) :=
  fun i j => MvPolynomial.X (.inl (i, j))

def polynomialD (m n : ℕ) : Matrix (Fin n) (Fin n) (EvenPolynomials m n) :=
  fun i j => MvPolynomial.X (.inr (i, j))

def denominator (m n : ℕ) : EvenPolynomials m n :=
  (polynomialA m n).det * (polynomialD m n).det

abbrev EvenCoordinates (m n : ℕ) := Localization.Away (denominator m n)

def evenA (m n : ℕ) : Matrix (Fin m) (Fin m) (EvenCoordinates m n) :=
  (algebraMap (EvenPolynomials m n) (EvenCoordinates m n)).mapMatrix (polynomialA m n)

def evenD (m n : ℕ) : Matrix (Fin n) (Fin n) (EvenCoordinates m n) :=
  (algebraMap (EvenPolynomials m n) (EvenCoordinates m n)).mapMatrix (polynomialD m n)

section EvenCoordinates

variable {m n : ℕ} {S : Type*} [CommRing S] [Algebra ℂ S]

def evalPolynomials (a : Matrix (Fin m) (Fin m) S) (d : Matrix (Fin n) (Fin n) S) :
    EvenPolynomials m n →ₐ[ℂ] S :=
  MvPolynomial.aeval (Sum.elim (fun ij => a ij.1 ij.2) (fun ij => d ij.1 ij.2))

/-- Evaluate the two universal invertible matrices at a pair of invertible matrices. -/
def evalEven (a : Matrix (Fin m) (Fin m) S) (d : Matrix (Fin n) (Fin n) S)
    (ha : IsUnit a.det) (hd : IsUnit d.det) : EvenCoordinates m n →ₐ[ℂ] S :=
  IsLocalization.Away.liftAlgHom (denominator m n) (f := evalPolynomials a d) <| by
    suffices evalPolynomials a d (denominator m n) = a.det * d.det by
      rw [this]
      exact ha.mul hd
    have hA : (evalPolynomials a d).mapMatrix (polynomialA m n) = a := by
      ext i j
      simp [polynomialA, evalPolynomials]
    have hD : (evalPolynomials a d).mapMatrix (polynomialD m n) = d := by
      ext i j
      simp [polynomialD, evalPolynomials]
    simp only [denominator, map_mul, AlgHom.map_det, hA, hD]

end EvenCoordinates

variable (m n : ℕ)

private abbrev leftEven : EvenCoordinates m n →ₐ[ℂ]
    EvenCoordinates m n ⊗[ℂ] EvenCoordinates m n := Algebra.TensorProduct.includeLeft

private abbrev rightEven : EvenCoordinates m n →ₐ[ℂ]
    EvenCoordinates m n ⊗[ℂ] EvenCoordinates m n := Algebra.TensorProduct.includeRight

/-- The comultiplication on the coordinate ring of the block diagonal subgroup. -/
def evenComul : EvenCoordinates m n →ₐ[ℂ] EvenCoordinates m n ⊗[ℂ] EvenCoordinates m n := by
  have h : IsUnit ((evenA m n).det * (evenD m n).det) := by
    have h := IsLocalization.Away.algebraMap_isUnit (S := EvenCoordinates m n) (denominator m n)
    simp only [denominator, map_mul, RingHom.map_det] at h
    exact h
  have ha := isUnit_of_mul_isUnit_left h
  have hd := isUnit_of_mul_isUnit_right h
  refine evalEven ((leftEven m n).mapMatrix (evenA m n) * (rightEven m n).mapMatrix (evenA m n))
    ((leftEven m n).mapMatrix (evenD m n) * (rightEven m n).mapMatrix (evenD m n)) ?_ ?_
  · rw [Matrix.det_mul, ← AlgHom.map_det, ← AlgHom.map_det]
    exact (ha.map (leftEven m n)).mul (ha.map (rightEven m n))
  · rw [Matrix.det_mul, ← AlgHom.map_det, ← AlgHom.map_det]
    exact (hd.map (leftEven m n)).mul (hd.map (rightEven m n))

/-- The counit evaluates a function at the pair of identity matrices. -/
def evenCounit : EvenCoordinates m n →ₐ[ℂ] ℂ :=
  evalEven (m := m) (n := n) 1 1 (by simp) (by simp)

abbrev OddIndex (m n : ℕ) := (Fin m × Fin n) ⊕ (Fin n × Fin m)
abbrev OddCoordinates (m n : ℕ) := ExteriorAlgebra ℂ (OddIndex m n → ℂ)
abbrev SuperCoordinates (m n : ℕ) := EvenCoordinates m n ⊗[ℂ] OddCoordinates m n

/-- The left coaction by the block diagonal subgroup, in normalized odd coordinates. -/
def leftCoact : SuperCoordinates m n →ₗ[ℂ] EvenCoordinates m n ⊗[ℂ] SuperCoordinates m n :=
  (TensorProduct.assoc ℂ (EvenCoordinates m n) (EvenCoordinates m n)
    (OddCoordinates m n)).toLinearMap.comp ((evenComul m n).toLinearMap.rTensor (OddCoordinates m n))

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- A right comodule over the coordinate coalgebra of the block diagonal subgroup. -/
structure RightComodule (W : Type*) [AddCommGroup W] [Module ℂ W] where
  coact : W →ₗ[ℂ] W ⊗[ℂ] EvenCoordinates m n
  coassoc : ∀ w,
    TensorProduct.assoc ℂ W (EvenCoordinates m n) (EvenCoordinates m n)
        (coact.rTensor (EvenCoordinates m n) (coact w)) =
      (evenComul m n).toLinearMap.lTensor W (coact w)
  counit : ∀ w, TensorProduct.rid ℂ W ((evenCounit m n).toLinearMap.lTensor W (coact w)) = w

/-- The induced comodule is the cotensor product, realized as an equalizer subspace. -/
def induced (β : RightComodule m n W) : Submodule ℂ (W ⊗[ℂ] SuperCoordinates m n) :=
  LinearMap.ker
    ((TensorProduct.assoc ℂ W (EvenCoordinates m n) (SuperCoordinates m n)).toLinearMap.comp
        (β.coact.rTensor (SuperCoordinates m n)) - (leftCoact m n).lTensor W)

/-- The coefficient formula sends the exterior polynomials to the associated induced element. -/
def extend (β : RightComodule m n W) : W ⊗[ℂ] OddCoordinates m n →ₗ[ℂ]
    W ⊗[ℂ] SuperCoordinates m n :=
  (TensorProduct.assoc ℂ W (EvenCoordinates m n) (OddCoordinates m n)).toLinearMap.comp
    (β.coact.rTensor (OddCoordinates m n))

/-- The coefficient formula gives a unique solution for each tuple of exterior polynomials,
and every solution is obtained this way. The induced dimension is `2^(2*m*n) * dim W`. -/
theorem main :
    ∀ (m n : ℕ) (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W],
      ∀ β : RightComodule m n W,
        (∀ x : W ⊗[ℂ] SuperCoordinates m n,
          x ∈ induced m n β ↔ ∃! F : W ⊗[ℂ] OddCoordinates m n, extend m n β F = x) ∧
        Module.finrank ℂ (induced m n β) = 2 ^ (2 * m * n) * Module.finrank ℂ W := by
  sorry

end

end OMA.S_mo_74424
