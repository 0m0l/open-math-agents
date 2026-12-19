import Mathlib

/-!
# The Gram–Schmidt map from GL(n,ℝ) to O(n) is not a Riemannian submersion
Source: https://mathoverflow.net/questions/326228

The asker equips GL(n,ℝ) and O(n) with the left-invariant Riemannian metrics that equal the
Frobenius inner product tr(A Bᵀ) at the identity, and asks whether the Gram–Schmidt map
f : GL(n,ℝ) → O(n) (Gram–Schmidt applied to the columns of a matrix) is a Riemannian
submersion; if not, whether the metrics can be changed so that it becomes one.

Claim (n ≥ 2).  It is not.  More strongly: keeping the left-invariant metric on GL(n,ℝ),
no Riemannian metric whatsoever on O(n) makes f a Riemannian submersion, so any change of
metrics that works must change the metric on GL(n,ℝ).  The obstruction already appears at the
diagonal matrices diag(1,t,1,…,1): there f takes the value 1, the differential sends the
matrix unit E₁₀ to the fixed nonzero tangent vector E₁₀ - E₀₁ at 1, while the left-invariant
length of E₁₀ is 1/t, which tends to 0 as t grows; but the differential of a Riemannian
submersion never increases lengths.

Formalization.  Matrices are functions Fin n → Fin n → ℝ.  `gs A` is the matrix whose j-th
column is Mathlib's normalized Gram–Schmidt vector `gramSchmidtNormed` number j of the columns of
A.  The metric on GL(n,ℝ) at A is `gl A X Y = Σ_{i,j} (A⁻¹X)_{ij} (A⁻¹Y)_{ij}`, the
left-invariant metric equal to tr(X Yᵀ) at the identity; the same formula on O(n) is the
asker's left-invariant metric there.  The isometry condition of a Riemannian submersion is
`IsoOnHorizontal h`: at every invertible A, f is differentiable and its differential preserves
the squared length of every horizontal vector (a vector `gl A`-orthogonal to the kernel of the
differential), the squared length on O(n) being measured by `h`.  Surjectivity of the
differential is not required, which only strengthens the negative answer.  In the second
conjunct `h` is any function that is positive on nonzero tangent vectors V of O(n) at Q
(Qᵀ V + Vᵀ Q = 0); bilinearity, symmetry and smoothness are not assumed, so every Riemannian
metric on O(n) is covered.
-/

namespace OMA.S_mo_326228

/-- The columns of a square matrix, as vectors of Euclidean space. -/
noncomputable def cols {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n → EuclideanSpace ℝ (Fin n) :=
  fun j => WithLp.toLp 2 (fun i => A i j)

/-- The Gram–Schmidt map: column j of `gs A` is the normalized Gram–Schmidt vector number j of
the columns of `A`. -/
noncomputable def gs {n : ℕ} (A : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun i j => InnerProductSpace.gramSchmidtNormed ℝ (cols A) j i

/-- The left-invariant metric at `A` that equals the Frobenius inner product at the identity:
`gl A X Y = tr((A⁻¹X)(A⁻¹Y)ᵀ)`. -/
noncomputable def gl {n : ℕ} (A X Y : Fin n → Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, ((Matrix.of A)⁻¹ * Matrix.of X) i j * ((Matrix.of A)⁻¹ * Matrix.of Y) i j

/-- The isometry-on-horizontal-vectors condition of a Riemannian submersion from
(GL(n,ℝ), `gl`) to O(n) whose squared lengths are measured by `h`. -/
def IsoOnHorizontal {n : ℕ}
    (h : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ) : Prop :=
  ∀ A : Fin n → Fin n → ℝ, (Matrix.of A).det ≠ 0 →
    DifferentiableAt ℝ gs A ∧
    ∀ X : Fin n → Fin n → ℝ, (∀ Y, fderiv ℝ gs A Y = 0 → gl A X Y = 0) →
      h (gs A) (fderiv ℝ gs A X) (fderiv ℝ gs A X) = gl A X X

theorem main : ∀ n : ℕ, 2 ≤ n →
    ¬ IsoOnHorizontal (n := n) gl ∧
    ∀ h : (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → (Fin n → Fin n → ℝ) → ℝ,
      (∀ Q V : Fin n → Fin n → ℝ, (Matrix.of Q).transpose * Matrix.of Q = 1 →
        (Matrix.of Q).transpose * Matrix.of V + (Matrix.of V).transpose * Matrix.of Q = 0 → V ≠ 0 →
        0 < h Q V V) →
      ¬ IsoOnHorizontal h := by
  sorry

end OMA.S_mo_326228
