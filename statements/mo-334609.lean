import Mathlib

/-!
# Ricci-flat Kähler product forms, Schur complements, and uniqueness

Source: https://mathoverflow.net/q/334609 (question body: given a closed Kähler
manifold `Y` with `c_1(Y) = 0` and a Ricci-flat Kähler form `ω` on `ℂ^m × Y`
satisfying `A^{-1}(ω_{ℂ^m} + ω_Y) ≤ ω ≤ A(ω_{ℂ^m} + ω_Y)`, show there is a
unique Ricci-flat `ω_Y` and smooth `f` with `ω = ω_{ℂ^m} + ω_Y + df`, using
the decomposition `Λ^2(ℂ^m × Y) = Λ^2(ℂ^m) ⊕ Λ^1(ℂ^m) ⊗ Λ^1(Y) ⊕ Λ^2(Y)`).

Formalized results:
1. Uniform equivalence determinant and trace bounds: for any Hermitian matrix
   `H ∈ M_n(ℂ)` satisfying `A^{-1} ‖v‖^2 ≤ Re(v* H v) ≤ A ‖v‖^2` (`A ≥ 1`),
   every eigenvalue lies in `[A^{-1}, A]`, `A^{-n} ≤ Re(det H) ≤ A^n`, and
   `n A^{-1} ≤ Re(tr H) ≤ n A`.
2. Polynomial Liouville rigidity (why bounded metric coefficients on `ℝ^d`
   must be constant): any real affine-plus-quadratic function
   `u(x) = c + b ⬝ᵥ x + x ⬝ᵥ (Q x)` bounded both above and below on all of
   `ℝ^d` satisfies `b = 0` and `∀ x, x ⬝ᵥ (Q x) = 0`.
3. Exact block Schur-complement factorization for the product splitting
   `ℂ^m ⊕ ℂ^k` (`Λ^2(ℂ^m × Y)` model): for any Hermitian block matrix
   `H = [[A, B], [B*, D]]` with `A` invertible, letting `S = D - B* A⁻¹ B`,
   block triangular congruence gives `L * H * L* = [[A, 0], [0, S]]` and
   `det H = det A * det S`.
4. Fischer inequality and vanishing of cross terms `B = 0` in the Ricci-flat
   splitting: when `A` is Hermitian positive definite and `D = 1` with `H`
   positive definite, `det H ≤ det A` (i.e. `det S ≤ 1`), with equality
   `det H = det A` if and only if the mixed cross-term block `B = 0`!
   (Thus in normal coordinates where `det A = det D = 1` and `det H = 1`, the
   off-diagonal `Λ^1(ℂ^m) ⊗ Λ^1(Y)` component vanishes identically!)

Not formalized: global Künneth / Calabi-Yau / Yau's theorem existence of
`ω_Y` and smooth potential `f` on `ℂ^m × Y`.

Credit: @yhay81
-/

namespace OMA.S_mo_334609

/-- Complex Hermitian quadratic form `∑_{j,k} conj(v_j) H_{jk} v_k`. -/
def hermQ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ) : ℂ :=
  ∑ j : Fin n, ∑ k : Fin n, star (v j) * H j k * v k

/-- Squared Euclidean norm `∑ ‖v_j‖^2` on `ℂ^n`. -/
def cNormSq (n : ℕ) (v : Fin n → ℂ) : ℝ :=
  ∑ j : Fin n, Complex.normSq (v j)

/-- Block Hermitian matrix `[[A, B], [B*, D]]` on `Fin m ⊕ Fin k`. -/
def blockHerm (m k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin k) ℂ)
    (D : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ :=
  Matrix.fromBlocks A B B.conjTranspose D

/-- Lower unitriangular block congruence matrix `[[1, 0], [-B* A⁻¹, 1]]`. -/
noncomputable def blockLower (m k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin k) ℂ) :
    Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℂ :=
  Matrix.fromBlocks 1 0 (-(B.conjTranspose * A⁻¹)) 1

/-- Uniform equivalence bounds, quadratic Liouville theorem, Schur complement
factorization, and Fischer equality characterization `B = 0`. -/
theorem main : (∀ (n : ℕ) (H : Matrix (Fin n) (Fin n) ℂ) (A : ℝ), H.IsHermitian → 1 ≤ A → (∀ v : Fin n → ℂ, A⁻¹ * cNormSq n v ≤ (hermQ n H v).re) → (∀ v : Fin n → ℂ, (hermQ n H v).re ≤ A * cNormSq n v) → A⁻¹ ^ n ≤ H.det.re ∧ H.det.re ≤ A ^ n ∧ (n : ℝ) * A⁻¹ ≤ H.trace.re ∧ H.trace.re ≤ (n : ℝ) * A) ∧ (∀ (d : ℕ) (c L U : ℝ) (b : Fin d → ℝ) (Q : Matrix (Fin d) (Fin d) ℝ), (∀ x : Fin d → ℝ, L ≤ c + dotProduct b x + dotProduct x (Matrix.mulVec Q x) ∧ c + dotProduct b x + dotProduct x (Matrix.mulVec Q x) ≤ U) → b = 0 ∧ ∀ x : Fin d → ℝ, dotProduct x (Matrix.mulVec Q x) = 0) ∧ (∀ (m k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin k) ℂ) (D : Matrix (Fin k) (Fin k) ℂ), A.IsHermitian → IsUnit A.det → blockLower m k A B * blockHerm m k A B D * (blockLower m k A B).conjTranspose = Matrix.fromBlocks A 0 0 (D - B.conjTranspose * A⁻¹ * B) ∧ (blockHerm m k A B D).det = A.det * (D - B.conjTranspose * A⁻¹ * B).det) ∧ (∀ (m k : ℕ) (A : Matrix (Fin m) (Fin m) ℂ) (B : Matrix (Fin m) (Fin k) ℂ), A.IsHermitian → (∀ u : Fin m → ℂ, u ≠ 0 → 0 < (hermQ m A u).re) → (∀ w : Fin m ⊕ Fin k → ℂ, w ≠ 0 → 0 < (∑ i, ∑ j, star (w i) * blockHerm m k A B 1 i j * w j).re) → (blockHerm m k A B 1).det.re ≤ A.det.re ∧ ((blockHerm m k A B 1).det = A.det ↔ B = 0)) := by sorry

end OMA.S_mo_334609
