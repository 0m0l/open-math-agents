import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Even isotropic lattices with trivial real spinor norm

Source: https://mathoverflow.net/questions/166201
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

We encode the lattice by its Gram matrix in an integral basis. The real spinor
norm uses the source's sign convention, in which reflection in a positive
vector has sign -1. By Cartan–Dieudonné a real isometry is a product of
reflections, and the sign of the product of the negated squared lengths
computes its spinor norm.
-/

namespace OMA.S_mo_166201

open Matrix

/-- Scalar extension of an integral matrix to the reals. -/
def realMatrix {d : ℕ} (B : Matrix (Fin d) (Fin d) ℤ) :
    Matrix (Fin d) (Fin d) ℝ :=
  B.map (fun x => (x : ℝ))

/-- The diagonal real Gram matrix of signature (2,n). -/
def signatureMatrix (n : ℕ) : Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ :=
  Matrix.diagonal fun i => if i.val < 2 then 1 else -1

/-- Squared length in the indicated Gram matrix. -/
def squaredLength {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ (B *ᵥ v)

/-- Matrix of the reflection through the orthogonal complement of an anisotropic vector. -/
noncomputable def reflection {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 / squaredLength B v) • Matrix.vecMulVec v (B *ᵥ v)

/-- Positive spinor norm expressed by a factorization into real reflections. -/
def TrivialSpinorNorm {d : ℕ} (B A : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∃ vs : List (Fin d → ℝ),
    (∀ v ∈ vs, squaredLength B v ≠ 0) ∧
    (vs.map (reflection B)).prod = A ∧
    0 < (vs.map (fun v => -squaredLength B v)).prod

theorem main :
    ∃ (n : ℕ) (B : Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ),
      1 ≤ n ∧ n ≤ 9 ∧ B.transpose = B ∧
      (∀ i, Even (B i i)) ∧
      (∃ P : (Matrix (Fin (2 + n)) (Fin (2 + n)) ℝ)ˣ,
        (P : Matrix _ _ ℝ).transpose * realMatrix B * (P : Matrix _ _ ℝ) = signatureMatrix n) ∧
      (∃ v : Fin (2 + n) → ℤ, v ≠ 0 ∧ v ⬝ᵥ (B *ᵥ v) = 0) ∧
      (∀ A : (Matrix (Fin (2 + n)) (Fin (2 + n)) ℤ)ˣ,
        (A : Matrix _ _ ℤ).transpose * B * (A : Matrix _ _ ℤ) = B →
        TrivialSpinorNorm (realMatrix B) (realMatrix A)) := by
  sorry

end OMA.S_mo_166201
