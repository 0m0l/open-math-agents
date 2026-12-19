import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Formalization of `mo-176033`: Space of Reduced Positive Definite Quadratic Forms

We formalize the cone `IsPosDef` of positive definite symmetric `n × n` real matrices and its
right congruence action by `GL_n(ℤ)` / `SL_n(ℤ)`, the Minkowski reduction domain
`IsMinkowskiReduced` in arbitrary dimension `n`, its convex-cone geometry and diagonal/off-diagonal
bounds, the complete `n = 2` Lagrange–Gauss reduction theorem (exact characterization of `ℳ₂`,
`SL₂(ℤ)`-reduction existence for every positive definite binary form, and the sharp Hermite
inequality `3 a c ≤ 4 det` attained by the hexagonal `A₂` form), and Minkowski's dimension-5
combinatorial explosion obstruction: an explicit positive definite `5 × 5` matrix satisfying every
ternary `{-1, 0, 1}⁵` Minkowski inequality that nevertheless fails Minkowski reduction at a
primitive vector with coordinate `±2`.
-/

namespace OMA.S_mo_176033

/-- The quadratic form `xᵀ A x` associated to a real `n × n` matrix `A`. -/
def quadForm {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ) : ℝ :=
  dotProduct x (A.mulVec x)

/-- `A` is a positive definite symmetric `n × n` real matrix. -/
def IsPosDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A.transpose = A ∧ ∀ x : Fin n → ℝ, x ≠ 0 → 0 < quadForm A x

/-- Right congruence action `A ↦ Uᵀ A U` of an integer matrix `U` on real `n × n` matrices. -/
def congrAct {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (U.map Int.cast).transpose * A * (U.map Int.cast)

/-- An integer vector `v : Fin n → ℤ` is tail-primitive at index `k` if its tail coordinates
`(v_k, ..., v_{n-1})` generate `ℤ` (equivalently `gcd(v_k, ..., v_{n-1}) = 1`). -/
def IsTailPrimitive {n : ℕ} (k : Fin n) (v : Fin n → ℤ) : Prop :=
  ∃ w : Fin n → ℤ, (∑ j : Fin n, if k ≤ j then w j * v j else 0) = 1

/-- Minkowski's reduction domain `ℳ_n`: `A` is positive definite, satisfies `A_{k,k} ≤ Q_A(v)` for
every `k` and every tail-primitive `v`, and satisfies the superdiagonal sign normalization
`A_{k, k+1} ≥ 0`. -/
def IsMinkowskiReduced {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsPosDef A ∧
  (∀ (k : Fin n) (v : Fin n → ℤ), IsTailPrimitive k v →
    A k k ≤ quadForm A (fun i => (v i : ℝ))) ∧
  (∀ (k : Fin n) (hk : k.1 + 1 < n), 0 ≤ A k ⟨k.1 + 1, hk⟩)

theorem main :
    -- Part 1: Positive definite cone `𝒫_n` and `GL_n(ℤ)`-invariance of `IsPosDef` and `det`
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
        0 < c → IsPosDef A → IsPosDef (c • A)) ∧
     (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
        IsPosDef A → IsPosDef B → IsPosDef (A + B)) ∧
     (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (U : Matrix (Fin n) (Fin n) ℤ),
        IsPosDef A → (U.det = 1 ∨ U.det = -1) →
        IsPosDef (congrAct A U) ∧ (congrAct A U).det = A.det)) ∧
    -- Part 2: Minkowski reduction domain `ℳ_n` is a convex cone with ordered diagonal & off-diagonal bounds
    ((∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (c : ℝ),
        0 < c → IsMinkowskiReduced A → IsMinkowskiReduced (c • A)) ∧
     (∀ {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ),
        IsMinkowskiReduced A → IsMinkowskiReduced B → IsMinkowskiReduced (A + B)) ∧
     (∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ), IsMinkowskiReduced A →
        (∀ i : Fin n, 0 < A i i) ∧
        (∀ i j : Fin n, i ≤ j → A i i ≤ A j j) ∧
        (∀ i j : Fin n, i < j → -A i i ≤ 2 * A i j ∧ 2 * A i j ≤ A i i))) ∧
    -- Part 3: Complete `n = 2` Lagrange–Gauss reduction, exact `ℳ₂` characterization & sharp Hermite bound
    ((∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef A →
        (IsMinkowskiReduced A ↔ A 0 0 ≤ A 1 1 ∧ 0 ≤ 2 * A 0 1 ∧ 2 * A 0 1 ≤ A 0 0)) ∧
     (∀ A : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef A →
        ∃ U : Matrix (Fin 2) (Fin 2) ℤ, U.det = 1 ∧
          0 < congrAct A U 0 0 ∧ congrAct A U 0 0 ≤ congrAct A U 1 1 ∧
          -(congrAct A U 0 0) ≤ 2 * congrAct A U 0 1 ∧
          2 * congrAct A U 0 1 ≤ congrAct A U 0 0) ∧
     (∀ B : Matrix (Fin 2) (Fin 2) ℝ, IsPosDef B →
        B 0 0 ≤ B 1 1 → -(B 0 0) ≤ 2 * B 0 1 → 2 * B 0 1 ≤ B 0 0 →
        3 * (B 0 0 * B 1 1) ≤ 4 * B.det) ∧
     (∃ A : Matrix (Fin 2) (Fin 2) ℝ, IsMinkowskiReduced A ∧ 3 * (A 0 0 * A 1 1) = 4 * A.det)) ∧
    -- Part 4: Minkowski's dimension-5 obstruction (ternary `{-1, 0, 1}⁵` inequalities do not suffice)
    (∃ A : Matrix (Fin 5) (Fin 5) ℝ,
      IsPosDef A ∧
      (∀ (k : Fin 5) (hk : k.1 + 1 < 5), 0 ≤ A k ⟨k.1 + 1, hk⟩) ∧
      (∀ (k : Fin 5) (w : Fin 5 → ℤ),
        (∀ i : Fin 5, w i = -1 ∨ w i = 0 ∨ w i = 1) → IsTailPrimitive k w →
        A k k ≤ quadForm A (fun i => (w i : ℝ))) ∧
      ¬ IsMinkowskiReduced A) := by
  sorry

end OMA.S_mo_176033
