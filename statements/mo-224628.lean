import Mathlib

/-!
# Algebraic Obstructions to Recovering a Riemannian Metric from the Mixed Ricci Tensor

Source: https://mathoverflow.net/questions/224628

Given a `(1, 1)`-tensor field `R^i_j` (a candidate mixed Ricci tensor), the zeroth-order
necessary condition for a Riemannian metric `g_{ij}` to have mixed Ricci tensor `R^i_j` is
that the lowered `(0, 2)`-tensor `g_{ik} R^k_j` be symmetric (at every point).

As noted in the question and Robert Bryant's comment, this zeroth-order system already
imposes strong algebraic obstructions on `R` as an endomorphism of the tangent space:
1. If there exists a symmetric positive-definite matrix `g` such that `g * R` is symmetric,
   then `R` has no nontrivial real Jordan blocks (`(R - λ I)^2 v = 0 → (R - λ I) v = 0`)
   and no non-real eigenvalues (`((R - a I)^2 + b^2 I) v = 0` with `b ≠ 0` implies `v = 0`).
2. Conversely, every `ℝ`-diagonalizable endomorphism `R` admits a symmetric positive-definite
   metric `g` making `g * R` symmetric.
3. Consequently, in every dimension `n ≥ 2`, there exist endomorphisms `R` admitting no
   symmetric positive-definite metric `g` such that `g * R` is symmetric.
-/

namespace OMA.S_mo_224628

/-- A real `n × n` matrix `g` is a Riemannian metric at a point (symmetric positive-definite). -/
def IsRiemannianMetric {n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  g.IsSymm ∧ ∀ v : Fin n → ℝ, v ≠ 0 → 0 < dotProduct v (g.mulVec v)

/-- `g` lowers the `(1, 1)`-tensor `R` to a symmetric `(0, 2)`-tensor `g * R`. -/
def CompatibleMetric {n : ℕ} (R g : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsRiemannianMetric g ∧ (g * R).IsSymm

theorem main :
    (∀ (n : ℕ) (R g : Matrix (Fin n) (Fin n) ℝ),
      CompatibleMetric R g →
      (∀ (μ : ℝ) (v : Fin n → ℝ),
        ((R - μ • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2).mulVec v = 0 →
        (R - μ • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v = 0) ∧
      (∀ (a b : ℝ) (v : Fin n → ℝ),
        b ≠ 0 →
        (((R - a • (1 : Matrix (Fin n) (Fin n) ℝ)) ^ 2 +
          (b ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec v = 0) →
        v = 0)) ∧
    (∀ (n : ℕ) (R : Matrix (Fin n) (Fin n) ℝ),
      (∃ (P : (Matrix (Fin n) (Fin n) ℝ)ˣ) (d : Fin n → ℝ),
        P.val * R * P⁻¹.val = Matrix.diagonal d) →
      ∃ g : Matrix (Fin n) (Fin n) ℝ, CompatibleMetric R g) ∧
    (∀ n : ℕ, 2 ≤ n →
      ∃ R : Matrix (Fin n) (Fin n) ℝ, ∀ g : Matrix (Fin n) (Fin n) ℝ, ¬ CompatibleMetric R g) := by
  sorry

end OMA.S_mo_224628
