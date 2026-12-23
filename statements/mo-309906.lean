import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Angle-independent real eigenvectors of sums of SO(3) and SO(n) rotation matrices

Source: https://mathoverflow.net/questions/309906

Given two 3D rotations `A(α)` and `B(β)` in `SO(3)` by angles `α` and `β` about fixed unit axes
`a` and `b`, the question asks when the sum `A(α) + B(β)` has a nonzero real eigenvector that is
independent of `α` and `β`, whether commuting (`[A(α), B(β)] = 0`) is the only such case, and
what happens for general `SO(n)` elements.

We formalize both parts:
1. In `SO(3)`, using Rodrigues' rotation formula `rodrigues a θ`, `rodrigues a θ` lies in `SO(3)`
   for every unit axis `a` and angle `θ`, and `rodrigues a α + rodrigues b β` admits a nonzero real
   eigenvector independent of `α, β` if and only if `rodrigues a α` and `rodrigues b β` commute
   for all `α, β`, which holds if and only if the axes are parallel (`b = a ∨ b = -a`).
2. In `SO(n)` for every `n ≥ 4`, commuting is no longer necessary: there exist two one-parameter
   rotation subgroups `A, B : ℝ → SO(n)` that do not commute, yet `A(α) + B(β)` admits a nonzero
   real eigenvector independent of `α` and `β`.
-/

open scoped Matrix

namespace OMA.S_mo_309906

/-- The 3×3 skew-symmetric matrix `K(a)` representing the cross product `v ↦ a × v`. -/
def skew3 (a : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -a 2, a 1;
     a 2, 0, -a 0;
     -a 1, a 0, 0]

/-- Rodrigues' rotation matrix in `ℝ³` for rotation by angle `θ` about a unit axis `a`. -/
noncomputable def rodrigues (a : Fin 3 → ℝ) (θ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Real.cos θ • (1 : Matrix (Fin 3) (Fin 3) ℝ) +
    (1 - Real.cos θ) • Matrix.vecMulVec a a +
    Real.sin θ • skew3 a

/-- Membership predicate for the special orthogonal group `SO(n)`: orthogonal with determinant `1`. -/
def IsSO {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ M.det = 1

theorem main :
    (∀ (a b : Fin 3 → ℝ), dotProduct a a = 1 → dotProduct b b = 1 →
      (∀ θ : ℝ, IsSO (rodrigues a θ)) ∧
      ((∃ v : Fin 3 → ℝ, v ≠ 0 ∧ ∀ α β : ℝ, ∃ lam : ℝ,
          (rodrigues a α + rodrigues b β) *ᵥ v = lam • v) ↔
        (∀ α β : ℝ, rodrigues a α * rodrigues b β = rodrigues b β * rodrigues a α)) ∧
      ((∀ α β : ℝ, rodrigues a α * rodrigues b β = rodrigues b β * rodrigues a α) ↔
        (b = a ∨ b = -a))) ∧
    (∀ n : ℕ, 4 ≤ n →
      ∃ (A B : ℝ → Matrix (Fin n) (Fin n) ℝ),
        (∀ θ, IsSO (A θ) ∧ IsSO (B θ)) ∧
        (A 0 = 1 ∧ ∀ α α', A (α + α') = A α * A α') ∧
        (B 0 = 1 ∧ ∀ β β', B (β + β') = B β * B β') ∧
        (∃ α β, A α * B β ≠ B β * A α) ∧
        (∃ v : Fin n → ℝ, v ≠ 0 ∧ ∀ α β : ℝ, ∃ lam : ℝ, (A α + B β) *ᵥ v = lam • v)) := by
  sorry

end OMA.S_mo_309906
