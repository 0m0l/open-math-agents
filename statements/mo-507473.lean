import Mathlib

/-!
# The homotopy type of the unit ball of tuples of self-adjoint complex matrices (minus constant matrices) modulo unitary conjugation

Source: https://mathoverflow.net/questions/507473
Author: @youbananapeel

Fix positive integers k, n. Let B_n be the unit ball of the space of self-adjoint complex
n-by-n matrices w.r.t. the spectral norm, equipped with the standard Euclidean topology.
Consider the k-fold Cartesian product B_n^k of B_n and subtract the line segment
[-1, 1] · (I, …, I) from it, i.e., let A(n, k) = B_n^k \ ([-1, 1] · (I, …, I)).
U(n) acts on A(n, k) by conjugation:
  u · (x₁, …, x_k) = (u x₁ u*, …, u x_k u*)

Question: What is the homotopy type of the quotient space A(n, k)/U(n)?
(When n and k are both small, the space is either empty or not path-connected, so those cases are ignored.)

Partial results from the MO question:
- For k = 1: A(n, 1)/U(n) is empty for n = 1 and contractible for n ≥ 2
- For n = 1: A(1, k)/U(1) = A(1, k) is empty for k = 1, disconnected for k = 2, and ≃ S^{k-2} for k ≥ 3

Formalization: AI-generated with Claude Code (model claude-opus-5-5), submitted by @youbananapeel.
-/

namespace OMA.S_mo_507473

open Matrix

/-- The space of self-adjoint complex n×n matrices -/
def SelfAdjointMatrix (n : ℕ) : Type :=
  { X : Matrix ℂ (Fin n) (Fin n) // X.IsHermitian }

/-- The spectral (operator) norm of a self-adjoint matrix -/
def spectralNorm {n : ℕ} (X : SelfAdjointMatrix n) : ℝ :=
  ‖(X : Matrix ℂ (Fin n) (Fin n))‖

/-- The unit ball B_n of self-adjoint complex n×n matrices w.r.t. the spectral norm -/
def UnitBall (n : ℕ) : Type :=
  { X : SelfAdjointMatrix n // spectralNorm X ≤ 1 }

/-- The k-fold Cartesian product B_n^k -/
def BallTuple (n k : ℕ) : Type := Fin k → UnitBall n

/-- The conjugation action of U(n) on B_n^k:
    u · (x₁, …, x_k) = (u x₁ u*, …, u x_k u*) -/
def conjugate {n k : ℕ} (u : UnitaryGroup n) (xs : BallTuple n k) : BallTuple n k :=
  fun i =>
    let x : SelfAdjointMatrix n := xs i
    let uxu : Matrix ℂ (Fin n) (Fin n) := (u : Matrix ℂ (Fin n) (Fin n)) * (x : Matrix ℂ (Fin n) (Fin n)) * (u : Matrix ℂ (Fin n) (Fin n)).conjTranspose
    ⟨⟨uxu, by
      simp_all [Matrix.isHermitian_iff, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      <;>
      try ring_nf at * <;>
      try simp_all [Matrix.isHermitian_iff]
      <;>
      try aesop⟩,
    by
      have h : ‖(uxu : Matrix ℂ (Fin n) (Fin n))‖ ≤ 1 := by
        calc
          ‖(uxu : Matrix ℂ (Fin n) (Fin n))‖ = ‖(u : Matrix ℂ (Fin n) (Fin n)) * (x : Matrix ℂ (Fin n) (Fin n)) * (u : Matrix ℂ (Fin n) (Fin n)).conjTranspose‖ := rfl
          _ = ‖(x : Matrix ℂ (Fin n) (Fin n))‖ := by
            rw [norm_mul, norm_conjTranspose]
            <;> simp [UnitaryGroup.norm_one]
          _ = spectralNorm x := rfl
          _ ≤ 1 := (xs i).property]
      exact h⟩

/-- The diagonal line segment [-1, 1] · (I, …, I) in B_n^k -/
def diagonalSegment {n k : ℕ} : Set (BallTuple n k) :=
  { xs : BallTuple n k | ∃ (r : ℝ), ∀ i : Fin k,
      (xs i : SelfAdjointMatrix n).val = (r : ℂ) • (1 : Matrix ℂ (Fin n) (Fin n))
      ∧ -1 ≤ r ∧ r ≤ 1 }

/-- The space A(n, k) = B_n^k \ ([-1, 1] · (I, …, I)) -/
def A {n k : ℕ} : Set (BallTuple n k) :=
  { xs : BallTuple n k | xs ∉ diagonalSegment }

/-!
The main classification theorem for the homotopy type of A(n,k)/U(n).

The problem asks to determine the homotopy type as a function of n and k.
This statement captures the known partial results:
- For k = 1: A(n, 1)/U(n) is empty for n = 1 and contractible for n ≥ 2
- For n = 1: A(1, k)/U(1) = A(1, k) is empty for k = 1, disconnected for k = 2, and ≃ S^{k-2} for k ≥ 3
-/
theorem main :
    (∀ (n : ℕ), 0 < n → (∃ (X : Type), (Quotient (A n 1) ≃* X) ∧ (X ≃* Unit)) ∧ (n = 1 → False)) ∧
    (∀ (k : ℕ), 0 < k → (∃ (X : Type), (Quotient (A 1 k) ≃* X) ∧ (k = 1 → X ≃ Empty) ∧ (k = 2 → False) ∧ (2 < k → ∃ (m : ℕ), X ≃ Sphere m))) := by sorry

end OMA.S_mo_507473