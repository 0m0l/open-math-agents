import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Real.Basic

/-!
# Determination of the finite eigenvalue law of a block tridiagonal matrix

https://mathoverflow.net/questions/352230

For the finite-size question, we ask whether the specified block dimensions,
zero entry means and block variances determine the averaged eigenvalue law.
Finite uniform sample spaces already suffice to test this determination.
-/

namespace OMA.S_mo_352230

open Matrix Polynomial

noncomputable def average {s : ℕ} (f : Fin s → ℝ) : ℝ :=
  (∑ a, f a) / s

def blockTridiagonal {k n : ℕ} (block : Fin n → Fin (k + 2))
    (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  M.IsSymm ∧ ∀ i j, (block i).val + 1 ≠ (block j).val →
    (block j).val + 1 ≠ (block i).val → M i j = 0

def hasMoments {k n s : ℕ} (block : Fin n → Fin (k + 2))
    (variance : Fin (k + 2) → ℝ) (M : Fin s → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  (∀ a, blockTridiagonal block (M a)) ∧
  ∀ i j, (block i).val + 1 = (block j).val →
    average (fun a => M a i j) = 0 ∧ average (fun a => M a i j ^ 2) = variance (block i)

noncomputable def spectralMass {n s : ℕ} (M : Fin s → Matrix (Fin n) (Fin n) ℝ)
    (x : ℝ) : ℝ :=
  average (fun a => ((M a).charpoly.rootMultiplicity x : ℝ) / n)

theorem main :
    ∀ (k n s t : ℕ), 0 < s → 0 < t →
      ∀ (block : Fin n → Fin (k + 2)), Function.Surjective block →
        ∀ (variance : Fin (k + 2) → ℝ)
          (M : Fin s → Matrix (Fin n) (Fin n) ℝ)
          (N : Fin t → Matrix (Fin n) (Fin n) ℝ),
          hasMoments block variance M → hasMoments block variance N →
            ∀ x : ℝ, spectralMass M x = spectralMass N x := by
  sorry

end OMA.S_mo_352230
