import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Gershgorin

/-!
# A Schatten 1-norm bound for a two-site average

Source: https://mathoverflow.net/questions/261796

The average is unchanged upon replacing A by the mean of A and its
conjugate by the two-factor swap. The largest absolute row sum of that
mean bounds every absolute eigenvalue of the average. Multiplication by
the tensor-space dimension therefore bounds the Schatten 1-norm.
A traceless matrix on a nonzero space cannot have identity partial trace.
-/

namespace OMA.S_mo_261796

open Matrix

abbrev Sites (m : ℕ) := {p : Fin m × Fin m // p.1 ≠ p.2}

def flip {d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  A.submatrix Prod.swap Prod.swap

noncomputable def sym {d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :=
  (2 : ℂ)⁻¹ • (A + flip A)

def lift {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (p : Sites m) :
    Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ := fun x y =>
  if ∀ k, k ≠ p.val.1 → k ≠ p.val.2 → x k = y k then
    A (x p.val.1, x p.val.2) (y p.val.1, y p.val.2)
  else 0

noncomputable def average {m d : ℕ} (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) :
    Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ :=
  (Fintype.card (Sites m) : ℂ)⁻¹ • ∑ p : Sites m, lift A p

theorem main : ∀ (m d : ℕ) (A : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ),
    2 ≤ m → 0 < d → A.IsHermitian → A.trace = 0 →
    average (m := m) A = average (sym A) ∧
    (∃ h : (average (m := m) A).IsHermitian,
      ∀ R : ℝ, (∀ i, ∑ j, ‖sym A i j‖ ≤ R) →
        (∑ k, |h.eigenvalues k|) ≤ (d : ℝ)^m * R) ∧
    ¬ (∀ i j : Fin d, (∑ k : Fin d, A (i,k) (j,k)) = if i = j then 1 else 0) ∧
    ¬ (∀ i j : Fin d, (∑ k : Fin d, A (k,i) (k,j)) = if i = j then 1 else 0) := by
  sorry

end OMA.S_mo_261796
