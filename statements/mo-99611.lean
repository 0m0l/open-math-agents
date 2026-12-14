import Mathlib

/-!
# A trace lower bound for eigen-decomposition perturbation

Source: https://mathoverflow.net/questions/99611

The final question asks for a lower bound on
`tr((A+B)ₖ * (Aₖ+B))` using only the available decompositions of `A`, `B`,
and `Aₖ+B`, without using spectral data of `A+B` in the bound.
The bound below is minus one quarter of the squared Frobenius norm of
the discarded part `A-Aₖ`. For a real symmetric matrix `E`, this squared
norm is `tr(E * E)`. In particular the bound needs only the known
decomposition of `A` and works irrespective of the rank disparity.

A spectral frame consists of an orthogonal eigenvector matrix and its
eigenvalues in non-increasing order. The frame of `A+B` in the theorem
specifies the target truncation, including the choice when there are ties.
The initial request for a tight upper bound on the full perturbation norm
is a separate question and is not asserted here.
-/

namespace OMA.S_mo_99611

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

def modal {n : ℕ} (U : Mat n) (d : Fin n → ℝ) : Mat n :=
  U * Matrix.diagonal d * U.transpose

def head {n : ℕ} (k : ℕ) (d : Fin n → ℝ) (i : Fin n) : ℝ :=
  if i.val < k then d i else 0

theorem main :
    ∀ (n k : ℕ), k ≤ n →
    ∀ (A B U V : Mat n) (σ γ : Fin n → ℝ),
      B.transpose = B → (∀ i, 0 ≤ σ i) → Antitone σ → Antitone γ →
      U.transpose * U = 1 → V.transpose * V = 1 →
      A = modal U σ → A + B = modal V γ →
      let Aₖ := modal U (head k σ);
      let C := modal V (head k γ);
      let E := A - Aₖ;
      -(1 / 4 : ℝ) * Matrix.trace (E * E) ≤ Matrix.trace (C * (Aₖ + B)) := by
  sorry

end OMA.S_mo_99611
