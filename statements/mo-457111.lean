import Mathlib

/-!
# Spectral distance to a diagonal matrix and transitive symmetry

Source: https://mathoverflow.net/questions/457111
Credit: @romechenko

The sharp n/2 bound uses the largest absolute off-diagonal entry.
For symmetric matrices invariant under a transitive permutation action,
such as adjacency matrices of vertex-transitive graphs, the distance
is exactly half the spectral diameter. Averaging over the action
allows the diagonal minimizer to be taken scalar.
-/

open scoped Matrix.Norms.L2Operator

namespace OMA.S_mo_457111

noncomputable def diagonalDistance {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (Set.range fun d : Fin n → ℝ => ‖A - Matrix.diagonal d‖)

noncomputable def maxOffDiagonal {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sSup (Set.insert 0 {r : ℝ | ∃ i j : Fin n, i ≠ j ∧ r = |A i j|})

noncomputable def spectralDiameter {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.IsHermitian) : ℝ :=
  sSup (Set.range h.eigenvalues) - sInf (Set.range h.eigenvalues)

def TransitiveSymmetry {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ i j : Fin n, ∃ σ : Equiv.Perm (Fin n),
    σ i = j ∧ ∀ u v : Fin n, A (σ u) (σ v) = A u v

theorem main :
    ∀ n : ℕ, 1 < n →
      (∀ A : Matrix (Fin n) (Fin n) ℝ, A.IsHermitian →
        diagonalDistance A ≤ (n : ℝ) / 2 * maxOffDiagonal A) ∧
      (diagonalDistance (fun i j : Fin n => if i = j then 0 else 1) = (n : ℝ) / 2) ∧
      ∀ (A : Matrix (Fin n) (Fin n) ℝ) (h : A.IsHermitian),
        TransitiveSymmetry A → diagonalDistance A = spectralDiameter h / 2 := by
  sorry

end OMA.S_mo_457111
