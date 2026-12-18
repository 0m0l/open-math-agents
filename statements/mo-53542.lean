import Mathlib

/-!
# Lower bound for epsilon-nets of the unit cube of n x n matrices in the cut norm
Source: https://mathoverflow.net/questions/53542
The asker wants the size of the smallest epsilon-net of ([0,1]^{n x n}, d_C), where the cut norm
of a matrix is the maximum over row sets I and column sets J of |sum_{i in I, j in J} a_ij|.
The net points may be arbitrary real matrices.  The claim below is a lower bound (a
sphere-packing type bound): every epsilon-net S satisfies
  2^n <= |S| * sum_{i <= floor(4 eps / n)} C(n, i),
so |S| >= 2^n / V(n, floor(4 eps / n)), where V is the volume of a Hamming ball.  For
epsilon = delta n^2 this gives |S| >= exp(n (ln 2 - H(4 delta)))-type growth.
-/

namespace OMA.S_mo_53542

/-- The cut norm of a real `n x n` matrix. -/
noncomputable def cutNorm {n : ℕ} (A : Fin n → Fin n → ℝ) : ℝ :=
  sSup (Set.range fun p : Finset (Fin n) × Finset (Fin n) =>
    |∑ i ∈ p.1, ∑ j ∈ p.2, A i j|)

theorem main : ∀ (n : ℕ) (ε : ℝ) (S : Finset (Fin n → Fin n → ℝ)),
    (∀ A : Fin n → Fin n → ℝ, (∀ i j, 0 ≤ A i j ∧ A i j ≤ 1) →
      ∃ B ∈ S, cutNorm (fun i j => A i j - B i j) ≤ ε) →
    2 ^ n ≤ S.card * ∑ i ∈ Finset.range (⌊4 * ε / n⌋₊ + 1), n.choose i := by
  sorry

end OMA.S_mo_53542
