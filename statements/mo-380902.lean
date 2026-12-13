import Mathlib

/-!
# Closed geodesics and eigenvalues in a non-regular graph

Source: https://mathoverflow.net/questions/380902
Credit: @agi2029

Let G be a finite simple undirected graph on n vertices with maximum degree at most D
(where D >= 2). A closed geodesic of length 2k is a cyclically non-backtracking closed
walk of length 2k in G (represented as a map w : Fin (2 * k) -> Fin n with adjacent
consecutive vertices modulo 2k and w(i) != w(i + 2 mod 2k) for all i). If gamma > 0 and
there exists k0 such that for all k >= k0 the number of closed geodesics of length 2k is
at most gamma^(2k), then every real eigenvalue mu of the adjacency matrix of G satisfies
the sharp Ihara-Hashimoto-Alon-Boppana bound:
  |mu| <= gamma + (D - 1) / gamma   when sqrt(D - 1) <= gamma,
  |mu| <= 2 * sqrt(D - 1)           when gamma < sqrt(D - 1).
-/

namespace OMA.S_mo_380902

abbrev ClosedGeodesic {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Type :=
  { w : Fin (2 * k) → Fin n //
    (∀ (i : ℕ) (hi : i < 2 * k),
      G.Adj (w ⟨i, hi⟩)
        (w ⟨(i + 1) % (2 * k), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩)) ∧
    (∀ (i : ℕ) (hi : i < 2 * k),
      w ⟨i, hi⟩ ≠
        w ⟨(i + 2) % (2 * k), Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)⟩) }

theorem main :
    ∀ (n D : ℕ), 2 ≤ D →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v : Fin n, (Finset.univ.filter (fun w : Fin n => G.Adj v w)).card ≤ D) →
      ∀ (γ : ℝ), 0 < γ →
      (∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
        (Nat.card (ClosedGeodesic G k) : ℝ) ≤ γ ^ (2 * k)) →
      ∀ (μ : ℝ) (v : Fin n → ℝ), v ≠ 0 →
        Matrix.mulVec (G.adjMatrix ℝ) v = μ • v →
        |μ| ≤ if Real.sqrt ((D : ℝ) - 1) ≤ γ
              then γ + ((D : ℝ) - 1) / γ
              else 2 * Real.sqrt ((D : ℝ) - 1) := by
  sorry

end OMA.S_mo_380902
