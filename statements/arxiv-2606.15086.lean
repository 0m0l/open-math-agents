import Mathlib

/-!
# The finite-scale survival alternative from the critical ledger inequality

Source: https://arxiv.org/abs/2606.15086, Theorem `thm:finite-scale-survival-alternative`
("Finite-scale survival alternative"; Runlong Yu, "Finite-Window Singularity Audits and
Local-to-Clean Defect Transfer for Navier--Stokes").

Along a scale-window chain the paper has nonnegative quantities `B_k = A_k + C_k + D_k` (sums of
energies), a fixed `0 < λ < 1`, and, by its Theorem `thm:full-critical-ledger-inequality`, the
ledger inequality `B_{k+1} - (1-λ) B_k ≤ Sup_k - Tax_k + Leak_k`. The theorem: if `B_k ≥ ε` for
`0 ≤ k ≤ N-1`, then `∑_{k<N} (Sup_k - Tax_k)_+ ≥ λ ε N - B_0 - ∑_{k<N} Leak_k`.

Conventions. The Navier–Stokes quantities are abstracted to real sequences `B, Sup, Tax, Leak`
indexed by `ℕ`, with the properties the proof uses: `B_k ≥ 0` for all `k`, `0 < λ < 1`, and the
ledger inequality for `k < N` as a hypothesis; `(x)_+` is `max x 0`.

Stated here: the theorem under these hypotheses. Not stated: the ledger inequality itself (the
energy, interpolation and pressure estimates), and the abstract's question on singularities of
the Navier–Stokes equations.
-/

namespace OMA.S_arxiv_2606_15086

theorem main : ∀ (l ε : ℝ) (N : ℕ) (B Sup Tax Leak : ℕ → ℝ), 0 < l → l < 1 →
    (∀ k, 0 ≤ B k) →
    (∀ k < N, B (k + 1) - (1 - l) * B k ≤ Sup k - Tax k + Leak k) →
    (∀ k < N, ε ≤ B k) →
    l * ε * N - B 0 - ∑ k ∈ Finset.range N, Leak k ≤
      ∑ k ∈ Finset.range N, max (Sup k - Tax k) 0 := by
  sorry

end OMA.S_arxiv_2606_15086
