import Mathlib

/-!
# Kullback-Leibler Divergence for Bayesian Nonparametric Model Checking

Luai Al-Labadi, Viskakh Patel, Kasra Vakiloroayaei and Clement Wan, *Kullback-Leibler
Divergence for Bayesian Nonparametric Model Checking*, Section 3 (Dirichlet process),
equations (eq6) and (suth): the truncated stick-breaking approximation P_N.
https://arxiv.org/abs/1903.00669

Credit: @pankajarm

The stick-breaking weights are J_1 = beta_1 and J_i = beta_i prod_(k=1)^(i-1) (1 - beta_k)
for i at least 2, and the truncation at level N sets beta_N = 1; the paper states that
this assumption makes the weights J_(1,N), ..., J_(N,N) add to 1 (almost surely, i.e.
for every realization). Stated here for every real sequence beta with beta_N = 1 and
N at least 1, together with nonnegativity of the weights when every beta_i lies in
[0, 1] (as for Beta(1, a) variables), so that P_N is a probability measure. The
sequence beta is indexed from 1 (the value at 0 is unused).
-/

namespace OMA.S_arxiv_1903_00669

/-- The stick-breaking weight `J i = β i * ∏_{k=1}^{i-1} (1 - β k)`. -/
def J (β : ℕ → ℝ) (i : ℕ) : ℝ := β i * ∏ k ∈ Finset.Ico 1 i, (1 - β k)

theorem main : ∀ (β : ℕ → ℝ) (N : ℕ), 1 ≤ N → β N = 1 →
    (∑ i ∈ Finset.Icc 1 N, J β i = 1) ∧
    ((∀ i, 0 ≤ β i ∧ β i ≤ 1) → ∀ i ∈ Finset.Icc 1 N, 0 ≤ J β i) := by
  sorry

end OMA.S_arxiv_1903_00669
