import Mathlib

/-!
# The critical curve meets the diagonal at the Strauss exponent

Alessandro Palmieri, *A note on a conjecture for the critical curve of a weakly coupled
system of semilinear wave equations with scale-invariant lower order terms*, Section 6,
last case of the proof of the Theorem labelled Thm critical case: the condition
F(n+μ, p, q) = F(n+μ, q, p) = 0 implies p = q = p_0(n+μ).
https://arxiv.org/abs/1812.06588
Credit: @pankajarm

Here F(N, p, q) = (p + 2 + q⁻¹)/(pq - 1) - (N - 1)/2 (equation def F(n,p,q) function), and
p_0(N) is the Strauss exponent, the positive root of (N - 1) p^2 - (N + 1) p - 2 = 0, that is
p_0(N) = (N + 1 + √(N^2 + 10N - 7)) / (2(N - 1)).

What is stated: for every real N > 1 (N = n + μ) and all real p, q > 1,
F(N, p, q) = 0 and F(N, q, p) = 0 hold if and only if p = q = p_0(N).
The paper states the forward implication; the converse is included since it is immediate.
-/

namespace OMA.S_arxiv_1812_06588

/-- The function F(N, p, q) of the paper. -/
noncomputable def F (N p q : ℝ) : ℝ := (p + 2 + q⁻¹) / (p * q - 1) - (N - 1) / 2

/-- The Strauss exponent p_0(N). -/
noncomputable def strauss (N : ℝ) : ℝ := (N + 1 + Real.sqrt (N ^ 2 + 10 * N - 7)) / (2 * (N - 1))

theorem main : ∀ N p q : ℝ, 1 < N → 1 < p → 1 < q →
    (F N p q = 0 ∧ F N q p = 0 ↔ p = strauss N ∧ q = strauss N) := by
  sorry

end OMA.S_arxiv_1812_06588
