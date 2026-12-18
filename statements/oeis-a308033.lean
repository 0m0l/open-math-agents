import Mathlib

/-!
# A308033: Relation to Lagarias inequality (which implies RH)

Source: https://oeis.org/A308033
Credit: @mwhuss

Conjecture (source, verbatim): "Relation to Lagarias inequality (which is
equivalent to Riemann Hypothesis), G = C_n = cyclic group, S = {+1}:
sigma(G) <= H(G) + exp(H(G))*log(H(G)) (conjecture, which implies RH)."
With H(G) := Sum_{g in G} 1/(|g|+1), G = C_n cyclic, S = {+1}, so
H(C_n) = H_n is the n-th harmonic number, and sigma(C_n) is the sum of
divisors of n. The statement is the Lagarias-style inequality
sigma(n) <= H_n + exp(H_n) * log(H_n) for n >= 1.
-/

namespace OMA.S_oeis_a308033

/-- `harmonicCyclic n` is `H(C_n) = Sum_{k=0}^{n-1} 1/(k+1) = H_n`, the n-th
harmonic number, where `H(G) := Sum_{g in G} 1/(|g|+1)` for the cyclic group
`G = C_n` with generating set `S = {+1}`. -/
def harmonicCyclic (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, (1 : ℚ) / (k + 1)

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∑ d ∈ n.divisors, (d : ℝ)) ≤
      (harmonicCyclic n : ℝ) + Real.exp (harmonicCyclic n : ℝ) * Real.log (harmonicCyclic n : ℝ) := by
  sorry

end OMA.S_oeis_a308033
