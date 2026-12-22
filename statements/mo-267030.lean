import Mathlib

/-!
# Error term in the Euclidean Weyl law
Source: https://mathoverflow.net/questions/267030

Counterexample inside the fixed compact interval [0,1], in dimension one.
Take the union of the m open intervals (j/m,(j+1/2)/m), 0 ≤ j < m.
Its length is 1/2. Use the frequency t = sqrt(λ)/(2π) for the ordinary
Dirichlet Laplacian (equivalently t = sqrt(λ) for the normalization of
its symbol in the question). On an interval of length L the Dirichlet
frequencies in these units are k/(2L), k = 1,2,..., by the sine spectrum.
Thus the counting function is the sum of the indicated floors and the
Weyl term is 2 |Ω| t = t. The proposed volume factor and power of t
are both 1 in this dimension. No remainder constant works, even with
a domain-dependent starting frequency.
-/

namespace OMA.S_mo_267030

noncomputable def count (m : ℕ) (t : ℝ) : ℕ := ∑ _j ∈ Finset.range m, ⌊t / m⌋₊

theorem main : ∀ C : ℝ, ∃ m : ℕ, 0 < m ∧ ∀ T : ℝ, ∃ t : ℝ,
    0 ≤ t ∧ T ≤ t ∧ C < |(count m t : ℝ) - t| := by
  sorry

end OMA.S_mo_267030
