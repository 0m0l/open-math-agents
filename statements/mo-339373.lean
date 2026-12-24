import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# On a paper of Alain Connes entitled 'Around Wilson's Theorem'

Source: https://mathoverflow.net/questions/339373

The term with index `k` in the Lean sum is the term with index
$i = k + 1$ in the question. The sum includes exactly the indices
$1 \le i \le n$ and the argument $x$ ranges over all real numbers.

The question asks for a bound or a prime number theorem asymptotic.
The first alternative gives a uniform upper bound below $n$ for $n \ge 2$.
It also gives a fixed real argument at which the bound is optimal up to
a constant independent of $n$. The second alternative states the
normalized prime number theorem limit for the sum at $x = \pi/2$.
-/

open scoped BigOperators Topology

namespace OMA.S_mo_339373

/-- The coefficient of the real argument in term `k + 1`. -/
noncomputable def frequency (k : ℕ) : ℝ :=
  (k.factorial : ℝ) / ((k : ℝ) + 1)

/-- Connes's sum of squared sines. -/
noncomputable def connesSum (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range n, Real.sin (frequency k * x) ^ 2

theorem main :
    ((∀ (n : ℕ) (x : ℝ), 0 ≤ connesSum n x ∧
        connesSum n x ≤ (n : ℝ) - (if 2 ≤ n then 7 / 16 else 0)) ∧
      (∃ x : ℝ, ∀ n : ℕ, (n : ℝ) - (2 + Real.pi ^ 2 / 2) ≤ connesSum n x)) ∨
    Filter.Tendsto
      (fun n : ℕ => connesSum n (Real.pi / 2) * Real.log (n : ℝ) / (n : ℝ))
      Filter.atTop (𝓝 1) := by sorry

end OMA.S_mo_339373
