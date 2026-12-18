import Mathlib.Tactic
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-! MathOverflow 239100, final radial disjointness formulation.
For order m+n/2-1 the regular radial solution at frequency z is proportional
to r^m times radial n m (z*r). The Neumann expression below is its derivative
at r = 1. The factor depending only on n and m is immaterial for its zeros.
The zero eigenvalue belongs only to the constant Neumann mode.
-/
namespace OMA.S_mo_239100

noncomputable def den (n k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, ((n : ℝ) + 2 * i)

noncomputable def term (n m : ℕ) (z : ℝ) (j : ℕ) : ℝ :=
  (-z^2 / 2)^j / ((j.factorial : ℝ) * den n (m+j))

noncomputable def radial (n m : ℕ) (z : ℝ) : ℝ := ∑' j, term n m z j

noncomputable def boundary (neumann : Bool) (n m : ℕ) (z : ℝ) : ℝ :=
  if neumann then (m : ℝ) * radial n m z - z^2 * radial n (m+1) z
  else radial n m z

def spectrumMode (neumann : Bool) (n m : ℕ) : Set ℝ :=
  {lam | (neumann = true ∧ m = 0 ∧ lam = 0) ∨
    ∃ z : ℝ, 0 < z ∧ lam = z^2 ∧ boundary neumann n m z = 0}

theorem main :
    ∀ (n : ℕ), 2 ≤ n → ∀ (neumann : Bool) (m k : ℕ), m ≠ k →
      Disjoint (spectrumMode neumann n m) (spectrumMode neumann n k) := by
  sorry

end OMA.S_mo_239100
