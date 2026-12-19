import Mathlib

/-!
Equation (1) of tomos's MathOverflow question (https://mathoverflow.net/q/457918)
asks for a bound uniform in the real cutoff `x` and the modulus `q`.
The standard additive character sends `j` modulo `q` to `exp (2πi j/q)`.
Lean formalization by @accorneroluca.
-/

namespace OMA.S_mo_457918

/-- The inner sum S(a/q), weighted by the number of distinct prime divisors of n. -/
noncomputable def innerSum (x : ℝ) {q : ℕ} [NeZero q] (a : ZMod q) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
    (ArithmeticFunction.cardDistinctFactors n : ℂ) * ZMod.stdAddChar ((n : ZMod q) * a)

/-- The units index the reduced residue classes, and their inverses give the outer phase. -/
theorem main :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : ℝ) (q : ℕ) [NeZero q], 1 < q → (q : ℝ) ≤ Real.sqrt x →
      ‖∑ a : (ZMod q)ˣ, ZMod.stdAddChar (↑(a⁻¹) : ZMod q) * innerSum x (a : ZMod q)‖ ≤
        C * x := by
  sorry

end OMA.S_mo_457918
