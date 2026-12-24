import Mathlib

open Filter Topology

namespace OMA.S_mo_140635

private noncomputable def seriesTerm (alternating : Bool) (p q r : Polynomial ℤ) (n : ℕ) : ℝ :=
  let x : ℤ := (n : ℤ) + 1
  let sign : ℝ := if alternating then (-1 : ℝ) ^ n else 1
  (sign * ↑(p.eval x : ℤ) * Real.log (x : ℝ) + ↑(q.eval x : ℤ)) / ↑(r.eval x : ℤ)

/-- MathOverflow 140635, question 1. Can a convergent series of the given
form have a nonzero algebraic sum? Rational values are included. -/
theorem main :
    ∃ (alternating : Bool) (p q r : Polynomial ℤ) (c : ℝ),
      p ≠ 0 ∧ (∀ n : ℕ, r.eval ((n : ℤ) + 1) ≠ 0) ∧
      Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, seriesTerm alternating p q r n)
        atTop (𝓝 c) ∧ c ≠ 0 ∧ IsAlgebraic ℚ c := by
  sorry

end OMA.S_mo_140635
