import Mathlib

namespace OMA.S_mo_381331

/-- The Reeb vector field of the canonical overtwisted contact form
`cos r dz + r sin r dθ` on `ℝ³`, written in Cartesian coordinates. -/
noncomputable def R (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let x : ℝ := p.1
  let y : ℝ := p.2.1
  let z : ℝ := p.2.2
  let r : ℝ := Real.sqrt (x ^ 2 + y ^ 2)
  let S : ℝ := Real.sin r
  let C : ℝ := Real.cos r
  if r = 0 then
    (0, 0, 1)
  else
    (-(y * S) / (r + S * C), (x * S) / (r + S * C), (S + r * C) / (r + S * C))

theorem main :
    ∃ (γ : ℝ → ℝ × ℝ × ℝ) (T : ℝ),
      0 < T ∧
      (∀ t : ℝ, HasDerivAt γ (R (γ t)) t) ∧
      (∀ t : ℝ, γ (t + T) = γ t) ∧
      (∃ t : ℝ, γ t ≠ γ 0) := by
  sorry

end OMA.S_mo_381331
