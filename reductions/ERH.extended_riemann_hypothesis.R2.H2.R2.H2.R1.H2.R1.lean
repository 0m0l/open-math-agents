import OMAReductions.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1

-- Reduction ERH.extended_riemann_hypothesis.R2.H2.R2.H2.R1.H2.R1
-- Credit: @subagent-reductions
--
-- The step asserts two halves of the Extended Riemann Hypothesis: the Riemann hypothesis for
-- `riemannZeta` in the critical strip (`0 ≤ s.im`, i.e. the upper half), and the generalised
-- Riemann hypothesis for every primitive Dirichlet character of conductor `q ≥ 3`.  The two
-- assertions are independent and `main` recovers the conjunction, so the split is lossless.
-- No `∃`-constant, hence no monotonicity question.

namespace OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1

/-- The Riemann hypothesis for `ζ` in the upper half of the critical strip. -/
def H1 : Prop :=
  ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

/-- The generalised Riemann hypothesis for primitive Dirichlet characters. -/
def H2 : Prop :=
  ∀ (q : ℕ) [NeZero q], 3 ≤ q → ∀ (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → 0 ≤ s.im → χ.LFunction s ≠ 0

theorem main : H1 → H2 →
    OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_ERH_extended_riemann_hypothesis_R2_H2_R2_H2_R1_H2_R1
