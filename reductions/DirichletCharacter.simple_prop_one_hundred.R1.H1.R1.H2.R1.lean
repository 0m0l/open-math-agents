import OMAReductions.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1

-- Reduction DirichletCharacter.simple_prop_one_hundred.R1.H1.R1.H2.R1
-- Credit: @subagent-reductions
--
-- The step conjoins the Riemann hypothesis for `ζ` with the generalised Riemann hypothesis for
-- primitive characters of conductor `M ≥ 3`.  The two assertions are independent and `main`
-- recovers the conjunction, so the split is lossless.  No `∃`-constant.

namespace OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1

/-- The Riemann hypothesis for `ζ` in the upper half of the critical strip. -/
def H1 : Prop :=
  ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im → riemannZeta s ≠ 0

/-- The generalised Riemann hypothesis for primitive Dirichlet characters. -/
def H2 : Prop :=
  ∀ (M : ℕ) [NeZero M], 3 ≤ M → ∀ χ : DirichletCharacter ℂ M, χ.IsPrimitive →
    ∀ s : ℂ, (1 / 2 : ℝ) < s.re → s.re < 1 → 0 ≤ s.im →
      DirichletCharacter.LFunction χ s ≠ 0

theorem main : H1 → H2 →
    OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1.H2 := by
  intro h1 h2
  exact ⟨h1, h2⟩

end OMA.R_DirichletCharacter_simple_prop_one_hundred_R1_H1_R1_H2_R1
