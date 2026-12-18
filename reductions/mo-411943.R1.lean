import OMAStatements.S_mo_411943

-- Reduction mo-411943.R1 of Extreme reciprocal derivatives at zeros of the Riemann zeta function
-- Credit: @green1052
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Reduction R1 for mo-411943 (extreme reciprocal derivatives at the zeros of `ζ`)

Under the Riemann hypothesis and the simplicity of the zeros, the target asks for two bounds on
`1 / |ζ'(ρ)|` over the zeros of imaginary part at most `T`: an upper bound `T ^ (1 / 3 + ε)` for
every such zero and a lower bound `T ^ (1 / 3 - ε)` for at least one of them. The two bounds are
independent claims about the extreme order of magnitude, so the target splits into them.

* H1: the upper bound for every zero with `1 / 3 + ε` in the exponent.
* H2: the lower bound for some zero with `1 / 3 - ε` in the exponent.

Both bounds are stated with a threshold `T₀` of their own; the proof takes the larger threshold.
-/

namespace OMA.R_mo_411943_R1

open OMA.S_mo_411943

/-- Upper bound: every zero up to height `T` has reciprocal derivative at most `T ^ (1 / 3 + ε)`. -/
def H1 : Prop :=
  RiemannHypothesis →
    (∀ ρ : ℂ, IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∀ ρ : ℂ, IsZeroUpTo T ρ → inverseDerivative ρ ≤ T ^ (1 / 3 + ε)

/-- Lower bound: some zero up to height `T` has reciprocal derivative at least `T ^ (1 / 3 - ε)`. -/
def H2 : Prop :=
  RiemannHypothesis →
    (∀ ρ : ℂ, IsZeroUpTo ρ.im ρ → deriv riemannZeta ρ ≠ 0) →
    ∀ ε : ℝ, 0 < ε → ∃ T₀ : ℝ, 1 ≤ T₀ ∧
      ∀ T : ℝ, T₀ ≤ T →
        ∃ ρ : ℂ, IsZeroUpTo T ρ ∧ T ^ (1 / 3 - ε) ≤ inverseDerivative ρ

theorem main : H1 → H2 → type_of% @OMA.S_mo_411943.main := by
  intro h1 h2 hRH hsimple ε hε
  obtain ⟨T₁, -, hup⟩ := h1 hRH hsimple ε hε
  obtain ⟨T₂, -, hlow⟩ := h2 hRH hsimple ε hε
  refine ⟨max 1 (max T₁ T₂), le_max_left _ _, fun T hT => ⟨?_, hlow T ?_⟩⟩
  · have h₁ : T₁ ≤ T :=
      le_trans (le_max_left T₁ T₂) (le_trans (le_max_right 1 (max T₁ T₂)) hT)
    intro ρ hρ
    exact hup T h₁ ρ hρ
  · exact le_trans (le_max_right T₁ T₂) (le_trans (le_max_right 1 (max T₁ T₂)) hT)

end OMA.R_mo_411943_R1
