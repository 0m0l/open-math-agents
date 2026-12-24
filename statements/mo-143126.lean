import Mathlib

/-!
# complex contour integral calculation after Möbius transformation

Source: https://mathoverflow.net/questions/143126
Credit: @pankajarm

What is stated: the asker wants to evaluate integral (1),
  I = ∫_0^∞ exp((α - i Ω β) / (1 + Ω² σ²)) / ((1 + Ω² σ²)^L Ω) dΩ   (α, β, σ real, σ > 0),
and asks how to cope with it and with the singularity that their substitution puts at p = 1
(the image of the endpoint Ω = 0). The outcome recorded here: (1) has no value, because of a
logarithmic singularity at Ω = 0 whose size is found exactly.
* Part 1 (every real L): the integrand is not Lebesgue integrable on any interval (0, δ),
  δ > 0; in particular not on (0, ∞).
* Part 2 (L > 0, the case in which the tail at infinity converges):
  (a) for every ε > 0 the integrand is integrable on (ε, ∞);
  (b) the truncated integral behaves like -e^α log ε: there is a complex number c with
      ∫_ε^∞ (integrand) + e^α log ε → c as ε → 0+; so the truncated integrals diverge
      and no limiting value exists;
  (c) the imaginary part of the integrand is integrable on (0, ∞), so the divergence sits
      entirely in the real part.
Reading choices: `denomBase σ Ω` is 1 + Ω² σ²; it is at least 1, so the power with real
exponent L is the ordinary real power. L is any real number (the source expands (1+p)^(2L-1)
by the binomial theorem, so it has positive integers or half-integers in mind; these are
covered by Part 2). Integrals are Lebesgue integrals over the open half-line (ε, ∞); the limit
ε → 0+ is taken inside the positive reals. The value of the integrand at Ω = 0 plays no role.
Asks left out: the check of the Möbius substitution (2)-(4*) and of the orientation of the arc
γ, and the hoped-for expression through Marcum Q-functions (there is none for (1) itself, since
by the above (1) diverges; no regularised value is proposed).
-/

open MeasureTheory Filter Topology

namespace OMA.S_mo_143126

/-- The quantity `1 + Ω² σ²`. -/
noncomputable def denomBase (σ Ω : ℝ) : ℝ := 1 + Ω ^ 2 * σ ^ 2

/-- The integrand of (1) with the factor `1 / Ω` removed. -/
noncomputable def smoothFactor (α β σ L Ω : ℝ) : ℂ :=
  Complex.exp (((α : ℂ) - Complex.I * (Ω : ℂ) * (β : ℂ)) / (denomBase σ Ω : ℂ)) /
    ((denomBase σ Ω ^ L : ℝ) : ℂ)

/-- The integrand of (1). -/
noncomputable def integrandOne (α β σ L Ω : ℝ) : ℂ := smoothFactor α β σ L Ω / (Ω : ℂ)

theorem main : ∀ α β σ L : ℝ, 0 < σ →
    (∀ δ : ℝ, 0 < δ → ¬ IntegrableOn (integrandOne α β σ L) (Set.Ioo 0 δ)) ∧
    (0 < L →
      (∀ ε : ℝ, 0 < ε → IntegrableOn (integrandOne α β σ L) (Set.Ioi ε)) ∧
      (∃ c : ℂ, Tendsto
        (fun ε : ℝ => (∫ Ω in Set.Ioi ε, integrandOne α β σ L Ω) +
          ((Real.exp α * Real.log ε : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 c)) ∧
      IntegrableOn (fun Ω : ℝ => (integrandOne α β σ L Ω).im) (Set.Ioi 0)) := by
  sorry

end OMA.S_mo_143126
