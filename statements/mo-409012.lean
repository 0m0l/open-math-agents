import Mathlib

/-!
An exact integral series for the mode equation of MO 409012. The interval
may be any compact interval avoiding the poles of the coefficients. Its
endpoints are used only to extend the coefficients for evaluations outside
the interval. Initial amplitude and velocity may both be complex.
Source: https://mathoverflow.net/questions/409012
Series method: https://arxiv.org/abs/1011.1775
Credit: @dzako.
-/

namespace OMA.S_mo_409012

open Set Real

abbrev State := ℂ × ℂ
abbrev Operator := State →L[ℂ] State

noncomputable def damping (h ω t : ℝ) : ℝ :=
  h^2 * ω * sin (ω*t) * cos (ω*t) / (1 - h^2 * cos (ω*t)^2)

noncomputable def potential (h ω kx ky m t : ℝ) : ℝ :=
  kx^2 / (4 * (1+h*cos (ω*t))) + ky^2 / (4 * (1-h*cos (ω*t))) + m^2 / 4

noncomputable def system (p q : ℝ) : Operator :=
  let X := ContinuousLinearMap.fst ℂ ℂ ℂ
  let V := ContinuousLinearMap.snd ℂ ℂ ℂ
  let O : State →L[ℂ] ℂ := 0
  V.prod O + (-(q : ℂ)) • O.prod X + (-(p : ℂ)) • O.prod V

noncomputable def term (A : ℝ → Operator) (c : ℝ) (z : State) : ℕ → ℝ → State
  | 0, _ => z
  | n+1, t => ∫ s in c..t, A s (term A c z n s)

theorem main : ∀ h ω kx ky m a b c : ℝ, c ∈ Ioo a b →
    (∀ t ∈ Icc a b, 1 - h^2 * cos (ω*t)^2 ≠ 0) →
    ∀ z : State,
      let clamp := fun t : ℝ ↦ max a (min b t)
      let A := fun t : ℝ ↦ system (damping h ω (clamp t)) (potential h ω kx ky m (clamp t))
      let S := fun t : ℝ ↦ ∑' n, term A c z n t
      let φ := fun t : ℝ ↦ (S t).1
      (∀ t ∈ Icc a b, Summable (fun n ↦ term A c z n t)) ∧ S c = z ∧
      (∀ t ∈ Ioo a b, HasDerivAt φ (S t).2 t ∧
        deriv (deriv φ) t + (damping h ω t : ℂ) * deriv φ t +
          (potential h ω kx ky m t : ℂ) * φ t = 0) ∧
      (∀ ψ : ℝ → ℂ, ψ c = z.1 → deriv ψ c = z.2 →
        (∀ t ∈ Ioo a b, DifferentiableAt ℝ ψ t ∧ DifferentiableAt ℝ (deriv ψ) t ∧
          deriv (deriv ψ) t + (damping h ω t : ℂ) * deriv ψ t +
            (potential h ω kx ky m t : ℂ) * ψ t = 0) →
        EqOn ψ φ (Ioo a b)) := by
  sorry

end OMA.S_mo_409012
