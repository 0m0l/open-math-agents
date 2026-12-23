import Mathlib

/-! # Analysis of solutions to a system of nonlinear ODEs arising from differential geometry
Source: https://mathoverflow.net/questions/369233

An integral balance and a uniform bound for the accumulated forcing on every compact classical solution arc. In particular an arc on which the forcing stays above a positive constant has bounded duration.
-/
namespace OMA.S_mo_369233

noncomputable def weight (p q : ℕ) (u : ℝ) := u^(q-1) * (Real.sqrt (1-u^2))^(p-2)

theorem main : ∀ (p q : ℕ), 2 ≤ p → 1 ≤ q → ∀ (a b : ℝ), a < b →
    ∀ (φ ψ : ℝ → ℝ), ContinuousOn (deriv (deriv φ)) (Set.Icc a b) →
    (∀ t ∈ Set.Icc a b, HasDerivAt φ (deriv φ t) t ∧ HasDerivAt ψ (deriv ψ t) t ∧ HasDerivAt (deriv φ) (deriv (deriv φ) t) t) →
    (∀ t ∈ Set.Icc a b, 0 < φ t ∧ 0 < deriv ψ t ∧
      deriv (deriv φ) t * (deriv φ t)^(q-1) * (deriv ψ t)^(p-2) = (φ t)^(p-1) * (ψ t)^(q-1) ∧
      (deriv φ t)^2 + (deriv ψ t)^2 = 1) →
    (∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)) = (∫ u in deriv φ a..deriv φ b, weight p q u) ∧
    |∫ t in a..b, (φ t)^(p-1) * (ψ t)^(q-1)| ≤ 2 ∧
    ∀ c : ℝ, 0 < c → (∀ t ∈ Set.Icc a b, c ≤ (φ t)^(p-1) * (ψ t)^(q-1)) → b-a ≤ 2/c := by sorry

end OMA.S_mo_369233
