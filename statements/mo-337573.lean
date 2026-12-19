import Mathlib

namespace OMA.S_mo_337573

def r2 (s1 s2 : ℝ → ℝ) (t : ℝ) : ℝ := (s1 t)^2 + (s2 t)^2

theorem main :
    ∀ (ψ : ℝ → ℝ) (lam : ℝ),
    1 < lam →
    ContDiff ℝ (1 : WithTop ℕ∞) ψ →
    ψ 0 = 0 →
    (∀ u, 0 ≤ ψ u) →
    (∀ u, 0 ≤ deriv ψ u) →
    ∀ (s1 s2 ξ1 ξ2 : ℝ → ℝ),
    (∀ t, HasDerivAt s1 (s1 t * ψ (r2 s1 s2 t) * Real.log lam) t) →
    (∀ t, HasDerivAt s2 (-(s2 t * ψ (r2 s1 s2 t) * Real.log lam)) t) →
    (∀ t, HasDerivAt ξ1
      ((Real.log lam) * (ξ1 t * (ψ (r2 s1 s2 t) + 2 * (s1 t)^2 * deriv ψ (r2 s1 s2 t)) +
        2 * s1 t * s2 t * ξ2 t * deriv ψ (r2 s1 s2 t))) t) →
    (∀ t, HasDerivAt ξ2
      (-(Real.log lam) * (2 * s1 t * s2 t * ξ1 t * deriv ψ (r2 s1 s2 t) +
        ξ2 t * (ψ (r2 s1 s2 t) + 2 * (s2 t)^2 * deriv ψ (r2 s1 s2 t)))) t) →
    (|ξ2 0| ≤ |ξ1 0| → ∀ t, 0 ≤ t → |ξ2 t| ≤ |ξ1 t|) ∧
    (|ξ1 0| ≤ |ξ2 0| → ∀ t, t ≤ 0 → |ξ1 t| ≤ |ξ2 t|) := by
  sorry

end OMA.S_mo_337573
