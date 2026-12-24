import Mathlib

/-!
# Sharp decay for the degenerate oscillatory integral with phase x1 x2 (x1 + x2)
Source: https://mathoverflow.net/questions/249224

The asker wants the asymptotics, as the real parameter `lam` tends to infinity, of
`∫_{ℝ²} exp(i lam x₁ x₂ (x₁ + x₂)) f(x₁, x₂) dx` for `f ∈ C_c^∞(ℝ²)`, where the phase has a
completely degenerate critical point at the origin (Milnor number 4).

The claim below is the sharp order of decay: for every smooth compactly supported
`f : ℝ × ℝ → ℂ` there is a constant `C` with `‖I(lam)‖ ≤ C lam^(-2/3)` for all `lam > 0`.
-/

namespace OMA.S_mo_249224

theorem main : ∀ f : ℝ × ℝ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f → HasCompactSupport f →
    ∃ C : ℝ, ∀ lam : ℝ, 0 < lam →
      ‖∫ p : ℝ × ℝ, Complex.exp (Complex.I * ((lam * (p.1 * p.2 * (p.1 + p.2)) : ℝ) : ℂ)) * f p‖
        ≤ C * lam ^ (-(2 / 3 : ℝ)) := by
  sorry

end OMA.S_mo_249224
