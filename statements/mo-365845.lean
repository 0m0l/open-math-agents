import Mathlib

namespace OMA.S_mo_365845

private noncomputable def term (n : ℕ) : ℝ :=
  (n : ℝ) * Real.log n

private noncomputable def nearEqualCount (N : ℕ) (γ : ℝ) : ℕ :=
  Nat.card {v : Fin 4 → Fin N //
    |term ((v 0).val + 1) - term ((v 1).val + 1) +
      term ((v 2).val + 1) - term ((v 3).val + 1)| < γ}

/-- MathOverflow 365845. For each positive epsilon the implied constant
is uniform over the indicated interval of tolerances. -/
theorem main :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ γ : ℝ, (N : ℝ)⁻¹ ≤ γ → γ ≤ 1 →
        (nearEqualCount N γ : ℝ) ≤ C * γ * (N : ℝ) ^ (3 + ε) := by
  sorry

end OMA.S_mo_365845
