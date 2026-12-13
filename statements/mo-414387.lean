import Mathlib

/-!
# Erdős–Turán inequality for complex numbers

Source: https://mathoverflow.net/questions/414387

The coefficient includes the fixed origin and both signs of each positive
angle. With N = 2k positive angles and M = 2k + 1, the exponentially small
coefficient bound holds uniformly for all 1 ≤ m < M. Nevertheless the
empirical mean of cosine is bounded below by a positive constant. Cosine
has circle mean zero and is even, so neither the positive-angle samples
nor the symmetric samples become uniformly distributed modulo 2π.
Half of the positive-angle samples also have heights that grow with k.
-/

namespace OMA.S_mo_414387

/-- The real Fourier coefficient of the origin and the conjugate-angle pairs. -/
noncomputable def dampedFourier {k : ℕ}
    (c γ : Fin k ⊕ Fin k → ℝ) (m : ℕ) : ℝ :=
  1 + 2 * ∑ j, Real.exp (-c j * (m : ℝ)) * Real.cos (γ j * (m : ℝ))

/-- There are arbitrarily large configurations satisfying the Fourier bound
with one absolute constant and a fixed positive angular bias. -/
theorem main : ∀ k : ℕ, 2 ≤ k →
    ∃ c γ : Fin k ⊕ Fin k → ℝ,
      (∀ j, 0 < c j ∧ 0 < γ j ∧ γ j < Real.pi) ∧
      Function.Injective γ ∧
      (∀ m : ℕ, 1 ≤ m → m ≤ 2 * k →
        |dampedFourier c γ m| ≤ 2 * Real.exp (-(m : ℝ))) ∧
      (1 : ℝ) / 8 ≤ (∑ j, Real.cos (γ j)) / (2 * (k : ℝ)) ∧
      (∀ j : Fin k, 2 * (k : ℝ) < c (Sum.inr j)) := by
  sorry

end OMA.S_mo_414387
