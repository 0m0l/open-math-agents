import Mathlib

/-!
# Closedness of spectral growth subspaces M_tau (Douglas-Yang, Theorem 7.1)

Source: https://mathoverflow.net/questions/345193

Given a bounded linear operator `V : H →L[ℂ] H` on a complex Hilbert space `H` for which `0` is an
isolated point of the spectrum `spectrum ℂ V`, Douglas and Yang (arXiv:1608.05990, Theorem 7.1)
define for each nonzero `x ∈ H` the spectral growth exponent

  `k_x := inf_{δ > 0} sup_{0 < |z| < δ} (log ‖(z - V)⁻¹ x‖ / log ‖(z - V)⁻¹‖)`

and for each threshold `τ`, the subspace `M_τ := {x ∈ H : k_x ≤ τ} ∪ {0}`, claiming that `M_τ`
is closed in `H`. The question asks whether this closedness claim holds (whether the proof in
Theorem 7.1 can be fixed).
-/

namespace OMA.S_mo_345193

/-- The resolvent `(z - V)⁻¹` as a bounded linear operator on `H`, using `Ring.inverse` in the
Banach algebra `H →L[ℂ] H`. For every `z ∉ spectrum ℂ V`, `z • id - V` is a unit and this equals
its inverse. -/
noncomputable def opResolvent {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : H →L[ℂ] H) (z : ℂ) : H →L[ℂ] H :=
  Ring.inverse (algebraMap ℂ (H →L[ℂ] H) z - V)

/-- The spectral growth exponent `k_x = inf_{δ > 0} sup_{0 < ‖z‖ < δ, z ∉ σ(V)}
(log ‖(z - V)⁻¹ x‖ / log ‖(z - V)⁻¹‖)` valued in `EReal`. -/
noncomputable def kVal {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (V : H →L[ℂ] H) (x : H) : EReal :=
  ⨅ (δ : ℝ) (_ : 0 < δ), ⨆ (z : ℂ) (_ : 0 < ‖z‖ ∧ ‖z‖ < δ ∧ z ∉ spectrum ℂ V),
    ((Real.log ‖opResolvent V z x‖ / Real.log ‖opResolvent V z‖ : ℝ) : EReal)

/-- The subspace `M_τ = {x ∈ H : k_x ≤ τ} ∪ {0}`. -/
def MSubspace {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (V : H →L[ℂ] H) (τ : ℝ) : Set H :=
  {x : H | x = 0 ∨ kVal V x ≤ (τ : EReal)}

/-- MathOverflow 345193 (Douglas-Yang, Theorem 7.1): If `0` is an isolated point of the spectrum of
a bounded operator `V` on a complex Hilbert space `H`, is `M_τ` closed for every `τ ∈ (0, 1)`? -/
theorem main :
    ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (V : H →L[ℂ] H),
      0 ∈ spectrum ℂ V →
      (∃ r : ℝ, 0 < r ∧ ∀ z : ℂ, 0 < ‖z‖ → ‖z‖ < r → z ∉ spectrum ℂ V) →
      ∀ τ : ℝ, 0 < τ → τ < 1 → IsClosed (MSubspace V τ) := by
  sorry

end OMA.S_mo_345193
