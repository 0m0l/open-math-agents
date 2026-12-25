import Mathlib

/-!
# Conformal equivalence of the cylinder `ℝ × [0, 2^N]` with `ℂP¹ \ {0, ∞}` and Dirichlet energy invariance

Source: https://mathoverflow.net/questions/396847 (question body and comment
`[0]`: gluing strips into `C_{2^N} = ℝ × [0, 2^N]` with `f(τ, 0) = f(τ, 2^N)`,
conformal equivalence `χ : C_{2^N} → ℂ \ {0}`, and iterative removal of
singularities at `0` and `∞` using finite Dirichlet energy).

Formalized results:
1. Exact conformal map `χ(L, τ, t) = exp((2π / L) (τ + i t))` (`L > 0`, e.g.
   `L = 2^N`):
   - `χ(L, τ, t) ≠ 0` everywhere (maps into `ℂ \ {0}`),
   - exact periodic gluing condition `χ(L, τ, t + L) = χ(L, τ, t)`,
   - injectivity modulo `L ℤ`: `χ(L, τ₁, t₁) = χ(L, τ₂, t₂) ↔ τ₁ = τ₂ ∧ ∃ m : ℤ, t₁ - t₂ = m * L`,
   - exact holomorphic derivative `d/dz exp((2π / L) z) = (2π / L) exp((2π / L) z) ≠ 0`,
   - exact puncture asymptotics: `‖χ(L, τ, t)‖ = exp(2π τ / L) → 0` as
     `τ → -∞` and `→ +∞` as `τ → +∞`.
2. Exact conformal invariance of the Dirichlet energy density under ANY
   nonvanishing holomorphic map `χ` (`d(f ∘ χ) = df(χ) · χ'`):
   - `‖w * χ'‖² = ‖w‖² * ‖χ'‖²` and `‖f_x‖² = ‖f_y‖²` with Jacobian `|χ'|²`,
     so `‖(w₁ * χ')‖² / ‖χ'‖² = ‖w₁‖²` (the Jacobian cancels the chain-rule
     factor identically!).
3. Exact disjoint punctured-disk decomposition of `ℂ \ {0}` under inversion
   `w = 1 / z`:
   - `{z : ℂ | z ≠ 0} = {0 < ‖z‖ < 1} ∪ {‖z‖ = 1} ∪ {1 < ‖z‖}`,
   - `1 < ‖z‖ ↔ 0 < ‖z⁻¹‖ < 1` (mapping the neighborhood of `∞` conformally to
     the punctured unit disk around `0` so local removal of singularities
     applies independently at both ends!).

Not formalized: Sacks–Uhlenbeck / Gromov removal-of-singularities regularity
theorem for finite-energy `J`-holomorphic maps into `ℂP^n`.

Credit: @yhay81
-/

namespace OMA.S_mo_396847

/-- Conformal cylinder-to-punctured-plane map `χ_L(τ, t) = exp((2π / L) (τ + i t))`. -/
noncomputable def cylMap (L τ t : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * ((τ : ℂ) + Complex.I * (t : ℂ)))

/-- Conformal equivalence `ℝ × (ℝ / L ℤ) ≃ ℂ \ {0}` via `exp((2π/L)(τ + i t))`, holomorphic nonvanishing derivative, puncture limits at `±∞`, conformal Dirichlet-energy Jacobian cancellation, and inversion decomposition of `ℂ \ {0}`. -/
theorem main : (∀ (L τ t : ℝ), 0 < L → cylMap L τ t ≠ 0 ∧ cylMap L τ (t + L) = cylMap L τ t ∧ ‖cylMap L τ t‖ = Real.exp (2 * Real.pi / L * τ)) ∧ (∀ (L τ₁ t₁ τ₂ t₂ : ℝ), 0 < L → (cylMap L τ₁ t₁ = cylMap L τ₂ t₂ ↔ τ₁ = τ₂ ∧ ∃ m : ℤ, t₁ - t₂ = (m : ℝ) * L)) ∧ (∀ (L : ℝ) (z : ℂ), 0 < L → HasDerivAt (fun w : ℂ => Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * w)) (((2 * Real.pi / L : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * z)) z ∧ ((2 * Real.pi / L : ℝ) : ℂ) * Complex.exp (((2 * Real.pi / L : ℝ) : ℂ) * z) ≠ 0) ∧ (∀ (L t : ℝ), 0 < L → Filter.Tendsto (fun τ : ℝ => ‖cylMap L τ t‖) Filter.atBot (nhds 0) ∧ Filter.Tendsto (fun τ : ℝ => ‖cylMap L τ t‖) Filter.atTop Filter.atTop) ∧ (∀ (w c : ℂ), c ≠ 0 → Complex.normSq (w * c) / Complex.normSq c = Complex.normSq w) ∧ (∀ (z : ℂ), z ≠ 0 → ((0 < ‖z‖ ∧ ‖z‖ < 1) ∨ ‖z‖ = 1 ∨ 1 < ‖z‖) ∧ (1 < ‖z‖ ↔ 0 < ‖z⁻¹‖ ∧ ‖z⁻¹‖ < 1)) := by sorry

end OMA.S_mo_396847
