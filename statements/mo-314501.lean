import Mathlib

/-!
# Veronese holomorphic maps `ℂℙ¹ → ℂℙ^d` and exact Fubini–Study instanton charge

Source: https://mathoverflow.net/q/314501 (question body: holomorphic maps
`F : ℂℙ¹ → ℂℙ^n` relating 2D σ-model instantons and ratios/preservation of
instanton number 1).

Formalized results:
1. Rational normal (Veronese) embedding `V_d : ℂ × ℂ → Fin (d + 1) → ℂ`,
   `V_d(z₀, z₁)_j = z₀^{d - j} z₁^j`:
   - Exact degree-`d` homogeneity `V_d(c z₀, c z₁) = c^d • V_d(z₀, z₁)`
     (hence well-defined on `ℂℙ¹`).
   - Non-vanishing off the origin: `V_d(z₀, z₁) ≠ 0 ↔ (z₀, z₁) ≠ (0, 0)`
     (genuine holomorphic map `ℂℙ¹ → ℂℙ^d`!).
   - Exact pullback of the Fubini–Study Hermitian norm for the binomial-weighted
     Veronese map: `∑_{j=0}^d C(d, j) ‖V_d(z₀, z₁)_j‖² = (‖z₀‖² + ‖z₁‖²)^d`!
     (So the pullback of the Fubini–Study Kähler form `i ∂ ∂̄ log ‖V_d‖²` is
     EXACTLY **`d` times** the Fubini–Study form on `ℂℙ¹` — instanton number `d`!)
2. Exact Fubini–Study instanton energy / topological charge integral for the
   degree-`d` rational map `w_d(z) = z^d : ℂℙ¹ → ℂℙ¹` (`d ≥ 1`):
   in polar coordinates (`r = |z|`, `1 / π ∫_0^{2π} ∫_0^∞ |w_d'|^2 / (1 + |w_d|^2)^2 r dr dθ`),
   the radial energy integral on `[0, R]` equals
   `∫_0^R 2 d² r^{2d - 1} / (1 + r^{2d})² dr = d * (1 - 1 / (1 + R^{2d}))`,
   strictly less than `d`, and **tending to `d`** as `R → +∞`!
3. Degree preservation / multiplicativity: for `d, e : ℕ`, `d * e = 1 ↔ d = 1 ∧ e = 1`
   (so a composition of nonconstant holomorphic maps preserves instanton number
   1 iff each factor has degree 1).

Not formalized: holomorphic maps `ℂℙ^n → ΩG` or the Atiyah–Donaldson
correspondence with 4D Yang–Mills instantons.

Credit: @yhay81
-/

namespace OMA.S_mo_314501

/-- Veronese holomorphic map `ℂ² → ℂ^{d+1}`, `(z₀, z₁) ↦ (z₀^{d-j} z₁^j)_{j=0}^d`. -/
def veronese (d : ℕ) (z₀ z₁ : ℂ) (j : Fin (d + 1)) : ℂ :=
  z₀ ^ (d - j.val) * z₁ ^ j.val

/-- Degree-`d` homogeneity, nonvanishing off `(0,0)`, exact binomial Fubini–Study norm pullback `(‖z₀‖² + ‖z₁‖²)^d`, exact `w_d(z) = z^d` instanton charge integral tending to `d`, and degree-1 multiplicativity. -/
theorem main : (∀ (d : ℕ) (c z₀ z₁ : ℂ), 1 ≤ d → (∀ j : Fin (d + 1), veronese d (c * z₀) (c * z₁) j = c ^ d * veronese d z₀ z₁ j) ∧ ((∀ j : Fin (d + 1), veronese d z₀ z₁ j = 0) ↔ z₀ = 0 ∧ z₁ = 0) ∧ (∑ j : Fin (d + 1), (Nat.choose d j.val : ℝ) * ‖veronese d z₀ z₁ j‖ ^ 2) = (‖z₀‖ ^ 2 + ‖z₁‖ ^ 2) ^ d) ∧ (∀ (d : ℕ) (R : ℝ), 1 ≤ d → 0 ≤ R → (∫ r in (0 : ℝ)..R, 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2) = (d : ℝ) * (1 - 1 / (1 + R ^ (2 * d))) ∧ (∫ r in (0 : ℝ)..R, 2 * (d : ℝ) ^ 2 * r ^ (2 * d - 1) / (1 + r ^ (2 * d)) ^ 2) < (d : ℝ)) ∧ (∀ d : ℕ, 1 ≤ d → Filter.Tendsto (fun R : ℝ => (d : ℝ) * (1 - 1 / (1 + R ^ (2 * d)))) Filter.atTop (nhds (d : ℝ))) ∧ (∀ d e : ℕ, d * e = 1 ↔ d = 1 ∧ e = 1) := by sorry

end OMA.S_mo_314501
