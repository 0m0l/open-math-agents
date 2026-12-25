import Mathlib

/-!
# Thurston earthquake shears, Wolpert cosine formula, and antipode map on `𝒯(S)`

Source: https://mathoverflow.net/q/211581 (question body: Thurston's earthquake
identification `T_S 𝒯 ≅ ℳℒ(S)`, Weil–Petersson symplectic form as generalized
intersection pairing, and the antipode map `v ↦ -v` on tangent vectors to
Teichmüller space).

Formalized results:
1. One-parameter left earthquake shear subgroup `E(t) = [[1, t], [0, 1]] ∈ SL(2, ℝ)`:
   - `det E(t) = 1`, `E(0) = I`, `E(s + t) = E(s) E(t)`.
   - Exact antipode: `E(-t) = E(t)⁻¹` (left shear of weight `t` reverses to
     right shear of weight `t`!), with opposite infinitesimal generator
     `(d/dt)|₀ E(-t) = -(d/dt)|₀ E(t)`.
2. Exact trace variation under a left earthquake across a transverse geodesic
   `γ = [[a, b], [c, d]]`:
   - `tr(E(t) γ) = tr(γ) + t c`, linear in `t`, with `(d/dt)|₀ tr(E(t) γ) = c`.
   - Antipode negates first variation of trace:
     `(d/dt)|₀ tr(E(-t) γ) = -((d/dt)|₀ tr(E(t) γ))`.
3. Wolpert's cosine formula for the Weil–Petersson symplectic pairing
   `ω_WP(E_α, E_β) = ∑_p cos(θ_p)`:
   - Skew-symmetry under swapping `α` and `β` (angles `θ_p ↦ π - θ_p`, since
     `cos(π - θ) = -cos θ`).
   - Exact negation under the antipode `ω_WP(-E_α, E_β) = -ω_WP(E_α, E_β)`,
     orthogonal vanishing at `θ = π / 2`, and `θ = π / 3` vs `2 π / 3` example.
4. Exact Fenchel–Nielsen / Kerckhoff hyperbolic twist convexity:
   for `A(t) = diag(e^{t/2}, e^{-t/2})`, `B(s) = [[cosh s, sinh s], [sinh s, cosh s]]`,
   we have `tr(A(t) B(s) A(t)) = 2 cosh s · cosh t`, which is even under the
   antipode `t ↦ -t`, attains its strict global minimum at `t = 0`, and has
   strictly positive second derivative `2 cosh s · cosh t > 0` everywhere!

Not formalized: Thurston's global earthquake theorem on arbitrary closed
hyperbolic surfaces or the combinatorial train-track description of `-v` in
`ℳℒ(S)`.

Credit: @yhay81
-/

namespace OMA.S_mo_211581

/-- Left earthquake shear matrix `[[1, t], [0, 1]] ∈ SL(2, ℝ)`. -/
def shearE (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, t], ![0, 1]]

/-- Hyperbolic twist length trace profile `2 cosh s * cosh t`. -/
noncomputable def twistTrace (s t : ℝ) : ℝ :=
  2 * Real.cosh s * Real.cosh t

/-- Left earthquake shear subgroup and antipode inversion, linear trace variation, Wolpert cosine-formula skew-symmetry, and Kerckhoff twist-trace convexity. -/
theorem main : (∀ (s t : ℝ) (γ : Matrix (Fin 2) (Fin 2) ℝ), (shearE t).det = 1 ∧ shearE 0 = 1 ∧ shearE (s + t) = shearE s * shearE t ∧ shearE (-t) = (shearE t)⁻¹ ∧ deriv (fun τ : ℝ => shearE (-τ) 0 1) 0 = -deriv (fun τ : ℝ => shearE τ 0 1) 0 ∧ (shearE t * γ).trace = γ.trace + t * γ 1 0 ∧ deriv (fun τ : ℝ => (shearE τ * γ).trace) 0 = γ 1 0 ∧ deriv (fun τ : ℝ => (shearE (-τ) * γ).trace) 0 = -deriv (fun τ : ℝ => (shearE τ * γ).trace) 0) ∧ (∀ (m : ℕ) (θ : Fin m → ℝ), (∑ p : Fin m, Real.cos (Real.pi - θ p)) = -(∑ p : Fin m, Real.cos (θ p)) ∧ Real.cos (Real.pi / 2) = 0 ∧ Real.cos (Real.pi / 3) = 1 / 2 ∧ Real.cos (2 * Real.pi / 3) = -(1 / 2)) ∧ (∀ s t : ℝ, twistTrace s (-t) = twistTrace s t ∧ twistTrace s 0 ≤ twistTrace s t ∧ (t ≠ 0 → twistTrace s 0 < twistTrace s t) ∧ deriv (fun τ : ℝ => deriv (twistTrace s) τ) t = twistTrace s t ∧ 0 < twistTrace s t) := by sorry

end OMA.S_mo_211581
