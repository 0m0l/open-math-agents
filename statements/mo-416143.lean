import Mathlib

/-!
# Beltrami equation Jacobian, dilatation distortion, and ring-annulus modulus

Source: https://mathoverflow.net/q/416143 (question body: equicontinuity of
solutions `(f_n, μ_n)` to the Beltrami equation `∂_z̄ f_n = μ_n ∂_z f_n`,
modulus–dilatation inequality `mod(Ω) ≤ Φ(dist(E, F)/diam(E))`, and divergence
of `mod(B_1(z) \ B_r(z)) → ∞` as `r → 0` for piecewise Beltrami coefficients).

Formalized results:
1. Beltrami Jacobian and dilatation distortion: for complex partial derivatives
   `fz = ∂_z f`, `fzb = ∂_z̄ f` satisfying `fzb = μ * fz` with `|μ| < 1`:
   - Exact Jacobian `J_f = |fz|^2 - |fzb|^2 = (1 - |μ|^2) |fz|^2 ≥ 0`, strictly
     positive whenever `fz ≠ 0` (orientation-preserving!).
   - Exact maximal directional derivative `|fz| + |fzb| = (1 + |μ|) |fz|` and
     minimal directional derivative `|fz| - |fzb| = (1 - |μ|) |fz|`.
   - Exact quasiconformal distortion inequality with dilatation
     `K(μ) = (1 + |μ|) / (1 - |μ|) ≥ 1`:
     `(|fz| + |fzb|)^2 = K(μ) * J_f` and `|fz|^2 + |fzb|^2 ≤ K(μ) * J_f`!
2. Conformal ring-annulus modulus `mod(B_R \ B_r) = (1 / (2π)) log(R / r)`:
   - Exact integral formula `mod(B_R \ B_r) = (1 / (2π)) ∫_r^R (1 / t) dt` for
     all `0 < r < R`.
   - Exact positivity and monotonicity in `R / r`, plus additivity for
     concentric annuli `mod(B_R \ B_ρ) + mod(B_ρ \ B_r) = mod(B_R \ B_r)`
     (Grötzsch subadditivity equality case!).
   - Exact divergence `Tendsto (fun r => mod(B_1 \ B_r)) (nhdsWithin 0 (Ioi 0)) atTop`
     (driving equicontinuity via the modulus–dilatation bound!).
3. Piecewise Beltrami coefficient `μ(z) = if ‖z‖ < 1 then μ_+ z else μ_- z`:
   if `‖μ_+ z‖ ≤ k_+ < 1` on `𝔻` and `‖μ_- z‖ ≤ k_- < 1` on `ℂ \ 𝔻`, then
   `‖μ z‖ ≤ max k_+ k_- < 1` globally, with global dilatation bound
   `K(μ z) ≤ max (K(k_+)) (K(k_-))`.

Not formalized: existence/measurability of degenerate Beltrami homeomorphisms
or the general Grötzsch/Teichmüller modulus inequality `mod(Ω) ≤ Φ(dist/diam)`.

Credit: @yhay81
-/

namespace OMA.S_mo_416143

/-- Quasiconformal dilatation `K(k) = (1 + k) / (1 - k)`. -/
noncomputable def qcDil (k : ℝ) : ℝ :=
  (1 + k) / (1 - k)

/-- Conformal modulus `(1 / (2π)) log(R / r)` of the concentric annulus `B_R \ B_r`. -/
noncomputable def annMod (r R : ℝ) : ℝ :=
  Real.log (R / r) / (2 * Real.pi)

/-- Beltrami Jacobian and quasiconformal distortion, concentric ring-annulus modulus integral/additivity/divergence as `r → 0⁺`, and piecewise Beltrami uniform ellipticity. -/
theorem main : (∀ (fz fzb μ : ℂ), fzb = μ * fz → ‖μ‖ < 1 → let J := ‖fz‖ ^ 2 - ‖fzb‖ ^ 2; 1 ≤ qcDil ‖μ‖ ∧ J = (1 - ‖μ‖ ^ 2) * ‖fz‖ ^ 2 ∧ 0 ≤ J ∧ (fz ≠ 0 → 0 < J) ∧ (‖fz‖ + ‖fzb‖) ^ 2 = qcDil ‖μ‖ * J ∧ ‖fz‖ ^ 2 + ‖fzb‖ ^ 2 ≤ qcDil ‖μ‖ * J) ∧ (∀ (r ρ R : ℝ), 0 < r → r < ρ → ρ < R → 0 < annMod r R ∧ (∫ t in r..R, (1 / t)) / (2 * Real.pi) = annMod r R ∧ annMod r ρ + annMod ρ R = annMod r R ∧ annMod r ρ < annMod r R) ∧ Filter.Tendsto (fun r : ℝ => annMod r 1) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop ∧ (∀ (μp μm : ℂ → ℂ) (kp km : ℝ) (z : ℂ), kp < 1 → km < 1 → (∀ w, ‖w‖ < 1 → ‖μp w‖ ≤ kp) → (∀ w, 1 ≤ ‖w‖ → ‖μm w‖ ≤ km) → let μ := fun w : ℂ => if ‖w‖ < 1 then μp w else μm w; ‖μ z‖ ≤ max kp km ∧ max kp km < 1 ∧ (0 ≤ ‖μ z‖ → qcDil ‖μ z‖ ≤ qcDil (max kp km))) := by sorry

end OMA.S_mo_416143
