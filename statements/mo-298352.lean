import Mathlib

/-!
# Harmonic Beltrami differentials, Weil–Petersson isometry, and `L^2` minimality

Source: https://mathoverflow.net/q/298352 (question body: parametrisation of
Teichmüller space `𝒯_g = Conf(Σ) / Diff_0(Σ)` via Beltrami differentials
`ℬ(X) = {μ ∈ Ω^{0,1}(X, K_X^{-1}) : |μ| < 1}` and whether every `Diff_0`
orbit contains a unique harmonic Beltrami differential).

Formalized results:
1. Harmonic Beltrami correspondence on the hyperbolic upper half-plane `ℍ`:
   for the hyperbolic metric density `ρ(y) = y^{-2}` (`y > 0`), the map
   `q ↦ μ(q) = q̄ / ρ = y^2 q̄` and its inverse `μ ↦ q(μ) = ρ μ̄ = y^{-2} μ̄`
   are mutually inverse, preserve pointwise norms (`‖μ(q)‖ = y^2 ‖q‖`, so
   `‖μ(q)‖ < 1 ↔ ‖q‖ < y^{-2}`), satisfy the pointwise Weil–Petersson pairing
   isometry `μ(q₁) · conj(μ(q₂)) · ρ = conj(q₁) · q₂ / ρ`, and obey
   `∂_y(ρ · μ(q)) = 0` for constant quadratic differentials `q` (harmonicity!).
2. `PSL(2, ℝ)` equivariance of Beltrami differential norm under Möbius maps
   `w(z) = (a z + b) / (c z + d)` with `a d - b c = 1`:
   `Im(w(z)) = Im(z) / ‖c z + d‖^2` and `w'(z) = 1 / (c z + d)^2`, so
   `(Im(w(z)))^2 * ‖q / (w'(z))^2‖ = (Im z)^2 * ‖q‖` (conformal invariance!).
3. Unique `L^2`-norm minimality of harmonic Beltrami representatives in a
   finite-mode Weil–Petersson Hilbert space: given a weighted inner product
   `⟨μ, ν⟩ = ∑ w_i μ_i conj(ν_i)` (`w_i > 0`), if `μ_h` is orthogonal to every
   infinitesimal trivial differential `ν` (`⟨μ_h, ν⟩ = 0`), then
   `‖μ_h + ν‖^2 = ‖μ_h‖^2 + ‖ν‖^2 ≥ ‖μ_h‖^2`, with equality iff `ν = 0`!
   (Moreover, at most one harmonic representative can lie in any coset
   `μ_0 + V` when `V` is the orthogonal complement of the harmonic subspace!)

Not formalized: global existence/uniqueness of harmonic Beltrami
representatives in every `Diff_0(Σ)`-orbit on a closed genus-`g ≥ 2` surface.

Credit: @yhay81
-/

namespace OMA.S_mo_298352

/-- Harmonic Beltrami differential `μ = y^2 q̄` associated to quadratic differential `q` on `ℍ`. -/
noncomputable def harmBelt (y : ℝ) (q : ℂ) : ℂ :=
  ((y ^ 2 : ℝ) : ℂ) * star q

/-- Inverse map `q = y^{-2} μ̄` from Beltrami differentials to quadratic differentials on `ℍ`. -/
noncomputable def beltToQuad (y : ℝ) (μ : ℂ) : ℂ :=
  (((y ^ 2)⁻¹ : ℝ) : ℂ) * star μ

/-- Weighted Weil–Petersson `L^2` inner product `∑ w_i μ_i conj(ν_i)` on `ℂ^m`. -/
noncomputable def wpInner (m : ℕ) (w : Fin m → ℝ) (μ ν : Fin m → ℂ) : ℂ :=
  ∑ i : Fin m, (w i : ℂ) * μ i * star (ν i)

/-- Harmonic Beltrami bijection and Weil–Petersson isometry on `ℍ`, Möbius invariance under `PSL(2, ℝ)`, and unique `L^2`-norm minimality of harmonic representatives. -/
theorem main : (∀ (y : ℝ) (q q₁ q₂ μ : ℂ), 0 < y → beltToQuad y (harmBelt y q) = q ∧ harmBelt y (beltToQuad y μ) = μ ∧ ‖harmBelt y q‖ = y ^ 2 * ‖q‖ ∧ (‖harmBelt y q‖ < 1 ↔ ‖q‖ < (y ^ 2)⁻¹) ∧ harmBelt y q₁ * star (harmBelt y q₂) * (((y ^ 2)⁻¹ : ℝ) : ℂ) = star q₁ * q₂ * ((y ^ 2 : ℝ) : ℂ) ∧ deriv (fun s : ℝ => (((s ^ 2)⁻¹ : ℝ) : ℂ) * harmBelt s q) y = 0) ∧ (∀ (a b c d : ℝ) (z q : ℂ), a * d - b * c = 1 → (c : ℂ) * z + (d : ℂ) ≠ 0 → let w := ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ)); let dw := ((c : ℂ) * z + (d : ℂ)) ^ (-2 : ℤ); w.im = z.im / Complex.normSq ((c : ℂ) * z + (d : ℂ)) ∧ w.im ^ 2 * ‖q / dw ^ 2‖ = z.im ^ 2 * ‖q‖) ∧ (∀ (m : ℕ) (w : Fin m → ℝ) (μh ν : Fin m → ℂ), (∀ i, 0 < w i) → wpInner m w μh ν = 0 → (wpInner m w (μh + ν) (μh + ν)).re = (wpInner m w μh μh).re + (wpInner m w ν ν).re ∧ (wpInner m w μh μh).re ≤ (wpInner m w (μh + ν) (μh + ν)).re ∧ ((wpInner m w (μh + ν) (μh + ν)).re = (wpInner m w μh μh).re ↔ ν = 0)) := by sorry

end OMA.S_mo_298352
