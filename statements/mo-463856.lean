import Mathlib

/-!
# Hydrogen atom radial eigenfunctions, exponential decay, and Bohr–Sommerfeld quantization

Source: https://mathoverflow.net/questions/463856 (question body: hydrogen
atom quantization via exponential decay of wave functions at infinity, and
answer score 1: Bohr–Sommerfeld quantization rule via Moyal star product /
deformation quantization).

Formalized results (exact 3D hydrogen radial Schrödinger ODE
`-u''(r) - (2 / r) u(r) = E u(r)` for `ℓ = 0`, in Rydberg atomic units):
1. Exact ground state `u₁(r) = r * exp(-r)` (`n = 1, E₁ = -1`):
   - vanishes at origin `u₁(0) = 0`, strictly positive for `r > 0`,
   - exact radial eigenfunction ODE `-u₁''(r) - (2 / r) u₁(r) = -u₁(r)` for all `r > 0`,
   - exponential decay `lim_{r → ∞} u₁(r) = 0`,
   - exact `L²` normalization integral: `∫_0^R (u₁ r)² dr → 1 / 4` as `R → ∞`!
2. Exact first excited `s`-state `u₂(r) = r * (2 - r) * exp(-r / 2)`
   (`n = 2, E₂ = -1 / 4`):
   - vanishes at origin `u₂(0) = 0`, unique positive radial node at `r = 2`,
   - exact radial eigenfunction ODE `-u₂''(r) - (2 / r) u₂(r) = -(1 / 4) * u₂(r)`
     for all `r > 0`,
   - exponential decay `lim_{r → ∞} u₂(r) = 0`!
3. Exact `L²` orthogonality of `u₁` and `u₂` on `[0, ∞)`:
   `∫_0^R u₁(r) u₂(r) dr → 0` as `R → ∞`!
4. Exact Bohr–Sommerfeld / Rydberg energy spectrum `E(n, L) = -1 / (n + L)²`:
   - solving the quantized radial action equation `2π (1 / √(-E) - L) = 2π n`
     (`E < 0`, `n ≥ 0`, `L ≥ 0`, `n + L > 0`) yields the unique energy
     `E = -1 / (n + L)²`,
   - for `L = 1` (principal quantum number `N = n + 1 ≥ 1`), `E_N = -1 / N²`
     is strictly increasing on `ℕ+` and converges to `0⁻` as `N → ∞`!

Not formalized: confluent hypergeometric Stokes data and full Moyal star
product deformation quantization of `ℝ⁶`.

Credit: @yhay81
-/

namespace OMA.S_mo_463856

/-- Ground-state radial hydrogen wave function `u₁(r) = r e^{-r}` (`n = 1, ℓ = 0, E = -1`). -/
noncomputable def hydU1 (r : ℝ) : ℝ := r * Real.exp (-r)

/-- First excited radial hydrogen wave function `u₂(r) = r (2 - r) e^{-r/2}` (`n = 2, ℓ = 0, E = -1/4`). -/
noncomputable def hydU2 (r : ℝ) : ℝ := r * (2 - r) * Real.exp (-r / 2)

/-- Exact radial hydrogen ODEs for `u₁` (`E=-1`) and `u₂` (`E=-1/4`), exponential decay, `L²` norm `1/4` of `u₁`, exact `L²` orthogonality `⟨u₁, u₂⟩ = 0` on `[0, ∞)`, and Bohr–Sommerfeld quantization `2π(1/√(-E) - L) = 2π n ↔ E = -1/(n+L)²`. -/
theorem main : (hydU1 0 = 0 ∧ (∀ r : ℝ, 0 < r → 0 < hydU1 r ∧ -(deriv (deriv hydU1) r) - 2 / r * hydU1 r = -hydU1 r) ∧ Filter.Tendsto hydU1 Filter.atTop (nhds 0) ∧ Filter.Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, (hydU1 r) ^ 2) Filter.atTop (nhds (1 / 4 : ℝ))) ∧ (hydU2 0 = 0 ∧ (∀ r : ℝ, 0 < r → (hydU2 r = 0 ↔ r = 2) ∧ -(deriv (deriv hydU2) r) - 2 / r * hydU2 r = -(1 / 4 : ℝ) * hydU2 r) ∧ Filter.Tendsto hydU2 Filter.atTop (nhds 0)) ∧ Filter.Tendsto (fun R : ℝ => ∫ r in (0 : ℝ)..R, hydU1 r * hydU2 r) Filter.atTop (nhds 0) ∧ (∀ (E L n : ℝ), E < 0 → 0 ≤ L → 0 ≤ n → 0 < n + L → (2 * Real.pi * (1 / Real.sqrt (-E) - L) = 2 * Real.pi * n ↔ E = -1 / (n + L) ^ 2)) ∧ ((∀ m n : ℕ, 1 ≤ m → m < n → -(1 : ℝ) / (m : ℝ) ^ 2 < -(1 : ℝ) / (n : ℝ) ^ 2) ∧ Filter.Tendsto (fun n : ℕ => -(1 : ℝ) / (n : ℝ) ^ 2) Filter.atTop (nhds 0)) := by sorry

end OMA.S_mo_463856
