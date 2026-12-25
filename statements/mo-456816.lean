import Mathlib

/-!
# Discrete Schrödinger operator and norm conservation under time-dependent noise

Source: https://mathoverflow.net/questions/456816 (question body: discrete
Schrödinger operator `H = -Δ + V(x)` and time-dependent noisy potential
`H_t = -Δ + V(t, x)` on `ℤ^d` with unitary dynamical evolution `e^{-itH}`).

Formalized results (on the finite periodic 1D lattice `ZMod N`, `N ≥ 3`, with
arbitrary real potential `V : ZMod N → ℝ` and time-dependent real noise
`V(t, j)`):
1. Discrete Laplacian `(Δ ψ)_j = ψ_{j+1} - 2 ψ_j + ψ_{j-1}` and Hamiltonian
   `H_V ψ = -Δ ψ + V · ψ`:
   - Exact summation-by-parts (Dirichlet energy) identity:
     `∑_j star(φ_j) (-Δ ψ)_j = ∑_j star(φ_{j+1} - φ_j) (ψ_{j+1} - ψ_j)`.
   - Exact Hermitian symmetry `⟨φ, H_V ψ⟩ = ⟨H_V φ, ψ⟩` (so `H_V` is self-adjoint
     with real quadratic form `⟨ψ, H_V ψ⟩ ∈ ℝ`).
2. Exact Rayleigh-quotient spectral bounds:
   if `m ≤ V j ≤ M` for all `j`, then
   `m * ∑ |ψ_j|² ≤ Re ⟨ψ, H_V ψ⟩ ≤ (4 + M) * ∑ |ψ_j|²`,
   and the Dirichlet energy is nonnegative (`0 ≤ ∑ |ψ_{j+1} - ψ_j|²`).
3. Exact `L²` probability/mass conservation under ANY time-dependent real
   potential `V(t, j)`:
   if `i ψ'(t) = H_{V(t)} ψ(t)` on `[0, T]`, then
   `d/dt ∑ |ψ_j(t)|² = 0` for all `t`, hence `∑ |ψ_j(T)|² = ∑ |ψ_j(0)|²`
   (unitarity persists for arbitrary time-dependent Anderson noise!).

Not formalized: infinite-volume `ℤ^d` random Schrödinger operators and
exponential dynamical localization / spectral delocalization theorems.

Credit: @yhay81
-/

namespace OMA.S_mo_456816

/-- Discrete periodic 1D Schrödinger Hamiltonian `(H_V ψ)_j = -(ψ_{j+1} - 2 ψ_j + ψ_{j-1}) + V_j ψ_j`. -/
def discSchrod (N : ℕ) (V : ZMod N → ℝ) (ψ : ZMod N → ℂ) (j : ZMod N) : ℂ :=
  -(ψ (j + 1) - 2 * ψ j + ψ (j - 1)) + (V j : ℂ) * ψ j

/-- Discrete Hermitian inner product `⟨φ, ψ⟩ = ∑_j star(φ_j) ψ_j`. -/
def l2Inner (N : ℕ) [NeZero N] (φ ψ : ZMod N → ℂ) : ℂ := ∑ j : ZMod N, star (φ j) * ψ j

/-- Discrete `L²` squared norm `∑_j ‖ψ_j‖²`. -/
def l2NormSq (N : ℕ) [NeZero N] (ψ : ZMod N → ℝ) : ℝ := ∑ j : ZMod N, (ψ j) ^ 2

/-- Complex discrete `L²` squared norm `∑_j normSq(ψ_j)`. -/
def cNormSq (N : ℕ) [NeZero N] (ψ : ZMod N → ℂ) : ℝ := ∑ j : ZMod N, Complex.normSq (ψ j)

/-- Summation by parts, self-adjointness, spectral bounds `[m, 4 + M]`, and exact `L²` mass conservation for time-dependent discrete Schrödinger evolution `i ψ'(t) = (-Δ + V(t)) ψ(t)`. -/
theorem main : (∀ (N : ℕ) [NeZero N] (V : ZMod N → ℝ) (φ ψ : ZMod N → ℂ), l2Inner N φ (discSchrod N V ψ) = (∑ j : ZMod N, star (φ (j + 1) - φ j) * (ψ (j + 1) - ψ j)) + ∑ j : ZMod N, (V j : ℂ) * star (φ j) * ψ j) ∧ (∀ (N : ℕ) [NeZero N] (V : ZMod N → ℝ) (φ ψ : ZMod N → ℂ), l2Inner N φ (discSchrod N V ψ) = star (l2Inner N ψ (discSchrod N V φ)) ∧ (l2Inner N ψ (discSchrod N V ψ)).im = 0) ∧ (∀ (N : ℕ) [NeZero N] (V : ZMod N → ℝ) (m M : ℝ) (ψ : ZMod N → ℂ), (∀ j, m ≤ V j ∧ V j ≤ M) → m * cNormSq N ψ ≤ (l2Inner N ψ (discSchrod N V ψ)).re ∧ (l2Inner N ψ (discSchrod N V ψ)).re ≤ (4 + M) * cNormSq N ψ) ∧ (∀ (N : ℕ) [NeZero N] (V : ℝ → ZMod N → ℝ) (ψ : ℝ → ZMod N → ℂ) (T : ℝ), 0 ≤ T → (∀ t ∈ Set.uIcc (0 : ℝ) T, ∀ j : ZMod N, HasDerivAt (fun s => ψ s j) ((-Complex.I) * discSchrod N (V t) (ψ t) j) t) → (∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt (fun s => cNormSq N (ψ s)) 0 t) ∧ cNormSq N (ψ T) = cNormSq N (ψ 0)) := by sorry

end OMA.S_mo_456816
