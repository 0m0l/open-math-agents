import Mathlib

/-!
# Weighted Laplace–Beltrami eigenvalues, orthogonality, monotonicity, and 1D Weyl law

Source: https://mathoverflow.net/q/416308 (question body: weighted eigenvalue
problem `-Δ_g φ = λ ρ φ` with positive weight `ρ > 0`, discrete spectrum and
eigenfunctions, Weyl's law, and quantitative eigenfunction bounds).

Formalized results:
1. Discrete weighted symmetric elliptic eigenvalue problem `L φ = λ ρ · φ`
   (`Lᵀ = L`, `∀ u, 0 ≤ uᵀ L u`, `∀ i, 0 < ρ i`):
   - Nonnegativity of every generalized eigenvalue (`0 ≤ λ`), with `λ = 0` iff
     `φᵀ L φ = 0`.
   - Exact Rayleigh quotient identity `λ = (φᵀ L φ) / (∑ ρ_i φ_i^2)`.
   - Exact `ρ`-weighted orthogonality of eigenfunctions belonging to distinct
     eigenvalues: `λ₁ ≠ λ₂ → ∑ ρ_i φ_i ψ_i = 0`.
   - Pointwise weight monotonicity: if `0 < ρ₁ i ≤ ρ₂ i` for all `i`, then for
     every nonzero `u`, the Rayleigh quotient decreases
     `R(u; ρ₂) ≤ R(u; ρ₁)`.
2. Exact 1D weighted Sturm–Liouville Dirichlet model `-φ'' = λ c φ` on `[0, π]`
   (`c > 0`, constant positive weight):
   - Exact eigenfunctions `φ_k(x) = sin(k x)` satisfy `-φ_k''(x) = (k^2 / c) c φ_k(x)`
     and Dirichlet boundary conditions `φ_k(0) = φ_k(π) = 0`.
   - Exact `c`-weighted `L^2([0, π])` orthogonality for distinct `j ≠ k ∈ ℕ`.
   - Exact `c`-weighted normalization `∫_0^π c sin^2(k x) dx = c π / 2` for
     `k ≥ 1`, giving normalized eigenfunctions `ψ_k(x) = √(2/(c π)) sin(k x)`
     with exact uniform `L^∞` bound `|ψ_k(x)| ≤ √(2/(c π))`.
   - Exact 1D Weyl asymptotic ratio `λ_k / k^2 = 1 / c` for all `k ≥ 1`.

Not formalized: discrete spectrum theorem, Weyl's law, or `L^p_δ` eigenfunction
bounds on general asymptotically Euclidean Riemannian manifolds.

Credit: @yhay81
-/

namespace OMA.S_mo_416308

/-- Weighted `L^2` inner product `∑ ρ_i u_i v_i`. -/
noncomputable def wInner (m : ℕ) (ρ u v : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, ρ i * u i * v i

/-- Generalized Rayleigh quotient `(uᵀ L u) / (∑ ρ_i u_i^2)`. -/
noncomputable def wRayleigh (m : ℕ) (L : Matrix (Fin m) (Fin m) ℝ) (ρ u : Fin m → ℝ) : ℝ :=
  dotProduct u (L.mulVec u) / wInner m ρ u u

/-- Exact 1D Dirichlet eigenfunction `sin(k x)`. -/
noncomputable def dirEig (k : ℕ) (x : ℝ) : ℝ :=
  Real.sin ((k : ℝ) * x)

/-- Weighted eigenvalue positivity, Rayleigh quotient, orthogonality, weight monotonicity, and the 1D weighted Sturm–Liouville Dirichlet spectrum with Weyl ratio and uniform bound. -/
theorem main : (∀ (m : ℕ) (L : Matrix (Fin m) (Fin m) ℝ) (ρ φ ψ : Fin m → ℝ) (lam₁ lam₂ : ℝ), Matrix.transpose L = L → (∀ u : Fin m → ℝ, 0 ≤ dotProduct u (L.mulVec u)) → (∀ i, 0 < ρ i) → φ ≠ 0 → L.mulVec φ = (fun i => lam₁ * (ρ i * φ i)) → L.mulVec ψ = (fun i => lam₂ * (ρ i * ψ i)) → 0 < wInner m ρ φ φ ∧ 0 ≤ lam₁ ∧ lam₁ = wRayleigh m L ρ φ ∧ (lam₁ = 0 ↔ dotProduct φ (L.mulVec φ) = 0) ∧ (lam₁ ≠ lam₂ → wInner m ρ φ ψ = 0)) ∧ (∀ (m : ℕ) (L : Matrix (Fin m) (Fin m) ℝ) (ρ₁ ρ₂ u : Fin m → ℝ), (∀ v : Fin m → ℝ, 0 ≤ dotProduct v (L.mulVec v)) → (∀ i, 0 < ρ₁ i) → (∀ i, ρ₁ i ≤ ρ₂ i) → u ≠ 0 → wRayleigh m L ρ₂ u ≤ wRayleigh m L ρ₁ u) ∧ (∀ (c : ℝ) (j k : ℕ) (x : ℝ), 0 < c → 1 ≤ k → dirEig k 0 = 0 ∧ dirEig k Real.pi = 0 ∧ -(deriv (deriv (dirEig k)) x) = ((k : ℝ) ^ 2 / c) * (c * dirEig k x) ∧ ((k : ℝ) ^ 2 / c) / (k : ℝ) ^ 2 = 1 / c ∧ (j ≠ k → (∫ t in (0 : ℝ)..Real.pi, c * dirEig j t * dirEig k t) = 0) ∧ (∫ t in (0 : ℝ)..Real.pi, c * (dirEig k t) ^ 2) = c * Real.pi / 2 ∧ |Real.sqrt (2 / (c * Real.pi)) * dirEig k x| ≤ Real.sqrt (2 / (c * Real.pi))) := by sorry

end OMA.S_mo_416308
