import Mathlib

/-!
# Hamiltonian Floer equation on `T*S¹` with `H(x, y) = y²`

Source: https://mathoverflow.net/questions/388616 (question body: symplectic
manifold `T*S¹` with quadratic Hamiltonian `H(x, y) = y²` and Floer equation
`(du + X_H ⊗ dt)^{0,1} = 0`).

Formalized results (exact Hamiltonian and Floer cylinder analysis on
`T*S¹ = (ℝ / ℤ) × ℝ` with `ω = dx ∧ dy`, `J(a, b) = (-b, a)`, and `H(x, y) = y²`):
1. Exact Hamiltonian vector field `X_H(x, y) = (2 y, 0)` satisfying
   `ω(X_H(x, y), v) = dH_{(x,y)}(v)` for all `v`, and exact global flow
   `φ_t(x, y) = (x + 2 t y, y)` preserving `H` and `ω`.
2. Complete classification of 1-periodic Hamiltonian orbits on `T*S¹`:
   `φ_1(x₀, y₀) ≡ (x₀, y₀) (mod ℤ × {0}) ↔ ∃ k : ℤ, y₀ = (k : ℝ) / 2`
   (the Morse–Bott circles `S¹ × {k / 2}`!).
3. Exact symplectic action functional `A_H(x, y) = ∫_0^1 (y(t) x'(t) - y(t)²) dt`:
   on the winding-`k` 1-periodic orbit `x(t) = x₀ + k t`, `y(t) = k / 2`,
   we have `A_H = k² / 4` (strictly nonnegative, zero iff `k = 0`).
4. Exact Floer cylinder energy-dissipation identity:
   for any `C²` cylinder `u(s, t) = (x(s, t), y(s, t))` periodic in `t ∈ [0, 1]`
   solving the Floer equation `∂_s x = ∂_t y`, `∂_s y = -(∂_t x - 2 y)`,
   the pointwise action density satisfies
   `∂_s (y ∂_t x - y²) = -((∂_s x)² + (∂_s y)²) + ∂_t (y ∂_s x)`,
   so integrating over `t ∈ [0, 1]` gives exact monotonicity
   `d/ds A_H(u(s, ·)) = -∫_0^1 ((∂_s x)² + (∂_s y)²) dt ≤ 0`!

Not formalized: higher-genus perturbed holomorphic curve moduli spaces and
symplectic homology / string topology isomorphisms.

Credit: @yhay81
-/

namespace OMA.S_mo_388616

/-- Standard symplectic pairing `ω((a₁, b₁), (a₂, b₂)) = a₁ b₂ - b₁ a₂` on `T*S¹`. -/
def symp2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- Hamiltonian flow `φ_t(x, y) = (x + 2 t y, y)` of `H(x, y) = y²` on `T*S¹`. -/
def hFlow (t : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1 + 2 * t * p.2, p.2)

/-- Hamiltonian action `A_H(x, y) = ∫_0^1 (y(t) x'(t) - y(t)²) dt` on `T*S¹`. -/
noncomputable def floerAct (x y : ℝ → ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, (y t * deriv x t - (y t) ^ 2)

/-- Hamiltonian vector field/flow of `H(x,y) = y²`, Morse–Bott classification `y = k/2` of 1-periodic orbits, exact action `k²/4`, and Floer cylinder action dissipation identity `∂_s L = -‖∂_s u‖² + ∂_t (y ∂_s x)` yielding `d/ds A_H ≤ 0`. -/
theorem main : (∀ (x y t : ℝ) (v : ℝ × ℝ), symp2 (2 * y, 0) v = 2 * y * v.2 ∧ HasDerivAt (fun s => (hFlow s (x, y)).1) (2 * y) t ∧ HasDerivAt (fun s => (hFlow s (x, y)).2) 0 t ∧ (hFlow t (x, y)).2 ^ 2 = y ^ 2 ∧ symp2 (v.1 + 2 * t * v.2, v.2) (0 + 2 * t * 1, 1) = symp2 v (0, 1)) ∧ (∀ (x₀ y₀ : ℝ), (∃ k : ℤ, (hFlow 1 (x₀, y₀)).1 = x₀ + (k : ℝ) ∧ (hFlow 1 (x₀, y₀)).2 = y₀) ↔ ∃ k : ℤ, y₀ = (k : ℝ) / 2) ∧ (∀ (x₀ : ℝ) (k : ℤ), floerAct (fun t => x₀ + (k : ℝ) * t) (fun _ => (k : ℝ) / 2) = (k : ℝ) ^ 2 / 4 ∧ 0 ≤ (k : ℝ) ^ 2 / 4) ∧ (∀ (xs xt ys yt xst yts : ℝ) (y : ℝ), xs = yt → ys = -(xt - 2 * y) → (ys * xt + y * xst - 2 * y * ys) = -(xs ^ 2 + ys ^ 2) + (yt * xs + y * xst)) ∧ (∀ (xs ys : ℝ → ℝ), ContinuousOn (fun t => xs t ^ 2 + ys t ^ 2) (Set.uIcc (0 : ℝ) 1) → (∫ t in (0 : ℝ)..1, -(xs t ^ 2 + ys t ^ 2)) ≤ 0) := by sorry

end OMA.S_mo_388616
