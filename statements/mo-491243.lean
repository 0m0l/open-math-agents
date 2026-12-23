import Mathlib

/-!
# Elliptic equation with a gradient term is variational iff the drift form is exact
Source: https://mathoverflow.net/questions/491243

The asker considers `Δu + (θ, du)_g = f` and wants: it is the Euler-Lagrange equation of some
functional if and only if the 1-form `θ` is exact.  The asker's own sufficiency computation uses
the functional `∫ e^{-φ}(½|du|² + f u)`, whose Euler-Lagrange expression is a positive multiple
(`e^{-φ}`) of the equation, so "is the Euler-Lagrange equation" is understood up to a positive
smooth multiplier, as in the asker's computation.

Here the metric is the Euclidean one on `ℝⁿ` (any dimension `n`), `θ` is a 1-form given by its
component functions, `Δ` is the analyst's Laplacian `∑ ∂ᵢ²`, and `(θ, du) = ∑ θᵢ ∂ᵢ u`.
A functional is `u ↦ ∫ L(x, u(x), ∇u(x)) dx` for a smooth Lagrangian `L`, and its Euler-Lagrange
expression is `L_z - ∑ᵢ ∂ᵢ (L_{pᵢ})`, evaluated along `u`.

Claim: there are a smooth Lagrangian `L` and a smooth positive `μ` with
`EL(L)(u) = μ · (Δu + (θ, du) - f)` for every smooth `u` if and only if `θ = dφ` for a smooth `φ`.
The proof of necessity shows `μ θ = dμ` (so `φ = log μ`), using only second-order jets of test
functions.
-/

namespace OMA.S_mo_491243

open scoped ContDiff

/-- Partial derivative `∂ᵢ g (x)` on `ℝⁿ`. -/
noncomputable def pd {n : ℕ} (i : Fin n) (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ g x (Pi.single i 1)

/-- The analyst's Laplacian `∑ᵢ ∂ᵢ ∂ᵢ u`. -/
noncomputable def lap {n : ℕ} (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i, pd i (pd i u) x

/-- Euler-Lagrange expression `L_z(x,u,∇u) - ∑ᵢ ∂ᵢ [L_{pᵢ}(x,u,∇u)]` of the functional
`u ↦ ∫ L(x, u, ∇u)`, where `L` is a function of `(x, z, p)`. -/
noncomputable def eulerLagrange {n : ℕ}
    (L : (Fin n → ℝ) × ℝ × (Fin n → ℝ) → ℝ) (u : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  fderiv ℝ L (x, u x, fun j => pd j u x) (0, 1, 0)
    - ∑ i, pd i (fun y => fderiv ℝ L (y, u y, fun j => pd j u y) (0, 0, Pi.single i 1)) x

theorem main : ∀ (n : ℕ) (θ : (Fin n → ℝ) → (Fin n → ℝ)) (f : (Fin n → ℝ) → ℝ),
    ContDiff ℝ ∞ f →
    ((∃ (L : (Fin n → ℝ) × ℝ × (Fin n → ℝ) → ℝ) (μ : (Fin n → ℝ) → ℝ),
        ContDiff ℝ ∞ L ∧ ContDiff ℝ ∞ μ ∧ (∀ x, 0 < μ x) ∧
        ∀ u : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ u → ∀ x,
          eulerLagrange L u x = μ x * (lap u x + ∑ i, θ x i * pd i u x - f x))
      ↔ ∃ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ φ ∧ ∀ x i, pd i φ x = θ x i) := by
  sorry

end OMA.S_mo_491243
