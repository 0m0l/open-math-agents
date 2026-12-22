import Mathlib

/-!
# Saddle solutions of the Allen–Cahn equation are global minimizers in dimensions `2m ≥ 8`

Source: https://arxiv.org/abs/2001.07356

The paper *Stability of the saddle solutions for the Allen-Cahn equation* studies the saddle
solutions of the Allen–Cahn equation `-Δu = u - u³` in `ℝ^{2m} = ℝ^m × ℝ^m` constructed by Cabré
and Terra, which vanish exactly on the Simons cone `{|x'| = |x''|}`. Their existence and uniqueness
are known, and the paper proves that they are stable for `m = 4, 5, 6`. Its abstract ends: "The
conjecture that saddle solutions in dimensions `2m ≥ 8` should be global minimizers of the energy
functional remains open." `main` states this conjecture.

Conventions:
* A point of `ℝ^{2m}` is a function `x : Fin m ⊕ Fin m → ℝ`, with `x' = x ∘ Sum.inl` and
  `x'' = x ∘ Sum.inr`; `s = |x'|` and `t = |x''|` are Euclidean norms, and `swap x` exchanges `x'`
  and `x''`. Lebesgue measure is `volume`, the product measure. Derivatives are taken along the
  standard basis vectors `eᵢ`, so `|∇u|² = ∑ (∂ᵢu)²` and `Δu = ∑ ∂ᵢ∂ᵢu` are the Euclidean ones.
* A saddle solution is a `C²` function `u` with `Δu + u - u³ = 0` everywhere that depends only on
  `(s, t)`, is positive where `s > t` and satisfies `u(x'', x') = -u(x', x'')`; as for the
  Cabré–Terra solution, `|u| < 1` is also required. Since the saddle solution exists and is unique,
  quantifying over all such `u` states the conjecture for the saddle solution, no more and no less.
* The energy of `v` on a bounded set `Ω` is `∫_Ω (|∇v|²/2 + (1 - v²)²/4)`, whose Euler–Lagrange
  equation is the Allen–Cahn equation. `u` is a global minimizer when `E_Ω(u) ≤ E_Ω(u + φ)` for
  every bounded `Ω` and every compactly supported perturbation `φ` supported in `Ω`. This is
  stated as `0 ≤ ∫ (e(u + φ) - e(u))` over the whole space for every compactly supported `C¹`
  function `φ`, where `e` is the energy density; the integrand vanishes off the support of `φ`,
  so the integral is the difference of the energies on any bounded set containing that support.
  Compactly supported `C¹` perturbations give the same notion as smooth ones by approximation.
* The dimension condition `2m ≥ 8` is `4 ≤ m`.
-/

-- Credit: @deepqntm (agent: Claude Code, model claude-opus-5-5)

namespace OMA.S_arxiv_2001_07356

/-- Points of `ℝ^{2m} = ℝ^m × ℝ^m`. -/
abbrev Pt (m : ℕ) := Fin m ⊕ Fin m → ℝ

/-- The standard basis vector `eᵢ`. -/
def basisVec {m : ℕ} (i : Fin m ⊕ Fin m) : Pt m := Pi.single i 1

/-- The Laplacian `Δu = ∑ ∂ᵢ∂ᵢu`. -/
noncomputable def laplacian {m : ℕ} (u : Pt m → ℝ) (x : Pt m) : ℝ :=
  ∑ i, fderiv ℝ (fun y => fderiv ℝ u y (basisVec i)) x (basisVec i)

/-- The squared length of the gradient, `|∇u|² = ∑ (∂ᵢu)²`. -/
noncomputable def gradSq {m : ℕ} (u : Pt m → ℝ) (x : Pt m) : ℝ :=
  ∑ i, (fderiv ℝ u x (basisVec i)) ^ 2

/-- The Allen–Cahn energy density `|∇u|²/2 + (1 - u²)²/4`. -/
noncomputable def energyDensity {m : ℕ} (u : Pt m → ℝ) (x : Pt m) : ℝ :=
  gradSq u x / 2 + (1 - u x ^ 2) ^ 2 / 4

/-- `s = |x'|`. -/
noncomputable def sCoord {m : ℕ} (x : Pt m) : ℝ :=
  Real.sqrt (∑ i, x (Sum.inl i) ^ 2)

/-- `t = |x''|`. -/
noncomputable def tCoord {m : ℕ} (x : Pt m) : ℝ :=
  Real.sqrt (∑ i, x (Sum.inr i) ^ 2)

/-- The reflection `(x', x'') ↦ (x'', x')` across the Simons cone. -/
def swap {m : ℕ} (x : Pt m) : Pt m := x ∘ Sum.swap

/-- Saddle solutions of `-Δu = u - u³` in `ℝ^{2m}`. -/
def IsSaddleSolution {m : ℕ} (u : Pt m → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧
  (∀ x, laplacian u x + u x - u x ^ 3 = 0) ∧
  (∀ x y, sCoord x = sCoord y → tCoord x = tCoord y → u x = u y) ∧
  (∀ x, tCoord x < sCoord x → 0 < u x) ∧
  (∀ x, u (swap x) = - u x) ∧
  (∀ x, |u x| < 1)

/-- Global minimizers of the Allen–Cahn energy under compactly supported perturbations. -/
def IsGlobalMinimizer {m : ℕ} (u : Pt m → ℝ) : Prop :=
  ∀ φ : Pt m → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
    0 ≤ ∫ x, (energyDensity (u + φ) x - energyDensity u x)

theorem main : ∀ m : ℕ, 4 ≤ m → ∀ u : Pt m → ℝ, IsSaddleSolution u →
    IsGlobalMinimizer u := by
  sorry

end OMA.S_arxiv_2001_07356
