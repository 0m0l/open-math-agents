import Mathlib

/-!
# Semiclassical Ginzburg-Landau Equation: Symmetries, Kink, Modica-Mortola Bound, Maximum Principle, and Vortex

Source: https://mathoverflow.net/questions/408088
(question body: semiclassical Ginzburg-Landau PDE `ε Δu + ε⁻¹ u (1 - |u|²) = 0` for `u : ℝ^d → ℂ`
with `ε > 0`, convergence as `ε → 0`, energy concentration, and vortices).

Conventions:
- `laplC d u x` is the Cartesian Laplacian `∑ i : Fin d, ∂_i² u(x)` defined via iterated `deriv`
  along `Function.update x i`.
- `glLHS d ε u x` is `ε * Δu(x) + ε⁻¹ * u(x) * (1 - ‖u(x)‖²)`.
- `gradSqC d u x` is `∑ i : Fin d, ‖∂_i u(x)‖²`, and `energyDensity d ε u x` is
  `(ε / 2) * gradSqC d u x + (4 * ε)⁻¹ * (1 - ‖u x‖²)²`.
- `kink ε t` is the real 1D heteroclinic transition layer `tanh(t / (√2 ε))` viewed in `ℂ`.
- `vortex1 x` is the degree-1 singular vortex map `(x₀ + i x₁) / √(x₀² + x₁²)` on `ℝ² \ {0}`.

Formalized results:
1. Phase (`U(1)`), translation, coordinate-reflection, and rescaling (`v(x / ε)`) symmetries of
   the Ginzburg-Landau operator and energy density.
2. Exact 1D kink solution `tanh(x₀ / (√2 ε))` solving `glLHS 1 ε u x = 0`, bounded by `|u| < 1`,
   odd, and tending to `±1` as `t → ±∞`.
3. Conserved Hamiltonian `(ε / 2) (f')² - (4 ε)⁻¹ (1 - f²)²` for any `C²` real 1D solution,
   with zero energy (equipartition) along the kink.
4. Modica-Mortola / Bogomolny lower bound on `[a, b]` with cubic antiderivative `G(t) = t - t³/3`
   (yielding transition cost `2√2 / 3` between `-1` and `1`), plus exact saturation along the
   kink converging to `2√2 / 3` as `a → -∞`, `b → +∞`.
5. Bochner / modulus identity `ε Δ(‖u‖²) = 2 ε ‖∇u‖² - 2 ε⁻¹ ‖u‖² (1 - ‖u‖²)` and the
   local-maximum principle `‖u x₀‖ ≤ 1` for every `C²` solution.
6. Exact degree-1 vortex identity `Δ(vortex1)(x) = -vortex1(x) / ‖x‖²`, gradient norm squared
   `‖∇(vortex1)(x)‖² = 1 / ‖x‖²`, and `glLHS 2 ε vortex1 x = -(ε / ‖x‖²) vortex1(x)` for `x ≠ 0`.

What is NOT stated: the open-ended question about applying semiclassical microlocal methods to
Ginzburg-Landau equations, varifold convergence, or general vortex pinning / Γ-convergence in
higher dimensions.

Credit: @yhay81
-/

namespace OMA.S_mo_408088

open Filter Topology

/-- Cartesian Laplacian of a complex-valued function on `ℝ^d`. -/
noncomputable def laplC (d : ℕ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ i : Fin d, deriv (fun t => deriv (fun s => u (Function.update x i s)) t) (x i)

/-- Left-hand side of the Ginzburg-Landau PDE `ε Δu + ε⁻¹ u (1 - |u|²) = 0`. -/
noncomputable def glLHS (d : ℕ) (ε : ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  (ε : ℂ) * laplC d u x + (ε⁻¹ : ℂ) * u x * (1 - ((‖u x‖ ^ 2 : ℝ) : ℂ))

/-- Squared Euclidean norm of the gradient `∑ i, ‖∂_i u(x)‖²`. -/
noncomputable def gradSqC (d : ℕ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ‖deriv (fun s => u (Function.update x i s)) (x i)‖ ^ 2

/-- Ginzburg-Landau energy density `(ε / 2) |∇u|² + (4 ε)⁻¹ (1 - |u|²)²`. -/
noncomputable def energyDensity (d : ℕ) (ε : ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℝ :=
  (ε / 2) * gradSqC d u x + (4 * ε)⁻¹ * (1 - ‖u x‖ ^ 2) ^ 2

/-- Real 1D heteroclinic kink solution `tanh(t / (√2 ε))` embedded in `ℂ`. -/
noncomputable def kink (ε t : ℝ) : ℂ :=
  ((Real.tanh (t / (Real.sqrt 2 * ε)) : ℝ) : ℂ)

/-- Cubic potential antiderivative `G(t) = t - t³ / 3` appearing in the Modica-Mortola bound. -/
noncomputable def cubicG (t : ℝ) : ℝ :=
  t - t ^ 3 / 3

/-- Unit-modulus degree-1 vortex map `(x₀ + i x₁) / √(x₀² + x₁²)` on `ℝ² \ {0}`. -/
noncomputable def vortex1 (x : Fin 2 → ℝ) : ℂ :=
  ((x 0 : ℂ) + Complex.I * (x 1 : ℂ)) / ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ)

theorem main : (∀ (d : ℕ) (ε θ : ℝ) (u : (Fin d → ℝ) → ℂ) (a : Fin d → ℝ) (k : Fin d) (x : Fin d → ℝ), glLHS d ε (fun y => Complex.exp (Complex.I * θ) * u y) x = Complex.exp (Complex.I * θ) * glLHS d ε u x ∧ energyDensity d ε (fun y => Complex.exp (Complex.I * θ) * u y) x = energyDensity d ε u x ∧ glLHS d ε (fun y => u (y + a)) x = glLHS d ε u (x + a) ∧ energyDensity d ε (fun y => u (y + a)) x = energyDensity d ε u (x + a) ∧ glLHS d ε (fun y => u (fun i => if i = k then -y i else y i)) x = glLHS d ε u (fun i => if i = k then -x i else x i) ∧ (0 < ε → glLHS d ε (fun y => u (ε⁻¹ • y)) x = (ε⁻¹ : ℂ) * glLHS d 1 u (ε⁻¹ • x))) ∧ (∀ (ε : ℝ), 0 < ε → (∀ (x : Fin 1 → ℝ), glLHS 1 ε (fun y => kink ε (y 0)) x = 0) ∧ (∀ (t : ℝ), ‖kink ε t‖ < 1 ∧ kink ε (-t) = -kink ε t) ∧ Tendsto (fun t => kink ε t) atTop (nhds (1 : ℂ)) ∧ Tendsto (fun t => kink ε t) atBot (nhds (-1 : ℂ))) ∧ (∀ (ε : ℝ) (f : ℝ → ℝ), 0 < ε → ContDiff ℝ 2 f → (∀ (x : ℝ), ε * deriv (deriv f) x + ε⁻¹ * f x * (1 - (f x) ^ 2) = 0) → ∀ (x y : ℝ), (ε / 2) * (deriv f x) ^ 2 - (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2 = (ε / 2) * (deriv f y) ^ 2 - (4 * ε)⁻¹ * (1 - (f y) ^ 2) ^ 2) ∧ (∀ (ε a b : ℝ), 0 < ε → a ≤ b → (∀ (f f' : ℝ → ℝ), (∀ x ∈ Set.Icc a b, HasDerivAt f (f' x) x) → ContinuousOn f' (Set.Icc a b) → (Real.sqrt 2 / 2) * |cubicG (f b) - cubicG (f a)| ≤ ∫ x in a..b, ((ε / 2) * (f' x) ^ 2 + (4 * ε)⁻¹ * (1 - (f x) ^ 2) ^ 2)) ∧ (∫ x in a..b, energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)) = (Real.sqrt 2 / 2) * (cubicG (Real.tanh (b / (Real.sqrt 2 * ε))) - cubicG (Real.tanh (a / (Real.sqrt 2 * ε)))) ∧ Tendsto (fun R : ℝ => ∫ x in (-R)..R, energyDensity 1 ε (fun y => kink ε (y 0)) (fun _ => x)) atTop (nhds (2 * Real.sqrt 2 / 3))) ∧ (∀ (d : ℕ) (ε : ℝ) (u : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ), 0 < ε → ContDiff ℝ 2 u → glLHS d ε u x = 0 → ε * (∑ i : Fin d, deriv (fun t => deriv (fun s => ‖u (Function.update x i s)‖ ^ 2) t) (x i)) = 2 * ε * gradSqC d u x - 2 * ε⁻¹ * ‖u x‖ ^ 2 * (1 - ‖u x‖ ^ 2) ∧ (IsLocalMax (fun y => ‖u y‖ ^ 2) x → ‖u x‖ ≤ 1)) ∧ (∀ (ε : ℝ) (x : Fin 2 → ℝ), 0 < ε → (x 0 ^ 2 + x 1 ^ 2 ≠ 0) → laplC 2 vortex1 x = -vortex1 x / ((x 0 ^ 2 + x 1 ^ 2 : ℝ) : ℂ) ∧ gradSqC 2 vortex1 x = (x 0 ^ 2 + x 1 ^ 2)⁻¹ ∧ glLHS 2 ε vortex1 x = -((ε / (x 0 ^ 2 + x 1 ^ 2) : ℝ) : ℂ) * vortex1 x) := by sorry

end OMA.S_mo_408088
