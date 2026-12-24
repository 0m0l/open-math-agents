import Mathlib

/-!
# Nonlinear Schrödinger Equation: Full Symmetry Group, Conservation Laws, and Symmetry Breaking

Source: https://mathoverflow.net/q/433426 (question body).

The question considers the power-nonlinearity NLS equation on `ℝ^d`,
`i ∂_t Ψ = -ΔΨ + |Ψ|^σ Ψ`,
notes its symmetry group (phase invariance `S¹`, rotations `SO(d)`, translations `ℝ^d`,
Galilean boosts `ℝ^d`, and scaling/bifurcation family), and then considers adding a
symmetry-breaking potential `V(x)` and a phase-breaking nonlinearity `f(Ψ)` such as
`log(Ψ / Ψ*)` (noting that the question omits the leading `i` in the second displayed
equation).

This statement formalizes the exact PDE invariance, conservation, soliton, and
symmetry-breaking facts:
1. Full symmetry invariance of `i ∂_t Ψ = -ΔΨ + |Ψ|^σ Ψ` in every dimension `d`
   (for every `σ : ℝ` and every `C²` solution `Ψ : (Fin d → ℝ) → ℝ → ℂ`):
   - Phase rotation `Ψ ↦ e^{i θ} Ψ` (`θ : ℝ`);
   - Spatial translation `Ψ(x, t) ↦ Ψ(x - a, t)` (`a : Fin d → ℝ`);
   - Orthogonal rotation `Ψ(x, t) ↦ Ψ(R x, t)` (`R : Matrix (Fin d) (Fin d) ℝ`, `Rᵀ R = 1`);
   - Galilean boost `Ψ(x, t) ↦ exp(i (v · x - ‖v‖² t)) Ψ(x - 2 t v, t)` (`v : Fin d → ℝ`);
   - Scaling `Ψ(x, t) ↦ λ^{2/σ} Ψ(λ x, λ² t)` (`σ ≠ 0`, `λ > 0`).
2. Exact 1D periodic mass conservation: for any `C²` solution `Ψ : ℝ → ℝ → ℂ` of the
   NLS equation with real potential `V : ℝ → ℝ`, `i ∂_t Ψ = -∂_{xx} Ψ + V(x) Ψ + |Ψ|^σ Ψ`,
   that is `L`-periodic in `x` (`Ψ(x + L, t) = Ψ(x, t)` and `∂_x Ψ(x + L, t) = ∂_x Ψ(x, t)`),
   the `L²` mass `M(t) = ∫₀ᴸ ‖Ψ(x, t)‖² dx` has derivative `M'(t) = 0`, hence is constant.
3. Exact 1D defocusing cubic (`σ = 2`) dark soliton and its Galilean-boosted family:
   for every `v, θ, a : ℝ`, `Ψ(x, t) = exp(i (θ + v (x - a) - (v² + 1) t)) tanh((x - a - 2 v t) / √2)`
   solves `i ∂_t Ψ = -∂_{xx} Ψ + ‖Ψ‖² Ψ` on all of `ℝ × ℝ`.
4. Explicit symmetry breaking:
   - `f(z) = Complex.log (z / starRingEnd ℂ z)` is NOT phase-invariant: for `z = 1` and
     `θ = π / 2`, `f(e^{i θ} z) = π i ≠ 0 = f(z)`;
   - Any non-constant real potential `V` breaks translation invariance of the linear/nonlinear
     potential term `V(x) Ψ` (and the anisotropic potential `V(x) = x₀² + 2 x₁²` on `ℝ²`
     breaks `SO(2)` rotation invariance).

The global topology of the soliton manifold under symmetry-breaking perturbations is not
formalized here.
Credit: @yhay81.
-/

namespace OMA.S_mo_433426

noncomputable def pderivC {d : ℕ} (j : Fin d) (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  deriv (fun s : ℝ => f (Function.update x j s)) (x j)

noncomputable def laplC {d : ℕ} (f : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∑ j : Fin d, pderivC j (pderivC j f) x

def solvesNLS {d : ℕ} (σ : ℝ) (Ψ : (Fin d → ℝ) → ℝ → ℂ) : Prop :=
  ∀ (x : Fin d → ℝ) (t : ℝ),
    Complex.I * deriv (fun s => Ψ x s) t =
      -laplC (fun y => Ψ y t) x + (((‖Ψ x t‖ : ℝ) ^ σ : ℝ) : ℂ) * Ψ x t

noncomputable def darkSoliton1D (θ a v : ℝ) (x t : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((θ + v * (x - a) - (v ^ 2 + 1) * t : ℝ) : ℂ)) *
    ((Real.tanh ((x - a - 2 * v * t) / Real.sqrt 2) : ℝ) : ℂ)

theorem main :
    (∀ (d : ℕ) (σ : ℝ) (Ψ : (Fin d → ℝ) → ℝ → ℂ),
      ContDiff ℝ 2 (Function.uncurry Ψ) →
      solvesNLS σ Ψ →
      (∀ θ : ℝ, solvesNLS σ (fun x t => Complex.exp (Complex.I * (θ : ℂ)) * Ψ x t)) ∧
      (∀ a : Fin d → ℝ, solvesNLS σ (fun x t => Ψ (x - a) t)) ∧
      (∀ R : Matrix (Fin d) (Fin d) ℝ, R.transpose * R = 1 →
        solvesNLS σ (fun x t => Ψ (R.mulVec x) t)) ∧
      (∀ v : Fin d → ℝ,
        solvesNLS σ (fun x t =>
          Complex.exp (Complex.I *
            (((∑ j : Fin d, v j * x j) - (∑ j : Fin d, (v j) ^ 2) * t : ℝ) : ℂ)) *
          Ψ (fun j => x j - 2 * t * v j) t)) ∧
      (∀ lam : ℝ, σ ≠ 0 → 0 < lam →
        solvesNLS σ (fun x t =>
          ((lam ^ (2 / σ) : ℝ) : ℂ) * Ψ (lam • x) (lam ^ 2 * t)))) ∧
    (∀ (σ L : ℝ) (V : ℝ → ℝ) (Ψ : ℝ → ℝ → ℂ),
      0 < L →
      ContDiff ℝ 2 (Function.uncurry Ψ) →
      (∀ x t, Complex.I * deriv (fun s => Ψ x s) t =
        -deriv (fun z => deriv (fun r => Ψ r t) z) x +
          ((V x : ℝ) : ℂ) * Ψ x t + (((‖Ψ x t‖ : ℝ) ^ σ : ℝ) : ℂ) * Ψ x t) →
      (∀ t, Ψ L t = Ψ 0 t ∧ deriv (fun r => Ψ r t) L = deriv (fun r => Ψ r t) 0) →
      ∀ t : ℝ,
        deriv (fun s => ∫ x in (0 : ℝ)..L, ‖Ψ x s‖ ^ 2) t = 0) ∧
    (∀ (θ a v x t : ℝ),
      Complex.I * deriv (fun s => darkSoliton1D θ a v x s) t =
        -deriv (fun z => deriv (fun r => darkSoliton1D θ a v r t) z) x +
          ((‖darkSoliton1D θ a v x t‖ ^ 2 : ℝ) : ℂ) * darkSoliton1D θ a v x t) ∧
    (let f : ℂ → ℂ := fun z => Complex.log (z / starRingEnd ℂ z)
     f (Complex.exp (Complex.I * (Real.pi / 2 : ℝ)) * 1) ≠ f 1) ∧
    (∀ (V : ℝ → ℝ) (x₀ x₁ : ℝ), V x₀ ≠ V x₁ →
      ∃ Ψ : ℝ → ℝ, Ψ ≠ 0 ∧ (fun x => V x * Ψ x) ≠ fun x => V (x - (x₁ - x₀)) * Ψ x) ∧
    (let V : (Fin 2 → ℝ) → ℝ := fun x => (x 0) ^ 2 + 2 * (x 1) ^ 2
     let R : Matrix (Fin 2) (Fin 2) ℝ := ![![0, -1], ![1, 0]]
     R.transpose * R = 1 ∧ R.det = 1 ∧ (fun x => V (R.mulVec x)) ≠ V) := by
  sorry

end OMA.S_mo_433426
