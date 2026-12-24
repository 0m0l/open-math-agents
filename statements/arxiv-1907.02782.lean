import Mathlib

/-!
# Nonlinear-term L^2 error bound for the Crank-Nicolson NLS discretization

Source: https://arxiv.org/abs/1907.02782 (`CN_H1.tex`, Lemma `\ref{lemma-3.4}`,
Section 3).

Lemma `\ref{lemma-3.4}` states that given the optimal $L^2$-convergence of
Theorem `\ref{main-theorem-1}` and the uniform $L^\infty$-bounds
`\eqref{bounds-semi-discrete}` (together with `\eqref{W1infty}`), the error
from the Crank-Nicolson averaged nonlinearity satisfies $\|e_\gamma^n\| \lesssim \tau^2$,
where
$$e_\gamma^n = \frac{\Gamma(|u^{n+1}|^2) - \Gamma(|u^n|^2)}{|u^{n+1}|^2 - |u^n|^2} u^{n+1/2}
  - \frac{\Gamma(|u_\tau^{n+1}|^2) - \Gamma(|u_\tau^n|^2)}{|u_\tau^{n+1}|^2 - |u_\tau^n|^2} u_\tau^{n+1/2}$$
with $\Gamma(\rho) = \int_0^\rho \gamma(r)\,dr$ and $u^{n+1/2} = (u^n + u^{n+1})/2$.

Conventions mapped to Mathlib:
- The nonlinearity $\gamma : [0, \infty) \to [0, \infty)$ satisfies
  `ContDiffOn ℝ 2 γ (Set.Ici 0)`, `∀ r ≥ 0, 0 ≤ γ r`, and `γ 0 = 0`.
- `gammaPrim γ ρ := ∫ r in (0 : ℝ)..ρ, γ r`.
- `cnAvg γ a b := if a = b then γ a else (gammaPrim γ b - gammaPrim γ a) / (b - a)`,
  giving the exact difference quotient when `a ≠ b` and its continuous extension
  `γ a` on the diagonal `a = b`.
- The $L^2$ norm over a domain is formalized as `MeasureTheory.eLpNorm · 2 μ`
  over an arbitrary measurable space `(Ω, μ)` (covering bounded domains in
  $\mathbb{R}^d$ with Lebesgue measure).
- The constant `C ≥ 0` depends only on `γ`, `K`, and `C_err` (uniformly in
  `Ω`, `μ`, `τ`, `u0`, `u1`, `v0`, `v1`).
- Also included is the mean-value representation
  `∀ a b, 0 ≤ a → 0 ≤ b → ∃ c ∈ Set.uIcc a b, cnAvg γ a b = γ c`,
  matching the paper's notation $\gamma(\xi^n)$ and $\gamma(\xi_\tau^n)$.

Not stated: the growth bound $L(s) \le C s^q$ (used only for well-posedness and
Sobolev embeddings, not needed for this lemma), Theorem `\ref{main-theorem-1}`
itself, or the gradient estimate Lemma `\ref{lemma-3.5}`.

Credit: @yhay81
-/

namespace OMA.S_arxiv_1907_02782

open MeasureTheory

/-- Primitive $\Gamma(\rho) = \int_0^\rho \gamma(r)\,dr$ of the nonlinearity. -/
noncomputable def gammaPrim (γ : ℝ → ℝ) (ρ : ℝ) : ℝ :=
  ∫ r in (0 : ℝ)..ρ, γ r

/-- Crank-Nicolson averaged nonlinearity $\frac{\Gamma(b)-\Gamma(a)}{b-a}$,
extended continuously by $\gamma(a)$ when $a = b$. -/
noncomputable def cnAvg (γ : ℝ → ℝ) (a b : ℝ) : ℝ :=
  if a = b then γ a else (gammaPrim γ b - gammaPrim γ a) / (b - a)

/-- Pointwise nonlinear error term $e_\gamma^n$ between `(u0, u1)` and `(v0, v1)`. -/
noncomputable def cnNonlinearErr (γ : ℝ → ℝ) {Ω : Type}
    (u0 u1 v0 v1 : Ω → ℂ) (x : Ω) : ℂ :=
  (cnAvg γ (‖u0 x‖ ^ 2) (‖u1 x‖ ^ 2) : ℂ) * ((u0 x + u1 x) / 2) -
  (cnAvg γ (‖v0 x‖ ^ 2) (‖v1 x‖ ^ 2) : ℂ) * ((v0 x + v1 x) / 2)

theorem main :
    ∀ (γ : ℝ → ℝ)
    (_hγ_smooth : ContDiffOn ℝ 2 γ (Set.Ici 0))
    (_hγ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ γ r)
    (_hγ_zero : γ 0 = 0)
    (K : ℝ) (_hK : 0 ≤ K)
    (C_err : ℝ) (_hCerr : 0 ≤ C_err),
    (∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ c ∈ Set.uIcc a b, cnAvg γ a b = γ c) ∧
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) (τ : ℝ)
        (u0 u1 v0 v1 : Ω → ℂ),
        AEStronglyMeasurable u0 μ →
        AEStronglyMeasurable u1 μ →
        AEStronglyMeasurable v0 μ →
        AEStronglyMeasurable v1 μ →
        (∀ᵐ x ∂μ, ‖u0 x‖ ≤ K) →
        (∀ᵐ x ∂μ, ‖u1 x‖ ≤ K) →
        (∀ᵐ x ∂μ, ‖v0 x‖ ≤ K) →
        (∀ᵐ x ∂μ, ‖v1 x‖ ≤ K) →
        eLpNorm (fun x => u0 x - v0 x) 2 μ ≤ ENNReal.ofReal (C_err * τ ^ 2) →
        eLpNorm (fun x => u1 x - v1 x) 2 μ ≤ ENNReal.ofReal (C_err * τ ^ 2) →
        eLpNorm (cnNonlinearErr γ u0 u1 v0 v1) 2 μ ≤ ENNReal.ofReal (C * τ ^ 2) := by sorry

end OMA.S_arxiv_1907_02782
