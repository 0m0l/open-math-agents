import Mathlib

/-!
# Pseudodifferential Operators and Functional Calculus

Source: https://mathoverflow.net/questions/364941
Credit: @asieke

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.

## The question

Operators such as $\sqrt{1-\Delta}$ can be defined as Fourier multipliers (multiplication by
$g(|\xi|^2)$ in Fourier space) or by the functional calculus of the self-adjoint operator $-\Delta$.
Why may the two constructions be identified (if they may)?

## The formal answer

On $H = L^2(\mathbb{R}^n;\mathbb{C})$, for every `n` and every continuous `g : ℝ → ℂ` (bounded or
not, e.g. $g(\lambda) = \sqrt{1+\lambda}$ for $\sqrt{1-\Delta}$), the operator $g(-\Delta)$ given by
the functional calculus equals the Fourier multiplier with symbol $g(|\xi|^2)$, with the same domain.

* The Laplacian is not defined through the Fourier transform: it is the distributional Laplacian
  `Δ` on tempered distributions. `IsResolvent n R` says that the bounded operator `R` is
  $(1-\Delta)^{-1}$: for every $\psi \in L^2$, $u = R\psi$ solves $u - \Delta u = \psi$ in
  $\mathcal{S}'$. (The self-adjoint Laplacian $A = -\Delta$ has domain
  $\{u \in L^2 : \Delta u \in L^2\}$, and $(1+A)^{-1}\psi$ is exactly this $u$.) `main` asserts that
  such an `R` exists, and the identity holds for every such `R`.
* Functional calculus: Mathlib's continuous functional calculus `cfc` of the bounded self-adjoint
  operator `R`. With the cutoff $\chi_N(\lambda) = \min(1, \max(0, N+1-\lambda))$ the bounded
  operator $(g\chi_N)(-\Delta)$ is $G_N(R)$, where $G_N(t) = g(1/t-1)\,\chi_N(1/t-1)$ for $t > 0$
  and $G_N(t) = 0$ for $t \le 0$ (so $G_N(1/(1+\lambda)) = g(\lambda)\chi_N(\lambda)$; $G_N$ is
  continuous on ℝ since it vanishes on $(-\infty, 1/(N+2)]$). The possibly unbounded operator
  $g(-\Delta)$ is the strong limit: $\psi \in \mathrm{dom}\, g(-\Delta)$ and $g(-\Delta)\psi = u$
  iff $G_N(R)\psi \to u$ as $N \to \infty$. By dominated and monotone convergence this is the
  spectral-theorem definition (domain $\{\psi : \int |g|^2 \, d\mu_\psi < \infty\}$).
* Fourier multiplier: Mathlib's Fourier transform `𝓕` on $L^2$ (Plancherel) uses the kernel
  $e^{-2\pi i \langle x, \xi \rangle}$, under which $-\Delta$ has symbol $4\pi^2|\xi|^2$. So the
  symbol written $g(|\xi|^2)$ in the convention $e^{-i\langle x, \xi\rangle}$ reads
  $g(4\pi^2|\xi|^2)$ here. The multiplier on its maximal domain has graph
  $\{(\psi, u) : \mathcal{F}u = g(4\pi^2|\xi|^2)\,\mathcal{F}\psi \text{ a.e.}\}$.

`main` states that the two graphs coincide.
-/

namespace OMA.S_mo_364941

open MeasureTheory Filter Topology FourierTransform Laplacian
open scoped SchwartzMap

/-- The space `ℝⁿ`. -/
abbrev Rn (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- The Hilbert space `L²(ℝⁿ; ℂ)`. -/
abbrev L2 (n : ℕ) : Type := Lp (α := Rn n) ℂ 2 volume

/-- `R` is the resolvent `(1 - Δ)⁻¹` of the Laplacian on `L²(ℝⁿ)`: for every `ψ ∈ L²`, the
function `u = R ψ` solves `u - Δ u = ψ` in the sense of tempered distributions. -/
def IsResolvent (n : ℕ) (R : L2 n →L[ℂ] L2 n) : Prop :=
  ∀ ψ : L2 n, Lp.toTemperedDistribution (R ψ) - Δ (Lp.toTemperedDistribution (R ψ)) =
    Lp.toTemperedDistribution ψ

/-- The cutoff `χ_N(λ) = min 1 (max 0 (N + 1 - λ))`: equal to `1` for `λ ≤ N`, to `0` for
`λ ≥ N + 1`, linear in between. -/
def cutoff (N : ℕ) (x : ℝ) : ℝ := min 1 (max 0 ((N : ℝ) + 1 - x))

/-- `G_N(t) = g(1/t - 1) χ_N(1/t - 1)` for `t > 0` and `G_N(t) = 0` for `t ≤ 0`, so that
`G_N(1 / (1 + λ)) = g(λ) χ_N(λ)` for `λ ≥ 0`: applied to `R = (1 - Δ)⁻¹` it gives
`(g χ_N)(-Δ)`. -/
noncomputable def resolventSymbol (g : ℝ → ℂ) (N : ℕ) (t : ℝ) : ℂ :=
  if 0 < t then g (1 / t - 1) * (cutoff N (1 / t - 1) : ℂ) else 0

/-- Graph of `g(-Δ)` defined by the functional calculus: `(ψ, u)` is in the graph iff
`(g χ_N)(-Δ) ψ = cfc G_N R ψ` tends to `u` as `N → ∞`. -/
def funcCalcGraph (n : ℕ) (R : L2 n →L[ℂ] L2 n) (g : ℝ → ℂ) : Set (L2 n × L2 n) :=
  {p | Tendsto (fun N : ℕ => cfc (fun z : ℂ => resolventSymbol g N z.re) R p.1) atTop (𝓝 p.2)}

/-- Graph of the Fourier multiplier with symbol `g(4π²|ξ|²)` on its maximal domain:
`(ψ, u)` is in the graph iff `𝓕 u = g(4π²|ξ|²) · 𝓕 ψ` almost everywhere. -/
def fourierMultiplierGraph (n : ℕ) (g : ℝ → ℂ) : Set (L2 n × L2 n) :=
  {p | ((𝓕 p.2 : L2 n) : Rn n → ℂ) =ᵐ[volume]
    fun ξ => g (4 * Real.pi ^ 2 * ‖ξ‖ ^ 2) * ((𝓕 p.1 : L2 n) : Rn n → ℂ) ξ}

/-- The functional calculus `g(-Δ)` of the Laplacian on `L²(ℝⁿ)` and the Fourier multiplier
with symbol `g(4π²|ξ|²)` are the same operator (same domain, same values), for every `n` and every
continuous `g`, bounded or not. The resolvent `(1 - Δ)⁻¹` exists, so the statement is not vacuous. -/
theorem main : ∀ n : ℕ,
    (∃ R : L2 n →L[ℂ] L2 n, IsResolvent n R) ∧
    ∀ R : L2 n →L[ℂ] L2 n, IsResolvent n R →
      ∀ g : ℝ → ℂ, Continuous g → funcCalcGraph n R g = fourierMultiplierGraph n g := by
  sorry

end OMA.S_mo_364941
