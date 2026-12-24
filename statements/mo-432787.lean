import Mathlib

/-!
# Boundary values in L^p across a shared boundary arc do not give membership in the Hardy-Smirnov class
Source: https://mathoverflow.net/questions/432787

The asker has two domains `U`, `D` whose boundaries share a set `Γ` of positive length, a holomorphic
`G` on `U` and `F` on `D` with nontangential boundary values in `L^p`, equal a.e. on `Γ`, `G` extends
analytically across `Γ` to `F`, and `F` lies in the Hardy-Smirnov class `H^p(D)`. The question is whether
this forces `G ∈ H^p(U)`.

The claim below answers NO, by an explicit example, for every `p > 0`:
`U` is the annulus `1 < |z| < 2`, `D` is the unit disc, so `∂U ∩ ∂D = Γ` is the unit circle.
`G(z) = exp((2+z)/(2-z))` is holomorphic on `U`; it has limits (hence nontangential limits) at every
boundary point of `U` except `z = 2`, with `|G| = 1` on the outer circle and `G` bounded near the inner
circle, so the boundary values are in `L^p(∂U)`; `G` extends holomorphically across `Γ` (it is
holomorphic on `1/2 < |z| < 3/2`), and its extension to `D` is bounded, so it lies in `H^p(D)` (bounded
integral means). Nevertheless `|G|^p` has no harmonic majorant on `U`.
For the annulus (a domain bounded by smooth Jordan curves) the Hardy-Smirnov class `H^p(U)` is the class
of holomorphic functions `f` such that `|f|^p` has a harmonic majorant on `U`, so `G ∉ H^p(U)`.
-/

namespace OMA.S_mo_432787

open Complex Metric MeasureTheory Filter Topology

/-- the annulus `1 < |z| < 2`, the domain `U`. -/
def U : Set ℂ := {z | 1 < ‖z‖ ∧ ‖z‖ < 2}

/-- the unit disc, the domain `D`. -/
def D : Set ℂ := ball 0 1

theorem main : ∀ p : ℝ, 0 < p → ∃ (G F g : ℂ → ℂ),
    DifferentiableOn ℂ G U ∧ DifferentiableOn ℂ F D ∧
    -- boundary values of `G` (and of `F` on `Γ = sphere 0 1`), equal on `Γ`, in `L^p`
    (∀ ζ ∈ sphere (0 : ℂ) 2, ζ ≠ 2 → Tendsto G (𝓝[U] ζ) (𝓝 (g ζ))) ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto G (𝓝[U] ζ) (𝓝 (g ζ))) ∧
    (∀ ζ ∈ sphere (0 : ℂ) 1, Tendsto F (𝓝[D] ζ) (𝓝 (g ζ))) ∧
    (∀ c : ℝ, c = 1 ∨ c = 2 →
      IntegrableOn (fun θ : ℝ => ‖g (c * Complex.exp (θ * Complex.I))‖ ^ p) (Set.Icc 0 (2 * Real.pi))) ∧
    -- `F` is the analytic extension of `G` across `Γ`
    (∃ (N : Set ℂ) (H : ℂ → ℂ), IsOpen N ∧ sphere (0 : ℂ) 1 ⊆ N ∧ DifferentiableOn ℂ H N ∧
      Set.EqOn H G (N ∩ U) ∧ Set.EqOn H F (N ∩ D)) ∧
    -- `F ∈ H^p(D)`: bounded integral means
    (∃ M : ℝ, ∀ r : ℝ, 0 < r → r < 1 →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖F (r * Complex.exp (θ * Complex.I))‖ ^ p ≤ M) ∧
    -- but `G ∉ H^p(U)`: `|G|^p` has no harmonic majorant on `U`
    ¬ ∃ h : ℂ → ℝ, InnerProductSpace.HarmonicOnNhd h U ∧ ∀ z ∈ U, ‖G z‖ ^ p ≤ h z := by
  sorry

end OMA.S_mo_432787
