import Mathlib

/-!
MathOverflow question https://mathoverflow.net/questions/470874 asks whether weighting the
planar Dirichlet Green function by distance to the boundary to the power −β still gives a
potential tending to zero at the boundary, for 0 < β < 1/2. We use the unweighted
square-root boundary estimate supplied in the question. Its constant C absorbs the factor
diameter^(3/2). The distance to the complement equals the distance to the boundary in the
domain. We use area measure on the complex plane and specify the positive Green kernel by
harmonicity away from a logarithmic pole and zero Dirichlet boundary values. The arbitrary
finite diagonal value has no effect on area integrals. The estimate gives the explicit
boundary power 1/2 − β and a multiplicative constant depending only on β and C.
There was no posted answer on MathOverflow.
Credit: @mjkang-estrella
-/

namespace OMA.S_mo_470874
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology

noncomputable def depth (Ω : Set ℂ) (z : ℂ) := Metric.infDist z Ωᶜ

structure IsGreen (Ω : Set ℂ) (G : ℂ → ℂ → ℝ) : Prop where
  measurable_kernel : Measurable G.uncurry
  nonneg : ∀ x y, 0 ≤ G x y
  harmonic : ∀ y ∈ Ω, HarmonicOnNhd (fun x => G x y) (Ω \ {y})
  boundary : ∀ y ∈ Ω, ∀ b ∈ frontier Ω, Tendsto (fun x => G x y) (𝓝[Ω] b) (𝓝 0)
  pole : ∃ k > (0:ℝ), ∀ y ∈ Ω, ∃ c : ℝ,
    Tendsto (fun x => G x y + k * Real.log ‖x-y‖) (𝓝[≠] y) (𝓝 c)

noncomputable def weighted (Ω : Set ℂ) (G : ℂ → ℂ → ℝ) (β : ℝ) (x : ℂ) :=
  ∫ y in Ω, (depth Ω y)^(-β) * G x y

theorem main : ∀ (Ω : Set ℂ) (G : ℂ → ℂ → ℝ) (C β : ℝ),
    IsOpen Ω → Bornology.IsBounded Ω → IsSimplyConnected Ω → IsGreen Ω G →
    0 < C → 0 < β → β < 1/2 →
    (∀ x ∈ Ω, IntegrableOn (G x) Ω ∧ (∫ y in Ω, G x y) ≤ C * Real.sqrt (depth Ω x)) →
    (∀ x ∈ Ω, IntegrableOn (fun y => (depth Ω y)^(-β) * G x y) Ω ∧
      weighted Ω G β x ≤ C * (1 + Real.sqrt 2 * (2*β)/(1-2*β)) *
        (depth Ω x)^(1/2-β)) ∧
    ∀ b ∈ frontier Ω, Tendsto (weighted Ω G β) (𝓝[Ω] b) (𝓝 0) := by sorry

end OMA.S_mo_470874

