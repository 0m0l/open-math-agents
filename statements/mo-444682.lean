import Mathlib

/-!
# Is there a space of smooth functions dense in the domain of Coulomb-like potentials in dimension two?

Source: https://mathoverflow.net/questions/444682
Credit: @bufoproover

Let V : ℝ² → ℝ be a Lebesgue-measurable, compactly supported potential that
is bounded on the complement of every open ball of positive radius centered
at the origin. Suppose there are δ₀ and C with 0 < δ₀ < 2 and C > 0 such
that |V(x)| ≤ C ‖x‖^(-δ₀) whenever 0 < ‖x‖ ≤ 1, where ‖x‖ is the
Euclidean norm. No singularity bound is imposed at x = 0.

For H = −Δ + V on complex-valued L²(ℝ²), let 𝒟 consist of the elements
u of H¹(ℝ²) for which Hu belongs to L²(ℝ²) in the distributional sense.
The plane is `EuclideanSpace ℝ (Fin 2)`, with coordinates indexed by 0 and
1, and all integrals and almost-everywhere equalities use Lebesgue measure.
Membership in H¹ is expressed by the order-one, exponent-two Sobolev
predicate. The graph records (u, f) with f = Hu: Vu is locally integrable
and the equation is tested by integrating against every real-valued,
compactly supported smooth test function on the whole plane, including
tests whose support contains the origin.

The question is whether there is a complex linear subspace 𝒟₀ of 𝒟
whose elements have representatives smooth on ℝ² ∖ {0} and which is dense
in 𝒟 for the graph norm (‖u‖²₂ + ‖Hu‖²₂)^(1/2). No smoothness at the
origin or compact support is required of these representatives. The
subspace is represented by its graph: for every (u, Hu) in the graph of H
and every ε > 0, some (v, Hv) in the subspace has
(‖u − v‖²₂ + ‖Hu − Hv‖²₂)^(1/2) < ε.
-/

namespace OMA.S_mo_444682

open Filter MeasureTheory
open scoped ContDiff

abbrev Plane := EuclideanSpace ℝ (Fin 2)

noncomputable abbrev L2 := Lp ℂ 2 (volume : Measure Plane)

def schrodingerGraph (V : Plane → ℝ) : Set (L2 × L2) :=
  {p | TemperedDistribution.MemSobolev 1 2 (Lp.toTemperedDistribution p.1) ∧
    LocallyIntegrable (fun x : Plane => V x • p.1 x) volume ∧
    ∀ φ : TestFunction (⊤ : TopologicalSpace.Opens Plane) ℝ ⊤,
      (∫ x : Plane, (-(Laplacian.laplacian (φ : Plane → ℝ) x)) • p.1 x +
        φ x • (V x • p.1 x)) = ∫ x : Plane, φ x • p.2 x}

theorem main :
    ∀ V : Plane → ℝ,
      AEMeasurable V (volume : Measure Plane) →
      HasCompactSupport V →
      (∀ ρ : ℝ, 0 < ρ → ∃ M : ℝ, ∀ x : Plane, ρ ≤ ‖x‖ → |V x| ≤ M) →
      (∃ δ : ℝ, 0 < δ ∧ δ < 2 ∧
        ∃ C : ℝ, 0 < C ∧
          ∀ x : Plane, 0 < ‖x‖ → ‖x‖ ≤ 1 → |V x| ≤ C * Real.rpow ‖x‖ (-δ)) →
      ∃ S : Submodule ℂ (L2 × L2),
        (∀ p ∈ S, p ∈ schrodingerGraph V ∧
          ∃ g : Plane → ℂ,
            ContDiffOn ℝ ∞ g (({0} : Set Plane)ᶜ) ∧
            (fun x : Plane => p.1 x) =ᵐ[volume] g) ∧
        (∀ p ∈ schrodingerGraph V, ∀ ε : ℝ, 0 < ε →
          ∃ q ∈ S, Real.sqrt (‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2) < ε) := by
  sorry

end OMA.S_mo_444682
