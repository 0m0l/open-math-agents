import Mathlib

/-!
# Conditional expectation in Liverani's CLT

Source: https://mathoverflow.net/questions/124903/liveranis-clt-a-question

The question asks why the almost-everywhere limit `D₁` in Liverani's martingale
approximation still satisfies `E[D₁ | 𝓕₁] = 0`. For a sequence `λₙ > 1` tending
to `1`, write `D n` for `D₁(λₙ)`. The source discussion uses the uniform
`L²` bound from Liverani's proof. The limit step is the following claim on the
probability space: if `D n` are uniformly bounded in `L²`, converge almost
everywhere to the square-integrable `d`, and each has zero conditional
expectation given the sub-σ-algebra `𝓕₁`, then so does `d`.
-/

namespace OMA.S_mo_124903

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

theorem main : ∀ {Ω : Type} {𝓕 : MeasurableSpace Ω}
    (P : Measure Ω) [IsProbabilityMeasure P] (𝓕₁ : MeasurableSpace Ω)
    (hsub : 𝓕₁ ≤ 𝓕) (D : ℕ → Ω → ℝ) (d : Ω → ℝ)
    (hD : ∀ n, MemLp (D n) 2 P) (hd : MemLp d 2 P)
    (hbound : ∃ C : ℝ≥0, ∀ n, eLpNorm (D n) 2 P ≤ C)
    (hlim : ∀ᵐ x ∂P, Tendsto (fun n => D n x) atTop (𝓝 (d x)))
    (hmean : ∀ n, P[D n | 𝓕₁] =ᵐ[P] 0),
    P[d | 𝓕₁] =ᵐ[P] 0 := by
  sorry

end OMA.S_mo_124903
