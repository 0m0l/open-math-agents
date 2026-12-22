import Mathlib

/-!
# Closed form and monotonicity of the delay-margin weight function

Source: https://arxiv.org/abs/1912.08734, Equation (9) and the monotonicity remark in Section III
(Axel Ringh, Johan Karlsson and Anders Lindquist, "An analytic interpolation approach to
stability margins with emphasis on time delay")

For a delay bound τb ≥ 0 and a real frequency ω the paper defines the weight
φ_τb(ω) as the supremum over τ in [0, τb] of |e^{-iτω} - 1|. Equation (9) gives its closed form:
it equals 2 |sin(τb ω / 2)| when |ω τb| ≤ π, and it equals 2 when |ω τb| > π. The paper also
uses (Section III, justifying the bisection in Algorithm 1) that φ_τb(ω) is pointwise
nondecreasing in τb. All three facts are stated here.

Modelling notes: the supremum is the real `sSup` of the image of the closed interval
`Set.Icc 0 τb`; this set is nonempty (as τb ≥ 0) and bounded above by 2. The paper's results on
the maximum delay margin itself (an unsolved problem) are not what is stated.
-/

namespace OMA.S_arxiv_1912_08734

/-- The weight `φ_τb(ω)`: the supremum over `τ ∈ [0, τb]` of `|e^{-iτω} - 1|`. -/
noncomputable def phi (τb ω : ℝ) : ℝ :=
  sSup ((fun τ : ℝ => ‖Complex.exp (-(Complex.I * (τ : ℂ) * (ω : ℂ))) - 1‖) '' Set.Icc 0 τb)

theorem main : ∀ ω τb : ℝ, 0 ≤ τb →
    (|ω * τb| ≤ Real.pi → phi τb ω = 2 * |Real.sin (τb * ω / 2)|) ∧
    (Real.pi < |ω * τb| → phi τb ω = 2) ∧
    (∀ τ₁ : ℝ, 0 ≤ τ₁ → τ₁ ≤ τb → phi τ₁ ω ≤ phi τb ω) := by
  sorry

end OMA.S_arxiv_1912_08734
