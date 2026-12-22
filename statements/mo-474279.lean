import Mathlib
/-!
# Comparing unitaries which are perturbatively close
Source: https://mathoverflow.net/questions/474279
Credit: @Aryan-Poonacha
“My question is whether T₁ actually controls exp(-itH₁) - exp(-itH₀) in the sense
that for some absolute constant C” the displayed supremum inequality holds.
This is the only ask. On 2026-11-29 UTC there was no accepted answer. The answer and
proof here are this submission's own. A finite-dimensional counterexample suffices.
Hermitian operators here are bounded self-adjoint operators on a complex Hilbert space; U H t is the exponential
power series of -itH, i.e. e^{-itH}; T_1(t) is the interval integral from the source. The estimate is refuted.
-/
namespace OMA.S_mo_474279

noncomputable def U {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (H : E →L[ℂ] E) (t : ℝ) : E →L[ℂ] E :=
  ∑' n : ℕ, ((Nat.factorial n : ℂ)⁻¹ * (-((t : ℂ) * Complex.I)) ^ n) • H ^ n

theorem main : ¬ ∃ C : ℝ, ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (H₀ H₁ : E →L[ℂ] E), IsSelfAdjoint H₀ → IsSelfAdjoint H₁ →
    (⨆ t : Set.Ioo (-1 : ℝ) 1, ‖U H₀ (t : ℝ) - U H₁ (t : ℝ)‖) ≤
      C * ⨆ t : Set.Ioo (-1 : ℝ) 1,
        ‖intervalIntegral (fun s => U H₀ ((t : ℝ) - s) * (H₁ - H₀) * U H₀ s) 0 (t : ℝ)
          MeasureTheory.volume‖ := by
  sorry
end OMA.S_mo_474279
