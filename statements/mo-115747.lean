import Mathlib

/-!
# Variances add for independent random variables

Source: https://mathoverflow.net/questions/115747
Credit: @vince-gonzalez

The post asks which mean-one distribution of delays on `[0, ∞)` minimizes the value of a game in
which a player partitions the observation space and guesses, with the objective written in terms of
Shannon entropy, the point being to make timing attacks as hard as possible.

Formalized here is the fact that makes an independent random delay useful at all: for two square
integrable independent random variables, the variance of the sum is the sum of the variances. The
attacker observes the true timing plus the injected delay, and independence is exactly the
condition under which the delay's spread adds to the signal's rather than interacting with it.

NOT captured: Shannon entropy, the game and its partitions, universally measurable sets, the
support `[0, ∞)` and the mean-one constraint, and the optimal distribution the post asks for.
-/

namespace OMA.S_mo_115747

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ),
    MeasureTheory.MemLp X 2 μ → MeasureTheory.MemLp Y 2 μ →
    ProbabilityTheory.IndepFun X Y μ →
    ProbabilityTheory.variance (X + Y) μ
      = ProbabilityTheory.variance X μ + ProbabilityTheory.variance Y μ := by
  sorry

end OMA.S_mo_115747
