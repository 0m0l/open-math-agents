import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Probability.Process.Adapted

/-!
# A sufficient strong-solution criterion via weighted Picard iteration
Source: https://mathoverflow.net/questions/481780

Use globally Lipschitz coefficients, square-integrable initial data and
the usual Hilbert-valued stochastic integral on the given Brownian space.
Weak uniqueness is not needed. Work on any finite horizon T. S is the
complete space of adapted mean-square continuous processes modulo
modification, with squared distance sup_t exp(-k t) E‖X_t-Y_t‖².
X evaluates representatives. Use continuous adapted versions for the
Picard outputs. A fixed point thus gives a continuous version, and
continuous versions agreeing at every time a.s. are indistinguishable.

The exact analytic inputs required of this realization are stated below.
I is integration against the given scalar Brownian motion. Φ realizes
one application of the integral operator, with the usual second moment
bound from time Cauchy–Schwarz, Itô isometry and the squared triangle
inequality. No contraction, iterated estimates, solution or representation
of a weak solution is assumed. The proof transfers the pointwise joint
Lipschitz bound and derives a contraction on the entire horizon at once.
-/

open MeasureTheory Set Real

namespace OMA.S_mo_481780

variable {Ω S E : Type} [m : MeasurableSpace Ω] [NormedAddCommGroup E]

noncomputable def ms (P : Measure Ω) (f g : Ω → E) : ℝ := ∫ ω, ‖f ω - g ω‖ ^ 2 ∂P

noncomputable def energy (b a : E → E) (x y : E) : ℝ :=
  ‖b x - b y‖ ^ 2 + ‖a x - a y‖ ^ 2

noncomputable def rhs [NormedSpace ℝ E] (X : S → ℝ → Ω → E)
    (ξ : Ω → E) (b a : E → E) (I : (ℝ → Ω → E) → ℝ → Ω → E)
    (x : S) (t : ℝ) (ω : Ω) : E :=
  ξ ω + (∫ s in (0 : ℝ)..t, b (X x s ω)) + I (fun s u => a (X x s u)) t ω

theorem main : ∀ [MetricSpace S] [CompleteSpace S] [Nonempty S] [NormedSpace ℝ E]
    [CompleteSpace E] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ m) (T L k : ℝ) (X : S → ℝ → Ω → E) (ξ : Ω → E) (b a : E → E)
    (I : (ℝ → Ω → E) → ℝ → Ω → E) (Φ : S → S),
    0 ≤ T → 0 ≤ L → 0 < k → 8 * (T + 1) * L ≤ k →
    (∀ u v, energy b a u v ≤ L * ‖u - v‖ ^ 2) →
    (∀ x y C, 0 ≤ C → (dist x y ≤ C ↔
      ∀ t ∈ Icc (0 : ℝ) T, ms P (X x t) (X y t) ≤ exp (k*t) * C^2)) →
    (∀ x, ∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable[F t] (X (Φ x) t)) →
    (∀ x, ∀ᵐ ω ∂P, ContinuousOn (fun t => X (Φ x) t ω) (Icc 0 T)) →
    (∀ x, ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, X (Φ x) t ω = rhs X ξ b a I x t ω) →
    (∀ x y t, t ∈ Icc (0 : ℝ) T →
      let G := fun s ω => energy b a (X x s ω) (X y s ω)
      Integrable (fun ω => ‖X x t ω - X y t ω‖ ^ 2) P ∧ Integrable (G t) P ∧
      IntervalIntegrable (fun s => ∫ ω, G s ω ∂P) volume 0 t ∧
      ms P (X (Φ x) t) (X (Φ y) t) ≤
        2 * (T + 1) * ∫ s in (0 : ℝ)..t, ∫ ω, G s ω ∂P) →
    ∃! x : S, (∀ t ∈ Icc (0 : ℝ) T, StronglyMeasurable[F t] (X x t)) ∧
      (∀ᵐ ω ∂P, ContinuousOn (fun t => X x t ω) (Icc 0 T)) ∧
      (∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, X x t ω = rhs X ξ b a I x t ω) := by
  sorry

end OMA.S_mo_481780
