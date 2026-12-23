import Mathlib

/-!
# Tail bounds for suprema of random processes

Source: https://mathoverflow.net/questions/209849

Credit: @pankajarm

Question: for jointly Gaussian `V₁, …, Vₙ` with variances at most one, the maximum
`M = maxᵢ Vᵢ` satisfies `P(|M - E M| > t) ≤ 2 exp(-t²/2)` with no dependence on `n`.
Is there a dimension-free analogue for non-Gaussian finite families, for instance a bound
`P(|M - E M| > t) ≤ C t^(-α) ∧ 1` with an exponent `α > 0` fixed by moment conditions on
the `Vᵢ`?

Answer formalized here: no, for every fixed moment condition. Fix any order `p > 0` and any
level `K > 0`, and impose on each coordinate that it is centred and has `p`-th absolute
moment at most `K`.
* (construction) For every threshold `t ≥ 0` there is a finite family satisfying these
  conditions whose maximum deviates from its mean by more than `t` almost surely.
* (no dimension-free power tail) Consequently no constants `C` and `α > 0` give
  `P(|M - E M| > t) ≤ min (C t^(-α)) 1` for all `t > 0` uniformly over all such families
  of all finite sizes.

Reading choices:
* The index set is finite and nonempty, written `Fin (n + 1)`; its size is unrestricted,
  which is what dimension-free means.
* The coordinates live on one probability space and are not assumed independent (the
  question does not assume independence; in the Gaussian case they are jointly Gaussian,
  not independent).
* The moment condition is: measurable, in `Lᵖ`, mean zero, and `∫ |Vᵢ|ᵖ ≤ K`. Taking
  `p = 2`, `K = 1` recovers the variance condition of the Gaussian result; requiring mean
  zero only strengthens the negative answer.
* `P(|M - E M| > t)` is read as the measure of `{ω | t < |M ω - ∫ M|}`, converted to a real
  number in the tail-bound part.
-/

namespace OMA.S_mo_209849

open MeasureTheory

/-- The moment condition of order `p` and level `K` on one coordinate `V`. -/
def MomentBounded {Ω : Type} [MeasurableSpace Ω] (p K : ℝ) (μ : Measure Ω) (V : Ω → ℝ) :
    Prop :=
  Measurable V ∧ MemLp V (ENNReal.ofReal p) μ ∧ ∫ ω, V ω ∂μ = 0 ∧
    ∫ ω, |V ω| ^ p ∂μ ≤ K

/-- The pointwise maximum of a finite nonempty family of real random variables. -/
def familyMax {Ω : Type} {n : ℕ} (X : Fin (n + 1) → Ω → ℝ) (ω : Ω) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => X i ω

/-- The event that the maximum deviates from its mean by more than `t`. -/
def deviationEvent {Ω : Type} [MeasurableSpace Ω] {n : ℕ} (μ : Measure Ω)
    (X : Fin (n + 1) → Ω → ℝ) (t : ℝ) : Set Ω :=
  {ω | t < |familyMax X ω - ∫ x, familyMax X x ∂μ|}

theorem main :
    (∀ p : ℝ, 0 < p → ∀ K : ℝ, 0 < K → ∀ t : ℝ, 0 ≤ t →
      ∃ (n : ℕ) (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω)
        (_ : IsProbabilityMeasure μ) (X : Fin (n + 1) → Ω → ℝ),
        (∀ i, MomentBounded p K μ (X i)) ∧ μ (deviationEvent μ X t) = 1) ∧
    (∀ p : ℝ, 0 < p → ∀ K : ℝ, 0 < K → ∀ C α : ℝ, 0 < α →
      ¬ ∀ (n : ℕ) (Ω : Type) (m : MeasurableSpace Ω) (μ : Measure Ω),
          IsProbabilityMeasure μ → ∀ X : Fin (n + 1) → Ω → ℝ,
          (∀ i, MomentBounded p K μ (X i)) → ∀ t : ℝ, 0 < t →
          (μ (deviationEvent μ X t)).toReal ≤ min (C * t ^ (-α)) 1) := by sorry

end OMA.S_mo_209849
