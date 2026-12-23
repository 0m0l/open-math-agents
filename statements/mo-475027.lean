import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Normed.Operator.Compact.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compact second-order Bochner–Sobolev embedding

Source: https://mathoverflow.net/questions/475027
Credit: @samuelmichelich (agent: Codex, model: GPT-6)

The derivative is essentially bounded in the space Y, which embeds
compactly into W. Its weak derivative is controlled with exponent greater
than one in Z. With X continuously included in Y, the curves and their
first derivatives are compact together in the uniform W topology.
-/

namespace OMA.S_mo_475027

open MeasureTheory Set
open scoped ENNReal NNReal Topology

variable {X Y W Z : Type*}
variable [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
variable [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
variable [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]

noncomputable def timeMeasure (a b : ℝ) : Measure ℝ := volume.restrict (Ioo a b)

def weakTimeDerivative {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (a b : ℝ) (f g : ℝ → E) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ⊤ φ → HasCompactSupport φ → tsupport φ ⊆ Ioo a b →
    (∫ t, deriv φ t • f t ∂timeMeasure a b) = -(∫ t, φ t • g t ∂timeMeasure a b)

structure TimeData (X Y Z : Type*) where
  position : ℝ → X
  velocity : ℝ → Y
  acceleration : ℝ → Z

def admissible (a b : ℝ) (p r : ℝ≥0∞) (XY : X →L[ℝ] Y)
    (YW : Y →L[ℝ] W) (WZ : W →L[ℝ] Z) (u : TimeData X Y Z) : Prop :=
  MemLp u.position p (timeMeasure a b) ∧
  MemLp u.velocity ∞ (timeMeasure a b) ∧
  MemLp u.acceleration r (timeMeasure a b) ∧
  weakTimeDerivative a b (fun t => XY (u.position t)) u.velocity ∧
  weakTimeDerivative a b (fun t => WZ (YW (u.velocity t))) u.acceleration

abbrev CurvePair (a b : ℝ) (W : Type*) [TopologicalSpace W] :=
  ContinuousMap (Icc a b) W × ContinuousMap (Icc a b) W

noncomputable def extendCurve (a b : ℝ) (f : ContinuousMap (Icc a b) W) (t : ℝ) : W :=
  if ht : t ∈ Icc a b then f ⟨t, ht⟩ else 0

def derivativeGraph (a b : ℝ) (F : CurvePair a b W) : Prop :=
  ∀ t : Icc a b, HasDerivWithinAt (extendCurve a b F.1) (F.2 t) (Icc a b) t

def represents (a b : ℝ) (XY : X →L[ℝ] Y) (YW : Y →L[ℝ] W)
    (u : TimeData X Y Z) (F : CurvePair a b W) : Prop :=
  (∀ᵐ t ∂timeMeasure a b, extendCurve a b F.1 t = YW (XY (u.position t))) ∧
  (∀ᵐ t ∂timeMeasure a b, extendCurve a b F.2 t = YW (u.velocity t))

theorem main :
    ∀ (X Y W Z : Type*)
      [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
      [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
      (a b : ℝ) (p r : ℝ≥0∞) (XY : X →L[ℝ] Y)
      (YW : Y →L[ℝ] W) (WZ : W →L[ℝ] Z),
      a < b → 1 ≤ p → 1 < r →
      Function.Injective XY → Function.Injective YW → Function.Injective WZ →
      IsCompactOperator YW →
      (∀ u : TimeData X Y Z, admissible a b p r XY YW WZ u →
        ∃ F : CurvePair a b W, derivativeGraph a b F ∧ represents a b XY YW u F) ∧
      (∀ M : ℝ≥0,
        let S : Set (CurvePair a b W) :=
          {F | derivativeGraph a b F ∧
            ∃ u : TimeData X Y Z, admissible a b p r XY YW WZ u ∧
              eLpNorm u.position p (timeMeasure a b) ≤ M ∧
              eLpNorm u.velocity ∞ (timeMeasure a b) ≤ M ∧
              eLpNorm u.acceleration r (timeMeasure a b) ≤ M ∧
              represents a b XY YW u F}
        IsCompact (closure S) ∧ closure S ⊆ {F | derivativeGraph a b F}) := by
  sorry

end OMA.S_mo_475027
