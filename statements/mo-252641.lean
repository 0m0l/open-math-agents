import Mathlib

/-!
# Lawvere's Categories of Space and of Quantity and universal coefficients

Source: https://mathoverflow.net/questions/252641
Credit: @samuelkahessay

Work with real coefficients, so the two pairings can actually be
compared. Around one degree write the chain complex as U → V → W.
Cycles are ker d, boundaries are range b. Intensive quantities are
cocycles modulo coboundaries. In the usual direction, universal
coefficients says precisely that every functional on cycles killing
boundaries comes from a cocycle, uniquely modulo coboundaries.

For the extensive direction one must take care with infinite dimension.
Endow cocycles with the topology of testing on cycles. The continuous
linear functionals on them are precisely the evaluations by cycles,
uniquely modulo boundaries. Coboundaries are automatically invisible.

Finally let test functions on a locally compact Hausdorff space give
cocycles by any linear rule T. A homology class nonnegative on positive
tests gives a unique regular measure. Conversely, we determine exactly
which regular measures come from a homology class. The topology in
this last test uses only cycle evaluations of T, not a norm on functions.
The final identity gives the density action on tests in the pairing.
-/

namespace OMA.S_mo_252641

open Module MeasureTheory CompactlySupportedContinuousMap
open scoped CompactlySupported

variable {U V W : Type} [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
  [AddCommGroup W] [Module ℝ W]

/-- Topology of pointwise evaluation of the selected observables. -/
def Tested {E Z : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Z] [Module ℝ Z]
    (P : E →ₗ[ℝ] Dual ℝ Z) (L : Dual ℝ E) : Prop :=
  @Continuous E ℝ (TopologicalSpace.induced (fun e z => P e z) inferInstance) _ L

abbrev ClosedForms (b : U →ₗ[ℝ] V) := (LinearMap.range b).dualAnnihilator

noncomputable def pairing (b : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W) :
    ↥(ClosedForms b) →ₗ[ℝ] Dual ℝ ↥(LinearMap.ker d) :=
  (LinearMap.ker d).subtype.dualMap.comp (ClosedForms b).subtype

theorem main : ∀ (U V W : Type) [AddCommGroup U] [Module ℝ U] [AddCommGroup V] [Module ℝ V]
    [AddCommGroup W] [Module ℝ W] (b : U →ₗ[ℝ] V) (d : V →ₗ[ℝ] W), d.comp b = 0 →
    (∀ ℓ : Dual ℝ ↥(LinearMap.ker d),
      (∀ z : LinearMap.ker d, z.val ∈ LinearMap.range b → ℓ z = 0) ↔
      ∃ a : ClosedForms b, pairing b d a = ℓ) ∧
    (∀ a a' : ClosedForms b, pairing b d a = pairing b d a' ↔
      ∃ η : Dual ℝ W, a.val - a'.val = η.comp d) ∧
    (∀ L : Dual ℝ ↥(ClosedForms b), Tested (E := ↥(ClosedForms b)) (Z := ↥(LinearMap.ker d)) (pairing b d) L ↔
      ∃ z : LinearMap.ker d, ∀ a, L a = pairing b d a z) ∧
    (∀ z z' : LinearMap.ker d,
      (∀ a : ClosedForms b, pairing b d a z = pairing b d a z') ↔
      z.val - z'.val ∈ LinearMap.range b) ∧
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (T : C_c(X, ℝ) →ₗ[ℝ] ↥(ClosedForms b)),
      (∀ z : LinearMap.ker d, (∀ f : C_c(X, ℝ), 0 ≤ f → 0 ≤ pairing b d (T f) z) ↔
        ∃! μ : Measure X, μ.Regular ∧ ∀ f : C_c(X, ℝ), (∫ x, f x ∂μ) = pairing b d (T f) z) ∧
      (∀ μ : Measure X, ∀ [μ.Regular],
        Tested (E := C_c(X, ℝ)) (Z := ↥(LinearMap.ker d)) ((pairing b d).comp T) (integralPositiveLinearMap μ).toLinearMap ↔
        ∃ z : LinearMap.ker d, ∀ f : C_c(X, ℝ), (∫ x, f x ∂μ) = pairing b d (T f) z) ∧
      ∀ (μ : Measure X) (z z' : LinearMap.ker d) (g : C_c(X, ℝ)),
        (∀ f : C_c(X, ℝ), (∫ x, f x ∂μ) = pairing b d (T f) z) →
        ((∀ f, pairing b d (T f) z' = pairing b d (T (g*f)) z) ↔
          ∀ f : C_c(X, ℝ), pairing b d (T f) z' = ∫ x, g x * f x ∂μ) := by
  sorry

end OMA.S_mo_252641
