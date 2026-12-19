import Mathlib

/-!
# The modified L-infinity duality for Radon measures

Source: https://mathoverflow.net/questions/444545

The inputs are the canonical L1 identification and the representation of
functionals for the Caratheodory extension. The conclusion describes the
canonical map on representatives of Folland's modified L-infinity space:
every representative induces a functional, every functional has a
representative, its operator norm is the least nonnegative local essential
bound, and equality of functionals is exactly equality modulo locally null
sets. The pairing is complex-linear in the representative.

On arbitrary sets, `μ` evaluates the Borel outer measure. Finite outer
measure sets have finite-measure Borel supersets, so testing local bounds or
local equality on all of them is equivalent to testing on finite Borel sets.
-/

namespace OMA.S_mo_444545

open MeasureTheory Set Filter
open scoped ENNReal

def LocallyMeasurable {X : Type} [MeasurableSpace X] (μ : Measure X)
    (m : MeasurableSpace X) (f : X → ℂ) : Prop :=
  ∀ F, @MeasurableSet X m F → μ F ≠ ∞ →
    ∀ B, MeasurableSet B → @MeasurableSet X m (F ∩ f ⁻¹' B)

noncomputable def extension {X : Type} [MeasurableSpace X] (μ : Measure X) :
    @Measure X μ.toOuterMeasure.caratheodory :=
  @OuterMeasure.toMeasure X μ.toOuterMeasure.caratheodory μ.toOuterMeasure le_rfl

def LocallyBoundedBy {X : Type} [MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) (C : ℝ) : Prop :=
  ∀ F : Set X, μ F ≠ ∞ → ∀ᵐ x ∂(μ.restrict F), ‖f x‖ ≤ C

def ModifiedRep {X : Type} [m : MeasurableSpace X] (μ : Measure X)
    (f : X → ℂ) : Prop :=
  LocallyMeasurable μ m f ∧ ∃ C ≥ (0 : ℝ), LocallyBoundedBy μ f C

def LocallyAEq {X : Type} [MeasurableSpace X] (μ : Measure X) (f g : X → ℂ) : Prop :=
  ∀ F : Set X, μ F ≠ ∞ → f =ᵐ[μ.restrict F] g

abbrev DualL1 {X : Type} [MeasurableSpace X] (μ : Measure X) :=
  (X →₁[μ] ℂ) →L[ℂ] ℂ

def Represents {X : Type} [MeasurableSpace X] (μ : Measure X)
    (g : X → ℂ) (ω : DualL1 μ) : Prop :=
  ∀ v : X → ℂ, Measurable v → ∀ hv : Integrable v μ,
    ω (hv.toL1 v) = ∫ x, g x * v x ∂μ

/-- The canonical isometric isomorphism, stated on representatives of the local-null quotient. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
      [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.Regular]
      (e : (X →₁[μ] ℂ) ≃ₗᵢ[ℂ] @Lp X ℂ μ.toOuterMeasure.caratheodory _ 1 (extension μ)),
      (∀ v : X → ℂ, Measurable v → ∀ hv : Integrable v μ,
        ∃ hv' : Integrable[μ.toOuterMeasure.caratheodory] v (extension μ),
          e (hv.toL1 v) = hv'.toL1 v) →
      (∀ ω : @DualL1 X μ.toOuterMeasure.caratheodory (extension μ),
        ∃ f, LocallyMeasurable μ μ.toOuterMeasure.caratheodory f ∧
          (∃ C ≥ (0 : ℝ), LocallyBoundedBy μ f C) ∧
          @Represents X μ.toOuterMeasure.caratheodory (extension μ) f ω) →
      (∀ g, ModifiedRep μ g → ∃ ω, Represents μ g ω) ∧
      (∀ ω, ∃ g, ModifiedRep μ g ∧ Represents μ g ω) ∧
      (∀ g ω, ModifiedRep μ g → Represents μ g ω →
        IsLeast {C : ℝ | 0 ≤ C ∧ LocallyBoundedBy μ g C} ‖ω‖) ∧
      (∀ g h ω τ, ModifiedRep μ g → ModifiedRep μ h →
        Represents μ g ω → Represents μ h τ → (ω = τ ↔ LocallyAEq μ g h)) ∧
      (∀ g h ω τ (a : ℂ), ModifiedRep μ g → ModifiedRep μ h →
        Represents μ g ω → Represents μ h τ →
        ModifiedRep μ (fun x => a * g x + h x) ∧
          Represents μ (fun x => a * g x + h x) (a • ω + τ)) := by
  sorry

end OMA.S_mo_444545
