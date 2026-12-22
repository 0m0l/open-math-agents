import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Uniqueness of localic Radon–Nikodym derivatives

Source: https://mathoverflow.net/questions/261561

The frame is the frame of opens of an arbitrary locale, with a finite
Scott-continuous probability valuation. A locale map into the nonnegative
lower reals is presented by the inverse images of its strict upper rays.
Roundedness is included, as are the rays at negative thresholds. The density's
valuation is the layer-cake integral on each open. Integrability is expressed
on each open so the integral uses the real-valued Lebesgue integral; for a
nonnegative density it follows from a finite integral on the top open.
-/

open MeasureTheory Set

namespace OMA.S_mo_261561

structure ProbabilityValuation (L : Type*) [Order.Frame L] where
  mass : L → ℝ
  monotone_mass : Monotone mass
  mass_bot : mass ⊥ = 0
  mass_top : mass ⊤ = 1
  modular : ∀ U V, mass (U ⊔ V) + mass (U ⊓ V) = mass U + mass V
  directed_sup : ∀ s : Set L, s.Nonempty → DirectedOn (· ≤ ·) s →
    mass (sSup s) = sSup (mass '' s)

structure LowerRealMap (L : Type*) [Order.Frame L] where
  ray : ℝ → L
  antitone_ray : Antitone ray
  negative_ray : ∀ t < 0, ray t = ⊤
  rounded : ∀ a, ray a = ⨆ b : {b : ℝ // a < b}, ray b

def profile {L : Type*} [Order.Frame L] (μ : ProbabilityValuation L)
    (f : LowerRealMap L) (U : L) (t : ℝ) : ℝ :=
  μ.mass (U ⊓ f.ray t)

noncomputable def densityMass {L : Type*} [Order.Frame L]
    (μ : ProbabilityValuation L) (f : LowerRealMap L) (U : L) : ℝ :=
  ∫ t in Ioi (0 : ℝ), profile μ f U t

def IsProbabilityDensity {L : Type*} [Order.Frame L]
    (μ : ProbabilityValuation L) (f : LowerRealMap L) : Prop :=
  (∀ U, IntegrableOn (profile μ f U) (Ioi (0 : ℝ))) ∧ densityMass μ f ⊤ = 1

theorem main : ∀ {L : Type*} [Order.Frame L] (μ : ProbabilityValuation L),
    (∀ U V, μ.mass U = μ.mass (U ⊓ V) → U ≤ V) →
    ∀ (f g : LowerRealMap L), IsProbabilityDensity μ f → IsProbabilityDensity μ g →
    (∀ U, densityMass μ f U = densityMass μ g U) → f = g := by sorry

end OMA.S_mo_261561
