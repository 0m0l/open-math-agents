import Mathlib

/-!
# Continuity of the measure of almost-critical values

Source: https://mathoverflow.net/questions/109799

On a compact domain let `g` be the continuous norm of the gradient.
The proof applies to any continuous real-valued `g`. At a threshold
`t` the distribution of the strict sublevels is continuous exactly
when the measures of the strict and closed sublevel images agree.
In particular, Sard's nullity of the critical values gives continuity
at zero when `g` is nonnegative.
-/

namespace OMA.S_mo_109799

open Set MeasureTheory

def strictValues {X : Type*} (K : Set X) (f g : X → ℝ) (t : ℝ) : Set ℝ :=
  f '' (K ∩ g ⁻¹' Iio t)

def closedValues {X : Type*} (K : Set X) (f g : X → ℝ) (t : ℝ) : Set ℝ :=
  f '' (K ∩ g ⁻¹' Iic t)

theorem main : ∀ (X : Type*) [TopologicalSpace X] (K : Set X) (f g : X → ℝ),
    IsCompact K → Continuous f → Continuous g →
    ∀ t : ℝ,
      ContinuousAt (fun s => volume (strictValues K f g s)) t ↔
        volume (strictValues K f g t) = volume (closedValues K f g t) := by
  sorry

end OMA.S_mo_109799
