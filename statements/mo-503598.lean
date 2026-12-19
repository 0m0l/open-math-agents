import Mathlib

/-!
# Cavalieri extensions in the plane

Source: https://mathoverflow.net/questions/503598
Credit: @mjkang-estrella

The question asks whether a sequence of Lebesgue extensions satisfying several
symmetry and section principles is consistent, and whether a small subset
already contradicts choice. We ask for just the first two extensions, horizontal
translation invariance of the planar measure on its measurable sets, and the
vertical Cavalieri principle on the unit square. The latter requires that
replacing each measurable vertical section of a measurable set by another
measurable section of the same length gives a measurable set of the same area.
The sigma algebras of the extensions may be arbitrary. There is no posted
MathOverflow answer.
-/

namespace OMA.S_mo_503598

open Set MeasureTheory

def interval : Set ℝ := Ico 0 1

def sectionAt (e : Set (ℝ × ℝ)) (x : ℝ) : Set ℝ := {y | (x,y) ∈ e}

def translate (r : ℝ) (e : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {p | (p.1-r,p.2) ∈ e}

noncomputable def lengthMeasure : Measure ℝ := volume
noncomputable def areaMeasure : Measure (ℝ × ℝ) := volume.prod volume

def lineExtension (m : MeasurableSpace ℝ) (μ : @Measure ℝ m) : Prop :=
  (borel ℝ ≤ m) ∧ ∀ e : Set ℝ, @MeasurableSet _ (borel ℝ) e → μ e = lengthMeasure e

def planeExtension (m : MeasurableSpace (ℝ × ℝ)) (ν : @Measure (ℝ × ℝ) m) : Prop :=
  (borel (ℝ × ℝ) ≤ m) ∧
    ∀ e : Set (ℝ × ℝ), @MeasurableSet _ (borel (ℝ × ℝ)) e → ν e = areaMeasure e

theorem main : ∃ (m : MeasurableSpace ℝ) (n : MeasurableSpace (ℝ × ℝ))
    (μ : @Measure ℝ m) (ν : @Measure (ℝ × ℝ) n),
    lineExtension m μ ∧ planeExtension n ν ∧
    (∀ (r : ℝ) (e : Set (ℝ × ℝ)), @MeasurableSet _ n e →
      @MeasurableSet _ n (translate r e) ∧ ν (translate r e) = ν e) ∧
    (∀ e f : Set (ℝ × ℝ), e ⊆ interval ×ˢ interval → f ⊆ interval ×ˢ interval →
      @MeasurableSet _ n e →
      (∀ x, @MeasurableSet _ m (sectionAt e x) ∧ @MeasurableSet _ m (sectionAt f x) ∧
        μ (sectionAt e x) = μ (sectionAt f x)) →
      @MeasurableSet _ n f ∧ ν e = ν f) := by
  sorry

end OMA.S_mo_503598
