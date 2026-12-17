import Mathlib

/-!
# The finite distribution of the sequential separation process

Source: https://mathoverflow.net/questions/467493 (CC BY-SA 4.0).

The sampling law for the question is uniform area on the unit square.
The recursion applies to any sampling law, with each proposal independent.
A state stores only the earlier accepted points. Squared Euclidean
distance makes the acceptance test explicit. The recurrence propagates
an arbitrary weight on the number of new acceptances. Taking the weight
to be the indicator of an integer gives the full finite probability mass
function, with initial state the empty list. Inserting a point already
present leaves the set size unchanged, including when the radius is zero.
-/

open MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_467493

abbrev Point := ℝ × ℝ

noncomputable def unitSquareLaw : Measure Point :=
  volume.restrict (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)

def separated (r : ℝ) (x y : Point) : Prop :=
  r ^ 2 ≤ (x.1 - y.1) ^ 2 + (x.2 - y.2) ^ 2

def Good (r : ℝ) : List Point → Point → Prop
  | [], _ => True
  | y :: s, x => (x ≠ y ∧ separated r x y) ∧ Good r s x

def Samples : ℕ → Type
  | 0 => PUnit
  | n + 1 => Point × Samples n

instance sampleMeasurable : (n : ℕ) → MeasurableSpace (Samples n)
  | 0 => inferInstanceAs (MeasurableSpace PUnit)
  | n + 1 => @Prod.instMeasurableSpace Point (Samples n) inferInstance (sampleMeasurable n)

noncomputable def law (ν : Measure Point) : (n : ℕ) → Measure (Samples n)
  | 0 => Measure.dirac PUnit.unit
  | n + 1 => ν.prod (law ν n)

noncomputable def count (r : ℝ) : (n : ℕ) → List Point → Samples n → ℕ
  | 0, _, _ => 0
  | n + 1, s, x => by
      classical
      exact if Good r s x.1 then count r n (x.1 :: s) x.2 + 1 else count r n s x.2

noncomputable def distribution (ν : Measure Point) (r : ℝ) (n : ℕ)
    (s : List Point) (w : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ x, w (count r n s x) ∂(law ν n)

open scoped Classical in
theorem main :
    IsProbabilityMeasure unitSquareLaw ∧
    ∀ (ν : Measure Point) [IsProbabilityMeasure ν] (r : ℝ), 0 ≤ r →
      ∀ (s : List Point) (w : ℕ → ℝ≥0∞),
        distribution ν r 0 s w = w 0 ∧
        ∀ n : ℕ, distribution ν r (n + 1) s w =
          ∫⁻ x, (if Good r s x then
            distribution ν r n (x :: s) (fun k => w (k + 1))
          else distribution ν r n s w) ∂ν := by
  sorry

end OMA.S_mo_467493
