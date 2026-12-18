import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Count
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.MeasurableSpace.Instances
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

open MeasureTheory

namespace OMA.S_mo_476138

/-!
Source: https://mathoverflow.net/questions/476138/
The base is two copies of a two-point orbit, with counting measure. The integers
act by addition modulo two within each copy. Its logarithmic Radon–Nikodym
cocycle is zero, so the Maharam action is the skew product for the zero cocycle.
The two alternatives have the same action on all functions lifted from the
base, hence preserve every lifted bounded invariant function.
-/

abbrev Base := ZMod 2 × Bool

def shift (n : ℤ) (x : Base) : Base := ((n : ZMod 2) + x.1, x.2)

def Cocycle (a : ℤ → Base → ℝ) : Prop :=
  ∀ n m x, a (n + m) x = a n (shift m x) + a m x

def skew (a : ℤ → Base → ℝ) (n : ℤ) (x : Base × ℝ) : Base × ℝ :=
  (shift n x.1, a n x.1 + x.2)

def Conjugate (a b : ℤ → Base → ℝ) : Prop :=
  ∃ e : (Base × ℝ) ≃ (Base × ℝ),
    ∀ n x, e (skew a n x) = skew b n (e x)

theorem main :
    (∀ n, MeasurePreserving (shift n) (Measure.count : Measure Base) Measure.count) ∧
    ∃ a b : ℤ → Base → ℝ, Cocycle a ∧ Cocycle b ∧ a ≠ 0 ∧ b ≠ 0 ∧
      (∃ e : (Base × ℝ) ≃ (Base × ℝ), Measurable e ∧ Measurable e.symm ∧
        ∀ n x, e (skew 0 n x) = skew a n (e x)) ∧
      ¬ Conjugate 0 b ∧
      ∀ (F : Base → ℝ), (∀ n x, F (shift n x) = F x) →
        ∀ n x, F (skew a n x).1 = F x.1 ∧ F (skew b n x).1 = F x.1 := by sorry

end OMA.S_mo_476138
