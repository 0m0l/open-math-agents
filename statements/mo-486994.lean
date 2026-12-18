import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Convex.Join
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Why the affine flow works in the planar John ellipsoid argument

Source: https://mathoverflow.net/questions/486994.
The question asks why Howard's affine deformation is useful, and how it comes
from the indicated differential equation.

The point (r, 0) gives room to stretch horizontally to the right. A horizontal
scaling by a followed by translation by c sends the leftmost point to c - a.
Since the hull has no point to the left of x = -1, the smallest possible
translation is c = a - 1, which preserves the left support line. Contract toward
the horizontal axis to stay within the two tangent support lines from (r, 0).
The horizontal and vertical infinitesimal rates in these coordinates are
1 and -λ. Exponentiating these rates gives the stated flow.

The exact containment test below is obtained by comparing support functions.
At a unit normal with first coordinate u, the disk and the added point have
support values 1 and r * u. The active support switches at u = 1 / r, so the
tangent support lines set the contraction required for the entire ellipse.
Taking the first variation gives the strict threshold λ > 1 / (r - 1).
The area condition simultaneously requires λ < 1, which explains r > 2.
-/

namespace OMA.S_mo_486994

open Set Filter MeasureTheory
open scoped Topology

abbrev Plane := ℝ × ℝ

def disk : Set Plane := {p | p.1 ^ 2 + p.2 ^ 2 ≤ 1}

def hull (r : ℝ) : Set Plane := convexHull ℝ (insert (r, 0) disk)

def deform (a b : ℝ) (p : Plane) : Plane := (-1 + a * (1 + p.1), b * p.2)

noncomputable def flow (l t : ℝ) : Plane → Plane :=
  deform (Real.exp t) (Real.exp (-l * t))

theorem main :
    (∀ (l t s : ℝ) (p : Plane),
      flow l 0 p = p ∧ flow l (t + s) p = flow l t (flow l s p) ∧
      (flow l t (-1, p.2)).1 = -1 ∧
      HasDerivAt (fun u => (flow l u p).1) (1 + (flow l t p).1) t ∧
      HasDerivAt (fun u => (flow l u p).2) (-l * (flow l t p).2) t) ∧
    (∀ (r a b c : ℝ), 1 < r →
      (fun p : Plane => (c + a * p.1, b * p.2)) '' disk ⊆ hull r → a - 1 ≤ c) ∧
    (∀ (r a b : ℝ), 1 < r → 1 ≤ a → 0 < b → b ≤ 1 →
      (deform a b '' disk ⊆ hull r ↔ 2 * (a - 1) ≤ (r - 1) * (1 - b ^ 2))) ∧
    (∀ (r l : ℝ), 1 < r → 0 < l →
      ((∀ᶠ t in 𝓝[>] (0 : ℝ), flow l t '' disk ⊆ hull r) ↔ 1 < (r - 1) * l)) ∧
    (∀ (l t : ℝ), volume (flow l t '' disk) =
      ENNReal.ofReal (Real.exp ((1 - l) * t)) * volume disk) ∧
    (∀ r : ℝ, 2 < r → ∃ l : ℝ, 0 < l ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        flow l t '' disk ⊆ hull r ∧ volume disk < volume (flow l t '' disk)) := by sorry

end OMA.S_mo_486994
