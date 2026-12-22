import Mathlib

/-!
# Is the volume of the image of the moment map an invariant of a symplectic toric manifold?

Source: https://mathoverflow.net/questions/473190
Credit: @marcusbuffett

Use the question's formulation in terms of Delzant polytopes. The
rectangular case of the Delzant condition is positivity of both side
lengths and a unimodular pair of primitive inward edge directions at
each corner. The two rectangles in the theorem can be moment polytopes
of products of two symplectic spheres with the corresponding sizes.
They have equal areas and are inequivalent even under affine
bijections whose linear parts have integer entries.
-/

open MeasureTheory Set

namespace OMA.S_mo_473190

def rectangle (w h : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 w ×ˢ Icc 0 h

def inward (upper : Bool) : ℤ := if upper then -1 else 1

def delzantRectangle (w h : ℝ) : Prop :=
  0 < w ∧ 0 < h ∧
    ∀ upperX upperY : Bool,
      let u : ℤ × ℤ := (inward upperX, 0)
      let v : ℤ × ℤ := (0, inward upperY)
      |u.1 * v.2 - u.2 * v.1| = 1

def intAffine (a b c d : ℤ) (z : ℝ × ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (a * x.1 + b * x.2 + z.1, c * x.1 + d * x.2 + z.2)

theorem main :
    ∃ w₁ h₁ w₂ h₂ : ℝ,
      delzantRectangle w₁ h₁ ∧ delzantRectangle w₂ h₂ ∧
      volume (rectangle w₁ h₁) = volume (rectangle w₂ h₂) ∧
      ¬ ∃ (a b c d : ℤ) (z : ℝ × ℝ),
        Function.Injective (intAffine a b c d z) ∧
          intAffine a b c d z '' rectangle w₁ h₁ = rectangle w₂ h₂ := by
  sorry

end OMA.S_mo_473190
