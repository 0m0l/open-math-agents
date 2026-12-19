import Mathlib

/-!
# Disjoint area and perimeter maximizers on a convex curve

Source: https://mathoverflow.net/questions/387507

The first (planar) question permits a nonsmooth convex curve. The witness uses `n = 3`.
A convex curve is the boundary of a compact convex planar body with nonempty interior.
Twice the area of a triangle is the absolute determinant below; its perimeter is the sum
of Euclidean side lengths. We allow repetitions of vertices, with area zero and perimeter
interpreted as twice the length of the segment in the degenerate case. The witness has
a positive-area maximum and defeats its perimeter with a nondegenerate triangle.
-/

namespace OMA.S_mo_387507

abbrev Plane := ℝ × ℝ

noncomputable def twiceArea (p q r : Plane) : ℝ :=
  |(q.1 - p.1) * (r.2 - p.2) - (q.2 - p.2) * (r.1 - p.1)|

noncomputable def length (p q : Plane) : ℝ :=
  Real.sqrt ((p.1 - q.1)^2 + (p.2 - q.2)^2)

noncomputable def perimeter (p q r : Plane) : ℝ := length p q + length q r + length r p

def OnCurve (K : Set Plane) (p q r : Plane) : Prop :=
  p ∈ frontier K ∧ q ∈ frontier K ∧ r ∈ frontier K

def Maximizes (K : Set Plane) (score : Plane → Plane → Plane → ℝ) (p q r : Plane) : Prop :=
  OnCurve K p q r ∧ ∀ a b c, OnCurve K a b c → score a b c ≤ score p q r

theorem main : ∃ K : Set Plane, IsCompact K ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    (∃ p q r, Maximizes K twiceArea p q r) ∧
    ¬ ∃ p q r, Maximizes K twiceArea p q r ∧ Maximizes K perimeter p q r := by
  sorry

end OMA.S_mo_387507
