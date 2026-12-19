import Mathlib

/-! # Change of two normal coordinates based on two nearby points?
https://mathoverflow.net/questions/404460

Test the proposed geodesic translation law on the round unit sphere. The common
normal neighborhood is the open hemisphere X+Y+Z>0. Move the north pole a
positive angle t<π/2 along the XZ meridian. Its unit tangent and the constant
Y-axis form the parallel orthonormal frame along this geodesic. The spherical
logarithm at b is θ/sin(θ) times the tangent projection of z at b, where θ is
their angle; its value at b is zero. -/
namespace OMA.S_mo_404460

abbrev V := ℝ × ℝ × ℝ

def dot (a b : V) : ℝ := a.1*b.1 + a.2.1*b.2.1 + a.2.2*b.2.2

abbrev U := {v : V // dot v v = 1 ∧ 0 < v.1 + v.2.1 + v.2.2}

noncomputable def meridian (t : ℝ) : V := (Real.sin t, 0, Real.cos t)
noncomputable def tangent (t : ℝ) : V := (Real.cos t, 0, -Real.sin t)
def side : V := (0, 1, 0)

noncomputable def sphereLog (b z : V) : V :=
  let c := dot b z
  let θ := Real.arccos c
  (θ / Real.sin θ) • (z - c • b)

noncomputable def coords (t : ℝ) (z : V) : ℝ × ℝ :=
  (dot (tangent t) (sphereLog (meridian t) z), dot side (sphereLog (meridian t) z))

theorem main : ∀ t : ℝ, 0 < t → t < Real.pi / 2 →
  (meridian t ∈ {v : V | dot v v = 1 ∧ 0 < v.1 + v.2.1 + v.2.2}) ∧
  ¬ (∀ z : U, coords 0 z.val = coords t z.val + coords 0 (meridian t)) := by sorry

end OMA.S_mo_404460
