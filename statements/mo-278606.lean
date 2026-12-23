import Mathlib

/-!
# Changing a torus of revolution to match the plane sections of the sphere

Source: https://mathoverflow.net/questions/278606
Credit: @kent234535

The question asks whether changing the meridian curve can make all plane
sections through the x-axis match. In meridian arclength s, the metric of a
regular surface of revolution of positive radius r is ds² + r² dv², where v
is the rotation angle. The coordinate u obtained by integrating ds / r gives
the conformal metric r² (du² + dv²). We use the lift u + iv of those coordinates.
The obstruction allows every positive meridian period and only requires the
radius and height functions in these coordinates to be continuous.

We express the same-plane condition as equality of the images of sections.
The sphere maps below include the conformal branched double covers of the source.
The only fiber-size property needed is finiteness of the two axis fibers along
an angular interval in one turn. The meridian clock can be oriented so that the
stereographic coordinate of the map is complex analytic.
-/

open Set

namespace OMA.S_mo_278606

abbrev Point := ℝ × ℝ × ℝ

def position (u v : ℝ) : ℂ := ⟨u, v⟩

structure Profile where
  radius : ℝ → ℝ
  height : ℝ → ℝ
  period : ℝ
  period_pos : 0 < period
  radius_periodic : Function.Periodic radius period
  height_periodic : Function.Periodic height period
  radius_pos : ∀ u, 0 < radius u
  radius_continuous : Continuous radius
  height_continuous : Continuous height
  height_nonzero : ∃ u, height u ≠ 0
  simple : InjOn (fun u => (radius u, height u)) (Ico 0 period)

noncomputable def Profile.surface (T : Profile) (p : ℂ) : Point :=
  (T.radius p.re * Real.cos p.im, T.radius p.re * Real.sin p.im, T.height p.re)

def unitSphere : Set Point := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

def axisPlane (a b : ℝ) : Set Point := {p | a * p.2.1 + b * p.2.2 = 0}

def onAxis (p : Point) : Prop := p.2.1 = 0 ∧ p.2.2 = 0

noncomputable def stereo (p : Point) : ℂ := ⟨p.2.1 / (1 + p.1), p.2.2 / (1 + p.1)⟩

structure SphereMap (T : Profile) where
  map : ℂ → Point
  mem_sphere : ∀ p, map p ∈ unitSphere
  meridian_periodic : Function.Periodic map (T.period : ℂ)
  angular_periodic : Function.Periodic map ((2 * Real.pi : ℝ) * Complex.I)
  conformal : ∀ p, (map p).1 ≠ -1 → AnalyticAt ℂ (fun q => stereo (map q)) p
  axis_finite : ∀ u : ℝ,
    {v | v ∈ Ioo 0 (Real.pi / 2) ∧ onAxis (map (position u v))}.Finite

def MatchesSections (T : Profile) (S : SphereMap T) : Prop :=
  ∀ a b : ℝ, a ≠ 0 ∨ b ≠ 0 →
    S.map '' (T.surface ⁻¹' axisPlane a b) = unitSphere ∩ axisPlane a b

theorem main : ∃ (T : Profile) (S : SphereMap T), MatchesSections T S := by
  sorry

end OMA.S_mo_278606
