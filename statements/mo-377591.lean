import Mathlib

/-!
# Straight grazing generators and exposed ruled sides of a moving cylinder

Source: https://mathoverflow.net/questions/377591
Credit: @treybeathard-jpg

Write m = (f + g) / 2 and u = (g - f) / 2, where f and g are the end
centers of the cylinder of length 2 and radius 1. The unit vector u is its
axis direction. Every admissible pair of end curves is represented by
m - u and m + u in these coordinates.

The instantaneous lateral envelope condition is the vanishing time derivative
of the squared distance to the moving axis at a fixed lateral point. At axial
coordinate s it is the normal-speed equation (m' + s u') · n = 0. For each
s with nonzero transverse velocity the two radial solutions are the oppositely
oriented normalized cross products. A full straight generator occurs precisely
when its normal is perpendicular to both velocities. If some transverse
velocity is nonzero, the scalar triple product distinguishes two opposite full
generators from none. When both transverse velocities vanish the whole lateral
cylinder is stationary to first order.

An instantaneous envelope can contain points covered at another time. For an
actual ruled boundary result, suppose all the axis segments lie in one fixed
plane. The two parallel supporting planes one unit away meet the swept volume
in exactly the two line-segment sweeps, even in the presence of self-overlap.
Their points belong to the topological boundary of the swept volume.
See Bedi, Mann and Menzel, "Flank milling with flat end milling cutters"
(doi:10.1016/S0010-4485(01)00213-5), for the cylindrical grazing calculation.
-/

open Set Filter
open scoped Topology

namespace OMA.S_mo_377591

abbrev Vec := ℝ × ℝ × ℝ

def dot (x y : Vec) : ℝ := x.1*y.1 + x.2.1*y.2.1 + x.2.2*y.2.2

def cross (x y : Vec) : Vec :=
  (x.2.1*y.2.2 - x.2.2*y.2.1, x.2.2*y.1 - x.1*y.2.2, x.1*y.2.1 - x.2.1*y.1)

noncomputable def sideNormal (u v : Vec) : Vec :=
  (Real.sqrt (dot (cross u v) (cross u v)))⁻¹ • cross u v

def radial (u : Vec) : Set Vec := {n | dot n n = 1 ∧ dot u n = 0}

def grazing (u v : Vec) : Set Vec := {n | n ∈ radial u ∧ dot v n = 0}

def fullGenerators (u v w : Vec) : Set Vec :=
  {n | ∀ s ∈ Icc (-1 : ℝ) 1, n ∈ grazing u (v + s • w)}

def axisDistanceSq (m u p : Vec) : ℝ :=
  dot (p - m) (p - m) - (dot u (p - m))^2

def sweep (m u : ℝ → Vec) (a b : ℝ) : Set Vec :=
  {x | ∃ t ∈ Icc a b, ∃ s ∈ Icc (-1 : ℝ) 1, ∃ r : Vec,
    dot (u t) r = 0 ∧ dot r r ≤ 1 ∧ x = m t + s • u t + r}

def sheet (m u : ℝ → Vec) (a b : ℝ) (n : Vec) : Set Vec :=
  {x | ∃ t ∈ Icc a b, ∃ s ∈ Icc (-1 : ℝ) 1, x = m t + s • u t + n}

def ContactLaw : Prop :=
  ∀ (m u : ℝ → Vec) (t s : ℝ) (n : Vec),
    DifferentiableAt ℝ m t → DifferentiableAt ℝ u t →
    (∀ᶠ r in 𝓝 t, dot (u r) (u r) = 1) → n ∈ radial (u t) →
    deriv (fun r => axisDistanceSq (m r) (u r) (m t + s • u t + n)) t =
      -2 * dot (deriv m t + s • deriv u t) n

/-- A point on an exposed lateral side at an interior time and axial coordinate
must meet the instantaneous normal-speed criterion. -/
def ExposedContact : Prop :=
  ∀ (m u : ℝ → Vec) (a b t s : ℝ) (n : Vec),
    t ∈ Ioo a b → s ∈ Ioo (-1 : ℝ) 1 →
    DifferentiableAt ℝ m t → DifferentiableAt ℝ u t →
    (∀ᶠ r in 𝓝 t, dot (u r) (u r) = 1) → n ∈ radial (u t) →
    m t + s • u t + n ∈ frontier (sweep m u a b) →
    n ∈ grazing (u t) (deriv m t + s • deriv u t)

def Classification : Prop :=
  (∀ u v : Vec, dot u u = 1 → cross u v ≠ 0 →
    grazing u v = {sideNormal u v, -sideNormal u v}) ∧
  (∀ u v w : Vec, dot u u = 1 →
    (cross u v = 0 ∧ cross u w = 0 → fullGenerators u v w = radial u) ∧
    (cross u v ≠ 0 → dot (cross u v) w = 0 →
      fullGenerators u v w = {sideNormal u v, -sideNormal u v}) ∧
    (cross u v = 0 → cross u w ≠ 0 →
      fullGenerators u v w = {sideNormal u w, -sideNormal u w}) ∧
    (dot (cross u v) w ≠ 0 → fullGenerators u v w = ∅))

def PlanarSweep : Prop :=
  ∀ (m u : ℝ → Vec) (a b h : ℝ) (n : Vec),
    dot n n = 1 →
    (∀ t ∈ Icc a b, dot n (m t) = h ∧ dot n (u t) = 0 ∧ dot (u t) (u t) = 1) →
    sweep m u a b ⊆ {x | h - 1 ≤ dot n x ∧ dot n x ≤ h + 1} ∧
    sweep m u a b ∩ {x | dot n x = h + 1} = sheet m u a b n ∧
    sweep m u a b ∩ {x | dot n x = h - 1} = sheet m u a b (-n) ∧
    sheet m u a b n ∪ sheet m u a b (-n) ⊆ frontier (sweep m u a b)

/-- Under planar motion, a nonstationary exposed point away from temporal ends
and axial caps lies on one of the two ruled sheets. -/
def PlanarExposedSides : Prop :=
  ∀ (m u : ℝ → Vec) (a b h t s : ℝ) (normal n : Vec),
    dot normal normal = 1 →
    (∀ r ∈ Icc a b, dot normal (m r) = h ∧ dot normal (u r) = 0 ∧ dot (u r) (u r) = 1) →
    t ∈ Ioo a b → s ∈ Ioo (-1 : ℝ) 1 →
    DifferentiableAt ℝ m t → DifferentiableAt ℝ u t → n ∈ radial (u t) →
    cross (u t) (deriv m t + s • deriv u t) ≠ 0 →
    m t + s • u t + n ∈ frontier (sweep m u a b) →
    m t + s • u t + n ∈ sheet m u a b normal ∪ sheet m u a b (-normal)

theorem main : ContactLaw ∧ ExposedContact ∧ Classification ∧ PlanarSweep ∧
    PlanarExposedSides := by
  sorry

end OMA.S_mo_377591
