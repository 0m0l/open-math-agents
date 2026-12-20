import Mathlib

/-!
# Maximal symmetry at the speed of light

Source: https://mathoverflow.net/questions/343485

There exists a Lorentzian four-manifold whose full global isometry group has dimension six
and whose orbits are all lightlike. We use the flat open slab `-1 < u < 1` in null
coordinates `(u,v,x,y)`, with metric `2 du dv - dx² - dy²`, as in the MathOverflow answer.
The comment about containing the entire spatial rotation group is a separate preference.

A global metric isometry on this convex slab preserves the signed squared interval between
any two events. Indeed, the straight segment is the unique affinely parameterized geodesic
joining the events on the unit time interval. An isometry preserves its constant squared speed.
The theorem classifies all interval-preserving bijections as affine metric isometries.
It gives an explicit homeomorphism with two discrete signs, the standard circle, and five
real coordinates. Both evaluation in these parameters and parameter recovery from five
evaluations extend to smooth ambient maps. This gives the smooth six-dimensional
parametrization in the natural evaluation coordinates of the affine group.

The orbit through an event is the union of the leaves with the same or opposite null
coordinate. The leaves are disjoint unless the coordinate is zero. At each point their
tangent hyperplane has a one-dimensional radical.
-/

open scoped ContDiff

namespace OMA.S_mo_343485

abbrev Point := ℝ × ℝ × ℝ × ℝ

def u (p : Point) : ℝ := p.1
def v (p : Point) : ℝ := p.2.1
def x (p : Point) : ℝ := p.2.2.1
def y (p : Point) : ℝ := p.2.2.2

def slab : Set Point := {p | u p ∈ Set.Ioo (-1) 1}
abbrev Event := ↥slab

def metric (p q : Point) : ℝ :=
  u p * v q + v p * u q - x p * x q - y p * y q

def interval (p q : Point) : ℝ := metric (p - q) (p - q)

abbrev GlobalIsometry :=
  {f : Event → Event // Function.Bijective f ∧ ∀ p q, interval (f p) (f q) = interval p q}

abbrev Sign := {s : ℝ // s = 1 ∨ s = -1}
abbrev Parameters := Sign × Sign × Circle × ℝ × ℝ × ℝ × ℝ × ℝ
abbrev AmbientParameters := ℝ × ℝ × ℂ × ℝ × ℝ × ℝ × ℝ × ℝ

def coordinates : Parameters → AmbientParameters
  | (s, d, r, w, z, a, b, c) => (s, d, r, w, z, a, b, c)

/-- A null-coordinate reflection, a transverse orthogonal map, two null rotations,
and three translations. -/
noncomputable def action (k : AmbientParameters) (p : Point) : Point :=
  let (s, d, r, w, z, a, b, c) := k
  let X := r.re * x p - d * r.im * y p
  let Y := r.im * x p + d * r.re * y p
  (s * u p, s * (v p + w * X + z * Y + (w ^ 2 + z ^ 2) / 2 * u p) + c,
   X + w * u p + a, Y + z * u p + b)

/-- Origin and four probes along the coordinate directions, all inside the slab. -/
noncomputable def probe (i : Fin 5) : Event :=
  ⟨![((0 : ℝ), 0, 0, 0), (1/2, 0, 0, 0), (0, 1, 0, 0),
      (0, 0, 1, 0), (0, 0, 0, 1)] i, by fin_cases i <;> norm_num [slab, u]⟩

/-- Read the parameters of a normalized affine isometry from its values at the probes. -/
def recover (f : Fin 5 → Point) : AmbientParameters :=
  let a := x (f 3) - x (f 0)
  let b := y (f 3) - y (f 0)
  (2 * u (f 1), a * (y (f 4) - y (f 0)) - b * (x (f 4) - x (f 0)),
   ⟨a, b⟩, 2 * (x (f 1) - x (f 0)), 2 * (y (f 1) - y (f 0)),
   x (f 0), y (f 0), v (f 0))

theorem main :
    IsOpen slab ∧ slab.Nonempty ∧
    (∃ L : Point ≃ₗ[ℝ] Point, ∀ p,
      metric (L p) (L p) = u p ^ 2 - v p ^ 2 - x p ^ 2 - y p ^ 2) ∧
    ContDiff ℝ ∞ (fun kp : AmbientParameters × Point => action kp.1 kp.2) ∧
    ContDiff ℝ ∞ recover ∧
    (∃ H : Parameters ≃ₜ GlobalIsometry,
      (∀ k p, ((H k).1 p : Point) = action (coordinates k) p) ∧
      (∀ f, coordinates (H.symm f) = recover (fun i => (f.1 (probe i) : Point))) ∧
      (∀ k p q, metric (action (coordinates k) p - action (coordinates k) 0)
        (action (coordinates k) q - action (coordinates k) 0) = metric p q)) ∧
    (∀ p q : Event, (∃ f : GlobalIsometry, f.1 p = q) ↔
      u q = u p ∨ u q = -u p) ∧
    (∀ r : Point, (u r = 0 ∧ ∀ q : Point, u q = 0 → metric r q = 0) ↔
      u r = 0 ∧ x r = 0 ∧ y r = 0) := by
  sorry

end OMA.S_mo_343485
