import Mathlib

/-!
# Nonround smooth metrics on the two-sphere with open caps of Blaschke points

Source: https://mathoverflow.net/questions/347232 (Ben McKay)
Credit: @asieke

There is no finite threshold. We give a counterexample even with an open
set of Blaschke points. Use the classical Darboux family of Zoll surfaces
of revolution, with polar angle θ, height z = cos θ and longitude φ,

  g = A(z)² dθ² + sin² θ dφ²,   A = 1 + h.

See e.g. https://www.numdam.org/item/10.1051/cocv/2017073.pdf for the
family. Make the odd perturbation vanish on whole polar caps. This gives
the ordinary smooth sphere near the coordinate singularities. The
Gaussian curvature below is −(d² sin θ / dr²) / sin θ, dr = A dθ.
Two different values rule out both constant curvature models at any scale.

We use the unit tangent bundle coordinates (p,v) of the round sphere
for the metric g by keeping the components in the orthonormal meridian
and parallel frame. Thus vθ = A dθ/dt, vφ = sin θ dφ/dt in that frame.
Here t is arclength. All unit initial data are included. In auxiliary
time u given by dt/du = A, the geodesic equations take the form in
'Equations'. Indeed J = sin θ vφ is the conserved angular momentum,
dz/du = v_z and dv_z/du = −z by the meridian geodesic equation
dvθ/du = cot θ vφ². Relative to round motion the longitude derivative
has the extra term J h(z)/(1−z²), rotating position and frame together.
It vanishes identically near both poles. Hence the explicit flow below
is defined on the entire unit tangent bundle, without a longitude chart.

The unconditional counterexample uses the Wiedersehen criterion. All
unit geodesics from p first reach −p simultaneously at time π. We also
derive the diameter and unique-minimizer formulation in the question
for the Riemannian distance, using just its standard compact-manifold
properties listed in 'Comparison' (Hopf–Rinow, length comparison and
the no-corner condition for minimizing broken geodesics). The latter
says that if a concatenation minimizes then its two unit tangents at
the join agree. Neither minimality up to π nor uniqueness is presumed.
-/

namespace OMA.S_mo_347232

open Real Set Filter
open scoped ContDiff Topology ComplexConjugate

abbrev Pt := ℂ × ℝ
abbrev State := Pt × Pt

def Sphere (p : Pt) := ‖p.1‖^2 + p.2^2 = 1

def Frame (x : State) :=
  Sphere x.1 ∧ Sphere x.2 ∧ (conj x.1.1 * x.2.1).re + x.1.2*x.2.2 = 0

def Profile (h : ℝ → ℝ) :=
  ContDiff ℝ ∞ h ∧ (∀ z, h (-z) = -h z) ∧ (∀ z, 1/2 ≤ |z| → h z = 0) ∧
    ∀ z, 0 < 1 + h z

noncomputable def curvature (h : ℝ → ℝ) (z : ℝ) :=
  (1 + h z - z * deriv h z) / (1 + h z)^3

noncomputable def J (x : State) := (conj x.1.1 * x.2.1).im

noncomputable def roll (x : State) (u : ℝ) : State :=
  (cos u • x.1 + sin u • x.2, -(sin u) • x.1 + cos u • x.2)

noncomputable def rot (a : ℝ) (p : Pt) : Pt :=
  (Complex.exp (a * Complex.I) * p.1, p.2)

noncomputable def spin (a : ℝ) (x : State) : State := (rot a x.1, rot a x.2)

noncomputable def twist (h : ℝ → ℝ) (z : ℝ) := h z / (1 - z^2)

noncomputable def clock (h : ℝ → ℝ) (x : State) (u : ℝ) :=
  ∫ s in (0:ℝ)..u, 1 + h (roll x s).1.2

noncomputable def turn (h : ℝ → ℝ) (x : State) (u : ℝ) :=
  J x * ∫ s in (0:ℝ)..u, twist h (roll x s).1.2

noncomputable def flow (h : ℝ → ℝ) (x : State) (u : ℝ) :=
  spin (turn h x u) (roll x u)

noncomputable def pos (h : ℝ → ℝ) (x : State) (u : ℝ) := (flow h x u).1

noncomputable def axial (a : ℝ) (p : Pt) : Pt :=
  (a * Complex.I * p.1, 0)

def Equations (h : ℝ → ℝ) :=
  ∀ x : State, Frame x → flow h x 0 = x ∧ clock h x 0 = 0 ∧
    StrictMono (clock h x) ∧ ∀ u : ℝ,
      let y := flow h x u
      let a := J y * twist h y.1.2
      Frame y ∧ HasDerivAt (clock h x) (1 + h y.1.2) u ∧
        HasDerivAt (flow h x) (y.2 + axial a y.1, -y.1 + axial a y.2) u

def Wiedersehen (h : ℝ → ℝ) (p : Pt) :=
  ∀ x : State, Frame x → x.1 = p →
    clock h x π = π ∧ pos h x π = -p ∧
      ∀ u, 0 ≤ u → clock h x u < π → pos h x u ≠ -p

def Comparison (h : ℝ → ℝ) (d : Pt → Pt → ℝ) :=
  (∀ p q, Sphere p → Sphere q → d p q = d q p) ∧
  (∀ p q r, Sphere p → Sphere q → Sphere r → d p r ≤ d p q + d q r) ∧
  (∀ p q, Sphere p → Sphere q → ∃ x : State, Frame x ∧ x.1 = p ∧
    ∃ u, 0 ≤ u ∧ pos h x u = q ∧ d p q = clock h x u) ∧
  (∀ x : State, Frame x → ∀ a b, a ≤ b →
    d (pos h x a) (pos h x b) ≤ clock h x b - clock h x a) ∧
  ∀ x y : State, Frame x → Frame y → ∀ a b c e, a < b → c < e →
    pos h x b = pos h y c →
    d (pos h x a) (pos h y e) = (clock h x b - clock h x a) +
      (clock h y e - clock h y c) →
    (flow h x b).2 = (flow h y c).2

def Blaschke (h : ℝ → ℝ) (d : Pt → Pt → ℝ) (p : Pt) :=
  d p (-p) = π ∧ (∀ q r, Sphere q → Sphere r → d q r ≤ π) ∧
  ∀ x : State, Frame x → x.1 = p → ∀ a b, 0 ≤ a → a ≤ b → clock h x b < π →
    d (pos h x a) (pos h x b) = clock h x b - clock h x a ∧
    ∀ y : State, Frame y → y.1 = pos h x a → ∀ u, 0 ≤ u →
      pos h y u = pos h x b → clock h y u = clock h x b - clock h x a →
      u = b - a ∧ ∀ s ∈ Icc 0 u, pos h y s = pos h x (a+s)

theorem main :
    ∃ h : ℝ → ℝ, Profile h ∧ curvature h 0 ≠ curvature h (1/8) ∧ Equations h ∧
      (∀ p : Pt, Sphere p → 1/2 < |p.2| →
        Wiedersehen h p ∧ ∀ d, Comparison h d → Blaschke h d p) ∧
      ∀ n : ℕ, ∃ f : Fin n → Pt, Function.Injective f ∧
        ∀ i, Sphere (f i) ∧ Wiedersehen h (f i) ∧ ∀ d, Comparison h d → Blaschke h d (f i) := by
  sorry

end OMA.S_mo_347232
