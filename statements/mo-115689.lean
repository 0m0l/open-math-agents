import Mathlib

/-!
# Different complexifications of a real analytic Riemannian manifold

Source: https://mathoverflow.net/questions/115689/different-complexifications-of-a-real-analytic-riemannian-manifold

The question asks whether some compact real analytic Riemannian manifold has a Kähler structure
on a neighborhood of the cotangent zero section in which that section is Lagrangian and
isometrically embedded, and which is not biholomorphic to the adapted complex structure.

We use the compact flat circle M = ℝ / (2πℤ) with metric dx². The whole cotangent bundle
U = M × ℝ is an open neighborhood of its zero section. Here x is the local lift of the circle
coordinate, p is the cotangent coordinate, and ω = dx ∧ dp is the canonical symplectic form.
For an increasing smooth fiber coordinate s = h(p) with positive derivative a = h'(p), the
complex coordinate on the covering strip is x + i s. Changes between local lifts of x are
translations by 2πk. The single global plane coordinate is exp(i(x + i s)). Its image is open
and it is injective on U. The inverse is smooth locally by the inverse function theorem.
In the original real coordinates the complex rotation is J(u,v) = (-a v, u/a), and the metric
g = ω(·, J·) is dx²/a + a dp². The form ω is closed in real dimension two. Thus positivity
and compatibility in these coordinates give a Kähler structure with the canonical form.
The zero section is one-dimensional, so the vanishing of the form on it gives the
Lagrangian condition. Its induced metric is dx² when a(0) = 1.

For the flat metric the geodesics are x(t) = c + v t. After identifying tangent and cotangent
coordinates using dx², the adapted condition is holomorphicity of
t + i u ↦ ([c + v t], v u) in the displayed complex coordinates. The reference fiber
coordinate h(p) = p meets this condition on all of U. We ask for a second structure
with no biholomorphism between the two structures on the same U.
-/

namespace OMA.S_mo_115689
open scoped ContDiff

abbrev Base := Real.Angle
abbrev Tube := Base × ℝ
abbrev Vector := ℝ × ℝ

def zeroSection (x : Base) : Tube := (x, 0)

structure FiberCoordinate where
  coord : ℝ → ℝ
  smooth : ContDiff ℝ ∞ coord
  injective : Function.Injective coord
  openRange : IsOpen (Set.range coord)
  deriv_pos : ∀ p, 0 < deriv coord p

/-- The complex coordinate on the cylinder obtained from the lifted coordinate x + i h(p). -/
noncomputable def planeChart (h : FiberCoordinate) (q : Tube) : ℂ :=
  (Real.exp (-h.coord q.2) : ℂ) * (q.1.toCircle : ℂ)

noncomputable def rotation (h : FiberCoordinate) (p : ℝ) (u : Vector) : Vector :=
  (-(deriv h.coord p * u.2), u.1 / deriv h.coord p)

def symplecticForm (u v : Vector) : ℝ :=
  u.1 * v.2 - u.2 * v.1

noncomputable def metric (h : FiberCoordinate) (p : ℝ) (u v : Vector) : ℝ :=
  u.1 * v.1 / deriv h.coord p + deriv h.coord p * u.2 * v.2

def KahlerCylinder (h : FiberCoordinate) : Prop :=
  Function.Injective (planeChart h) ∧ IsOpen (Set.range (planeChart h)) ∧
  (∀ p u, rotation h p (rotation h p u) = -u) ∧
  (∀ p u v, symplecticForm u (rotation h p v) = metric h p u v) ∧
  (∀ p u, u ≠ 0 → 0 < metric h p u u) ∧
  (∀ x y : ℝ, symplecticForm (x, 0) (y, 0) = 0 ∧
    metric h 0 (x, 0) (y, 0) = x * y)

noncomputable def standard : FiberCoordinate where
  coord := id
  smooth := contDiff_id
  injective := Function.injective_id
  openRange := by rw [Set.range_id]; exact isOpen_univ
  deriv_pos p := by simp

/-- Each complexified affine geodesic of the flat circle is holomorphic. -/
def IsAdapted (h : FiberCoordinate) : Prop :=
  ∀ c v : ℝ, Differentiable ℂ fun z : ℂ =>
    planeChart h (↑(c + v * z.re), v * z.im)

def Biholomorphic (s t : Set ℂ) : Prop :=
  ∃ f g : ℂ → ℂ, Set.MapsTo f s t ∧ Set.MapsTo g t s ∧
    Set.LeftInvOn g f s ∧ Set.RightInvOn g f t ∧
    DifferentiableOn ℂ f s ∧ DifferentiableOn ℂ g t

theorem main :
    Topology.IsEmbedding zeroSection ∧ IsCompact (Set.range zeroSection) ∧
    KahlerCylinder standard ∧ IsAdapted standard ∧
    ∃ h : FiberCoordinate, KahlerCylinder h ∧
      ¬ Biholomorphic (Set.range (planeChart standard)) (Set.range (planeChart h)) := by
  sorry

end OMA.S_mo_115689
