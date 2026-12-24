import Mathlib

/-!
# An algebraic log canonical cusp which is not Q-factorial

Source: https://mathoverflow.net/questions/395047 (Flyingpanda)
Credit: @Cameron-Lyons (Codex)

We exhibit a hypersurface xyz + x^4 + y^4 + z^4 + d x^2 y^2 = 0 in
affine three-space over C, its ordinary point blowup and a line on it.
We use the following explicit resolution criteria to state the existence
problem. All local equations, including those for Cartier divisors, are
in coordinates. No exceptional orders of a possible local equation are
specified in advance.

* An isolated surface hypersurface singularity is normal by Serre's
  criterion, and Gorenstein. One can always take the component containing
  the origin. The ambient blowup is proper and is an isomorphism off
  the origin. Its three standard charts are used cyclically below.
  Dividing out the exceptional factor t^3 gives the strict equation.
  The exceptional fiber is the triangle XYZ=0 in the plane of directions.
  In the charts these are the two axes uv=0. At each corner the coefficient
  of t is a unit, so u,v are regular parameters. Elsewhere on the fiber
  t and the coordinate along the line are parameters.
* Each line meets the other two transversely and the total exceptional
  divisor restricts to O(-1) on it by the tautological bundle formula.
  Thus meet records the intersection pairing. We test negative definiteness
  and absence of exceptional (-1)-curves. The discrepancy is the exponent
  of the ambient Jacobian minus the multiplicity of the equation, by
  adjunction. It is -1. Equivalently K+E pairs to zero with all three
  lines. This is a log resolution, so this is the log canonical test.
  The least nonzero effective anti-nef cycle has arithmetic genus one by
  adjunction, the fundamental cycle criterion for an elliptic singularity.
* For a non-Q-Cartier divisor use the line (t,2t,0). If m times that line
  is Cartier at the origin its local equation is regular by normality and
  effectivity. Clear a denominator nonzero at the origin to obtain a
  polynomial p. On the resolution the divisor of p near the fiber is
  m times the strict transform plus some effective exceptional cycle.
  At the marked point u=2,v=t=0 the equation u-2 cuts out the strict
  transform with multiplicity one, by the displayed factorization of
  the strict equation on u=2. Thus all local factorizations below hold
  up to units. A unit is a quotient N/D of polynomials both nonzero at
  the point. The cleared identities hold on the entire irreducible
  chart (or one can clear an additional factor nonzero at the point).
  Conversely the identities specify this Cartier divisor near the fiber.
  Properness then gives the local equation of m times the line downstairs.
  We prove the impossibility for every positive m.
-/

namespace OMA.S_mo_395047
noncomputable section
open Polynomial Filter Topology
open scoped Classical

abbrev Poly := MvPolynomial (Fin 3) ℂ
abbrev Form := ℂ → ℂ → ℂ → ℂ

def val (p : Poly) (x y z : ℂ) : ℂ := MvPolynomial.eval ![x,y,z] p

def rotate (f : Form) : Form := fun x y z => f z x y

def equation (G : Form) (x y z : ℂ) : ℂ := x*y*z + G x y z

/-- On the chart (x,y,z) = (t,tu,tv) of the ordinary blowup. -/
def strict (G : Form) (u v t : ℂ) : ℂ := u*v + t * G 1 u v

/-- Numerator and denominator of a local unit. -/
structure Fraction where
  N : Poly
  D : Poly

def Fraction.unitAt (U : Fraction) (s : ℂ) : Prop :=
  val U.N s 0 0 ≠ 0 ∧ val U.D s 0 0 ≠ 0

/-- At a vertex the two exceptional branches have equations u,v. -/
def node (G f : Form) (a b : ℕ) (U : Fraction) : Prop :=
  U.unitAt 0 ∧ ∀ u v t, strict G u v t = 0 →
    f t (t*u) (t*v) * val U.D u v t = u^a * v^b * val U.N u v t

/-- At an interior point [1:s:0], the branch has equation t.
On the marked chart the strict transform of the line with direction
[1:2:0] has equation u-2 near that point. On other charts use m=0. -/
def edgeAt (G f : Form) (b m : ℕ) (U : Fraction) : Prop :=
  ∀ u v t, strict G u v t = 0 →
    f t (t*u) (t*v) * val U.D u v t = t^b * (u-2)^m * val U.N u v t

def edge (G f : Form) (b m : ℕ) : Prop :=
  ∀ s : ℂ, s ≠ 0 → ∃ U, Fraction.unitAt U s ∧ edgeAt G f b m U

/-- Local equations on the resolution of the pullback of m times the line.
The effective exceptional part has unrestricted multiplicities c,a,b along
the coordinate lines X=0, Y=0, Z=0 of the projectivized tangent cone. -/
def cartierMultiple (G : Form) (m : ℕ) : Prop :=
  ∃ (p : Poly) (a b c : ℕ) (U V W : Fraction),
    let f := val p
    node G f a b U ∧ edge G f b m ∧
    node (rotate G) (rotate f) b c V ∧ edge (rotate G) (rotate f) c 0 ∧
    node (rotate (rotate G)) (rotate (rotate f)) c a W ∧
    edge (rotate (rotate G)) (rotate (rotate f)) a 0

/-- The singular locus of a hypersurface, with coordinates in the displayed order. -/
def singular (H : Form) (x y z : ℂ) : Prop :=
  H x y z = 0 ∧ deriv (fun t => H t y z) x = 0 ∧
  deriv (fun t => H x t z) y = 0 ∧ deriv (fun t => H x y t) z = 0

def quartic (d : ℂ) : Form := fun x y z => x^4 + y^4 + z^4 + d*x^2*y^2

/-- Check the total transform and its Jacobian factor, smoothness along
the exceptional locus and the transverse coordinate axes there.
Their exponents in the residue form are 2-3 = -1. -/
def triangleChart (G : Form) : Prop :=
  (∀ u v t, equation G t (t*u) (t*v) = t^3 * strict G u v t) ∧
  (∀ u v t : ℂ, (!![1,0,0; u,t,0; v,0,t] : Matrix (Fin 3) (Fin 3) ℂ).det = t^2) ∧
  (∀ u v, strict G u v 0 = 0 ↔ u = 0 ∨ v = 0) ∧
  G 1 0 0 ≠ 0 ∧ (∀ u v, ¬ singular (strict G) u v 0)

/-- Intersection with a component. The total exceptional divisor cuts
O(-1) on each line and each of the other two lines cuts one point. -/
abbrev Cycle := Fin 3 → ℤ
def meet (D : Cycle) (i : Fin 3) : ℤ := (∑ j, D j) - 4 * D i
def basisLine (i : Fin 3) : Cycle := Pi.single i 1
def reduced : Cycle := fun _ => 1
def canonical (i : Fin 3) : ℤ := -2 - meet (basisLine i) i

/-- Minimality, negative definiteness, discrepancies -1 by adjunction,
and the fundamental cycle test for an elliptic singularity. The last
inequality says every positive cycle has arithmetic genus at most one. -/
def ellipticTriangle : Prop :=
  (∀ i, meet (basisLine i) i ≤ -2 ∧ meet reduced i < 0 ∧
    canonical i + meet reduced i = 0) ∧
  (∀ D : Cycle, D ≠ 0 → (∑ i, D i * meet D i) < 0) ∧
  (∀ D : Cycle, D ≠ 0 → 0 ≤ D → (∀ i, meet D i ≤ 0) → reduced ≤ D) ∧
  (∑ i, reduced i * (canonical i + meet reduced i)) = 0 ∧
  ∀ D : Cycle, 0 ≤ D → (∑ i, D i * (canonical i + meet D i)) ≤ 0

/-- A hypersurface and a line through its singular point, checked
on the ordinary blowup. On u=2 in the first chart the strict equation
is v times a unit at the marked point. -/
def exampleAtOrigin (d : ℂ) : Prop :=
  let G := quartic d
  (∀ x y z, singular (equation G) x y z ↔ x = 0 ∧ y = 0 ∧ z = 0) ∧
  triangleChart G ∧ triangleChart (rotate G) ∧ triangleChart (rotate (rotate G)) ∧
  ellipticTriangle ∧
  (∀ t, equation G t (t*2) 0 = 0) ∧
  (∀ v t, strict G 2 v t = v * (2+t*v^3)) ∧
  ∀ m : ℕ, 0 < m → ¬cartierMultiple G m

theorem main :
    ∃ d : ℂ, exampleAtOrigin d := by
  sorry

end
end OMA.S_mo_395047
