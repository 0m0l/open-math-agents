import Mathlib

/-!
# Better regularity than C^{1,alpha} for p-harmonic maps into certain targets

Source: https://mathoverflow.net/questions/469342
Credit: @Cameron-Lyons

A negative answer for weak maps to round spheres of every positive dimension,
including a homotopy-class minimum for the circle. Use p = 7 > 2 and a closed
source. The following is a coordinate formulation of a counterexample.

Take two copies of the flat coordinate torus [-π,π]² with opposite sides
identified. Slit each along [-1,1] × {0} and cross-glue the banks. Add the
two ramification points. In ordinary coordinates (u,v) use the metric
w⁻² du² + w⁻¹² dv², w = a(u-1,v) a(u+1,v). At either branch use flat
coordinates (X,Y) below, where (u-center,v) = (U,V). The ellipses are
traced twice, giving precisely the cross-gluing. The direction slope map
for (X,Y) is bijective and the Jacobian is nonzero for r > 0.
The two differential identities make this metric exactly Euclidean in
these charts. Thus this describes a smooth compact surface without boundary.

The map is u modulo 2π, or (cos u,sin u,0,...) into any round sphere.
The phase in the flat chart is C¹ on the entire plane. Its differential
is computed in Cartesian coordinates. The phase fails to be C² there,
even on its positive X axis. Since the circle is embedded, the same
failure holds for the sphere map.
For the sphere equation the volume density w⁻⁷ cancels the factor
|dF|⁵ g^{uu} = w⁷, and likewise |dF|⁷. Thus the displayed scalar test
identities on almost every horizontal loop give the full weak sphere
equation by integration in v (zero components are automatic).

On every regular horizontal loop a competitor homotopic to the circle map
has length at least 2π. The final inequality is for *all* such speed data,
s = horizontal speed, t = vertical speed. Its integrand is exactly the
seventh power of the differential times volume. The original map has
s = 1, t = 0. Integrating in v on the two copies proves minimality.
-/

namespace OMA.S_mo_469342

open Filter Set Function MeasureTheory Real
open scoped Topology Real ContDiff

noncomputable section

def X (r b : ℝ) := r^2 * cos b * (1 + 2 * cos b ^ 2)
def Y (r b : ℝ) := -r^2 * sin b * (1 + 2 * sin b ^ 2)
def U (r b : ℝ) := 2 * r^3 * (cos b ^ 2 - sin b ^ 2)
def V (r b : ℝ) := -r^8 * cos b * sin b

def slopeMap (s : ℝ) := -s * (1 + 3*s^2) / (3+s^2)

def dr (f : ℝ → ℝ → ℝ) (r b : ℝ) := deriv (fun t => f t b) r
def db (f : ℝ → ℝ → ℝ) (r b : ℝ) := deriv (f r) b

def transition (r b : ℝ) : Prop :=
  dr X r b * db Y r b - db X r b * dr Y r b < 0 ∧
  (∀ d ∈ ({dr, db} : Set ((ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ)),
    d U r b = r * (cos b * d X r b + sin b * d Y r b) ∧
    d V r b = r^6 * (-sin b * d X r b + cos b * d Y r b)) ∧
  r^4 ≤ X r b ^ 2 + Y r b ^ 2 ∧ |U r b| ≤ 2*r^3 ∧
  (r*cos b)^2 + (r*sin b)^2 = r^2

def patch (a : ℝ × ℝ → ℝ) : Prop :=
  (∀ q ≠ (0,0), ContDiffAt ℝ ∞ a q ∧ 0 < a q) ∧
  (∀ q, 1 ≤ |q.1| ∨ 1 ≤ |q.2| → a q = 1) ∧
  ∀ r ∈ Ioo (0 : ℝ) (1/4), ∀ b, a (U r b, V r b) = r

def weakLoop (f : ℝ → ℝ) : Prop :=
  ∀ h : ℝ → ℝ, ContDiff ℝ 1 h → h (-π) = h π →
    (∫ u in -π..π, deriv f u * deriv h u) = ∫ u in -π..π, f u * h u

def density (w s t : ℝ) := (√(s^2 + w^10 * t^2))^7

def minimizing : Prop :=
  ∀ w s t : ℝ → ℝ, IntervalIntegrable s volume (-π) π →
    IntervalIntegrable (fun u => density (w u) (s u) (t u)) volume (-π) π →
    2*π ≤ (∫ u in -π..π, s u) →
    (∫ u in -π..π, density (w u) 1 0) ≤ ∫ u in -π..π, density (w u) (s u) (t u)

def torusMetric (w : ℝ × ℝ → ℝ) : Prop :=
  (∀ p, p ≠ (1,0) → p ≠ (-1,0) → ContDiffAt ℝ ∞ w p ∧ 0 < w p) ∧
  (∀ p, 2 ≤ |p.1| ∨ 1 ≤ |p.2| → w p = 1) ∧
  ∀ r ∈ Ioo (0 : ℝ) (1/4), ∀ b, w (1+U r b,V r b) = r ∧ w (-1+U r b,V r b) = r

def atlasConditions : Prop :=
  (∀ x y : ℝ, (x,y) ≠ (0,0) → ∃ r > 0, ∃ b, X r b = x ∧ Y r b = y) ∧
  (∀ u v : ℝ, (u,v) ≠ (0,0) → ∃ r > 0, ∃ b, U r b = u ∧ V r b = v) ∧
  (∀ r > 0, ∀ t > 0, ∀ b a, X r b = X t a → Y r b = Y t a →
    r = t ∧ cos b = cos a ∧ sin b = sin a) ∧
  (∀ r > 0, ∀ t > 0, ∀ b a, U r b = U t a → V r b = V t a →
    r = t ∧ cos (2*b) = cos (2*a) ∧ sin (2*b) = sin (2*a)) ∧
  (∀ r > 0, ∀ b, transition r b) ∧
  ∀ r b m n : ℝ, (r*(cos b*m+sin b*n))^2 + r^2*(-sin b*m+cos b*n)^2 = r^2*(m^2+n^2)

def localPhase (f : ℝ × ℝ → ℝ) : Prop :=
  f 0 = 0 ∧ ContDiff ℝ 1 f ∧ ¬ ContDiffAt ℝ 2 f 0 ∧
  ∀ r > 0, ∀ b, f (X r b,Y r b) = U r b ∧
    ∀ q, fderiv ℝ f (X r b,Y r b) q = r*(cos b*q.1+sin b*q.2)

theorem main :
    (∃ a, patch a ∧ torusMetric (fun p => a (p.1-1,p.2)*a (p.1+1,p.2))) ∧
    Bijective slopeMap ∧ atlasConditions ∧ (∃ f, localPhase f) ∧
    (¬ ∃ f : ℝ → ℝ, ContDiffAt ℝ 2 f 0 ∧ ∀ᶠ r in 𝓝[>] (0 : ℝ), f (X r 0) = U r 0) ∧
    weakLoop cos ∧ weakLoop sin ∧ minimizing := by
  sorry

end

end OMA.S_mo_469342
