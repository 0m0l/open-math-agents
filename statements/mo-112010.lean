import Mathlib

/-! # Integrating a Bessel bridge
Source: https://mathoverflow.net/questions/112010
Credit: @seionwon

A BES(3) bridge is the radius of a three-dimensional Gaussian bridge with
the terminal direction sampled conditionally on its radius. At endpoints
x,y the polar cosine has density proportional to exp(x y s) on [-1,1].
We sample it by the inverse CDF. For a unit Brownian bridge the midpoint
is N(0,1/4) and its independent residual is obtained by subtracting the
tent times the midpoint. The construction splits off the first coordinate
midpoint. The third midpoint is resampled independently in the same way.
-/
open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology Interval unitInterval
noncomputable section
namespace OMA.S_mo_112010

abbrev Paths := C(ℝ≥0,ℝ)
instance pathMeasurable : MeasurableSpace Paths := borel Paths
instance : BorelSpace Paths := ⟨rfl⟩
abbrev Data := unitInterval × ((Fin 3 → Paths) × ℝ)
def wiener (W : Measure Paths) := IsBrownianReal (fun t (w : Paths) => w t) W

def normal : Measure ℝ := gaussianReal 0 (1/4)
def environment (W : Measure Paths) : Measure Data :=
  (volume : Measure unitInterval).prod ((Measure.pi fun _ : Fin 3 => W).prod normal)

def cosine (x y : ℝ) (u : unitInterval) :=
  if x*y=0 then 2*(u:ℝ)-1 else -1+Real.log (1+(u:ℝ)*(Real.exp (2*x*y)-1))/(x*y)

def brownBridge (w : Paths) (t : ℝ) := w t.toNNReal-(1-t)*w 0-t*w 1
def tent (t : ℝ) := 1-|2*t-1|
def residual (w : Paths) (t : ℝ) := brownBridge w t-tent t*brownBridge w (1/2)
/-- Changing a normal midpoint at the singleton zero preserves its law. -/
def nonzeroMid (v : ℝ) := if v=0 then 1 else v

def horizontal (x y : ℝ) (D : Data) (t : ℝ) :=
  (1-t)*x+t*y*cosine x y D.1+residual (D.2.1 0) t

def transverse (x y : ℝ) (D : Data) (t : ℝ) :=
  let p := t*y*Real.sqrt (1-(cosine x y D.1)^2)+brownBridge (D.2.1 1) t
  let q := residual (D.2.1 2) t+tent t*nonzeroMid D.2.2
  Real.sqrt (p^2+q^2)

/-- The complex norm is the three-dimensional radius, with the two
transverse coordinates combined by their Euclidean norm. -/
def point (x y : ℝ) (D : Data) (z t : ℝ) : ℂ :=
  ⟨horizontal x y D t + tent t*z, transverse x y D t⟩
def area (x y : ℝ) (D : Data) (z : ℝ) := ∫ t in (0:ℝ)..1, ‖point x y D z t‖
def areaLaw (x y : ℝ) (W : Measure Paths) : Measure ℝ :=
  ((environment W).prod normal).map (fun p => area x y p.1 p.2)

open Classical in
/-- For fixed environment the convex sublevel is the interval between
its two extremal roots. Its Gaussian mass uses only two normal CDF values. -/
def sectionCDF (f : ℝ→ℝ) (a : ℝ) : ℝ≥0∞ :=
  let C := {z | f z ≤ a}
  if C.Nonempty then normal (Icc (sInf C) (sSup C)) else 0

def radius (n : ℕ) : ℝ := 1/(n+1:ℝ)

def density (x y : ℝ) (W : Measure Paths) (a : ℝ) : ℝ≥0∞ :=
  limsup (fun n : ℕ =>
    (∫⁻ D, sectionCDF (area x y D) (a+radius n) - sectionCDF (area x y D) (a-radius n) ∂environment W) /
      ENNReal.ofReal (2*radius n)) atTop

/-- A density for the integral of a unit-time BES(3) bridge at arbitrary nonnegative endpoints, including the excursion. -/
theorem main : ∀ (x y : ℝ) (W : Measure Paths), 0≤x → 0≤y → wiener W →
    volume.withDensity (density x y W) = areaLaw x y W ∧ IsProbabilityMeasure (areaLaw x y W) := by
  sorry

end OMA.S_mo_112010
