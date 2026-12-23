import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Intersections of geodesics in an almost flat plane

Source: C M, https://mathoverflow.net/questions/439242 (CC BY-SA).
Formalization: accorneroluca, with Codex (gpt-6).

Use the standard global coordinates on the smooth plane. The coefficient
formulas for the Levi-Civita connection and Gaussian curvature are adapted
from accorneroluca's formalization of MathOverflow 479897. Completeness
means that every initial position and velocity give a geodesic on all of ℝ
(Hopf–Rinow). The distance in the second assertion is the Riemannian
distance in the plane.
`IsPreconnected` expresses connectedness including the empty core.

The source compares tangent directions by parallel transport in the flat
complement. We quantify over the connecting path and its transported vector:
this compares unoriented tangent lines wherever transport between them is
defined, without requiring the whole complement to be connected.
-/

namespace OMA.S_mo_439242

open Set MeasureTheory
open scoped BigOperators Interval ContDiff

abbrev Point := ℝ × ℝ
abbrev Index := Fin 2

structure PlaneMetric where
  g : Index → Index → Point → ℝ
  smooth : ∀ i j, ContDiff ℝ ∞ (g i j)
  symmetric : ∀ i j p, g i j p = g j i p
  positive : ∀ p, 0 < g 0 0 p ∧ 0 < g 0 0 p * g 1 1 p - (g 0 1 p) ^ 2

noncomputable section

def det (m : PlaneMetric) (p : Point) : ℝ :=
  m.g 0 0 p * m.g 1 1 p - (m.g 0 1 p) ^ 2

def inverseEntry (m : PlaneMetric) (i j : Index) (p : Point) : ℝ :=
  (if i = j then (if i = 0 then m.g 1 1 p else m.g 0 0 p)
   else -(m.g 0 1 p)) / det m p

def coordinateDeriv (i : Index) (f : Point → ℝ) (p : Point) : ℝ :=
  if i = 0 then deriv (fun x => f (x, p.2)) p.1
  else deriv (fun y => f (p.1, y)) p.2

/-- `christoffel m k i j` is the coefficient Γᵏᵢⱼ of the metric connection. -/
def christoffel (m : PlaneMetric) (k i j : Index) (p : Point) : ℝ :=
  (∑ l : Index, inverseEntry m k l p *
    (coordinateDeriv i (m.g j l) p + coordinateDeriv j (m.g i l) p -
      coordinateDeriv l (m.g i j) p)) / 2

/-- The sectional curvature `⟨R(∂₀,∂₁)∂₁,∂₀⟩ / det g`. -/
def gaussCurvature (m : PlaneMetric) (p : Point) : ℝ :=
  (∑ k : Index, m.g 0 k p *
    (coordinateDeriv 0 (christoffel m k 1 1) p -
     coordinateDeriv 1 (christoffel m k 0 1) p +
     ∑ l : Index, (christoffel m l 1 1 p * christoffel m k 0 l p -
       christoffel m l 0 1 p * christoffel m k 1 l p))) / det m p

def coord (p : Point) (i : Index) : ℝ := if i = 0 then p.1 else p.2

def velocity (c : ℝ → Point) (t : ℝ) : Point :=
  (deriv (fun s => (c s).1) t, deriv (fun s => (c s).2) t)

/-- The components of the covariant derivative of a vector field along c. -/
def covariantDeriv (m : PlaneMetric) (c field : ℝ → Point) (t : ℝ) (k : Index) : ℝ :=
  coord (velocity field t) k +
    ∑ i : Index, ∑ j : Index,
      christoffel m k i j (c t) * coord (velocity c t) i * coord (field t) j

def geodesic (m : PlaneMetric) (c : ℝ → Point) : Prop :=
  ContDiff ℝ ∞ c ∧ ∀ t k, covariantDeriv m c (velocity c) t k = 0

def completeMetric (m : PlaneMetric) : Prop :=
  ∀ p v : Point, ∃ c : ℝ → Point, geodesic m c ∧ c 0 = p ∧ velocity c 0 = v

def speed (m : PlaneMetric) (c : ℝ → Point) (t : ℝ) : ℝ :=
  Real.sqrt (∑ i : Index, ∑ j : Index,
    m.g i j (c t) * coord (velocity c t) i * coord (velocity c t) j)

/-- Path distance over the entire plane. C¹ competitors suffice since
piecewise smooth paths can be reparametrized to stop at their joins. -/
def planeDist (m : PlaneMetric) (p q : Point) : ℝ :=
  sInf {len : ℝ | ∃ c : ℝ → Point, ContDiff ℝ 1 c ∧ c 0 = p ∧ c 1 = q ∧
    len = ∫ t in (0 : ℝ)..1, speed m c t}

def exteriorGeodesic (m : PlaneMetric) (K : Set Point) (c : ℝ → Point) : Prop :=
  geodesic m c ∧ velocity c 0 ≠ 0 ∧ ∀ t, c t ∉ K

/-- Move a tangent vector from the start to the end of a path avoiding K. -/
def transports (m : PlaneMetric) (K : Set Point) (p v q w : Point) : Prop :=
  ∃ c field : ℝ → Point, ContDiff ℝ 1 c ∧ ContDiff ℝ 1 field ∧
    c 0 = p ∧ c 1 = q ∧ field 0 = v ∧ field 1 = w ∧
    (∀ t ∈ Icc (0 : ℝ) 1, c t ∉ K) ∧
    ∀ t ∈ Icc (0 : ℝ) 1, ∀ k, covariantDeriv m c field t k = 0

/-- The two nonzero vectors span the same unoriented line. -/
def sameTangentLine (v w : Point) : Prop := v.1 * w.2 = v.2 * w.1

theorem main : ∀ (m : PlaneMetric) (K : Set Point), completeMetric m →
    IsCompact K → IsPreconnected K → (∀ p ∉ K, gaussCurvature m p = 0) →
    (∫ p in K, gaussCurvature m p * Real.sqrt (det m p)) = 0 →
    ∀ (c d : ℝ → Point), exteriorGeodesic m K c → exteriorGeodesic m K d →
    ∀ w, transports m K (c 0) (velocity c 0) (d 0) w →
      (¬ sameTangentLine w (velocity d 0) → ∃ s t, c s = d t) ∧
      (sameTangentLine w (velocity d 0) →
        ∃ B : ℝ, ∀ s, ∃ t, planeDist m (c s) (d t) ≤ B) := by
  sorry

end

end OMA.S_mo_439242
