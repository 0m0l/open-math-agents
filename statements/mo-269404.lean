import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Can local surface geometry determine equilibrium charge density?

Source: https://mathoverflow.net/questions/269404
Credit: @samuelkahessay

We answer the question about pointwise geometry, including proportionality
to the norm of the second fundamental form. Even allowing a normalizing
constant depending on the entire surface and charge, any rule depending
otherwise only on the local surface up to rigid motion must assign a
constant density to the interior of a flat disk. We give an obstruction
on a single surface, strengthening the nonlocality observation in the
comments. This leaves global descriptions by potential theory intact.

Take an isolated bounded solid with positive total charge and a flat
supporting face, e.g. a cylinder with its rims smoothly rounded, in z ≤ 0.
Choose the origin in that face and rescale a small disk there to radius one
so that the rest of the surface lies at distance ≥ 1. Use the positive
equilibrium measure and units in which the Coulomb kernel is 1/distance.
The interior potential has a positive constant value V, in particular
along (0,0,t) for all sufficiently small negative t.

Suppose the disk has constant density. Its potential on that axis is the
radial integral below multiplied by c = 2π times the density. For all
remaining charge, retain the coordinates h = −z and b = x²+y²+z², so the
squared distance to the axis point is t²+2th+b. The pushforward measure
is finite, with 0 ≤ h ≤ R and 1 ≤ b ≤ R for some R. We allow *any* such
measure, imposing no symmetry or density assumption on the remainder.

The theorem rules out this equilibrium identity for every c ≥ 0, including
zero. Thus on such a face the density cannot even be locally constant on
any open subdisk, despite identical plane germs there.
-/
noncomputable section
namespace OMA.S_mo_269404
open Set MeasureTheory

abbrev Box (R : ℝ) := Icc ((0:ℝ),(1:ℝ)) (R,R)

def remainder {R : ℝ} (μ : Measure (Box R)) (t : ℝ) : ℝ :=
  ∫ y, 1 / Real.sqrt (t^2 + 2*t*y.val.1 + y.val.2) ∂μ

def disk (t : ℝ) : ℝ := ∫ r in (0:ℝ)..1, r / Real.sqrt (r^2 + t^2)

theorem main : ∀ (R : ℝ) (hR : 1 ≤ R) (μ : Measure (Box R)) [IsFiniteMeasure μ]
    (V a : ℝ) (hV : 0 < V) (ha : 0 < a),
    ¬ ∃ c : ℝ, 0 ≤ c ∧ ∀ t ∈ Ioo (-a) 0, remainder μ t + c * disk t = V := by
  sorry

end OMA.S_mo_269404
