import Mathlib

/-!
# The Tao–Wu and Finch nearest-neighbor discrepancy

Source: https://mathoverflow.net/questions/221597

The question asks about failure to reproduce the intermediate results in Tao and Wu's
planar nearest-neighbor calculation, and singles out the missing absolute values in the
two angles of their two-point integral. We formalize two discrepancies.

* Take the two integrals for C(2,2) displayed on page 3 of Finch's *Nearest-Neighbor
  Graphs*. If both absolute values are omitted, as described in the question, the
  resulting integral is strictly smaller. The term with angles from π/3 to π/2
  is unchanged. The term from π/2 to 3π/2 increases strictly with the correction.
  We use product Lebesgue integrals over the interiors of the stated bounds.
* The Tao–Wu equation c₃ = I(0,0,0) + 3 I(1,0,0) + 3 I(1,1,0) is inconsistent
  with their four reported decimals, even allowing an error of one unit in each
  last displayed place. The equation numbers are (16), (25)–(27), and (30).
  See also section 4.3 of https://arxiv.org/html/2409.06068v2.

These claims concern the intermediate formulas. The full limiting survival
probability is a separate numerical calculation.
-/

namespace OMA.S_mo_221597

open MeasureTheory Set

/-- Separation of the disk centers, for angle θ and radius ratio t. -/
noncomputable def separation (θ t : ℝ) : ℝ :=
  Real.sqrt (1 + t ^ 2 - 2 * t * Real.cos θ)

/-- The contribution from a disk of radius one with a segment removed. -/
noncomputable def segmentComplement (a : ℝ) : ℝ :=
  Real.pi - a + Real.sin (2 * a) / 2

/-- The two-point polar integrand. The flag inserts Finch's absolute values. -/
noncomputable def kernel (corrected : Bool) (p : ℝ × ℝ) : ℝ :=
  let θ := p.1
  let t := p.2
  let u := t * Real.sin θ / separation θ t
  let v := Real.sin θ / separation θ t
  let φ := Real.arcsin (if corrected then |u| else u)
  let ψ := Real.arcsin (if corrected then |v| else v)
  t / (segmentComplement φ + t ^ 2 * segmentComplement ψ) ^ 2

/-- The first angular integral has no upper bound on the radius ratio. -/
noncomputable def wideRegion : Set (ℝ × ℝ) :=
  Ioo (Real.pi / 2) (3 * Real.pi / 2) ×ˢ Ioi 0

/-- The second angular integral has angle-dependent bounds on the radius ratio. -/
noncomputable def acuteRegion : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (Real.pi / 3) (Real.pi / 2) ∧
    p.2 ∈ Ioo (2 * Real.cos p.1) ((2 * Real.cos p.1)⁻¹)}

noncomputable def twoPoint (corrected : Bool) : ℝ :=
  Real.pi * (∫ p in wideRegion, kernel corrected p) +
  2 * Real.pi * (∫ p in acuteRegion, kernel corrected p)

theorem main :
    (∫ p in acuteRegion, kernel false p) = (∫ p in acuteRegion, kernel true p) ∧
    twoPoint false < twoPoint true ∧
    (∀ a b c d : ℝ,
      |a - 0.011207724| ≤ 0.000000001 →
      |b - 0.005621972| ≤ 0.000000001 →
      |c - 0.001168842| ≤ 0.000000001 →
      |d - 0.0329390| ≤ 0.0000001 →
      a + 3 * b + 3 * c < d) := by
  sorry

end OMA.S_mo_221597
