import Mathlib

/-!
# Conformal welding of rectifiable curves

Source: https://mathoverflow.net/questions/357519
Credit: @Cameron-Lyons

Use the coordinate z = 1 / w on the exterior, so the exterior including
infinity becomes the open unit disk. The unknown map has one simple pole a,
which may be anywhere in the disk. Write it as P(z) / (z - a). A holomorphic
bijection on the finite charts with this pole is a conformal isomorphism on
the sphere. The question does not impose a normalization at infinity.

Here is an integral criterion on h. For each pole a solve a linear boundary
condition on functions of one real variable. On Lipschitz functions the
solution space modulo constants has dimension at most one, as witnessed by
the single complex number at a. Test the surviving direction for constant
speed and rescale to unit speed. No univalence or planar domain occurs
in this test. The last assertion describes the ambiguity in the answer.
-/

namespace OMA.S_mo_357519

open Set Metric Complex MeasureTheory
open scoped Real NNReal ENNReal ComplexConjugate

noncomputable section

abbrev disk := ball (0 : ℂ) 1
abbrev disc := closedBall (0 : ℂ) 1
abbrev rim := sphere (0 : ℂ) 1
abbrev segmentI := Icc (-2 : ℝ) 2
abbrev Welding := (↥rim ≃ₜ ↥rim)

/-- On the circle this is J(h(1/z)), where J(w) = w + 1/w. -/
def foldValue (h : Welding) (z : ℂ) : ℝ := by
  classical
  exact if hz : conj z ∈ rim then 2 * (h ⟨conj z, hz⟩).val.re else 0

/-- Arc length parametrization on the specified interval, of total length four. -/
def UnitSpeed (g : ℝ → ℂ) : Prop :=
  LipschitzOnWith 1 g segmentI ∧ ∀ x ∈ segmentI, ∀ y ∈ segmentI, x ≤ y →
    eVariationOn g (Icc x y) = ENNReal.ofReal (y - x)

/-- Boundary data for the numerator after removal of the pole. -/
def traceData (h : Welding) (a : ℂ) (g : ℝ → ℂ) (z : ℂ) : ℂ :=
  (z - a) * g (foldValue h z)

/-- Take the Cauchy integral inside, and prescribe the given data on the circle. -/
def projection (h : Welding) (a : ℂ) (g : ℝ → ℂ) (w : ℂ) : ℂ := by
  classical
  exact if w ∈ disk then
    (2 * π * I : ℂ)⁻¹ • ∮ z in C(0, 1), (z - w)⁻¹ • traceData h a g z
    else traceData h a g w

/-- A linear test involving only the supplied circle map and a function on the interval. -/
def Passes (h : Welding) (a : ℂ) (g : ℝ → ℂ) : Prop :=
  (∃ K : ℝ≥0, LipschitzOnWith K g segmentI) ∧ ContinuousOn (projection h a g) disc

/-- A genuine solution in the disk coordinate, including its full image requirement. -/
def Weld (h : Welding) (a : ℂ) (g : ℝ → ℂ) (P : ℂ → ℂ) : Prop :=
  a ∈ disk ∧ UnitSpeed g ∧ DiffContOnCl ℂ P disk ∧ P a ≠ 0 ∧
  EqOn P (traceData h a g) rim ∧
  BijOn (fun z => P z / (z - a)) (disk \ {a}) (g '' segmentI)ᶜ

/-- The integral criterion, uniqueness for the linear test, and rigidity.
A change of pole is possible only for a circular arc, with reciprocal
transformation about its center. Conversely every circular solution
has a reflected solution at another pole. -/
theorem main : ∀ h : Welding,
    (∀ a ∈ disk, ∀ g : ℝ → ℂ, UnitSpeed g →
      (Passes h a g ↔ ∃ P, Weld h a g P)) ∧
    (∀ a ∈ disk, ∀ g k : ℝ → ℂ, Passes h a g → Passes h a k →
      projection h a g a = projection h a k a →
      ∃ b : ℂ, ∀ t ∈ segmentI, k t = g t + b) ∧
    (∀ a d : ℂ, ∀ g k : ℝ → ℂ, ∀ P Q : ℂ → ℂ,
      Weld h a g P → Weld h d k Q →
      ((a = d ∧ ∃ c b : ℂ, ‖c‖ = 1 ∧ ∀ t ∈ segmentI, k t = c * g t + b) ∨
       (a ≠ d ∧ ∃ c b o : ℂ, c ≠ 0 ∧ ∀ t ∈ segmentI,
         ‖g t - o‖ ^ 2 = ‖c‖ ∧ k t = c / (g t - o) + b))) ∧
    (∀ a : ℂ, ∀ g : ℝ → ℂ, ∀ P : ℂ → ℂ, Weld h a g P →
      ∀ o : ℂ, ∀ r : ℝ, 0 < r → (∀ t ∈ segmentI, ‖g t - o‖ ^ 2 = r) →
      ∃ d ≠ a, ∃ Q, Weld h d (fun t => conj (g t)) Q) := by
  sorry

end

end OMA.S_mo_357519
