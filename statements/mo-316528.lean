import Mathlib

/-!
# Radial reduction and random lattice remainders

Source: https://mathoverflow.net/questions/316528 (Christian Chapman)
Credit: @saphitv

We use the displayed radial formula and measure “most” with uniform volume
in a ball of fixed radius R. The equivalent-volume ball of each lattice has
radius one. The lattice input is the classical Siegel mean-value formula
for nonzero points in a translated ball (C. L. Siegel, Ann. of Math. 46,
1945, 340–347). We state this input explicitly for any parametrization of
the ensemble and a measurable, translation-equivariant nearest-point rule.

For R < 1, the expected fraction of exact disagreements is at most R^n.
For R > 1, the expected fraction of errors smaller than a fixed ε in (0,1)
is at most R^(-n) + ε^n. The latter bound applies to every measurable
prediction independent of the sampled lattice. The exceptional-lattice
bounds give the corresponding statements in probability as dimension grows.
-/

namespace OMA.S_mo_316528

open MeasureTheory
open scoped ENNReal

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Number of nonzero lattice points in a closed ball. -/
noncomputable def pointCount {n : ℕ} (L : Submodule ℤ (Space n)) (c : Space n) (r : ℝ) : ℝ≥0∞ :=
  Measure.count {z : L | (z : Space n) ≠ 0 ∧ dist (z : Space n) c ≤ r}

/-- Siegel's mean-value identity for ball indicators, in units for which the
lattice covolume is the volume of the Euclidean unit ball. -/
def BallMean {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (L : Ω → Submodule ℤ (Space n)) : Prop :=
  ∀ c : Space n, ∀ r : ℝ, 0 < r →
    (∫⁻ ω, pointCount (L ω) c r ∂μ) = (ENNReal.ofReal r)^n

noncomputable def ballLaw (n : ℕ) (R : ℝ) : Measure (Space n) :=
  (volume (Metric.ball (0 : Space n) R))⁻¹ • volume.restrict (Metric.ball (0 : Space n) R)

/-- The formula displayed in the question, with the value zero at the origin. -/
noncomputable def radial {n : ℕ} (x : Space n) : Space n :=
  ((‖x‖ - 2 * (⌊‖x‖ / 2⌋ : ℤ)) / ‖x‖) • x

/-- A measurable nearest-lattice-point selector. Equivariance specifies how
ties are broken under lattice translations. The covolume fixes the units. -/
structure Rounding (n : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  lattice : Ω → Submodule ℤ (Space n)
  discrete : ∀ ω, DiscreteTopology (lattice ω)
  fullRank : ∀ ω, IsZLattice ℝ (lattice ω)
  covolume : ∀ ω, addCovolume (lattice ω) (Space n) volume =
    volume (Metric.ball (0 : Space n) 1)
  point : Ω → Space n → Space n
  measurable : Measurable (Function.uncurry point)
  member : ∀ ω x, point ω x ∈ lattice ω
  nearest : ∀ ω x, ∀ z ∈ lattice ω, dist x (point ω x) ≤ dist x z
  translate : ∀ ω (z : lattice ω) x, point ω ((z : Space n) + x) = (z : Space n) + point ω x

def Rounding.remainder {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (q : Rounding n Ω) (ω : Ω) (x : Space n) := x - q.point ω x

/-- The mean fraction of inputs in an event is at most b. The second bound
controls how often a single lattice has an unusually large fraction. -/
def FractionBound {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (R : ℝ) (S : Set (Ω × Space n)) (b : ℝ≥0∞) : Prop :=
  (∫⁻ ω, ballLaw n R {x | (ω,x) ∈ S} ∂μ) ≤ b ∧
  ∀ η : ℝ, 0 < η →
    μ {ω | ENNReal.ofReal η ≤ ballLaw n R {x | (ω,x) ∈ S}} ≤ b / ENNReal.ofReal η

theorem main :
    (∀ (n : ℕ) (_ : 2 ≤ n) (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
        (q : Rounding n Ω), BallMean μ q.lattice →
      (∀ R : ℝ, 0 < R → R < 1 →
        FractionBound μ R {z | radial z.2 ≠ q.remainder z.1 z.2} ((ENNReal.ofReal R)^n)) ∧
      (∀ R ε : ℝ, 1 < R → 0 < ε → ε < 1 →
        ∀ g : Space n → Space n, Measurable g →
        FractionBound μ R {z | dist (g z.2) (q.remainder z.1 z.2) < ε}
          (((ENNReal.ofReal R)^n)⁻¹ + (ENNReal.ofReal ε)^n)) ∧
      (∀ R ε : ℝ, 1 < R → 0 < ε → ε < 1 →
        FractionBound μ R {z | dist (radial z.2) (q.remainder z.1 z.2) < ε}
          (((ENNReal.ofReal R)^n)⁻¹ + (ENNReal.ofReal ε)^n))) ∧
    (∀ R : ℝ, 0 < R → R < 1 → Filter.Tendsto (fun n : ℕ => R^n) Filter.atTop (nhds 0)) ∧
    (∀ R ε : ℝ, 1 < R → 0 < ε → ε < 1 →
      Filter.Tendsto (fun n : ℕ => (R⁻¹)^n + ε^n) Filter.atTop (nhds 0)) := by
  sorry

end OMA.S_mo_316528
