import Mathlib

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology Interval

namespace OMA.S_mo_66845

noncomputable section

local instance : MeasurableSpace Circle := borel Circle
local instance : BorelSpace Circle := ⟨rfl⟩

abbrev Config := ℕ → Circle

def spin (z : Circle) : ℝ := (z : ℂ).re

def weight (z : Circle) : ℝ := 1 + spin z / 2

def potential (x : Config) : ℝ := Real.log (weight (x 0))

def angleLength : ℝ := 2 * Real.pi

def angles : Measure ℝ := volume.restrict (Ioc 0 angleLength)

/-- Normalized angular Lebesgue measure on the unit circle. -/
def uniform : Measure Circle :=
  (ENNReal.ofReal angleLength)⁻¹ • angles.map Circle.exp

/-- The one-site Gibbs tilt. -/
def tilted : Measure Circle := uniform.withDensity (fun z => (Real.toNNReal (weight z) : ℝ≥0∞))

/-- Fill sites in a finite region with sampled spins and retain the exterior. -/
def splice {X : Type*} (s : Finset ℕ) (u x : ℕ → X) : ℕ → X :=
   fun i => if i ∈ s then u i else x i

/-- A new first coordinate for the one-sided shift. -/
def insertFirst {X : Type*} (u : X) (x : ℕ → X) : ℕ → X
   | 0 => u
   | i + 1 => x i

def replacedTail (n : ℕ) (frozen x : Config) : Config :=
  splice (Finset.range n) x frozen

/-- The Hamiltonian is the contribution of the sole nonzero interaction on the first `n` sites. -/
def energy (n : ℕ) (frozen : Config) (s : Finset ℕ) (x : Config) : ℝ :=
  if Disjoint s (Finset.range n) then 0 else -potential (replacedTail n frozen x)

def angularProduct : Measure Config := Measure.infinitePi (fun _ : ℕ => uniform)

/-- Boltzmann reweighting of the Haar sample before inserting it into the update region. -/
def gibbsSample (n : ℕ) (frozen : Config) (s : Finset ℕ) (x : Config) : Measure Config :=
  angularProduct.withDensity fun y => ENNReal.ofReal (Real.exp (-energy n frozen s (splice s y x)))

def gibbsKernel (n : ℕ) (frozen : Config) (s : Finset ℕ) (x : Config) : Measure Config :=
  let sample := gibbsSample n frozen s x
  (sample Set.univ)⁻¹ • sample.map (fun y => splice s y x)

def GibbsLaw (n : ℕ) (frozen : Config) (ν : Measure Config) : Prop :=
  ∀ s E, MeasurableSet E → ∫⁻ x, gibbsKernel n frozen s x E ∂ν = ν E

def ruelle (f : Config → ℝ≥0∞) (x : Config) : ℝ≥0∞ :=
  ∫⁻ z, ENNReal.ofReal (Real.exp (potential (insertFirst z x))) * f (insertFirst z x) ∂uniform

def RuelleLaw (ν : Measure Config) : Prop :=
  ∀ E, MeasurableSet E → ∫⁻ x, ruelle (E.indicator fun _ => 1) x ∂ν = ν E

def target : Measure Config := Measure.infinitePi (fun _ : ℕ => tilted)

def cutMarginal : ℕ → Measure Circle := insertFirst tilted (fun _ => uniform)

def cutLaw : Measure Config := Measure.infinitePi cutMarginal

/-- Weak convergence, tested on real continuous functions on the compact configuration space. -/
def WeaklyConverges (ν : ℕ → Measure Config) (μ : Measure Config) : Prop :=
  ∀ f : C(Config, ℝ), Tendsto (fun n => ∫ x, f x ∂ν n) atTop (𝓝 (∫ x, f x ∂μ))

/-- The approximation subquestion of MO 66845 has a negative answer. For this
Lipschitz potential, the single-block interactions with any frozen exterior give
unique Gibbs laws which do not converge weakly to the Ruelle Gibbs law. Positive
block lengths are indexed as `n + 1`, and the first coordinate has index zero. -/
theorem main :
    (letI : MetricSpace Config := PiCountable.metricSpace; LipschitzWith 2 potential) ∧
    IsProbabilityMeasure target ∧ RuelleLaw target ∧
    ∀ frozen : Config,
      IsProbabilityMeasure cutLaw ∧ (∀ n : ℕ, GibbsLaw (n + 1) frozen cutLaw) ∧
      ∀ ν : ℕ → Measure Config, (∀ n, IsProbabilityMeasure (ν n)) →
        (∀ n : ℕ, GibbsLaw (n + 1) frozen (ν n)) → ¬ WeaklyConverges ν target := by
  sorry

end
end OMA.S_mo_66845
