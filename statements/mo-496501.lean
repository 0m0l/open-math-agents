import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Order.LiminfLimsup

/-!
# Periodic growth and measure entropy of a countable-state shift

Source: https://mathoverflow.net/questions/496501

We use the periodic-point convention in the question. The witness has exactly
one point fixed by each positive power of the shift. In particular, the same
periodic count is obtained in the cylinder of its fixed point, as in the
anchored definition of periodic growth. The measurable entropy is the
Kolmogorov–Sinai entropy, expressed using finite measurable observations.
Every nonnegative integer occurs as the first coordinate of a symbol at
position zero, so the shift uses infinitely many distinct symbols.
-/

namespace OMA.S_mo_496501

open Set Filter Function MeasureTheory SymbolicDynamics
open scoped ENNReal

abbrev Alphabet := ℕ × ℕ
abbrev ShiftSpace := FullShift.Subshift Alphabet ℕ

/-- The left shift restricted to a closed shift space. -/
def step (X : ShiftSpace) (x : X.carrier) : X.carrier :=
  ⟨FullShift.shift 1 x.val, X.mapsTo 1 x.property⟩

/-- The number of points fixed by the n-th power, counting infinity as top. -/
noncomputable def periodicCount (X : ShiftSpace) (n : ℕ) : ℕ∞ :=
  {x : X.carrier | IsPeriodicPt (step X) n x}.encard

/-- Exponential growth of positive-period fixed-point counts, truncated below at zero. -/
noncomputable def periodicEntropy (X : ShiftSpace) : ℝ≥0∞ :=
  limsup (fun n ↦
    let c := periodicCount X n
    if c = ⊤ then ⊤ else ENNReal.ofReal (Real.log (max 1 c.toNat : ℕ) / n)) atTop

/-- The mass of an atom of the n-fold join of the observation partition. -/
noncomputable def blockMass {Ω : Type} [MeasurableSpace Ω] (T : Ω → Ω)
    (ν : Measure Ω) {k n : ℕ} (observe : Ω → Fin (k + 1))
    (word : Fin n → Fin (k + 1)) : ℝ :=
  (ν {x | ∀ i : Fin n, observe (T^[i.val] x) = word i}).toReal

/-- Entropy rate of a finite measurable observation. -/
noncomputable def observationEntropy {Ω : Type} [MeasurableSpace Ω] (T : Ω → Ω)
    (ν : Measure Ω) {k : ℕ} (observe : Ω → Fin (k + 1)) : ℝ≥0∞ :=
  limsup (fun n ↦ ENNReal.ofReal
    (-(∑ word : Fin n → Fin (k + 1),
      blockMass T ν observe word * Real.log (blockMass T ν observe word)) / n)) atTop

/-- Supremum of entropy rates over all finite measurable partitions. -/
noncomputable def measureEntropy {Ω : Type} [MeasurableSpace Ω] (T : Ω → Ω)
    (ν : Measure Ω) : ℝ≥0∞ :=
  ⨆ k : ℕ, ⨆ observe : Ω → Fin (k + 1), ⨆ _ : Measurable observe,
    observationEntropy T ν observe

def Claim : Prop :=
  ∃ (X : ShiftSpace) (ν : Measure X.carrier),
    IsProbabilityMeasure ν ∧ Ergodic (step X) ν ∧
      (∀ m : ℕ, ∃ x : X.carrier, (x.val 0).1 = m) ∧
      (∀ n : ℕ, 0 < n → periodicCount X n = 1) ∧
      periodicEntropy X < measureEntropy (step X) ν

theorem main : Claim := by sorry

end OMA.S_mo_496501
