import OMAStatements.S_mo_342969
import Mathlib

open MeasureTheory

/-- Evaluate the sum measure termwise using the Dirac formula on measurable sets; the total mass is the sum of the weights. -/
theorem OMA.solution : type_of% @OMA.S_mo_342969.main := by
  intro X _ w θ hw
  have key : ∀ A : Set X, MeasurableSet A →
      Measure.sum (fun j => w j • Measure.dirac (θ j)) A
        = ∑' j, w j * A.indicator (1 : X → ENNReal) (θ j) := by
    intro A hA
    rw [Measure.sum_apply _ hA]
    refine tsum_congr fun j => ?_
    rw [Measure.smul_apply, Measure.dirac_apply' _ hA, smul_eq_mul]
  intro P
  refine ⟨⟨?_⟩, key⟩
  rw [key _ MeasurableSet.univ]
  simpa using hw
