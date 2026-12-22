import OMAStatements.S_mo_115747
import Mathlib

namespace OMA.MO115747

open OMA.S_mo_115747

open OMA.S_mo_115747

theorem main' : 
    ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) (X Y : Ω → ℝ),
    MeasureTheory.MemLp X 2 μ → MeasureTheory.MemLp Y 2 μ →
    ProbabilityTheory.IndepFun X Y μ →
    ProbabilityTheory.variance (X + Y) μ
      = ProbabilityTheory.variance X μ + ProbabilityTheory.variance Y μ
    := by
  intro Ω _ μ X Y hX hY h
  exact ProbabilityTheory.IndepFun.variance_add hX hY h

end OMA.MO115747

theorem OMA.solution : type_of% @OMA.S_mo_115747.main := by
  exact OMA.MO115747.main'
