import OMAStatements.S_mo_314484
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.Module.Alternating.Topology

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_314484.main := by
  intro E m μ n k ω ω' bound c x₀ s hs hm hi hm' hb hbi hd
  constructor
  · intro v
    exact congrArg (fun r : ℝ => c * r)
      ((ContinuousAlternatingMap.apply ℝ (Fin n → ℝ) ℝ v).integral_comp_comm hi).symm
  · exact (hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x t => ω t x) (F' := fun x t => ω' t x)
      hs hm hi hm' hb hbi hd).const_smul c
