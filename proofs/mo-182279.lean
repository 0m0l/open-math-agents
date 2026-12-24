import OMAStatements.S_mo_182279
import Mathlib

open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_182279.main := by
  classical
  intro V _instNAG _instNS instSep _Ω _instMeas μ L h
  obtain ⟨D, hDcount, hDdense⟩ := instSep.exists_countable_dense
  have : Countable D := hDcount.to_subtype
  have hAll : ∀ᵐ t ∂μ, ∀ d : D, L t d = 0 := by
    rw [ae_all_iff]
    intro d
    exact h d
  filter_upwards [hAll] with t ht v
  have hfun : (L t : V → ℝ) = fun _ => 0 := by
    refine Continuous.ext_on hDdense (L t).continuous continuous_const ?_
    intro d hd
    simpa using ht ⟨d, hd⟩
  simpa using congrFun hfun v
