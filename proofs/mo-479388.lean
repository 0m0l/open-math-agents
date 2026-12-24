import OMAStatements.S_mo_479388
import Mathlib

open Filter Topology in
/-- Limit algebra after rewriting each difference quotient; summable increments give a Cauchy sequence. -/
theorem OMA.solution : type_of% @OMA.S_mo_479388.main := by
  refine ⟨?_, ?_⟩
  · intro Ωs αs βs Ω α β dα dβ hα hβ hdα hdβ
    refine ⟨?_, ?_, ?_⟩
    · intro c
      refine ((hdα.const_mul c).add hdβ).congr (fun s => ?_)
      ring
    · have h := (hdβ.const_mul α).add (hdα.mul hβ)
      refine h.congr (fun s => ?_)
      ring
    · intro c
      simp
  · intro αs h
    have hc : CauchySeq αs := by
      apply cauchySeq_of_summable_dist
      simpa [Real.dist_eq] using h
    exact cauchySeq_tendsto_of_complete hc
