import OMAStatements.S_mo_438689
import Mathlib

open OMA.S_mo_438689

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_438689.main) := by
  intro hmain
  let S : ℝ → ℝ := fun t => Real.exp (-t)
  let I : ℝ → ℝ := fun _ => 0
  let R : ℝ → ℝ := fun t => 1 - Real.exp (-t)
  have hsol : IsAdmissibleSolution 1 1 1 S I R := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro t _
      have h1 : HasDerivAt S (-Real.exp (-t)) t := by
        simpa [S, Function.comp_def, mul_neg, mul_one] using
          (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
      refine ⟨?_, ?_, ?_⟩
      · simpa [S, I] using h1
      · simpa [S, I] using hasDerivAt_const t (0 : ℝ)
      · have h3 : HasDerivAt R (Real.exp (-t)) t := by
          simpa [R, Pi.sub_def, zero_sub, neg_neg] using (hasDerivAt_const t (1 : ℝ)).sub h1
        simpa [S, I] using h3
    · intro t ht
      refine ⟨(Real.exp_pos (-t)).le, le_rfl, ?_⟩
      have hexp : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)
      linarith
    · simp [S, I, R]
    · have hS : Filter.Tendsto S Filter.atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp Filter.tendsto_neg_atTop_atBot
      have hI : Filter.Tendsto I Filter.atTop (nhds 0) := tendsto_const_nhds
      have hR : Filter.Tendsto R Filter.atTop (nhds 1) := by
        simpa [R] using tendsto_const_nhds.sub hS
      exact (hS.prodMk_nhds (hI.prodMk_nhds hR))
    · simpa [S] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    · exact MeasureTheory.integrableOn_zero
  have heq := hmain 1 1 1 one_pos one_pos one_pos S I R hsol
  have hI_int : (∫ t in Set.Ioi (0 : ℝ), I t) = 0 := MeasureTheory.integral_zero _ _
  have hS_int : (∫ t in Set.Ioi (0 : ℝ), S t) = 1 := by
    simpa [S] using integral_exp_neg_Ioi_zero
  rw [hI_int, hS_int] at heq
  norm_num at heq
