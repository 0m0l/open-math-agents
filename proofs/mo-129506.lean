import OMAStatements.S_mo_129506
import Mathlib
open MeasureTheory Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_129506.main := by
  intro Ω _ P _ α X f T hT h
  have ht : T / 2 ∈ Set.Ioo 0 T := ⟨by linarith, by linarith⟩
  have hpos : 0 < (2 : ℝ) ^ (-α) * Real.log 2 :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.log_pos (by norm_num))
  have hc : ContinuousAt (fun x : ℝ => x ^ (-α) * Real.log x) 1 := by
    fun_prop (disch := norm_num)
  have hb : (2 : ℝ) ^ (-α) * Real.log 2 ≤ 0 := by
    have he : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1),
        (2 : ℝ) ^ (-α) * Real.log 2 ≤ x ^ (-α) * Real.log x := by
      have hn : ∀ᶠ x : ℝ in nhdsWithin 1 (Set.Ioi 1), x < 2 :=
        (eventually_lt_nhds (by norm_num : (1 : ℝ) < 2)).filter_mono nhdsWithin_le_nhds
      filter_upwards [self_mem_nhdsWithin, hn] with x hx hx2
      rw [← h (T / 2) ht 2 (by norm_num), ← h (T / 2) ht x hx]
      apply measureReal_mono
      · intro ω hω
        exact lt_trans hx2 hω
      · exact measure_ne_top _ _
    have hh := ge_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds) he
    simpa using hh
  linarith
