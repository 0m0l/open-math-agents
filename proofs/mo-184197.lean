import OMAStatements.S_mo_184197

open OMA.S_mo_184197
open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_184197.main := by
  intro Ω _ P _ C hm hl t ht hc
  let A : Set ℝ := {x | 1 ≤ ‖x‖}
  have hA : MeasurableSet A :=
    measurableSet_le measurable_const continuous_norm.measurable
  have hn := (tendstoInMeasure_iff_norm.mp hc) 1 (by norm_num)
  have he : (fun u : ℝ => P {x | 1 ≤ ‖C u x - C t x‖}) =ᶠ[𝓝[Ioi t] t]
      (fun _ => gaussianReal 0 1 A) := by
    filter_upwards [self_mem_nhdsWithin] with u hu
    have htu : t < u := hu
    have hmap := hl t u ht (ht.trans htu.le) htu.ne
    have hh := congrArg (fun m : Measure ℝ => m A) hmap
    have hf : Measurable (fun ω => C u ω - C t ω) := (hm u).sub (hm t)
    rw [Measure.map_apply hf hA] at hh
    exact hh
  have hz : gaussianReal 0 1 A = 0 :=
    tendsto_const_nhds_iff.mp (hn.congr' he)
  have hv : (volume : Measure ℝ) A = 0 :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num) hz
  have hs : Icc (1 : ℝ) 2 ⊆ A := by
    intro x hx
    exact hx.1.trans (Real.le_norm_self x)
  have hh := measure_mono (μ := (volume : Measure ℝ)) hs
  rw [hv, Real.volume_Icc] at hh
  norm_num at hh
