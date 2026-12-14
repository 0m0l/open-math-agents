import OMAStatements.S_mo_487286
import Mathlib
open Filter Asymptotics OMA.S_mo_487286

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487286.main) := by
  rintro ⟨P, r, hr, -, hc, hh, hx⟩
  have r0 : |(0 : ℝ)| < r := by simpa using hr
  have z x (h : |x| < r) : P 0 x = 0 := by
    have := tendsto_nhds_unique ((((hc 0 x r0 h).1.continuousAt.comp (f := fun t : ℝ => (t, x)) (by fun_prop)).sub
      (by unfold smallH; fun_prop : ContinuousAt (fun h => smallH h x) 0)).tendsto.mono_left nhdsWithin_le_nhds)
      ((hh x h).trans_tendsto (by simpa using ((continuous_pow 10).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds))
    simpa [smallH] using this
  exact isLittleO_irrefl ((eventually_mem_nhdsWithin (s := {(0 : ℝ)}ᶜ) (a := 0)).frequently.mono fun x hx => pow_ne_zero 1 (Set.mem_compl_singleton_iff.1 hx))
    (((hx 0 r0).congr' ((eventually_nhdsWithin_of_eventually_nhds (Metric.ball_mem_nhds (0 : ℝ) hr)).mono fun x hx => by simp [z x (by simpa using hx), smallX]) .rfl).trans_isLittleO
      ((isLittleO_pow_pow (m := 1) (n := 3) (by norm_num)).mono nhdsWithin_le_nhds))
