import OMAStatements.S_mo_395085
import Mathlib

open Filter MeasureTheory
open scoped Topology BigOperators

lemma R395085_cut (a z : ℝ) :
    OMA.S_mo_395085.cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1 = ∫ t in a..z, 1 / t := by
  simp [OMA.S_mo_395085.cutoff, OMA.S_mo_395085.simplex, OMA.S_mo_395085.kernel]

open Filter MeasureTheory in
open scoped Topology BigOperators in
theorem OMA.solution : type_of% @OMA.S_mo_395085.main := by
  intro z hz0 hz1 ⟨S, M, hM, _⟩
  have ht := hM 0 1 0 1
  have hlog : Tendsto (fun a : ℝ => Real.log z + -Real.log a) (𝓝[>] (0 : ℝ)) atTop :=
    tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)
  have heq : (fun a : ℝ => Real.log z + -Real.log a) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun a => OMA.S_mo_395085.cutoff a z (1 : Equiv.Perm (Fin 1)) 0 1) := by
    filter_upwards [Ioo_mem_nhdsGT hz0] with a ha
    rw [R395085_cut, integral_one_div_of_pos ha.1 hz0, Real.log_div hz0.ne' ha.1.ne']
    ring
  exact not_tendsto_nhds_of_tendsto_atTop (hlog.congr' heq) _ ht
