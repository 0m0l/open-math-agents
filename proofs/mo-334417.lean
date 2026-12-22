import OMAStatements.S_mo_334417
import Mathlib

open OMA.S_mo_334417

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334417.main) := by
  intro h
  let ⟨P, p⟩ := h 2 1 0 1 (by decide) (by decide) 4⁻¹ (by simp)
  refine not_tendsto_nhds_of_tendsto_atBot Real.tendsto_log_nhdsGT_zero _ ((P.continuous_eval.comp (by fun_prop : Continuous fun x _ => x)).neg.continuousWithinAt.congr' (eventually_mem_nhdsWithin.mono fun x _ => ?_))
  have : entropyDet (n := 2) 0 1 4⁻¹ (fun _ : Fin 1 => x) = x := by
    simp [entropyDet, Matrix.det_fin_two, Matrix.mul_apply, incidence]
    ring
  simp_all
