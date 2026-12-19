import OMAStatements.S_mo_506545
import Mathlib
open Filter OMA.S_mo_506545
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_506545.main := by
  convert MeasurableSet.empty
  refine Set.eq_empty_of_forall_notMem fun Q h => ?_
  have h0 : Normal Q 0 := fun k hk B h => by
    have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    have : expected Q 0 B = fun _ => 0 := funext fun n => by simp [expected, digit]
    exact absurd (this ▸ h) (not_tendsto_const_atTop _ _)
  have := (Set.ext_iff.1 h 0).1 h0 (1/2) 1 (by norm_num) (by norm_num) le_rfl
  simp [intervalCount, Int.fract] at this
  norm_num at this
