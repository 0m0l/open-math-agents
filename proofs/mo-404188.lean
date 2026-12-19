import OMAStatements.S_mo_404188
import Mathlib

open OMA.S_mo_404188 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_404188.main := fun d _ _ z hz =>
  measure_mono_null (t := {c | c 0 = 0}) (fun c ⟨hb, hn, hl⟩ => by
    have h0 : poly d c 0 = c 0 := by simp [poly, Fin.sum_univ_succ]
    rw [Set.mem_setOf_eq, ← h0]
    by_contra hne
    have := EReal.coe_lt_coe_iff.1 (hl.trans_le (iInf₂_le 0 ((hn 0).lt_of_ne' hne) : mf d c ≤ _))
    linarith [(hb 0).2]) (by rw [volume_pi]; exact Measure.pi_hyperplane _ 0 0)
