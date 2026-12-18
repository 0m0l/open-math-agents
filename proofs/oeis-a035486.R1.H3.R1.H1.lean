import OMAReductions.R_oeis_a035486_R1_H3_R1
import Mathlib

namespace A035486W
open OMA.S_oeis_a035486

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma all_ok : (List.range' 1 18).all
    (fun n => (List.range' 1 169).any (fun i => diag i == n)) = true := by
  decide +kernel

end A035486W

theorem OMA.solution : OMA.R_oeis_a035486_R1_H3_R1.H1 := by
  intro n h1 h2
  have := A035486W.all_ok
  rw [List.all_eq_true] at this
  have h := this n (by rw [List.mem_range'_1]; omega)
  simp only [List.any_eq_true, beq_iff_eq, List.mem_range'_1] at h
  obtain ⟨i, hi, he⟩ := h
  exact ⟨i, by omega, by omega, he⟩
