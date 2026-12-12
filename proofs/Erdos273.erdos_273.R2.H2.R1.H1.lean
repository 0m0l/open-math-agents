import OMAReductions.R_Erdos273_erdos_273_R2_H2_R1

private def residue : ℕ → ℕ
  | 5 | 7 => 1
  | 11 => 4
  | 13 => 0
  | 17 => 6
  | 19 => 8
  | 31 => 5
  | 37 => 14
  | 41 => 12
  | 61 => 26
  | 181 => 38
  | 241 => 2
  | _ => 0

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos273_erdos_273_R2_H2_R1.H1 := by
  refine ⟨residue, ?_⟩
  decide +kernel
