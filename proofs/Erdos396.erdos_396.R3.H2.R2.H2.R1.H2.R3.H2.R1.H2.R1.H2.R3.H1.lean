import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R3

-- Reused by lts-wiki: OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R3.H1 states the same proposition as OMA.R_Erdos396_erdos_396_R1_H2_R3_H2_R1_H2_R1_H3_R3_H3_R1_H2_R3.H1,
-- solved in proofs/Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3.H1.lean (LTS a3c07b2). Not compiled here: LTS CI decides.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a3c07b2f479042d5a9003df2d637ee7f1d436a1b/proofs/Erdos396.erdos_396.R1.H2.R3.H2.R1.H2.R1.H3.R3.H3.R1.H2.R3.H1.lean (via LTS Wiki)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R1_H2_R3_H2_R1_H2_R1_H2_R3.H1 := by
  intro m p hp hpm hm
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := hpm
  have hk : k ≠ 0 := by rintro rfl; simp at hm
  rw [Nat.mul_div_cancel_left _ hp.pos, padicValNat.mul hp.ne_zero hk, padicValNat_self, add_comm]
