import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n a b r c x y z
  dsimp only
  intro hn hcard hlo hhi ha hb hAc hBc hstar hcab hresHi hcover hres heLo heHi
    hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot hroot
  rcases hn with rfl | rfl | rfl
  · have hc : (a = 4 ∧ b = 6 ∧ r = 8) ∨ (a = 5 ∧ b = 5 ∧ r = 8) ∨ (a = 6 ∧ b = 4 ∧ r = 8) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      norm_num at * <;> omega
  · have hc : (a = 6 ∧ b = 8 ∧ r = 10) ∨ (a = 7 ∧ b = 7 ∧ r = 10) ∨ (a = 8 ∧ b = 6 ∧ r = 10) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      have hr := hroot (by decide) <;>
      norm_num at * <;> omega
  · have hc : (a = 6 ∧ b = 9 ∧ r = 11) ∨ (a = 7 ∧ b = 8 ∧ r = 11) ∨ (a = 8 ∧ b = 7 ∧ r = 11) ∨ (a = 9 ∧ b = 6 ∧ r = 11) := by omega
    rcases hc with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      have hr := hroot (by decide) <;>
      norm_num at * <;> omega
