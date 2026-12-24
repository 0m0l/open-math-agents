import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n a b r c x y z
  dsimp only
  intro hn hcard hlo hhi ha hb hAc hBc hstar hcab hresHi hcover hres heLo heHi
    hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot hroot
  rcases hn with rfl | rfl
  · have hr : r = 13 := by omega
    subst r
    have hz := hroot (by decide)
    have hc : (a = 7 ∧ b = 11) ∨ (a = 8 ∧ b = 10) ∨ (a = 9 ∧ b = 9) ∨ (a = 10 ∧ b = 8) ∨ (a = 11 ∧ b = 7) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at * <;> omega
  · have hr : r = 14 := by omega
    subst r
    have hz := hroot (by decide)
    have hc : (a = 7 ∧ b = 12) ∨ (a = 8 ∧ b = 11) ∨ (a = 9 ∧ b = 10) ∨ (a = 10 ∧ b = 9) ∨ (a = 11 ∧ b = 8) ∨ (a = 12 ∧ b = 7) := by omega
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      norm_num at * <;> omega
