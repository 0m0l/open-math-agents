import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1

/-! Exact cut bounds with the endpoint weights fixed exclude thirteen graph orders. -/

set_option maxHeartbeats 1200000 in
theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
  intro n a b r c x y z
  dsimp only
  intro hn hsmall hcard hlo hhi ha hb hAc hBc hstar hcab hresHi hcover hres heLo heHi
    hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot
  have orders : n = 12 ∨ n = 13 ∨ n = 14 ∨ n = 15 ∨ n = 16 ∨ n = 17 ∨ n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨ n = 23 ∨ n = 25 ∨ n = 27 := by omega
  rcases orders with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have haCases : a = 3 ∨ a = 4 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl
    · have hbCases : (b = 4 ∧ r = 5) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 3 ∧ r = 5) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · omega
  · have haCases : a = 3 ∨ a = 4 ∨ a = 5 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl
    · have hbCases : (b = 5 ∧ r = 6) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 4 ∧ r = 6) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 3 ∧ r = 6) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 4 ∨ a = 5 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl
    · have hbCases : (b = 5 ∧ r = 6) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 4 ∧ r = 6) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 4 ∨ a = 5 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl
    · have hbCases : (b = 5 ∧ r = 7) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 4 ∧ r = 7) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 4 ∨ a = 5 ∨ a = 6 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl
    · have hbCases : (b = 6 ∧ r = 7) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 7) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 4 ∧ r = 7) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 4 ∨ a = 5 ∨ a = 6 ∨ a = 7 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl | rfl
    · have hbCases : (b = 7 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 4 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl
    · have hbCases : (b = 7 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 8) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl
    · have hbCases : (b = 7 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl | rfl
    · have hbCases : (b = 8 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 7 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 9) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl | rfl
    · have hbCases : (b = 8 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 7 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl | rfl | rfl
    · have hbCases : (b = 9 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 8 ∧ r = 11) ∨ (b = 9 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 7 ∧ r = 11) ∨ (b = 8 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 11) ∨ (b = 7 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 11) ∨ (b = 6 ∧ r = 10) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
  · have haCases : a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
      clear hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA
        hABroot hBAroot hRAroot hRBroot
      omega
    rcases haCases with rfl | rfl | rfl | rfl | rfl | rfl
    · have hbCases : (b = 10 ∧ r = 12) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 9 ∧ r = 12) ∨ (b = 10 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 8 ∧ r = 12) ∨ (b = 9 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 7 ∧ r = 12) ∨ (b = 8 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 6 ∧ r = 12) ∨ (b = 7 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
    · have hbCases : (b = 5 ∧ r = 12) ∨ (b = 6 ∧ r = 11) := by omega
      rcases hbCases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        norm_num at hstar hcab hresHi hcover hres heLo heHi hx hy hAR hBR hRA hRB hAB hBA hABroot hBAroot hRAroot hRBroot <;> omega
