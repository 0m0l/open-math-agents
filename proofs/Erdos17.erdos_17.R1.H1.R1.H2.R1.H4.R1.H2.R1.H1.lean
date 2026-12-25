import OMAReductions.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  P p ∧ P (2*n+p)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (12151+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0017000b000d001d0011001300290017000300050007001f0003000500070011000b000d000300050007001d000b000d0047, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x00070017000b000d001d0011000300050007001f000b000d0003000500070003000300050007000b000b000d000300050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x0013003d0017001d001f00030005000300050007000d000b000d001300110013000300030005000700030005000700030005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0011000b0003000500070013000b000d002b00110013000300050007002500030005000300050007000d000b000d00130011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x002b00030005000300050007000d000b000d0013000300050007000300050007001d000b0003000500070013000300050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x000b000d006500110013000300050007002f000b000d003500110013003b0017000300050007001f000b000d002500110013, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0029000b000d002f00110013003500170025003b001d00030005000700250003000500070011000b000d000300050007001d, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0043000b000d0003000500070003000500070043000300050007000300050007000300050007001d000b000d000300050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000d00130003000500070017000b000d001d0011000300050007002b000b000d001f00110013002500170029000300050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x0029000b0003000500070003000500070025000b000d0003000500070025000b000d002b00030005000300050007000d000b, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0043000300050003000500070003000500070013000b000d006100110013001f000300050007001d000b000d000300050007, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x00070013000b000d001f001100130003000500070025000b000d0003000500070067000b000d003d00110013000300050007, by decide +kernel⟩

private theorem cover (k : ℕ) (hk : k < 12) : Covered k := by
  interval_cases k
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11

theorem OMA.solution : OMA.R_Erdos17_erdos_17_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu
  obtain ⟨r,f⟩ := cover ((n-12151)/25) (by omega)
  have h := f ⟨(n-12151)%25,by omega⟩
  dsimp only at h
  rw [show 12151+25*((n-12151)/25)+(n-12151)%25 = n by omega] at h
  exact ⟨_,ok _ h.1,ok _ h.2⟩
