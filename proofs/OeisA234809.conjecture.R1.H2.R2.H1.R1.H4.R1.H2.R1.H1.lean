import OMAReductions.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  n % 2 = 0 → 0 < p ∧ p^2 / 2 ≤ n ∧ P (n - (2*p-1)) ∧ P (4*p-1)

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (22151+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x0000000200000001000000060000000500000005000000030000000200000001000000010000000200000001000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000600000003000000020000000100000002000000010000000f000000080000001a00000006000000050000000b00000003, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x000000120000000f000000200000000f0000000c0000000b0000000c0000000b000000080000001200000006000000050000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0002000000010000001b000000080000001b0000000600000005000000210000000300000002000000010000001200000011, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0000000100000001000000060000000500000030000000030000000200000001000000060000000500000021000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0005000000080000000300000002000000010000000600000003000000020000000100000002000000010000000100000002, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x0000000b000000080000000f0000000600000005000000060000000300000002000000010000000200000001000000060000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x00010000000300000002000000010000001200000011000000120000000f0000001a0000000f0000000c0000000b0000000c, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x000000030000000200000001000000010000000c000000080000002a00000006000000050000001b00000003000000020000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x000200000001000000030000000200000001000000050000000b000000030000000200000001000000060000000500000005, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x000000080000001500000006000000050000001200000003000000020000000100000006000000050000000c000000030000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0002000000010000000300000002000000010000007e0000000300000002000000010000000c0000000b0000003f0000000f, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_OeisA234809_conjecture_R1_H2_R2_H1_R1_H4_R1_H2_R1.H1 := by
  intro n hl hu hp
  obtain ⟨r,f⟩ := cover ((n-22151)/25) (by omega)
  have h := f ⟨(n-22151)%25,by omega⟩
  dsimp only at h
  rw [show 22151+25*((n-22151)/25)+(n-22151)%25 = n by omega] at h
  obtain ⟨ha,hb,hc,hd⟩ := h (Nat.even_iff.mp hp)
  exact ⟨_,ha,hb,ok _ hc,ok _ hd⟩
