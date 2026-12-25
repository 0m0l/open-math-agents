import OMAReductions.R_mse_4571438_R1_H2_R1_H2_R1

private abbrev P (n : ℕ) : Prop := 2 ≤ n ∧ n.minFac = n
private theorem ok (n : ℕ) (h : P n) : Nat.Prime n := Nat.prime_def_minFac.mpr h

-- The least significant 16 bits encode the first witness.
-- Lean checks primality and the required relations at every applicable index.
private abbrev fits (n u : ℕ) : Prop :=
  let p := u % 65536
  let q := n - 3*(p-1)
  P n → P p ∧ p ≠ 2 ∧ P q ∧ q ≠ 2 ∧ n = 3 * (p-1) + q

private def Covered (j : ℕ) : Prop :=
  ∃ row : ℕ, ∀ i : Fin 25, fits (30151+25*j+i.val) (row >>> (16*i.val))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block0 : Covered 0 := ⟨0x000000000000000000000000000b000000000000000000000000000000110000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block1 : Covered 1 := ⟨0x000000000000000d000000000000000000000000000000000000000300000000000000000000000500000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block2 : Covered 2 := ⟨0x00000000000500000000000000000000000000000000000000000000000b0000000000000000000000000000000300000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block3 : Covered 3 := ⟨0x0000000000000000000000000000000000000007000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block4 : Covered 4 := ⟨0x0000000000000000000500000017000000000000000000000000000000000000000300000000000000000000000500000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block5 : Covered 5 := ⟨0x0000000000000000000000000000001f00000000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block6 : Covered 6 := ⟨0x00000000000b000000000000000300000000000000000000000300000000000000000000000d000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block7 : Covered 7 := ⟨0x0000000000000003000000000000000000000007000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block8 : Covered 8 := ⟨0x0000000000000000000000000000000000110000000000000000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block9 : Covered 9 := ⟨0x000000000000000000000000000000000000001d000000110000000000000000000000000000000000000000000000000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block10 : Covered 10 := ⟨0x0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000500000000, by decide +kernel⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem block11 : Covered 11 := ⟨0x0000000700000000000000000000000000000000000000000000000000000000000000000000001d000000000000000d0000, by decide +kernel⟩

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

theorem OMA.solution : OMA.R_mse_4571438_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu hp
  obtain ⟨r,f⟩ := cover ((n-30151)/25) (by omega)
  have h := f ⟨(n-30151)%25,by omega⟩
  dsimp only at h
  rw [show 30151+25*((n-30151)/25)+(n-30151)%25 = n by omega] at h
  obtain ⟨ha,hb,hc,hd,he⟩ := h (Nat.prime_def_minFac.mp hp)
  exact ⟨_,_,ok _ ha,hb,ok _ hc,hd,he⟩
