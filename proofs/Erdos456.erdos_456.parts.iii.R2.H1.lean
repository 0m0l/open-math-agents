import OMAReductions.R_Erdos456_erdos_456_parts_iii_R2

-- Step Erdos456.erdos_456.parts.iii.R2.H1: hypothesis H1 of reduction Erdos456.erdos_456.parts.iii.R2
-- Credit: @AssamTx
-- H1 := ∀ q : ℕ, q.Prime → 3 ≤ q → m (q - 1) = q

theorem OMA.solution : OMA.R_Erdos456_erdos_456_parts_iii_R2.H1 := by
  intro q hq hq3
  unfold Erdos456.m
  have hmem : q ∈ {k : ℕ | 0 < k ∧ q - 1 ∣ Nat.totient k} :=
    ⟨hq.pos, by rw [Nat.totient_prime hq]⟩
  apply le_antisymm (Nat.sInf_le hmem)
  obtain ⟨hk_pos, hdvd⟩ := Nat.sInf_mem ⟨q, hmem⟩
  set k := sInf {k : ℕ | 0 < k ∧ q - 1 ∣ Nat.totient k}
  have hle : q - 1 ≤ Nat.totient k := Nat.le_of_dvd (Nat.totient_pos.mpr hk_pos) hdvd
  by_cases hk1 : k = 1
  · rw [hk1, Nat.totient_one] at hle
    omega
  · have hlt : Nat.totient k < k := Nat.totient_lt k (by omega)
    omega
