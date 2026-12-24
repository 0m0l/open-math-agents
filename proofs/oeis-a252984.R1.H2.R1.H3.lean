import OMAReductions.R_oeis_a252984_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

open OMA.S_oeis_a252984

theorem OMA.solution : OMA.R_oeis_a252984_R1_H2_R1.H3 := by
  intro k m hm hprefix hnot hdvd
  let s : Set ℕ := {x | 1 ≤ x ∧ x ∉ tab k ∧ ((tab k).sum + x) ∣ (tab k).prod * x}
  have hd : ((tab k).sum + m) ∣ (tab k).prod * m := by
    have hh : ((tab k).sum + m) ∣ (tab k).prod * ((tab k).sum + m) := dvd_mul_left _ _
    rw [mul_add] at hh
    exact (Nat.dvd_add_right hdvd).mp (by simpa [Nat.mul_comm, Nat.add_comm] using hh)
  have hmm : m ∈ s := ⟨hm, hnot, hd⟩
  have hnext : next (tab k) ∈ s := Nat.sInf_mem ⟨m, hmm⟩
  have hle : next (tab k) ≤ m := Nat.sInf_le hmm
  apply le_antisymm hle
  by_contra h
  have hlt : next (tab k) < m := by omega
  exact hnext.2.1 (hprefix _ hnext.1 hlt)
