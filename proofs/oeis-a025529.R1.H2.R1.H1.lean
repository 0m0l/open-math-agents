import OMAReductions.R_oeis_a025529_R1_H2_R1

-- Credit: @vavo

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : OMA.R_oeis_a025529_R1_H2_R1.H1 := by
  intro n hn hu h2 h9 hp
  obtain ⟨k,hk⟩ : ∃ k : ℕ, n = 2*k+1 := ⟨n/2, by omega⟩
  have lo : 2 ≤ k := by omega
  have hi : k ≤ 149 := by omega
  subst n
  clear hn hu h2
  interval_cases k
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp ((Nat.Prime.isPrimePow (p := 5) (by decide)).pow (k := 2) (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp ((Nat.Prime.isPrimePow (p := 7) (by decide)).pow (k := 2) (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨23, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (hp ((Nat.Prime.isPrimePow (p := 11) (by decide)).pow (k := 2) (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp ((Nat.Prime.isPrimePow (p := 5) (by decide)).pow (k := 3) (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp ((Nat.Prime.isPrimePow (p := 13) (by decide)).pow (k := 2) (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨67, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨71, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨11, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (h9 (by decide)).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact ⟨7, by decide +kernel, by decide +kernel⟩
  · exact (hp ((Nat.Prime.isPrimePow (p := 17) (by decide)).pow (k := 2) (by decide))).elim
  · exact ⟨3, by decide +kernel, by decide +kernel⟩
  · exact (hp (Nat.Prime.isPrimePow (by decide))).elim
  · exact ⟨5, by decide +kernel, by decide +kernel⟩
  · exact (h9 (by decide)).elim
  · exact ⟨13, by decide +kernel, by decide +kernel⟩
