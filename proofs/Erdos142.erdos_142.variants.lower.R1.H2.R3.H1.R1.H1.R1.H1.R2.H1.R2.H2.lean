import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R1_H1_R1_H1_R2_H1_R2.H2 := by
  intro k N hk S hS hno
  have hfree : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht hlen
    exfalso
    rcases hlen with ⟨a, d, hcard, hset⟩
    have hd : 0 < d := by
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · have hsub : t = ∅ ∨ t = {a} := Set.subset_singleton_iff_eq.mp (by
          intro x hx
          rw [hset] at hx
          rcases hx with ⟨n, _, rfl⟩
          simp)
        rcases hsub with rfl | rfl
        · simp at hcard
          have h0 : k = 0 := by exact_mod_cast hcard.symm
          omega
        · simp at hcard
          have hle' : k ≤ 1 := by exact_mod_cast hcard.symm.le
          omega
      · exact hd
    apply hno
    refine ⟨a, d, hd, fun i hi => ?_⟩
    apply ht
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
  apply le_csSup
  · refine ⟨N, ?_⟩
    rintro m ⟨T, hT, _, rfl⟩
    exact (Finset.card_mono hT).trans_eq (Nat.card_Icc 1 N)
  · exact ⟨S, hS, hfree, rfl⟩
