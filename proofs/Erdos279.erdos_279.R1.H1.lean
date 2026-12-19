import OMAReductions.R_Erdos279_erdos_279_R1

-- Credit: @Oceanswave
/-! Residue normalization `a p = b p % p` and Euclidean quotient elimination bridge
(`Erdos279.erdos_279.R1.H1`). -/

theorem OMA.solution : OMA.R_Erdos279_erdos_279_R1.H1 := by
  intro h2 k hk
  obtain ⟨b, N, hN⟩ := h2 k hk
  refine ⟨fun p => b p % p, N, fun p hp => Nat.mod_lt (b p) hp.pos, fun n hn => ?_⟩
  obtain ⟨p, hp, hkp, hmod⟩ := hN n hn
  refine ⟨p, n / p, ?_, hp, ?_⟩
  · exact (Nat.le_div_iff_mul_le hp.pos).mpr hkp
  · dsimp only
    rw [← hmod, mul_comm (n / p) p, Nat.mod_add_div]
