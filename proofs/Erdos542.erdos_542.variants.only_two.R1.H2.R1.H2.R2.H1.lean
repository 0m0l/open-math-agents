import OMAReductions.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2

/-- In an all-odd family the largest power of two at most n/2 contradicts saturation. -/
theorem OMA.solution : OMA.R_Erdos542_erdos_542_variants_only_two_R1_H2_R1_H2_R2.H1 := by
  intro n C hC _ hw _ _ hsaturated hodd
  obtain ⟨a, ha, ha2⟩ := hw
  have ha6 : 6 ≤ a := (Finset.mem_Icc.mp (hC ha)).1
  have hn : 36 ≤ n := (Nat.mul_le_mul ha6 ha6).trans ha2
  let t := (n / 2).log2
  have hlo : 2 ^ t ≤ n / 2 := Nat.log2_self_le (by omega)
  have hhi : n / 2 < 2 ^ t * 2 := by
    simpa only [t, pow_succ] using (Nat.lt_log2_self (n := n / 2))
  have hlarge : 6 ≤ 2 ^ t := by omega
  have ht : t ≠ 0 := by
    intro h
    simp [h] at hlarge
  have hd : 2 ∣ 2 ^ t := dvd_pow_self 2 ht
  have hnew : 2 ^ t ∉ C := fun h => hodd _ h hd
  obtain ⟨c, hc, hsmall⟩ := hsaturated (2 ^ t) (Finset.mem_Icc.mpr ⟨hlarge, hlo⟩) hnew
  have hc6 : 6 ≤ c := (Finset.mem_Icc.mp (hC hc)).1
  have hcop : Nat.Coprime (2 ^ t) c :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr (hodd c hc)).pow_left t
  rw [hcop.lcm_eq_mul] at hsmall
  have hmul := Nat.mul_le_mul_left (2 ^ t) hc6
  omega
