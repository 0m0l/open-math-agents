import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R12_H2_R2_H1_R1.H2 := by
  intro k N hk B hB hcard
  by_contra! hno
  have hsub :
      {p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B} ⊆ (fun x : ℕ => (x, 0)) '' Set.Icc 1 N := by
    intro p hp
    have hp1 : p.1 ∈ Set.Icc 1 N := by
      have h0 := hp 0 (by omega)
      simp only [zero_mul, add_zero] at h0
      exact hB h0
    have hp2 : p.2 = 0 := by
      by_contra hne
      obtain ⟨i, hi, hnot⟩ := hno p.1 p.2 (Nat.pos_of_ne_zero hne)
      exact hnot (hp i hi)
    refine ⟨p.1, hp1, ?_⟩
    ext <;> simp [hp2]
  have hfin : ((fun x : ℕ => (x, 0)) '' Set.Icc 1 N).Finite :=
    (Set.finite_Icc 1 N).image _
  have h1 :
      {p : ℕ × ℕ | ∀ i < k, p.1 + i * p.2 ∈ B}.ncard ≤
        ((fun x : ℕ => (x, 0)) '' Set.Icc 1 N).ncard :=
    Set.ncard_le_ncard hsub hfin
  have h2 :
      ((fun x : ℕ => (x, 0)) '' Set.Icc 1 N).ncard ≤ (Set.Icc 1 N).ncard :=
    Set.ncard_image_le (Set.finite_Icc 1 N)
  have h3 : (Set.Icc 1 N).ncard = N := by
    rw [← Finset.coe_Icc 1 N, Set.ncard_coe_finset, Nat.card_Icc]
    omega
  omega
