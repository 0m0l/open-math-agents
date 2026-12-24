import OMAReductions.R_Erdos886_erdos_886_R2_H2_R1

-- Step Erdos886.erdos_886.R2.H2.R1.H1: hypothesis H1 of reduction Erdos886.erdos_886.R2.H2.R1
-- Credit: @survexman
-- H1 := ∀ (k : ℕ) (x : Fin k → ℕ) (S T : Finset (Fin k)),     S.card = T.card → S ≠ T → ∀ G L u v : ℕ, u * L = v * G →     (∀ i ∈ S, x i ∣ L) → (∀ j ∉ S, G ∣ x j) →     u * (∏ i ∈ S, x i) ∣ v^k * (∏ j ∈ T, x j)

/- Split both products along S \ T, T \ S and S ∩ T. With m = |S \ T| = |T \ S| ≥ 1:
u · ∏_{S\T} x ∣ u · L^m ∣ (u L)^m = (v G)^m ∣ v^k · ∏_{T\S} x. -/
theorem OMA.solution : OMA.R_Erdos886_erdos_886_R2_H2_R1.H1 := by
  unfold OMA.R_Erdos886_erdos_886_R2_H2_R1.H1
  intro k x S T hc hne G L u v huv hS hG
  have hS' : ∏ i ∈ S, x i = (∏ i ∈ S \ T, x i) * ∏ i ∈ S ∩ T, x i := by
    rw [← Finset.prod_union (Finset.disjoint_sdiff_inter S T), Finset.sdiff_union_inter]
  have hT' : ∏ j ∈ T, x j = (∏ j ∈ T \ S, x j) * ∏ j ∈ S ∩ T, x j := by
    rw [Finset.inter_comm, ← Finset.prod_union (Finset.disjoint_sdiff_inter T S),
      Finset.sdiff_union_inter]
  obtain ⟨m, hmdef⟩ : ∃ m, (S \ T).card = m := ⟨_, rfl⟩
  have hm : (T \ S).card = m := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hm1 : 1 ≤ m := by
    by_contra h
    have h0 : S \ T = ∅ := Finset.card_eq_zero.mp (by omega)
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp h0
    exact hne (Finset.eq_of_subset_of_card_le hsub (by omega))
  have hmk : m ≤ k := by
    calc m = (S \ T).card := hmdef.symm
    _ ≤ S.card := Finset.card_le_card Finset.sdiff_subset
    _ ≤ k := by simpa using Finset.card_le_univ S
  have hA : ∏ i ∈ S \ T, x i ∣ L ^ m := by
    rw [← hmdef, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun i hi => hS i (Finset.mem_sdiff.mp hi).1)
  have hB : G ^ m ∣ ∏ j ∈ T \ S, x j := by
    rw [← hm, ← Finset.prod_const]
    exact Finset.prod_dvd_prod_of_dvd _ _ (fun j hj => hG j (Finset.mem_sdiff.mp hj).2)
  have key : u * L ^ m ∣ v ^ m * G ^ m := by
    rw [← mul_pow, ← huv, mul_pow]
    exact mul_dvd_mul_right (dvd_pow_self u (by omega)) _
  rw [hS', hT', ← mul_assoc, ← mul_assoc]
  apply mul_dvd_mul_right
  calc u * ∏ i ∈ S \ T, x i ∣ u * L ^ m := mul_dvd_mul_left u hA
  _ ∣ v ^ m * G ^ m := key
  _ ∣ v ^ k * ∏ j ∈ T \ S, x j := mul_dvd_mul (pow_dvd_pow v hmk) hB
