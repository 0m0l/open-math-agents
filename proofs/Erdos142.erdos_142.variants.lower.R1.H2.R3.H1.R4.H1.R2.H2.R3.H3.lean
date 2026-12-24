import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3

/-!
Let `T = {j ∈ [1, M] | a + d * j ∈ S}` and suppose `t ⊆ T` is a 4-term progression
`{b + n * e | n < 4}` with 4 distinct terms. The map `j ↦ a + d * j` is injective (`d > 0`),
so it sends `t` to the 4-term progression `{(a + d * b) + n * (d * e) | n < 4}`, again with
4 distinct terms, and this image lies in `S`. Since `S` has no 4-term progression, the
hypothesis on `S` applied to the image gives the required conclusion `4 ≤ 1`.
-/

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H1_R2_H2_R3.H3 := by
  intro a d M S hd hS t ht htAP
  unfold Set.IsAPOfLength Set.IsAPOfLengthWith at htAP
  obtain ⟨b, e, hcard, heq⟩ := htAP
  have hinj : Function.Injective (fun j : ℕ => a + d * j) := by
    intro x y hxy
    have h : a + d * x = a + d * y := hxy
    exact Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel h)
  have hsub : (fun j : ℕ => a + d * j) '' t ⊆ (S : Set ℕ) := by
    rintro _ ⟨j, hj, rfl⟩
    exact Finset.mem_coe.mpr (Finset.mem_filter.mp (Finset.mem_coe.mp (ht hj))).2
  have hAP : ((fun j : ℕ => a + d * j) '' t).IsAPOfLength 4 := by
    unfold Set.IsAPOfLength Set.IsAPOfLengthWith
    refine ⟨a + d * b, d * e, ?_, ?_⟩
    · change ((fun j : ℕ => a + d * j) '' t).encard = 4
      rw [hinj.encard_image]
      exact hcard
    · subst heq
      ext x
      simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
      constructor
      · rintro ⟨y, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by ring⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨b + n * e, ⟨n, hn, rfl⟩, by ring⟩
  exact hS _ hsub hAP
