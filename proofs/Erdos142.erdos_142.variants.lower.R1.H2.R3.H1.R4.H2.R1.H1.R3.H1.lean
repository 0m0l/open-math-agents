import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R3.H1 := by
  intro k N S hk hsub hfree
  rcases eq_or_ne N 0 with rfl | hN0
  · simp [show S = ∅ by simpa using hsub]
  have hM : k * ((N - 1) / k + 1) ≤ N + k - 1 := by
    have := Nat.mul_div_le (N - 1) k
    rw [mul_add, mul_one]
    omega
  have hblk (q : ℕ) : (S.filter (fun x => (x - 1) / k = q)).card ≤ k - 1 := by
    by_contra hgt
    set B := S.filter (fun x => (x - 1) / k = q)
    set I := (Finset.range k).image (fun n => q * k + 1 + n)
    have hIcard : I.card = k := by
      simp [I, Finset.card_image_of_injective _ (add_right_injective _)]
    have hBI : B ⊆ I := by
      intro x hx
      have hxf := Finset.mem_filter.mp hx
      have h1 := Nat.div_add_mod (x - 1) k
      have h2 := Nat.mod_lt (x - 1) (show 0 < k by omega)
      rw [hxf.2] at h1
      have := Finset.mem_Icc.mp (hsub hxf.1)
      exact Finset.mem_image.2 ⟨(x - 1) % k, Finset.mem_range.2 h2, by rw [mul_comm] at h1; omega⟩
    have hBeq : B = I := Finset.eq_of_subset_of_card_le hBI (by omega)
    have := hfree I (by rw [← hBeq]; exact Finset.coe_subset.2 (Finset.filter_subset _ _))
      ⟨q * k + 1, 1, by simp [hIcard], by ext x; simp [I]⟩
    exact (by exact_mod_cast hk.trans' (by omega) : (1 : ℕ∞) < k).not_ge this
  have hcard : S.card ≤ (k - 1) * ((N - 1) / k + 1) :=
    (Finset.card_le_mul_card_image S (k - 1) fun q _ => hblk q).trans (Nat.mul_le_mul_left _
      ((Finset.card_le_card (Finset.image_subset_iff.2 fun x hx => Finset.mem_range.2 (by
        have := Finset.mem_Icc.mp (hsub hx)
        have : (x - 1) / k ≤ (N - 1) / k := Nat.div_le_div_right (by omega)
        omega))).trans_eq (Finset.card_range _)))
  nlinarith [Nat.mul_le_mul_left k hcard, Nat.mul_le_mul_left (k - 1) hM]
