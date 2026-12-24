import OMAReductions.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1

theorem OMA.solution : OMA.R_Erdos386_erdos_386_variants_two_R1_H2_R1_H1_R1.H2 := by
  intro s t a hst hp
  obtain ⟨x, hxt, hxs⟩ := Finset.exists_of_ssubset hst
  have h1 : ∏ p ∈ t, p = (∏ p ∈ t \ s, p) * ∏ p ∈ s, p := (Finset.prod_sdiff hst.subset).symm
  have h2 : x ∣ ∏ p ∈ t \ s, p := Finset.dvd_prod_of_mem _ (Finset.mem_sdiff.mpr ⟨hxt, hxs⟩)
  have h3 : 0 < ∏ p ∈ t \ s, p := Finset.prod_pos fun p hp' => (hp p (Finset.mem_sdiff.mp hp').1).1
  have h4 : a ≤ ∏ p ∈ t \ s, p := (hp x hxt).2.trans (Nat.le_of_dvd h3 h2)
  rw [h1]; exact Nat.mul_le_mul_right _ h4
