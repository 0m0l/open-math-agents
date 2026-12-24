import OMAReductions.R_Erdos30_erdos_30_variants_O_one_R2_H1_R2

theorem OMA.solution : OMA.R_Erdos30_erdos_30_variants_O_one_R2_H1_R2.H1 := by
  classical
  intro p r hp hr
  have hr0 : r ≠ 0 := by omega
  have h2r : 2 * r ≠ 0 := by omega
  -- Embed the field of order p^r into its quadratic extension.
  obtain ⟨i⟩ : Nonempty (GaloisField p r →ₐ[ZMod p] GaloisField p (2 * r)) := by
    apply FiniteField.nonempty_algHom_of_finrank_dvd
    rw [GaloisField.finrank p hr0, GaloisField.finrank p h2r]
    exact dvd_mul_left _ _
  -- The p-Frobenius has order 2r, so its r-th power moves some a.
  obtain ⟨a, ha⟩ : ∃ a : GaloisField p (2 * r), a ^ (p ^ r) ≠ a := by
    by_contra! h
    have hd : 2 * r ∣ r := by
      rw [← GaloisField.finrank p h2r, ← FiniteField.orderOf_frobeniusAlgHom,
        orderOf_dvd_iff_pow_eq_one]
      apply DFunLike.ext
      intro x
      rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate, ZMod.card,
        AlgHom.one_apply]
      exact h x
    have := Nat.le_of_dvd (by omega : 0 < r) hd
    omega
  letI := Fintype.ofFinite (GaloisField p r)
  have hc : Fintype.card (GaloisField p r) = p ^ r := by
    rw [Fintype.card_eq_nat_card, GaloisField.card p r hr0]
  -- Translating the embedded field by a preserves the Frobenius difference.
  refine ⟨a ^ (p ^ r) - a, sub_ne_zero.mpr ha, Finset.univ.image (fun y ↦ i y + a), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn, Finset.card_univ, hc]
    intro y _ z _ h
    exact i.injective (add_right_cancel h)
  · intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    have hy : y ^ (p ^ r) = y := by rw [← hc, FiniteField.pow_card]
    rw [add_pow_char_pow, ← map_pow, hy, add_assoc, add_sub_cancel]
