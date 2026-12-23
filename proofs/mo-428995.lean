import OMAStatements.S_mo_428995

-- Credit: @menelikbaye-digitalmethod

open OMA.S_mo_428995

private theorem miss_add_hit {P G : Type} [Fintype P] [Fintype G] [AddCommGroup G]
    (i : P → G) : misses i + classFraction i = 1 := by
  classical
  let H := doubles G
  let q := QuotientAddGroup.mk' H
  let hit := Finset.univ.image (fun p => q (i p))
  let missed := Finset.univ.filter (fun t : G => ¬ ∃ (p : P) (d : G), i p = 2 • d + t)
  let e : G ≃ (G ⧸ H) × H := AddSubgroup.addGroupEquivQuotientProdAddSubgroup
  have first (a : G) : (e a).1 = q a := rfl
  have hit_iff (t : G) : q t ∈ hit ↔ ∃ (p : P) (d : G), i p = 2 • d + t := by
    simp only [hit, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp⟩
      have mem : i p - t ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp hp
      obtain ⟨d, hd⟩ := mem
      exact ⟨p, d, sub_eq_iff_eq_add.mp hd.symm⟩
    · rintro ⟨p, d, hd⟩
      exact ⟨p, QuotientAddGroup.eq_iff_sub_mem.mpr ⟨d, (eq_sub_iff_add_eq.mpr hd.symm)⟩⟩
  have map_eq : missed.map e.toEmbedding = hitᶜ ×ˢ (Finset.univ : Finset H) := by
    ext z
    obtain ⟨a, rfl⟩ := e.surjective z
    simp [missed, first, hit_iff]
  have mc : missed.card = hitᶜ.card * Fintype.card H := by
    simpa using congrArg Finset.card map_eq
  have gc : Fintype.card G = Fintype.card (G ⧸ H) * Fintype.card H := by
    simpa using Fintype.card_congr e
  have hc : (hitᶜ.card : ℚ) + hit.card = Fintype.card (G ⧸ H) := by
    exact_mod_cast hit.card_compl_add_card
  have total : (missed.card : ℚ) / Fintype.card G + (hit.card : ℚ) / Fintype.card (G ⧸ H) = 1 := by
    rw [mc, gc]
    push_cast
    have hH : (Fintype.card H : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hQ : (Fintype.card (G ⧸ H) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp
    linear_combination hc
  convert total using 1
  unfold misses classFraction
  dsimp only [missed, hit, q, H]
  congr!

theorem OMA.solution : type_of% @OMA.S_mo_428995.main := by
  classical
  intro F _ _ n _ _ _ J _ _ i _
  have h := Finset.sum_congr (s₁ := (Finset.univ : Finset (Family F n))) rfl
    (fun f _ => miss_add_hit (i f))
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at h
  have hF : (Fintype.card (Family F n) : ℚ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp
  linarith
