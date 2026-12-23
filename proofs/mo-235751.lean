import OMAStatements.S_mo_235751

section

private lemma top_lowerCentralSeries_prod_eq_bot {G H : Type*} [Group G] [Group H]
    (k : ℕ) :
    (⊤ : Subgroup (G × H)).lowerCentralSeries k = ⊥ ↔
      (⊤ : Subgroup G).lowerCentralSeries k = ⊥ ∧ (⊤ : Subgroup H).lowerCentralSeries k = ⊥ := by
  have htop1 : (⊤ : Subgroup (G × H)).map (MonoidHom.fst G H) = ⊤ :=
    Subgroup.map_top_of_surjective _ Prod.fst_surjective
  have htop2 : (⊤ : Subgroup (G × H)).map (MonoidHom.snd G H) = ⊤ :=
    Subgroup.map_top_of_surjective _ Prod.snd_surjective
  have hmap1 : ((⊤ : Subgroup (G × H)).lowerCentralSeries k).map (MonoidHom.fst G H) =
      (⊤ : Subgroup G).lowerCentralSeries k := by
    rw [Subgroup.map_lowerCentralSeries, htop1]
  have hmap2 : ((⊤ : Subgroup (G × H)).lowerCentralSeries k).map (MonoidHom.snd G H) =
      (⊤ : Subgroup H).lowerCentralSeries k := by
    rw [Subgroup.map_lowerCentralSeries, htop2]
  constructor
  · intro h
    rw [h, Subgroup.map_bot] at hmap1 hmap2
    exact ⟨hmap1.symm, hmap2.symm⟩
  · rintro ⟨hG, hH⟩
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hx1 : x.1 ∈ (⊤ : Subgroup G).lowerCentralSeries k := by
      rw [← hmap1]
      exact ⟨x, hx, rfl⟩
    have hx2 : x.2 ∈ (⊤ : Subgroup H).lowerCentralSeries k := by
      rw [← hmap2]
      exact ⟨x, hx, rfl⟩
    rw [hG, Subgroup.mem_bot] at hx1
    rw [hH, Subgroup.mem_bot] at hx2
    exact Prod.ext hx1 hx2

theorem OMA.solution : type_of% @OMA.S_mo_235751.main := by
  intro p n hp G _ _ _ _ hcard
  have hcard_prod : Nat.card (G × Multiplicative (ZMod p)) = p ^ (n + 1) := by
    rw [Nat.card_prod, hcard, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card, pow_succ]
  have hclass :
      Group.nilpotencyClass (G × Multiplicative (ZMod p)) = Group.nilpotencyClass G := by
    have hH_le : Group.nilpotencyClass (Multiplicative (ZMod p)) ≤ 1 := by
      rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
        Subgroup.lowerCentralSeries_succ, Subgroup.lowerCentralSeries_zero, ← le_bot_iff]
      exact Subgroup.commutator_le.mpr (fun a _ b _ => by
        simp [commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm a b)])
    have hG_pos : 1 ≤ Group.nilpotencyClass G := by
      by_contra h
      have h0 : Group.nilpotencyClass G = 0 := by omega
      have hbot : (⊤ : Subgroup G).lowerCentralSeries 0 = ⊥ :=
        (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr h0.le
      rw [Subgroup.lowerCentralSeries_zero] at hbot
      obtain ⟨g, hg⟩ := exists_ne (1 : G)
      have : g ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_top g
      exact hg (Subgroup.mem_bot.mp this)
    apply le_antisymm
    · rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
        top_lowerCentralSeries_prod_eq_bot]
      refine ⟨(Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr le_rfl,
        (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr (hH_le.trans hG_pos)⟩
    · rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
      have hprod :
          (⊤ : Subgroup (G × Multiplicative (ZMod p))).lowerCentralSeries
            (Group.nilpotencyClass (G × Multiplicative (ZMod p))) = ⊥ :=
        (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le).mpr le_rfl
      exact ((top_lowerCentralSeries_prod_eq_bot _).mp hprod).1
  refine ⟨hcard_prod, hclass, ?_⟩
  rw [hclass]
  ring

end
