import OMAStatements.S_mo_420581

theorem OMA.solution : type_of% @OMA.S_mo_420581.main := by
  intro F _ _
  classical
  have hcard : Fintype.card Fˣ = Fintype.card F - 1 := Fintype.card_units F
  have hiff : ∀ g : Fˣ, (∀ x : Fˣ, ∃ k : ℕ, g ^ k = x) ↔ orderOf g = Fintype.card F - 1 := by
    intro g
    rw [← hcard]
    constructor
    · intro hgen
      have htop : Subgroup.zpowers g = ⊤ := by
        rw [eq_top_iff]
        intro x _
        obtain ⟨k, rfl⟩ := hgen x
        exact ⟨(k : ℤ), by simp⟩
      rw [← Nat.card_zpowers, htop, Subgroup.card_top, Nat.card_eq_fintype_card]
    · intro hord x
      have hcard_z : Nat.card (Subgroup.zpowers g) = Fintype.card Fˣ := by
        rw [Nat.card_zpowers, hord]
      have htop : Subgroup.zpowers g = ⊤ := by
        apply Subgroup.eq_top_of_card_eq
        rw [hcard_z, Nat.card_eq_fintype_card]
      have hx : x ∈ Subgroup.zpowers g := by rw [htop]; trivial
      obtain ⟨m, rfl⟩ := hx
      have hpos : 0 < orderOf g := orderOf_pos g
      dsimp only
      cases m with
      | ofNat n =>
        exact ⟨n, by simp⟩
      | negSucc n =>
        refine ⟨(orderOf g - 1) * (n + 1), ?_⟩
        have hinv : g⁻¹ = g ^ (orderOf g - 1) := by
          apply inv_eq_of_mul_eq_one_right
          rw [← pow_succ', Nat.sub_add_cancel hpos, pow_orderOf_eq_one]
        rw [pow_mul, ← hinv, inv_pow, zpow_negSucc]
  constructor
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    refine ⟨g, (hiff g).mpr ?_⟩
    rw [← hcard, ← Nat.card_eq_fintype_card]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  · exact hiff
