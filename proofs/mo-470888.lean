import OMAStatements.S_mo_470888

theorem OMA.solution : type_of% @OMA.S_mo_470888.main := by
  have hchar : ∀ (G : Type) [Group G] (H : Subgroup G),
      FaithfulSMul G (G ⧸ H) ↔ ∀ N : Subgroup G, N.Normal → N ≤ H → N = ⊥ := by
    intro G _ H
    constructor
    · intro hF N hN hNH
      rw [eq_bot_iff]
      intro n hn
      rw [Subgroup.mem_bot]
      apply hF.eq_of_smul_eq_smul (α := G ⧸ H)
      intro x
      induction x using QuotientGroup.induction_on with
      | H g =>
        rw [one_smul]
        change (↑(n * g) : G ⧸ H) = (↑g : G ⧸ H)
        rw [QuotientGroup.eq]
        have hconj : g⁻¹ * n * g ∈ N := by
          simpa [mul_assoc] using hN.conj_mem n hn g⁻¹
        have : (n * g)⁻¹ * g = g⁻¹ * n⁻¹ * g := by group
        rw [this]
        have hinv : g⁻¹ * n⁻¹ * g ∈ N := by
          simpa [mul_assoc] using hN.conj_mem n⁻¹ (N.inv_mem hn) g⁻¹
        exact hNH hinv
    · intro hN
      refine ⟨fun {g₁ g₂} h => ?_⟩
      let K : Subgroup G := (MulAction.toPermHom G (G ⧸ H)).ker
      have hK_norm : K.Normal := MonoidHom.normal_ker _
      have hK_le : K ≤ H := by
        intro k hk
        have hk1 : k • (↑(1 : G) : G ⧸ H) = (↑(1 : G) : G ⧸ H) := by
          have := Equiv.Perm.ext_iff.mp hk (↑(1 : G) : G ⧸ H)
          simpa [MulAction.toPermHom_apply] using this
        change (↑(k * 1) : G ⧸ H) = (↑(1 : G) : G ⧸ H) at hk1
        rw [mul_one, QuotientGroup.eq] at hk1
        simpa using H.inv_mem hk1
      have hK_bot : K = ⊥ := hN K hK_norm hK_le
      have hmem : g₂⁻¹ * g₁ ∈ K := by
        ext x
        simp only [MulAction.toPermHom_apply, MulAction.toPerm_apply, Equiv.Perm.coe_one, id_eq]
        rw [mul_smul, h x, inv_smul_smul]
      rw [hK_bot, Subgroup.mem_bot] at hmem
      exact eq_of_inv_mul_eq_one hmem |>.symm
  refine ⟨hchar, ?_⟩
  refine ⟨Multiplicative (ZMod 4), inferInstance,
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)), ?_, ?_, ?_⟩
  · intro hbot
    have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at h2
    have : (2 : ZMod 4) = 0 := h2
    revert this
    decide
  · intro htop
    have h1 : Multiplicative.ofAdd (1 : ZMod 4) ∈
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := by
      rw [htop]; trivial
    rcases Subgroup.mem_zpowers_iff.mp h1 with ⟨k, hk⟩
    have hk' : k • (2 : ZMod 4) = 1 := hk
    have h2 : (2 : ZMod 4) * (k • (2 : ZMod 4)) = 2 * 1 := congrArg (2 * ·) hk'
    have h0 : (2 : ZMod 4) * (k • (2 : ZMod 4)) = 0 := by
      rw [mul_smul_comm]
      have : (2 : ZMod 4) * 2 = 0 := by decide
      rw [this, smul_zero]
    rw [h0] at h2
    revert h2
    decide
  · rw [hchar]
    intro h
    have hbot := h (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)))
      (Subgroup.normal_of_isMulCommutative _) le_rfl
    have h2 : Multiplicative.ofAdd (2 : ZMod 4) ∈
        Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) := Subgroup.mem_zpowers _
    rw [hbot, Subgroup.mem_bot] at h2
    have : (2 : ZMod 4) = 0 := h2
    revert this
    decide
