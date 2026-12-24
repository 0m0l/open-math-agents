import OMAStatements.S_mo_265824

open Subgroup Equiv

private lemma inn_normal (G : Type) [Group G] :
    (MonoidHom.range (MulAut.conj : G →* MulAut G)).Normal := by
  constructor
  rintro _ ⟨g, rfl⟩ φ
  refine ⟨φ g, ?_⟩
  ext x
  simp [MulAut.conj_apply]

private lemma mulEquiv_of_card_two (G₁ G₂ : Type) [Group G₁] [Group G₂]
    [Fintype G₁] [Fintype G₂]
    (h₁ : Fintype.card G₁ = 2) (h₂ : Fintype.card G₂ = 2) :
    Nonempty (G₁ ≃* G₂) := by
  classical
  have hn1 : ∃ a : G₁, a ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton G₁ := ⟨fun x y => by rw [h x, h y]⟩
    have := (@Fintype.card_le_one_iff_subsingleton G₁ _).mpr hsub
    omega
  have hn2 : ∃ b : G₂, b ≠ 1 := by
    by_contra h
    push Not at h
    have hsub : Subsingleton G₂ := ⟨fun x y => by rw [h x, h y]⟩
    have := (@Fintype.card_le_one_iff_subsingleton G₂ _).mpr hsub
    omega
  obtain ⟨a, ha⟩ := hn1
  obtain ⟨b, hb⟩ := hn2
  have hall1 : ∀ x : G₁, x = 1 ∨ x = a := by
    intro x
    by_contra hx
    push Not at hx
    have hsub : ({1, a, x} : Finset G₁).card ≤ Fintype.card G₁ := Finset.card_le_univ _
    have h3 : ({1, a, x} : Finset G₁).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hx.2.symm]
      · simp [ha.symm, hx.1.symm]
    omega
  have hall2 : ∀ y : G₂, y = 1 ∨ y = b := by
    intro y
    by_contra hy
    push Not at hy
    have hsub : ({1, b, y} : Finset G₂).card ≤ Fintype.card G₂ := Finset.card_le_univ _
    have h3 : ({1, b, y} : Finset G₂).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hy.2.symm]
      · simp [hb.symm, hy.1.symm]
    omega
  have ha2 : a * a = 1 := by
    rcases hall1 (a * a) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one a).symm)) ha
  have hb2 : b * b = 1 := by
    rcases hall2 (b * b) with h | h
    · exact h
    · exact absurd (mul_left_cancel (h.trans (mul_one b).symm)) hb
  refine ⟨{
    toFun := fun x => if x = 1 then 1 else b
    invFun := fun y => if y = 1 then 1 else a
    left_inv := fun x => by
      rcases hall1 x with rfl | rfl <;> simp [ha, hb]
    right_inv := fun y => by
      rcases hall2 y with rfl | rfl <;> simp [ha, hb]
    map_mul' := fun x y => by
      rcases hall1 x with rfl | rfl <;> rcases hall1 y with rfl | rfl <;>
        simp [ha, ha2, hb2]
  }⟩

private lemma isSimpleGroup_zmod3 : IsSimpleGroup (Multiplicative (ZMod 3)) := by
  refine ⟨fun N _ => ?_⟩
  classical
  have h3card : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
  have hdvd : Fintype.card N ∣ 3 := by
    have := Subgroup.card_subgroup_dvd_card N
    rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h3card] at this
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hdvd with h1 | h3
  · left
    rw [Subgroup.eq_bot_iff_forall]
    intro x hx
    have hsub : Subsingleton N := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    exact congrArg Subtype.val (@Subsingleton.elim N hsub ⟨x, hx⟩ 1)
  · right
    have hcard : Nat.card N = Nat.card (Multiplicative (ZMod 3)) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, h3, h3card]
    exact Subgroup.eq_top_of_card_eq N hcard

private lemma card_out_zmod3 :
    letI := inn_normal (Multiplicative (ZMod 3))
    Fintype.card (MulAut (Multiplicative (ZMod 3)) ⧸
      MonoidHom.range (MulAut.conj : Multiplicative (ZMod 3) →* MulAut (Multiplicative (ZMod 3)))) = 2 := by
  classical
  letI := inn_normal (Multiplicative (ZMod 3))
  have hinn : MonoidHom.range (MulAut.conj : Multiplicative (ZMod 3) →*
      MulAut (Multiplicative (ZMod 3))) = ⊥ := by
    rw [Subgroup.eq_bot_iff_forall]
    rintro _ ⟨g, rfl⟩
    ext x
    simp [MulAut.conj_apply]
  have hinn1 : Nat.card (MonoidHom.range (MulAut.conj : Multiplicative (ZMod 3) →*
      MulAut (Multiplicative (ZMod 3)))) = 1 := by
    rw [hinn, Subgroup.card_bot]
  have hq : Fintype.card (MulAut (Multiplicative (ZMod 3)) ⧸
      MonoidHom.range (MulAut.conj : Multiplicative (ZMod 3) →*
        MulAut (Multiplicative (ZMod 3)))) =
      Fintype.card (MulAut (Multiplicative (ZMod 3))) := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
      (MonoidHom.range (MulAut.conj : Multiplicative (ZMod 3) →*
        MulAut (Multiplicative (ZMod 3))))
    rw [hinn1, mul_one, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at hlag
    exact hlag.symm
  rw [hq]
  let invAut : MulAut (Multiplicative (ZMod 3)) := {
    toFun := fun x => x⁻¹
    invFun := fun x => x⁻¹
    left_inv := inv_inv
    right_inv := inv_inv
    map_mul' := fun x y => by rw [mul_inv_rev, mul_comm]
  }
  have hne : invAut ≠ 1 := by
    intro h
    have := congrArg (fun f => f (Multiplicative.ofAdd (1 : ZMod 3))) h
    revert this
    decide
  have hall : ∀ φ : MulAut (Multiplicative (ZMod 3)), φ = 1 ∨ φ = invAut := by
    intro φ
    have h1 : φ (Multiplicative.ofAdd (1 : ZMod 3)) ≠ 1 := by
      intro h
      have := φ.injective (h.trans (map_one φ).symm)
      revert this
      decide
    have hcases : φ (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (1 : ZMod 3) ∨
        φ (Multiplicative.ofAdd (1 : ZMod 3)) = Multiplicative.ofAdd (2 : ZMod 3) := by
      have hy : ∀ y : Multiplicative (ZMod 3), y = 1 ∨
          y = Multiplicative.ofAdd (1 : ZMod 3) ∨
          y = Multiplicative.ofAdd (2 : ZMod 3) := by decide
      rcases hy (φ (Multiplicative.ofAdd (1 : ZMod 3))) with h | h | h
      · exact absurd h h1
      · exact Or.inl h
      · exact Or.inr h
    rcases hcases with h | h
    · left
      apply MulEquiv.ext
      intro x
      have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨
          x = Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) := by
        revert x; decide
      rcases hx with rfl | rfl | rfl
      · exact map_one φ
      · exact h
      · rw [map_mul, h]; rfl
    · right
      apply MulEquiv.ext
      intro x
      have hx : x = 1 ∨ x = Multiplicative.ofAdd (1 : ZMod 3) ∨
          x = Multiplicative.ofAdd (1 : ZMod 3) * Multiplicative.ofAdd (1 : ZMod 3) := by
        revert x; decide
      rcases hx with rfl | rfl | rfl
      · exact map_one φ
      · exact h
      · rw [map_mul, h]; decide
  have huniv : (Finset.univ : Finset (MulAut (Multiplicative (ZMod 3)))) = {1, invAut} := by
    ext φ
    simp [hall φ]
  rw [← Finset.card_univ, huniv, Finset.card_pair hne.symm]

set_option maxRecDepth 20000 in
private lemma perm5_eq_one_of_comm_3cycles (σ : Perm (Fin 5))
    (h1 : σ * (swap 0 1 * swap 1 2) * σ⁻¹ = swap 0 1 * swap 1 2)
    (h2 : σ * (swap 0 1 * swap 1 3) * σ⁻¹ = swap 0 1 * swap 1 3)
    (h3 : σ * (swap 0 1 * swap 1 4) * σ⁻¹ = swap 0 1 * swap 1 4) : σ = 1 := by
  revert σ h1 h2 h3
  decide

set_option maxRecDepth 20000 in
private lemma v4_mem_cases (x : Perm (Fin 5))
    (hx : Perm.sign x = 1) (hx0 : x 0 = 0) (hx2 : x * x = 1) :
    x = 1 ∨ x = swap 1 2 * swap 3 4 ∨ x = swap 1 3 * swap 2 4 ∨ x = swap 1 4 * swap 2 3 := by
  revert x hx hx0 hx2
  decide

private lemma v4_mul_sq_eq_one (x y : Perm (Fin 5))
    (hx : Perm.sign x = 1) (hy : Perm.sign y = 1)
    (hx0 : x 0 = 0) (hy0 : y 0 = 0)
    (hx2 : x * x = 1) (hy2 : y * y = 1) : (x * y) * (x * y) = 1 := by
  rcases v4_mem_cases x hx hx0 hx2 with rfl | rfl | rfl | rfl <;>
    rcases v4_mem_cases y hy hy0 hy2 with rfl | rfl | rfl | rfl <;>
    decide

private lemma card_out_A5 :
    letI := inn_normal (alternatingGroup (Fin 5))
    Fintype.card (MulAut (alternatingGroup (Fin 5)) ⧸
      MonoidHom.range (MulAut.conj : alternatingGroup (Fin 5) →*
        MulAut (alternatingGroup (Fin 5)))) = 2 := by
  let G := alternatingGroup (Fin 5)
  have hGcard : Fintype.card G = 60 := by decide
  have hV4_filter : (Finset.univ.filter (fun g : G => g.1 0 = 0 ∧ g.1 * g.1 = 1)).card = 4 := by
    decide
  have hstab_filter : (Finset.univ.filter (fun g : G => g.1 0 = 0)).card = 12 := by
    decide
  classical
  letI := inn_normal G
  haveI : IsSimpleGroup G := alternatingGroup.isSimpleGroup (by simp)
  -- 1. MulAut.conj : G →* MulAut G is injective
  have hconj_inj : Function.Injective (MulAut.conj : G →* MulAut G) := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker (MulAut.conj : G →* MulAut G)) with h | h
    · exact h
    · exfalso
      have hcomm : ∀ x y : G, x * y = y * x := by
        intro x y
        have hx : x ∈ (MulAut.conj : G →* MulAut G).ker := h ▸ Subgroup.mem_top x
        rw [MonoidHom.mem_ker] at hx
        have := congrArg (fun f => f y) hx
        simp [MulAut.conj_apply] at this
        exact eq_mul_of_mul_inv_eq this
      let s : G := ⟨c[0, 1, 2], by rw [Perm.mem_alternatingGroup]; decide⟩
      let t : G := ⟨c[0, 1, 3], by rw [Perm.mem_alternatingGroup]; decide⟩
      have := congrArg Subtype.val (hcomm s t)
      revert this
      decide
  have hInnCard : Fintype.card (MonoidHom.range (MulAut.conj : G →* MulAut G)) = 60 := by
    have heq := Nat.card_range_of_injective hconj_inj
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hGcard] at heq
    exact heq
  -- 2. Lower bound: S_5 embeds into MulAut G by conjugation, so |MulAut G| ≥ 120
  let conjS5 : Perm (Fin 5) →* MulAut G := {
    toFun := fun σ => {
      toFun := fun g => ⟨σ * g.1 * σ⁻¹, by
        rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Perm.mem_alternatingGroup.mp g.2, mul_one, mul_inv_cancel]⟩
      invFun := fun g => ⟨σ⁻¹ * g.1 * σ, by
        rw [Perm.mem_alternatingGroup, map_mul, map_mul, map_inv,
          Perm.mem_alternatingGroup.mp g.2, mul_one, inv_mul_cancel]⟩
      left_inv := fun g => by ext; simp [mul_assoc]
      right_inv := fun g => by ext; simp [mul_assoc]
      map_mul' := fun g h => by ext; simp [mul_assoc]
    }
    map_one' := by ext g; simp
    map_mul' := fun σ τ => by ext g; simp [mul_assoc]
  }
  have hconjS5_inj : Function.Injective conjS5 := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro σ hσ
    rw [MonoidHom.mem_ker] at hσ
    have hfix : ∀ g : G, σ * g.1 * σ⁻¹ = g.1 := fun g =>
      congrArg Subtype.val (congrArg (fun f => f g) hσ)
    have h1 : ∀ a b c : Fin 5, a ≠ b → b ≠ c → a ≠ c →
        σ * (swap a b * swap b c) * σ⁻¹ = swap a b * swap b c := by
      intro a b c hab hbc hac
      have heven : swap a b * swap b c ∈ alternatingGroup (Fin 5) := by
        rw [Perm.mem_alternatingGroup, map_mul, Perm.sign_swap hab, Perm.sign_swap hbc]
        rfl
      exact hfix ⟨swap a b * swap b c, heven⟩
    exact perm5_eq_one_of_comm_3cycles σ
      (h1 0 1 2 (by decide) (by decide) (by decide))
      (h1 0 1 3 (by decide) (by decide) (by decide))
      (h1 0 1 4 (by decide) (by decide) (by decide))
  have hAutGe : 120 ≤ Fintype.card (MulAut G) := by
    have hle := Fintype.card_le_of_injective conjS5 hconjS5_inj
    have hS5 : Fintype.card (Perm (Fin 5)) = 120 := by
      rw [Fintype.card_perm, Fintype.card_fin]
      decide
    omega
  -- 3. Upper bound: MulAut G acts faithfully on Sylow 2 G, and |Sylow 2 G| = 5
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hSylowCard : Nat.card (Sylow 2 G) = 5 := by
    have hmod : Nat.card (Sylow 2 G) % 2 = 1 := card_sylow_modEq_one 2 G
    have hGnat : Nat.card G = 60 := by rw [Nat.card_eq_fintype_card, hGcard]
    have hdvd : Nat.card (Sylow 2 G) ∣ 15 := by
      obtain ⟨P_any⟩ := (inferInstance : Nonempty (Sylow 2 G))
      have h1 : Nat.card (Sylow 2 G) ∣ 60 := by
        have horb : MulAction.orbit G P_any = Set.univ := by
          ext Q
          simp [MulAction.mem_orbit_iff]
        have hmul := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G P_any
        have h2 : Fintype.card (MulAction.orbit G P_any) = Fintype.card (Sylow 2 G) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, horb,
            Nat.card_coe_set_eq, Set.ncard_univ]
        rw [h2, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hGcard] at hmul
        exact ⟨Nat.card (MulAction.stabilizer G P_any), hmul.symm⟩
      have hcop : Nat.Coprime (Nat.card (Sylow 2 G)) 4 := by
        rw [Nat.coprime_comm]
        have hcop2 : Nat.Coprime 2 (Nat.card (Sylow 2 G)) := by
          rw [Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 2)]
          omega
        exact hcop2.pow_left 2
      exact hcop.dvd_of_dvd_mul_left (by simpa using h1)
    have hne1 : Nat.card (Sylow 2 G) ≠ 1 := by
      intro h1
      obtain ⟨hsub, ⟨P⟩⟩ := Nat.card_eq_one_iff_unique.mp h1
      have hPnorm : (P : Subgroup G).Normal := P.normal_of_subsingleton
      have hPcard : Nat.card P = 4 := by
        have h1 := P.card_eq_multiplicity
        rw [hGnat] at h1
        have h2 : (60 : ℕ).factorization 2 = 2 := by
          have : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
          rw [this, Nat.factorization_mul (by norm_num) (by norm_num),
            Finsupp.add_apply, Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
        rw [h2] at h1
        simpa using h1
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ hPnorm with hbot | htop
      · rw [hbot] at hPcard
        simp at hPcard
      · rw [htop, Subgroup.card_top, hGnat] at hPcard
        omega
    let stab0 : Subgroup G := {
      carrier := {g | g.1 0 = 0}
      one_mem' := rfl
      mul_mem' := fun {a b} ha hb => by change a.1 (b.1 0) = 0; rw [hb, ha]
      inv_mem' := fun {a} ha => by
        change a.1⁻¹ 0 = 0
        exact Perm.inv_eq_iff_eq.mpr ha.symm
    }
    let V4 : Subgroup G := {
      carrier := {g | g.1 0 = 0 ∧ g.1 * g.1 = 1}
      one_mem' := ⟨rfl, mul_one 1⟩
      mul_mem' := by
        intro a b ha hb
        refine ⟨by change a.1 (b.1 0) = 0; rw [hb.1, ha.1], ?_⟩
        exact v4_mul_sq_eq_one a.1 b.1 (Perm.mem_alternatingGroup.mp a.2)
          (Perm.mem_alternatingGroup.mp b.2) ha.1 hb.1 ha.2 hb.2
      inv_mem' := by
        intro a ha
        refine ⟨by change a.1⁻¹ 0 = 0; exact Perm.inv_eq_iff_eq.mpr ha.1.symm, ?_⟩
        change a.1⁻¹ * a.1⁻¹ = 1
        have hinv : a.1⁻¹ = a.1 := inv_eq_of_mul_eq_one_right ha.2
        rw [hinv]
        exact ha.2
    }
    have hV4card : Fintype.card V4 = 4 := by
      rw [Fintype.card_subtype]
      convert hV4_filter using 2
      ext x
      simp [V4]
    have hV4_isP : IsPGroup 2 V4 := by
      rw [IsPGroup.iff_card]
      exact ⟨2, by rw [Nat.card_eq_fintype_card, hV4card]; norm_num⟩
    obtain ⟨P0, hV4le⟩ := hV4_isP.exists_le_sylow
    have hP0card : Nat.card P0 = 4 := by
      have h1 := P0.card_eq_multiplicity
      rw [hGnat] at h1
      have h2 : (60 : ℕ).factorization 2 = 2 := by
        have : (60 : ℕ) = 2 ^ 2 * 15 := by norm_num
        rw [this, Nat.factorization_mul (by norm_num) (by norm_num),
          Finsupp.add_apply, Nat.Prime.factorization_pow (by decide : Nat.Prime 2),
          Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd (by norm_num)]
      rw [h2] at h1
      simpa using h1
    have hV4eq : V4 = (P0 : Subgroup G) := by
      apply Subgroup.eq_of_le_of_card_ge hV4le
      rw [hP0card, Nat.card_eq_fintype_card, hV4card]
    have hstab_le_stab : stab0 ≤ MulAction.stabilizer G P0 := by
      intro s hs
      rw [MulAction.mem_stabilizer_iff]
      ext g
      rw [Sylow.smul_def, ← hV4eq]
      change (∃ a ∈ (P0 : Subgroup G), s * a * s⁻¹ = g) ↔ g ∈ V4
      rw [← hV4eq]
      have hs0 : s.1 0 = 0 := hs
      have hsi0 : s.1.symm 0 = 0 := Perm.inv_eq_iff_eq.mpr hs0.symm
      constructor
      · rintro ⟨a, ⟨ha0, hasq⟩, rfl⟩
        refine ⟨by change (s.1 * a.1 * s.1⁻¹) 0 = 0; simp [hsi0, ha0, hs0], ?_⟩
        change (s.1 * a.1 * s.1⁻¹) * (s.1 * a.1 * s.1⁻¹) = 1
        calc (s.1 * a.1 * s.1⁻¹) * (s.1 * a.1 * s.1⁻¹)
            = s.1 * (a.1 * a.1) * s.1⁻¹ := by group
          _ = s.1 * 1 * s.1⁻¹ := by rw [hasq]
          _ = 1 := by simp
      · rintro ⟨hg0, hgsq⟩
        refine ⟨s⁻¹ * g * s, ⟨?_, ?_⟩, by group⟩
        · change (s.1⁻¹ * g.1 * s.1) 0 = 0; simp [hs0, hg0, hsi0]
        · change (s.1⁻¹ * g.1 * s.1) * (s.1⁻¹ * g.1 * s.1) = 1
          calc (s.1⁻¹ * g.1 * s.1) * (s.1⁻¹ * g.1 * s.1)
              = s.1⁻¹ * (g.1 * g.1) * s.1 := by group
            _ = s.1⁻¹ * 1 * s.1 := by rw [hgsq]
            _ = 1 := by simp
    have hstabCard : Fintype.card stab0 = 12 := by
      rw [Fintype.card_subtype]
      convert hstab_filter using 2
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rfl
    have hdvd5 : Nat.card (Sylow 2 G) ∣ 5 := by
      have horb : MulAction.orbit G P0 = Set.univ := by
        ext Q
        simp
      have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group G P0
      have h_orb : Fintype.card (MulAction.orbit G P0) = Fintype.card (Sylow 2 G) := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, horb,
          Nat.card_coe_set_eq, Set.ncard_univ]
      rw [h_orb, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hGcard] at h1
      have h2 : Nat.card stab0 ∣ Nat.card (MulAction.stabilizer G P0) :=
        Subgroup.card_dvd_of_le hstab_le_stab
      rw [Nat.card_eq_fintype_card, hstabCard] at h2
      rcases h2 with ⟨m, hm⟩
      rw [hm] at h1
      exact ⟨m, by linarith⟩
    have hle5 : Nat.card (Sylow 2 G) ≤ 5 := Nat.le_of_dvd (by decide) hdvd5
    rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hdvd5 with h1 | h5
    · exact absurd h1 hne1
    · exact h5
  -- Action of MulAut G on Sylow 2 G
  let mapSylow (φ : MulAut G) (P : Sylow 2 G) : Sylow 2 G := {
    toSubgroup := P.toSubgroup.map φ.toMonoidHom
    isPGroup' := P.isPGroup'.map φ.toMonoidHom
    is_maximal' := fun {Q} hQ hle => by
      have hQ' : IsPGroup 2 (Q.map φ.symm.toMonoidHom) := hQ.map φ.symm.toMonoidHom
      have hle' : P.toSubgroup ≤ Q.map φ.symm.toMonoidHom := by
        intro x hx
        exact ⟨φ x, hle ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
      have hmax := P.is_maximal' hQ' hle'
      apply le_antisymm _ hle
      intro y hy
      exact ⟨φ.symm y, hmax ▸ ⟨y, hy, rfl⟩, φ.apply_symm_apply y⟩
  }
  let actSylow : MulAut G →* Perm (Sylow 2 G) := {
    toFun := fun φ => {
      toFun := mapSylow φ
      invFun := mapSylow φ.symm
      left_inv := fun P => by
        ext x
        simp only [mapSylow, Subgroup.mem_map]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨φ x, ⟨x, hx, rfl⟩, φ.symm_apply_apply x⟩
      right_inv := fun P => by
        ext x
        simp only [mapSylow, Subgroup.mem_map]
        constructor
        · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
          simpa using hz
        · intro hx
          exact ⟨φ.symm x, ⟨x, hx, rfl⟩, φ.apply_symm_apply x⟩
    }
    map_one' := by
      ext P x
      simp [mapSylow]
    map_mul' := fun φ ψ => by
      ext P x
      simp only [Perm.mul_apply, Equiv.coe_fn_mk, mapSylow, Subgroup.mem_map]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact ⟨ψ z, ⟨z, hz, rfl⟩, rfl⟩
      · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
        exact ⟨z, hz, rfl⟩
  }
  have hact_inj : Function.Injective actSylow := by
    rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
    intro φ hφ
    rw [MonoidHom.mem_ker] at hφ
    have hdisj : actSylow.ker ⊓ MonoidHom.range (MulAut.conj : G →* MulAut G) = ⊥ := by
      rw [Subgroup.eq_bot_iff_forall]
      rintro _ ⟨hker, g, rfl⟩
      have hkerG : g ∈ (actSylow.comp (MulAut.conj : G →* MulAut G)).ker := by
        simpa [MonoidHom.mem_ker] using hker
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (MonoidHom.normal_ker (actSylow.comp (MulAut.conj : G →* MulAut G))) with hbot | htop
      · rw [hbot] at hkerG
        rw [Subgroup.mem_bot.mp hkerG, map_one]
      · exfalso
        obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 2 G))
        have hPnorm : (P : Subgroup G).Normal := by
          constructor
          intro n hn x
          have hx : x ∈ (actSylow.comp (MulAut.conj : G →* MulAut G)).ker := htop ▸ Subgroup.mem_top x
          rw [MonoidHom.mem_ker] at hx
          have hPeq : actSylow (MulAut.conj x) P = P := by
            simpa using congrArg (fun f => f P) hx
          have hmem : x * n * x⁻¹ ∈ (actSylow (MulAut.conj x) P : Subgroup G) :=
            ⟨n, hn, rfl⟩
          rwa [hPeq] at hmem
        have hP1 : Nat.card (Sylow 2 G) = 1 := by
          haveI : Subsingleton (Sylow 2 G) := ⟨fun Q R => by
            obtain ⟨x, rfl⟩ := MulAction.exists_smul_eq G P Q
            obtain ⟨y, rfl⟩ := MulAction.exists_smul_eq G P R
            ext z
            simp only [Sylow.smul_def]
            constructor
            · rintro ⟨a, ha, rfl⟩
              refine ⟨y⁻¹ * (x * a * x⁻¹) * y, hPnorm.conj_mem' _ (hPnorm.conj_mem _ ha x) y, ?_⟩
              show y * (y⁻¹ * (x * a * x⁻¹) * y) * y⁻¹ = x * a * x⁻¹
              group
            · rintro ⟨a, ha, rfl⟩
              refine ⟨x⁻¹ * (y * a * y⁻¹) * x, hPnorm.conj_mem' _ (hPnorm.conj_mem _ ha y) x, ?_⟩
              show x * (x⁻¹ * (y * a * y⁻¹) * x) * x⁻¹ = y * a * y⁻¹
              group⟩
          exact Nat.card_unique
        omega
    apply MulEquiv.ext
    intro g
    have hcomm : φ * MulAut.conj g * φ⁻¹ * (MulAut.conj g)⁻¹ = 1 := by
      have h1 : φ * MulAut.conj g * φ⁻¹ * (MulAut.conj g)⁻¹ ∈ actSylow.ker := by
        have hmem1 : φ * (MulAut.conj g * φ⁻¹ * (MulAut.conj g)⁻¹) ∈ actSylow.ker :=
          Subgroup.mul_mem _ hφ ((MonoidHom.normal_ker actSylow).conj_mem _ (Subgroup.inv_mem _ hφ) _)
        simpa [mul_assoc] using hmem1
      have h2 : φ * MulAut.conj g * φ⁻¹ * (MulAut.conj g)⁻¹ ∈
          MonoidHom.range (MulAut.conj : G →* MulAut G) :=
        Subgroup.mul_mem _ ((inn_normal G).conj_mem _ ⟨g, rfl⟩ φ) (Subgroup.inv_mem _ ⟨g, rfl⟩)
      have h3 : φ * MulAut.conj g * φ⁻¹ * (MulAut.conj g)⁻¹ ∈
          actSylow.ker ⊓ MonoidHom.range (MulAut.conj : G →* MulAut G) := ⟨h1, h2⟩
      rw [hdisj, Subgroup.mem_bot] at h3
      exact h3
    have hconj_eq : MulAut.conj (φ g) = MulAut.conj g := by
      have hconj_phi : φ * MulAut.conj g * φ⁻¹ = MulAut.conj (φ g) := by
        ext x
        simp [MulAut.conj_apply]
      rw [← hconj_phi]
      exact eq_of_mul_inv_eq_one hcomm
    exact hconj_inj hconj_eq
  have hAutLe : Fintype.card (MulAut G) ≤ 120 := by
    have hle := Fintype.card_le_of_injective actSylow hact_inj
    have hPerm : Fintype.card (Perm (Sylow 2 G)) = 120 := by
      rw [Fintype.card_perm, ← Nat.card_eq_fintype_card, hSylowCard]
      decide
    omega
  have hAutCard : Fintype.card (MulAut G) = 120 := le_antisymm hAutLe hAutGe
  have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup
    (MonoidHom.range (MulAut.conj : G →* MulAut G))
  have hAutNat : Nat.card (MulAut G) = 120 := by rw [Nat.card_eq_fintype_card, hAutCard]
  have hInnNat : Nat.card (MonoidHom.range (MulAut.conj : G →* MulAut G)) = 60 := by
    rw [Nat.card_eq_fintype_card, hInnCard]
  rw [hAutNat, hInnNat, Nat.card_eq_fintype_card] at hlag
  change Fintype.card (MulAut G ⧸ MonoidHom.range (MulAut.conj : G →* MulAut G)) = 2
  omega

theorem OMA.solution : type_of% @OMA.S_mo_265824.main := by
  letI := inn_normal (Multiplicative (ZMod 3))
  letI := inn_normal (alternatingGroup (Fin 5))
  refine ⟨Multiplicative (ZMod 3), alternatingGroup (Fin 5), inferInstance, inferInstance,
    isSimpleGroup_zmod3, alternatingGroup.isSimpleGroup (by simp), ?_,
    inn_normal _, inn_normal _, ?_⟩
  · refine ⟨fun e => ?_⟩
    have h1 : Fintype.card (Multiplicative (ZMod 3)) = 3 := by decide
    have h2 : Fintype.card (alternatingGroup (Fin 5)) = 60 := by decide
    have heq := Fintype.card_congr e.toEquiv
    omega
  · exact mulEquiv_of_card_two _ _ card_out_zmod3 card_out_A5
