import OMAStatements.S_mo_154174

open OMA.S_mo_154174

private lemma conj_injective_of_simple_noncomm {S : Type} [Group S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) : Function.Injective (MulAut.conj (G := S)) := by
  have hcenter : Subgroup.center S = ⊥ := by
    have hnorm : (Subgroup.center S).Normal := inferInstance
    rcases hnorm.eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hnc
      refine ⟨⟨fun a b => ?_⟩⟩
      have ha : a ∈ Subgroup.center S := h.symm ▸ Subgroup.mem_top a
      exact (Subgroup.mem_center_iff.mp ha b).symm
  rw [← MonoidHom.ker_eq_bot_iff]
  rw [eq_bot_iff]
  intro s hs
  rw [← hcenter, Subgroup.mem_center_iff]
  intro g
  have h1 : MulAut.conj s g = g := by
    have : MulAut.conj s = 1 := hs
    rw [this]; rfl
  rw [MulAut.conj_apply] at h1
  exact eq_mul_inv_iff_mul_eq.mp h1.symm

private lemma conj_conj_aut {S : Type} [Group S] (τ : MulAut S) (s : S) :
    τ * MulAut.conj s * τ⁻¹ = MulAut.conj (τ s) := by
  ext x
  simp [MulAut.mul_apply, MulAut.conj_apply]

theorem OMA.solution : type_of% @OMA.S_mo_154174.main := by
  intro S _ _ _ hnc σ
  have hinj : Function.Injective (MulAut.conj (G := S)) :=
    conj_injective_of_simple_noncomm hnc
  let C : Subgroup (MulAut S) := Subgroup.centralizer {σ}
  let H : Subgroup (MulAut S ⧸ innerAut S) := C.map (outerMap S)
  refine ⟨H, ?_, ?_, ?_⟩
  · intro τ
    constructor
    · rintro ⟨ρ, hρ, hmap⟩
      have hdiv : τ * ρ⁻¹ ∈ innerAut S := by
        rw [← QuotientGroup.eq_one_iff]
        change outerMap S (τ * ρ⁻¹) = 1
        rw [map_mul, map_inv, hmap, mul_inv_cancel]
      rcases hdiv with ⟨s, hs⟩
      have hτ : τ = MulAut.conj s * ρ := by
        calc τ = (τ * ρ⁻¹) * ρ := by group
          _ = MulAut.conj s * ρ := by rw [← hs]
      have hcomm : σ * ρ = ρ * σ := hρ σ rfl
      refine ⟨s, ?_⟩
      rw [hτ]
      calc (MulAut.conj s * ρ) * σ * (MulAut.conj s * ρ)⁻¹
          = MulAut.conj s * (ρ * σ) * ρ⁻¹ * (MulAut.conj s)⁻¹ := by group
        _ = MulAut.conj s * (σ * ρ) * ρ⁻¹ * (MulAut.conj s)⁻¹ := by rw [← hcomm]
        _ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by group
    · rintro ⟨s, hs⟩
      let ρ : MulAut S := (MulAut.conj s)⁻¹ * τ
      have hρ : ρ ∈ C := by
        intro x hx
        rw [Set.mem_singleton_iff] at hx
        rw [hx]
        have h1 : (MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) = σ * (MulAut.conj s)⁻¹ := by
          rw [hs]; group
        calc σ * ρ = σ * (MulAut.conj s)⁻¹ * τ := by simp [ρ, mul_assoc]
          _ = (MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) * τ := by rw [← h1]
          _ = ρ * σ := by simp [ρ]; group
      refine ⟨ρ, hρ, ?_⟩
      change outerMap S ((MulAut.conj s)⁻¹ * τ) = outerMap S τ
      rw [map_mul, map_inv]
      have h1 : outerMap S (MulAut.conj s) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩
      rw [h1, inv_one, one_mul]
  · intro a hσ τ
    have hmem : outerMap S τ ∈ H ↔
        ∃ s : S, τ * σ * τ⁻¹ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by
      constructor
      · rintro ⟨ρ, hρ, hmap⟩
        have hdiv : τ * ρ⁻¹ ∈ innerAut S := by
          rw [← QuotientGroup.eq_one_iff]
          change outerMap S (τ * ρ⁻¹) = 1
          rw [map_mul, map_inv, hmap, mul_inv_cancel]
        rcases hdiv with ⟨s, hs⟩
        have hτ : τ = MulAut.conj s * ρ := by
          calc τ = (τ * ρ⁻¹) * ρ := by group
            _ = MulAut.conj s * ρ := by rw [← hs]
        have hcomm : σ * ρ = ρ * σ := hρ σ rfl
        refine ⟨s, ?_⟩
        rw [hτ]
        calc (MulAut.conj s * ρ) * σ * (MulAut.conj s * ρ)⁻¹
            = MulAut.conj s * (ρ * σ) * ρ⁻¹ * (MulAut.conj s)⁻¹ := by group
          _ = MulAut.conj s * (σ * ρ) * ρ⁻¹ * (MulAut.conj s)⁻¹ := by rw [← hcomm]
          _ = MulAut.conj s * σ * (MulAut.conj s)⁻¹ := by group
      · rintro ⟨s, hs⟩
        let ρ : MulAut S := (MulAut.conj s)⁻¹ * τ
        have hρ : ρ ∈ C := by
          intro x hx
          rw [Set.mem_singleton_iff] at hx
          rw [hx]
          have h1 : (MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) = σ * (MulAut.conj s)⁻¹ := by
            rw [hs]; group
          calc σ * ρ = σ * (MulAut.conj s)⁻¹ * τ := by simp [ρ, mul_assoc]
            _ = (MulAut.conj s)⁻¹ * (τ * σ * τ⁻¹) * τ := by rw [← h1]
            _ = ρ * σ := by simp [ρ]; group
        refine ⟨ρ, hρ, ?_⟩
        change outerMap S ((MulAut.conj s)⁻¹ * τ) = outerMap S τ
        rw [map_mul, map_inv]
        have h1 : outerMap S (MulAut.conj s) = 1 :=
          (QuotientGroup.eq_one_iff _).mpr ⟨s, rfl⟩
        rw [h1, inv_one, one_mul]
    rw [hmem, hσ, isConj_iff]
    constructor
    · rintro ⟨s, hs⟩
      rw [conj_conj_aut τ a, conj_conj_aut (MulAut.conj s) a, MulAut.conj_apply] at hs
      have heq : τ a = s * a * s⁻¹ := hinj hs
      exact ⟨s, heq.symm⟩
    · rintro ⟨s, hs⟩
      refine ⟨s, ?_⟩
      rw [conj_conj_aut τ a, conj_conj_aut (MulAut.conj s) a, MulAut.conj_apply, hs]
  · let inlHom : fixed σ →* C :=
      { toFun := fun x => ⟨MulAut.conj (x : S), by
          intro y hy
          rw [Set.mem_singleton_iff] at hy
          rw [hy]
          have hx : σ (x : S) = (x : S) := x.2
          have h1 := conj_conj_aut σ (x : S)
          rw [hx] at h1
          calc σ * MulAut.conj (x : S) = (σ * MulAut.conj (x : S) * σ⁻¹) * σ := by group
            _ = MulAut.conj (x : S) * σ := by rw [h1]⟩
        map_one' := Subtype.ext (map_one _)
        map_mul' := fun x y => Subtype.ext (map_mul _ x.1 y.1) }
    let rightHom : C →* H := (outerMap S).subgroupMap C
    let E : GroupExtension (fixed σ) C H :=
      { inl := inlHom
        rightHom := rightHom
        inl_injective := fun x y h => Subtype.ext (hinj (congrArg Subtype.val h))
        rightHom_surjective := by
          rintro ⟨_, ⟨ρ, hρ, rfl⟩⟩
          exact ⟨⟨ρ, hρ⟩, rfl⟩
        range_inl_eq_ker_rightHom := by
          ext τ
          constructor
          · rintro ⟨x, rfl⟩
            change rightHom (inlHom x) = 1
            apply Subtype.ext
            exact (QuotientGroup.eq_one_iff _).mpr ⟨x.1, rfl⟩
          · intro hker
            have h1 : outerMap S τ.1 = 1 := congrArg Subtype.val hker
            rcases (QuotientGroup.eq_one_iff _).mp h1 with ⟨s, hs⟩
            have hcomm : σ * MulAut.conj s = MulAut.conj s * σ := by
              rw [hs]; exact τ.2 σ rfl
            have hfix : σ s = s := by
              apply hinj
              rw [← conj_conj_aut σ s, hcomm]
              group
            refine ⟨⟨s, hfix⟩, Subtype.ext hs⟩ }
    refine ⟨E, fun _ => rfl, fun _ => rfl, fun t => ?_⟩
    refine ⟨?_, ?_, ?_⟩
    · constructor
      · rintro ⟨x1, h1⟩ ⟨x2, h2⟩ heq
        dsimp only at heq
        have hh : h1 = h2 := by
          have := congrArg E.rightHom heq
          simp only [map_mul, E.rightHom_inl, one_mul, t.rightHom_section] at this
          exact this
        subst hh
        have hx : x1 = x2 := E.inl_injective (mul_right_cancel heq)
        subst hx; rfl
      · intro g
        let h := E.rightHom g
        have hker : g * (t h)⁻¹ ∈ E.rightHom.ker := by
          simp [h, map_mul, map_inv, t.rightHom_section]
        rw [← E.range_inl_eq_ker_rightHom] at hker
        rcases hker with ⟨x, hx⟩
        refine ⟨(x, h), ?_⟩
        dsimp only
        rw [hx]
        group
    · intro h y
      have h1 : E.inl (E.conjAct (t h) y) = t h * E.inl y * (t h)⁻¹ := by
        simp [GroupExtension.conjAct]; rfl
      have h2 := congrArg Subtype.val h1
      change MulAut.conj (E.conjAct (t h) y : S) = (t h : MulAut S) * MulAut.conj (y : S) * (t h : MulAut S)⁻¹ at h2
      rw [conj_conj_aut] at h2
      exact hinj h2
    · intro h k
      have hker : t h * t k * (t (h * k))⁻¹ ∈ E.rightHom.ker := by
        simp [map_mul, map_inv, t.rightHom_section]
      rw [← E.range_inl_eq_ker_rightHom] at hker
      rcases hker with ⟨z, hz⟩
      refine ⟨z, hz, fun x y => ?_⟩
      have hconj : E.inl (E.conjAct (t h) y) = t h * E.inl y * (t h)⁻¹ := by
        simp [GroupExtension.conjAct]; rfl
      rw [map_mul, map_mul, hconj, hz]
      group
