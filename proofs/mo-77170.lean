import OMAStatements.S_mo_77170

open OMA.S_mo_77170

theorem OMA.solution : type_of% @OMA.S_mo_77170.main := by
  have complex (R D : Type) [CommRing R] [AddCommGroup D] [Module R D]
      (φ γ : D →ₗ[R] D) (h : φ.comp γ = γ.comp φ) :
      let d₀ := (φ - LinearMap.id).prod (γ - LinearMap.id)
      let d₁ := (γ - LinearMap.id).comp (LinearMap.fst R D D) -
        (φ - LinearMap.id).comp (LinearMap.snd R D D)
      d₁.comp d₀ = 0 := by
    dsimp only
    ext x
    have hx : φ (γ x) = γ (φ x) := LinearMap.congr_fun h x
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.prod_apply, Function.prod,
      LinearMap.fst_apply, LinearMap.snd_apply, LinearMap.id_apply, LinearMap.zero_apply,
      map_sub]
    rw [hx]
    abel
  constructor
  · intro R D _ _ _ φ γ h d₀ d₁
    have hc : d₁.comp d₀ = 0 := complex R D φ γ h
    refine ⟨hc, ?_, ?_⟩
    · rintro y ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hc x)
    · intro x
      change ((φ x - x, γ x - x) = (0, 0)) ↔ _
      simp [Prod.mk.injEq, sub_eq_zero]
  · intro F D _ _ _ _ φ γ h d₀ d₁
    have hc : d₁.comp d₀ = 0 := complex F D φ γ h
    have hr : LinearMap.range d₀ ≤ LinearMap.ker d₁ := by
      rintro y ⟨x, rfl⟩
      exact LinearMap.mem_ker.mpr (LinearMap.congr_fun hc x)
    let K := LinearMap.ker d₁
    let I := LinearMap.range d₀
    let J := I.comap K.subtype
    let e : J ≃ₗ[F] I :=
      { toFun := fun x => ⟨x.val.val, x.property⟩
        invFun := fun x => ⟨⟨x.val, hr x.property⟩, x.property⟩
        left_inv := fun x => rfl
        right_inv := fun x => rfl
        map_add' := fun x y => rfl
        map_smul' := fun a x => rfl }
    have he := e.finrank_eq
    have h₀ := d₀.finrank_range_add_finrank_ker
    have h₁ := d₁.finrank_range_add_finrank_ker
    have hq := Submodule.finrank_quotient_add_finrank J
    have hq' := Submodule.finrank_quotient_add_finrank (LinearMap.range d₁)
    rw [Module.finrank_prod] at h₁
    change (Module.finrank F (LinearMap.ker d₀) : ℤ) -
      Module.finrank F (K ⧸ J) + Module.finrank F (D ⧸ LinearMap.range d₁) = 0
    change Module.finrank F (K ⧸ J) + Module.finrank F J = Module.finrank F K at hq
    change Module.finrank F J = Module.finrank F (LinearMap.range d₀) at he
    change Module.finrank F (LinearMap.range d₁) + Module.finrank F K =
      Module.finrank F D + Module.finrank F D at h₁
    omega
