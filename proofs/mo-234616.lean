import OMAStatements.S_mo_234616

theorem OMA.solution : type_of% @OMA.S_mo_234616.main := by
  intro G X k _ _ _ F _ _ act h_one h_mul
  constructor
  · rintro ⟨Q, _, _, e, heq⟩ x g h v
    have h1 : e x (act g x x h v) = e x v := eq_of_heq (heq g x x h v)
    exact (e x).injective h1
  · intro hstab
    have h_indep : ∀ (x y : X) (g₁ g₂ : G) (h₁ : g₁ • x = y) (h₂ : g₂ • x = y) (v : F x),
        act g₁ x y h₁ v = act g₂ x y h₂ v := by
      intro x y g₁ g₂ h₁ h₂ v
      have hinv : (g₂⁻¹ * g₁) • x = x := by
        rw [mul_smul, h₁, ← h₂, inv_smul_smul]
      have hmul_eq : g₂ * (g₂⁻¹ * g₁) = g₁ := by group
      have hcomp := h_mul g₂ (g₂⁻¹ * g₁) x x y hinv h₂
      have hcomp_v := LinearMap.congr_fun hcomp v
      simp only [LinearMap.comp_apply, hstab x (g₂⁻¹ * g₁) hinv v] at hcomp_v
      have h_eq : ∀ (a b : G), a = b → ∀ (ha : a • x = y) (hb : b • x = y),
          act a x y ha v = act b x y hb v := by
        rintro a _ rfl ha hb
        rfl
      rw [← hcomp_v]
      exact h_eq g₁ (g₂ * (g₂⁻¹ * g₁)) hmul_eq.symm h₁ _
    let Q : MulAction.orbitRel.Quotient G X → Type := fun q => F (Quotient.out q)
    let _ : ∀ q, AddCommGroup (Q q) := fun q => inferInstanceAs (AddCommGroup (F (Quotient.out q)))
    let _ : ∀ q, Module k (Q q) := fun q => inferInstanceAs (Module k (F (Quotient.out q)))
    have h_ex : ∀ x : X, ∃ g : G, g • x = Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) := by
      intro x
      have hrel : (MulAction.orbitRel G X) (Quotient.out (Quotient.mk (MulAction.orbitRel G X) x)) x :=
        Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) x))
      exact hrel
    let e : ∀ x : X, F x ≃ₗ[k] Q (Quotient.mk (MulAction.orbitRel G X) x) := fun x =>
      let g := (h_ex x).choose
      let hg : g • x = Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) := (h_ex x).choose_spec
      let hg' : g⁻¹ • Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) = x := by
        rw [← hg, inv_smul_smul]
      LinearEquiv.ofLinearMap (act g x _ hg) (act g⁻¹ _ x hg')
        (by
          ext v
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          have hcomp := h_mul g g⁻¹ _ x _ hg' hg
          have hv := LinearMap.congr_fun hcomp v
          simp only [LinearMap.comp_apply] at hv
          rw [← hv]
          exact hstab _ (g * g⁻¹) _ v)
        (by
          ext v
          simp only [LinearMap.comp_apply, LinearMap.id_apply]
          have hcomp := h_mul g⁻¹ g x _ x hg hg'
          have hv := LinearMap.congr_fun hcomp v
          simp only [LinearMap.comp_apply] at hv
          rw [← hv]
          exact hstab x (g⁻¹ * g) _ v)
    refine ⟨Q, inferInstance, inferInstance, e, ?_⟩
    intro g x y h v
    have hq : Quotient.mk (MulAction.orbitRel G X) y = Quotient.mk (MulAction.orbitRel G X) x :=
      Quotient.sound ⟨g, h⟩
    have hout : Quotient.out (Quotient.mk (MulAction.orbitRel G X) y) =
        Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) := congrArg Quotient.out hq
    let gy := (h_ex y).choose
    let hgy : gy • y = Quotient.out (Quotient.mk (MulAction.orbitRel G X) y) := (h_ex y).choose_spec
    let gx := (h_ex x).choose
    let hgx : gx • x = Quotient.out (Quotient.mk (MulAction.orbitRel G X) x) := (h_ex x).choose_spec
    have hgy_g : (gy * g) • x = Quotient.out (Quotient.mk (MulAction.orbitRel G X) y) := by
      rw [mul_smul, h, hgy]
    have hstep1 : e y (act g x y h v) = act (gy * g) x _ hgy_g v := by
      change act gy y _ hgy (act g x y h v) = act (gy * g) x _ hgy_g v
      have hcomp := h_mul gy g x y _ h hgy
      exact (LinearMap.congr_fun hcomp v).symm
    have hstep2 : e x v = act gx x _ hgx v := rfl
    rw [hstep1, hstep2]
    have h_heq : ∀ (z₁ z₂ : X), z₁ = z₂ →
        ∀ (h₁ : (gy * g) • x = z₁) (h₂ : gx • x = z₂),
          HEq (act (gy * g) x z₁ h₁ v) (act gx x z₂ h₂ v) := by
      rintro z _ rfl h₁ h₂
      exact heq_of_eq (h_indep x z (gy * g) gx h₁ h₂ v)
    exact h_heq _ _ hout hgy_g hgx
