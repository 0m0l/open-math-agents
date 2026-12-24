import OMAStatements.S_mo_500399

open CategoryTheory OMA.S_mo_500399

private lemma sigma_eqToHom {I : Type} {D : I → Type} [∀ i, Category.{0} (D i)]
    {i : I} {a b : D i} (h : a = b) :
    eqToHom (congrArg (Sigma.mk i) h : (⟨i, a⟩ : Σ j, D j) = ⟨i, b⟩) =
      Sigma.SigmaHom.mk (eqToHom h) := by
  subst h
  rfl

private lemma sigmaHom_mk_inj {I : Type} {D : I → Type} [∀ i, Category.{0} (D i)]
    {i : I} {a b : D i} {f g : a ⟶ b}
    (h : (Sigma.SigmaHom.mk f : (⟨i, a⟩ : Σ j, D j) ⟶ ⟨i, b⟩) = Sigma.SigmaHom.mk g) :
    f = g := by
  cases h
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_500399.main := by
  intro I D' D _ _ γ hγ ⟨i, x⟩ Y g
  cases g with
  | @mk _ _ y g₀ =>
    obtain ⟨⟨⟨x', f⟩, hobj⟩, hmap, huniq⟩ := hγ i x y g₀
    refine ⟨⟨⟨⟨i, x'⟩, Sigma.SigmaHom.mk f⟩, congrArg (Sigma.mk i) hobj⟩, ?_, ?_⟩
    · change Sigma.SigmaHom.mk ((γ i).map f) ≫
          eqToHom (congrArg (Sigma.mk i) hobj : (⟨i, (γ i).obj x'⟩ : Σ j, D j) = ⟨i, y⟩) =
        Sigma.SigmaHom.mk g₀
      rw [sigma_eqToHom hobj]
      exact congrArg Sigma.SigmaHom.mk hmap
    · rintro ⟨⟨X'', f'⟩, hobj'⟩ hmap'
      cases f' with
      | @mk _ _ x'' f₀ =>
        have hobj₀ : (γ i).obj x'' = y := by
          injection hobj'
        have hmap₀ : (γ i).map f₀ ≫ eqToHom hobj₀ = g₀ := by
          have h1 : (Sigma.SigmaHom.mk ((γ i).map f₀) : (⟨i, (γ i).obj x⟩ : Σ j, D j) ⟶ ⟨i, (γ i).obj x''⟩) ≫
              eqToHom (congrArg (Sigma.mk i) hobj₀ : (⟨i, (γ i).obj x''⟩ : Σ j, D j) = ⟨i, y⟩) =
              Sigma.SigmaHom.mk g₀ := hmap'
          rw [sigma_eqToHom hobj₀] at h1
          exact sigmaHom_mk_inj h1
        have heq := huniq ⟨⟨x'', f₀⟩, hobj₀⟩ hmap₀
        have heq1 : (⟨x'', f₀⟩ : (x₁ : D' i) × (x ⟶ x₁)) = ⟨x', f⟩ := congrArg Subtype.val heq
        cases heq1
        rfl
