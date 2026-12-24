import OMAStatements.S_mo_442083
import Mathlib
-- Credit: @pankajarm

open CategoryTheory Limits Pretriangulated

theorem OMA.solution : type_of% @OMA.S_mo_442083.main := by
  intro T₁ _ T₂ _ _ _ _ _ _ F G α hvan
  have hZ := fun A : T₁ => distinguished_cocone_triangle (α.app A)
  choose Z β γ hT using hZ
  have hfill : ∀ (A B : T₁) (u : A ⟶ B), ∃ c : Z A ⟶ Z B,
      β A ≫ c = G.map u ≫ β B ∧
        c ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map (F.map u) := by
    intro A B u
    obtain ⟨c, h1, h2⟩ := complete_distinguished_triangle_morphism _ _ (hT A) (hT B)
      (F.map u) (G.map u) (α.naturality u).symm
    exact ⟨c, h1, h2.symm⟩
  have huniq : ∀ (A B : T₁) (u : A ⟶ B) (c c' : Z A ⟶ Z B),
      (β A ≫ c = G.map u ≫ β B ∧
        c ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map (F.map u)) →
      (β A ≫ c' = G.map u ≫ β B ∧
        c' ≫ γ B = γ A ≫ (shiftFunctor T₂ (1 : ℤ)).map (F.map u)) → c = c' := by
    intro A B u c c' hc hc'
    have h0' : (c - c') ≫ γ B = 0 := by
      rw [Preadditive.sub_comp, hc.2, hc'.2, sub_self]
    have h0 : (c - c') ≫ (Triangle.mk (α.app B) (β B) (γ B)).mor₃ = 0 := h0'
    obtain ⟨g, hg⟩ := Triangle.coyoneda_exact₃ _ (hT B) (c - c') h0
    have : g = 0 := hvan A B (Z A) (β A) (γ A) (hT A) g
    rw [this, zero_comp] at hg
    exact sub_eq_zero.mp hg
  choose c hc using hfill
  let H : T₁ ⥤ T₂ :=
    { obj := Z
      map := fun {A B} u => c A B u
      map_id := fun A => huniq A A (𝟙 A) _ _ (hc A A (𝟙 A)) (by simp)
      map_comp := fun {A B C} u v => huniq A C (u ≫ v) _ _ (hc A C (u ≫ v)) (by
        constructor
        · rw [← Category.assoc, (hc A B u).1, Category.assoc, (hc B C v).1, ← Category.assoc,
            G.map_comp]
        · rw [Category.assoc, (hc B C v).2, ← Category.assoc, (hc A B u).2, Category.assoc,
            ← Functor.map_comp, ← F.map_comp]) }
  refine ⟨H, { app := β, naturality := fun A B u => (hc A B u).1.symm },
    { app := γ, naturality := fun A B u => (hc A B u).2 }, fun A => hT A⟩
