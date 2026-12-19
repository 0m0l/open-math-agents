import OMAStatements.S_mo_481940
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_481940.main := by
  intro C _
  classical
  let D := {x : Arrow C × Bool // True}
  let R : D → D → Prop := fun x y => x = y ∨ (x.1.1 = y.1.1 ∧ x.1.2 = false ∧ y.1.2 = true)
  let po : PartialOrder D :=
    { le := R
      le_refl := fun x => Or.inl rfl
      le_trans := by
        rintro x y z (rfl | ⟨h1, h2, h3⟩) (rfl | ⟨h4, h5, h6⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨h4, h5, h6⟩
        · exact Or.inr ⟨h1, h2, h3⟩
        · rw [h3] at h5; exact absurd h5 (by decide)
      le_antisymm := by
        rintro x y (rfl | ⟨h1, h2, h3⟩) (h | ⟨h4, h5, h6⟩)
        · rfl
        · rfl
        · exact h.symm
        · rw [h2] at h6; exact absurd h6 (by decide) }
  let pobj : D → C := fun x => cond x.1.2 x.1.1.right x.1.1.left
  have hlt : ∀ {x y : D}, R x y → x ≠ y → x.1.1 = y.1.1 ∧ x.1.2 = false ∧ y.1.2 = true :=
    fun h hne => h.resolve_left hne
  have e1 : ∀ {x : D}, x.1.2 = false → pobj x = x.1.1.left := by
    intro x hx; simp [pobj, hx]
  have e2 : ∀ {x y : D}, x.1.1 = y.1.1 → y.1.2 = true → x.1.1.right = pobj y := by
    intro x y h1 h2; simp [pobj, h2, h1]
  let pmap : ∀ {x y : D}, R x y → (pobj x ⟶ pobj y) := fun {x y} h =>
    if hxy : x = y then eqToHom (by rw [hxy]) else
      eqToHom (e1 (hlt h hxy).2.1) ≫ x.1.1.hom ≫ eqToHom (e2 (hlt h hxy).1 (hlt h hxy).2.2)
  have pmap_id : ∀ (x : D) (h : R x x), pmap h = 𝟙 _ := by
    intro x h; simp [pmap]
  let p : @Functor D (@Preorder.smallCategory D po.toPreorder) C _ :=
    { obj := pobj
      map := fun {x y} f => pmap (leOfHom f)
      map_id := fun x => pmap_id x (Or.inl rfl)
      map_comp := by
        intro x y z f g
        by_cases hxy : x = y
        · subst hxy
          have : f = 𝟙 x := Subsingleton.elim _ _
          subst this
          rw [Category.id_comp, pmap_id x (leOfHom (𝟙 x)), Category.id_comp]
        · by_cases hyz : y = z
          · subst hyz
            have : g = 𝟙 y := Subsingleton.elim _ _
            subst this
            rw [Category.comp_id, pmap_id (h := leOfHom (𝟙 y)), Category.comp_id]
          · have h1 := hlt (leOfHom f) hxy
            have h2 := hlt (leOfHom g) hyz
            rw [h1.2.2] at h2
            exact absurd h2.2.1 (by decide) }
  refine ⟨D, po, p, fun c => ⟨⟨(Arrow.mk (𝟙 c), false), trivial⟩, by rfl⟩, fun f =>
    ⟨⟨(f, false), trivial⟩, ⟨(f, true), trivial⟩, homOfLE (Or.inr ⟨rfl, rfl, rfl⟩), ?_⟩⟩
  show Arrow.mk (pmap (Or.inr ⟨rfl, rfl, rfl⟩ : R ⟨(f, false), trivial⟩ ⟨(f, true), trivial⟩)) = f
  have hne : (⟨(f, false), trivial⟩ : D) ≠ ⟨(f, true), trivial⟩ := by simp
  simp only [pmap, dif_neg hne, eqToHom_refl, Category.id_comp, Category.comp_id]
  exact Arrow.mk_eq f
