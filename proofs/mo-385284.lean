import OMAStatements.S_mo_385284

section
open CategoryTheory
open OMA.S_mo_385284

private def fromPath {I : Type} {t₀ : I} {G : Type} [Groupoid G]
    (γ : SourceFiberPath I t₀ G) : PairGroupoidHom I G where
  obj := γ.target
  map t₁ t₀' := Groupoid.inv (γ.path t₀') ≫ γ.path t₁
  map_id t := Groupoid.inv_comp (γ.path t)
  map_comp t₂ t₁ t₀' := by
    rw [Category.assoc, ← Category.assoc (γ.path t₁), Groupoid.comp_inv, Category.id_comp]

private lemma fromPath_toPath {I : Type} (t₀ : I) {G : Type} [Groupoid G]
    (Γ : PairGroupoidHom I G) : fromPath (toPath t₀ Γ) = Γ := by
  cases Γ with
  | mk obj map map_id map_comp =>
    simp only [fromPath, toPath, PairGroupoidHom.mk.injEq, heq_eq_eq, true_and]
    funext t₁ t₀'
    rw [← map_comp t₁ t₀' t₀, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]

private lemma toPath_fromPath {I : Type} (t₀ : I) {G : Type} [Groupoid G]
    (γ : SourceFiberPath I t₀ G) : toPath t₀ (fromPath γ) = γ := by
  cases γ with
  | mk target path path_zero =>
    simp only [toPath, fromPath, SourceFiberPath.mk.injEq, heq_eq_eq, true_and]
    funext t
    rw [path_zero]
    simp

end

theorem OMA.solution : type_of% @OMA.S_mo_385284.main := by
  intro I t₀ G _
  refine ⟨?_, ?_⟩
  · intro Γ₁ Γ₂ h
    have h1 := congrArg (fromPath (t₀ := t₀)) h
    rwa [fromPath_toPath, fromPath_toPath] at h1
  · intro γ
    exact ⟨fromPath γ, toPath_fromPath t₀ γ⟩
