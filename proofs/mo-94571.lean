import OMAStatements.S_mo_94571

namespace OMA.P_mo_94571

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory CategoryTheory.Preadditive
open OMA.S_mo_94571

universe v u

section Localization

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem local_of_iso {E X Y : C} (i : X ≅ Y) (hY : LocalFor E Y) :
    LocalFor E X := by
  intro A B f hf
  obtain ⟨hinj, hsurj⟩ := hY f hf
  constructor
  · intro a b hab
    apply (cancel_mono i.hom).mp
    apply hinj
    simpa only [Category.assoc] using (congrArg (fun t => t ≫ i.hom) hab)
  · intro a
    obtain ⟨b, hb⟩ := hsurj (a ≫ i.hom)
    change f ≫ b = a ≫ i.hom at hb
    refine ⟨b ≫ i.inv, ?_⟩
    change f ≫ (b ≫ i.inv) = a
    rw [← Category.assoc, hb, Category.assoc, i.hom_inv_id, Category.comp_id]

private theorem iso_of_local_equivalence {E X Y : C} {f : X ⟶ Y}
    (hX : LocalFor E X) (hY : LocalFor E Y) (hf : EquivalenceFor E f) : IsIso f := by
  obtain ⟨g, hg⟩ := (hX f hf).2 (𝟙 X)
  change f ≫ g = 𝟙 X at hg
  refine ⟨g, hg, (hY f hf).1 ?_⟩
  change f ≫ (g ≫ f) = f ≫ 𝟙 Y
  simp [← Category.assoc, hg]

private theorem local_tensor [BraidedCategory C] {E X : C} (A : C) (h : Smashing E) (hX : LocalFor E X) :
    LocalFor E (A ⊗ X) := by
  obtain ⟨R, η, hη⟩ := h
  have hηiso : IsIso (η.app X) := iso_of_local_equivalence hX (hη X).2 (hη X).1
  exact local_of_iso
    (whiskerLeftIso A (asIso (η.app X)) ≪≫ (α_ A R X).symm ≪≫
      whiskerRightIso (β_ A R) X ≪≫ α_ R A X)
    (hη (A ⊗ X)).2

omit [MonoidalCategory C] in
private theorem iso_transport {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'}
    (a : X ≅ X') (b : Y ≅ Y') (h : f ≫ b.hom = a.hom ≫ g) (hf : IsIso f) :
    IsIso g := by
  have hIso := hf
  have heq : g = a.inv ≫ f ≫ b.hom := by rw [h]; simp
  rw [heq]
  infer_instance

private theorem equiv_swap [BraidedCategory C] {E F X Y : C} {f : X ⟶ Y} (h : EquivalenceFor (E ⊗ F) f) :
    EquivalenceFor (F ⊗ E) f := by
  refine iso_transport (whiskerRightIso (β_ E F) X) (whiskerRightIso (β_ E F) Y) ?_ h
  exact whisker_exchange (β_ E F).hom f

private theorem local_right {E F Y : C} (h : LocalFor (E ⊗ F) Y) : LocalFor F Y := by
  intro A B f hf
  apply h f
  change IsIso ((E ⊗ F) ◁ f)
  rw [tensor_whiskerLeft]
  have hF : IsIso (F ◁ f) := hf
  have hEF : IsIso (E ◁ F ◁ f) :=
    inferInstanceAs (IsIso ((tensorLeft E).map (F ◁ f)))
  infer_instance

private theorem equiv_whisker {E F X Y : C} {f : X ⟶ Y}
    (h : EquivalenceFor (E ⊗ F) f) : EquivalenceFor E (F ◁ f) := by
  refine iso_transport (α_ E F X) (α_ E F Y) ?_ h
  simp [tensor_whiskerLeft]

private theorem smash_other_leg [BraidedCategory C] {E F X Y : C} {f : X ⟶ Y}
    (hs : Smashing F) (hX : LocalFor F X) (hY : LocalFor F Y)
    (hf : EquivalenceFor (F ⊗ E) f) : IsIso (E ◁ f) :=
  iso_of_local_equivalence (local_tensor E hs hX) (local_tensor E hs hY) (equiv_whisker hf)

end Localization

section Triangle

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- A fiber projects isomorphically onto the complementary summand. -/
private theorem projection_of_distinguished (T : Triangle C) (hT : T ∈ distTriang C)
    {X U : C} (i : X ⟶ T.obj₂) (p : T.obj₂ ⟶ X) (j : U ⟶ T.obj₂) (q : T.obj₂ ⟶ U)
    (hip : i ≫ p = 𝟙 X) (hjp : j ≫ p = 0)
    (htotal : p ≫ i + q ≫ j = 𝟙 T.obj₂) (hj : IsIso (j ≫ T.mor₂)) :
    IsIso (T.mor₁ ≫ p) := by
  let s := inv (j ≫ T.mor₂) ≫ j
  have hs : s ≫ T.mor₂ = 𝟙 _ := by simp [s]
  have hsp : s ≫ p = 0 := by simp [s, hjp]
  have h₁₂ := comp_distTriang_mor_zero₁₂ T hT
  have h₃ : T.mor₃ = 0 := calc
    T.mor₃ = (s ≫ T.mor₂) ≫ T.mor₃ := by rw [hs, Category.id_comp]
    _ = 0 := by simp [comp_distTriang_mor_zero₂₃ T hT]
  have hmono : Mono T.mor₁ := T.mono₁ hT h₃
  have jointly_monic {W : C} (l : W ⟶ T.obj₂) (hld : l ≫ T.mor₂ = 0)
      (hlp : l ≫ p = 0) : l = 0 := by
    have hq : l ≫ q ≫ j = l := calc
      _ = l ≫ (p ≫ i + q ≫ j) := by simp [comp_add, ← Category.assoc, hlp]
      _ = l := by rw [htotal, Category.comp_id]
    have hzero : l ≫ q = 0 := by
      rw [← cancel_mono (j ≫ T.mor₂), zero_comp, Category.assoc, ← Category.assoc q j,
        ← Category.assoc l, hq]
      exact hld
    rw [← hq, ← Category.assoc, hzero, zero_comp]
  let j₀ := i - i ≫ T.mor₂ ≫ s
  have hj₀ : j₀ ≫ T.mor₂ = 0 := by
    simp [j₀, sub_comp, hs]
  obtain ⟨k, hk⟩ := T.coyoneda_exact₂ hT j₀ hj₀
  have hinv : k ≫ (T.mor₁ ≫ p) = 𝟙 _ := by
    rw [← Category.assoc, ← hk]
    simp [j₀, sub_comp, hip, hsp]
  refine ⟨k, ?_, hinv⟩
  apply (cancel_mono T.mor₁).mp
  apply sub_eq_zero.mp
  apply jointly_monic
  · simp [sub_comp, h₁₂]
  · simp [sub_comp, hinv]

private theorem projection_isIso (F : C ⥤ C) [F.CommShift ℤ] [F.IsTriangulated]
    {P B Z X U : C} {m : P ⟶ B} {d : B ⟶ Z} {δ : Z ⟶ P⟦(1 : ℤ)⟧}
    (hT : Triangle.mk m d δ ∈ distTriang C)
    (i : X ⟶ B) (p : B ⟶ X) (j : U ⟶ B) (q : B ⟶ U)
    (hip : i ≫ p = 𝟙 X) (hjp : j ≫ p = 0)
    (htotal : p ≫ i + q ≫ j = 𝟙 B)
    (hj : IsIso (F.map (j ≫ d))) : IsIso (F.map (m ≫ p)) := by
  rw [F.map_comp]
  have hip' : F.map i ≫ F.map p = 𝟙 (F.obj X) := by simp [← F.map_comp, hip]
  have hjp' : F.map j ≫ F.map p = 0 := by simp [← F.map_comp, hjp]
  have htotal' : F.map p ≫ F.map i + F.map q ≫ F.map j = 𝟙 (F.obj B) := by
    simpa using congrArg F.map htotal
  have hj' : IsIso (F.map j ≫ F.map d) := by simpa only [F.map_comp] using hj
  exact projection_of_distinguished (F.mapTriangle.obj (Triangle.mk m d δ))
    (F.map_distinguished _ hT) (F.map i) (F.map p) (F.map j) (F.map q)
    hip' hjp' htotal' hj'

end Triangle

end OMA.P_mo_94571

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.MonoidalCategory CategoryTheory.Preadditive
open OMA.S_mo_94571 OMA.P_mo_94571

theorem OMA.solution : type_of% @OMA.S_mo_94571.main := by
  intro C _ _ _ _ _ _ _ _ E₁ E₂ X₁ X₂ Y P _ _ _ _ f g p₁ p₂ h₁ h₂ hX₁ hX₂ hY hf hg hP
  have hY₂ := local_right hY
  have hY₂₁ : LocalFor (E₂ ⊗ E₁) Y := by
    intro A B f' h
    exact hY f' (equiv_swap h)
  have hY₁ := local_right hY₂₁
  have hf₂ := smash_other_leg h₁ hX₁ hY₁ hf
  have hg₁ := smash_other_leg h₂ hX₂ hY₂ (equiv_swap hg)
  obtain ⟨δ, hδ⟩ := hP
  constructor
  · change IsIso ((tensorLeft E₁).map p₁)
    have hneg : IsIso ((tensorLeft E₁).map (-g)) := by
      rw [Functor.map_neg]
      have hgIso : IsIso ((tensorLeft E₁).map g) := hg₁
      exact ⟨-inv ((tensorLeft E₁).map g), by simp, by simp⟩
    have h := projection_isIso (tensorLeft E₁) hδ biprod.inl biprod.fst
      biprod.inr biprod.snd (by simp) (by simp) biprod.total
      (by simpa only [biprod.inr_desc] using hneg)
    simpa only [biprod.lift_fst] using h
  · change IsIso ((tensorLeft E₂).map p₂)
    have hfIso : IsIso ((tensorLeft E₂).map f) := hf₂
    have h := projection_isIso (tensorLeft E₂) hδ biprod.inr biprod.snd
      biprod.inl biprod.fst (by simp) (by simp) (by rw [add_comm]; exact biprod.total)
      (by simpa only [biprod.inl_desc] using hfIso)
    simpa only [biprod.lift_snd] using h
