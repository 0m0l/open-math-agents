import OMAStatements.S_mo_288887
import Mathlib

open CategoryTheory
open CategoryTheory.Localization.Construction (LocQuiver ιPaths ψ₁ ψ₂)
open OMA.S_mo_288887

namespace OMA.P_mo_288887

universe u v u' v'

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]

private theorem reverse_law (W : MorphismProperty C) (left : Bool) {X Y : C}
    (f : X ⟶ Y) (hf : W f) :
    Law left ((incl W left).map f) (reverse W left f hf) := by
  cases left
  · change (Quotient.functor (Relations W false)).map (ψ₂ W f hf) ≫
      (Quotient.functor (Relations W false)).map (ψ₁ W f) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← (Quotient.functor (Relations W false)).map_id (ιPaths W Y)]
    exact CategoryTheory.Quotient.sound _ (Relations.rightInv f hf rfl)
  · change (Quotient.functor (Relations W true)).map (ψ₁ W f) ≫
      (Quotient.functor (Relations W true)).map (ψ₂ W f hf) = 𝟙 _
    rw [← CategoryTheory.Functor.map_comp, ← (Quotient.functor (Relations W true)).map_id (ιPaths W X)]
    exact CategoryTheory.Quotient.sound _ (Relations.leftInv f hf rfl)

private def generators (W : MorphismProperty C) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)) :
    LocQuiver W ⥤q D where
  obj X := F.obj X.obj
  map := by
    rintro X Y (f | ⟨f, hf⟩)
    · exact F.map f
    · exact r f hf

private theorem map_original {W : MorphismProperty C} {F : C ⥤ D}
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    {X Y : C} (f : X ⟶ Y) :
    (Quiv.lift (generators W F r)).map (ψ₁ W f) = F.map f := by
  exact composePath_toPath _

private theorem map_generator {W : MorphismProperty C} {F : C ⥤ D}
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (Quiv.lift (generators W F r)).map (ψ₂ W f hf) = r f hf := by
  exact composePath_toPath _

private def liftOne (W : MorphismProperty C) (left : Bool) (F : C ⥤ D)
    (r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X))
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    Adjoin W left ⥤ D :=
  CategoryTheory.Quotient.lift (Relations W left) (Quiv.lift (generators W F r)) (by
    rintro _ _ _ _ h
    cases h with
    | id X =>
      rw [map_original, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      rfl
    | comp f g =>
      rw [CategoryTheory.Functor.map_comp, map_original, map_original, map_original, CategoryTheory.Functor.map_comp]
      rfl
    | leftInv f hf hl =>
      rw [CategoryTheory.Functor.map_comp, map_original, map_generator, CategoryTheory.Functor.map_id]
      change F.map f ≫ r f hf = 𝟙 _
      simpa [Law, hl] using hr f hf
    | rightInv f hf hl =>
      rw [CategoryTheory.Functor.map_comp, map_original, map_generator, CategoryTheory.Functor.map_id]
      change r f hf ≫ F.map f = 𝟙 _
      simpa [Law, hl] using hr f hf)

private theorem liftOne_fac {W : MorphismProperty C} {left : Bool} {F : C ⥤ D}
    {r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)}
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf)) :
    incl W left ⋙ liftOne W left F r hr = F := by
  refine CategoryTheory.Functor.ext
    (F := incl W left ⋙ liftOne W left F r hr) (G := F) (fun _ => rfl) ?_
  intro X Y f
  change (Quiv.lift (generators W F r)).map (ψ₁ W f) =
    eqToHom (rfl : F.obj X = F.obj X) ≫ F.map f ≫ eqToHom (rfl : F.obj Y = F.obj Y)
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using map_original r f

private theorem liftOne_reverse {W : MorphismProperty C} {left : Bool} {F : C ⥤ D}
    {r : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f → (F.obj Y ⟶ F.obj X)}
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f), Law left (F.map f) (r f hf))
    {X Y : C} (f : X ⟶ Y) (hf : W f) :
    (liftOne W left F r hr).map (reverse W left f hf) = r f hf :=
  map_generator r f hf

private theorem generator_ext (W : MorphismProperty C) (left : Bool)
    {G H : Adjoin W left ⥤ D} (h : incl W left ⋙ G = incl W left ⋙ H)
    (hr : ∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
      G.map (reverse W left f hf) =
        eqToHom (CategoryTheory.Functor.congr_obj h Y) ≫ H.map (reverse W left f hf) ≫
          eqToHom (CategoryTheory.Functor.congr_obj h X).symm) : G = H := by
  apply Quotient.lift_unique'
  refine Paths.ext_functor (funext fun X => CategoryTheory.Functor.congr_obj h X.obj) ?_
  rintro ⟨X⟩ ⟨Y⟩ (f | ⟨f, hf⟩)
  · exact CategoryTheory.Functor.congr_hom h f
  · exact hr f hf

private theorem oneSided (W : MorphismProperty C) (left : Bool) :
    OneSidedUniversal W left D := by
  intro F r hr
  refine ⟨liftOne W left F r hr, ⟨liftOne_fac hr, ?_⟩, ?_⟩
  · intro X Y f hf
    change (liftOne W left F r hr).map (reverse W left f hf) =
      eqToHom (rfl : F.obj Y = F.obj Y) ≫ r f hf ≫ eqToHom (rfl : F.obj X = F.obj X)
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      liftOne_reverse hr f hf
  · rintro G ⟨hG, hrG⟩
    apply generator_ext W left (hG.trans (liftOne_fac hr).symm)
    intro X Y f hf
    rw [liftOne_reverse hr f hf]
    exact hrG f hf

private theorem map_law (left : Bool) (F : C ⥤ D) {X Y : C} {f : X ⟶ Y}
    {g : Y ⟶ X} (h : Law left f g) : Law left (F.map f) (F.map g) := by
  cases left
  · change g ≫ f = 𝟙 _ at h
    change F.map g ≫ F.map f = 𝟙 _
    rw [← F.map_comp, h, F.map_id]
  · change f ≫ g = 𝟙 _ at h
    change F.map f ≫ F.map g = 𝟙 _
    rw [← F.map_comp, h, F.map_id]

private theorem law_inv (left : Bool) {X Y : C} (f : X ⟶ Y) [IsIso f] :
    Law left f (inv f) := by
  cases left
  · exact IsIso.inv_hom_id f
  · exact IsIso.hom_inv_id f

private theorem eq_inv_from_law (left : Bool) {X Y : C} {f : X ⟶ Y}
    {g : Y ⟶ X} [IsIso f] (h : Law left f g) : g = inv f := by
  cases left
  · exact IsIso.eq_inv_of_inv_hom_id h
  · exact IsIso.eq_inv_of_hom_inv_id h

private theorem congr_map_inv {F G : C ⥤ D} (h : F = G) {X Y : C} (f : X ⟶ Y)
    [IsIso (F.map f)] [IsIso (G.map f)] :
    inv (F.map f) =
      eqToHom (CategoryTheory.Functor.congr_obj h Y) ≫ inv (G.map f) ≫
        eqToHom (CategoryTheory.Functor.congr_obj h X).symm := by
  subst G
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem inverted_ext (W : MorphismProperty C) (left : Bool)
    {G H : Adjoin W left ⥤ D} (h : incl W left ⋙ G = incl W left ⋙ H)
    (hG : W.IsInvertedBy (incl W left ⋙ G)) : G = H := by
  have hH : W.IsInvertedBy (incl W left ⋙ H) := h ▸ hG
  apply generator_ext W left h
  intro X Y f hf
  have : IsIso (G.map ((incl W left).map f)) := hG f hf
  have : IsIso (H.map ((incl W left).map f)) := hH f hf
  rw [eq_inv_from_law left (map_law left G (reverse_law W left f hf)),
    eq_inv_from_law left (map_law left H (reverse_law W left f hf))]
  have : IsIso ((incl W left ⋙ G).map f) := hG f hf
  have : IsIso ((incl W left ⋙ H).map f) := hH f hf
  exact congr_map_inv h f

private noncomputable def liftInverted (W : MorphismProperty C) (left : Bool)
    (F : C ⥤ D) (hF : W.IsInvertedBy F) : Adjoin W left ⥤ D :=
  liftOne W left F (fun _ _ f hf => by letI := hF f hf; exact inv (F.map f))
    (fun _ _ f hf => by have := hF f hf; exact law_inv left (F.map f))

private theorem liftInverted_fac (W : MorphismProperty C) (left : Bool)
    (F : C ⥤ D) (hF : W.IsInvertedBy F) :
    incl W left ⋙ liftInverted W left F hF = F :=
  liftOne_fac _

private theorem iso_of_inverse_laws {X Y : C} (f : X ⟶ Y) (l r : Y ⟶ X)
    (hl : f ≫ l = 𝟙 X) (hr : r ≫ f = 𝟙 Y) : IsIso f := by
  have heq : r = l := by
    calc
      r = r ≫ (f ≫ l) := by rw [hl, Category.comp_id]
      _ = l := by rw [← Category.assoc, hr, Category.id_comp]
  exact ⟨⟨l, hl, heq ▸ hr⟩⟩

private theorem twice_inverts (W : MorphismProperty C) (left : Bool) :
    W.IsInvertedBy (inclTwice W left) := by
  intro X Y f hf
  let I := incl W left
  let W' := W.strictMap I
  let J := incl W' (!left)
  have hf' : W' (I.map f) := W.map_mem_strictMap I f hf
  have h₁ := map_law left J (reverse_law W left f hf)
  have h₂ := reverse_law W' (!left) (I.map f) hf'
  change IsIso (J.map (I.map f))
  cases left
  · exact iso_of_inverse_laws _ _ _ h₂ h₁
  · exact iso_of_inverse_laws _ _ _ h₁ h₂

private theorem strictMap_inverted (W : MorphismProperty C) (left : Bool)
    (F : Adjoin W left ⥤ D) (hF : W.IsInvertedBy (incl W left ⋙ F)) :
    (W.strictMap (incl W left)).IsInvertedBy F := by
  rintro _ _ _ ⟨hf⟩
  exact hF _ hf

private noncomputable def twiceUniversal (W : MorphismProperty C) (left : Bool) :
    Localization.StrictUniversalPropertyFixedTarget (inclTwice W left) W D where
  inverts := twice_inverts W left
  lift F hF :=
    liftInverted (W.strictMap (incl W left)) (!left) (liftInverted W left F hF)
      (strictMap_inverted W left _ (by rw [liftInverted_fac]; exact hF))
  fac F hF := by
    unfold inclTwice
    rw [CategoryTheory.Functor.assoc, liftInverted_fac, liftInverted_fac]
  uniq G H h := by
    let I := incl W left
    let W' := W.strictMap I
    let J := incl W' (!left)
    have hG : W.IsInvertedBy (inclTwice W left ⋙ G) :=
      MorphismProperty.IsInvertedBy.of_comp W _ (twice_inverts W left) G
    have hG' : W.IsInvertedBy (I ⋙ J ⋙ G) := hG
    have h' : I ⋙ J ⋙ G = I ⋙ J ⋙ H := h
    have hJ : J ⋙ G = J ⋙ H := inverted_ext W left h' hG'
    exact inverted_ext W' (!left) hJ (strictMap_inverted W left (J ⋙ G) hG')

private theorem compare (W : MorphismProperty C) (left : Bool) :
    IsomorphicOver (inclTwice W left) W.Q := by
  let L := inclTwice W left
  let U₁ := twiceUniversal (D := W.Localization) W left
  let U₂ := twiceUniversal (D := Twice W left) W left
  let F := U₁.lift W.Q W.Q_inverts
  let G := Localization.Construction.lift L (twice_inverts W left)
  have hF : L ⋙ F = W.Q := U₁.fac _ _
  have hG : W.Q ⋙ G = L := Localization.Construction.fac _ _
  refine ⟨F, G, hF, hG, U₂.uniq _ _ ?_, Localization.Construction.uniq _ _ ?_⟩
  · rw [← CategoryTheory.Functor.assoc, hF, hG, CategoryTheory.Functor.comp_id]
  · rw [← CategoryTheory.Functor.assoc, hG, hF, CategoryTheory.Functor.comp_id]

theorem result (W : MorphismProperty C) (left : Bool) :
    (∀ ⦃X Y : C⦄ (f : X ⟶ Y) (hf : W f),
      Law left ((incl W left).map f) (reverse W left f hf)) ∧
    (∀ (D : Type u') [Category.{v'} D], OneSidedUniversal W left D) ∧
    IsomorphicOver (inclTwice W left) W.Q :=
  ⟨fun _ _ f hf => reverse_law W left f hf, fun _ _ => oneSided W left, compare W left⟩

end OMA.P_mo_288887

theorem OMA.solution : type_of% @OMA.S_mo_288887.main := by
  intros
  apply OMA.P_mo_288887.result
