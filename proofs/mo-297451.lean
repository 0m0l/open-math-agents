import OMAStatements.S_mo_297451

open OMA.S_mo_297451
open CategoryTheory CategoryTheory.Functor CategoryTheory.Limits

namespace OMA.P_mo_297451

noncomputable abbrev Y : G ⥤ Ind G := Ind.yoneda
abbrev s : G := SingleObj.star _
def z (a b : G) : a ⟶ b := (0 : ZMod 2)
lemma z_comp {a b c : G} (f : b ⟶ c) : z a b ≫ f = z a c := by
  change (show ZMod 2 from f) * 0 = (0 : ZMod 2)
  simp
lemma comp_z {a b c : G} (f : a ⟶ b) : f ≫ z b c = z a c := by
  change 0 * (show ZMod 2 from f) = (0 : ZMod 2)
  simp

instance : IsFiltered G where
  nonempty := ⟨s⟩
  cocone_objs a b := ⟨s, z a s, z b s, trivial⟩
  cocone_maps {a b} f g := ⟨s, z b s, by rw [comp_z, comp_z]⟩

noncomputable def Z : Ind G := colimit Y
noncomputable def i (a : G) : Y.obj a ⟶ Z := colimit.ι Y a
lemma map_i {a b : G} (f : a ⟶ b) : Y.map f ≫ i b = i a :=
  colimit.w Y f

noncomputable def zeroCocone : Cocone Y where
  pt := Y.obj s
  ι :=
    { app := fun a => Y.map (z a s)
      naturality := by
        intro a b f
        change Y.map f ≫ Y.map (z b s) = Y.map (z a s) ≫ 𝟙 _
        rw [← Y.map_comp, comp_z, Category.comp_id] }

noncomputable def e : Z ⟶ Y.obj s := colimit.desc Y zeroCocone
lemma i_e (a : G) : i a ≫ e = Y.map (z a s) := colimit.ι_desc _ _
lemma e_i : e ≫ i s = 𝟙 Z := by
  apply colimit.hom_ext
  intro a
  change i a ≫ e ≫ i s = i a ≫ 𝟙 Z
  rw [← Category.assoc, i_e, map_i, Category.comp_id]

lemma hom_to_Z (a : G) (f : Y.obj a ⟶ Z) : f = i a := by
  obtain ⟨g, hg⟩ := Y.map_surjective (f ≫ e)
  calc
    f = (f ≫ e) ≫ i s := by rw [Category.assoc, e_i, Category.comp_id]
    _ = i a := by rw [← hg, map_i]

noncomputable def terminalMap (X : Ind G) : X ⟶ Z :=
  X.colimitPresentationCompYoneda.inv ≫ colimit.desc _ {
    pt := Z
    ι := {
      app := fun j => i (X.presentation.F.obj j)
      naturality := by
        intro a b f
        change Y.map (X.presentation.F.map f) ≫ i _ = i _ ≫ 𝟙 Z
        rw [map_i, Category.comp_id] } }

noncomputable def zTerminal : IsTerminal Z :=
  IsTerminal.ofUniqueHom terminalMap (by
    intro X f
    apply (cancel_epi X.colimitPresentationCompYoneda.hom).1
    apply colimit.hom_ext
    intro j
    exact (hom_to_Z (X.presentation.F.obj j) _).trans (hom_to_Z (X.presentation.F.obj j) _).symm)

noncomputable def initialMap (X : Ind G) : Z ⟶ X := by
  let A : CostructuredArrow Y X := (IsFiltered.nonempty (C := CostructuredArrow Y X)).some
  exact e ≫ Y.map (z s A.left) ≫ A.hom

lemma hom_from_Z (X : Ind G) (f g : Z ⟶ X) : f = g := by
  apply colimit.hom_ext
  intro a
  let A := CostructuredArrow.mk (i a ≫ f)
  let B := CostructuredArrow.mk (i a ≫ g)
  obtain ⟨D, u, v, _⟩ := IsFilteredOrEmpty.cocone_objs A B
  have hu := CostructuredArrow.w u
  have hv := CostructuredArrow.w v
  change Y.map u.left ≫ D.hom = i a ≫ f at hu
  change Y.map v.left ≫ D.hom = i a ≫ g at hv
  have hi : Y.map (z a a) ≫ i a = i a := map_i _
  change i a ≫ f = i a ≫ g
  calc
    i a ≫ f = Y.map (z a a) ≫ (i a ≫ f) := by rw [← Category.assoc, hi]
    _ = Y.map (z a D.left) ≫ D.hom := by rw [← hu, ← Category.assoc, ← Y.map_comp, z_comp]
    _ = Y.map (z a a) ≫ (i a ≫ g) := by rw [← hv, ← Category.assoc, ← Y.map_comp, z_comp]
    _ = i a ≫ g := by rw [← Category.assoc, hi]

noncomputable def zInitial : IsInitial Z :=
  IsInitial.ofUniqueHom initialMap (fun X f => hom_from_Z X f _)

noncomputable def T : Ind G ⥤ Ind G := (Functor.const (Ind G)).obj Z

noncomputable def adj : T ⊣ T where
  unit :=
    { app := fun X => zTerminal.from X
      naturality := by intros; apply zTerminal.hom_ext }
  counit :=
    { app := fun X => zInitial.to X
      naturality := by intros; apply zInitial.hom_ext }
  left_triangle_components X := zInitial.hom_ext _ _
  right_triangle_components X := zInitial.hom_ext _ _

lemma preserves : T.PreservesLeftKanExtensions Y := by
  intro F
  constructor
  intro F' α h
  constructor
  refine ⟨IsInitial.ofUniqueHom (fun E => ?_) (fun E m => ?_)⟩
  · refine StructuredArrow.homMk ?_ ?_
    · exact { app := fun X => zInitial.to (E.right.obj X)
              naturality := by intros; apply zInitial.hom_ext }
    · ext a
      apply zInitial.hom_ext
  · apply StructuredArrow.hom_ext
    ext X
    apply zInitial.hom_ext

end OMA.P_mo_297451

open OMA.P_mo_297451

theorem OMA.solution : type_of% @OMA.S_mo_297451.main := by
  refine ⟨T, T, ⟨adj⟩, preserves, ?_⟩
  rintro ⟨H, unit, h⟩
  let η : H ⟶ H :=
    { app := fun a => z (H.obj a) (H.obj a)
      naturality := by intros; rw [comp_z, z_comp] }
  have eq : η = 𝟙 H := (h H).1 (by ext a; apply zInitial.hom_ext)
  have eq' := NatTrans.congr_app eq s
  change (0 : ZMod 2) = 1 at eq'
  exact zero_ne_one eq'
