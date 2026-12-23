import OMAStatements.S_mo_95452
import Mathlib

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_95452.main := by
  intro C _ localF L F i j hL lL lF hF
  have iN : ∀ {X Y : C} (f : X ⟶ Y), f ≫ i.app Y = i.app X ≫ L.map f := fun f => by
    simpa using i.naturality f
  have jN : ∀ {X Y : C} (f : X ⟶ Y), f ≫ j.app Y = j.app X ≫ F.map f := fun f => by
    simpa using j.naturality f
  refine ⟨?_, ?_, ?_, ?_⟩
  · let t : ∀ X, L.obj X ⟶ F.obj X := fun X => ((hL X (F.obj X) (lF X)).2 (j.app X)).choose
    have ht : ∀ X, i.app X ≫ t X = j.app X := fun X => ((hL X (F.obj X) (lF X)).2 (j.app X)).choose_spec
    refine ⟨{ app := t, naturality := ?_ }, ht, ?_⟩
    · intro X Y f
      apply (hL X (F.obj Y) (lF Y)).1
      simp only
      rw [← Category.assoc, ← iN, Category.assoc, ht, ← Category.assoc, ht, jN]
      rfl
    · intro s hs
      ext X
      apply (hL X (F.obj X) (lF X)).1
      simp only
      rw [hs X, ht X]
  · intro X
    exact (iN (j.app X)).symm
  · intro X
    obtain ⟨r, hr⟩ := (hL (F.obj X) (F.obj X) (lF X)).2 (𝟙 _)
    simp only at hr
    refine ⟨⟨r, hr, ?_⟩⟩
    apply (hL (F.obj X) (L.obj (F.obj X)) (lL _)).1
    simp only
    rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]
  · intro X Y a ha
    suffices IsIso (F.map a) by infer_instance
    obtain ⟨h, hh⟩ := (ha (F.obj X) (lF X)).2 (j.app X)
    simp only at hh
    obtain ⟨g, hg⟩ := (hF Y X).2 h
    simp only at hg
    have h1 : F.map a ≫ g = 𝟙 _ := by
      apply (hF X X).1
      simp only
      rw [← Category.assoc, ← jN, Category.assoc, hg, hh, Category.comp_id]
    have h2 : h ≫ F.map a = j.app Y := by
      apply (ha (F.obj Y) (lF Y)).1
      simp only
      rw [← Category.assoc, hh, jN]
    have h3 : g ≫ F.map a = 𝟙 _ := by
      apply (hF Y Y).1
      simp only
      rw [← Category.assoc, hg, h2, Category.comp_id]
    exact ⟨⟨g, h1, h3⟩⟩
