import OMAStatements.S_mo_495763
import Mathlib
open CategoryTheory OMA.S_mo_495763
private theorem leftMono {A B : Arrow D} (f : A ⟶ B) [Mono f] : Mono f.left := by
  constructor
  intro Z g h eq
  have k : (Arrow.homMk g (g ≫ A.hom) (by simp) : Arrow.mk (𝟙 Z) ⟶ A) ≫ f =
      (Arrow.homMk h (h ≫ A.hom) (by simp) : Arrow.mk (𝟙 Z) ⟶ A) ≫ f := by
    apply Arrow.hom_ext
    · exact eq
    · change (g ≫ A.hom) ≫ f.right = (h ≫ A.hom) ≫ f.right
      simpa only [Category.assoc, ← Arrow.w f] using congrArg (fun z => z ≫ B.hom) eq
  exact congrArg Arrow.Hom.left ((cancel_mono f).mp k)
private theorem squareMono {A B : Arrow D} (f : A ⟶ B) [Mono f.left] : Mono f := by
  constructor
  intro Z g h eq
  have k : g.left = h.left := (cancel_mono f.left).mp (congrArg Arrow.Hom.left eq)
  apply Arrow.hom_ext _ _ k
  apply U.map_injective
  have : Epi (U.map Z.hom) := Z.hom.property
  apply (cancel_epi (U.map Z.hom)).mp
  simp only [← Functor.map_comp, ← Arrow.w g, ← Arrow.w h, k]
theorem OMA.solution : type_of% @OMA.S_mo_495763.main := by
  intro X Y b
  let F (f : {f : X ⟶ Y // f.hom.right = b}) : Edges X Y b := by
    have : Mono f.val.hom := f.val.property
    refine ⟨Over.homMk (U.map f.val.hom.left) ?_, f.val.hom.left, rfl, leftMono _⟩
    calc
      U.map f.val.hom.left ≫ U.map Y.obj.hom =
          U.map (f.val.hom.left ≫ Y.obj.hom) := by rw [← Functor.map_comp]
      _ = U.map (X.obj.hom ≫ f.val.hom.right) := by rw [Arrow.w f.val.hom]
      _ = U.map X.obj.hom ≫ U.map b := by rw [Functor.map_comp, f.property]
  let G (e : Edges X Y b) : {f : X ⟶ Y // f.hom.right = b} := by
    let a := e.property.choose
    have ha : U.map a = _ := e.property.choose_spec.1
    let s : X.obj ⟶ Y.obj := Arrow.homMk a b (by
      apply U.map_injective
      simp only [Functor.map_comp, ha]
      exact Over.w e.val)
    have : Mono s.left := e.property.choose_spec.2
    exact ⟨⟨s, squareMono s⟩, rfl⟩
  refine ⟨⟨F, G, ?_, ?_⟩, ?_⟩
  · intro f
    apply Subtype.ext
    apply WideSubcategory.hom_ext
    apply Arrow.hom_ext
    · exact U.map_injective (F f).property.choose_spec.1
    · exact f.property.symm
  · intro e
    exact Subtype.ext (Over.OverMorphism.ext e.property.choose_spec.1)
  · intro f
    rfl
