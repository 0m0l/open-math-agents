import OMAStatements.S_mo_510734
import Mathlib

universe u

namespace MO510734P

open CategoryTheory

theorem mono_of_factor {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (X : C ⥤ Type u) (G : D ⥤ Type u) (α : X ⟶ F ⋙ G) (c : C)
    (hα : Function.Injective (α.app c)) : Mono ((F.lanUnit.app X).app c) := by
  have h := Functor.descOfIsLeftKanExtension_fac_app (F.lan.obj X) (F.lanUnit.app X) G α c
  rw [mono_iff_injective]
  intro x y hxy
  apply hα
  rw [← h]
  simp only [types_comp_apply, hxy]

theorem faithful_of_monic {C D : Type u} [SmallCategory C] [SmallCategory D] (F : C ⥤ D)
    (h : OMA.S_mo_510734.HasMonicUnit F) : F.Faithful := by
  refine ⟨fun {c c'} f g hfg => ?_⟩
  let X : C ⥤ Type u := coyoneda.obj (Opposite.op c)
  have hm := h X c'
  rw [mono_iff_injective] at hm
  let η : X ⟶ F ⋙ F.lan.obj X := F.lanUnit.app X
  have e1 := NatTrans.naturality_apply η f (𝟙 c)
  have e2 := NatTrans.naturality_apply η g (𝟙 c)
  have hG : (F ⋙ F.lan.obj X).map f = (F ⋙ F.lan.obj X).map g := by
    simp only [Functor.comp_map, hfg]
  have key : η.app c' (X.map f (𝟙 c)) = η.app c' (X.map g (𝟙 c)) := by
    rw [e1, e2, hG]
  have := hm key
  simpa [X] using this

end MO510734P

open CategoryTheory MO510734P in
theorem OMA.solution : type_of% @OMA.S_mo_510734.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D _ _ F
    refine ⟨?_, faithful_of_monic F⟩
    rintro ⟨hF, hF'⟩ X c
    infer_instance
  · let M := Multiplicative (ZMod 2)
    let F : Discrete Unit ⥤ SingleObj M := (Functor.const (Discrete Unit)).obj (SingleObj.star M)
    refine ⟨Discrete Unit, SingleObj M, inferInstance, inferInstance, F, ?_, ?_⟩
    · intro X c
      let G : SingleObj M ⥤ Type := {
        obj := fun d => Σ c : Discrete Unit, (F.obj c ⟶ d) × X.obj c
        map := fun {d d'} h => TypeCat.ofHom (fun p => ⟨p.1, p.2.1 ≫ h, p.2.2⟩)
        map_id := by intro d; ext p; simp
        map_comp := by intro d d' d'' h h'; ext p; simp }
      let α : X ⟶ F ⋙ G := {
        app := fun c => TypeCat.ofHom (fun x => ⟨c, 𝟙 _, x⟩)
        naturality := by
          intro c c' f
          obtain rfl : c = c' := Discrete.ext (Discrete.eq_of_hom f)
          have : f = 𝟙 c := Subsingleton.elim _ _
          subst this
          ext x
          simp [G] }
      apply mono_of_factor F X G α c
      intro x y hxy
      simp [α] at hxy
      obtain ⟨-, h2⟩ := Sigma.mk.inj_iff.mp hxy
      have h3 := eq_of_heq h2
      exact (Prod.mk.inj h3).2
    · intro hfull
      obtain ⟨f, hf⟩ := F.map_surjective (X := ⟨()⟩) (Y := ⟨()⟩)
        (Multiplicative.ofAdd (1 : ZMod 2) : SingleObj.star M ⟶ SingleObj.star M)
      have hf1 : f = 𝟙 _ := Subsingleton.elim _ _
      rw [hf1, CategoryTheory.Functor.map_id] at hf
      have : (Multiplicative.ofAdd (1 : ZMod 2) : M) = 1 := by rw [← hf]; rfl
      exact absurd this (by decide)
  · let F : Fin 2 ⥤ Discrete Unit := (Functor.const (Fin 2)).obj ⟨()⟩
    let X : Fin 2 ⥤ Type :=
      ComposableArrows.mk₁ (TypeCat.ofHom (fun (_ : Bool) => PUnit.unit) : Bool ⟶ PUnit)
    refine ⟨Fin 2, Discrete Unit, inferInstance, inferInstance, F,
      ⟨fun {a b} f g _ => Subsingleton.elim f g⟩, ?_⟩
    intro h
    have hm := h X 0
    rw [mono_iff_injective] at hm
    let η : X ⟶ F ⋙ F.lan.obj X := F.lanUnit.app X
    let f : (0 : Fin 2) ⟶ 1 := homOfLE (by decide)
    have e := fun x => NatTrans.naturality_apply η f x
    have hF : (F ⋙ F.lan.obj X).map f = 𝟙 _ := by
      simp only [Functor.comp_map, F, Functor.const_obj_map, CategoryTheory.Functor.map_id]
    have key : η.app 0 true = η.app 0 false := by
      have h1 := e true
      have h2 := e false
      rw [hF] at h1 h2
      simp only [types_id_apply] at h1 h2
      rw [← h1, ← h2]
      rfl
    have h' : (true : Bool) = false := hm key
    exact Bool.noConfusion h'
