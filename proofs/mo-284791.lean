import OMAStatements.S_mo_284791

open OMA.S_mo_284791

namespace OMA.P_mo_284791

open CategoryTheory Opposite

universe u

theorem hasLift_iff {C : Type u} [SmallCategory C] (F : C ⥤ Type u) {X Y : C} (f : X ⟶ Y)
    (x : F.obj X) (y : F.obj Y) : HasLift F f x y ↔ F.map f x = y := by
  constructor
  · rintro ⟨h, hh⟩
    rw [← hh]
    exact h.2
  · intro h
    exact ⟨⟨f, h⟩, rfl⟩

theorem faithful_iff_inj {C : Type u} [SmallCategory C] (F : C ⥤ Type u) :
    F.Faithful ↔ ∀ (c X : C), Function.Injective (fun f : c ⟶ X => F.map f) := by
  constructor
  · intro h c X f g hfg
    exact F.map_injective hfg
  · intro h
    exact ⟨fun {c X} f g hfg => h c X hfg⟩

theorem key {C : Type u} [SmallCategory C] (F : C ⥤ Type u)
    (L : (Cᵒᵖ ⥤ Type u) ⥤ Type u) (R : Type u ⥤ Cᵒᵖ ⥤ Type u)
    (adj : L ⊣ R) (e : F ≅ uliftYoneda.{u} ⋙ L) {c X : C} (f g : c ⟶ X) :
    (adj.unit.app (uliftYoneda.{u}.obj X)).app (op c) (ULift.up f) =
      (adj.unit.app (uliftYoneda.{u}.obj X)).app (op c) (ULift.up g) ↔ F.map f = F.map g := by
  have hf : ∀ f : c ⟶ X, (adj.unit.app (uliftYoneda.{u}.obj X)).app (op c) (ULift.up f) =
      uliftYonedaEquiv.{u} (uliftYoneda.{u}.map f ≫ adj.unit.app (uliftYoneda.{u}.obj X)) := by
    intro f
    rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]
  have hL : ∀ f : c ⟶ X, L.map (uliftYoneda.{u}.map f) = e.inv.app c ≫ F.map f ≫ e.hom.app X := by
    intro f
    rw [e.hom.naturality f]
    simp
  have hA : ∀ f : c ⟶ X, (adj.homEquiv _ _).symm
      (uliftYoneda.{u}.map f ≫ adj.unit.app (uliftYoneda.{u}.obj X)) = L.map (uliftYoneda.{u}.map f) := by
    intro f
    rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_symm_unit]
    simp
  rw [hf, hf, uliftYonedaEquiv.injective.eq_iff, ← (adj.homEquiv _ _).symm.injective.eq_iff,
    hA, hA, hL, hL, cancel_epi]
  exact Iso.cancel_iso_hom_right _ _ (e.app X)

end OMA.P_mo_284791

open CategoryTheory

theorem OMA.solution : type_of% @OMA.S_mo_284791.main := by
  intro C _ F L R adj e
  refine ⟨?_, ?_⟩
  · rw [OMA.P_mo_284791.faithful_iff_inj]
    constructor
    · intro h X
      rw [NatTrans.mono_iff_mono_app]
      intro c
      rw [mono_iff_injective]
      rintro ⟨f⟩ ⟨g⟩ hfg
      have := (OMA.P_mo_284791.key F L R adj e f g).mp hfg
      rw [h _ _ this]
    · intro h c X f g hfg
      have hm := h X
      rw [NatTrans.mono_iff_mono_app] at hm
      have hi := (mono_iff_injective _).mp (hm (Opposite.op c))
      have := hi ((OMA.P_mo_284791.key F L R adj e f g).mpr hfg)
      exact congrArg ULift.down this
  · constructor
    · intro hF X Y f g H
      apply F.map_injective
      ext x
      have := (H x (F.map f x)).mp ((OMA.P_mo_284791.hasLift_iff F f x _).mpr rfl)
      rw [OMA.P_mo_284791.hasLift_iff] at this
      exact this.symm
    · intro hS
      refine ⟨fun {X Y} f g hfg => hS f g ?_⟩
      intro x y
      rw [OMA.P_mo_284791.hasLift_iff, OMA.P_mo_284791.hasLift_iff]
      exact Eq.to_iff (congrArg (fun k => k x = y) hfg)
