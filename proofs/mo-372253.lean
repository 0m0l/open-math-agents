import OMAStatements.S_mo_372253
import Mathlib

-- Problem: mo-372253
-- Upstream: https://mathoverflow.net/questions/372253
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_372253

open CategoryTheory Limits OMA.S_mo_372253

universe u v w

lemma transfer {I : Type v} [SmallCategory I] {D : Type u} [Category.{w} D]
    {F G : D ⥤ SSet.{v}} (e : F ≅ G) {P : I ⥤ D} (c : Cone P)
    (hc : SpaceLimit (F.mapCone c)) : SpaceLimit (G.mapCone c) := by
  intro K
  constructor
  · intro t
    obtain ⟨u, H, h⟩ := (hc K).1 (t ≫ Functor.whiskerLeft P e.inv)
    refine ⟨u ≫ e.hom.app c.pt, H ≫ Functor.whiskerLeft P e.hom, ?_⟩
    intro i
    obtain ⟨h₀, h₁⟩ := h i
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, comparison,
      Functor.mapCone_pt, Functor.mapCone_π_app] at h₀ h₁ ⊢
    constructor
    · rw [← Category.assoc, h₀]
      simp only [Category.assoc, e.hom.naturality]
    · rw [← Category.assoc, h₁]
      simp
  · rintro u v ⟨H, h⟩
    have aux (a : K ⟶ (G.mapCone c).pt) (i : I) :
        (comparison (G.mapCone c) a).app i ≫ e.inv.app (P.obj i) =
          (comparison (F.mapCone c) (a ≫ e.inv.app c.pt)).app i := by
      simp only [comparison, Functor.mapCone_π_app, Category.assoc, e.inv.naturality]
    obtain ⟨L, hl, hr⟩ := (hc K).2 (u ≫ e.inv.app c.pt) (v ≫ e.inv.app c.pt)
      ⟨H ≫ Functor.whiskerLeft P e.inv, fun i => by
        simp only [NatTrans.comp_app, Functor.whiskerLeft_app, ← Category.assoc,
          (h i).1, (h i).2, aux, and_self]⟩
    refine ⟨L ≫ e.hom.app c.pt, ?_, ?_⟩
    · rw [← Category.assoc, hl]
      simp
    · rw [← Category.assoc, hr]
      simp

end OMA.Aux_mo_372253

theorem OMA.solution : type_of% @OMA.S_mo_372253.main := by
  intro I _ C _ _ _ _ _ A curry J _ F U c hc T
  obtain ⟨e⟩ := curry T
  exact OMA.Aux_mo_372253.transfer e (F.mapCocone c).op (hc _)
