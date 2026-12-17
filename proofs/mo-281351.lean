import OMAStatements.S_mo_281351
import Mathlib

open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_281351

universe u u' v v'

theorem adm_iff {C : Type u} {D : Type u'} [Category.{v} C] [Category.{v'} D]
    {F : C ⥤ D} {U : D ⥤ C} (adj : F ⊣ U)
    {B X : D} {I : C} (q : U.obj B ⟶ I) (h : B ⟶ X) :
    OMA.S_mo_281351.Admissible U q h ↔
      ∃ g : F.obj I ⟶ X, F.map q ≫ g = adj.counit.app B ≫ h := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨F.map k ≫ adj.counit.app X, ?_⟩
    rw [← Category.assoc, ← F.map_comp, hk]
    simp
  · rintro ⟨g, hg⟩
    refine ⟨adj.unit.app I ≫ U.map g, ?_⟩
    have h1 : q ≫ adj.unit.app I = adj.unit.app (U.obj B) ≫ U.map (F.map q) :=
      (adj.unit_naturality q).symm
    rw [← Category.assoc, h1, Category.assoc, ← U.map_comp, hg, U.map_comp,
      ← Category.assoc, adj.right_triangle_components, Category.id_comp]

end OMA.P_mo_281351

open OMA.P_mo_281351 in
theorem OMA.solution : type_of% @OMA.S_mo_281351.main := by
  intro C D _ _ F U _ adj B I q _
  have hFq : Epi (F.map q) := by
    have : F.PreservesEpimorphisms := Functor.preservesEpimorphisms_of_adjunction adj
    infer_instance
  constructor
  · rintro ⟨P, p, hp, huniv⟩
    obtain ⟨k, hk⟩ := (adm_iff adj q p).1 hp
    have hc : IsColimit (PushoutCocone.mk p k hk.symm) := by
      refine PushoutCocone.IsColimit.mk _ (fun s => ?_) ?_ ?_ ?_
      · exact Classical.choose (huniv s.pt s.inl ((adm_iff adj q s.inl).2 ⟨s.inr, s.condition.symm⟩))
      · intro s
        exact (Classical.choose_spec (huniv s.pt s.inl
          ((adm_iff adj q s.inl).2 ⟨s.inr, s.condition.symm⟩))).1
      · intro s
        have e := (Classical.choose_spec (huniv s.pt s.inl
          ((adm_iff adj q s.inl).2 ⟨s.inr, s.condition.symm⟩))).1
        rw [← cancel_epi (F.map q)]
        rw [← Category.assoc, hk, Category.assoc, e, s.condition]
      · intro s m h1 h2
        exact (Classical.choose_spec (huniv s.pt s.inl
          ((adm_iff adj q s.inl).2 ⟨s.inr, s.condition.symm⟩))).2 m h1
    exact ⟨⟨⟨_, hc⟩⟩⟩
  · intro hP
    refine ⟨pushout (adj.counit.app B) (F.map q), pushout.inl _ _, ?_, ?_⟩
    · exact (adm_iff adj q _).2 ⟨pushout.inr _ _, pushout.condition.symm⟩
    · intro X h hh
      obtain ⟨g, hg⟩ := (adm_iff adj q h).1 hh
      refine ⟨pushout.desc h g hg.symm, pushout.inl_desc _ _ _, ?_⟩
      intro d hd
      apply pushout.hom_ext
      · rw [hd, pushout.inl_desc]
      · rw [pushout.inr_desc, ← cancel_epi (F.map q), hg, ← Category.assoc,
          ← pushout.condition, Category.assoc, hd]
