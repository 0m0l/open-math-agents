import OMAStatements.S_mo_421089

open OMA.S_mo_421089

namespace OMA.P_mo_421089
open CategoryTheory CategoryTheory.Limits

theorem bij_aux {C : Type*} {D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (a : L ⊣ R) (E : D) {T : C} (e : R.obj E ≅ T)
    {X Y : C} (f : X ⟶ Y) (hf : IsIso (L.map f)) :
    Function.Bijective (fun h : Y ⟶ T => f ≫ h) := by
  constructor
  · intro h1 h2 h12
    simp only at h12
    have h3 : f ≫ (h1 ≫ e.inv) = f ≫ (h2 ≫ e.inv) := by
      rw [← Category.assoc, h12, Category.assoc]
    have h4 := congrArg (a.homEquiv X E).symm h3
    rw [a.homEquiv_naturality_left_symm f (h1 ≫ e.inv),
      a.homEquiv_naturality_left_symm f (h2 ≫ e.inv)] at h4
    rw [cancel_epi] at h4
    have h5 := (a.homEquiv Y E).symm.injective h4
    exact (cancel_mono e.inv).mp h5
  · intro k
    refine ⟨a.homEquiv Y E (inv (L.map f) ≫ (a.homEquiv X E).symm (k ≫ e.inv)) ≫ e.hom, ?_⟩
    simp only
    rw [← Category.assoc, ← a.homEquiv_naturality_left, IsIso.hom_inv_id_assoc,
      Equiv.apply_symm_apply, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end OMA.P_mo_421089

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_421089.main := by
  intro C D _ _ _ _ L R a _ _ _
  refine ⟨?_, ?_⟩
  · intro P X Y Z p q f g hpb hg
    exact (hpb.map L).isIso_fst_of_isIso
  · intro T
    constructor
    · rintro ⟨E, ⟨e⟩⟩ X Y f hf
      exact OMA.P_mo_421089.bij_aux a E e f hf
    · intro H
      have hη : IsIso (L.map (a.unit.app T)) := inferInstance
      obtain ⟨h, hh⟩ := (H (a.unit.app T) hη).2 (𝟙 T)
      simp only at hh
      have hinj := (OMA.P_mo_421089.bij_aux a (L.obj T) (Iso.refl _) (a.unit.app T) hη).1
      have h2 : h ≫ a.unit.app T = 𝟙 _ := by
        apply hinj
        simp only
        rw [← Category.assoc, hh]
        simp
      have : IsIso (a.unit.app T) := ⟨⟨h, hh, h2⟩⟩
      exact a.mem_essImage_of_unit_isIso T
