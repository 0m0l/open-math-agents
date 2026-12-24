import OMAStatements.S_mo_255029

open OMA.S_mo_255029
open CategoryTheory CategoryTheory.Limits

namespace OMA.P_mo_255029

theorem part1 {D : Type u} [Category.{v} D] [HasZeroMorphisms D] {A B : D}
    (e f : Extension A B) :
    EndpointOrbit e f ↔ ∃ h : e.V ≅ f.V,
      e.i ≫ h.hom ≫ f.p = 0 ∧ f.i ≫ h.inv ≫ e.p = 0 := by
  have := e.mono_i
  have := f.mono_i
  have := e.epi_p
  have := f.epi_p
  constructor
  · rintro ⟨a, b, h, h1, h2⟩
    refine ⟨h, ?_, ?_⟩
    · rw [← Category.assoc, h1, Category.assoc, f.zero, comp_zero]
    · have h3 : h.inv ≫ e.p = f.p ≫ b.inv := by
        rw [Iso.eq_comp_inv, Category.assoc, ← h2, Iso.inv_hom_id_assoc]
      rw [h3, ← Category.assoc, f.zero, zero_comp]
  · rintro ⟨h, h1, h2⟩
    obtain ⟨a1, ha1⟩ := f.lift (e.i ≫ h.hom) ((Category.assoc _ _ _).trans h1)
    obtain ⟨a2, ha2⟩ := e.lift (f.i ≫ h.inv) ((Category.assoc _ _ _).trans h2)
    obtain ⟨b1, hb1⟩ := e.desc (h.hom ≫ f.p) h1
    obtain ⟨b2, hb2⟩ := f.desc (h.inv ≫ e.p) h2
    have ea : a1 ≫ a2 = 𝟙 A := by
      rw [← cancel_mono e.i, Category.assoc, ha2, ← Category.assoc, ha1,
        Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
    have ea' : a2 ≫ a1 = 𝟙 A := by
      rw [← cancel_mono f.i, Category.assoc, ha1, ← Category.assoc, ha2,
        Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
    have eb : b1 ≫ b2 = 𝟙 B := by
      rw [← cancel_epi e.p, ← Category.assoc, hb1, Category.assoc, hb2,
        Iso.hom_inv_id_assoc, Category.comp_id]
    have eb' : b2 ≫ b1 = 𝟙 B := by
      rw [← cancel_epi f.p, ← Category.assoc, hb2, Category.assoc, hb1,
        Iso.inv_hom_id_assoc, Category.comp_id]
    exact ⟨⟨a1, a2, ea, ea'⟩, ⟨b1, b2, eb, eb'⟩, h, ha1.symm, hb1.symm⟩

end OMA.P_mo_255029

theorem OMA.solution : type_of% @OMA.S_mo_255029.main := by
  intro D _ _ A B e f
  refine ⟨OMA.P_mo_255029.part1 e f, fun hz => ⟨fun ⟨h⟩ => ?_, fun ⟨_, _, h, _⟩ => ⟨h⟩⟩⟩
  exact (OMA.P_mo_255029.part1 e f).2 ⟨h, hz _, hz _⟩
