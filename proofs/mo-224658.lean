import OMAStatements.S_mo_224658
import Mathlib

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_224658.main := by
  intro C D _ _ R f g e
  refine ⟨fun a => e ≪≫ R.mapIso a ≪≫ e.symm, fun a => ⟨?_, fun b hb => ?_⟩, ?_, fun a b => ?_⟩
  · show (e.hom ≫ R.map a.hom ≫ e.inv) ≫ e.hom = _
    simp
  · ext
    show b.hom = e.hom ≫ R.map a.hom ≫ e.inv
    rw [← Category.assoc, ← hb]
    simp
  · ext
    show e.hom ≫ R.map (𝟙 g) ≫ e.inv = 𝟙 f
    simp
  · ext
    show e.hom ≫ R.map (a.hom ≫ b.hom) ≫ e.inv = (e.hom ≫ R.map a.hom ≫ e.inv) ≫ (e.hom ≫ R.map b.hom ≫ e.inv)
    simp
