import OMAStatements.S_mo_436400
import Mathlib

open CategoryTheory

namespace OMA.P_mo_436400

theorem aux {C D : Type} [Groupoid C] [Groupoid D] (F : C ⥤ D) {x : D} {P Qa Qb : C}
    (ha : P ⟶ Qa) (hb : P ⟶ Qb) (βa : F.obj Qa ⟶ x) (βb : F.obj Qb ⟶ x) :
    F.map ha ≫ βa = F.map hb ≫ βb ↔
      ∃! f : Qa ⟶ Qb, ha ≫ f = hb ∧ F.map f ≫ βb = βa := by
  constructor
  · intro hab
    refine ⟨Groupoid.inv ha ≫ hb, ⟨?_, ?_⟩, ?_⟩
    · rw [← Category.assoc, Groupoid.comp_inv, Category.id_comp]
    · rw [F.map_comp, Category.assoc, ← hab, ← Category.assoc, ← F.map_comp,
        Groupoid.inv_comp, F.map_id, Category.id_comp]
    · rintro g ⟨hg, _⟩
      rw [← hg, ← Category.assoc, Groupoid.inv_comp, Category.id_comp]
  · rintro ⟨f, ⟨h1, h2⟩, _⟩
    rw [← h1, F.map_comp, Category.assoc, h2]

end OMA.P_mo_436400

/-- Surjectivity via the identity lift; in a groupoid the comparison arrow is forced to be a.hom⁻¹ ≫ b.hom. -/
theorem OMA.solution : type_of% @OMA.S_mo_436400.main := by
  intro C D _ _ F x P
  constructor
  · intro φ
    refine ⟨StructuredArrow.mk (Y := CostructuredArrow.mk φ) (𝟙 P), ?_⟩
    show F.map (𝟙 P) ≫ φ = φ
    simp
  · intro a b
    exact OMA.P_mo_436400.aux F a.hom b.hom a.right.hom b.right.hom
