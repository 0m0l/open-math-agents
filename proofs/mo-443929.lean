import OMAStatements.S_mo_443929
import Mathlib
open CategoryTheory OMA.S_mo_443929

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443929.main) := by
  intro H
  let R : CR := { obj a := .of ((a ⟶ .mk 1) → ℤ), map f := RingCat.ofHom (RingHom.pi fun g => Pi.evalRingHom _ (f ≫ g)), map_id _ := by ext; simp, map_comp _ _ := by ext; simp }
  obtain ⟨p, h⟩ := H R
  let x : Tot R 0 := ⟨fun _ g => (g.toOrderHom 0 : ℕ), fun a b f => funext fun g => by
    have := b.2; have := (f.toOrderHom 0).2
    simp [R, SimplexCategory.comp_toOrderHom, show f.toOrderHom 0 = 0 by ext; simp; omega]⟩
  have e (k : Fin 2) := (congrFun ((p 0 1 x 1).2 ⟨.mk 0, by simp⟩ ⟨.mk 1, le_rfl⟩ (SimplexCategory.δ k)) (𝟙 _)).symm.trans (congrFun (h 0 1 x 1 (.mk 0) le_rfl (by simp)) _)
  have := (e 0).symm.trans (e 1)
  simp [R, x, SimplexCategory.δ] at this
