import OMAStatements.S_mo_426901
import Mathlib

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_426901.main := by
  intro C _ _ A B X i j _ _ _ _ hI
  have : HasBinaryBiproduct A B := HasBinaryBiproduct.of_hasBinaryCoproduct A B
  have hm : Mono (biprod.desc i j) := by
    apply Preadditive.mono_of_cancel_zero
    intro P g hg
    have h0 : (g ≫ biprod.fst) ≫ i = (-(g ≫ biprod.snd)) ≫ j := by
      have e : g = biprod.lift (g ≫ biprod.fst) (g ≫ biprod.snd) := by
        apply biprod.hom_ext <;> simp
      rw [e, biprod.lift_desc] at hg
      rw [Preadditive.neg_comp, eq_neg_iff_add_eq_zero]
      exact hg
    have hf : (pullback.fst i j : pullback i j ⟶ A) = 0 := hI.hom_ext _ _
    have hs : (pullback.snd i j : pullback i j ⟶ B) = 0 := hI.hom_ext _ _
    have ha : g ≫ biprod.fst = 0 := by
      rw [← pullback.lift_fst _ _ h0, hf, Limits.comp_zero]
    have hb : -(g ≫ biprod.snd) = 0 := by
      rw [← pullback.lift_snd _ _ h0, hs, Limits.comp_zero]
    apply biprod.hom_ext
    · simpa using ha
    · simpa using hb
  have e : coprod.desc i j = (biprod.isoCoprod A B).inv ≫ biprod.desc i j := by
    apply coprod.hom_ext <;> simp [biprod.isoCoprod_inv]
  rw [e]
  infer_instance
