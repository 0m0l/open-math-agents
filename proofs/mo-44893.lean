import OMAStatements.S_mo_44893
import Mathlib
-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits in
theorem OMA.solution : type_of% @OMA.S_mo_44893.main := by
  intro h
  have hc := isColimitOfPreserves (yoneda (C := Type)) (Types.binaryCoproductColimit PUnit PUnit)
  have he := isColimitOfPreserves ((evaluation _ _).obj (Opposite.op (PUnit ⊕ PUnit : Type))) hc
  obtain ⟨j, x, hx⟩ := Types.jointly_surjective_of_isColimit he (𝟙 (PUnit ⊕ PUnit : Type))
  rcases j with ⟨_ | _⟩
  · simp only [Types.binaryCoproductCocone] at hx
    erw [yoneda_map_app] at hx
    simp only [BinaryCofan.mk] at hx
    have := ConcreteCategory.congr_hom hx (Sum.inr PUnit.unit : (PUnit ⊕ PUnit : Type))
    simp at this
    change Sum.inl _ = Sum.inr _ at this
    cases this
  · simp only [Types.binaryCoproductCocone] at hx
    erw [yoneda_map_app] at hx
    simp only [BinaryCofan.mk] at hx
    have := ConcreteCategory.congr_hom hx (Sum.inl PUnit.unit : (PUnit ⊕ PUnit : Type))
    simp at this
    change Sum.inr _ = Sum.inl _ at this
    cases this
