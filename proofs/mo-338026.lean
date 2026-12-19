import OMAStatements.S_mo_338026
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  intro h
  have key := h Bool ({true} : Set Bool) ({false} : Set Bool)
    (isOpen_discrete _).isLocallyClosed (isOpen_discrete _).isLocallyClosed
    (by ext b; cases b <;> simp)
    (by
      rw [closure_discrete]
      intro hsub
      have := hsub (Set.mem_singleton true)
      simp at this)
    (fun _ => (HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.up ℤ) 0).obj
      (ModuleCat.of ℚ ℚ))
    (fun _ => ModuleCat.of ℚ ℚ)
    (by
      intro x i
      by_cases hi : i = 0
      · subst hi
        exact (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (ModuleCat.of ℚ ℚ)).toLinearEquiv.symm.finiteDimensional
      · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
          (ModuleCat.of ℚ ℚ) i hi
        have := ModuleCat.subsingleton_of_isZero hz
        infer_instance)
    ⟨0, 0, fun x i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i
      (by omega)⟩
    (fun x => ⟨Iso.refl _⟩)
  obtain ⟨i, h1, h2⟩ := key
  obtain ⟨e⟩ := h1 ⟨true, rfl⟩
  have hz := h2 false (by simp)
  have hz' : IsZero (ModuleCat.of ℚ ℚ) := hz.of_iso e.symm
  have := ModuleCat.subsingleton_of_isZero hz'
  exact one_ne_zero (Subsingleton.elim (1 : ℚ) 0)
