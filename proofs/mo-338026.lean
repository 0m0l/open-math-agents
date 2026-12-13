import OMAStatements.S_mo_338026
import Mathlib

open CategoryTheory CategoryTheory.Limits OMA.S_mo_338026

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_338026.main) := by
  intro H
  set A : Vec := ModuleCat.of ℚ ℚ with hA
  have hAnz : ¬ IsZero A := by
    intro hz
    rw [ModuleCat.isZero_iff_subsingleton] at hz
    have : (0 : ℚ) = 1 := Subsingleton.elim _ _
    norm_num at this
  set C : Cpx := (HomologicalComplex.single Vec (ComplexShape.up ℤ) 0).obj A with hC
  have hfd : ∀ i, FiniteDimensional ℚ (C.X i) := by
    intro i
    by_cases hi : i = 0
    · subst hi
      rw [hC, HomologicalComplex.single_obj_X_self]
      infer_instance
    · have hz := HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i hi
      rw [ModuleCat.isZero_iff_subsingleton] at hz
      infer_instance
  obtain ⟨i, h1, h2⟩ := H Bool {true} {false} (isOpen_discrete _).isLocallyClosed
    (isOpen_discrete _).isLocallyClosed
    (by ext b; cases b <;> simp)
    (by rw [closure_discrete]; intro h; have := h (Set.mem_singleton true); simp at this)
    (fun _ => C) (fun _ => A) (fun _ i => hfd i)
    ⟨0, 0, fun x i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 A i
      (by omega)⟩
    (fun _ => ⟨Iso.refl _⟩)
  by_cases hi : i = 0
  · subst hi
    have hz := h2 false (by simp)
    exact hAnz (hz.of_iso (HomologicalComplex.singleObjHomologySelfIso (ComplexShape.up ℤ) 0 A).symm)
  · obtain ⟨e⟩ := h1 ⟨true, rfl⟩
    have hz := HomologicalComplex.isZero_single_obj_homology (ComplexShape.up ℤ) 0 A i hi
    exact hAnz (hz.of_iso e.symm)
