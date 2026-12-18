import OMAStatements.S_mo_51467
import Mathlib

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor

theorem OMA.solution : type_of% @OMA.S_mo_51467.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro C D E _ _ _ J F _ _ _ _ _ _ P _
    exact ⟨(J.sheafifyCompIso F P).symm, J.toSheafify_comp_sheafifyCompIso_inv F P⟩
  · intro C D A _ _ _ J K G _ _ _ _ _
    exact ⟨G.pushforwardContinuousSheafificationCompatibility A J K⟩
  · intro C D E _ _ _ J F _ _ _
    exact J.preservesSheafification_iff_of_adjunctions_of_hasSheafCompose F _ _
