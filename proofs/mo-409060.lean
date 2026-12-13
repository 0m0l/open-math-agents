import OMAStatements.S_mo_409060
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_409060.main :=
  ⟨⟨grpTypeEquivalenceGrp,
    CategoryTheory.NatIso.ofComponents (fun _ => CategoryTheory.Iso.refl _)
      (by first | cat_disch | (intros; rfl) | (intros; ext; rfl))⟩⟩
