import OMAStatements.S_mo_249090
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_249090.main := by
  intro X _ _ f g hf hg hne hsq
  rcases (isPreconnected_univ (α := X)).eq_or_eq_neg_of_sq_eq hf.continuousOn hg.continuousOn
    (fun z _ => hsq z) (fun {z} _ => hne z) with h | h
  · exact Or.inl fun z => h (Set.mem_univ z)
  · exact Or.inr fun z => h (Set.mem_univ z)
