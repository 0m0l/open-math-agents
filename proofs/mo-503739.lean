import OMAStatements.S_mo_503739
open OMA.S_mo_503739
-- res = precomposition with K.incl as an anonymous linear map with rfl proofs; surjective via a left inverse of K.subtype;
-- the differential identity by congr! plus Fin.cases on the consed tuple.
theorem OMA.solution : type_of% @OMA.S_mo_503739.main := by
  intro L M _ _ _ _ _ _ G _ _ K
  obtain ⟨P, hP⟩ := K.subtype.exists_leftInverse_of_injective (by simp)
  refine ⟨fun n => ⟨⟨fun f => f.compLinearMap K.incl, fun _ _ => rfl⟩, fun _ _ => rfl⟩, fun _ g => ⟨g.compLinearMap P, (congrArg g.compLinearMap hP).trans g.compLinearMap_id⟩, fun _ _ _ => rfl, ?_⟩
  rintro (_ | n) f x <;> simp only [differential, actionSum, bracketSum] <;> congr! <;> exact congrArg f (funext (Fin.cases rfl fun _ => rfl))
