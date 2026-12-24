import OMAStatements.S_mo_131874
open OMA.S_mo_131874

-- sigma = conjugation by P.trans Q.symm after rho; invariance of form B is one simpa from hA, hB and hρA.
theorem OMA.solution : type_of% @OMA.S_mo_131874.main := fun _ _ _ P Q hA hB _ _ ρ hρ hρA =>
  ⟨(MulAut.conj (P.trans Q.symm)).toMonoidHom.comp ρ, (MulAut.conj _).injective.comp hρ, fun g x => by simpa [hB, hA] using hρA g (P.symm (Q x)), fun _ => rfl⟩
