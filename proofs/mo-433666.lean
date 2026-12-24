import OMAStatements.S_mo_433666

open OMA.S_mo_433666

namespace OMA.P_mo_433666

lemma divisionRing_finiteRepresentationType (K : Type) [DivisionRing K] :
    FiniteRepresentationType K := by
  classical
  refine ⟨1, fun _ => ModuleCat.of K K, ?_, ?_⟩
  · intro k
    refine ⟨inferInstanceAs (Nontrivial K), ?_⟩
    intro U V h
    change Submodule K K at U V
    rcases eq_bot_or_eq_top U with hU | hU
    · exact Or.inl hU
    · exact Or.inr (by simpa [hU] using h.disjoint)
  · intro M
    let B := Module.Free.chooseBasis K M
    refine ⟨Module.Free.ChooseBasisIndex K M, fun _ => 0, ?_⟩
    exact ⟨B.repr.trans (finsuppLequivDFinsupp K)⟩

end OMA.P_mo_433666

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_433666.main) := by
  intro h
  obtain ⟨number, _⟩ :=
    h ℝ (OMA.P_mo_433666.divisionRing_finiteRepresentationType ℝᵐᵒᵖ)
  exact not_injective_uncountable_countable
    (fun x : ℝ => number (MulOpposite.op x))
    (number.injective.comp MulOpposite.op_injective)
