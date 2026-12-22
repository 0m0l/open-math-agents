import OMAStatements.S_arxiv_2511_02111
/- References:
Shruthi Sridhar-Shapiro, Families of Arcs in 4-Manifolds and Maps of Configuration Spaces, Lemma 2.7.12, 2025, https://arxiv.org/abs/2511.02111
-/

open unitInterval OMA.S_arxiv_2511_02111

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_02111.main := by
  intro n X _ h
  let twist : C((Fin n → I) × I × I × I, X) :=
    ⟨fun p => h (p.1, Set.Icc.convexComb p.2.1 p.2.2.1 p.2.2.2), by fun_prop⟩
  refine ⟨twist, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro u a b
    apply congrArg (fun z : I => h (u, z))
    apply Subtype.ext
    simp [Set.Icc.convexComb, fold, unitInterval.symm] <;> ring
