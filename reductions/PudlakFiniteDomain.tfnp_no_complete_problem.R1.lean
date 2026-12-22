import FormalConjectures.Paper.PudlakFiniteDomainConjectures

/-!
# Monomial Solution-Length Normalization Reduction for `tfnp_no_complete_problem`

Splits `PudlakFiniteDomain.tfnp_no_complete_problem` (Megiddo–Papadimitriou [MP91];
Pudlák [Pu17]) into:
- `H1`: Monomial solution-length normalization and transitivity of search-problem reductions:
  every `T : TFNPProblem` reduces to a problem `T'` with a canonical monomial solution-length
  bound `T'.p = X ^ d + C d`, and `TFNPProblem.Reduces` is transitive.
- `H2`: Open conjecture restricted to monomial-bounded problems: no `T : TFNPProblem` whose
  solution-length bound has the form `X ^ d + C d` is complete for `TFNP`.
-/

namespace OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1

/-- Every `TFNPProblem` reduces to one with a canonical monomial solution-length bound
`X ^ d + C d`, and `TFNPProblem.Reduces` is transitive. -/
def H1 : Prop :=
  (∀ T : PudlakFiniteDomain.TFNPProblem,
    ∃ T' : PudlakFiniteDomain.TFNPProblem,
      (∃ d : ℕ, T'.p = Polynomial.X ^ d + Polynomial.C d) ∧ T.Reduces T') ∧
  (∀ S T U : PudlakFiniteDomain.TFNPProblem,
    S.Reduces T → T.Reduces U → S.Reduces U)

/-- Open conjecture restricted to monomial-bounded `TFNP` problems: no total NP search problem
with solution-length bound `X ^ d + C d` is complete for `TFNP`. -/
def H2 : Prop :=
  ¬∃ T : PudlakFiniteDomain.TFNPProblem,
    (∃ d : ℕ, T.p = Polynomial.X ^ d + Polynomial.C d) ∧ T.IsComplete

theorem main : H1 → H2 → type_of% @PudlakFiniteDomain.tfnp_no_complete_problem := by
  rintro ⟨hnorm, htrans⟩ h2 ⟨T, hT⟩
  obtain ⟨T', hT'p, hTT'⟩ := hnorm T
  exact h2 ⟨T', hT'p, fun S => htrans S T T' (hT S) hTT'⟩

end OMA.R_PudlakFiniteDomain_tfnp_no_complete_problem_R1
