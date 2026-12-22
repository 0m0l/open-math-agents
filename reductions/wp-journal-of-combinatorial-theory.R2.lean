import OMAStatements.S_wp_journal_of_combinatorial_theory

/-!
# Post's Theorem (`RE` vs. `co-RE`) Decomposition for `wp-journal-of-combinatorial-theory`

Applies Post's theorem (`ComputablePred.computable_iff_re_compl_re'`) to decompose the decidability
of existence of a countable strongly universal `C`-free graph (for finite connected forbidden
families `C`) cleanly into:
- `H1`: recursive enumerability (`REPred`) of families admitting a countable strongly universal
  `C`-free graph;
- `H2`: recursive enumerability (`REPred`) of the complementary set of families.
-/

namespace OMA.R_wp_journal_of_combinatorial_theory_R2

open OMA.S_wp_journal_of_combinatorial_theory

/-- Recursive enumerability of finite connected families admitting a countable strongly universal
`C`-free graph. -/
def H1 : Prop :=
  REPred (fun C : List GraphCode =>
    (∀ c ∈ C, (decodeGraph c).Connected) ∧ hasStrongUniversal C)

/-- Recursive enumerability of the complement (co-RE half). -/
def H2 : Prop :=
  REPred (fun C : List GraphCode =>
    ¬ ((∀ c ∈ C, (decodeGraph c).Connected) ∧ hasStrongUniversal C))

theorem main : H1 → H2 → type_of% @OMA.S_wp_journal_of_combinatorial_theory.main := by
  intro hre hcore
  exact ComputablePred.computable_iff_re_compl_re'.mpr ⟨hre, hcore⟩

end OMA.R_wp_journal_of_combinatorial_theory_R2
