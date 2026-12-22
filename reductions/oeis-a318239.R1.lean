import OMAStatements.S_oeis_a318239

/-!
# Reduction of OEIS A318239

The target is a **three-fold conjunction of `IsGreatest` claims about different sets**:

1. `IsGreatest {k | IsRecord k ∧ k.Prime} 11` — among record indices that are prime, `11` is the largest.
2. `IsGreatest {k | IsRecord k ∧ Squarefree k} 42` — among record indices that are squarefree, `42` is the largest.
3. `IsGreatest {k | IsRecord k ∧ Odd k} 45` — among record indices that are odd, `45` is the largest.

The three sets are different (`k.Prime`, `Squarefree k`, `Odd k`), so each `IsGreatest` claim is an independent
statement: members of one set say nothing about another, and a maximality result for one predicate gives no
information about a different predicate. Note the split is at the **conjunction**, not inside any single
`IsGreatest` (splitting a single `IsGreatest` into membership + upper bound is the taken shape); here each conjunct
remains a complete maximality claim, so the decomposition is clean. `main` regroups them.
-/

namespace OMA.R_oeis_a318239_R1

open OMA.S_oeis_a318239

/-- The largest prime record index is `11`. -/
def H1 : Prop := IsGreatest {k : ℕ | IsRecord k ∧ k.Prime} 11

/-- The largest squarefree record index is `42`. -/
def H2 : Prop := IsGreatest {k : ℕ | IsRecord k ∧ Squarefree k} 42

/-- The largest odd record index is `45`. -/
def H3 : Prop := IsGreatest {k : ℕ | IsRecord k ∧ Odd k} 45

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a318239.main := by
  intro h1 h2 h3
  exact ⟨h1, h2, h3⟩

end OMA.R_oeis_a318239_R1
