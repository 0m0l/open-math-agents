import FormalConjectures.ErdosProblems.«340»

/-!
# Reduction of positive density of the greedy Sidon difference set to its cofinite version
Credit: @

`erdos_340.variants.cofinite_sub` is the stronger conjecture that *all but finitely many*
integers lie in the difference set `A - A` of the greedy Sidon sequence `A`.  A cofinite set
has natural density `1`, so this implies that `A - A` has positive density, which is
`erdos_340.variants.sub_hasPosDensity`.

`H1` is the cofinite statement, `H2` the deduction of positive density from it.  Proving `H1`
closes the problem; `H2` uses only that a cofinite subset of `ℕ` has density one.
-/

open Filter
open scoped Pointwise
open Erdos340

namespace OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1

/-- The stronger statement: all but finitely many integers lie in `A - A`. -/
def H1 : Prop :=
  ∀ᶠ n in cofinite, n ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon

/-- A cofinite difference set has positive natural density. -/
def H2 : Prop :=
  (∀ᶠ n in cofinite, n ∈ Set.range Finset.greedySidon - Set.range Finset.greedySidon) →
    Set.HasPosDensity (Set.range Finset.greedySidon - Set.range Finset.greedySidon)

theorem main : H1 → H2 → type_of% @Erdos340.erdos_340.variants.sub_hasPosDensity := by
  intro h1 h2
  exact h2 h1

end OMA.R_Erdos340_erdos_340_variants_sub_hasPosDensity_R1
