import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj

/-!
# The singular simplicial set of the real line as a homotopy coherent nerve

Source: https://mathoverflow.net/questions/415947

This states the affirmative answer to the source's explicit final question for the real line.
The conclusion is an isomorphism in the category of simplicial sets. The condition
`SSet.KanComplex` is imposed on every mapping simplicial set of the enriched category.
-/

namespace OMA.S_mo_415947

open CategoryTheory

theorem main : ∃ (C : Type) (enrichment : EnrichedCategory SSet.{0} C),
    letI := enrichment
    (∀ x y : C, SSet.KanComplex (x ⟶[SSet.{0}] y)) ∧
      Nonempty ((TopCat.toSSet.obj (TopCat.of ℝ)) ≅
        SimplicialNerve (ForgetEnrichment SSet.{0} C)) := by
  sorry

end OMA.S_mo_415947
