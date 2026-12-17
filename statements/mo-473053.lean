import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion

/-!
# Test words in the free profinite group of rank two

[MathOverflow question 473053](https://mathoverflow.net/questions/473053) by Shri.
Credit @deepqntm.

An element is a test element if each endomorphism fixing it is an
automorphism. Use all group endomorphisms in the free group and continuous
group endomorphisms in its profinite completion. The question asks for the
equivalence for all words, with nonidentity commutator words mentioned as a
particular class.
-/

namespace OMA.S_mo_473053

open ProfiniteGrp.ProfiniteCompletion

abbrev F₂ := FreeGroup (Fin 2)

abbrev completedF₂ : ProfiniteGrp := completion (GrpCat.of F₂)

/-- Does the canonical map to the profinite completion preserve and reflect
the test element property? A bijective continuous endomorphism of a profinite
group is a topological automorphism by compactness and Hausdorffness. -/
theorem main :
    ∀ w : F₂,
      (∀ f : F₂ →* F₂, f w = w → Function.Bijective f) ↔
        (∀ f : completedF₂ →* completedF₂, Continuous f →
          f (etaFn (GrpCat.of F₂) w) = etaFn (GrpCat.of F₂) w → Function.Bijective f) := by
  sorry

end OMA.S_mo_473053
