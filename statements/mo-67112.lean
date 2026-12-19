import Mathlib

/-!
# On homeomorphic compact connected topological groups

Source: https://mathoverflow.net/questions/67112
Credit: @isaiahadams7

The post asks:
'Now my question is: If $G_{1}$ and $G_{2}$ are two compact, connected topological groups which
are homeomorphic as topological space, are there any isomorphism theorems?'

`main` states the weakest natural isomorphism theorem the post could be after: any two compact,
connected, Hausdorff topological groups that are homeomorphic as topological spaces are isomorphic
as (abstract) groups. Refuting it also refutes isomorphism as topological groups, since every
isomorphism of topological groups is in particular a group isomorphism. The answer is negative, so
it is meant to be refuted.

Reading choices:
* 'are there any isomorphism theorems?' is read, following the title of the earlier question the
  post quotes ('If compact connected Lie groups are homeomorphic as topological space, are they
  isomorphic as Lie groups?'), as: must the two groups be isomorphic? We take the weakest kind of
  isomorphism between the groups themselves, abstract group isomorphism, Mathlib's `MulEquiv`
  (`G ≃* H`), so the refutation covers isomorphism as topological groups as well.
* Topological groups are Mathlib's `Group` plus `TopologicalSpace` plus `IsTopologicalGroup`.
  We add the Hausdorff hypothesis `T2Space` to both groups (compact groups are usually assumed
  Hausdorff). This only strengthens a refutation, and it excludes the trivial example with the
  indiscrete topology from the comments.
* Groups live in `Type` (universe 0); any counterexample of interest lives there.
* The answer is read as no: `main` is the claim that homeomorphic implies isomorphic as
  topological groups, and it is expected to be false.

Disclosure: Kevin Buzzard first suggested the p-adic integers, then withdrew it since they are not
connected. Colin Reid commented that any group with the indiscrete topology is an example (this
is excluded by the Hausdorff hypothesis). Fernando Muro answered that for homotopy equivalence
instead of homeomorphism there are infinitely many non-isomorphic topological groups homotopy
equivalent to $S^3$ (Rector), but these are not compact. Steven Gubkin linked the earlier
question mathoverflow.net/questions/44060, and Kevin Buzzard commented that it seems to answer the
question; the refutation here may therefore be a known result. No explicit Hausdorff counterexample
is written out on this page itself.
-/

namespace OMA.S_mo_67112

/-- Any two compact, connected, Hausdorff topological groups which are homeomorphic as
topological spaces are isomorphic as groups. -/
theorem main : ∀ (G H : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [ConnectedSpace G] [T2Space G]
    [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [CompactSpace H] [ConnectedSpace H] [T2Space H],
    Nonempty (G ≃ₜ H) → Nonempty (G ≃* H) := by
  sorry

end OMA.S_mo_67112
