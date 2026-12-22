import Mathlib

/-!
# Quotient of a `F_n` group which is `F_n`

Source: https://mathoverflow.net/questions/455414
Credit: @yhay81

The question recalls two known facts: quotients of finitely generated groups are finitely
generated, and the quotient of a finitely presented group `G` by a normal subgroup `N` is finitely
presented if and only if `N` is the normal closure of a finite subset of `G`. It then asks for
similar statements for the higher finiteness properties `F_n`.

Stated here: the two known facts, as a conjunction, with Mathlib's `Group.FG`,
`Group.IsFinitelyPresented` and `Subgroup.IsFinitelyNormallyGenerated` (being the normal closure
of a finite set).

Not stated here: the question about the finiteness properties `F_n` for `n ≥ 3`.
-/

namespace OMA.S_mo_455414

/-- Quotients of finitely generated groups are finitely generated, and a quotient `G ⧸ N` of a
finitely presented group `G` is finitely presented iff `N` is finitely normally generated. -/
theorem main :
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], Group.FG G → Group.FG (G ⧸ N)) ∧
    (∀ (G : Type) [Group G] (N : Subgroup G) [N.Normal], Group.IsFinitelyPresented G →
      (Group.IsFinitelyPresented (G ⧸ N) ↔ N.IsFinitelyNormallyGenerated)) := by
  sorry

end OMA.S_mo_455414
