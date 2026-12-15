import OMAStatements.S_mo_206188
import Mathlib

/-!
# Reduction of MathOverflow 206188 (relative fundamental theorem of cyclic groups)

If `H` is normal in `G`, the intermediate subgroups `H ≤ K ≤ G` correspond to the subgroups of
`G / H`, with `|K| = |H| · |K / H|`. So the hypothesis says that `G / H` has at most one subgroup
of each order, hence `G / H` is cyclic (the classical theorem), and a lift `g` of a generator gives
`⟨H, g⟩ = G`. `H1` is this case.

`H2` is the remaining case: non-normal `H`. This is where the question lives (the relative
version for core-free and other non-normal `H`); it is open.
-/

namespace OMA.R_mo_206188_R1

/-- The normal case, by the fundamental theorem of cyclic groups for `G / H`. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

/-- The open case: subgroups that are not normal. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), ¬ H.Normal →
    (∀ K L : Subgroup G, H ≤ K → H ≤ L → Nat.card K = Nat.card L → K = L) →
    ∃ g : G, H ⊔ Subgroup.zpowers g = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_206188.main := by
  intro h1 h2 G _ _ H hK
  by_cases h : H.Normal
  · exact h1 G H h hK
  · exact h2 G H h hK

end OMA.R_mo_206188_R1
