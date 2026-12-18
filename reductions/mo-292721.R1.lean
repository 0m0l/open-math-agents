import OMAStatements.S_mo_292721
import Mathlib

/-!
# Reduction of MathOverflow 292721 (union of the conjugates of the maximal overgroups of H)

If `H` is normal in `G` and `⟨H, x⟩ = G`, conjugation by `g` fixes `H` and sends `⟨H, x⟩` to
`⟨H, g x g⁻¹⟩`, so `⟨H, g x g⁻¹⟩ = G` for every `g`. `H1` is this case.

`H2` is the remaining case: non-normal `H` (with the double-coset condition (2), which is
automatic for normal `H`). This is where the question lives; it is supported by GAP checks and
open.
-/

namespace OMA.R_mo_292721_R1

/-- The normal case, by conjugation invariance. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → H.Normal →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → OMA.S_mo_292721.DoubleCosetCond H →
      ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤

/-- The open case: subgroups that are not normal. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Finite G] (H : Subgroup G), H ≠ ⊤ → ¬ H.Normal →
    (∃ x : G, H ⊔ Subgroup.zpowers x = ⊤) → OMA.S_mo_292721.DoubleCosetCond H →
      ∃ x : G, ∀ g : G, H ⊔ Subgroup.zpowers (g * x * g⁻¹) = ⊤

theorem main : H1 → H2 → type_of% @OMA.S_mo_292721.main := by
  intro h1 h2 G _ _ H hH hx hd
  by_cases h : H.Normal
  · exact h1 G H hH h hx hd
  · exact h2 G H hH h hx hd

end OMA.R_mo_292721_R1
