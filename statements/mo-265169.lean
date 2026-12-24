import Mathlib

/-!
# Pseudo-surface groups

Source: https://mathoverflow.net/questions/265169
Credit: @petepp2

Let `G` be a residually finite group such that every finite-index subgroup `U` satisfies
`d(U) = 2[G : U] + 2`, where `d(U)` is the minimal number of generators of `U`. This matches
Schreier's formula for the fundamental group of the closed orientable surface of genus 2. Is `G`
necessarily isomorphic to `⟨a, b, c, e | [a, b][c, e] = 1⟩`?

We state the positive answer.
-/

namespace OMA.S_mo_265169

/-- The minimal number of generators of a group. -/
noncomputable def rank (H : Type) [Group H] : ℕ :=
  sInf {k | ∃ s : Finset H, s.card = k ∧ Subgroup.closure (s : Set H) = ⊤}

/-- The commutator `[x, y] = x y x⁻¹ y⁻¹` in the free group on four letters. -/
def comm (x y : FreeGroup (Fin 4)) : FreeGroup (Fin 4) := x * y * x⁻¹ * y⁻¹

/-- The genus-2 surface group. -/
abbrev Surface2 := PresentedGroup
  ({comm (FreeGroup.of 0) (FreeGroup.of 1) * comm (FreeGroup.of 2) (FreeGroup.of 3)} :
    Set (FreeGroup (Fin 4)))

/-- MathOverflow 265169: such a group is the genus-2 surface group. -/
theorem main : ∀ (G : Type) [Group G],
    (∀ g : G, g ≠ 1 → ∃ N : Subgroup G, N.Normal ∧ N.FiniteIndex ∧ g ∉ N) →
    (∀ U : Subgroup G, U.FiniteIndex → rank U = 2 * U.index + 2) →
    Nonempty (G ≃* Surface2) := by
  sorry

end OMA.S_mo_265169
