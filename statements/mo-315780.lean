import Mathlib

/-!
# Irreducible characters of p-groups divide the regular character

Source: https://mathoverflow.net/questions/315780
Credit: @petepp2

Let `ρ` be the regular character of a finite group `G` (`ρ(1) = |G|`, `ρ(g) = 0` otherwise). An
irreducible character `α` divides `ρ` if `αβ = ρ` pointwise for some generalized character `β`
(an integer combination of irreducible characters). This fails for some solvable groups (orders
72, 120). Is there a `p`-group with an irreducible character not dividing `ρ`? The poser expects
not.

Irreducible characters are the characters of simple finite-dimensional complex representations.
We state that every irreducible character of a finite `p`-group divides `ρ`.
-/

namespace OMA.S_mo_315780

open Classical in
/-- The regular character. -/
noncomputable def regChar (G : Type) [Group G] [Fintype G] (g : G) : ℂ :=
  if g = 1 then (Fintype.card G : ℂ) else 0

/-- MathOverflow 315780: in a finite `p`-group every irreducible character divides the regular
character. -/
theorem main : ∀ (p : ℕ) (G : Type) [Group G] [Fintype G], p.Prime → IsPGroup p G →
    ∀ V : FDRep ℂ G, CategoryTheory.Simple V →
      ∃ β ∈ AddSubgroup.closure {f : G → ℂ | ∃ W : FDRep ℂ G, CategoryTheory.Simple W ∧
          f = W.character},
        ∀ g : G, V.character g * β g = regChar G g := by
  sorry

end OMA.S_mo_315780
