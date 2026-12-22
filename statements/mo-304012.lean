import Mathlib

/-!
# A normal abelian Sylow 2-subgroup from a large odd character degree

Source: https://mathoverflow.net/questions/304012
Credit: @petepp2

Let `G` be a finite group with `|G| = 2^α n`, `n` odd, `α > 0`. Suppose that `n` is the largest
degree of an irreducible complex character of `G`, and that `n² > |G| / 2`. Does `G` have a
normal abelian Sylow 2-subgroup? (Known when `G'' = 1`.)

Irreducible character degrees are the dimensions of the simple objects of the category of
finite-dimensional complex representations. We state the positive answer.
-/

namespace OMA.S_mo_304012

/-- MathOverflow 304012: under the hypotheses, the Sylow 2-subgroup is normal and abelian. -/
theorem main : ∀ (G : Type) [Group G] [Fintype G] (α n : ℕ), 0 < α → Odd n →
    Fintype.card G = 2 ^ α * n →
    (∃ V : FDRep ℂ G, CategoryTheory.Simple V ∧ Module.finrank ℂ V = n) →
    (∀ V : FDRep ℂ G, CategoryTheory.Simple V → Module.finrank ℂ V ≤ n) →
    Fintype.card G < 2 * n ^ 2 →
    ∃ P : Sylow 2 G, (P : Subgroup G).Normal ∧ ∀ x ∈ (P : Subgroup G), ∀ y ∈ (P : Subgroup G),
      x * y = y * x := by
  sorry

end OMA.S_mo_304012
