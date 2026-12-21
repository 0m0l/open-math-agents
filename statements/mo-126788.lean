import Mathlib

/-!
# The uniform boundedness principle

Source: https://mathoverflow.net/questions/126788
Credit: @vince-gonzalez

The post asks how to define a uniformly bounded dual of a group out of its uniformly bounded
representations on a Hilbert space, and what topology that dual should carry.

Formalized here is the theorem that makes "uniformly bounded" a usable condition in the first
place: a family of continuous linear maps from a Banach space which is bounded at each point is
bounded in operator norm. A uniformly bounded representation is precisely a family of operators
with a common norm bound, and Banach-Steinhaus says such a bound already follows from pointwise
bounds.

NOT captured: groups, representations, irreducibility, Hilbert space structure, the Fell topology,
positive definite functions, diagonal matrix coefficients, the unitary dual, and the definition and
topology the post is asking for.
-/

namespace OMA.S_mo_126788

theorem main : ∀ (E F : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (ι : Type) (g : ι → E →L[ℝ] F),
    (∀ x, ∃ C, ∀ i, ‖g i x‖ ≤ C) → ∃ C', ∀ i, ‖g i‖ ≤ C' := by
  sorry

end OMA.S_mo_126788
