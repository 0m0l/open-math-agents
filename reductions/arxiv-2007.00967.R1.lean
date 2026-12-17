import OMAStatements.S_arxiv_2007_00967
import Mathlib

/-!
# Reduction of arXiv:2007.00967 (the number of p-elements against the number of Sylow subgroups)

If `G` has a unique Sylow `p`-subgroup `P` (equivalently `P` is normal), the right-hand side is
`1 ^ (1 - 1/p) = 1`, and every element of `P` is a `p`-element, so the number of `p`-elements
is at least `|P|`, the `p`-part of `|G|`. `H1` is this case.

`H2` is the remaining case: groups with more than one Sylow `p`-subgroup (a non-normal Sylow
subgroup). This is where the inequality has content.
-/

namespace OMA.R_arxiv_2007_00967_R1

open OMA.S_arxiv_2007_00967

/-- The case of a normal (unique) Sylow `p`-subgroup. -/
def H1 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], Nat.card (Sylow p G) = 1 →
    (numPElements p G : ℝ) / (sylowOrder p G : ℝ) ≥
      (Nat.card (Sylow p G) : ℝ) ^ (1 - 1 / (p : ℝ))

/-- The open case: more than one Sylow `p`-subgroup. -/
def H2 : Prop :=
  ∀ (p : ℕ), p.Prime → ∀ (G : Type) [Group G] [Finite G], Nat.card (Sylow p G) ≠ 1 →
    (numPElements p G : ℝ) / (sylowOrder p G : ℝ) ≥
      (Nat.card (Sylow p G) : ℝ) ^ (1 - 1 / (p : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2007_00967.main := by
  intro h1 h2 p hp G _ _
  by_cases h : Nat.card (Sylow p G) = 1
  · exact h1 p hp G h
  · exact h2 p hp G h

end OMA.R_arxiv_2007_00967_R1
