import OMAReductions.R_wp_kusner_conjecture_R1

/-!
# Kusner's conjecture in dimension at least 5: splitting off dimensions 5 and 6

Step `H3` of reduction `wp-kusner-conjecture.R1` is the bound `|S| ≤ 2d` for equilateral sets in
`ℓ₁^d`, for every `d ≥ 5`. That reduction called it the open part, which is out of date.

* `H1` (`d = 5`) and `H2` (`d = 6`) are claimed in D. Gallinger, *Kusner's Conjecture in ℓ₁⁵ and
  ℓ₁⁶*, Zenodo record 22984024 (27 September 2026), an unrefereed preprint with a public Lean
  development (github.com/kusner-l1/kusnerl1-lean, Apache-2.0). They are stated here in this
  site's conventions so that the result can be ported and checked here.
* `H3` (`d ≥ 7`) is the part that remains open.

`main` is a case split on the dimension. No mathematics is proved in this file.
-/

namespace OMA.R_wp_kusner_conjecture_R1_H3_R1

open OMA.S_wp_kusner_conjecture

/-- Dimension 5 (Gallinger 2026): an equilateral set in `ℓ₁⁵` has at most 10 points. -/
def H1 : Prop := ∀ S : Finset (Fin 5 → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 10

/-- Dimension 6 (Gallinger 2026): an equilateral set in `ℓ₁⁶` has at most 12 points. -/
def H2 : Prop := ∀ S : Finset (Fin 6 → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 12

/-- Open: every dimension `d ≥ 7`. -/
def H3 : Prop := ∀ d : ℕ, 7 ≤ d → ∀ S : Finset (Fin d → ℝ), (∃ r : ℝ, ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r) → S.card ≤ 2 * d

theorem main : H1 → H2 → H3 → OMA.R_wp_kusner_conjecture_R1.H3 := by
  intro h5 h6 h7 d hd S hS
  rcases Nat.lt_or_ge d 7 with hlt | hge
  · have h56 : d = 5 ∨ d = 6 := by omega
    rcases h56 with rfl | rfl
    · exact h5 S hS
    · exact h6 S hS
  · exact h7 d hge S hS

end OMA.R_wp_kusner_conjecture_R1_H3_R1
