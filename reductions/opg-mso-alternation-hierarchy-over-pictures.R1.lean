import OMAStatements.S_opg_mso_alternation_hierarchy_over_pictures

-- Credit: @dynamicwebpaige

/-!
# Reduction R1 for `opg-mso-alternation-hierarchy-over-pictures`

Splits `OMA.S_opg_mso_alternation_hierarchy_over_pictures.main` by exact case analysis on the
alternation level `k : ℕ` (`k ≤ 1` vs `2 ≤ k`, with zero strengthening of hypotheses):

* `H1`: Strictness of the first two levels over nonempty square pictures: `Σ₁ ⊋ FO` (`k = 0`)
  and `Σ₂ ⊋ Σ₁` (`k = 1`).
* `H2`: Strictness of all higher levels `Σ_{k+1} ⊋ Σ_k` for every `k ≥ 2`.
-/

namespace OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1

open OMA.S_opg_mso_alternation_hierarchy_over_pictures

/-- Base levels `k ≤ 1`: `Σ₁ ⊋ FO` (`k = 0`) and `Σ₂ ⊋ Σ₁` (`k = 1`) over nonempty square
pictures. -/
def H1 : Prop :=
  ∀ k : ℕ, k ≤ 1 →
    ∃ colors : ℕ, 0 < colors ∧
      ∃ upper : SigmaSentence colors (k + 1), ∀ lower : SigmaSentence colors k,
        ∃ side : ℕ, 0 < side ∧ ∃ P : Picture side colors,
          ¬ (upper.Holds P ↔ lower.Holds P)

/-- Higher levels `k ≥ 2`: `Σ_{k+1} ⊋ Σ_k` over nonempty square pictures. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    ∃ colors : ℕ, 0 < colors ∧
      ∃ upper : SigmaSentence colors (k + 1), ∀ lower : SigmaSentence colors k,
        ∃ side : ℕ, 0 < side ∧ ∃ P : Picture side colors,
          ¬ (upper.Holds P ↔ lower.Holds P)

theorem main : H1 → H2 → type_of% @OMA.S_opg_mso_alternation_hierarchy_over_pictures.main := by
  intro h1 h2 k
  by_cases hk : k ≤ 1
  · exact h1 k hk
  · exact h2 k (by omega)

end OMA.R_opg_mso_alternation_hierarchy_over_pictures_R1
