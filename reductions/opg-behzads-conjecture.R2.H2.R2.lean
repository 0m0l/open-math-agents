import OMAReductions.R_opg_behzads_conjecture_R2

-- Reduction opg-behzads-conjecture.R2.H2.R2 of step opg-behzads-conjecture.R2.H2
-- Credit: @zxcipo753

/-!
# Total colouring for `Δ ≥ 6`: separate `Δ = 6` from `Δ ≥ 7`

Splits `opg-behzads-conjecture.R2.H2` (`6 ≤ G.maxDegree`) at maximum degree six:

* `H1`: finite simple graphs with maximum degree `G.maxDegree = 6`.
* `H2`: finite simple graphs with maximum degree `7 ≤ G.maxDegree`.
-/

namespace OMA.R_opg_behzads_conjecture_R2_H2_R2

open OMA.S_opg_behzads_conjecture

/-- Total colouring conjecture at maximum degree exactly six. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    G.maxDegree = 6 →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

/-- Total colouring conjecture for maximum degree at least seven. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    7 ≤ G.maxDegree →
      ∃ (cv : V → Fin (G.maxDegree + 2)) (ce : G.edgeSet → Fin (G.maxDegree + 2)),
        IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R2.H2 := by
  intro h1 h2 V _ G _ hΔ
  by_cases h : G.maxDegree = 6
  · exact h1 V G h
  · exact h2 V G (by omega)

end OMA.R_opg_behzads_conjecture_R2_H2_R2
