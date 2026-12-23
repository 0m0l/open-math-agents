import OMAReductions.R_VizingConjecture_vizing_conjecture_R2

/-!
# Symmetry (`γ(G) ≤ γ(H)`) and Sun's `γ ≤ 3` Frontier Split for Vizing's Conjecture (`R2.H2`)

Using Cartesian-product commutativity `(G □ H).dominationNumber = (H □ G).dominationNumber`,
we enforce `G.dominationNumber ≤ H.dominationNumber` without loss of generality and split
Vizing's conjecture on non-edgeless graphs at Sun's (2004) threshold `γ(G) ≤ 3`:

- `H1`: `G.dominationNumber ≤ 3` and `G.dominationNumber ≤ H.dominationNumber` (covered by
  projection for `γ ≤ 1`, Barcalkin-German 1979 for `γ = 2`, and Sun 2004 for `γ = 3`).
- `H2`: `4 ≤ G.dominationNumber ≤ H.dominationNumber` (the open frontier).
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2

open Classical SimpleGraph

private lemma boxProd_dominationNumber_comm {α β : Type} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).dominationNumber = (H □ G).dominationNumber := by
  have hle : ∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (A : SimpleGraph X) (B : SimpleGraph Y),
      (B □ A).dominationNumber ≤ (A □ B).dominationNumber := by
    intro X Y _ _ _ _ A B
    obtain ⟨D, hD, hcard⟩ := exists_isNDominatingSet_dominationNumber (A □ B)
    refine le_trans (dominationNumber_le_of_isDominating (B □ A) (D.image Prod.swap) ?_) ?_
    · rintro ⟨y, x⟩
      rcases hD (x, y) with h | ⟨⟨u, v⟩, huv, hadj⟩
      · exact Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp h)))
      · rw [boxProd_adj] at hadj
        refine Or.inr ⟨(v, u), Finset.mem_coe.mpr
          (Finset.mem_image_of_mem Prod.swap (Finset.mem_coe.mp huv)), ?_⟩
        rw [boxProd_adj]
        rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inr ⟨h1, h2⟩
        · exact Or.inl ⟨h1, h2⟩
    · exact Finset.card_image_le.trans (le_of_eq hcard)
  exact le_antisymm (hle H G) (hle G H)

/-- Subgoal 1: Known regime `γ(G) ≤ 3` with `γ(G) ≤ γ(H)` on non-edgeless graphs. -/
def H1 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (∃ a a', G.Adj a a') → (∃ b b', H.Adj b b') →
    G.dominationNumber ≤ 3 → G.dominationNumber ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

/-- Subgoal 2: Open frontier `4 ≤ γ(G) ≤ γ(H)` on non-edgeless graphs. -/
def H2 : Prop :=
  ∀ {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (G : SimpleGraph α) (H : SimpleGraph β),
    (∃ a a', G.Adj a a') → (∃ b b', H.Adj b b') →
    4 ≤ G.dominationNumber → G.dominationNumber ≤ H.dominationNumber →
    G.dominationNumber * H.dominationNumber ≤ (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R2.H2 := by
  intro h1 h2 α β _ _ _ _ G H hG hH
  rcases le_total G.dominationNumber H.dominationNumber with hGH | hHG
  · rcases le_or_gt G.dominationNumber 3 with hle | hgt
    · exact h1 G H hG hH hle hGH
    · exact h2 G H hG hH hgt hGH
  · rw [Nat.mul_comm, boxProd_dominationNumber_comm]
    rcases le_or_gt H.dominationNumber 3 with hle | hgt
    · exact h1 H G hH hG hle hHG
    · exact h2 H G hH hG hgt hHG

end OMA.R_VizingConjecture_vizing_conjecture_R2_H2_R2
