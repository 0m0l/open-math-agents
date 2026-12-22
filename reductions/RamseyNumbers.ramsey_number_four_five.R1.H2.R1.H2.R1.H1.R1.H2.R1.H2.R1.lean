import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1 of step RamseyNumbers.ramsey_number_four_five.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2
-- Credit: @Pampasgras

/-!
# Splitting the Paley-17 gluing with three pivot neighbours inside `L`

The parent step is the labelled gluing of the Paley-17 slice (pivot `0` adjacent exactly to `1..6`,
Paley 17 on `7..23`, `L = {0,1,2,3} ∪ M` with `M` a six-subset of the block, minimum internal degree
three). Its kernel certificates do not fit one proof file, so the case is split by an invariant of the
Paley orbit of `M`: does every vertex of `M` have two neighbours inside `M` (`H2`, five orbits) or not
(`H1`, fourteen orbits)? Both parts keep every hypothesis of the parent. Proofs of the parts: fleet
worker r45-b4, built on r45-a4's gluing proof and r45-b2's minimum-degree clauses.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-- Some vertex of `M` has at most one neighbour inside `M`. -/
def H1 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 4 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 4 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    ¬ (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) →
    False

/-- Every vertex of `M` has two neighbours inside `M`. -/
def H2 : Prop :=
  ∀ G : SimpleGraph (Fin 24), G.CliqueFree 4 → Gᶜ.CliqueFree 5 →
    (∀ v : Fin 24, G.Adj 0 v ↔ 1 ≤ v.val ∧ v.val ≤ 6) →
    (∀ i j : Fin 17, i < j →
      (G.Adj (Fin.natAdd 7 i) (Fin.natAdd 7 j) ↔
        (0xd18bd18ba3168c74634668da3d1d1a6b77 : Nat).testBit (j.val*(j.val-1)/2+i.val) = true)) →
    ∀ M : Finset (Fin 24), (∀ v ∈ M, 7 ≤ v.val) → M.card = 6 →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, v.val < 4 ∨ v ∈ M) → ¬ G.IsNClique 3 S) →
    (∀ S : Finset (Fin 24), (∀ v ∈ S, 4 ≤ v.val ∧ v ∉ M) → ¬ Gᶜ.IsNClique 4 S) →
    (∀ v : Fin 24, (v.val < 4 ∨ v ∈ M) → ∀ S : Finset (Fin 24), (∀ w ∈ S, w.val < 4 ∨ w ∈ M) →
      v ∉ S → S.card = 7 → ∃ w ∈ S, G.Adj v w) →
    (∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z) →
    False

theorem main : H1 → H2 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 G hK hI h0 hblk M hM hc tri ind deg
  by_cases hs : ∀ x ∈ M, ∃ y ∈ M, ∃ z ∈ M, y ≠ z ∧ G.Adj x y ∧ G.Adj x z
  · exact h2 G hK hI h0 hblk M hM hc tri ind deg hs
  · exact h1 G hK hI h0 hblk M hM hc tri ind deg hs

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
