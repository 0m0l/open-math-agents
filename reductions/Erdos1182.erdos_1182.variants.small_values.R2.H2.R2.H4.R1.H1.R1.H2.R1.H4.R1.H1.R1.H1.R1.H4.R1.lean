import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1

/-- L1 split branch 1 for t = 3 key (2, 3, 1) on m0 alpha = 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 5 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card ≤ 1)) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 1 → k2 ≤ 5 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < 2) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (2 ≤ i.val ∧ i.val < 4))) ∨
        (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f1 i) (f1 ⟨14, by omega⟩) ↔
        i.val = 9 ∨ i.val = 2 ∨ (3 ≤ i.val ∧ i.val < 3 + k1) ∨
        (4 ≤ i.val ∧ i.val < 4 + k2))) →
      10 * k1 + k2 < 12 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- L1 split branch 2 for t = 3 key (2, 3, 1) on m0 alpha = 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 5 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card ≤ 1)) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 1 → k2 ≤ 5 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < 2) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (2 ≤ i.val ∧ i.val < 4))) ∨
        (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f1 i) (f1 ⟨14, by omega⟩) ↔
        i.val = 9 ∨ i.val = 2 ∨ (3 ≤ i.val ∧ i.val < 3 + k1) ∨
        (4 ≤ i.val ∧ i.val < 4 + k2))) →
      (12 ≤ 10 * k1 + k2 ∧ 10 * k1 + k2 < 15) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- L1 split branch 3 for t = 3 key (2, 3, 1) on m0 alpha = 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 5 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card ≤ 1)) →
    ∀ (f1 : Fin 23 ≃ Fin 23) (k1 k2 : ℕ), k1 ≤ 1 → k2 ≤ 5 →
      (∀ i j : Fin 23, i < j → j.val < 14 → (C.Adj (f1 i) (f1 j) ↔
        (j.val = 9 ∧ i.val < 2) ∨
        (j.val = 10 ∧ (i.val < 1 ∨ (2 ≤ i.val ∧ i.val < 4))) ∨
        (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f1 i) (f1 ⟨14, by omega⟩) ↔
        i.val = 9 ∨ i.val = 2 ∨ (3 ≤ i.val ∧ i.val < 3 + k1) ∨
        (4 ≤ i.val ∧ i.val < 4 + k2))) →
      15 ≤ 10 * k1 + k2 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (14855280693082744087392632874 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 C hC hM hmax hno
  dsimp only
  intro I U x y hIc hIi hUc hUI ox oy oxy nxy hle h4y hmin hlo hhi
  have hm' : ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := hIc ▸ hmax
  have hl1 : 1 ≤ (I.filter (C.Adj x)).card := by
    simpa using M0A9DagSound.hall (J := {x}) hIi hm' (by simp [SimpleGraph.IsIndepSet]) (by simpa using ox)
  have hl2 := M0A9DagSound.hall (J := {x, y}) hIi hm' (by
    simpa [SimpleGraph.IsIndepSet, Set.pairwise_insert, C.adj_comm y x] using fun _ => nxy) (by simp [ox, oy])
  rw [Finset.card_pair oxy] at hl2
  replace hl2 := hl2.trans (Finset.card_le_card (t := I.filter (C.Adj x) ∪ I.filter (C.Adj y)) fun z hz => by
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
      exists_eq_or_imp, exists_eq_left] at hz ⊢; tauto)
  have hl3 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
  have hl5 := Finset.card_le_card (Finset.inter_subset_left (s₁ := I.filter (C.Adj x)) (s₂ := I.filter (C.Adj y)))
  have huniq : ∀ a b d : Fin 5, 1 ≤ a.val → a.val ≤ b.val → d.val ≤ a.val → 2 + d.val ≤ a.val + b.val →
      5002 ≤ 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 → 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 < 5003 → a.val = 2 ∧ b.val = 3 ∧ d.val = 1 := by decide
  obtain ⟨hp, hq, hc⟩ := huniq ⟨(I.filter (C.Adj x)).card, by omega⟩ ⟨(I.filter (C.Adj y)).card, by omega⟩
    ⟨(I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card, by omega⟩ hl1 hle hl5 (by dsimp only; omega) hlo hhi
  dsimp only at hp hq hc
  have hmin_s : ∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 3 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      5 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 5 → (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card ≤ 1) := by
    intro J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have hle_k := hmin J V u v a1 a2 a3 a4 a5 a6 a7 a8 a9 a10
    have hkeq : 1000 * (((I.filter (C.Adj x)).card) + ((I.filter (C.Adj y)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) * (max ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card) + 1)) / 2 + min ((I.filter (C.Adj x)).card) ((I.filter (C.Adj y)).card)) * 5 + ((I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card)) 0 = 5002 := by
      rw [hp, hq, hc]; decide
    have hge : 5002 ≤ 1000 * (((J.filter (C.Adj u)).card) + ((J.filter (C.Adj v)).card)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) * (max ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card) + 1)) / 2 + min ((J.filter (C.Adj u)).card) ((J.filter (C.Adj v)).card)) * 5 + ((J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) 0 := hkeq ▸ hle_k
    have hd1 := Finset.card_le_card (Finset.inter_subset_left (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    have hd2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := J.filter (C.Adj u)) (s₂ := J.filter (C.Adj v)))
    have hbr : ∀ a b d : Fin 5, d.val ≤ a.val → d.val ≤ b.val →
        5002 ≤ 1000 * ((a.val) + (b.val)) + ([0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,0,0,0,0,0,2,1,2,2,2,5,3,1,5,5,0,0,0,0,0,4,2,5,5,5,4,2,1,5,5,4,7,6,2,7,0,0,0,0,0,3,5,5,5,5,3,5,1,7,7,1,4,3,2,4,1,2,3,4,5] : List ℕ).getD (((max (a.val) (b.val) * (max (a.val) (b.val) + 1)) / 2 + min (a.val) (b.val)) * 5 + (d.val)) 0 → 5 ≤ a.val + b.val ∧ (a.val + b.val = 5 → d.val ≤ 1) := by decide
    simpa only using hbr ⟨(J.filter (C.Adj u)).card, by omega⟩ ⟨(J.filter (C.Adj v)).card, by omega⟩
      ⟨(J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card, by omega⟩ hd1 hd2 hge
  obtain ⟨f0, hf0⟩ := M0A9Size.exists_labelling_t hC (t := 3) (by norm_num) hIc hIi hUc hUI ox oy oxy nxy
    (by omega) (by omega) (by omega) (by omega) hp hq hc
  obtain ⟨f1, k1, k2, hk1, hk2, hf1, hw1⟩ := M0A9Size.extend_l1 hC hM (t := 3) (p := 2) (q := 3) (c := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) f0 hf0
  by_cases hb0 : 10 * k1 + k2 < 12
  · exact h1 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 hb0
  · by_cases hb1 : 10 * k1 + k2 < 15
    · exact h2 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 ⟨not_lt.mp hb0, hb1⟩
    · exact h3 C hC hM hmax hno hmin_s f1 k1 k2 hk1 hk2 hf1 hw1 (not_lt.mp hb1)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1
