import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1

/-- t=2 (4,4,1) k=(2,2) L2 cube (0,2,2,0) -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 2 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      8 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 8 → 1 ≤ (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ),
      e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 →
      (∀ i j : Fin 23, i < j → j.val < 13 → (C.Adj (f2 i) (f2 j) ↔
        (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))) ∨ (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 13 → (C.Adj (f2 i) (f2 ⟨13, by omega⟩) ↔
        i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f2 i) (f2 ⟨14, by omega⟩) ↔
        i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 13) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨
        (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2) ∨ (9 ≤ i.val ∧ i.val < 9 + m3))) →
      e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- t=2 (4,4,1) k=(2,2) L2 cube (0,2,1,0) -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 2 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      8 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 8 → 1 ≤ (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ),
      e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 →
      (∀ i j : Fin 23, i < j → j.val < 13 → (C.Adj (f2 i) (f2 j) ↔
        (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))) ∨ (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 13 → (C.Adj (f2 i) (f2 ⟨13, by omega⟩) ↔
        i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f2 i) (f2 ⟨14, by omega⟩) ↔
        i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 13) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨
        (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2) ∨ (9 ≤ i.val ∧ i.val < 9 + m3))) →
      e12 = 0 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 0 →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- t=2 (4,4,1) k=(2,2) remaining 10 L2 cubes -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    (∀ (J V : Finset (Fin 23)) (u v : Fin 23),
      J.card = 9 → C.IsIndepSet (J : Set (Fin 23)) →
      V.card = 2 → (∀ w ∈ V, ∀ z ∈ J, C.Adj w z) →
      u ∉ J → v ∉ J → u ≠ v → ¬ C.Adj u v →
      (J.filter (C.Adj u)).card ≤ 4 → (J.filter (C.Adj v)).card ≤ 4 →
      8 ≤ (J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card ∧ ((J.filter (C.Adj u)).card + (J.filter (C.Adj v)).card = 8 → 1 ≤ (J.filter (C.Adj u) ∩ J.filter (C.Adj v)).card)) →
    ∀ (f2 : Fin 23 ≃ Fin 23) (e12 m1 m2 m3 : ℕ),
      e12 ≤ 1 → m1 ≤ 2 → m2 ≤ (if e12 = 1 then 0 else 2) → m3 ≤ 0 →
      (∀ i j : Fin 23, i < j → j.val < 13 → (C.Adj (f2 i) (f2 j) ↔
        (j.val = 9 ∧ i.val < 4) ∨ (j.val = 10 ∧ (i.val < 1 ∨ (4 ≤ i.val ∧ i.val < 7))) ∨ (11 ≤ j.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 13 → (C.Adj (f2 i) (f2 ⟨13, by omega⟩) ↔
        i.val = 9 ∨ i.val = 4 ∨ (5 ≤ i.val ∧ i.val < 7) ∨ (7 ≤ i.val ∧ i.val < 9))) →
      (∀ i : Fin 23, i.val < 14 → (C.Adj (f2 i) (f2 ⟨14, by omega⟩) ↔
        i.val = 10 ∨ i.val = 1 ∨ (e12 = 1 ∧ i.val = 13) ∨ (2 ≤ i.val ∧ i.val < 2 + m1) ∨
        (e12 = 0 ∧ 7 ≤ i.val ∧ i.val < 7 + m2) ∨ (9 ≤ i.val ∧ i.val < 9 + m3))) →
      ¬ (e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0) ∧ ¬ (e12 = 0 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 0) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2 h3 C hC hM hmax hno hmin_s f1 k1' k2' hk1' hk2' hf1 hw1 ⟨hk1_eq, hk2_eq⟩
  subst hk1_eq; subst hk2_eq
  obtain ⟨f2, e12, m1, m2, m3, he12, hm1, hm2, hm3, hf2, hw1', hw2'⟩ :=
    M3A9Size.extend_l2 hC hM (t := 2) (p := 4) (q := 4) (c := 1) (k1 := 2) (k2 := 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) f1 hf1 hw1
  by_cases hb0 : e12 = 0 ∧ m1 = 2 ∧ m2 = 2 ∧ m3 = 0
  · exact h1 C hC hM hmax hno hmin_s f2 e12 m1 m2 m3 he12 hm1 hm2 hm3 hf2 hw1' hw2' hb0
  · by_cases hb1 : e12 = 0 ∧ m1 = 2 ∧ m2 = 1 ∧ m3 = 0
    · exact h2 C hC hM hmax hno hmin_s f2 e12 m1 m2 m3 he12 hm1 hm2 hm3 hf2 hw1' hw2' hb1
    · exact h3 C hC hM hmax hno hmin_s f2 e12 m1 m2 m3 he12 hm1 hm2 hm3 hf2 hw1' hw2' ⟨hb0, hb1⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1
