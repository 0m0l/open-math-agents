import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H4_R1

/-- Universal-vertex count t = 3 for m3 with alpha = 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 3 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count t = 4 for m3 with alpha = 9. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 5 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count t = 5 for m3 with alpha = 9. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 5 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 6 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Universal-vertex count t = 6 for m3 with alpha = 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 6 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ¬ (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 7 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1.H4 := by
  intro h1 h2 h3 h4 C hC hM hmax hu3
  by_cases hu4 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 4 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
  · by_cases hu5 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 5 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
    · by_cases hu6 : (∃ (I U : Finset (Fin 23)), I.card = 9 ∧ C.IsIndepSet (I : Set (Fin 23)) ∧ U.card = 6 ∧ ∀ u ∈ U, ∀ v ∈ I, C.Adj u v)
      · exact h4 C hC hM hmax hu6 (M3A9Size.no_univ_7 hC hmax)
      · exact h3 C hC hM hmax hu5 hu6
    · exact h2 C hC hM hmax hu4 hu5
  · exact h1 C hC hM hmax hu3 hu4

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H2_R1_H4_R1
