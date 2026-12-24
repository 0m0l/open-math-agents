/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1
import Mathlib

/-!
Independence number at most 7, split by the minimum degree: either every vertex has degree at least 6, or some
vertex has degree at most 5. The two cases are proved by the same method (a vertex of minimum degree plays the
isolated vertex of the template) but do not fit in one file.
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H3_R1

/-- Independence number at most 7, all degrees at least 6: the maximal triangle-free graph contains the template. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    (∀ v, 6 ≤ C.degree v) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Independence number at most 7, some degree at most 5: the maximal triangle-free graph contains the template. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    ∀ v, C.degree v ≤ 5 →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1.H3 := by
  intro h1 h2 C hC hM hdeg hind
  by_cases hv : ∃ v, C.degree v ≤ 5
  · obtain ⟨v, hv⟩ := hv
    exact h2 C hC hM hdeg hind v hv
  · push Not at hv
    exact h1 C hC hM hdeg hind fun v => (hv v)

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1_H3_R1
