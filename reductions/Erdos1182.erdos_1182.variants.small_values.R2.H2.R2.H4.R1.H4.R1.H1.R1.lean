import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H1_R1

/-- Independence number at most 7 for order-twelve template m3 on maximal triangle-free Fin 23 hosts. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 7) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Independence number 8 for order-twelve template m3 on maximal triangle-free Fin 23 hosts. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 8) →
    ∀ I : Finset (Fin 23), I.card = 8 → C.IsIndepSet (I : Set (Fin 23)) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 8) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1.H1 := by
  intro h1 h2 C hC hM h8 hle8
  obtain ⟨I, hI, hmaxI⟩ : ∃ I : Finset (Fin 23), C.IsIndepSet (I : Set (Fin 23)) ∧
      ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := by
    obtain ⟨I, hI, hmaxI⟩ := (Finset.univ.filter fun J : Finset (Fin 23) =>
      C.IsIndepSet (J : Set (Fin 23))).exists_max_image Finset.card ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2, fun J hJ => hmaxI J (by simp [hJ])⟩
  have h8I : I.card ≤ 8 := hle8 I hI
  have hdeg : ∀ v, C.degree v ≤ I.card := by
    intro v; rw [← C.card_neighborFinset_eq_degree v]
    refine hmaxI _ fun x hx y hy _ => ?_
    simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hx hy
    intro hxy; exact hC {v, x, y} (is3Clique_triple_iff.mpr ⟨hx, hy, hxy⟩)
  by_cases heq : I.card = 8
  · exact h2 C hC hM h8 I heq hI hle8
  · exact h1 C hC hM (fun v => (hdeg v).trans (by omega)) (fun J hJ => (hmaxI J hJ).trans (by omega))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1_H1_R1
