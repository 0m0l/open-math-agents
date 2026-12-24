import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1
import Mathlib

/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve2/open-math-agents).
-/

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1

private lemma no_common {C : SimpleGraph (Fin 23)} (hC : C.CliqueFree 3) {x y z : Fin 23}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := fun h =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma mtf_common {C : SimpleGraph (Fin 23)}
    (hmax : Maximal (fun D : SimpleGraph (Fin 23) => D.CliqueFree 3) C) :
    ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w := by
  intro u v hne hn; by_contra hno; push Not at hno
  have hcf : (C ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro t ht
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := SimpleGraph.is3Clique_iff.mp ht
    rw [SimpleGraph.is3Clique_triple_iff] at ht
    obtain ⟨h1, h2, h3⟩ := ht
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1 h2 h3
    have s := fun x y => C.adj_comm x y
    rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;>
    rcases h2 with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, -⟩ <;>
    rcases h3 with h3 | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, -⟩ <;> subst_vars <;>
    first
      | exact hmax.1 {_, _, _} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
      | exact C.irrefl h1 | exact C.irrefl h2 | exact C.irrefl h3
      | exact absurd rfl hne | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc
      | exact hno _ (by assumption) (by assumption)
      | exact hno _ ((s _ _).mp (by assumption)) (by assumption)
      | exact hno _ (by assumption) ((s _ _).mp (by assumption))
      | exact hno _ ((s _ _).mp (by assumption)) ((s _ _).mp (by assumption))
  exact hn (hmax.2 hcf le_sup_left (by simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hne]))

/-- Independence number at most 8 for order-twelve template m3 on maximal triangle-free Fin 23 hosts. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 8) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 8) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

/-- Independence number 9 for order-twelve template m3 on maximal triangle-free Fin 23 hosts. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 23), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 9) →
    ∀ I : Finset (Fin 23), I.card = 9 → C.IsIndepSet (I : Set (Fin 23)) →
    (∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ 9) →
    ∃ f : Fin 12 ↪ Fin 23, ∀ i j, i < j →
      (40564825856395375891792278241302 : ℕ).testBit (i.val * 12 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1.H4 := by
  intro h1 h2 C hmax hle9
  have hC : C.CliqueFree 3 := hmax.1
  have hM := mtf_common hmax
  obtain ⟨I, hI, hmaxI⟩ : ∃ I : Finset (Fin 23), C.IsIndepSet (I : Set (Fin 23)) ∧
      ∀ J : Finset (Fin 23), C.IsIndepSet (J : Set (Fin 23)) → J.card ≤ I.card := by
    obtain ⟨I, hI, hmaxI⟩ := (Finset.univ.filter fun J : Finset (Fin 23) =>
      C.IsIndepSet (J : Set (Fin 23))).exists_max_image Finset.card ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2, fun J hJ => hmaxI J (by simp [hJ])⟩
  have h9 : I.card ≤ 9 := hle9 I hI
  have hdeg : ∀ v, C.degree v ≤ I.card := by
    intro v; rw [← C.card_neighborFinset_eq_degree v]
    refine hmaxI _ fun x hx y hy _ => ?_
    simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hx hy
    exact no_common hC hx.symm hy.symm
  by_cases heq : I.card = 9
  · exact h2 C hC hM (heq ▸ hdeg) I heq hI (heq ▸ hmaxI)
  · exact h1 C hC hM (fun v => (hdeg v).trans (by omega)) (fun J hJ => (hmaxI J hJ).trans (by omega))

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H4_R1_H4_R1
