/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2
import Mathlib

/-!
Split of the order-eleven case (`Fin 21`, maximal triangle-free, independence number at most 9)
into the two templates `m0 = 158495020111019088292975255562` (further split by independence number
`9`, `8`, and `≤ 7`) and `m1 = 9444734656926049394710`.
-/

section
namespace E1182H3Split

open SimpleGraph
open scoped Classical

private lemma no_common {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {x y z : Fin 21}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := fun h =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma mtf_common {C : SimpleGraph (Fin 21)}
    (hM : Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) C)
    {u v : Fin 21} (huv : u ≠ v) (hn : ¬ C.Adj u v) : ∃ w, C.Adj u w ∧ C.Adj v w := by
  by_contra hno
  push Not at hno
  have hfree : (C ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro t ⟨hcl, hcard⟩
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hcard
    have h1 := hcl (by simp) (by simp) hab
    have h2 := hcl (by simp) (by simp) hac
    have h3 := hcl (by simp) (by simp) hbc
    have chk : ∀ x y z : Fin 21, (C ⊔ SimpleGraph.edge u v).Adj x y →
        (C ⊔ SimpleGraph.edge u v).Adj x z → (C ⊔ SimpleGraph.edge u v).Adj y z →
        x ≠ y → x ≠ z → y ≠ z → False := by
      intro x y z hxy hxz hyz h12 h13 h23
      simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hxy hxz hyz
      rcases hxy with hxy | ⟨⟨e1, e2⟩ | ⟨e1, e2⟩, _⟩ <;>
      rcases hxz with hxz | ⟨⟨e3, e4⟩ | ⟨e3, e4⟩, _⟩ <;>
      rcases hyz with hyz | ⟨⟨e5, e6⟩ | ⟨e5, e6⟩, _⟩
      · exact hM.1 {x, y, z} (is3Clique_triple_iff.mpr ⟨hxy, hxz, hyz⟩)
      · subst e5 e6; exact hno x hxy.symm hxz.symm
      · subst e5 e6; exact hno x hxz.symm hxy.symm
      · subst e3 e4; exact hno y hxy hyz.symm
      all_goals first
        | (subst e3 e4; exact hno y hyz.symm hxy)
        | (subst e1 e2; exact hno z hxz hyz)
        | (subst e1 e2; exact hno z hyz hxz)
        | grind
    exact chk a b c h1 h2 h3 hab hac hbc
  have hle : C ⊔ SimpleGraph.edge u v ≤ C := hM.2 hfree le_sup_left
  exact hn (hle (Or.inr (by simp [SimpleGraph.edge_adj, huv])))

private lemma m0_mask_eq : ∀ i j : Fin 11, i < j →
    (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
    (i.val, j.val) ∉ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by
  decide

end E1182H3Split
end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1

/-- Template m0, independence number 9. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 9) →
    ∀ I : Finset (Fin 21), I.card = 9 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 9) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Template m0, independence number 8. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 8) →
    ∀ I : Finset (Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Template m0, independence number at most 7. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Template m1 = 9444734656926049394710, maximal triangle-free host on Fin 21, alpha at most 9. -/
def H4 : Prop :=
  ∀ C : SimpleGraph (Fin 21), Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) C →
    (∀ S : Finset (Fin 21), C.IsIndepSet (S : Set (Fin 21)) → S.card ≤ 9) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j →
      (9444734656926049394710 : ℕ).testBit (i.val * 11 + j.val) = false → ¬ C.Adj (f i) (f j)

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2.H3 := by
  intro h1 h2 h3 h4 m hm C hMax h9
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · have hC : C.CliqueFree 3 := hMax.1
    have hM : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w :=
      fun _ _ huv hn => E1182H3Split.mtf_common hMax huv hn
    obtain ⟨I, hI, hmax⟩ : ∃ I : Finset (Fin 21), C.IsIndepSet (I : Set (Fin 21)) ∧
        ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ I.card := by
      obtain ⟨I, hI, hmax⟩ := (Finset.univ.filter fun J : Finset (Fin 21) =>
        C.IsIndepSet (J : Set (Fin 21))).exists_max_image Finset.card
          ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
      exact ⟨I, (Finset.mem_filter.mp hI).2, fun J hJ => hmax J (by simp [hJ])⟩
    have hIc9 : I.card ≤ 9 := h9 I hI
    have hdeg : ∀ v, C.degree v ≤ I.card := by
      intro v
      rw [← C.card_neighborFinset_eq_degree v]
      refine hmax _ fun x hx y hy _ => ?_
      simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hx hy
      exact E1182H3Split.no_common hC hx.symm hy.symm
    have key : ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
        (i.val, j.val) ∈ ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6), (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by
      obtain h | h | h : I.card ≤ 7 ∨ I.card = 8 ∨ I.card = 9 := by omega
      · exact h3 C hC hM (fun v => (hdeg v).trans h) (fun J hJ => (hmax J hJ).trans h)
      · exact h2 C hC hM (h ▸ hdeg) I h hI (h ▸ hmax)
      · exact h1 C hC hM (h ▸ hdeg) I h hI (h ▸ hmax)
    obtain ⟨f, hf⟩ := key
    exact ⟨f, fun i j hij ht hadj => E1182H3Split.m0_mask_eq i j hij ht (hf i j hij hadj)⟩
  · exact h4 C hMax h9

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R2_H3_R1
