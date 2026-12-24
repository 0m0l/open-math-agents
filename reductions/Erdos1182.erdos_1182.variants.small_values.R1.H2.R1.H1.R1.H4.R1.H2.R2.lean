import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1
import Mathlib

/-!
Split of the order-eleven pattern (Fin 21, no independent 10-set) by the independence number.

The template has the 11 vertices 0, ..., 10 and the 14 edges
0-1, 0-3, 1-2, 1-4, 1-7, 2-3, 3-4, 3-7, 4-5, 5-6, 5-8, 6-7, 7-8, 8-9; vertex 10 is isolated.
A graph contains the template if 11 of its vertices, suitably ordered, have no edge outside this list.

Adding edges to a triangle-free graph can only destroy copies of the template and only shrink
independent sets, so the graph may be taken maximal triangle-free. Its independence number is at most 9 by
assumption. The hypotheses are the cases at most 7, 8 and 9.
-/

section
namespace Erdos1182OrderElevenByIndependence

open SimpleGraph
open scoped Classical

private lemma no_common {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {x y z : Fin 21}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := by
  intro h
  exact hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma exists_mtf (C : SimpleGraph (Fin 21)) (hC : C.CliqueFree 3) :
    ∃ D : SimpleGraph (Fin 21), C ≤ D ∧ D.CliqueFree 3 ∧
      ∀ u v, u ≠ v → ¬ D.Adj u v → ∃ w, D.Adj u w ∧ D.Adj v w := by
  obtain ⟨D, hCD, hD⟩ := Finite.exists_le_maximal (p := fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) hC
  refine ⟨D, hCD, hD.1, fun u v huv hadj => ?_⟩
  by_contra hno
  push Not at hno
  have hfree : (D ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := is3Clique_iff.mp hs
    have nt : ∀ a b c, D.Adj a b → D.Adj a c → D.Adj b c → False := fun a b c h1 h2 h3 =>
      hD.1 {a, b, c} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab hac hbc
    have key : ∀ w, D.Adj u w → D.Adj v w → False := fun w h1 h2 => hno w h1 h2
    rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1⟩ <;>
    rcases hac with hac | ⟨⟨h2, h3⟩ | ⟨h2, h3⟩, h4⟩ <;>
    rcases hbc with hbc | ⟨⟨h5, h6⟩ | ⟨h5, h6⟩, h7⟩ <;> subst_vars <;>
    first
      | exact nt _ _ _ hab hac hbc
      | exact key _ hac hbc
      | exact key _ hbc hac
      | exact key _ hab hbc.symm
      | exact key _ hbc.symm hab
      | exact key _ hab.symm hac.symm
      | exact key _ hac.symm hab.symm
      | simp_all
  have := hD.2 hfree le_sup_left
  exact hadj (this (by simp [SimpleGraph.edge_adj, huv]))

/-- A non-edge of the bit mask is not one of the 14 listed edges. -/
private lemma mask_eq_list : ∀ i j : Fin 11, i < j →
    (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
      (i.val, j.val) ∉
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by
  decide

end Erdos1182OrderElevenByIndependence
end

open SimpleGraph
open scoped Classical

namespace OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R2

/-- Independence number at most 7: the maximal triangle-free graph contains the template. -/
def H1 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 7) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Independence number 8: a maximal triangle-free graph on 21 vertices (non-adjacent vertices have a
common neighbour) whose largest independent sets have 8 vertices contains the template. -/
def H2 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 8) →
    ∀ I : Finset (Fin 21), I.card = 8 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 8) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

/-- Independence number 9: a maximal triangle-free graph on 21 vertices (non-adjacent vertices have a
common neighbour) whose largest independent sets have 9 vertices contains the template. -/
def H3 : Prop :=
  ∀ C : SimpleGraph (Fin 21), C.CliqueFree 3 →
    (∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) →
    (∀ v, C.degree v ≤ 9) →
    ∀ I : Finset (Fin 21), I.card = 9 → C.IsIndepSet (I : Set (Fin 21)) →
    (∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 9) →
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ))

theorem main : H1 → H2 → H3 → OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1.H2 := by
  intro h1 h3 h4 C hC _ h10 _ _
  obtain ⟨D, hCD, hD, hM⟩ := Erdos1182OrderElevenByIndependence.exists_mtf C hC
  obtain ⟨I, hI, hmax⟩ : ∃ I : Finset (Fin 21), D.IsIndepSet (I : Set (Fin 21)) ∧
      ∀ J : Finset (Fin 21), D.IsIndepSet (J : Set (Fin 21)) → J.card ≤ I.card := by
    obtain ⟨I, hI, hmax⟩ := (Finset.univ.filter fun J : Finset (Fin 21) =>
      D.IsIndepSet (J : Set (Fin 21))).exists_max_image Finset.card
        ⟨∅, by simp [SimpleGraph.IsIndepSet]⟩
    exact ⟨I, (Finset.mem_filter.mp hI).2, fun J hJ => hmax J (by simp [hJ])⟩
  have h9 : I.card ≤ 9 := by
    by_contra hlt
    obtain ⟨K, hKI, hK⟩ := Finset.exists_subset_card_eq (show 10 ≤ I.card by omega)
    exact h10 K hK fun x hx y hy hxy hadj => hI (hKI hx) (hKI hy) hxy (hCD hadj)
  have hdeg : ∀ v, D.degree v ≤ I.card := by
    intro v
    rw [← D.card_neighborFinset_eq_degree v]
    refine hmax _ fun x hx y hy _ => ?_
    simp only [SimpleGraph.coe_neighborFinset, SimpleGraph.mem_neighborSet] at hx hy
    exact Erdos1182OrderElevenByIndependence.no_common hD hx.symm hy.symm
  have key : ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → D.Adj (f i) (f j) →
      (i.val, j.val) ∈
        ([(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
          (5, 8), (6, 7), (7, 8), (8, 9)] : List (ℕ × ℕ)) := by
    obtain h | h | h : I.card ≤ 7 ∨ I.card = 8 ∨ I.card = 9 := by omega
    · exact h1 D hD hM (fun v => (hdeg v).trans h) (fun J hJ => (hmax J hJ).trans h)
    · exact h3 D hD hM (h ▸ hdeg) I h hI (h ▸ hmax)
    · exact h4 D hD hM (h ▸ hdeg) I h hI (h ▸ hmax)
  obtain ⟨f, hf⟩ := key
  exact ⟨f, fun i j hij ht hadj =>
    Erdos1182OrderElevenByIndependence.mask_eq_list i j hij ht (hf i j hij (hCD hadj))⟩

end OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H2_R1_H1_R1_H4_R1_H2_R2
