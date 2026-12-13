import OMAReductions.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1
import Mathlib

open Finset
private theorem two_neighbors (n : ℕ) (K : Finset (Finset (Fin n)))
    (hmin : ∀ B ∈ K, 2 ≤ B.card)
    (unique : ∀ i j : Fin n, i ≠ j → ∃! B, B ∈ K ∧ i ∈ B ∧ j ∈ B)
    (S : Finset (Finset (Fin n))) (hS : S ⊆ K)
    (degree : ∀ A ∈ S, n ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty).card)
    (A : Finset (Fin n)) (ha : A ∈ S) (ha2 : A.card = 2) :
    2 ≤ ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2).card := by
  classical
  let N := (S.erase A).filter fun B => (A ∩ B).Nonempty
  let G := N.filter fun B => B.card ≠ 2
  let P := fun B : Finset (Fin n) => (A ∩ B) ×ˢ (B \ A)
  have hN {B} (h : B ∈ N) : B ≠ A ∧ B ∈ K ∧ (A ∩ B).Nonempty := by
    obtain ⟨e,m⟩ := mem_filter.mp h
    exact ⟨(mem_erase.mp e).1, hS (mem_erase.mp e).2, m⟩
  have hcap {B} (h : B ∈ N) : (A ∩ B).card = 1 := by
    have low := card_pos.mpr (hN h).2.2
    have hi : (A ∩ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro i hi j hj
      by_contra hij
      exact (hN h).1 ((unique i j hij).unique ⟨(hN h).2.1,(mem_inter.mp hi).2,(mem_inter.mp hj).2⟩
        ⟨hS ha,(mem_inter.mp hi).1,(mem_inter.mp hj).1⟩)
    omega
  have disj : (G : Set (Finset (Fin n))).PairwiseDisjoint P := by
    intro B hb C hc hbc
    apply disjoint_left.mpr
    intro t ht hu
    obtain ⟨x,y⟩ := t
    obtain ⟨hx,hy⟩ := mem_product.mp ht
    obtain ⟨jx,jy⟩ := mem_product.mp hu
    have hxy : x ≠ y := fun e => (mem_sdiff.mp hy).2 (e ▸ (mem_inter.mp hx).1)
    exact hbc ((unique x y hxy).unique
      ⟨(hN (mem_filter.mp hb).1).2.1,(mem_inter.mp hx).2,(mem_sdiff.mp hy).1⟩
      ⟨(hN (mem_filter.mp hc).1).2.1,(mem_inter.mp jx).2,(mem_sdiff.mp jy).1⟩)
  have bound : G.biUnion P ⊆ A ×ˢ Aᶜ := by
    intro t ht
    obtain ⟨B,_,h⟩ := mem_biUnion.mp ht
    exact mem_product.mpr ⟨(mem_inter.mp (mem_product.mp h).1).1,
      mem_compl.mpr (mem_sdiff.mp (mem_product.mp h).2).2⟩
  have lower : ∀ B ∈ G, 2 ≤ (P B).card := by
    intro B hb
    obtain ⟨h,ne⟩ := mem_filter.mp hb
    have m := hmin B (hN h).2.1
    have cap := hcap h
    have eqn := card_sdiff_add_card_inter B A
    rw [inter_comm B A] at eqn
    simp only [P, card_product, cap, one_mul]
    omega
  have count : 2 * G.card ≤ 2 * (n - 2) := calc
    2 * G.card = ∑ _B ∈ G, 2 := by simp [Nat.mul_comm]
    _ ≤ ∑ B ∈ G, (P B).card := sum_le_sum lower
    _ = (G.biUnion P).card := (card_biUnion disj).symm
    _ ≤ (A ×ˢ Aᶜ).card := card_le_card bound
    _ = 2 * (n - 2) := by simp [card_product, card_compl, ha2]
  have partition := card_filter_add_card_filter_not (s := N) (fun B => B.card = 2)
  have ident : N.filter (fun B => B.card = 2) =
      ((S.erase A).filter fun B => (A ∩ B).Nonempty ∧ B.card = 2) := by
    ext B
    simp [N, and_assoc]
  rw [← ident]
  have dn : n ≤ N.card := degree A ha
  have an : A.card ≤ n := by simpa using (card_le_univ A)
  change (N.filter (fun B => B.card = 2)).card + G.card = N.card at partition
  omega

theorem OMA.solution : OMA.R_Erdos19_erdos_19_variants_large_n_R1_H2_R1_H1_R1.H2 := two_neighbors
