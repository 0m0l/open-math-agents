import OMAReductions.R_mo_417378_R2
import Mathlib

/-!
Double counting. Ordered adjacent pairs number `2|E|`, and ordered cut pairs `2 cut`. Count
(ordered adjacent pair, face containing it): each pair lies in exactly two faces, and each
triangular face contains its six ordered pairs, so `2 * 2|E| = 6 m`. A face has two vertices on
the same side, so at most four of its ordered pairs are cut, giving `2 * 2 cut <= 4 m`.
Hence `3 cut <= 3 m = 2|E|`.
-/

open Finset
open OMA.S_mo_417378 (HasTriangularFaceList edges cutSize)

namespace OMA.P_mo_417378_R2_H3

/-- Ordered pairs of a symmetric irreflexive relation are twice the increasing ones. -/
theorem cut_sym_card {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (hsym : ∀ a b, R a b → R b a) (hne : ∀ a, ¬ R a a) :
    (univ.filter fun e : Fin n × Fin n => R e.1 e.2).card =
      2 * (univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ R e.1 e.2).card := by
  set L := univ.filter fun e : Fin n × Fin n => e.1 < e.2 ∧ R e.1 e.2 with hL
  have hU : (univ.filter fun e : Fin n × Fin n => R e.1 e.2) = L ∪ L.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [mem_filter, mem_univ, true_and, mem_union, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, hL]
    constructor
    · intro h
      rcases lt_trichotomy a b with hab | hab | hab
      · exact Or.inl ⟨hab, h⟩
      · subst hab
        exact absurd h (hne a)
      · exact Or.inr ⟨b, a, ⟨hab, hsym _ _ h⟩, rfl, rfl⟩
    · rintro (⟨_, h⟩ | ⟨x, y, ⟨_, h⟩, rfl, rfl⟩)
      · exact h
      · exact hsym _ _ h
  have hI : L ∩ L.image Prod.swap = ∅ := by
    ext ⟨a, b⟩
    simp only [mem_inter, mem_filter, mem_univ, true_and, mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq, hL, Finset.notMem_empty, iff_false, not_and]
    rintro ⟨h1, _⟩ ⟨x, y, ⟨hxy, _⟩, rfl, rfl⟩
    exact absurd h1 (lt_asymm hxy)
  have hsum := Finset.card_union_add_card_inter L (L.image Prod.swap)
  rw [hI, Finset.card_empty, add_zero, Finset.card_image_of_injective _ Prod.swap_injective] at hsum
  rw [hU, hsum]
  ring

/-- In a triangle with two colors, at most four of the six ordered pairs are cut. -/
theorem cut_tri_le {n : ℕ} (S : Finset (Fin n)) (hS : S.card = 3) (side : Fin n → Bool) :
    (S.offDiag.filter fun e => side e.1 ≠ side e.2).card ≤ 4 := by
  classical
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hS
  have hpig : ∃ a b, a ∈ ({x, y, z} : Finset (Fin n)) ∧ b ∈ ({x, y, z} : Finset (Fin n)) ∧
      a ≠ b ∧ side a = side b := by
    by_cases h1 : side x = side y
    · exact ⟨x, y, by simp, by simp, hxy, h1⟩
    by_cases h2 : side x = side z
    · exact ⟨x, z, by simp, by simp, hxz, h2⟩
    refine ⟨y, z, by simp, by simp, hyz, ?_⟩
    cases hx : side x <;> cases hy : side y <;> cases hz : side z <;> simp_all
  obtain ⟨a, b, ha, hb, hab, hsame⟩ := hpig
  have hsub : ({x, y, z} : Finset (Fin n)).offDiag.filter (fun e => side e.1 ≠ side e.2) ⊆
      ({x, y, z} : Finset (Fin n)).offDiag \ {(a, b), (b, a)} := by
    intro e he
    rw [Finset.mem_filter] at he
    rw [Finset.mem_sdiff]
    refine ⟨he.1, fun hmem => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl
    · exact he.2 hsame
    · exact he.2 hsame.symm
  have h2 : ({(a, b), (b, a)} : Finset (Fin n × Fin n)) ⊆ ({x, y, z} : Finset (Fin n)).offDiag := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · exact Finset.mem_offDiag.mpr ⟨ha, hb, hab⟩
    · exact Finset.mem_offDiag.mpr ⟨hb, ha, Ne.symm hab⟩
  have hcard2 : ({(a, b), (b, a)} : Finset (Fin n × Fin n)).card = 2 :=
    Finset.card_eq_two.mpr ⟨(a, b), (b, a), fun h => hab (Prod.mk.inj h).1, rfl⟩
  have hT : ({x, y, z} : Finset (Fin n)).offDiag.card = 6 := by
    rw [Finset.offDiag_card, hS]
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_sdiff_add_card_eq_card h2
  omega

theorem test_H3 : ∀ (n : ℕ) (G : SimpleGraph (Fin n)), HasTriangularFaceList G →
    ∀ side : Fin n → Bool, 3 * cutSize G side ≤ 2 * (edges G).card := by
  classical
  intro n G ⟨m, faces, hface, hcount⟩ side
  set P := univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2 with hPdef
  set Pc := univ.filter fun e : Fin n × Fin n => G.Adj e.1 e.2 ∧ side e.1 ≠ side e.2
    with hPcdef
  have hP : P.card = 2 * (edges G).card := by
    rw [hPdef, cut_sym_card (fun a b => G.Adj a b) (fun a b h => h.symm) (fun a => G.irrefl)]
    congr 1
  have hPc : Pc.card = 2 * cutSize G side := by
    rw [hPcdef, cut_sym_card (fun a b => G.Adj a b ∧ side a ≠ side b)
      (fun a b h => ⟨h.1.symm, Ne.symm h.2⟩) (fun a h => G.irrefl h.1)]
    congr 1
    unfold cutSize
    congr 1
    ext e
    simp only [edges, mem_filter, mem_univ, true_and]
    tauto
  have hdc : ∀ Q : Finset (Fin n × Fin n),
      ∑ e ∈ Q, (univ.filter fun f => e.1 ∈ faces f ∧ e.2 ∈ faces f).card =
      ∑ f, (Q.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f).card := by
    intro Q
    have := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := Q)
      (t := (univ : Finset (Fin m))) (r := fun e f => e.1 ∈ faces f ∧ e.2 ∈ faces f)
    simpa only [Finset.bipartiteAbove, Finset.bipartiteBelow] using this
  have hleft : ∀ Q : Finset (Fin n × Fin n), Q ⊆ P →
      ∑ e ∈ Q, (univ.filter fun f => e.1 ∈ faces f ∧ e.2 ∈ faces f).card = Q.card * 2 := by
    intro Q hQ
    refine Finset.sum_const_nat fun e he => ?_
    have hadj : G.Adj e.1 e.2 := by
      have := hQ he
      rw [hPdef, mem_filter] at this
      exact this.2
    exact hcount e.1 e.2 hadj
  have hfaceP : ∀ f, (P.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) = (faces f).offDiag := by
    intro f
    ext ⟨a, b⟩
    simp only [hPdef, mem_filter, mem_univ, true_and, Finset.mem_offDiag]
    constructor
    · rintro ⟨hab, ha, hb⟩
      exact ⟨ha, hb, G.ne_of_adj hab⟩
    · rintro ⟨ha, hb, hne⟩
      exact ⟨(hface f).2 a ha b hb hne, ha, hb⟩
  have hfacePc : ∀ f, (Pc.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f) ⊆
      (faces f).offDiag.filter (fun e => side e.1 ≠ side e.2) := by
    intro f e he
    simp only [hPcdef, mem_filter, mem_univ, true_and, Finset.mem_offDiag] at he ⊢
    exact ⟨⟨he.2.1, he.2.2, G.ne_of_adj he.1.1⟩, he.1.2⟩
  have hPsub : Pc ⊆ P := by
    intro e he
    simp only [hPcdef, hPdef, mem_filter, mem_univ, true_and] at he ⊢
    exact he.1
  have e1 : P.card * 2 = m * 6 := by
    rw [← hleft P (subset_refl _), hdc P]
    rw [Finset.sum_congr rfl fun f _ => by rw [hfaceP f, Finset.offDiag_card, (hface f).1]]
    simp
  have e2 : Pc.card * 2 ≤ m * 4 := by
    rw [← hleft Pc hPsub, hdc Pc]
    calc ∑ f, (Pc.filter fun e => e.1 ∈ faces f ∧ e.2 ∈ faces f).card
        ≤ ∑ _f : Fin m, 4 := Finset.sum_le_sum fun f _ =>
          (Finset.card_le_card (hfacePc f)).trans (cut_tri_le (faces f) (hface f).1 side)
      _ = m * 4 := by simp
  omega

end OMA.P_mo_417378_R2_H3

theorem OMA.solution : OMA.R_mo_417378_R2.H3 := OMA.P_mo_417378_R2_H3.test_H3
