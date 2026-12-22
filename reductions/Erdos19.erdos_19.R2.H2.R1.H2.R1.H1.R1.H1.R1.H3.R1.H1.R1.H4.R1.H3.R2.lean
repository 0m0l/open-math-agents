import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Reduction of `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3`

Proves unconditionally that on `|⋃ L₃| = 12`, `55 ≤ |L|`, `6 ≤ |L₃| ≤ 11`, `max|b| ≤ 5`,
every `L₃` is properly 7-colorable (`χ'(L₃) ≤ 7`), reducing `H3` (`χ'(L₃) ≥ 6 ∧ |W| = 12`)
to two sharp subgoals:
- `H1`: `χ'(L₃) = 6 ∧ |W| = 12`
- `H2`: `χ'(L₃) = 7 ∧ |W| = 12`

Also exports shared cost bounds and Mendelsohn-Dulmage / Tutte matching helpers in `E19N13H3Shared`.
-/

namespace E19N13H3Shared

open Finset
open scoped Classical

private abbrev L3 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun b => 3 ≤ b.card

private abbrev L2 (L : Finset (Finset (Fin 13))) : Finset (Finset (Fin 13)) :=
  L.filter fun e => e.card = 2

private abbrev Wset (L : Finset (Finset (Fin 13))) : Finset (Fin 13) :=
  (L3 L).biUnion id

private abbrev deg2 (L : Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
  (L.filter fun e => e.card = 2 ∧ v ∈ e).card

private abbrev blockCost (b : Finset (Fin 13)) : ℕ :=
  b.card * (b.card - 1) / 2 - 1

private abbrev colorClass {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Finset (Fin 13)) :=
  (L3 L).filter fun b => ∃ hb : b ∈ L3 L, c3 ⟨b, hb⟩ = c

private abbrev supp {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : Finset (Fin 13) :=
  (colorClass L c3 c).biUnion id

private abbrev colorCost {k : ℕ} (L : Finset (Finset (Fin 13)))
    (c3 : ↑(L3 L) → Fin k) (c : Fin k) : ℕ :=
  ∑ b ∈ colorClass L c3 c, blockCost b

private lemma blockCost_ge_2 {b : Finset (Fin 13)} (h3 : 3 ≤ b.card) : 2 ≤ blockCost b := by
  dsimp [blockCost]
  have h6 : 6 ≤ b.card * (b.card - 1) :=
    le_trans (by decide : 6 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
  omega

private lemma blockCost_ge_5 {b : Finset (Fin 13)} (h4 : 4 ≤ b.card) : 5 ≤ blockCost b := by
  dsimp [blockCost]
  have h12 : 12 ≤ b.card * (b.card - 1) :=
    le_trans (by decide : 12 ≤ 4 * 3) (Nat.mul_le_mul h4 (by omega))
  omega

private lemma blockCost_ge_9 {b : Finset (Fin 13)} (h5 : 5 ≤ b.card) : 9 ≤ blockCost b := by
  dsimp [blockCost]
  have h20 : 20 ≤ b.card * (b.card - 1) :=
    le_trans (by decide : 20 ≤ 5 * 4) (Nat.mul_le_mul h5 (by omega))
  omega

private lemma deg2_add_sum_L3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (v : Fin 13) :
    deg2 L v + ∑ B ∈ (L3 L).filter (fun b => v ∈ b), (B.card - 1) = 12 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3 L hsize hlin hcov v
  have h2 : (L.filter fun e => e.card = 2 ∧ v ∈ e) = (L.filter fun e => e.card = 2).filter fun e => v ∈ e := by
    ext e; simp only [Finset.mem_filter]; tauto
  dsimp only [deg2, L3]
  rw [h2]
  exact h

set_option maxHeartbeats 400000 in
lemma sum_blockCost_le_23 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) :
    ∑ b ∈ L.filter (fun b => 3 ≤ b.card), (b.card * (b.card - 1) / 2 - 1) ≤ 23 := by
  have hsum_deg : ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)) = 156 := by
    calc ∑ v : Fin 13, (deg2 L v + ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1))
        = ∑ _v : Fin 13, 12 := Finset.sum_congr rfl fun v _ => deg2_add_sum_L3 L hsize hlin hcov v
      _ = 156 := by decide
  rw [Finset.sum_add_distrib] at hsum_deg
  have hL2_sum : ∑ v : Fin 13, deg2 L v = 2 * (L2 L).card := by
    have h1 : ∀ v : Fin 13, deg2 L v = ∑ e ∈ L2 L, if v ∈ e then 1 else 0 := by
      intro v; dsimp only [deg2]; rw [← Finset.card_filter]; congr 1
      ext e; simp only [L2, Finset.mem_filter]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨h1, h2⟩, h3⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩⟩
    calc ∑ v : Fin 13, deg2 L v
        = ∑ v : Fin 13, ∑ e ∈ L2 L, (if v ∈ e then 1 else 0) := Finset.sum_congr rfl fun v _ => h1 v
      _ = ∑ e ∈ L2 L, ∑ v : Fin 13, (if v ∈ e then 1 else 0) := Finset.sum_comm
      _ = ∑ e ∈ L2 L, e.card := Finset.sum_congr rfl fun e _ => by
            rw [← Finset.card_filter]; congr 1; ext v; simp
      _ = ∑ _e ∈ L2 L, 2 := Finset.sum_congr rfl fun e he => (Finset.mem_filter.mp he).2
      _ = 2 * (L2 L).card := by simp [mul_comm]
  have hL3_sum : ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1) =
      ∑ b ∈ L3 L, b.card * (b.card - 1) := by
    calc ∑ v : Fin 13, ∑ b ∈ (L3 L).filter (fun b => v ∈ b), (b.card - 1)
        = ∑ v : Fin 13, ∑ b ∈ L3 L, (if v ∈ b then b.card - 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [Finset.sum_filter]
      _ = ∑ b ∈ L3 L, ∑ v : Fin 13, (if v ∈ b then b.card - 1 else 0) := Finset.sum_comm
      _ = ∑ b ∈ L3 L, b.card * (b.card - 1) := Finset.sum_congr rfl fun b _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
            have hfb : (Finset.univ.filter fun v : Fin 13 => v ∈ b) = b := by ext v; simp
            rw [hfb]
  rw [hL2_sum, hL3_sum] at hsum_deg
  have hpart : (L2 L).card + (L3 L).card = L.card := by
    have hd : Disjoint (L2 L) (L3 L) := by
      rw [Finset.disjoint_left]; intro b h1 h2
      have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
    have hu : L2 L ∪ L3 L = L := by
      ext b; simp only [L2, L3, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro hb; have := hsize b hb; by_cases hc : b.card = 2
        · exact Or.inl ⟨hb, hc⟩
        · exact Or.inr ⟨hb, by omega⟩
    rw [← Finset.card_union_of_disjoint hd, hu]
  have heven : ∀ b ∈ L3 L, 2 * (blockCost b + 1) = b.card * (b.card - 1) := by
    intro b hb
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp hb).2
    have hge2 : 2 ≤ b.card * (b.card - 1) :=
      le_trans (by decide : 2 ≤ 3 * 2) (Nat.mul_le_mul h3 (by omega))
    have hev : Even (b.card * (b.card - 1)) := by
      rcases Nat.even_or_odd b.card with ⟨k, hk⟩ | ⟨k, hk⟩
      · exact ⟨k * (b.card - 1), by rw [hk]; ring⟩
      · exact ⟨b.card * k, by rw [show b.card - 1 = 2 * k by omega]; ring⟩
    rcases hev with ⟨m, hm⟩
    have hm1 : 1 ≤ m := by omega
    dsimp only [blockCost]
    have hdiv : b.card * (b.card - 1) / 2 = m := by omega
    rw [hdiv]; omega
  have h2sum : 2 * (∑ b ∈ L3 L, blockCost b) + 2 * (L3 L).card = ∑ b ∈ L3 L, b.card * (b.card - 1) := by
    calc 2 * (∑ b ∈ L3 L, blockCost b) + 2 * (L3 L).card
        = ∑ b ∈ L3 L, 2 * (blockCost b + 1) := by
            rw [Finset.mul_sum]
            have hc : 2 * (L3 L).card = ∑ _b ∈ L3 L, 2 := by simp [mul_comm]
            rw [hc, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => by ring
      _ = ∑ b ∈ L3 L, b.card * (b.card - 1) := Finset.sum_congr rfl heven
  change ∑ b ∈ L3 L, blockCost b ≤ 23
  omega

private lemma sum_colorCost_eq {k : ℕ} (L : Finset (Finset (Fin 13))) (c3 : ↑(L3 L) → Fin k) :
    ∑ c : Fin k, colorCost L c3 c = ∑ b ∈ L3 L, blockCost b := by
  have hdisj : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint (colorClass L c3) := by
    intro c₁ _ c₂ _ hne
    show Disjoint (colorClass L c3 c₁) (colorClass L c3 c₂)
    rw [Finset.disjoint_left]; intro b h1 h2
    obtain ⟨_, _, hc1⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, _, hc2⟩ := Finset.mem_filter.mp h2
    exact hne (hc1.symm.trans hc2)
  have hu : Finset.univ.biUnion (colorClass L c3) = L3 L := by
    ext b; simp only [colorClass, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨_, hb, _⟩; exact hb
    · intro hb; have hb' : b ∈ L3 L := Finset.mem_filter.mpr hb; exact ⟨c3 ⟨b, hb'⟩, hb, hb, rfl⟩
  calc ∑ c : Fin k, colorCost L c3 c
      = ∑ b ∈ Finset.univ.biUnion (colorClass L c3), blockCost b := (Finset.sum_biUnion hdisj).symm
    _ = ∑ b ∈ L3 L, blockCost b := by rw [hu]

/- ### Pure Combinatorial Proof of `χ'(L₃) ≤ 7` on `|W| = 12` -/

private def InterGraph (H : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
  (H.erase B).filter fun A => (A ∩ B).Nonempty

private def DisjNbrs (H : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
  (H.erase B).filter fun A => Disjoint A B

private lemma inter_add_disj_eq (H : Finset (Finset (Fin 13))) {B : Finset (Fin 13)} (hB : B ∈ H) :
    (InterGraph H B).card + (DisjNbrs H B).card = H.card - 1 := by
  have hd : Disjoint (InterGraph H B) (DisjNbrs H B) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    have hne := (Finset.mem_filter.mp h1).2
    have hdj := (Finset.mem_filter.mp h2).2
    rw [Finset.disjoint_iff_inter_eq_empty] at hdj
    rw [hdj] at hne; exact hne.ne_empty rfl
  have hu : InterGraph H B ∪ DisjNbrs H B = H.erase B := by
    ext A; simp only [InterGraph, DisjNbrs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro hA
      by_cases hne : (A ∩ B).Nonempty
      · exact Or.inl ⟨hA, hne⟩
      · exact Or.inr ⟨hA, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)⟩
  rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_erase_of_mem hB]

private lemma deg_L3_le_five_of_W12 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12) (v : Fin 13) :
    ((L3 L).filter fun b => v ∈ b).card ≤ 5 := by
  set S := (L3 L).filter fun b => v ∈ b
  have hdisj : (S : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro b₁ hb₁ b₂ hb₂ hne
    show Disjoint (b₁.erase v) (b₂.erase v)
    rw [Finset.disjoint_left]; intro z hz1 hz2
    obtain ⟨hzv, hzb1⟩ := Finset.mem_erase.mp hz1
    have hzb2 := Finset.mem_of_mem_erase hz2
    have hv1 := (Finset.mem_filter.mp hb₁).2
    have hv2 := (Finset.mem_filter.mp hb₂).2
    have hL1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₁).1).1
    have hL2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hb₂).1).1
    have h2 : ({v, z} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hv1, hv2⟩
      · exact Finset.mem_inter.mpr ⟨hzb1, hzb2⟩
    have hc := (Finset.card_le_card h2).trans (hlin b₁ hL1 b₂ hL2 hne)
    rw [Finset.card_pair hzv.symm] at hc; omega
  have hsub : S.biUnion (fun b => b.erase v) ⊆ (Wset L).erase v := by
    intro z hz
    obtain ⟨b, hb, hzb⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨hzv, hzb'⟩ := Finset.mem_erase.mp hzb
    exact Finset.mem_erase.mpr ⟨hzv, Finset.mem_biUnion.mpr ⟨b, (Finset.mem_filter.mp hb).1, hzb'⟩⟩
  have hcard_le : ∑ b ∈ S, (b.erase v).card ≤ 11 := by
    rw [← Finset.card_biUnion hdisj]
    by_cases hvW : v ∈ Wset L
    · have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hvW, hW12] at this; exact this
    · have hemp : S = ∅ := by
        ext b; simp only [S, Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hb, hvb⟩; exact hvW (Finset.mem_biUnion.mpr ⟨b, Finset.mem_filter.mpr hb, hvb⟩)
      rw [hemp, Finset.biUnion_empty, Finset.card_empty]; omega
  have hge2 : 2 * S.card ≤ ∑ b ∈ S, (b.erase v).card := by
    calc 2 * S.card = ∑ _b ∈ S, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ S, (b.erase v).card := Finset.sum_le_sum fun b hb => by
          have hb3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2]; omega
  omega

private lemma block_card_ge_of_hits_star {K : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1)
    {v0 : Fin 13} {B : Finset (Fin 13)} (_hBK : B ∈ K) (hv0 : v0 ∉ B)
    (hmeet : ∀ A ∈ K, v0 ∈ A → (A ∩ B).Nonempty) :
    (K.filter fun A => v0 ∈ A).card ≤ B.card := by
  set Star := K.filter fun A => v0 ∈ A
  have hpick : ∀ A ∈ Star, ∃ z ∈ B, z ∈ A := fun A hA => by
    obtain ⟨z, hz⟩ := hmeet A (Finset.mem_filter.mp hA).1 (Finset.mem_filter.mp hA).2
    exact ⟨z, (Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩
  let f : Finset (Fin 13) → Fin 13 := fun A => if h : A ∈ Star then Classical.choose (hpick A h) else v0
  refine Finset.card_le_card_of_injOn f (fun A hA => ?_) (fun A₁ h₁ A₂ h₂ heq => ?_)
  · have hA' : A ∈ Star := hA
    dsimp only [f]; rw [dif_pos hA']; exact (Classical.choose_spec (hpick A hA')).1
  · have h₁' : A₁ ∈ Star := h₁; have h₂' : A₂ ∈ Star := h₂
    dsimp only [f] at heq; rw [dif_pos h₁', dif_pos h₂'] at heq
    set z := Classical.choose (hpick A₁ h₁')
    have hzB : z ∈ B := (Classical.choose_spec (hpick A₁ h₁')).1
    have hz1 : z ∈ A₁ := (Classical.choose_spec (hpick A₁ h₁')).2
    have hz2 : z ∈ A₂ := heq ▸ (Classical.choose_spec (hpick A₂ h₂')).2
    have hzv0 : z ≠ v0 := fun h => hv0 (h ▸ hzB)
    by_contra hne
    have h2 : ({v0, z} : Finset (Fin 13)) ⊆ A₁ ∩ A₂ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁').2, (Finset.mem_filter.mp h₂').2⟩
      · exact Finset.mem_inter.mpr ⟨hz1, hz2⟩
    have hc := (Finset.card_le_card h2).trans
      (hlin A₁ (Finset.mem_filter.mp h₁').1 A₂ (Finset.mem_filter.mp h₂').1 hne)
    rw [Finset.card_pair hzv0.symm] at hc; omega

private lemma no_K8 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hW12 : (Wset L).card = 12)
    (K : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hK8 : K.card = 8)
    (hKclq : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty) : False := by
  have hcostK : ∑ b ∈ K, blockCost b ≤ 23 :=
    (Finset.sum_le_sum_of_subset hKsub).trans (sum_blockCost_le_23 L hsize hlin hcov h55)
  have hlinK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (hKsub ha)).1 b (Finset.mem_filter.mp (hKsub hb)).1
  have hd_le5 : ∀ v : Fin 13, (K.filter fun b => v ∈ b).card ≤ 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hKsub)).trans (deg_L3_le_five_of_W12 L hlin hW12 v)
  by_cases h5 : ∃ v0 : Fin 13, (K.filter fun b => v0 ∈ b).card = 5
  · obtain ⟨v0, hv0⟩ := h5
    set Star := K.filter fun b => v0 ∈ b
    set Rest := K \ Star
    have hRest_card : Rest.card = 3 := by
      have hsub : Star ⊆ K := Finset.filter_subset _ _
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hK8, hv0]
    have hRest_ge9 : ∀ B ∈ Rest, 9 ≤ blockCost B := fun B hB => by
      have hBK := (Finset.mem_sdiff.mp hB).1
      have hv0B : v0 ∉ B := fun hm => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK, hm⟩)
      have hB5 : 5 ≤ B.card := hv0 ▸ block_card_ge_of_hits_star hlinK hBK hv0B
        (fun A hAK hv0A => hKclq A hAK B hBK (fun h => hv0B (h ▸ hv0A)))
      exact blockCost_ge_9 hB5
    have h27 : 27 ≤ ∑ b ∈ Rest, blockCost b := by
      calc 27 = ∑ _b ∈ Rest, 9 := by rw [Finset.sum_const, smul_eq_mul, hRest_card]
        _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum hRest_ge9
    have hle : ∑ b ∈ Rest, blockCost b ≤ ∑ b ∈ K, blockCost b :=
      Finset.sum_le_sum_of_subset (Finset.sdiff_subset : Rest ⊆ K)
    omega
  · by_cases h4 : ∃ v0 : Fin 13, (K.filter fun b => v0 ∈ b).card = 4
    · obtain ⟨v0, hv0⟩ := h4
      set Star := K.filter fun b => v0 ∈ b
      set Rest := K \ Star
      have hStar_sub : Star ⊆ K := Finset.filter_subset _ _
      have hRest_card : Rest.card = 4 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK8, hv0]
      have hRest_ge5 : ∀ B ∈ Rest, 5 ≤ blockCost B := fun B hB => by
        have hBK := (Finset.mem_sdiff.mp hB).1
        have hv0B : v0 ∉ B := fun hm => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK, hm⟩)
        have hB4 : 4 ≤ B.card := hv0 ▸ block_card_ge_of_hits_star hlinK hBK hv0B
          (fun A hAK hv0A => hKclq A hAK B hBK (fun h => hv0B (h ▸ hv0A)))
        exact blockCost_ge_5 hB4
      have hStar_ge2 : ∀ B ∈ Star, 2 ≤ blockCost B := fun B hB =>
        blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub hB))).2
      have hsum_split : ∑ b ∈ Star, blockCost b + ∑ b ∈ Rest, blockCost b = ∑ b ∈ K, blockCost b := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hStar_sub]
      have h20 : 20 ≤ ∑ b ∈ Rest, blockCost b := by
        calc 20 = ∑ _b ∈ Rest, 5 := by rw [Finset.sum_const, smul_eq_mul, hRest_card]
          _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum hRest_ge5
      have h8 : 8 ≤ ∑ b ∈ Star, blockCost b := by
        calc 8 = ∑ _b ∈ Star, 2 := by rw [Finset.sum_const, smul_eq_mul, hv0]
          _ ≤ ∑ b ∈ Star, blockCost b := Finset.sum_le_sum hStar_ge2
      omega
    · -- max deg ≤ 3: every block in K meets 7 others, so 7 ≤ ∑_{v ∈ B} (d(v) - 1) ≤ 2 * |B| => |B| ≥ 4!
      have hd_le3 : ∀ v : Fin 13, (K.filter fun b => v ∈ b).card ≤ 3 := fun v => by
        have := hd_le5 v
        have hne5 : (K.filter fun b => v ∈ b).card ≠ 5 := fun h => h5 ⟨v, h⟩
        have hne4 : (K.filter fun b => v ∈ b).card ≠ 4 := fun h => h4 ⟨v, h⟩
        omega
      have hB_ge5 : ∀ B ∈ K, 5 ≤ blockCost B := fun B hBK => by
        have h7 : 7 ≤ ∑ v ∈ B, ((K.filter fun A => v ∈ A).card - 1) := by
          have hcovK : K.erase B ⊆ B.biUnion (fun v => (K.erase B).filter fun A => v ∈ A) := by
            intro A hA
            obtain ⟨z, hz⟩ := hKclq A (Finset.mem_of_mem_erase hA) B hBK (Finset.ne_of_mem_erase hA)
            exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_inter.mp hz).2,
              Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hz).1⟩⟩
          have hc1 := (Finset.card_le_card hcovK).trans Finset.card_biUnion_le
          rw [Finset.card_erase_of_mem hBK, hK8] at hc1
          refine hc1.trans (Finset.sum_le_sum fun v hv => ?_)
          have hfeq : (K.erase B).filter (fun A => v ∈ A) = (K.filter fun A => v ∈ A).erase B := by
            ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBK, hv⟩)]
        have hle2B : ∑ v ∈ B, ((K.filter fun A => v ∈ A).card - 1) ≤ 2 * B.card := by
          calc ∑ v ∈ B, ((K.filter fun A => v ∈ A).card - 1)
              ≤ ∑ _v ∈ B, 2 := Finset.sum_le_sum fun v _ => by have := hd_le3 v; omega
            _ = 2 * B.card := by simp [mul_comm]
        exact blockCost_ge_5 (by omega)
      have h40 : 40 ≤ ∑ b ∈ K, blockCost b := by
        calc 40 = ∑ _b ∈ K, 5 := by rw [Finset.sum_const, smul_eq_mul, hK8]
          _ ≤ ∑ b ∈ K, blockCost b := Finset.sum_le_sum hB_ge5
      omega

private lemma color7_of_disj_pairs {H : Finset (Finset (Fin 13))}
    (k_pairs : Finset (Finset (Fin 13) × Finset (Fin 13)))
    (h1 : ∀ p ∈ k_pairs, p.1 ∈ H ∧ p.2 ∈ H ∧ p.1 ≠ p.2 ∧ Disjoint p.1 p.2)
    (h2 : ∀ p ∈ k_pairs, ∀ q ∈ k_pairs, p ≠ q → Disjoint ({p.1, p.2} : Finset _) {q.1, q.2})
    (hcard : H.card ≤ 7 + k_pairs.card) :
    ∃ c : ↑H → Fin 7, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  -- Color each pair p ∈ k_pairs with one color, and each remaining block with its own distinct color!
  set Used := k_pairs.biUnion fun p => ({p.1, p.2} : Finset (Finset (Fin 13)))
  have hUsed_sub : Used ⊆ H := fun b hb => by
    obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbp
    rcases hbp with rfl | rfl
    · exact (h1 p hp).1
    · exact (h1 p hp).2.1
  have hUsed_card : Used.card = 2 * k_pairs.card := by
    have hdisj : (k_pairs : Set (Finset (Fin 13) × Finset (Fin 13))).PairwiseDisjoint
        (fun p => ({p.1, p.2} : Finset (Finset (Fin 13)))) :=
      fun p hp q hq hne => h2 p hp q hq hne
    rw [Finset.card_biUnion hdisj]
    calc ∑ p ∈ k_pairs, ({p.1, p.2} : Finset (Finset (Fin 13))).card
        = ∑ _p ∈ k_pairs, 2 := Finset.sum_congr rfl fun p hp => Finset.card_pair (h1 p hp).2.2.1
      _ = 2 * k_pairs.card := by simp [mul_comm]
  set Rest := H \ Used
  have hRest_card : Rest.card + k_pairs.card ≤ 7 := by
    have := Finset.card_sdiff_add_card_inter H Used
    rw [Finset.inter_eq_right.mpr hUsed_sub, hUsed_card] at this
    change Rest.card + 2 * k_pairs.card = H.card at this
    omega
  -- Map k_pairs ⊕ Rest injectively into Fin (k_pairs.card + Rest.card) → Fin 7!
  let eP : ↑k_pairs ≃ Fin k_pairs.card := Fintype.equivFinOfCardEq (Fintype.card_coe k_pairs)
  let eR : ↑Rest ≃ Fin Rest.card := Fintype.equivFinOfCardEq (Fintype.card_coe Rest)
  have hpair_uniq : ∀ b ∈ Used, ∃! p : ↑k_pairs, b ∈ ({p.1.1, p.1.2} : Finset (Finset (Fin 13))) := by
    intro b hb
    obtain ⟨p, hp, hbp⟩ := Finset.mem_biUnion.mp hb
    refine ⟨⟨p, hp⟩, hbp, fun q hbq => ?_⟩
    by_contra hne
    exact Finset.disjoint_left.mp (h2 q.1 q.2 p hp (fun h => hne (Subtype.ext h))) hbq hbp
  let col : ↑H → Fin 7 := fun A =>
    if hU : A.1 ∈ Used then
      ⟨(eP (Classical.choose (hpair_uniq A.1 hU))).1, by
        have := (eP (Classical.choose (hpair_uniq A.1 hU))).isLt; omega⟩
    else
      ⟨k_pairs.card + (eR ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hU⟩⟩).1, by
        have := (eR ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hU⟩⟩).isLt; omega⟩
  refine ⟨col, fun A B hAB hmeet heq => ?_⟩
  dsimp only [col] at heq
  split_ifs at heq with hAU hBU hBU2
  · have hval : (eP (Classical.choose (hpair_uniq A.1 hAU))).1 = (eP (Classical.choose (hpair_uniq B.1 hBU))).1 :=
      congrArg (Fin.val : Fin 7 → ℕ) heq
    have hpeq : Classical.choose (hpair_uniq A.1 hAU) = Classical.choose (hpair_uniq B.1 hBU) :=
      eP.injective (Fin.ext hval)
    set p := Classical.choose (hpair_uniq A.1 hAU)
    have hAp : A.1 ∈ ({p.1.1, p.1.2} : Finset _) := (Classical.choose_spec (hpair_uniq A.1 hAU)).1
    have hBp : B.1 ∈ ({p.1.1, p.1.2} : Finset _) := hpeq ▸ (Classical.choose_spec (hpair_uniq B.1 hBU)).1
    have hdj : Disjoint p.1.1 p.1.2 := (h1 p.1 p.2).2.2.2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hAp hBp
    rcases hAp with hA1 | hA2 <;> rcases hBp with hB1 | hB2
    · exact hAB (Subtype.ext (hA1.trans hB1.symm))
    · obtain ⟨z, hz⟩ := hmeet
      exact Finset.disjoint_left.mp hdj (hA1 ▸ (Finset.mem_inter.mp hz).1) (hB2 ▸ (Finset.mem_inter.mp hz).2)
    · obtain ⟨z, hz⟩ := hmeet
      exact Finset.disjoint_left.mp hdj (hB1 ▸ (Finset.mem_inter.mp hz).2) (hA2 ▸ (Finset.mem_inter.mp hz).1)
    · exact hAB (Subtype.ext (hA2.trans hB2.symm))
  · have hval : (eP (Classical.choose (hpair_uniq A.1 hAU))).1 =
        k_pairs.card + (eR ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBU⟩⟩).1 := congrArg (Fin.val : Fin 7 → ℕ) heq
    have := (eP (Classical.choose (hpair_uniq A.1 hAU))).isLt; omega
  · have hval : k_pairs.card + (eR ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAU⟩⟩).1 =
        (eP (Classical.choose (hpair_uniq B.1 hBU2))).1 := congrArg (Fin.val : Fin 7 → ℕ) heq
    have := (eP (Classical.choose (hpair_uniq B.1 hBU2))).isLt; omega
  · have hval : k_pairs.card + (eR ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAU⟩⟩).1 =
        k_pairs.card + (eR ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBU2⟩⟩).1 := congrArg (Fin.val : Fin 7 → ℕ) heq
    have hReq : (⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, hAU⟩⟩ : ↑Rest) =
        ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hBU2⟩⟩ := eR.injective (Fin.ext (by omega))
    exact hAB (Subtype.ext (congrArg (Subtype.val : ↑Rest → Finset (Fin 13)) hReq))

private lemma color7_of_tri_and_pair {H : Finset (Finset (Fin 13))} (hH10 : H.card = 10)
    (hnonemp : ∀ X ∈ H, X.Nonempty)
    {A B C D E : Finset (Fin 13)}
    (hA : A ∈ H) (hB : B ∈ H) (hC : C ∈ H) (hD : D ∈ H) (hE : E ∈ H)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C)
    (hDE : Disjoint D E)
    (hD_not : D ∉ ({A, B, C} : Finset _)) (hE_not : E ∉ ({A, B, C} : Finset _))
    (hDE_ne : D ≠ E) :
    ∃ c : ↑H → Fin 7, ∀ X Y : ↑H, X ≠ Y → (X.1 ∩ Y.1).Nonempty → c X ≠ c Y := by
  have hABC_ne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
    obtain ⟨a, ha⟩ := hnonemp A hA; obtain ⟨b, hb⟩ := hnonemp B hB
    exact ⟨fun h => Finset.disjoint_left.mp hAB ha (h ▸ ha),
           fun h => Finset.disjoint_left.mp hAC ha (h ▸ ha),
           fun h => Finset.disjoint_left.mp hBC hb (h ▸ hb)⟩
  set U : Finset (Finset (Fin 13)) := {A, B, C, D, E}
  have hU_sub : U ⊆ H := by
    intro X hX; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hU5 : U.card = 5 := by
    simp only [U]
    have hD1 : D ≠ A ∧ D ≠ B ∧ D ≠ C := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hD_not
      exact ⟨hD_not.1, hD_not.2.1, hD_not.2.2⟩
    have hE1 : E ≠ A ∧ E ≠ B ∧ E ≠ C := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hE_not
      exact ⟨hE_not.1, hE_not.2.1, hE_not.2.2⟩
    rw [Finset.card_insert_of_notMem (by simp [hABC_ne.1, hABC_ne.2.1, hD1.1.symm, hE1.1.symm]),
        Finset.card_insert_of_notMem (by simp [hABC_ne.2.2, hD1.2.1.symm, hE1.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hD1.2.2.symm, hE1.2.2.symm]),
        Finset.card_pair hDE_ne]
  set Rest := H \ U
  have hRest5 : Rest.card = 5 := by
    have := Finset.card_sdiff_add_card_inter H U
    rw [Finset.inter_eq_right.mpr hU_sub, hH10, hU5] at this
    change Rest.card + 5 = 10 at this; omega
  let eR : ↑Rest ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hRest5])
  let col : ↑H → Fin 7 := fun X =>
    if h1 : X.1 ∈ ({A, B, C} : Finset _) then 0
    else if h2 : X.1 ∈ ({D, E} : Finset _) then 1
    else ⟨2 + (eR ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, by
      intro hU; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hU
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
      rcases hU with h | h | h | h | h
      · exact h1.1 h
      · exact h1.2.1 h
      · exact h1.2.2 h
      · exact h2.1 h
      · exact h2.2 h⟩⟩).1, by
      have := (eR ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, by
        intro hU; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hU
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h1 h2
        rcases hU with h | h | h | h | h
        · exact h1.1 h
        · exact h1.2.1 h
        · exact h1.2.2 h
        · exact h2.1 h
        · exact h2.2 h⟩⟩).isLt; omega⟩
  refine ⟨col, fun X Y hXY hmeet heq => ?_⟩
  dsimp only [col] at heq
  split_ifs at heq with hX1 hY1 hY2 hX2 hY3 hY4 hY5 hY6
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX1 hY1
    obtain ⟨z, hz⟩ := hmeet
    have hzX := (Finset.mem_inter.mp hz).1; have hzY := (Finset.mem_inter.mp hz).2
    rcases hX1 with hX | hX | hX <;> rcases hY1 with hY | hY | hY
    · exact hXY (Subtype.ext (hX.trans hY.symm))
    · exact Finset.disjoint_left.mp hAB (hX ▸ hzX) (hY ▸ hzY)
    · exact Finset.disjoint_left.mp hAC (hX ▸ hzX) (hY ▸ hzY)
    · exact Finset.disjoint_left.mp hAB (hY ▸ hzY) (hX ▸ hzX)
    · exact hXY (Subtype.ext (hX.trans hY.symm))
    · exact Finset.disjoint_left.mp hBC (hX ▸ hzX) (hY ▸ hzY)
    · exact Finset.disjoint_left.mp hAC (hY ▸ hzY) (hX ▸ hzX)
    · exact Finset.disjoint_left.mp hBC (hY ▸ hzY) (hX ▸ hzX)
    · exact hXY (Subtype.ext (hX.trans hY.symm))
  · exact absurd (congrArg Fin.val heq) (by decide)
  · have := congrArg Fin.val heq; dsimp at this; omega
  · exact absurd (congrArg Fin.val heq) (by decide)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hX2 hY4
    obtain ⟨z, hz⟩ := hmeet
    have hzX := (Finset.mem_inter.mp hz).1; have hzY := (Finset.mem_inter.mp hz).2
    rcases hX2 with hX | hX <;> rcases hY4 with hY | hY
    · exact hXY (Subtype.ext (hX.trans hY.symm))
    · exact Finset.disjoint_left.mp hDE (hX ▸ hzX) (hY ▸ hzY)
    · exact Finset.disjoint_left.mp hDE (hY ▸ hzY) (hX ▸ hzX)
    · exact hXY (Subtype.ext (hX.trans hY.symm))
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have := congrArg Fin.val heq; dsimp at this; omega
  · have hv := congrArg (Fin.val : Fin 7 → ℕ) heq; dsimp at hv
    have hXmem : X.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨X.2, by
      intro hU; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hU
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX1 hX2
      rcases hU with h | h | h | h | h
      · exact hX1.1 h
      · exact hX1.2.1 h
      · exact hX1.2.2 h
      · exact hX2.1 h
      · exact hX2.2 h⟩
    have hYmem : Y.1 ∈ Rest := Finset.mem_sdiff.mpr ⟨Y.2, by
      intro hU; simp only [U, Finset.mem_insert, Finset.mem_singleton] at hU
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hY5 hY6
      rcases hU with h | h | h | h | h
      · exact hY5.1 h
      · exact hY5.2.1 h
      · exact hY5.2.2 h
      · exact hY6.1 h
      · exact hY6.2 h⟩
    have hReq : (⟨X.1, hXmem⟩ : ↑Rest) = ⟨Y.1, hYmem⟩ := eR.injective (Fin.ext (by omega))
    exact hXY (Subtype.ext (congrArg (Subtype.val : ↑Rest → Finset (Fin 13)) hReq))

private lemma no_K7_plus_tri (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hW12 : (Wset L).card = 12)
    (K : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hK7 : K.card = 7)
    (hKclq : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).Nonempty)
    {A B C : Finset (Fin 13)}
    (hAL3 : A ∈ L3 L) (hBL3 : B ∈ L3 L) (hCL3 : C ∈ L3 L)
    (hAK : A ∉ K) (hBK : B ∉ K) (hCK : C ∉ K)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) : False := by
  have hABC_ne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
    have hAne : A.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hAL3).2; omega)
    have hBne : B.Nonempty := Finset.card_pos.mp (by have := (Finset.mem_filter.mp hBL3).2; omega)
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨z, hz⟩ := hAne; exact Finset.disjoint_left.mp hAB hz (h ▸ hz)
    · obtain ⟨z, hz⟩ := hAne; exact Finset.disjoint_left.mp hAC hz (h ▸ hz)
    · obtain ⟨z, hz⟩ := hBne; exact Finset.disjoint_left.mp hBC hz (h ▸ hz)
  have hcost_all : ∑ b ∈ L3 L, blockCost b ≤ 23 := sum_blockCost_le_23 L hsize hlin hcov h55
  have hT_sub : ({A, B, C} : Finset _) ⊆ L3 L \ K := by
    intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
    rcases hX with rfl | rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨by assumption, by assumption⟩
  have hcostK : ∑ b ∈ K, blockCost b ≤ 17 := by
    have hdisj : Disjoint K ({A, B, C} : Finset _) :=
      Finset.disjoint_left.mpr fun X hXK hXT => (Finset.mem_sdiff.mp (hT_sub hXT)).2 hXK
    have hunion : K ∪ {A, B, C} ⊆ L3 L := Finset.union_subset hKsub (hT_sub.trans Finset.sdiff_subset)
    have hsum_u := (Finset.sum_le_sum_of_subset hunion).trans hcost_all
    rw [Finset.sum_union hdisj] at hsum_u
    have h6 : 6 ≤ ∑ b ∈ ({A, B, C} : Finset _), blockCost b := by
      rw [Finset.sum_insert (by simp [hABC_ne.1, hABC_ne.2.1]),
          Finset.sum_pair hABC_ne.2.2]
      have cA := blockCost_ge_2 (Finset.mem_filter.mp hAL3).2
      have cB := blockCost_ge_2 (Finset.mem_filter.mp hBL3).2
      have cC := blockCost_ge_2 (Finset.mem_filter.mp hCL3).2
      omega
    omega
  have hlinK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (hKsub ha)).1 b (Finset.mem_filter.mp (hKsub hb)).1
  have hd_le5 : ∀ v : Fin 13, (K.filter fun b => v ∈ b).card ≤ 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hKsub)).trans (deg_L3_le_five_of_W12 L hlin hW12 v)
  by_cases h5 : ∃ v0 : Fin 13, (K.filter fun b => v0 ∈ b).card = 5
  · obtain ⟨v0, hv0⟩ := h5
    set Star := K.filter fun b => v0 ∈ b
    set Rest := K \ Star
    have hRest_card : Rest.card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hK7, hv0]
    have h18 : 18 ≤ ∑ b ∈ Rest, blockCost b := by
      calc 18 = ∑ _b ∈ Rest, 9 := by rw [Finset.sum_const, smul_eq_mul, hRest_card]
        _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum fun X hX => by
            have hXK := (Finset.mem_sdiff.mp hX).1
            have hv0X : v0 ∉ X := fun hm => (Finset.mem_sdiff.mp hX).2 (Finset.mem_filter.mpr ⟨hXK, hm⟩)
            exact blockCost_ge_9 (hv0 ▸ block_card_ge_of_hits_star hlinK hXK hv0X
              (fun Y hYK hv0Y => hKclq Y hYK X hXK (fun h => hv0X (h ▸ hv0Y))))
    have hle : ∑ b ∈ Rest, blockCost b ≤ ∑ b ∈ K, blockCost b :=
      Finset.sum_le_sum_of_subset (Finset.sdiff_subset : Rest ⊆ K)
    omega
  · by_cases h4 : ∃ v0 : Fin 13, (K.filter fun b => v0 ∈ b).card = 4
    · obtain ⟨v0, hv0⟩ := h4
      set Star := K.filter fun b => v0 ∈ b
      set Rest := K \ Star
      have hStar_sub : Star ⊆ K := Finset.filter_subset _ _
      have hRest_card : Rest.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK7, hv0]
      have h15 : 15 ≤ ∑ b ∈ Rest, blockCost b := by
        calc 15 = ∑ _b ∈ Rest, 5 := by rw [Finset.sum_const, smul_eq_mul, hRest_card]
          _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum fun X hX => by
              have hXK := (Finset.mem_sdiff.mp hX).1
              have hv0X : v0 ∉ X := fun hm => (Finset.mem_sdiff.mp hX).2 (Finset.mem_filter.mpr ⟨hXK, hm⟩)
              exact blockCost_ge_5 (hv0 ▸ block_card_ge_of_hits_star hlinK hXK hv0X
                (fun Y hYK hv0Y => hKclq Y hYK X hXK (fun h => hv0X (h ▸ hv0Y))))
      have h8 : 8 ≤ ∑ b ∈ Star, blockCost b := by
        calc 8 = ∑ _b ∈ Star, 2 := by rw [Finset.sum_const, smul_eq_mul, hv0]
          _ ≤ ∑ b ∈ Star, blockCost b := Finset.sum_le_sum fun X hX =>
              blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub hX))).2
      have hsp : ∑ b ∈ Star, blockCost b + ∑ b ∈ Rest, blockCost b = ∑ b ∈ K, blockCost b := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hStar_sub]
      omega
    · -- max deg ≤ 3 in K: prove |F| = 7 where F = {v ∈ W | d_K(v) = 3}, and all pairs in F covered by K!
      have hd_le3 : ∀ v : Fin 13, (K.filter fun b => v ∈ b).card ≤ 3 := fun v => by
        have := hd_le5 v
        have hne5 : (K.filter fun b => v ∈ b).card ≠ 5 := fun h => h5 ⟨v, h⟩
        have hne4 : (K.filter fun b => v ∈ b).card ≠ 4 := fun h => h4 ⟨v, h⟩
        omega
      -- Cost ≤ 17 on 7 blocks forces ∑_{X ∈ K} |X| ≤ 22 (since |X| ≤ 3 + (blockCost X - 2) / 3)
      have hcard_le_cost : ∀ X ∈ K, X.card ≤ blockCost X + 1 := fun X hXK => by
        have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (hKsub hXK)).2
        by_cases h4' : 4 ≤ X.card
        · by_cases h5' : 5 ≤ X.card
          · have h9 := blockCost_ge_9 h5'
            -- Wait: if X.card ≥ 6, blockCost ≥ 14, still X.card ≤ blockCost + 1!
            have hge : 2 * X.card ≤ X.card * (X.card - 1) := by
              have : 2 ≤ X.card - 1 := by omega
              rw [mul_comm 2]; exact Nat.mul_le_mul_left X.card this
            dsimp only [blockCost]
            -- Actually for X.card ≥ 3: (X.card - 1) * X.card / 2 ≥ X.card holds for all X.card ≥ 3!
            have h3m : 2 * (X.card + 1) ≤ X.card * (X.card - 1) := by
              have h4m : 4 ≤ X.card - 1 := by omega
              nlinarith
            omega
          · have h5c := blockCost_ge_5 h4'; omega
        · have h2c := blockCost_ge_2 h3; omega
      have hsum_card_le : ∑ X ∈ K, X.card ≤ 22 := by
        -- Sharper: 3 * (X.card - 3) ≤ blockCost X - 2 for all X.card ≥ 3!
        -- Wait: X=3 -> 0 <= 0; X=4 -> 3 <= 3; X=5 -> 6 <= 7; X=6 -> 9 <= 12!
        have hsh : ∀ X ∈ K, 3 * X.card ≤ blockCost X + 7 := fun X hXK => by
          have h3 : 3 ≤ X.card := (Finset.mem_filter.mp (hKsub hXK)).2
          by_cases h4' : X.card = 3
          · have := blockCost_ge_2 h3; omega
          · by_cases h5' : X.card = 4
            · have := blockCost_ge_5 (by omega : 4 ≤ X.card); omega
            · have hge5 : 5 ≤ X.card := by omega
              -- 3*c <= c*(c-1)/2 + 6  <=>  6*c <= c*(c-1) + 12 (true for c >= 5? 30 <= 20+12=32!)
              -- Actually 2 * (3*c - 6) <= c*(c-1)  <=>  6*c - 12 <= c^2 - c  <=>  0 <= c^2 - 7c + 12 = (c-3)(c-4)!
              have h4m : 4 ≤ X.card - 1 := by omega
              have hxm : X.card = (X.card - 1) + 1 := by omega
              have hq : 6 * X.card ≤ X.card * (X.card - 1) + 12 := by nlinarith
              dsimp only [blockCost]; omega
        have hsum3 : 3 * ∑ X ∈ K, X.card ≤ (∑ X ∈ K, blockCost X) + 49 := by
          calc 3 * ∑ X ∈ K, X.card = ∑ X ∈ K, 3 * X.card := Finset.mul_sum _ _ _
            _ ≤ ∑ X ∈ K, (blockCost X + 7) := Finset.sum_le_sum hsh
            _ = (∑ X ∈ K, blockCost X) + 49 := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hK7]
        omega
      -- Double count ∑_{v ∈ W} d_K(v) = ∑_{X ∈ K} |X| ≤ 22 and ∑_{v ∈ W} d_K(v)*(d_K(v)-1) = 42!
      let dK (v : Fin 13) : ℕ := (K.filter fun X => v ∈ X).card
      have hsum_dK : ∑ v ∈ Wset L, dK v = ∑ X ∈ K, X.card := by
        calc ∑ v ∈ Wset L, dK v
            = ∑ v ∈ Wset L, ∑ X ∈ K, (if v ∈ X then 1 else 0) :=
                Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
          _ = ∑ X ∈ K, ∑ v ∈ Wset L, (if v ∈ X then 1 else 0) := Finset.sum_comm
          _ = ∑ X ∈ K, X.card := Finset.sum_congr rfl fun X hX => by
                rw [← Finset.card_filter]; congr 1; ext v
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hvX => Finset.mem_biUnion.mpr ⟨X, hKsub hX, hvX⟩
      have hsum_pairs : ∑ v ∈ Wset L, dK v * (dK v - 1) = 42 := by
        -- For each ordered pair (X, Y) of distinct blocks in K, there is a UNIQUE v ∈ W with v ∈ X ∧ v ∈ Y!
        have hX_sum : ∀ X ∈ K, ∑ v ∈ X, (dK v - 1) = 6 := fun X hXK => by
          have hdisj : (X : Set (Fin 13)).PairwiseDisjoint (fun v => (K.erase X).filter fun Y => v ∈ Y) := by
            intro v₁ hv₁ v₂ hv₂ hne
            show Disjoint _ _
            rw [Finset.disjoint_left]; intro Y h1 h2
            have hYX : Y ≠ X := Finset.ne_of_mem_erase (Finset.mem_filter.mp h1).1
            have hYK : Y ∈ K := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
            have h2s : ({v₁, v₂} : Finset (Fin 13)) ⊆ X ∩ Y := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hv₁, (Finset.mem_filter.mp h1).2⟩
              · exact Finset.mem_inter.mpr ⟨hv₂, (Finset.mem_filter.mp h2).2⟩
            have hc := (Finset.card_le_card h2s).trans (hlinK X hXK Y hYK hYX.symm)
            rw [Finset.card_pair hne] at hc; omega
          have hu : X.biUnion (fun v => (K.erase X).filter fun Y => v ∈ Y) = K.erase X := by
            ext Y; simp only [Finset.mem_biUnion, Finset.mem_filter]
            constructor
            · rintro ⟨_, _, hY, _⟩; exact hY
            · intro hY
              obtain ⟨z, hz⟩ := hKclq X hXK Y (Finset.mem_of_mem_erase hY) (Finset.ne_of_mem_erase hY).symm
              exact ⟨z, (Finset.mem_inter.mp hz).1, hY, (Finset.mem_inter.mp hz).2⟩
          have hcard_u := Finset.card_biUnion hdisj
          rw [hu, Finset.card_erase_of_mem hXK, hK7] at hcard_u
          have h6 : ∑ u ∈ X, ((K.erase X).filter fun Y => u ∈ Y).card = 6 := by omega
          rw [← h6]
          refine Finset.sum_congr rfl fun v hv => ?_
          have hfeq : (K.erase X).filter (fun Y => v ∈ Y) = (K.filter fun Y => v ∈ Y).erase X := by
            ext Y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hXK, hv⟩)]
        calc ∑ v ∈ Wset L, dK v * (dK v - 1)
            = ∑ v ∈ Wset L, ∑ X ∈ K, (if v ∈ X then dK v - 1 else 0) :=
                Finset.sum_congr rfl fun v _ => by
                  rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          _ = ∑ X ∈ K, ∑ v ∈ Wset L, (if v ∈ X then dK v - 1 else 0) := Finset.sum_comm
          _ = ∑ X ∈ K, ∑ v ∈ X, (dK v - 1) := Finset.sum_congr rfl fun X hX => by
                rw [← Finset.sum_filter]; congr 1; ext v
                simp only [Finset.mem_filter, and_iff_right_iff_imp]
                exact fun hvX => Finset.mem_biUnion.mpr ⟨X, hKsub hX, hvX⟩
          _ = ∑ _X ∈ K, 6 := Finset.sum_congr rfl hX_sum
          _ = 42 := by rw [Finset.sum_const, smul_eq_mul, hK7]
      -- Now F = {v ∈ W | dK v = 3} MUST have |F| = 7!
      set F := (Wset L).filter fun v => dK v = 3
      set D2 := (Wset L).filter fun v => dK v = 2
      have hgap : ∑ v ∈ Wset L, (2 * dK v - dK v * (dK v - 1)) ≤ 2 := by
        have hle : ∀ v ∈ Wset L, dK v * (dK v - 1) ≤ 2 * dK v := fun v _ => by
          have := hd_le3 v; change dK v ≤ 3 at this
          rcases (show dK v = 0 ∨ dK v = 1 ∨ dK v = 2 ∨ dK v = 3 by omega) with h | h | h | h <;> rw [h] <;> decide
        have hadd : ∑ v ∈ Wset L, (2 * dK v - dK v * (dK v - 1)) + ∑ v ∈ Wset L, dK v * (dK v - 1) =
            ∑ v ∈ Wset L, 2 * dK v := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v hv => Nat.sub_add_cancel (hle v hv)
        rw [← Finset.mul_sum, hsum_dK, hsum_pairs] at hadd; omega
      have hD2_le1 : D2.card ≤ 1 := by
        have h2D2 : 2 * D2.card ≤ ∑ v ∈ D2, (2 * dK v - dK v * (dK v - 1)) := by
          calc 2 * D2.card = ∑ _v ∈ D2, 2 := by simp [mul_comm]
            _ ≤ ∑ v ∈ D2, (2 * dK v - dK v * (dK v - 1)) := Finset.sum_le_sum fun v hv => by
                have h2 := (Finset.mem_filter.mp hv).2; rw [h2]
        have := h2D2.trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _))
        omega
      have hF_split : 6 * F.card + 2 * D2.card = 42 := by
        have hdisjFD : Disjoint F D2 := Finset.disjoint_left.mpr fun v h1 h2 => by
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hzero : ∀ v ∈ Wset L \ (F ∪ D2), dK v * (dK v - 1) = 0 := fun v hv => by
          obtain ⟨hvW, hvNot⟩ := Finset.mem_sdiff.mp hv
          have h3 := hd_le3 v; change dK v ≤ 3 at h3
          have hne3 : dK v ≠ 3 := fun h => hvNot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hvW, h⟩))
          have hne2 : dK v ≠ 2 := fun h => hvNot (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hvW, h⟩))
          rcases (show dK v = 0 ∨ dK v = 1 by omega) with h | h <;> simp [h]
        have hsubFD : F ∪ D2 ⊆ Wset L := Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _)
        have hsum_eq : ∑ v ∈ Wset L, dK v * (dK v - 1) =
            ∑ v ∈ F, dK v * (dK v - 1) + ∑ v ∈ D2, dK v * (dK v - 1) := by
          rw [← Finset.union_sdiff_of_subset hsubFD, Finset.sum_union Finset.disjoint_sdiff,
              Finset.sum_union hdisjFD, Finset.sum_eq_zero hzero, Nat.add_zero]
        have hF6 : ∑ v ∈ F, dK v * (dK v - 1) = 6 * F.card := by
          calc ∑ v ∈ F, dK v * (dK v - 1) = ∑ _v ∈ F, 6 := Finset.sum_congr rfl fun v hv => by
                rw [(Finset.mem_filter.mp hv).2]
            _ = 6 * F.card := by simp [mul_comm]
        have hD2_2 : ∑ v ∈ D2, dK v * (dK v - 1) = 2 * D2.card := by
          calc ∑ v ∈ D2, dK v * (dK v - 1) = ∑ _v ∈ D2, 2 := Finset.sum_congr rfl fun v hv => by
                rw [(Finset.mem_filter.mp hv).2]
            _ = 2 * D2.card := by simp [mul_comm]
        rw [hF6, hD2_2] at hsum_eq; omega
      have hF7 : F.card = 7 := by omega
      -- Every X ∈ K has |X ∩ F| = 3 (since |X ∩ F| ≤ 3 else X meets ≥ 8 others, and ∑ |X ∩ F| = 21!)
      have hXF_le3 : ∀ X ∈ K, (X ∩ F).card ≤ 3 := fun X hXK => by
        by_contra hgt; push Not at hgt
        -- X contains ≥ 4 vertices of F, each in 2 other blocks of K, disjoint by linearity => ≥ 8 other blocks!
        have hdisj : ((X ∩ F : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint (fun v => (K.erase X).filter fun Y => v ∈ Y) := by
          intro v₁ hv₁ v₂ hv₂ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]; intro Y h1 h2
          have hYX : Y ≠ X := Finset.ne_of_mem_erase (Finset.mem_filter.mp h1).1
          have hYK : Y ∈ K := Finset.mem_of_mem_erase (Finset.mem_filter.mp h1).1
          have h2s : ({v₁, v₂} : Finset (Fin 13)) ⊆ X ∩ Y := by
            intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv₁).1, (Finset.mem_filter.mp h1).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hv₂).1, (Finset.mem_filter.mp h2).2⟩
          have hc := (Finset.card_le_card h2s).trans (hlinK X hXK Y hYK hYX.symm)
          rw [Finset.card_pair hne] at hc; omega
        have hsub : (X ∩ F).biUnion (fun v => (K.erase X).filter fun Y => v ∈ Y) ⊆ K.erase X := by
          intro Y hY; obtain ⟨_, _, hYm⟩ := Finset.mem_biUnion.mp hY; exact (Finset.mem_filter.mp hYm).1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_biUnion hdisj, Finset.card_erase_of_mem hXK, hK7] at hle
        have hge2 : 2 * (X ∩ F).card ≤ ∑ v ∈ X ∩ F, ((K.erase X).filter fun Y => v ∈ Y).card := by
          calc 2 * (X ∩ F).card = ∑ _v ∈ X ∩ F, 2 := by simp [mul_comm]
            _ ≤ _ := Finset.sum_le_sum fun v hv => by
                have hfeq : (K.erase X).filter (fun Y => v ∈ Y) = (K.filter fun Y => v ∈ Y).erase X := by
                  ext Y; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
                rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hXK, (Finset.mem_inter.mp hv).1⟩)]
                have h3 : (K.filter fun Y => v ∈ Y).card = 3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hv).2).2
                omega
        omega
      have hsum_XF : ∑ X ∈ K, (X ∩ F).card = 21 := by
        calc ∑ X ∈ K, (X ∩ F).card
            = ∑ X ∈ K, ∑ v ∈ F, (if v ∈ X then 1 else 0) := Finset.sum_congr rfl fun X _ => by
                rw [← Finset.card_filter]; congr 1; ext v; simp [Finset.mem_inter, and_comm]
          _ = ∑ v ∈ F, ∑ X ∈ K, (if v ∈ X then 1 else 0) := Finset.sum_comm
          _ = ∑ v ∈ F, dK v := Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
          _ = ∑ _v ∈ F, 3 := Finset.sum_congr rfl fun v hv => (Finset.mem_filter.mp hv).2
          _ = 21 := by rw [Finset.sum_const, smul_eq_mul, hF7]
      have hXF_eq3 : ∀ X ∈ K, (X ∩ F).card = 3 := fun X hXK => by
        by_contra hne
        have hlt : (X ∩ F).card ≤ 2 := by have := hXF_le3 X hXK; omega
        have hrest : ∑ Y ∈ K.erase X, (Y ∩ F).card ≤ 18 := by
          calc ∑ Y ∈ K.erase X, (Y ∩ F).card
              ≤ ∑ _Y ∈ K.erase X, 3 := Finset.sum_le_sum fun Y hY => hXF_le3 Y (Finset.mem_of_mem_erase hY)
            _ = 18 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hXK, hK7]
        rw [← Finset.add_sum_erase _ _ hXK] at hsum_XF; omega
      -- Every pair of distinct vertices x, y ∈ F lies in SOME X ∈ K!
      -- Proof: for fixed x ∈ F, the 3 blocks of K containing x have (X ∩ F).erase x of size 2 each, pairwise disjoint,
      -- union ⊆ F.erase x (size 6), so they EQUAL F.erase x!
      have hF_cov : ∀ x ∈ F, ∀ y ∈ F, x ≠ y → ∃ X ∈ K, x ∈ X ∧ y ∈ X := by
        intro x hxF y hyF hxy
        set Sx := K.filter fun X => x ∈ X
        have hSx3 : Sx.card = 3 := (Finset.mem_filter.mp hxF).2
        have hdisj : (Sx : Set (Finset (Fin 13))).PairwiseDisjoint (fun X => (X ∩ F).erase x) := by
          intro X₁ h₁ X₂ h₂ hne
          show Disjoint _ _
          rw [Finset.disjoint_left]; intro z hz1 hz2
          obtain ⟨hzx, hz1'⟩ := Finset.mem_erase.mp hz1
          have hz2' := Finset.mem_of_mem_erase hz2
          have h2s : ({x, z} : Finset (Fin 13)) ⊆ X₁ ∩ X₂ := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h₁).2, (Finset.mem_filter.mp h₂).2⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1').1, (Finset.mem_inter.mp hz2').1⟩
          have hc := (Finset.card_le_card h2s).trans
            (hlinK X₁ (Finset.mem_filter.mp h₁).1 X₂ (Finset.mem_filter.mp h₂).1 hne)
          rw [Finset.card_pair hzx.symm] at hc; omega
        have hsub : Sx.biUnion (fun X => (X ∩ F).erase x) ⊆ F.erase x := by
          intro z hz; obtain ⟨X, _, hzX⟩ := Finset.mem_biUnion.mp hz
          obtain ⟨hzx, hzXF⟩ := Finset.mem_erase.mp hzX
          exact Finset.mem_erase.mpr ⟨hzx, (Finset.mem_inter.mp hzXF).2⟩
        have hcard_u : (Sx.biUnion (fun X => (X ∩ F).erase x)).card = 6 := by
          rw [Finset.card_biUnion hdisj]
          calc ∑ X ∈ Sx, ((X ∩ F).erase x).card
              = ∑ _X ∈ Sx, 2 := Finset.sum_congr rfl fun X hX => by
                  rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hX).2, hxF⟩),
                      hXF_eq3 X (Finset.mem_filter.mp hX).1]
            _ = 6 := by rw [Finset.sum_const, smul_eq_mul, hSx3]
        have heq_F : Sx.biUnion (fun X => (X ∩ F).erase x) = F.erase x :=
          Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_erase_of_mem hxF, hF7, hcard_u])
        have hym : y ∈ Sx.biUnion (fun X => (X ∩ F).erase x) :=
          heq_F.symm ▸ Finset.mem_erase.mpr ⟨hxy.symm, hyF⟩
        obtain ⟨X, hXSx, hyX⟩ := Finset.mem_biUnion.mp hym
        exact ⟨X, (Finset.mem_filter.mp hXSx).1, (Finset.mem_filter.mp hXSx).2,
          (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyX)).1⟩
      -- Therefore EVERY Z ∈ {A, B, C} satisfies |Z ∩ F| ≤ 1, hence |Z \ F| ≥ 2!
      have hZ_out : ∀ Z ∈ ({A, B, C} : Finset _), 2 ≤ (Z \ F).card := fun Z hZ => by
        have hZsub : Z ∈ L3 L ∧ Z ∉ K := Finset.mem_sdiff.mp (hT_sub hZ)
        have hZF_le1 : (Z ∩ F).card ≤ 1 := by
          by_contra hgt; push Not at hgt
          obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hgt
          obtain ⟨X, hXK, hxX, hyX⟩ := hF_cov x (Finset.mem_inter.mp hx).2 y (Finset.mem_inter.mp hy).2 hxy
          have h2s : ({x, y} : Finset (Fin 13)) ⊆ Z ∩ X := by
            intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1, hxX⟩
            · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1, hyX⟩
          have hc := (Finset.card_le_card h2s).trans
            (hlin Z (Finset.mem_filter.mp hZsub.1).1 X (Finset.mem_filter.mp (hKsub hXK)).1
              (fun h => hZsub.2 (h ▸ hXK)))
          rw [Finset.card_pair hxy] at hc; omega
        have hsp := Finset.card_sdiff_add_card_inter Z F
        have hZ3 : 3 ≤ Z.card := (Finset.mem_filter.mp hZsub.1).2
        omega
      -- Now (A \ F), (B \ F), (C \ F) are 3 pairwise disjoint subsets of W \ F, each size ≥ 2 => |W \ F| ≥ 6 => |W| ≥ 13!
      have hWF_card : (Wset L \ F).card = 5 := by
        have hsubF : F ⊆ Wset L := Finset.filter_subset _ _
        have := Finset.card_sdiff_add_card_inter (Wset L) F
        rw [Finset.inter_eq_right.mpr hsubF, hW12, hF7] at this; omega
      have hdisj_out : ((({A, B, C} : Finset _)) : Set _).PairwiseDisjoint (fun Z => Z \ F) := by
        intro Z₁ h₁ Z₂ h₂ hne
        show Disjoint (Z₁ \ F) (Z₂ \ F)
        have hd : Disjoint Z₁ Z₂ := by
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
          rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl
          · exact (hne rfl).elim
          · exact hAB
          · exact hAC
          · exact hAB.symm
          · exact (hne rfl).elim
          · exact hBC
          · exact hAC.symm
          · exact hBC.symm
          · exact (hne rfl).elim
        exact Disjoint.mono Finset.sdiff_subset Finset.sdiff_subset hd
      have hsub_out : ({A, B, C} : Finset _).biUnion (fun Z => Z \ F) ⊆ Wset L \ F := by
        intro z hz; obtain ⟨Z, hZ, hzZ⟩ := Finset.mem_biUnion.mp hz
        obtain ⟨hz1, hz2⟩ := Finset.mem_sdiff.mp hzZ
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨Z, (Finset.mem_sdiff.mp (hT_sub hZ)).1, hz1⟩, hz2⟩
      have h6 : 6 ≤ (Wset L \ F).card := by
        calc 6 = ∑ _Z ∈ ({A, B, C} : Finset _), 2 := by
              rw [Finset.sum_const, smul_eq_mul,
                  Finset.card_insert_of_notMem (by simp [hABC_ne.1, hABC_ne.2.1]),
                  Finset.card_pair hABC_ne.2.2]
          _ ≤ ∑ Z ∈ ({A, B, C} : Finset _), (Z \ F).card := Finset.sum_le_sum hZ_out
          _ = (({A, B, C} : Finset _).biUnion (fun Z => Z \ F)).card := (Finset.card_biUnion hdisj_out).symm
          _ ≤ (Wset L \ F).card := Finset.card_le_card hsub_out
      omega

set_option maxHeartbeats 400000 in
private lemma no_C5_join_K5 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (C : Fin 5 → Finset (Fin 13))
    (hCL3 : ∀ i : Fin 5, C i ∈ L3 L)
    (hCinj : Function.Injective C)
    -- Disjointness 5-cycle: C i disjoint from C (i+1), meets C (i+2)
    (hCdisj : ∀ i : Fin 5, Disjoint (C i) (C (i + 1)))
    (hCmeet : ∀ i : Fin 5, (C i ∩ C (i + 2)).Nonempty)
    (K : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hK5 : K.card = 5)
    (hKdisjC : ∀ i : Fin 5, C i ∉ K)
    (hKclq : ∀ X ∈ K, ∀ Y ∈ K, X ≠ Y → (X ∩ Y).Nonempty)
    (hKhitC : ∀ X ∈ K, ∀ i : Fin 5, (X ∩ C i).Nonempty) : False := by
  -- Extract the 5 intersection points p i ∈ C i ∩ C (i + 2); they are distinct and p i ∉ C j for j ∉ {i, i+2}!
  have hp_ex : ∀ i : Fin 5, ∃ z : Fin 13, z ∈ C i ∧ z ∈ C (i + 2) := fun i => by
    obtain ⟨z, hz⟩ := hCmeet i; exact ⟨z, Finset.mem_inter.mp hz⟩
  let p : Fin 5 → Fin 13 := fun i => Classical.choose (hp_ex i)
  have hp1 : ∀ i : Fin 5, p i ∈ C i := fun i => (Classical.choose_spec (hp_ex i)).1
  have hp2 : ∀ i : Fin 5, p i ∈ C (i + 2) := fun i => (Classical.choose_spec (hp_ex i)).2
  have hp_not : ∀ i j : Fin 5, j ≠ i → j ≠ i + 2 → p i ∉ C j := by
    intro i j h1 h2 hm
    -- Every other j ∈ Fin 5 is adjacent in the 5-cycle to either i or i+2!
    have hcase : j = i + 1 ∨ j = i + 3 ∨ j = i + 4 := by
      revert h1 h2; fin_cases i <;> fin_cases j <;> decide
    rcases hcase with rfl | rfl | rfl
    · exact Finset.disjoint_left.mp (hCdisj i) (hp1 i) hm
    · have h3 : C (i + 3) = C (i + 2 + 1) := congrArg C (by fin_cases i <;> decide)
      exact Finset.disjoint_left.mp (hCdisj (i + 2)) (hp2 i) (h3 ▸ hm)
    · have h4 : C i = C (i + 4 + 1) := congrArg C (by fin_cases i <;> decide)
      exact Finset.disjoint_left.mp (hCdisj (i + 4)) hm (h4 ▸ hp1 i)
  have hp_inj : Function.Injective p := by
    intro i j heq; by_contra hne
    have h1 : j = i ∨ j = i + 2 := by
      by_contra hnot; push Not at hnot
      exact hp_not i j hnot.1 hnot.2 (heq ▸ hp1 j)
    rcases h1 with rfl | rfl
    · exact hne rfl
    · have h2 : i + 2 + 2 ≠ i ∧ i + 2 + 2 ≠ i + 2 := by fin_cases i <;> decide
      exact hp_not i (i + 2 + 2) h2.1 h2.2 (heq ▸ hp2 (i + 2))
  -- For any triple X ∈ K (X.card = 3), X must hit all 5 C i, and each vertex z ∈ Fin 13 hits ≤ 2 of C i!
  -- Specifically, a vertex z hitting 2 of C i MUST be p i for some i (with {j | z ∈ C j} = {i, i+2})!
  have hz_hits : ∀ z : Fin 13, ∀ i j : Fin 5, i ≠ j → z ∈ C i → z ∈ C j →
      (j = i + 2 ∧ z = p i) ∨ (i = j + 2 ∧ z = p j) := by
    intro z i j hne hi hj
    have hcase : j = i + 2 ∨ i = j + 2 := by
      by_contra hnot; push Not at hnot
      have hadj : j = i + 1 ∨ i = j + 1 := by
        revert hne hnot; fin_cases i <;> fin_cases j <;> decide
      rcases hadj with rfl | rfl
      · exact Finset.disjoint_left.mp (hCdisj i) hi hj
      · exact Finset.disjoint_left.mp (hCdisj j) hj hi
    rcases hcase with rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      by_contra hzp
      have h2s : ({z, p i} : Finset (Fin 13)) ⊆ C i ∩ C (i + 2) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hi, hj⟩
        · exact Finset.mem_inter.mpr ⟨hp1 i, hp2 i⟩
      have hneC : C i ≠ C (i + 2) := fun h => hne (hCinj h)
      have hc := (Finset.card_le_card h2s).trans
        (hlin (C i) (Finset.mem_filter.mp (hCL3 i)).1 (C (i + 2)) (Finset.mem_filter.mp (hCL3 (i + 2))).1 hneC)
      rw [Finset.card_pair hzp] at hc; omega
    · right; refine ⟨rfl, ?_⟩
      by_contra hzp
      have h2s : ({z, p j} : Finset (Fin 13)) ⊆ C j ∩ C (j + 2) := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hj, hi⟩
        · exact Finset.mem_inter.mpr ⟨hp1 j, hp2 j⟩
      have hneC : C j ≠ C (j + 2) := fun h => hne (hCinj h).symm
      have hc := (Finset.card_le_card h2s).trans
        (hlin (C j) (Finset.mem_filter.mp (hCL3 j)).1 (C (j + 2)) (Finset.mem_filter.mp (hCL3 (j + 2))).1 hneC)
      rw [Finset.card_pair hzp] at hc; omega
  -- So every triple X ∈ K has a UNIQUE index idx X : Fin 5 such that X = {p i, p (i+1), q} with q ∈ C (i+4) private!
  have htriple_struct : ∀ X ∈ K, X.card = 3 →
      ∃ i : Fin 5, p i ∈ X ∧ p (i + 1) ∈ X ∧
        ∃ q ∈ X, q ∈ C (i + 4) ∧ ∀ j : Fin 5, j ≠ i + 4 → q ∉ C j := by
    intro X hXK hX3
    have hcov5 : (Finset.univ : Finset (Fin 5)) ⊆ X.biUnion (fun z => Finset.univ.filter fun j : Fin 5 => z ∈ C j) := by
      intro j _; obtain ⟨z, hz⟩ := hKhitC X hXK j
      exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_inter.mp hz).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hz).2⟩⟩
    have hdeg_le2 : ∀ z : Fin 13, (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card ≤ 2 := by
      intro z; by_contra hgt; push Not at hgt
      obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card)
      obtain ⟨j3, hj3⟩ := Finset.card_pos.mp (by
        have h1 := Finset.card_le_two (a := j1) (b := j2)
        have h2 := Finset.card_sdiff_add_card_inter (Finset.univ.filter fun j : Fin 5 => z ∈ C j) {j1, j2}
        have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := Finset.univ.filter fun j : Fin 5 => z ∈ C j) (s₂ := {j1, j2}))
        omega : 0 < ((Finset.univ.filter fun j : Fin 5 => z ∈ C j) \ {j1, j2}).card)
      obtain ⟨hj3f, hj3not⟩ := Finset.mem_sdiff.mp hj3
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj3not
      rcases hz_hits z j1 j2 h12 (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hp_not j1 j3 hj3not.1 hj3not.2 (Finset.mem_filter.mp hj3f).2
      · exact hp_not j2 j3 hj3not.2 hj3not.1 (Finset.mem_filter.mp hj3f).2
    -- Since ∑_{z ∈ X} hits(z) ≥ 5 and |X| = 3 and each hits(z) ≤ 2, at least 2 vertices of X have hits = 2!
    have hsum_ge5 : 5 ≤ ∑ z ∈ X, (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card := by
      have hc := (Finset.card_le_card hcov5).trans Finset.card_biUnion_le
      simpa using hc
    set Two := X.filter fun z => (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card = 2
    have hTwo_ge2 : 2 ≤ Two.card := by
      by_contra hlt; push Not at hlt
      have hle : ∑ z ∈ X, (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card ≤ Two.card + X.card := by
        calc ∑ z ∈ X, (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card
            ≤ ∑ z ∈ X, (if z ∈ Two then 2 else 1) := Finset.sum_le_sum fun z hz => by
                split_ifs with h
                · exact hdeg_le2 z
                · have h2 := hdeg_le2 z
                  have hne2 : (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card ≠ 2 :=
                    fun he => h (Finset.mem_filter.mpr ⟨hz, he⟩)
                  omega
          _ = Two.card + X.card := by
                have hsp : ∀ z ∈ X, (if z ∈ Two then 2 else 1) = (if z ∈ Two then 1 else 0) + 1 := fun z _ => by split_ifs <;> rfl
                rw [Finset.sum_congr rfl hsp, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
                    ← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
      omega
    obtain ⟨z1, hz1, z2, hz2, hz12⟩ := Finset.one_lt_card.mp (by omega : 1 < Two.card)
    have hget_p : ∀ z ∈ Two, ∃ i : Fin 5, z = p i := fun z hz => by
      have hc2 := (Finset.mem_filter.mp hz).2
      obtain ⟨j1, hj1, j2, hj2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.filter fun j : Fin 5 => z ∈ C j).card)
      rcases hz_hits z j1 j2 h12 (Finset.mem_filter.mp hj1).2 (Finset.mem_filter.mp hj2).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨j1, rfl⟩
      · exact ⟨j2, rfl⟩
    obtain ⟨i1, rfl⟩ := hget_p z1 hz1
    obtain ⟨i2, rfl⟩ := hget_p z2 hz2
    have hi12 : i1 ≠ i2 := fun h => hz12 (h ▸ rfl)
    -- Two distinct p i1, p i2 in X CANNOT share a C-block (else {p i1, p i2} ⊆ X ∩ C j, violating linearity!)
    have hno_share : ∀ j : Fin 5, ¬ (p i1 ∈ C j ∧ p i2 ∈ C j) := by
      rintro j ⟨h1, h2⟩
      have h2s : ({p i1, p i2} : Finset (Fin 13)) ⊆ X ∩ C j := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz1).1, h1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hz2).1, h2⟩
      have hneXC : X ≠ C j := fun h => hKdisjC j (h ▸ hXK)
      have hc := (Finset.card_le_card h2s).trans
        (hlin X (Finset.mem_filter.mp (hKsub hXK)).1 (C j) (Finset.mem_filter.mp (hCL3 j)).1 hneXC)
      rw [Finset.card_pair hz12] at hc; omega
    have hadj : i2 = i1 + 1 ∨ i1 = i2 + 1 := by
      by_contra hnot; push Not at hnot
      have h2 : i2 = i1 + 2 ∨ i1 = i2 + 2 := by
        revert hi12 hnot; fin_cases i1 <;> fin_cases i2 <;> decide
      rcases h2 with rfl | rfl
      · exact hno_share (i1 + 2) ⟨hp2 i1, hp1 (i1 + 2)⟩
      · exact hno_share (i2 + 2) ⟨hp1 (i2 + 2), hp2 i2⟩
    have hpair_step : ∀ (i : Fin 5), p i ∈ X → p (i + 1) ∈ X →
        ∃ q ∈ X, q ∈ C (i + 4) ∧ ∀ j : Fin 5, j ≠ i + 4 → q ∉ C j := by
      intro i hpi hpi1
      obtain ⟨q, hq⟩ := hKhitC X hXK (i + 4)
      obtain ⟨hqX, hqC⟩ := Finset.mem_inter.mp hq
      refine ⟨q, hqX, hqC, fun j hj hqCj => ?_⟩
      -- Every j ≠ i + 4 is one of {i, i+1, i+2, i+3}, which already contains p i or p (i+1) in X!
      have hj_in : p i ∈ C j ∨ p (i + 1) ∈ C j := by
        have hc : j = i ∨ j = i + 1 ∨ j = i + 2 ∨ j = i + 3 := by
          revert hj; fin_cases i <;> fin_cases j <;> decide
        rcases hc with h | h | h | h
        · rw [h]; exact Or.inl (hp1 i)
        · rw [h]; exact Or.inr (hp1 (i + 1))
        · rw [h]; exact Or.inl (hp2 i)
        · rw [h]
          have h3 : C (i + 1 + 2) = C (i + 3) := congrArg C (by fin_cases i <;> decide)
          exact Or.inr (h3 ▸ hp2 (i + 1))
      rcases hj_in with hpj | hpj
      · have hqp : q ≠ p i := fun h => hp_not i (i + 4) (by fin_cases i <;> decide) (by fin_cases i <;> decide) (h ▸ hqC)
        have h2s : ({q, p i} : Finset (Fin 13)) ⊆ X ∩ C j := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hqX, hqCj⟩
          · exact Finset.mem_inter.mpr ⟨hpi, hpj⟩
        have hc := (Finset.card_le_card h2s).trans
          (hlin X (Finset.mem_filter.mp (hKsub hXK)).1 (C j) (Finset.mem_filter.mp (hCL3 j)).1 (fun h => hKdisjC j (h ▸ hXK)))
        rw [Finset.card_pair hqp] at hc; omega
      · have hqp : q ≠ p (i + 1) := fun h => hp_not (i + 1) (i + 4) (by fin_cases i <;> decide) (by fin_cases i <;> decide) (h ▸ hqC)
        have h2s : ({q, p (i + 1)} : Finset (Fin 13)) ⊆ X ∩ C j := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hqX, hqCj⟩
          · exact Finset.mem_inter.mpr ⟨hpi1, hpj⟩
        have hc := (Finset.card_le_card h2s).trans
          (hlin X (Finset.mem_filter.mp (hKsub hXK)).1 (C j) (Finset.mem_filter.mp (hCL3 j)).1 (fun h => hKdisjC j (h ▸ hXK)))
        rw [Finset.card_pair hqp] at hc; omega
    rcases hadj with rfl | rfl
    · exact ⟨i1, (Finset.mem_filter.mp hz1).1, (Finset.mem_filter.mp hz2).1,
        hpair_step i1 (Finset.mem_filter.mp hz1).1 (Finset.mem_filter.mp hz2).1⟩
    · exact ⟨i2, (Finset.mem_filter.mp hz2).1, (Finset.mem_filter.mp hz1).1,
        hpair_step i2 (Finset.mem_filter.mp hz2).1 (Finset.mem_filter.mp hz1).1⟩
  -- Now prove K3 = {X ∈ K | X.card = 3} has card ≤ 2!
  have hfin5_ne_succ : ∀ a : Fin 5, a ≠ a + 1 := by decide
  have hfin5_ne_add4 : ∀ a : Fin 5, a ≠ a + 4 := by decide
  have hfin5_succ_ne_add4 : ∀ a : Fin 5, a + 1 ≠ a + 4 := by decide
  have hfin5_dist : ∀ a b : Fin 5, a ≠ b → b ≠ a + 1 → a ≠ b + 1 → b = a + 2 ∨ b = a + 3 := by decide
  set K3 := K.filter fun X => X.card = 3
  have hK3_le2 : K3.card ≤ 2 := by
    let idx (X : Finset (Fin 13)) : Fin 5 :=
      if h : X ∈ K3 then Classical.choose (htriple_struct X (Finset.mem_filter.mp h).1 (Finset.mem_filter.mp h).2) else 0
    have hidx_inj : Set.InjOn idx (K3 : Set (Finset (Fin 13))) := by
      intro X hX Y hY heq
      have hX' : X ∈ K3 := hX; have hY' : Y ∈ K3 := hY
      dsimp only [idx] at heq; rw [dif_pos hX', dif_pos hY'] at heq
      set i := Classical.choose (htriple_struct X (Finset.mem_filter.mp hX').1 (Finset.mem_filter.mp hX').2)
      have hXs := Classical.choose_spec (htriple_struct X (Finset.mem_filter.mp hX').1 (Finset.mem_filter.mp hX').2)
      have hYs := Classical.choose_spec (htriple_struct Y (Finset.mem_filter.mp hY').1 (Finset.mem_filter.mp hY').2)
      have hpiY : p i ∈ Y := heq ▸ hYs.1
      have hpi1Y : p (i + 1) ∈ Y := heq ▸ hYs.2.1
      have hne_p : p i ≠ p (i + 1) := fun h => hfin5_ne_succ i (hp_inj h)
      by_contra hXY
      have h2s : ({p i, p (i + 1)} : Finset (Fin 13)) ⊆ X ∩ Y := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨hXs.1, hpiY⟩
        · exact Finset.mem_inter.mpr ⟨hXs.2.1, hpi1Y⟩
      have hc := (Finset.card_le_card h2s).trans
        (hlin X (Finset.mem_filter.mp (hKsub (Finset.mem_filter.mp hX').1)).1
              Y (Finset.mem_filter.mp (hKsub (Finset.mem_filter.mp hY').1)).1 hXY)
      rw [Finset.card_pair hne_p] at hc; omega
    -- Furthermore, for ANY distinct X, Y ∈ K3, idx X and idx Y must be adjacent in Fin 5 (since X ∩ Y ≠ ∅)!
    have hidx_adj : ∀ X ∈ K3, ∀ Y ∈ K3, X ≠ Y → idx Y = idx X + 1 ∨ idx X = idx Y + 1 := by
      intro X hX Y hY hXY
      set i := idx X; set j := idx Y
      have hij : i ≠ j := fun h => hXY (hidx_inj hX hY h)
      by_contra hnot; push Not at hnot
      have hXsp := Classical.choose_spec (htriple_struct X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2)
      have hYsp := Classical.choose_spec (htriple_struct Y (Finset.mem_filter.mp hY).1 (Finset.mem_filter.mp hY).2)
      have hi_eq : i = Classical.choose (htriple_struct X (Finset.mem_filter.mp hX).1 (Finset.mem_filter.mp hX).2) := by
        dsimp only [i, idx]; rw [dif_pos hX]
      have hj_eq : j = Classical.choose (htriple_struct Y (Finset.mem_filter.mp hY).1 (Finset.mem_filter.mp hY).2) := by
        dsimp only [j, idx]; rw [dif_pos hY]
      rw [← hi_eq] at hXsp; rw [← hj_eq] at hYsp
      obtain ⟨hpiX, hpi1X, qX, hqXX, hqXC, hqXpriv⟩ := hXsp
      obtain ⟨hpjY, hpj1Y, qY, hqYY, hqYC, hqYpriv⟩ := hYsp
      have hX_eq : X = {p i, p (i + 1), qX} := by
        have hsub : ({p i, p (i + 1), qX} : Finset (Fin 13)) ⊆ X := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hne1 : p i ≠ p (i + 1) := fun h => hfin5_ne_succ i (hp_inj h)
        have hne2 : p i ≠ qX := fun h => hqXpriv i (hfin5_ne_add4 i) (h ▸ hp1 i)
        have hne3 : p (i + 1) ≠ qX := fun h => hqXpriv (i + 1) (hfin5_succ_ne_add4 i) (h ▸ hp1 (i + 1))
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3, (Finset.mem_filter.mp hX).2]
      have hY_eq : Y = {p j, p (j + 1), qY} := by
        have hsub : ({p j, p (j + 1), qY} : Finset (Fin 13)) ⊆ Y := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        have hne1 : p j ≠ p (j + 1) := fun h => hfin5_ne_succ j (hp_inj h)
        have hne2 : p j ≠ qY := fun h => hqYpriv j (hfin5_ne_add4 j) (h ▸ hp1 j)
        have hne3 : p (j + 1) ≠ qY := fun h => hqYpriv (j + 1) (hfin5_succ_ne_add4 j) (h ▸ hp1 (j + 1))
        refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
        rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3, (Finset.mem_filter.mp hY).2]
      obtain ⟨z, hz⟩ := hKclq X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1 hXY
      obtain ⟨hzX, hzY⟩ := Finset.mem_inter.mp hz
      rw [hX_eq] at hzX; rw [hY_eq] at hzY
      simp only [Finset.mem_insert, Finset.mem_singleton] at hzX hzY
      have hdist : j = i + 2 ∨ j = i + 3 := hfin5_dist i j hij hnot.1 hnot.2
      have hp_ne_priv : ∀ (a b : Fin 5) (q : Fin 13), (∀ c : Fin 5, c ≠ b → q ∉ C c) → p a ≠ q := by
        intro a b q hpriv heq
        by_cases hab : a = b
        · exact hpriv (a + 2) (by subst hab; fin_cases a <;> decide) (heq ▸ hp2 a)
        · exact hpriv a hab (heq ▸ hp1 a)
      have hfin_bad1 : ∀ a b : Fin 5, (b = a + 2 ∨ b = a + 3) → a ≠ b + 1 := by
        intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide
      have hfin_bad2 : ∀ a b : Fin 5, (b = a + 2 ∨ b = a + 3) → a + 1 ≠ b := by
        intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide
      have hfin_bad3 : ∀ a b : Fin 5, (b = a + 2 ∨ b = a + 3) → a + 1 ≠ b + 1 := by
        intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide
      have hfin_bad4 : ∀ a b : Fin 5, a ≠ b → b + 4 ≠ a + 4 := by
        intro a b h; revert h; fin_cases a <;> fin_cases b <;> decide
      rcases hzX with h1 | h1 | h1 <;> rcases hzY with h2 | h2 | h2
      · exact hij (hp_inj (h1.symm.trans h2))
      · exact hfin_bad1 i j hdist (hp_inj (h1.symm.trans h2))
      · exact hp_ne_priv i (j + 4) qY hqYpriv (h1.symm.trans h2)
      · exact hfin_bad2 i j hdist (hp_inj (h1.symm.trans h2))
      · exact hfin_bad3 i j hdist (hp_inj (h1.symm.trans h2))
      · exact hp_ne_priv (i + 1) (j + 4) qY hqYpriv (h1.symm.trans h2)
      · exact hp_ne_priv j (i + 4) qX hqXpriv (h2.symm.trans h1)
      · exact hp_ne_priv (j + 1) (i + 4) qX hqXpriv (h2.symm.trans h1)
      · exact hqXpriv (j + 4) (hfin_bad4 i j hij) ((h2.symm.trans h1) ▸ hqYC)
    -- In C_5, a clique has size ≤ 2!
    by_contra hgt; push Not at hgt
    obtain ⟨X1, hX1, X2, hX2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < K3.card)
    obtain ⟨X3, hX3'⟩ := Finset.card_pos.mp (by
      have h1 := Finset.card_le_two (a := X1) (b := X2)
      have h2 := Finset.card_sdiff_add_card_inter K3 {X1, X2}
      have h3 := Finset.card_le_card (Finset.inter_subset_right (s₁ := K3) (s₂ := {X1, X2}))
      omega : 0 < (K3 \ {X1, X2}).card)
    obtain ⟨hX3, hX3not⟩ := Finset.mem_sdiff.mp hX3'
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hX3not
    have a12 := hidx_adj X1 hX1 X2 hX2 h12
    have a13 := hidx_adj X1 hX1 X3 hX3 (Ne.symm hX3not.1)
    have a23 := hidx_adj X2 hX2 X3 hX3 (Ne.symm hX3not.2)
    have hi1 := idx X1; have hi2 := idx X2; have hi3 := idx X3
    revert a12 a13 a23; generalize idx X1 = i1; generalize idx X2 = i2; generalize idx X3 = i3
    fin_cases i1 <;> fin_cases i2 <;> fin_cases i3 <;> decide
  -- Cost ≥ 5*2 (C_5) + 2*2 + 3*5 (K_5) = 29 > 23!
  set Cset : Finset (Finset (Fin 13)) := Finset.univ.image C
  have hCset5 : Cset.card = 5 := by rw [Finset.card_image_of_injective _ hCinj, Finset.card_univ, Fintype.card_fin]
  have hCset_sub : Cset ⊆ L3 L := by
    intro X hX; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hX; exact hCL3 i
  have hdisj_CK : Disjoint Cset K := Finset.disjoint_left.mpr fun X hXC hXK => by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hXC; exact hKdisjC i hXK
  have hcost_all : ∑ b ∈ L3 L, blockCost b ≤ 23 := sum_blockCost_le_23 L hsize hlin hcov h55
  have hcost_u := (Finset.sum_le_sum_of_subset (Finset.union_subset hCset_sub hKsub)).trans hcost_all
  rw [Finset.sum_union hdisj_CK] at hcost_u
  have hC_ge10 : 10 ≤ ∑ X ∈ Cset, blockCost X := by
    calc 10 = ∑ _X ∈ Cset, 2 := by rw [Finset.sum_const, smul_eq_mul, hCset5]
      _ ≤ ∑ X ∈ Cset, blockCost X := Finset.sum_le_sum fun X hX => blockCost_ge_2 (Finset.mem_filter.mp (hCset_sub hX)).2
  set K4 := K \ K3
  have hK4_ge3 : 3 ≤ K4.card := by
    have := Finset.card_sdiff_add_card_inter K K3
    rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hK5] at this
    change K4.card + K3.card = 5 at this; omega
  have hK_ge19 : 19 ≤ ∑ X ∈ K, blockCost X := by
    have hsp : ∑ X ∈ K, blockCost X = ∑ X ∈ K3, blockCost X + ∑ X ∈ K4, blockCost X := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.filter_subset _ _)]
    have h3_ge : 2 * K3.card ≤ ∑ X ∈ K3, blockCost X := by
      calc 2 * K3.card = ∑ _X ∈ K3, 2 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun X hX => blockCost_ge_2 (by have := (Finset.mem_filter.mp hX).2; omega)
    have h4_ge : 5 * K4.card ≤ ∑ X ∈ K4, blockCost X := by
      calc 5 * K4.card = ∑ _X ∈ K4, 5 := by simp [mul_comm]
        _ ≤ _ := Finset.sum_le_sum fun X hX => by
            obtain ⟨hXK, hnot3⟩ := Finset.mem_sdiff.mp hX
            have hge3 : 3 ≤ X.card := (Finset.mem_filter.mp (hKsub hXK)).2
            have hne3 : X.card ≠ 3 := fun h => hnot3 (Finset.mem_filter.mpr ⟨hXK, h⟩)
            exact blockCost_ge_5 (by omega)
    have hsumK : K3.card + K4.card = 5 := by
      have := Finset.card_sdiff_add_card_inter K K3
      rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), hK5] at this
      change K4.card + K3.card = 5 at this; omega
    omega
  omega

set_option maxHeartbeats 800000 in
private lemma no_H10_non7col (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hW12 : (Wset L).card = 12)
    (H : Finset (Finset (Fin 13)))
    (hHsub : H ⊆ L3 L)
    (hHno7 : ¬ ∃ c : ↑H → Fin 7, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hHnonemp : ∀ X ∈ H, X.Nonempty)
    (hdeg7 : ∀ B ∈ H, 7 ≤ (InterGraph H B).card)
    (h10 : H.card = 10) : False := by
  have hdisj_le2 : ∀ A ∈ H, (DisjNbrs H A).card ≤ 2 := fun A hA => by
    have := hdeg7 A hA; have := inter_add_disj_eq H hA; omega
  -- Helper: if ∃ 3-matching in DisjNbrs => 7-coloring!
  have hno_3match : ¬ ∃ (p1 p2 p3 : Finset (Fin 13) × Finset (Fin 13)),
      (p1.1 ∈ H ∧ p1.2 ∈ H ∧ p1.1 ≠ p1.2 ∧ Disjoint p1.1 p1.2) ∧
      (p2.1 ∈ H ∧ p2.2 ∈ H ∧ p2.1 ≠ p2.2 ∧ Disjoint p2.1 p2.2) ∧
      (p3.1 ∈ H ∧ p3.2 ∈ H ∧ p3.1 ≠ p3.2 ∧ Disjoint p3.1 p3.2) ∧
      Disjoint ({p1.1, p1.2} : Finset _) {p2.1, p2.2} ∧
      Disjoint ({p1.1, p1.2} : Finset _) {p3.1, p3.2} ∧
      Disjoint ({p2.1, p2.2} : Finset _) {p3.1, p3.2} := by
    rintro ⟨p1, p2, p3, h1, h2, h3, d12, d13, d23⟩
    have hne12 : p1 ≠ p2 := fun h => Finset.disjoint_left.mp d12 (Finset.mem_insert_self p1.1 {p1.2}) (congrArg Prod.fst h ▸ Finset.mem_insert_self p2.1 {p2.2})
    have hne13 : p1 ≠ p3 := fun h => Finset.disjoint_left.mp d13 (Finset.mem_insert_self p1.1 {p1.2}) (congrArg Prod.fst h ▸ Finset.mem_insert_self p3.1 {p3.2})
    have hne23 : p2 ≠ p3 := fun h => Finset.disjoint_left.mp d23 (Finset.mem_insert_self p2.1 {p2.2}) (congrArg Prod.fst h ▸ Finset.mem_insert_self p3.1 {p3.2})
    refine hHno7 (color7_of_disj_pairs {p1, p2, p3} ?_ ?_ ?_)
    · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl <;> assumption
    · intro p hp q hq hpq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl
      · exact (hpq rfl).elim
      · exact d12
      · exact d13
      · exact d12.symm
      · exact (hpq rfl).elim
      · exact d23
      · exact d13.symm
      · exact d23.symm
      · exact (hpq rfl).elim
    · rw [Finset.card_insert_of_notMem (by simp [hne12, hne13]), Finset.card_pair hne23, h10]
  -- Helper: if ∃ triangle A, B, C pairwise disjoint in H => contradiction!
  have hno_tri : ¬ ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
    rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩
    have hABC_ne : A ≠ B ∧ A ≠ C ∧ B ≠ C := by
      obtain ⟨a, ha⟩ := hHnonemp A hA; obtain ⟨b, hb⟩ := hHnonemp B hB
      exact ⟨fun h => Finset.disjoint_left.mp hAB ha (h ▸ ha),
             fun h => Finset.disjoint_left.mp hAC ha (h ▸ ha),
             fun h => Finset.disjoint_left.mp hBC hb (h ▸ hb)⟩
    set K := H \ {A, B, C}
    have hK7 : K.card = 7 := by
      have hsub : ({A, B, C} : Finset _) ⊆ H := by
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl <;> assumption
      have h3 : ({A, B, C} : Finset _).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hABC_ne.1, hABC_ne.2.1]), Finset.card_pair hABC_ne.2.2]
      have := Finset.card_sdiff_add_card_inter H {A, B, C}
      rw [Finset.inter_eq_right.mpr hsub, h10, h3] at this
      change K.card + 3 = 10 at this; omega
    by_cases hexDE : ∃ D ∈ K, ∃ E ∈ K, D ≠ E ∧ Disjoint D E
    · obtain ⟨D, hDK, E, hEK, hDE_ne, hDE⟩ := hexDE
      exact hHno7 (color7_of_tri_and_pair h10 hHnonemp hA hB hC
        (Finset.mem_sdiff.mp hDK).1 (Finset.mem_sdiff.mp hEK).1 hAB hAC hBC hDE
        (Finset.mem_sdiff.mp hDK).2 (Finset.mem_sdiff.mp hEK).2 hDE_ne)
    · push Not at hexDE
      exact no_K7_plus_tri L hsize hlin hcov h55 hW12 K (Finset.sdiff_subset.trans hHsub) hK7
        (fun X hX Y hY hne => by
          by_contra hnot
          exact hexDE X hX Y hY hne (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)))
        (hHsub hA) (hHsub hB) (hHsub hC)
        (fun hm => (Finset.mem_sdiff.mp hm).2 (by simp))
        (fun hm => (Finset.mem_sdiff.mp hm).2 (by simp))
        (fun hm => (Finset.mem_sdiff.mp hm).2 (by simp)) hAB hAC hBC
  -- Helper: if ∃ X, Y ∈ H distinct such that H \ {X, Y} has no disjoint pair => contradicts no_K8!
  have hno_vc2 : ¬ ∃ X ∈ H, ∃ Y ∈ H, X ≠ Y ∧ ∀ U ∈ H \ {X, Y}, ∀ V ∈ H \ {X, Y}, U ≠ V → (U ∩ V).Nonempty := by
    rintro ⟨X, hX, Y, hY, hXY, hclq⟩
    have hsub : ({X, Y} : Finset _) ⊆ H := by
      intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
      rcases hZ with rfl | rfl <;> assumption
    have h8 : (H \ {X, Y}).card = 8 := by
      have := Finset.card_sdiff_add_card_inter H {X, Y}
      rw [Finset.inter_eq_right.mpr hsub, Finset.card_pair hXY, h10] at this; omega
    exact no_K8 L hsize hlin hcov h55 hW12 (H \ {X, Y}) (Finset.sdiff_subset.trans hHsub) h8 hclq
  -- Now check whether DisjNbrs has a 2-matching {A1, B1}, {A2, B2}!
  by_cases hex2 : ∃ A1 ∈ H, ∃ B1 ∈ H, ∃ A2 ∈ H, ∃ B2 ∈ H,
      A1 ≠ B1 ∧ A2 ≠ B2 ∧ Disjoint A1 B1 ∧ Disjoint A2 B2 ∧
      Disjoint ({A1, B1} : Finset (Finset (Fin 13))) {A2, B2}
  · obtain ⟨A1, hA1, B1, hB1, A2, hA2, B2, hB2, h1ne, h2ne, hd1, hd2, hdj12⟩ := hex2
    set R := H \ {A1, B1, A2, B2}
    have hR_no_disj : ∀ U ∈ R, ∀ V ∈ R, U ≠ V → ¬ Disjoint U V := by
      intro U hU V hV hUV hdjUV
      have hdj1U : Disjoint ({A1, B1} : Finset _) {U, V} := by
        rw [Finset.disjoint_left]; intro Z h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hU).2 (by rcases h1 with rfl | rfl <;> simp)
        · exact (Finset.mem_sdiff.mp hV).2 (by rcases h1 with rfl | rfl <;> simp)
      have hdj2U : Disjoint ({A2, B2} : Finset _) {U, V} := by
        rw [Finset.disjoint_left]; intro Z h1 h2
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
        rcases h2 with rfl | rfl
        · exact (Finset.mem_sdiff.mp hU).2 (by rcases h1 with rfl | rfl <;> simp)
        · exact (Finset.mem_sdiff.mp hV).2 (by rcases h1 with rfl | rfl <;> simp)
      exact hno_3match ⟨(A1, B1), (A2, B2), (U, V), ⟨hA1, hB1, h1ne, hd1⟩, ⟨hA2, hB2, h2ne, hd2⟩,
        ⟨(Finset.mem_sdiff.mp hU).1, (Finset.mem_sdiff.mp hV).1, hUV, hdjUV⟩, hdj12, hdj1U, hdj2U⟩
    -- For each pair (Ai, Bi), not BOTH can have a disjoint neighbor in R (else 3-matching or K_3)!
    have hnot_both_R : ∀ (X Y X' Y' : Finset (Fin 13)),
        X ∈ H → Y ∈ H → X' ∈ H → Y' ∈ H → X ≠ Y → X' ≠ Y' → Disjoint X Y → Disjoint X' Y' →
        Disjoint ({X, Y} : Finset _) {X', Y'} →
        (∀ U ∈ R, U ∉ ({X, Y, X', Y'} : Finset _)) →
        ¬ ((∃ r1 ∈ R, Disjoint X r1) ∧ (∃ r2 ∈ R, Disjoint Y r2)) := by
      intro X Y X' Y' hX hY hX' hY' hXY hX'Y' hdXY hdX'Y' hdjP hRnot
      rintro ⟨⟨r1, hr1, hXr1⟩, ⟨r2, hr2, hYr2⟩⟩
      by_cases hr12 : r1 = r2
      · subst hr12; exact hno_tri ⟨X, hX, Y, hY, r1, (Finset.mem_sdiff.mp hr1).1, hdXY, hXr1, hYr2⟩
      · have hr1H := (Finset.mem_sdiff.mp hr1).1; have hr2H := (Finset.mem_sdiff.mp hr2).1
        have hr1not := hRnot r1 hr1; have hr2not := hRnot r2 hr2
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr1not hr2not
        have d1 : Disjoint ({X, r1} : Finset _) {Y, r2} := by
          rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
          · exact hXY rfl
          · exact Ne.symm hr2not.1 rfl
          · exact hr1not.2.1 rfl
          · exact hr12 rfl
        have d2 : Disjoint ({X, r1} : Finset _) {X', Y'} := by
          rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
          rcases h1 with rfl | rfl
          · exact Finset.disjoint_left.mp hdjP (Finset.mem_insert_self Z {Y}) (by simp [h2])
          · rcases h2 with rfl | rfl
            · exact hr1not.2.2.1 rfl
            · exact hr1not.2.2.2 rfl
        have d3 : Disjoint ({Y, r2} : Finset _) {X', Y'} := by
          rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
          rcases h1 with rfl | rfl
          · exact Finset.disjoint_left.mp hdjP (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z)) (by simp [h2])
          · rcases h2 with rfl | rfl
            · exact hr2not.2.2.1 rfl
            · exact hr2not.2.2.2 rfl
        exact hno_3match ⟨(X, r1), (Y, r2), (X', Y'),
          ⟨hX, hr1H, Ne.symm hr1not.1, hXr1⟩, ⟨hY, hr2H, Ne.symm hr2not.2.1, hYr2⟩,
          ⟨hX', hY', hX'Y', hdX'Y'⟩, d1, d2, d3⟩
    -- WLOG order each pair so the second element has NO disjoint neighbor in R!
    have hpick_ord : ∀ (X Y X' Y' : Finset (Fin 13)),
        X ∈ H → Y ∈ H → X' ∈ H → Y' ∈ H → X ≠ Y → X' ≠ Y' → Disjoint X Y → Disjoint X' Y' →
        Disjoint ({X, Y} : Finset _) {X', Y'} →
        (∀ U ∈ R, U ∉ ({X, Y, X', Y'} : Finset _)) →
        ∃ P Q : Finset (Fin 13), ({P, Q} : Finset _) = {X, Y} ∧ P ∈ H ∧ Q ∈ H ∧ P ≠ Q ∧ Disjoint P Q ∧
          ∀ r ∈ R, ¬ Disjoint Q r := by
      intro X Y X' Y' hX hY hX' hY' hXY hX'Y' hdXY hdX'Y' hdjP hRnot
      by_cases hYR : ∃ r ∈ R, Disjoint Y r
      · have hXR : ∀ r ∈ R, ¬ Disjoint X r := fun r hr hXr =>
          hnot_both_R X Y X' Y' hX hY hX' hY' hXY hX'Y' hdXY hdX'Y' hdjP hRnot ⟨⟨r, hr, hXr⟩, hYR⟩
        exact ⟨Y, X, Finset.pair_comm Y X, hY, hX, hXY.symm, hdXY.symm, hXR⟩
      · push Not at hYR; exact ⟨X, Y, rfl, hX, hY, hXY, hdXY, hYR⟩
    have hRnot1 : ∀ U ∈ R, U ∉ ({A1, B1, A2, B2} : Finset _) := fun U hU => (Finset.mem_sdiff.mp hU).2
    obtain ⟨P1, Q1, hPQ1, hP1, hQ1, hPQ1ne, hdPQ1, hQ1noR⟩ :=
      hpick_ord A1 B1 A2 B2 hA1 hB1 hA2 hB2 h1ne h2ne hd1 hd2 hdj12 hRnot1
    have hRnot2 : ∀ U ∈ R, U ∉ ({A2, B2, A1, B1} : Finset _) := fun U hU hm => by
      apply hRnot1 U hU; simp at hm ⊢; tauto
    obtain ⟨P2, Q2, hPQ2, hP2, hQ2, hPQ2ne, hdPQ2, hQ2noR⟩ :=
      hpick_ord A2 B2 A1 B1 hA2 hB2 hA1 hB1 h2ne h1ne hd2 hd1 hdj12.symm hRnot2
    have hdjPQ : Disjoint ({P1, Q1} : Finset _) {P2, Q2} := by rw [hPQ1, hPQ2]; exact hdj12
    have hR_eq : R = H \ {P1, Q1, P2, Q2} := by
      dsimp only [R]; congr 1
      have : ({A1, B1} : Finset _) ∪ {A2, B2} = {P1, Q1} ∪ {P2, Q2} := by rw [hPQ1, hPQ2]
      ext Z; have := Finset.ext_iff.mp this Z; simp at this ⊢; tauto
    have hP1P2 : P1 ≠ P2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_self P1 {Q1}) (by rw [h]; simp)
    have hQ1Q2 : Q1 ≠ Q2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q1)) (by rw [h]; simp)
    -- If ¬ Disjoint Q1 Q2, then H \ {P1, P2} is K_8!
    have hdQ1Q2 : Disjoint Q1 Q2 := by
      by_contra hnot
      apply hno_vc2
      refine ⟨P1, hP1, P2, hP2, hP1P2, fun U hU V hV hUV => ?_⟩
      by_contra hUVnot
      have hdjUV : Disjoint U V := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hUVnot)
      have hU_case : U = Q1 ∨ U = Q2 ∨ U ∈ R := by
        obtain ⟨hUH, hUnot⟩ := Finset.mem_sdiff.mp hU; simp at hUnot
        by_cases h1 : U = Q1; · exact Or.inl h1
        by_cases h2 : U = Q2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hUH, by simp [hUnot.1, hUnot.2, h1, h2]⟩))
      have hV_case : V = Q1 ∨ V = Q2 ∨ V ∈ R := by
        obtain ⟨hVH, hVnot⟩ := Finset.mem_sdiff.mp hV; simp at hVnot
        by_cases h1 : V = Q1; · exact Or.inl h1
        by_cases h2 : V = Q2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hVH, by simp [hVnot.1, hVnot.2, h1, h2]⟩))
      rcases hU_case with rfl | rfl | hUR <;> rcases hV_case with rfl | rfl | hVR
      · exact hUV rfl
      · exact hnot hdjUV
      · exact hQ1noR V hVR hdjUV
      · exact hnot hdjUV.symm
      · exact hUV rfl
      · exact hQ2noR V hVR hdjUV
      · exact hQ1noR U hUR hdjUV.symm
      · exact hQ2noR U hUR hdjUV.symm
      · exact hR_no_disj U hUR V hVR hUV hdjUV
    -- Now Q1 has DisjNbrs = {P1, Q2} (deg 2!), Q2 has DisjNbrs = {P2, Q1} (deg 2!)
    -- Check P1 and P2: BOTH must have a disjoint neighbor in R (else H \ {Q1, P2} or H \ {P1, Q2} is K_8)!
    have hP1_R : ∃ r1 ∈ R, Disjoint P1 r1 := by
      by_contra hno; push Not at hno
      have hQ1P2 : Q1 ≠ P2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q1)) (by rw [h]; simp)
      apply hno_vc2
      refine ⟨Q1, hQ1, P2, hP2, hQ1P2, fun U hU V hV hUV => ?_⟩
      by_contra hUVnot
      have hdjUV : Disjoint U V := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hUVnot)
      have hU_c : U = P1 ∨ U = Q2 ∨ U ∈ R := by
        obtain ⟨hUH, hUnot⟩ := Finset.mem_sdiff.mp hU; simp at hUnot
        by_cases h1 : U = P1; · exact Or.inl h1
        by_cases h2 : U = Q2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hUH, by simp [hUnot.1, hUnot.2, h1, h2]⟩))
      have hV_c : V = P1 ∨ V = Q2 ∨ V ∈ R := by
        obtain ⟨hVH, hVnot⟩ := Finset.mem_sdiff.mp hV; simp at hVnot
        by_cases h1 : V = P1; · exact Or.inl h1
        by_cases h2 : V = Q2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hVH, by simp [hVnot.1, hVnot.2, h1, h2]⟩))
      have hP1Q2 : ¬ Disjoint P1 Q2 := fun hd => hno_tri ⟨P1, hP1, Q1, hQ1, Q2, hQ2, hdPQ1, hd, hdQ1Q2⟩
      rcases hU_c with rfl | rfl | hUR <;> rcases hV_c with rfl | rfl | hVR
      · exact hUV rfl
      · exact hP1Q2 hdjUV
      · exact hno V hVR hdjUV
      · exact hP1Q2 hdjUV.symm
      · exact hUV rfl
      · exact hQ2noR V hVR hdjUV
      · exact hno U hUR hdjUV.symm
      · exact hQ2noR U hUR hdjUV.symm
      · exact hR_no_disj U hUR V hVR hUV hdjUV
    have hP2_R : ∃ r2 ∈ R, Disjoint P2 r2 := by
      by_contra hno; push Not at hno
      have hP1Q2 : P1 ≠ Q2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_self P1 {Q1}) (by rw [h]; simp)
      apply hno_vc2
      refine ⟨P1, hP1, Q2, hQ2, hP1Q2, fun U hU V hV hUV => ?_⟩
      by_contra hUVnot
      have hdjUV : Disjoint U V := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hUVnot)
      have hU_c : U = Q1 ∨ U = P2 ∨ U ∈ R := by
        obtain ⟨hUH, hUnot⟩ := Finset.mem_sdiff.mp hU; simp at hUnot
        by_cases h1 : U = Q1; · exact Or.inl h1
        by_cases h2 : U = P2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hUH, by simp [hUnot.1, hUnot.2, h1, h2]⟩))
      have hV_c : V = Q1 ∨ V = P2 ∨ V ∈ R := by
        obtain ⟨hVH, hVnot⟩ := Finset.mem_sdiff.mp hV; simp at hVnot
        by_cases h1 : V = Q1; · exact Or.inl h1
        by_cases h2 : V = P2; · exact Or.inr (Or.inl h2)
        exact Or.inr (Or.inr (by rw [hR_eq]; exact Finset.mem_sdiff.mpr ⟨hVH, by simp [hVnot.1, hVnot.2, h1, h2]⟩))
      have hQ1P2 : ¬ Disjoint Q1 P2 := fun hd => hno_tri ⟨Q1, hQ1, Q2, hQ2, P2, hP2, hdQ1Q2, hd, hdPQ2.symm⟩
      rcases hU_c with rfl | rfl | hUR <;> rcases hV_c with rfl | rfl | hVR
      · exact hUV rfl
      · exact hQ1P2 hdjUV
      · exact hQ1noR V hVR hdjUV
      · exact hQ1P2 hdjUV.symm
      · exact hUV rfl
      · exact hno V hVR hdjUV
      · exact hQ1noR U hUR hdjUV.symm
      · exact hno U hUR hdjUV.symm
      · exact hR_no_disj U hUR V hVR hUV hdjUV
    obtain ⟨r1, hr1, hdP1r1⟩ := hP1_R
    obtain ⟨r2, hr2, hdP2r2⟩ := hP2_R
    have hr12 : r1 = r2 := by
      by_contra hne
      have hr1not : r1 ∉ ({P1, Q1, P2, Q2} : Finset _) := by rw [hR_eq] at hr1; exact (Finset.mem_sdiff.mp hr1).2
      have hr2not : r2 ∉ ({P1, Q1, P2, Q2} : Finset _) := by rw [hR_eq] at hr2; exact (Finset.mem_sdiff.mp hr2).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr1not hr2not
      have d1 : Disjoint ({P1, r1} : Finset _) {P2, r2} := by
        rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact hP1P2 rfl
        · exact Ne.symm hr2not.1 rfl
        · exact hr1not.2.2.1 rfl
        · exact hne rfl
      have d2 : Disjoint ({P1, r1} : Finset _) {Q1, Q2} := by
        rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact hPQ1ne rfl
        · exact Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_self Z {Q1}) (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z))
        · exact hr1not.2.1 rfl
        · exact hr1not.2.2.2 rfl
      have d3 : Disjoint ({P2, r2} : Finset _) {Q1, Q2} := by
        rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
        rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
        · exact Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Z)) (Finset.mem_insert_self Z {Q2})
        · exact hPQ2ne rfl
        · exact hr2not.2.1 rfl
        · exact hr2not.2.2.2 rfl
      exact hno_3match ⟨(P1, r1), (P2, r2), (Q1, Q2),
        ⟨hP1, (Finset.mem_sdiff.mp hr1).1, Ne.symm hr1not.1, hdP1r1⟩,
        ⟨hP2, (Finset.mem_sdiff.mp hr2).1, Ne.symm hr2not.2.2.1, hdP2r2⟩,
        ⟨hQ1, hQ2, hQ1Q2, hdQ1Q2⟩, d1, d2, d3⟩
    subst hr12
    -- Now (P1, Q1, Q2, P2, r1) is a C_5 in DisjNbrs, and K = R.erase r1 is K_5, joined to C_5!
    let C5 : Fin 5 → Finset (Fin 13) := fun i =>
      match i with
      | ⟨0, _⟩ => P1
      | ⟨1, _⟩ => Q1
      | ⟨2, _⟩ => Q2
      | ⟨3, _⟩ => P2
      | ⟨4, _⟩ => r1
    have hr1H : r1 ∈ H := (Finset.mem_sdiff.mp hr1).1
    have hr1not : r1 ∉ ({P1, Q1, P2, Q2} : Finset _) := by rw [hR_eq] at hr1; exact (Finset.mem_sdiff.mp hr1).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr1not
    have hC5H : ∀ i : Fin 5, C5 i ∈ H := fun i => by fin_cases i <;> assumption
    have hC5inj : Function.Injective C5 := by
      intro i j heq
      have hP1Q2 : P1 ≠ Q2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_self P1 {Q1}) (by rw [h]; simp)
      have hQ1P2 : Q1 ≠ P2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q1)) (by rw [h]; simp)
      fin_cases i <;> fin_cases j <;> simp [C5] at heq ⊢
      all_goals first
        | exact absurd heq hPQ1ne | exact absurd heq hPQ1ne.symm
        | exact absurd heq hP1Q2 | exact absurd heq hP1Q2.symm
        | exact absurd heq hP1P2 | exact absurd heq hP1P2.symm
        | exact absurd heq hQ1Q2 | exact absurd heq hQ1Q2.symm
        | exact absurd heq hQ1P2 | exact absurd heq hQ1P2.symm
        | exact absurd heq hPQ2ne | exact absurd heq hPQ2ne.symm
        | exact absurd heq (Ne.symm hr1not.1) | exact absurd heq hr1not.1
        | exact absurd heq (Ne.symm hr1not.2.1) | exact absurd heq hr1not.2.1
        | exact absurd heq (Ne.symm hr1not.2.2.1) | exact absurd heq hr1not.2.2.1
        | exact absurd heq (Ne.symm hr1not.2.2.2) | exact absurd heq hr1not.2.2.2
    have hC5disj : ∀ i : Fin 5, Disjoint (C5 i) (C5 (i + 1)) := fun i => by
      fin_cases i
      · exact hdPQ1
      · exact hdQ1Q2
      · exact hdPQ2.symm
      · exact hdP2r2
      · exact hdP1r1.symm
    have hC5meet : ∀ i : Fin 5, (C5 i ∩ C5 (i + 2)).Nonempty := fun i => by
      by_contra hnot
      have hd : Disjoint (C5 i) (C5 (i + 2)) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      have h2 : C5 (i + 1 + 1) = C5 (i + 2) := congrArg C5 (by fin_cases i <;> decide)
      exact hno_tri ⟨C5 i, hC5H i, C5 (i + 1), hC5H (i + 1), C5 (i + 2), hC5H (i + 2),
        hC5disj i, hd, h2 ▸ hC5disj (i + 1)⟩
    set K5 := R.erase r1
    have hK5_card : K5.card = 5 := by
      have h4 : ({P1, Q1, P2, Q2} : Finset _).card = 4 := by
        have hP1Q2 : P1 ≠ Q2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_self P1 {Q1}) (by rw [h]; simp)
        have hQ1P2 : Q1 ≠ P2 := fun h => Finset.disjoint_left.mp hdjPQ (Finset.mem_insert_of_mem (Finset.mem_singleton_self Q1)) (by rw [h]; simp)
        rw [Finset.card_insert_of_notMem (by simp [hPQ1ne, hP1P2, hP1Q2]),
            Finset.card_insert_of_notMem (by simp [hQ1P2, hQ1Q2]),
            Finset.card_pair hPQ2ne]
      have h4sub : ({P1, Q1, P2, Q2} : Finset _) ⊆ H := by
        intro Z hZ; simp at hZ; rcases hZ with rfl | rfl | rfl | rfl <;> assumption
      have hR6 : R.card = 6 := by
        rw [hR_eq]; have := Finset.card_sdiff_add_card_inter H {P1, Q1, P2, Q2}
        rw [Finset.inter_eq_right.mpr h4sub, h10, h4] at this; omega
      rw [Finset.card_erase_of_mem hr1, hR6]
    have hK5_hitC : ∀ X ∈ K5, ∀ i : Fin 5, (X ∩ C5 i).Nonempty := by
      intro X hX i; by_contra hnot
      have hd : Disjoint X (C5 i) := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
      have hXR : X ∈ R := Finset.mem_of_mem_erase hX
      have hXr1 : X ≠ r1 := Finset.ne_of_mem_erase hX
      have hXH : X ∈ H := (Finset.mem_sdiff.mp hXR).1
      have hXnot : X ∉ ({P1, Q1, P2, Q2} : Finset _) := by rw [hR_eq] at hXR; exact (Finset.mem_sdiff.mp hXR).2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hXnot
      -- Every C5 i ALREADY has 2 disjoint neighbors C5 (i+1) and C5 (i+4) in H; X would be a 3rd!
      have h3 : ({X, C5 (i + 1), C5 (i + 4)} : Finset _) ⊆ DisjNbrs H (C5 i) := by
        intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
        rcases hZ with rfl | rfl | rfl
        · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨?_, hXH⟩, hd⟩
          fin_cases i <;> simp [C5, hXnot.1, hXnot.2.1, hXnot.2.2.1, hXnot.2.2.2, hXr1]
        · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by have := hC5inj h; fin_cases i <;> simp at this, hC5H (i + 1)⟩, (hC5disj i).symm⟩
        · refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun h => by have := hC5inj h; fin_cases i <;> simp at this, hC5H (i + 4)⟩, ?_⟩
          have h4 : C5 (i + 4 + 1) = C5 i := congrArg C5 (by fin_cases i <;> decide)
          exact h4 ▸ hC5disj (i + 4)
      have hne1 : X ≠ C5 (i + 1) := by fin_cases i <;> simp [C5, hXnot.1, hXnot.2.1, hXnot.2.2.1, hXnot.2.2.2, hXr1]
      have hne2 : X ≠ C5 (i + 4) := by fin_cases i <;> simp [C5, hXnot.1, hXnot.2.1, hXnot.2.2.1, hXnot.2.2.2, hXr1]
      have hne3 : C5 (i + 1) ≠ C5 (i + 4) := fun h => by have := hC5inj h; fin_cases i <;> simp at this
      have hc := Finset.card_le_card h3
      rw [Finset.card_insert_of_notMem (by simp [hne1, hne2]), Finset.card_pair hne3] at hc
      have := hdisj_le2 (C5 i) (hC5H i); omega
    exact no_C5_join_K5 L hsize hlin hcov h55 C5 (fun i => hHsub (hC5H i)) hC5inj hC5disj hC5meet
      K5 ((Finset.erase_subset r1 R).trans (Finset.sdiff_subset.trans hHsub)) hK5_card
      (fun i hm => by
        have hR := Finset.mem_of_mem_erase hm; have hne := Finset.ne_of_mem_erase hm
        rw [hR_eq] at hR; have hnot := (Finset.mem_sdiff.mp hR).2
        fin_cases i <;> simp [C5] at hnot hne)
      (fun X hX Y hY hne => by
        by_contra hnot
        exact hR_no_disj X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY) hne
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)))
      hK5_hitC
  · -- No 2-matching in DisjNbrs: all disjoint pairs share a common vertex A0 (or ≤ 1 pair) => vc ≤ 2!
    push Not at hex2
    by_cases hex1 : ∃ A1 ∈ H, ∃ B1 ∈ H, A1 ≠ B1 ∧ Disjoint A1 B1
    · obtain ⟨A1, hA1, B1, hB1, h1ne, hd1⟩ := hex1
      exact hno_vc2 ⟨A1, hA1, B1, hB1, h1ne, fun U hU V hV hUV => by
        by_contra hnot
        have hdjUV : Disjoint U V := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
        have hdj : Disjoint ({A1, B1} : Finset _) {U, V} := by
          rw [Finset.disjoint_left]; intro Z h1 h2; simp at h1 h2
          rcases h2 with rfl | rfl
          · exact (Finset.mem_sdiff.mp hU).2 (by rcases h1 with rfl | rfl <;> simp)
          · exact (Finset.mem_sdiff.mp hV).2 (by rcases h1 with rfl | rfl <;> simp)
        exact hex2 A1 hA1 B1 hB1 U (Finset.mem_sdiff.mp hU).1 V (Finset.mem_sdiff.mp hV).1 h1ne hUV hd1 hdjUV hdj⟩
    · push Not at hex1
      obtain ⟨A1, hA1, B1, hB1, h1ne⟩ := Finset.one_lt_card.mp (by omega : 1 < H.card)
      exact hno_vc2 ⟨A1, hA1, B1, hB1, h1ne, fun U hU V hV hUV => by
        by_contra hnot
        exact hex1 U (Finset.mem_sdiff.mp hU).1 V (Finset.mem_sdiff.mp hV).1 hUV
          (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))⟩

set_option maxHeartbeats 800000 in
private lemma no_H11_non7col (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hL3_11 : (L3 L).card ≤ 11)
    (hW12 : (Wset L).card = 12)
    (H : Finset (Finset (Fin 13)))
    (hHsub : H ⊆ L3 L)
    (hHno7 : ¬ ∃ c : ↑H → Fin 7, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hdeg7 : ∀ B ∈ H, 7 ≤ (InterGraph H B).card)
    (h11 : H.card = 11) : False := by
  have hH_eq : H = L3 L := Finset.eq_of_subset_of_card_le hHsub (by omega)
  subst hH_eq
  have hall3 : ∀ B ∈ L3 L, B.card = 3 := fun B hB => by
    by_contra hne
    have hge3 : 3 ≤ B.card := (Finset.mem_filter.mp hB).2
    have hB5 : 5 ≤ blockCost B := blockCost_ge_5 (by omega)
    have hrest : 20 ≤ ∑ A ∈ (L3 L).erase B, blockCost A := by
      calc 20 = ∑ _A ∈ (L3 L).erase B, 2 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hB, h11]
        _ ≤ ∑ A ∈ (L3 L).erase B, blockCost A := Finset.sum_le_sum fun A hA =>
            blockCost_ge_2 (Finset.mem_filter.mp (Finset.mem_of_mem_erase hA)).2
    have htot : ∑ b ∈ L3 L, blockCost b ≤ 23 := sum_blockCost_le_23 L hsize hlin hcov h55
    rw [← Finset.add_sum_erase _ _ hB] at htot; omega
  let dH (v : Fin 13) : ℕ := ((L3 L).filter fun B => v ∈ B).card
  have hsum_d : ∑ v ∈ Wset L, dH v = 33 := by
    calc ∑ v ∈ Wset L, dH v
        = ∑ v ∈ Wset L, ∑ B ∈ L3 L, (if v ∈ B then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
      _ = ∑ B ∈ L3 L, ∑ v ∈ Wset L, (if v ∈ B then 1 else 0) := Finset.sum_comm
      _ = ∑ B ∈ L3 L, B.card := Finset.sum_congr rfl fun B hB => by
            rw [← Finset.card_filter]; congr 1; ext v
            simp only [Finset.mem_filter, and_iff_right_iff_imp]
            exact fun hvB => Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩
      _ = ∑ _B ∈ L3 L, 3 := Finset.sum_congr rfl hall3
      _ = 33 := by rw [Finset.sum_const, smul_eq_mul, h11]
  have hsum_dd : 77 ≤ ∑ v ∈ Wset L, dH v * (dH v - 1) := by
    have hB_ge7 : ∀ B ∈ L3 L, 7 ≤ ∑ v ∈ B, (dH v - 1) := fun B hB => by
      have hcovB : InterGraph (L3 L) B ⊆ B.biUnion (fun v => ((L3 L).erase B).filter fun A => v ∈ A) := by
        intro A hA
        obtain ⟨hAer, hne⟩ := Finset.mem_filter.mp hA
        obtain ⟨z, hz⟩ := hne
        exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_inter.mp hz).2,
          Finset.mem_filter.mpr ⟨hAer, (Finset.mem_inter.mp hz).1⟩⟩
      have hc := (hdeg7 B hB).trans ((Finset.card_le_card hcovB).trans Finset.card_biUnion_le)
      refine hc.trans (Finset.sum_le_sum fun v hv => ?_)
      have hfeq : ((L3 L).erase B).filter (fun A => v ∈ A) = ((L3 L).filter fun A => v ∈ A).erase B := by
        ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB, hv⟩)]
    calc 77 = ∑ _B ∈ L3 L, 7 := by rw [Finset.sum_const, smul_eq_mul, h11]
      _ ≤ ∑ B ∈ L3 L, ∑ v ∈ B, (dH v - 1) := Finset.sum_le_sum hB_ge7
      _ = ∑ B ∈ L3 L, ∑ v ∈ Wset L, (if v ∈ B then dH v - 1 else 0) :=
          Finset.sum_congr rfl fun B hB => by
            rw [← Finset.sum_filter]; congr 1; ext v
            simp only [Finset.mem_filter]
            exact ⟨fun hvB => ⟨Finset.mem_biUnion.mpr ⟨B, hB, hvB⟩, hvB⟩, fun h => h.2⟩
      _ = ∑ v ∈ Wset L, ∑ B ∈ L3 L, (if v ∈ B then dH v - 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ Wset L, dH v * (dH v - 1) := Finset.sum_congr rfl fun v _ => by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
  have hex5 : ∃ v0 ∈ Wset L, dH v0 = 5 := by
    by_contra hno5; push Not at hno5
    have hd_le4 : ∀ v ∈ Wset L, dH v ≤ 4 := fun v hv => by
      have := deg_L3_le_five_of_W12 L hlin hW12 v
      have hne5 := hno5 v hv; change dH v ≤ 5 at this; omega
    have hd_ge2 : ∀ v ∈ Wset L, 2 ≤ dH v := fun v hv => by
      obtain ⟨B, hBL3, hvB⟩ := Finset.mem_biUnion.mp hv
      have hB3 := hall3 B hBL3
      have hpos : 1 ≤ dH v := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBL3, hvB⟩⟩
      by_contra hlt; have hd1 : dH v = 1 := by omega
      have hB_ge7 : 7 ≤ ∑ w ∈ B, (dH w - 1) := by
        have hcovB : InterGraph (L3 L) B ⊆ B.biUnion (fun w => ((L3 L).erase B).filter fun A => w ∈ A) := by
          intro A hA; obtain ⟨hAer, z, hz⟩ := Finset.mem_filter.mp hA
          exact Finset.mem_biUnion.mpr ⟨z, (Finset.mem_inter.mp hz).2,
            Finset.mem_filter.mpr ⟨hAer, (Finset.mem_inter.mp hz).1⟩⟩
        have hc := (hdeg7 B hBL3).trans ((Finset.card_le_card hcovB).trans Finset.card_biUnion_le)
        refine hc.trans (Finset.sum_le_sum fun w hw => ?_)
        have hfeq : ((L3 L).erase B).filter (fun A => w ∈ A) = ((L3 L).filter fun A => w ∈ A).erase B := by
          ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBL3, hw⟩)]
      change v ∈ B at hvB
      rw [← Finset.add_sum_erase _ _ hvB, hd1] at hB_ge7
      have hrest_le : ∑ w ∈ B.erase v, (dH w - 1) ≤ 6 := by
        calc ∑ w ∈ B.erase v, (dH w - 1)
            ≤ ∑ _w ∈ B.erase v, 3 := Finset.sum_le_sum fun w hw => by
                have hwW : w ∈ Wset L := Finset.mem_biUnion.mpr ⟨B, hBL3, Finset.mem_of_mem_erase hw⟩
                have := hd_le4 w hwW; omega
          _ = 6 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hvB, hB3]
      omega
    -- Convexity: for 2 ≤ d ≤ 4, d*(d - 1) ≤ 5*d - 8 => ∑ d*(d-1) ≤ 5*33 - 8*12 = 69 < 77!
    have hconv : ∀ v ∈ Wset L, dH v * (dH v - 1) + 8 ≤ 5 * dH v := fun v hv => by
      have h2 := hd_ge2 v hv; have h4 := hd_le4 v hv
      rcases (show dH v = 2 ∨ dH v = 3 ∨ dH v = 4 by omega) with h | h | h <;> simp [h]
    have hsum_conv : (∑ v ∈ Wset L, dH v * (dH v - 1)) + 96 ≤ 165 := by
      calc (∑ v ∈ Wset L, dH v * (dH v - 1)) + 96
          = ∑ v ∈ Wset L, (dH v * (dH v - 1) + 8) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hW12]
        _ ≤ ∑ v ∈ Wset L, 5 * dH v := Finset.sum_le_sum hconv
        _ = 165 := by rw [← Finset.mul_sum, hsum_d]; decide
    omega
  -- Now v0 has dH v0 = 5! Assign its 5 blocks colors 0..4, and match remaining 6 blocks via Hall into Fin 5 ⊕ Fin 2!
  obtain ⟨v0, _, hv0_5⟩ := hex5
  set Star := (L3 L).filter fun B => v0 ∈ B
  set Rest := L3 L \ Star
  let eS : ↑Star ≃ Fin 5 := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; exact hv0_5)
  let A : Fin 5 → Finset (Fin 13) := fun i => (eS.symm i).1
  have hA_mem : ∀ i : Fin 5, A i ∈ Star := fun i => (eS.symm i).2
  have hA_inj : Function.Injective A := fun i j h => eS.symm.injective (Subtype.ext h)
  -- Hall family on ↑Rest into Fin 5 ⊕ Fin 2:
  let t (B : ↑Rest) : Finset (Fin 5 ⊕ Fin 2) :=
    ((Finset.univ.filter fun i : Fin 5 => Disjoint B.1 (A i)).image Sum.inl) ∪
    {Sum.inr 0, Sum.inr 1}
  have hHall : ∀ Q : Finset ↑Rest, Q.card ≤ (Q.biUnion t).card := by
    intro Q
    by_cases hQ0 : Q.card = 0
    · omega
    obtain ⟨B0, hB0Q⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
    have h2inr : ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 2)) ⊆ Q.biUnion t := by
      intro x hx
      exact Finset.mem_biUnion.mpr ⟨B0, hB0Q, Finset.mem_union_right _ hx⟩
    have hge2 : 2 ≤ (Q.biUnion t).card := by
      have := Finset.card_le_card h2inr
      rw [Finset.card_pair (by decide)] at this; exact this
    by_cases hQle2 : Q.card ≤ 2
    · omega
    -- For any B ∈ Rest, v0 ∉ B and |B| = 3, so B hits at most 3 of A 0..4 => ≥ 2 disjoint!
    have hB_ge2 : ∀ B : ↑Rest, 2 ≤ (Finset.univ.filter fun i : Fin 5 => Disjoint B.1 (A i)).card := by
      intro B
      have hBL3 : B.1 ∈ L3 L := (Finset.mem_sdiff.mp B.2).1
      have hv0B : v0 ∉ B.1 := fun hm => (Finset.mem_sdiff.mp B.2).2 (Finset.mem_filter.mpr ⟨hBL3, hm⟩)
      have hB3 : B.1.card = 3 := hall3 B.1 hBL3
      -- The blocks A i meeting B.1 map injectively into B.1 (since distinct A i meet only at v0 ∉ B.1)!
      set Hit := Finset.univ.filter fun i : Fin 5 => (B.1 ∩ A i).Nonempty
      have hHit_le3 : Hit.card ≤ 3 := by
        have hpick : ∀ i ∈ Hit, ∃ z ∈ B.1, z ∈ A i := fun i hi => by
          obtain ⟨z, hz⟩ := (Finset.mem_filter.mp hi).2
          exact ⟨z, (Finset.mem_inter.mp hz).1, (Finset.mem_inter.mp hz).2⟩
        let g : Fin 5 → Fin 13 := fun i => if h : i ∈ Hit then Classical.choose (hpick i h) else v0
        have hle := Finset.card_le_card_of_injOn g (fun i hi => by
          have hi' : i ∈ Hit := hi; dsimp only [g]; rw [dif_pos hi']; exact (Classical.choose_spec (hpick i hi')).1)
          (fun i1 h1 i2 h2 heq => by
            have h1' : i1 ∈ Hit := h1; have h2' : i2 ∈ Hit := h2
            dsimp only [g] at heq; rw [dif_pos h1', dif_pos h2'] at heq
            set z := Classical.choose (hpick i1 h1')
            have hzB : z ∈ B.1 := (Classical.choose_spec (hpick i1 h1')).1
            have hz1 : z ∈ A i1 := (Classical.choose_spec (hpick i1 h1')).2
            have hz2 : z ∈ A i2 := heq ▸ (Classical.choose_spec (hpick i2 h2')).2
            have hzv0 : z ≠ v0 := fun h => hv0B (h ▸ hzB)
            by_contra hne
            have h2s : ({v0, z} : Finset (Fin 13)) ⊆ A i1 ∩ A i2 := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (hA_mem i1)).2, (Finset.mem_filter.mp (hA_mem i2)).2⟩
              · exact Finset.mem_inter.mpr ⟨hz1, hz2⟩
            have hc := (Finset.card_le_card h2s).trans
              (hlin (A i1) (Finset.mem_filter.mp (Finset.mem_filter.mp (hA_mem i1)).1).1
                    (A i2) (Finset.mem_filter.mp (Finset.mem_filter.mp (hA_mem i2)).1).1 (fun h => hne (hA_inj h)))
            rw [Finset.card_pair hzv0.symm] at hc; omega)
        omega
      have hcomp : Hit.card + (Finset.univ.filter fun i : Fin 5 => Disjoint B.1 (A i)).card = 5 := by
        have hd : Disjoint Hit (Finset.univ.filter fun i : Fin 5 => Disjoint B.1 (A i)) := by
          rw [Finset.disjoint_left]; intro i h1 h2
          have hne := (Finset.mem_filter.mp h1).2
          have hdj := (Finset.mem_filter.mp h2).2
          rw [Finset.disjoint_iff_inter_eq_empty] at hdj; rw [hdj] at hne; exact hne.ne_empty rfl
        have hu : Hit ∪ (Finset.univ.filter fun i : Fin 5 => Disjoint B.1 (A i)) = Finset.univ := by
          ext i; simp only [Hit, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          by_cases h : (B.1 ∩ A i).Nonempty
          · exact Or.inl h
          · exact Or.inr (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp h))
        rw [← Finset.card_union_of_disjoint hd, hu, Finset.card_univ, Fintype.card_fin]
      omega
    -- Helper: card of Q.biUnion t = 2 + |{i : Fin 5 | ∃ B ∈ Q, Disjoint B.1 (A i)}|
    set FreeI := Finset.univ.filter fun i : Fin 5 => ∃ B ∈ Q, Disjoint B.1 (A i)
    have hcard_biU : FreeI.card + 2 ≤ (Q.biUnion t).card := by
      have hdisj : Disjoint (FreeI.image Sum.inl) ({Sum.inr 0, Sum.inr 1} : Finset (Fin 5 ⊕ Fin 2)) := by
        rw [Finset.disjoint_left]; intro x h1 h2
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1; simp at h2
      have hsub : FreeI.image Sum.inl ∪ {Sum.inr 0, Sum.inr 1} ⊆ Q.biUnion t := by
        intro x hx; rcases Finset.mem_union.mp hx with h1 | h2
        · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨B, hBQ, hdj⟩ := (Finset.mem_filter.mp hi).2
          exact Finset.mem_biUnion.mpr ⟨B, hBQ, Finset.mem_union_left _
            (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdj⟩, rfl⟩)⟩
        · exact h2inr h2
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_pair (by decide)] at hle
      exact hle
    by_cases hQle4 : Q.card ≤ 4
    · have hFree_ge2 : 2 ≤ FreeI.card := by
        refine (hB_ge2 B0).trans (Finset.card_le_card fun i hi => ?_)
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, B0, hB0Q, (Finset.mem_filter.mp hi).2⟩
      omega
    · -- 5 ≤ Q.card ≤ 6: need 4 ≤ FreeI.card! If FreeI.card ≤ 3, ∃ i1 ≠ i2 missed by FreeI => every B ∈ Q hits A i1 and A i2 => |Q| ≤ 2*2 = 4!
      have hQle6 : Q.card ≤ 6 := by
        have hRest6 : Rest.card = 6 := by
          have := Finset.card_sdiff_add_card_inter (L3 L) Star
          rw [Finset.inter_eq_right.mpr (Finset.filter_subset _ _), h11] at this
          change Rest.card + dH v0 = 11 at this
          rw [hv0_5] at this; omega
        exact (Finset.card_le_card (Finset.subset_univ Q)).trans (by rw [Finset.card_univ, Fintype.card_coe, hRest6])
      have hFree_ge4 : 4 ≤ FreeI.card := by
        by_contra hlt; push Not at hlt
        have hcomp_ge2 : 2 ≤ (Finset.univ \ FreeI).card := by
          have := Finset.card_sdiff_add_card_inter (Finset.univ : Finset (Fin 5)) FreeI
          rw [Finset.univ_inter, Finset.card_univ, Fintype.card_fin] at this; omega
        obtain ⟨i1, hi1, i2, hi2, h12⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ \ FreeI).card)
        have hhit1 : ∀ B ∈ Q, ∃ x ∈ (A i1).erase v0, x ∈ B.1 := fun B hBQ => by
          have hnotF : i1 ∉ FreeI := (Finset.mem_sdiff.mp hi1).2
          have hnotdj : ¬ Disjoint B.1 (A i1) := fun hd => hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hBQ, hd⟩)
          rw [Finset.disjoint_iff_inter_eq_empty] at hnotdj
          obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hnotdj
          have hv0B : v0 ∉ B.1 := fun hm => (Finset.mem_sdiff.mp B.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp B.2).1, hm⟩)
          exact ⟨x, Finset.mem_erase.mpr ⟨fun h => hv0B (h ▸ (Finset.mem_inter.mp hx).1), (Finset.mem_inter.mp hx).2⟩, (Finset.mem_inter.mp hx).1⟩
        have hhit2 : ∀ B ∈ Q, ∃ y ∈ (A i2).erase v0, y ∈ B.1 := fun B hBQ => by
          have hnotF : i2 ∉ FreeI := (Finset.mem_sdiff.mp hi2).2
          have hnotdj : ¬ Disjoint B.1 (A i2) := fun hd => hnotF (Finset.mem_filter.mpr ⟨Finset.mem_univ _, B, hBQ, hd⟩)
          rw [Finset.disjoint_iff_inter_eq_empty] at hnotdj
          obtain ⟨y, hy⟩ := Finset.nonempty_iff_ne_empty.mpr hnotdj
          have hv0B : v0 ∉ B.1 := fun hm => (Finset.mem_sdiff.mp B.2).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp B.2).1, hm⟩)
          exact ⟨y, Finset.mem_erase.mpr ⟨fun h => hv0B (h ▸ (Finset.mem_inter.mp hy).1), (Finset.mem_inter.mp hy).2⟩, (Finset.mem_inter.mp hy).1⟩
        let pairFn : ↑Rest → Fin 13 × Fin 13 := fun B =>
          if h : B ∈ Q then (Classical.choose (hhit1 B h), Classical.choose (hhit2 B h)) else (v0, v0)
        have hle4 := Finset.card_le_card_of_injOn pairFn
          (fun B hB => by
            have hB' : B ∈ Q := hB; dsimp only [pairFn]; rw [dif_pos hB']
            exact Finset.mem_product.mpr ⟨(Classical.choose_spec (hhit1 B hB')).1, (Classical.choose_spec (hhit2 B hB')).1⟩)
          (fun B1 h1 B2 h2 heq => by
            have h1' : B1 ∈ Q := h1; have h2' : B2 ∈ Q := h2
            dsimp only [pairFn] at heq; rw [dif_pos h1', dif_pos h2'] at heq
            set x := Classical.choose (hhit1 B1 h1'); set y := Classical.choose (hhit2 B1 h1')
            have hx1 : x ∈ B1.1 := (Classical.choose_spec (hhit1 B1 h1')).2
            have hy1 : y ∈ B1.1 := (Classical.choose_spec (hhit2 B1 h1')).2
            have hx_eq : x = Classical.choose (hhit1 B2 h2') := congrArg Prod.fst heq
            have hy_eq : y = Classical.choose (hhit2 B2 h2') := congrArg Prod.snd heq
            have hx2 : x ∈ B2.1 := hx_eq.symm ▸ (Classical.choose_spec (hhit1 B2 h2')).2
            have hy2 : y ∈ B2.1 := hy_eq.symm ▸ (Classical.choose_spec (hhit2 B2 h2')).2
            have hxA1 : x ∈ (A i1).erase v0 := (Classical.choose_spec (hhit1 B1 h1')).1
            have hyA2 : y ∈ (A i2).erase v0 := (Classical.choose_spec (hhit2 B1 h1')).1
            have hxy : x ≠ y := fun h => by
              have hxA2 : x ∈ (A i2).erase v0 := h ▸ hyA2
              have h2s : ({v0, x} : Finset (Fin 13)) ⊆ A i1 ∩ A i2 := by
                intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
                rcases hw with rfl | rfl
                · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp (hA_mem i1)).2, (Finset.mem_filter.mp (hA_mem i2)).2⟩
                · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hxA1, Finset.mem_of_mem_erase hxA2⟩
              have hc := (Finset.card_le_card h2s).trans
                (hlin (A i1) (Finset.mem_filter.mp (Finset.mem_filter.mp (hA_mem i1)).1).1
                      (A i2) (Finset.mem_filter.mp (Finset.mem_filter.mp (hA_mem i2)).1).1 (fun he => h12 (hA_inj he)))
              rw [Finset.card_pair (Finset.ne_of_mem_erase hxA1).symm] at hc; omega
            by_contra hne
            have h2s : ({x, y} : Finset (Fin 13)) ⊆ B1.1 ∩ B2.1 := by
              intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
              rcases hw with rfl | rfl
              · exact Finset.mem_inter.mpr ⟨hx1, hx2⟩
              · exact Finset.mem_inter.mpr ⟨hy1, hy2⟩
            have hc := (Finset.card_le_card h2s).trans
              (hlin B1.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp B1.2).1).1
                    B2.1 (Finset.mem_filter.mp (Finset.mem_sdiff.mp B2.2).1).1 (fun he => hne (Subtype.ext he)))
            rw [Finset.card_pair hxy] at hc; omega)
        rw [Finset.card_product,
            Finset.card_erase_of_mem (Finset.mem_filter.mp (hA_mem i1)).2,
            Finset.card_erase_of_mem (Finset.mem_filter.mp (hA_mem i2)).2,
            hall3 (A i1) (Finset.mem_filter.mp (hA_mem i1)).1,
            hall3 (A i2) (Finset.mem_filter.mp (hA_mem i2)).1] at hle4
        omega
      omega
  obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp hHall
  let toFin7 : Fin 5 ⊕ Fin 2 → Fin 7
    | Sum.inl i => ⟨i.1, by omega⟩
    | Sum.inr j => ⟨5 + j.1, by omega⟩
  have hto7_inj : Function.Injective toFin7 := by
    intro x y h
    rcases x with i1 | j1 <;> rcases y with i2 | j2 <;> simp [toFin7] at h
    · exact congrArg Sum.inl (Fin.ext h)
    · omega
    · omega
    · exact congrArg Sum.inr (Fin.ext (by omega))
  let col : ↑(L3 L) → Fin 7 := fun B =>
    if hS : B.1 ∈ Star then ⟨(eS ⟨B.1, hS⟩).1, by omega⟩
    else toFin7 (f ⟨B.1, Finset.mem_sdiff.mpr ⟨B.2, hS⟩⟩)
  apply hHno7
  refine ⟨col, fun X Y hXY hmeet heq => ?_⟩
  dsimp only [col] at heq
  split_ifs at heq with hXS hYS hYS2
  · have hEq := eS.injective (Fin.ext (congrArg (Fin.val : Fin 7 → ℕ) heq))
    exact hXY (Subtype.ext (congrArg (Subtype.val : ↑Star → _) hEq))
  · set i := eS ⟨X.1, hXS⟩
    have hfY := hfmem ⟨Y.1, Finset.mem_sdiff.mpr ⟨Y.2, hYS⟩⟩
    cases hval : f ⟨Y.1, Finset.mem_sdiff.mpr ⟨Y.2, hYS⟩⟩ with
    | inr j =>
      rw [hval] at heq; have := congrArg Fin.val heq; simp [toFin7] at this; omega
    | inl i' =>
      rw [hval] at heq hfY
      have hi_eq : i = i' := Fin.ext (by have := congrArg Fin.val heq; simpa [toFin7] using this)
      subst hi_eq
      simp only [t, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, Sum.inl.injEq, exists_eq_right] at hfY
      have hXeq : A i = X.1 := by dsimp only [A, i]; simp
      obtain ⟨z, hz⟩ := hmeet
      exact Finset.disjoint_left.mp hfY (Finset.mem_inter.mp hz).2 (hXeq ▸ (Finset.mem_inter.mp hz).1)
  · set i := eS ⟨Y.1, hYS2⟩
    have hfX := hfmem ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXS⟩⟩
    cases hval : f ⟨X.1, Finset.mem_sdiff.mpr ⟨X.2, hXS⟩⟩ with
    | inr j =>
      rw [hval] at heq; have := congrArg Fin.val heq; simp [toFin7] at this; omega
    | inl i' =>
      rw [hval] at heq hfX
      have hi_eq : i' = i := Fin.ext (by have := congrArg Fin.val heq; simpa [toFin7] using this)
      subst hi_eq
      simp only [t, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_false, Sum.inl.injEq, exists_eq_right] at hfX
      have hYeq : A i = Y.1 := by dsimp only [A, i]; simp
      obtain ⟨z, hz⟩ := hmeet
      exact Finset.disjoint_left.mp hfX (Finset.mem_inter.mp hz).1 (hYeq ▸ (Finset.mem_inter.mp hz).2)
  · exact hXY (Subtype.ext (congrArg (Subtype.val : ↑Rest → _) (hfinj (hto7_inj heq))))


set_option maxHeartbeats 800000 in
theorem chi_le_7_of_H3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hL3_11 : (L.filter fun b => 3 ≤ b.card).card ≤ 11)
    (hW12 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12) :
    ∃ c : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  by_contra hno7
  -- Pick minimal H ⊆ L3 L with ¬ 7-colorable
  let Bad := (L3 L).powerset.filter fun (H : Finset (Finset (Fin 13))) =>
    ¬ ∃ c : ↑H → Fin 7, ∀ A B : ↑H, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
  have hL3_bad : L3 L ∈ Bad := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.Subset.refl _), hno7⟩
  obtain ⟨H, hHbad, hHmin⟩ := Finset.exists_min_image Bad Finset.card ⟨L3 L, hL3_bad⟩
  obtain ⟨hHpow, hHno7⟩ := Finset.mem_filter.mp hHbad
  have hHsub : H ⊆ L3 L := Finset.mem_powerset.mp hHpow
  have hHnonemp : ∀ X ∈ H, X.Nonempty := fun X hX =>
    Finset.card_pos.mp (by have := (Finset.mem_filter.mp (hHsub hX)).2; omega)
  -- Every B ∈ H has InterGraph H B ≥ 7
  have hdeg7 : ∀ B ∈ H, 7 ≤ (InterGraph H B).card := by
    intro B hBH; by_contra hlt; push Not at hlt
    have hlt_card : (H.erase B).card < H.card := by
      have := Finset.card_erase_add_one hBH; omega
    have hnotBad : H.erase B ∉ Bad := fun hm => by have := hHmin _ hm; omega
    have hcol_er : ∃ c : ↑(H.erase B) → Fin 7,
        ∀ A₁ A₂ : ↑(H.erase B), A₁ ≠ A₂ → (A₁.1 ∩ A₂.1).Nonempty → c A₁ ≠ c A₂ := by
      by_contra hno
      exact hnotBad (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset B H).trans hHsub), hno⟩)
    obtain ⟨c, hc⟩ := hcol_er
    let usedC : Finset (Fin 7) :=
      ((H.erase B).attach.filter fun A => (A.1 ∩ B).Nonempty).image c
    have hused_le : usedC.card ≤ (InterGraph H B).card := by
      refine Finset.card_image_le.trans (le_of_eq ?_)
      refine Finset.card_bij (fun A _ => A.1) ?_ ?_ ?_
      · intro A hA; exact Finset.mem_filter.mpr ⟨A.2, (Finset.mem_filter.mp hA).2⟩
      · intro _ _ _ _ h; exact Subtype.ext h
      · intro A hA; exact ⟨⟨A, (Finset.mem_filter.mp hA).1⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (Finset.mem_filter.mp hA).2⟩, rfl⟩
    have hlt7 : usedC.card < (Finset.univ : Finset (Fin 7)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨c0, _, hc0_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt7
    let c' : ↑H → Fin 7 := fun A =>
      if h : A.1 = B then c0 else c ⟨A.1, Finset.mem_erase.mpr ⟨h, A.2⟩⟩
    apply hHno7
    refine ⟨c', fun A₁ A₂ hne hmeet heq => ?_⟩
    dsimp only [c'] at heq
    split_ifs at heq with h1 h2 h2'
    · exact hne (Subtype.ext (h1.trans h2.symm))
    · apply hc0_not; rw [heq]
      exact Finset.mem_image.mpr ⟨⟨A₂.1, Finset.mem_erase.mpr ⟨h2, A₂.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h1 ▸ (Finset.inter_comm A₁.1 A₂.1 ▸ hmeet)⟩, rfl⟩
    · apply hc0_not; rw [← heq]
      exact Finset.mem_image.mpr ⟨⟨A₁.1, Finset.mem_erase.mpr ⟨h1, A₁.2⟩⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, h2' ▸ hmeet⟩, rfl⟩
    · exact hc ⟨A₁.1, Finset.mem_erase.mpr ⟨h1, A₁.2⟩⟩ ⟨A₂.1, Finset.mem_erase.mpr ⟨h2', A₂.2⟩⟩
        (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(H.erase B) → _) h))) hmeet heq
  have hH_ge8 : 8 ≤ H.card := by
    have hHne : H.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      exact hHno7 ⟨fun A => (Finset.notMem_empty A.1 (hemp ▸ A.2)).elim, fun A => (Finset.notMem_empty A.1 (hemp ▸ A.2)).elim⟩
    obtain ⟨B, hB⟩ := hHne
    have h7 := hdeg7 B hB
    have hle := inter_add_disj_eq H hB
    omega
  have hH_le11 : H.card ≤ 11 := (Finset.card_le_card hHsub).trans hL3_11
  -- Case split |H| ∈ {8, 9, 10, 11}!
  have hcases : H.card = 8 ∨ H.card = 9 ∨ H.card = 10 ∨ H.card = 11 := by omega
  rcases hcases with h8 | h9 | h10 | h11
  · -- |H| = 8: K_8!
    refine no_K8 L hsize hlin hcov h55 hW12 H hHsub h8 (fun A hA B hB hne => ?_)
    have hdj0 : (DisjNbrs H A).card = 0 := by have := hdeg7 A hA; have := inter_add_disj_eq H hA; omega
    by_contra hnot
    have hmem : B ∈ DisjNbrs H A := Finset.mem_filter.mpr
      ⟨Finset.mem_erase.mpr ⟨hne.symm, hB⟩, (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)).symm⟩
    have := Finset.card_pos.mpr ⟨B, hmem⟩; omega
  · -- |H| = 9: max deg in DisjNbrs ≤ 1!
    have hdisj_le1 : ∀ A ∈ H, (DisjNbrs H A).card ≤ 1 := fun A hA => by
      have := hdeg7 A hA; have := inter_add_disj_eq H hA; omega
    by_cases hex2 : ∃ A1 ∈ H, ∃ B1 ∈ H, ∃ A2 ∈ H, ∃ B2 ∈ H,
        A1 ≠ B1 ∧ A2 ≠ B2 ∧ Disjoint A1 B1 ∧ Disjoint A2 B2 ∧
        Disjoint ({A1, B1} : Finset (Finset (Fin 13))) {A2, B2}
    · obtain ⟨A1, hA1, B1, hB1, A2, hA2, B2, hB2, h1ne, h2ne, hd1, hd2, hdj12⟩ := hex2
      have hp_ne : (A1, B1) ≠ (A2, B2) := fun h => by
        have hAeq : A1 = A2 := congrArg Prod.fst h
        exact Finset.disjoint_left.mp hdj12 (Finset.mem_insert_self A1 {B1}) (hAeq ▸ Finset.mem_insert_self A2 {B2})
      refine hHno7 (color7_of_disj_pairs {(A1, B1), (A2, B2)} ?_ ?_ ?_)
      · intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ⟨hA1, hB1, h1ne, hd1⟩
        · exact ⟨hA2, hB2, h2ne, hd2⟩
      · intro p hp q hq hpq; simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
        rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
        · exact (hpq rfl).elim
        · exact hdj12
        · exact hdj12.symm
        · exact (hpq rfl).elim
      · rw [Finset.card_pair hp_ne, h9]
    · -- At most 1 disjoint pair in H: delete one endpoint (or any block) to get K_8!
      push Not at hex2
      have hex_del : ∃ A0 ∈ H, ∀ X ∈ H.erase A0, ∀ Y ∈ H.erase A0, X ≠ Y → (X ∩ Y).Nonempty := by
        by_cases hex1 : ∃ A1 ∈ H, ∃ B1 ∈ H, A1 ≠ B1 ∧ Disjoint A1 B1
        · obtain ⟨A1, hA1, B1, hB1, h1ne, hd1⟩ := hex1
          refine ⟨A1, hA1, fun X hX Y hY hXY => ?_⟩
          by_contra hnot
          have hdjXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot)
          have hXA1 : X ≠ A1 := Finset.ne_of_mem_erase hX
          have hYA1 : Y ≠ A1 := Finset.ne_of_mem_erase hY
          have hXB1 : X ≠ B1 := fun h => by
            subst h
            have h2 := Finset.card_le_card (show ({A1, Y} : Finset _) ⊆ DisjNbrs H X from by
              intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
              rcases hZ with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1ne, hA1⟩, hd1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hXY.symm, Finset.mem_of_mem_erase hY⟩, hdjXY.symm⟩)
            rw [Finset.card_pair hYA1.symm] at h2; have := hdisj_le1 X hB1; omega
          have hYB1 : Y ≠ B1 := fun h => by
            subst h
            have h2 := Finset.card_le_card (show ({A1, X} : Finset _) ⊆ DisjNbrs H Y from by
              intro Z hZ; simp only [Finset.mem_insert, Finset.mem_singleton] at hZ
              rcases hZ with rfl | rfl
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h1ne, hA1⟩, hd1⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hXY, Finset.mem_of_mem_erase hX⟩, hdjXY⟩)
            rw [Finset.card_pair hXA1.symm] at h2; have := hdisj_le1 Y hB1; omega
          have hdj : Disjoint ({A1, B1} : Finset _) {X, Y} := by
            rw [Finset.disjoint_left]; intro Z h1 h2
            simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact hXA1 rfl
            · exact hYA1 rfl
            · exact hXB1 rfl
            · exact hYB1 rfl
          exact hex2 A1 hA1 B1 hB1 X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY) h1ne hXY hd1 hdjXY hdj
        · push Not at hex1
          obtain ⟨A0, hA0⟩ := Finset.card_pos.mp (by omega : 0 < H.card)
          refine ⟨A0, hA0, fun X hX Y hY hXY => ?_⟩
          by_contra hnot
          exact hex1 X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY) hXY
            (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hnot))
      obtain ⟨A0, hA0, hclq⟩ := hex_del
      exact no_K8 L hsize hlin hcov h55 hW12 (H.erase A0) ((Finset.erase_subset A0 H).trans hHsub)
        (by rw [Finset.card_erase_of_mem hA0, h9]) hclq
  · exact no_H10_non7col L hsize hlin hcov h55 hW12 H hHsub hHno7 hHnonemp hdeg7 h10
  · exact no_H11_non7col L hsize hlin hcov h55 hL3_11 hW12 H hHsub hHno7 hdeg7 h11
end E19N13H3Shared

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2

/-- H1: `χ'(L₃) = 6` (`¬ 5-colorable`, `6-colorable`) and `|⋃ L₃| = 12`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 5,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `χ'(L₃) = 7` (`¬ 6-colorable`, `7-colorable`) and `|⋃ L₃| = 12`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    6 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (L.filter fun b => 3 ≤ b.card).card ≤ 11 →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    (¬ ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1.H3 := by
  intro h1 h2 L hsize hlin hcov _ h55 hL3_6 hL3_11 hle5 hno5 hW12
  by_cases h6col : ∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B
  · exact h1 L hsize hlin hcov h55 hL3_6 hL3_11 hle5 hW12 hno5 h6col
  · have h7col := E19N13H3Shared.chi_le_7_of_H3 L hsize hlin hcov h55 hL3_11 hW12
    exact h2 L hsize hlin hcov h55 hL3_6 hL3_11 hle5 hW12 h6col h7col

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2
