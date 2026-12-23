import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2

/-!
# Reduction `Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H4.R1.H3.R2.H2.R1`

Extracts a Fano core `PG(2, 2)` from `χ'(L₃) = 7 ∧ |W| = 12` and splits on whether
the extra blocks `L₃ \ K` are 2-colorable (`H1`) or not (`H2`).
-/

namespace E19N13H3H2Proof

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

private def InterGraph (H : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
  (H.erase B).filter fun A => (A ∩ B).Nonempty

private def DisjNbrs (H : Finset (Finset (Fin 13))) (B : Finset (Fin 13)) : Finset (Finset (Fin 13)) :=
  (H.erase B).filter fun A => Disjoint A B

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

private lemma blockCost_ge_linear {b : Finset (Fin 13)} (h3 : 3 ≤ b.card) (hle5 : b.card ≤ 5) :
    3 * b.card - 7 ≤ blockCost b := by
  dsimp [blockCost]
  have hc : b.card = 3 ∨ b.card = 4 ∨ b.card = 5 := by omega
  rcases hc with h | h | h <;> simp [h]

private lemma inter_add_disj_eq (H : Finset (Finset (Fin 13))) {B : Finset (Fin 13)} (hB : B ∈ H) :
    (InterGraph H B).card + (DisjNbrs H B).card + 1 = H.card := by
  have hd : Disjoint (InterGraph H B) (DisjNbrs H B) := by
    rw [Finset.disjoint_left]; intro A h1 h2
    obtain ⟨_, hne⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hdj⟩ := Finset.mem_filter.mp h2
    exact (Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdj)) hne
  have hu : InterGraph H B ∪ DisjNbrs H B = H.erase B := by
    ext A; simp only [InterGraph, DisjNbrs, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · intro h
      by_cases hne : (A ∩ B).Nonempty
      · exact Or.inl ⟨h, hne⟩
      · exact Or.inr ⟨h, Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)⟩
  have hc := Finset.card_union_of_disjoint hd
  rw [hu, Finset.card_erase_of_mem hB] at hc
  have hpos : 1 ≤ H.card := Finset.card_pos.mpr ⟨B, hB⟩
  omega

private lemma deg_L3_le_five_of_W12 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12) (v : Fin 13) :
    ((L3 L).filter fun b => v ∈ b).card ≤ 5 := by
  set Star := (L3 L).filter fun b => v ∈ b
  have hdj : (Star : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro b₁ h1 b₂ h2 hne
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx1 hx2
    have hxv : x ≠ v := Finset.ne_of_mem_erase hx1
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ := by
      intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
      · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx1, Finset.mem_of_mem_erase hx2⟩
    have h1L := (Finset.mem_filter.mp (Finset.mem_filter.mp h1).1).1
    have h2L := (Finset.mem_filter.mp (Finset.mem_filter.mp h2).1).1
    have hc := (Finset.card_le_card hsub).trans (hlin b₁ h1L b₂ h2L hne)
    rw [Finset.card_pair hxv.symm] at hc; omega
  have hsubW : Star.biUnion (fun b => b.erase v) ⊆ (Wset L).erase v := by
    intro x hx
    obtain ⟨b, hb, hxb⟩ := Finset.mem_biUnion.mp hx
    exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hxb,
      Finset.mem_biUnion.mpr ⟨b, (Finset.mem_filter.mp hb).1, Finset.mem_of_mem_erase hxb⟩⟩
  have hge2 : ∀ b ∈ Star, 2 ≤ (b.erase v).card := fun b hb => by
    have h3 : 3 ≤ b.card := (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).2
    rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hb).2]; omega
  have hsum : 2 * Star.card ≤ (Star.biUnion fun b => b.erase v).card := by
    rw [Finset.card_biUnion hdj]
    calc 2 * Star.card = ∑ _b ∈ Star, 2 := by simp [mul_comm]
      _ ≤ ∑ b ∈ Star, (b.erase v).card := Finset.sum_le_sum hge2
  by_cases hne : Star.Nonempty
  · obtain ⟨b0, hb0⟩ := hne
    have hv : v ∈ Wset L := Finset.mem_biUnion.mpr ⟨b0, (Finset.mem_filter.mp hb0).1, (Finset.mem_filter.mp hb0).2⟩
    have hle11 : ((Wset L).erase v).card ≤ 11 := by rw [Finset.card_erase_of_mem hv, hW12]
    have := hsum.trans (Finset.card_le_card hsubW)
    omega
  · have h0 : Star.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hne)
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

/- ### Part 1A: `K₇ ⇒ Fano Core PG(2, 2)` -/

theorem fano_core_of_K7 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hW12 : (Wset L).card = 12)
    (K : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hK7 : K.card = 7)
    (hKclq : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty) :
    ∃ (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13)),
      u ∉ Wset L ∧ Wset L = P ∪ Q ∧ Disjoint P Q ∧ P.card = 7 ∧ Q.card = 5 ∧
      (∀ c : Fin 7, B c ∈ L3 L) ∧ Function.Injective B ∧
      (∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)}) ∧
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q)) ∧
      3 * (∑ c : Fin 7, (B c ∩ Q).card) +
        ∑ b ∈ L3 L \ Finset.univ.image B, blockCost b ≤ 9 := by
  have hcostL3 : ∑ b ∈ L3 L, blockCost b ≤ 23 :=
    E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55
  have hcostK : ∑ b ∈ K, blockCost b ≤ 23 :=
    (Finset.sum_le_sum_of_subset hKsub).trans hcostL3
  have hlinK : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (hKsub ha)).1 b (Finset.mem_filter.mp (hKsub hb)).1
  let dK (v : Fin 13) : ℕ := (K.filter fun b => v ∈ b).card
  have hdK_le5 : ∀ v : Fin 13, dK v ≤ 5 := fun v =>
    (Finset.card_le_card (Finset.filter_subset_filter _ hKsub)).trans (deg_L3_le_five_of_W12 L hlin hW12 v)
  -- Step 1: dK v <= 3 for all v!
  have hdK_le3 : ∀ v : Fin 13, dK v ≤ 3 := fun v => by
    have h5 := hdK_le5 v
    by_contra hgt
    have h45 : dK v = 4 ∨ dK v = 5 := by omega
    set Star := K.filter fun b => v ∈ b
    set Rest := K \ Star
    have hStar_sub : Star ⊆ K := Finset.filter_subset _ _
    have hsum_split : ∑ b ∈ Star, blockCost b + ∑ b ∈ Rest, blockCost b = ∑ b ∈ K, blockCost b := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hStar_sub]
    rcases h45 with h4 | h5eq
    · -- dK v = 4: 3 blocks in Rest each meet all 4 in Star => |B| >= 4, cost >= 5 => cost = 23 exact!
      have hRest3 : Rest.card = 3 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK7]; change 7 - dK v = 3; omega
      have hRest_ge4 : ∀ B ∈ Rest, 4 ≤ B.card := fun B hB => by
        have hBK := (Finset.mem_sdiff.mp hB).1
        have hvB : v ∉ B := fun hm => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK, hm⟩)
        have := block_card_ge_of_hits_star hlinK hBK hvB
          (fun A hAK hvA => hKclq A hAK B hBK (fun h => hvB (h ▸ hvA)))
        change dK v ≤ B.card at this; omega
      have hStar_eq3 : ∀ S ∈ Star, S.card = 3 := fun S hS => by
        have hS3 : 3 ≤ S.card := (Finset.mem_filter.mp (hKsub (hStar_sub hS))).2
        by_contra hne3
        have hS5 : 5 ≤ blockCost S := blockCost_ge_5 (by omega)
        have hStar_rest : 6 ≤ ∑ b ∈ Star.erase S, blockCost b := by
          calc 6 = ∑ _b ∈ Star.erase S, 2 := by
                rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hS]; change 6 = (dK v - 1) * 2; omega
            _ ≤ ∑ b ∈ Star.erase S, blockCost b := Finset.sum_le_sum fun b hb =>
                blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub (Finset.mem_of_mem_erase hb)))).2
        have hR15 : 15 ≤ ∑ b ∈ Rest, blockCost b := by
          calc 15 = ∑ _b ∈ Rest, 5 := by rw [Finset.sum_const, smul_eq_mul, hRest3]
            _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum fun B hB => blockCost_ge_5 (hRest_ge4 B hB)
        rw [← Finset.add_sum_erase _ _ hS] at hsum_split; omega
      -- Pigeonhole: in each S in Star (4 of them), |S.erase v| = 2, and all 3 B in Rest meet S.erase v!
      -- So for each S in Star, there is a pair {B1, B2} subset Rest meeting in S.erase v.
      -- There are 4 S in Star and only 3 pairs in Rest => some pair meets in 2 distinct S.erase v => |B1 cap B2| >= 2!
      obtain ⟨B1, B2, B3, h12, h13, h23, hReq⟩ := Finset.card_eq_three.mp hRest3
      have hB1R : B1 ∈ Rest := hReq ▸ by simp
      have hB2R : B2 ∈ Rest := hReq ▸ by simp
      have hB3R : B3 ∈ Rest := hReq ▸ by simp
      have hpick_pair : ∀ S ∈ Star, ∃ p : Fin 3,
          (p = 0 ∧ ((B1 ∩ B2) ∩ S.erase v).Nonempty) ∨
          (p = 1 ∧ ((B1 ∩ B3) ∩ S.erase v).Nonempty) ∨
          (p = 2 ∧ ((B2 ∩ B3) ∩ S.erase v).Nonempty) := fun S hS => by
        have hS2 : (S.erase v).card = 2 := by
          rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hS).2, hStar_eq3 S hS]
        have hSK := hStar_sub hS
        have hv_not : ∀ B ∈ Rest, v ∉ B := fun B hB hm => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hB).1, hm⟩)
        have hm1 : (B1 ∩ S.erase v).Nonempty := by
          obtain ⟨z, hz⟩ := hKclq B1 (Finset.mem_sdiff.mp hB1R).1 S hSK (fun h => hv_not B1 hB1R (h ▸ (Finset.mem_filter.mp hS).2))
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => hv_not B1 hB1R (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩
        have hm2 : (B2 ∩ S.erase v).Nonempty := by
          obtain ⟨z, hz⟩ := hKclq B2 (Finset.mem_sdiff.mp hB2R).1 S hSK (fun h => hv_not B2 hB2R (h ▸ (Finset.mem_filter.mp hS).2))
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => hv_not B2 hB2R (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩
        have hm3 : (B3 ∩ S.erase v).Nonempty := by
          obtain ⟨z, hz⟩ := hKclq B3 (Finset.mem_sdiff.mp hB3R).1 S hSK (fun h => hv_not B3 hB3R (h ▸ (Finset.mem_filter.mp hS).2))
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => hv_not B3 hB3R (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩
        obtain ⟨z1, hz1⟩ := hm1; obtain ⟨z2, hz2⟩ := hm2; obtain ⟨z3, hz3⟩ := hm3
        obtain ⟨x, y, hxy, hSxy⟩ := Finset.card_eq_two.mp hS2
        have h1xy : z1 = x ∨ z1 = y := by have := (Finset.mem_inter.mp hz1).2; rw [hSxy] at this; simpa using this
        have h2xy : z2 = x ∨ z2 = y := by have := (Finset.mem_inter.mp hz2).2; rw [hSxy] at this; simpa using this
        have h3xy : z3 = x ∨ z3 = y := by have := (Finset.mem_inter.mp hz3).2; rw [hSxy] at this; simpa using this
        rcases h1xy with h1 | h1 <;> rcases h2xy with h2 | h2 <;> rcases h3xy with h3 | h3
        · exact ⟨0, Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h2.trans h1.symm) ▸ (Finset.mem_inter.mp hz2).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩⟩
        · exact ⟨0, Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h2.trans h1.symm) ▸ (Finset.mem_inter.mp hz2).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩⟩
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h3.trans h1.symm) ▸ (Finset.mem_inter.mp hz3).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩)⟩
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, z2, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).1, (h3.trans h2.symm) ▸ (Finset.mem_inter.mp hz3).1⟩, (Finset.mem_inter.mp hz2).2⟩⟩)⟩
        · exact ⟨2, Or.inr (Or.inr ⟨rfl, z2, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz2).1, (h3.trans h2.symm) ▸ (Finset.mem_inter.mp hz3).1⟩, (Finset.mem_inter.mp hz2).2⟩⟩)⟩
        · exact ⟨1, Or.inr (Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h3.trans h1.symm) ▸ (Finset.mem_inter.mp hz3).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩)⟩
        · exact ⟨0, Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h2.trans h1.symm) ▸ (Finset.mem_inter.mp hz2).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩⟩
        · exact ⟨0, Or.inl ⟨rfl, z1, Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz1).1, (h2.trans h1.symm) ▸ (Finset.mem_inter.mp hz2).1⟩, (Finset.mem_inter.mp hz1).2⟩⟩⟩
      let f : Finset (Fin 13) → Fin 3 := fun S => if h : S ∈ Star then Classical.choose (hpick_pair S h) else 0
      have hcard_lt : (Finset.univ : Finset (Fin 3)).card < Star.card := by simp; change 3 < dK v; omega
      obtain ⟨S1, hS1, S2, hS2, hS12, hfeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := f) hcard_lt (fun _ _ => Finset.mem_univ _)
      have hdisjS : Disjoint (S1.erase v) (S2.erase v) := by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzv : z ≠ v := Finset.ne_of_mem_erase hz1
        have h2 : ({v, z} : Finset (Fin 13)) ⊆ S1 ∩ S2 := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hS1).2, (Finset.mem_filter.mp hS2).2⟩
          · exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
        have hc := (Finset.card_le_card h2).trans (hlinK S1 (hStar_sub hS1) S2 (hStar_sub hS2) hS12)
        rw [Finset.card_pair hzv.symm] at hc; omega
      have hkill : ∀ (X Y : Finset (Fin 13)), X ∈ Rest → Y ∈ Rest → X ≠ Y →
          ((X ∩ Y) ∩ S1.erase v).Nonempty → ((X ∩ Y) ∩ S2.erase v).Nonempty → False := fun X Y hX hY hXY h1 h2 => by
        obtain ⟨z1, hz1⟩ := h1; obtain ⟨z2, hz2⟩ := h2
        have hz12 : z1 ≠ z2 := fun h => Finset.disjoint_left.mp hdisjS (Finset.mem_inter.mp hz1).2 (h ▸ (Finset.mem_inter.mp hz2).2)
        have hsub : ({z1, z2} : Finset (Fin 13)) ⊆ X ∩ Y := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (Finset.mem_inter.mp hz1).1
          · exact (Finset.mem_inter.mp hz2).1
        have hc := (Finset.card_le_card hsub).trans (hlinK X (Finset.mem_sdiff.mp hX).1 Y (Finset.mem_sdiff.mp hY).1 hXY)
        rw [Finset.card_pair hz12] at hc; omega
      have hspec1 := Classical.choose_spec (hpick_pair S1 hS1)
      have hspec2 := Classical.choose_spec (hpick_pair S2 hS2)
      dsimp only [f] at hfeq; rw [dif_pos hS1, dif_pos hS2] at hfeq
      rw [← hfeq] at hspec2
      rcases hspec1 with ⟨hp, h1⟩ | ⟨hp, h1⟩ | ⟨hp, h1⟩ <;> rcases hspec2 with ⟨hq, h2⟩ | ⟨hq, h2⟩ | ⟨hq, h2⟩
      · exact hkill B1 B2 hB1R hB2R h12 h1 h2
      · rw [hp] at hq; exact absurd hq (by decide)
      · rw [hp] at hq; exact absurd hq (by decide)
      · rw [hp] at hq; exact absurd hq (by decide)
      · exact hkill B1 B3 hB1R hB3R h13 h1 h2
      · rw [hp] at hq; exact absurd hq (by decide)
      · rw [hp] at hq; exact absurd hq (by decide)
      · rw [hp] at hq; exact absurd hq (by decide)
      · exact hkill B2 B3 hB2R hB3R h23 h1 h2
    · -- dK v = 5: 2 blocks in Rest each cost >= 9, 5 in Star each cost >= 2 => 28 > 23!
      have hRest2 : Rest.card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK7]; change 7 - dK v = 2; omega
      have hR18 : 18 ≤ ∑ b ∈ Rest, blockCost b := by
        calc 18 = ∑ _b ∈ Rest, 9 := by rw [Finset.sum_const, smul_eq_mul, hRest2]
          _ ≤ ∑ b ∈ Rest, blockCost b := Finset.sum_le_sum fun B hB => by
              have hBK := (Finset.mem_sdiff.mp hB).1
              have hvB : v ∉ B := fun hm => (Finset.mem_sdiff.mp hB).2 (Finset.mem_filter.mpr ⟨hBK, hm⟩)
              have := block_card_ge_of_hits_star hlinK hBK hvB
                (fun A hAK hvA => hKclq A hAK B hBK (fun h => hvB (h ▸ hvA)))
              change dK v ≤ B.card at this
              exact blockCost_ge_9 (by omega)
      have hS10 : 10 ≤ ∑ b ∈ Star, blockCost b := by
        calc 10 = ∑ _b ∈ Star, 2 := by rw [Finset.sum_const, smul_eq_mul]; change 10 = dK v * 2; omega
          _ ≤ ∑ b ∈ Star, blockCost b := Finset.sum_le_sum fun b hb =>
              blockCost_ge_2 (Finset.mem_filter.mp (hKsub (hStar_sub hb))).2
      omega
  -- Step 2: Double-count pairs in K: sum_{v in W} dK(v)*(dK(v)-1) = 42, and sum_{B in K} |B| <= 24 => n2 = 0, n3 = 7!
  have hsum_dd : ∑ v ∈ Wset L, dK v * (dK v - 1) = 42 := by
    have hpair_eq : ∀ B ∈ K, ∑ v ∈ B, (dK v - 1) = 6 := fun B hBK => by
      have hdj : (B : Set (Fin 13)).PairwiseDisjoint (fun v => (K.erase B).filter fun A => v ∈ A) := by
        intro v₁ h1 v₂ h2 hne
        rw [Finset.mem_coe] at h1 h2
        rw [Function.onFun, Finset.disjoint_left]; intro A hA1 hA2
        have hAK := Finset.mem_of_mem_erase (Finset.mem_filter.mp hA1).1
        have hAB := Finset.ne_of_mem_erase (Finset.mem_filter.mp hA1).1
        have h2s : ({v₁, v₂} : Finset (Fin 13)) ⊆ A ∩ B := by
          intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA1).2, h1⟩
          · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA2).2, h2⟩
        have hc := (Finset.card_le_card h2s).trans (hlinK A hAK B hBK hAB)
        rw [Finset.card_pair hne] at hc; omega
      have hu : B.biUnion (fun v => (K.erase B).filter fun A => v ∈ A) = K.erase B := by
        ext A; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hA, _⟩; exact hA
        · intro hA
          obtain ⟨z, hz⟩ := hKclq A (Finset.mem_of_mem_erase hA) B hBK (Finset.ne_of_mem_erase hA)
          exact ⟨z, (Finset.mem_inter.mp hz).2, hA, (Finset.mem_inter.mp hz).1⟩
      have hc := Finset.card_biUnion hdj
      rw [hu, Finset.card_erase_of_mem hBK, hK7] at hc
      rw [show (6 : ℕ) = 7 - 1 from rfl, hc]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hfeq : (K.erase B).filter (fun A => v ∈ A) = (K.filter fun A => v ∈ A).erase B := by
        ext A; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hBK, hv⟩)]
    calc ∑ v ∈ Wset L, dK v * (dK v - 1)
        = ∑ v ∈ Wset L, ∑ B ∈ K, (if v ∈ B then dK v - 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ B ∈ K, ∑ v ∈ Wset L, (if v ∈ B then dK v - 1 else 0) := Finset.sum_comm
      _ = ∑ B ∈ K, ∑ v ∈ B, (dK v - 1) := Finset.sum_congr rfl fun B hB => by
            rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hvB => ⟨Finset.mem_biUnion.mpr ⟨B, hKsub hB, hvB⟩, hvB⟩⟩
      _ = ∑ _B ∈ K, 6 := Finset.sum_congr rfl hpair_eq
      _ = 42 := by rw [Finset.sum_const, smul_eq_mul, hK7]
  have hsum_dK : ∑ v ∈ Wset L, dK v = ∑ B ∈ K, B.card := by
    calc ∑ v ∈ Wset L, dK v
        = ∑ v ∈ Wset L, ∑ B ∈ K, (if v ∈ B then 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
      _ = ∑ B ∈ K, ∑ v ∈ Wset L, (if v ∈ B then 1 else 0) := Finset.sum_comm
      _ = ∑ B ∈ K, B.card := Finset.sum_congr rfl fun B hB => by
            rw [← Finset.card_filter]; congr 1; ext v; simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hvB => ⟨Finset.mem_biUnion.mpr ⟨B, hKsub hB, hvB⟩, hvB⟩⟩
  have hsum_B_le24 : ∑ B ∈ K, B.card ≤ 24 := by
    have hlin_sum : ∑ B ∈ K, (3 * B.card - 7) ≤ 23 :=
      (Finset.sum_le_sum fun B hB => blockCost_ge_linear (Finset.mem_filter.mp (hKsub hB)).2
        (hle5 B (Finset.mem_filter.mp (hKsub hB)).1)).trans hcostK
    have h7 : ∀ B ∈ K, 7 ≤ 3 * B.card := fun B hB => by
      have := (Finset.mem_filter.mp (hKsub hB)).2; omega
    have heq : ∑ B ∈ K, (3 * B.card - 7) + 49 = 3 * ∑ B ∈ K, B.card := by
      calc ∑ B ∈ K, (3 * B.card - 7) + 49
          = ∑ B ∈ K, (3 * B.card - 7) + ∑ _B ∈ K, 7 := by rw [Finset.sum_const, smul_eq_mul, hK7]
        _ = ∑ B ∈ K, ((3 * B.card - 7) + 7) := (Finset.sum_add_distrib).symm
        _ = ∑ B ∈ K, (3 * B.card) := Finset.sum_congr rfl fun B hB => Nat.sub_add_cancel (h7 B hB)
        _ = 3 * ∑ B ∈ K, B.card := (Finset.mul_sum ..).symm
    omega
  set P := (Wset L).filter fun v => dK v = 3
  set P2 := (Wset L).filter fun v => dK v = 2
  set P1 := (Wset L).filter fun v => dK v = 1
  have hdd_eq : 6 * P.card + 2 * P2.card = 42 := by
    have h1 : ∀ v ∈ Wset L, dK v * (dK v - 1) = (if dK v = 3 then 6 else 0) + (if dK v = 2 then 2 else 0) := fun v _ => by
      have := hdK_le3 v; interval_cases (dK v) <;> rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib] at hsum_dd
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul] at hsum_dd
    change P.card * 6 + P2.card * 2 = 42 at hsum_dd; omega
  have hd_eq : 3 * P.card + 2 * P2.card + P1.card = ∑ B ∈ K, B.card := by
    rw [← hsum_dK]
    have h1 : ∀ v ∈ Wset L, dK v = (if dK v = 3 then 3 else 0) + (if dK v = 2 then 2 else 0) + (if dK v = 1 then 1 else 0) := fun v _ => by
      have := hdK_le3 v; interval_cases (dK v) <;> rfl
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
    change 3 * P.card + 2 * P2.card + P1.card = P.card * 3 + P2.card * 2 + P1.card * 1; omega
  have hP2_zero : P2.card = 0 := by
    by_contra hne
    have hP2_3 : P2.card = 3 ∧ P.card = 6 ∧ P1.card = 0 ∧ ∑ B ∈ K, B.card = 24 := by omega
    -- Then cost(K) >= 3*24 - 49 = 23 => L3 \ K is empty => L3 = K!
    have hcostK23 : 23 ≤ ∑ B ∈ K, blockCost B := by
      have h7 : ∀ B ∈ K, 7 ≤ 3 * B.card := fun B hB => by have := (Finset.mem_filter.mp (hKsub hB)).2; omega
      have h1 : 3 * ∑ B ∈ K, B.card = ∑ B ∈ K, (3 * B.card - 7) + 49 := by
        calc 3 * ∑ B ∈ K, B.card = ∑ B ∈ K, (3 * B.card) := Finset.mul_sum ..
          _ = ∑ B ∈ K, ((3 * B.card - 7) + 7) := Finset.sum_congr rfl fun B hB => (Nat.sub_add_cancel (h7 B hB)).symm
          _ = ∑ B ∈ K, (3 * B.card - 7) + ∑ _B ∈ K, 7 := Finset.sum_add_distrib
          _ = ∑ B ∈ K, (3 * B.card - 7) + 49 := by rw [Finset.sum_const, smul_eq_mul, hK7]
      have h2 : ∑ B ∈ K, (3 * B.card - 7) ≤ ∑ B ∈ K, blockCost B :=
        Finset.sum_le_sum fun B hB => blockCost_ge_linear (Finset.mem_filter.mp (hKsub hB)).2 (hle5 B (Finset.mem_filter.mp (hKsub hB)).1)
      omega
    have hKeqL3 : K = L3 L := by
      by_contra hneK
      have hss : (L3 L \ K).Nonempty := Finset.sdiff_nonempty.mpr (fun h => hneK (Finset.Subset.antisymm hKsub h))
      obtain ⟨B0, hB0⟩ := hss
      have hB0c : 2 ≤ blockCost B0 := blockCost_ge_2 (Finset.mem_filter.mp (Finset.mem_sdiff.mp hB0).1).2
      have hsp : ∑ B ∈ K, blockCost B + ∑ B ∈ L3 L \ K, blockCost B = ∑ B ∈ L3 L, blockCost B := by
        rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hKsub]
      have hle : blockCost B0 ≤ ∑ B ∈ L3 L \ K, blockCost B :=
        Finset.single_le_sum (fun _ _ => Nat.zero_le _) hB0
      omega
    -- Then every v in Wset L has dK v >= 1, so Wset L = P u P2 u P1 => |Wset L| <= 6 + 3 + 0 = 9 < 12!
    have hWsub : Wset L ⊆ P ∪ P2 ∪ P1 := fun v hv => by
      obtain ⟨B, hBL, hvB⟩ := Finset.mem_biUnion.mp hv
      have hBK : B ∈ K := hKeqL3 ▸ hBL
      have hpos : 1 ≤ dK v := Finset.card_pos.mpr ⟨B, Finset.mem_filter.mpr ⟨hBK, hvB⟩⟩
      have hle := hdK_le3 v
      have : dK v = 3 ∨ dK v = 2 ∨ dK v = 1 := by omega
      rcases this with h | h | h
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hv, h⟩))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, h⟩)
    have h12le := (Finset.card_le_card hWsub).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    omega
  have hP7 : P.card = 7 := by omega
  set Q := Wset L \ P
  have hQ5 : Q.card = 5 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hW12, hP7]
  -- Pick u not in Wset L!
  have hex_u : ∃ u : Fin 13, u ∉ Wset L := by
    have hne : (Finset.univ \ Wset L).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin, hW12]; omega
    obtain ⟨u, hu⟩ := hne; exact ⟨u, (Finset.mem_sdiff.mp hu).2⟩
  obtain ⟨u, hu_notW⟩ := hex_u
  -- Every v in Q has dK v <= 1 (since n2 = 0 and dK v <= 3 and v not in P)!
  have hdQ_le1 : ∀ q ∈ Q, dK q ≤ 1 := fun q hq => by
    have hqW := (Finset.mem_sdiff.mp hq).1
    have hqP : dK q ≠ 3 := fun h => (Finset.mem_sdiff.mp hq).2 (Finset.mem_filter.mpr ⟨hqW, h⟩)
    have hq2 : dK q ≠ 2 := fun h => by
      have : 0 < P2.card := Finset.card_pos.mpr ⟨q, Finset.mem_filter.mpr ⟨hqW, h⟩⟩
      omega
    have := hdK_le3 q; omega
  -- Every pair of distinct blocks A, B in K meets in P, and every B in K has |B cap P| = 3!
  have hinter_in_P : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → ∃ p ∈ P, p ∈ A ∧ p ∈ B := fun A hA B hB hne => by
    obtain ⟨z, hz⟩ := hKclq A hA B hB hne
    have hzA := (Finset.mem_inter.mp hz).1; have hzB := (Finset.mem_inter.mp hz).2
    have hzW : z ∈ Wset L := Finset.mem_biUnion.mpr ⟨A, hKsub hA, hzA⟩
    have hge2 : 2 ≤ dK z := by
      have hsub : ({A, B} : Finset _) ⊆ K.filter fun X => z ∈ X := by
        intro X hX; simp only [Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨by assumption, by assumption⟩
      have := Finset.card_le_card hsub; rw [Finset.card_pair hne] at this; exact this
    have hzP : z ∈ P := by
      by_contra hnotP
      have := hdQ_le1 z (Finset.mem_sdiff.mpr ⟨hzW, hnotP⟩); omega
    exact ⟨z, hzP, hzA, hzB⟩
  have hBP3 : ∀ A ∈ K, (A ∩ P).card = 3 := fun A hA => by
    have hdj : ((A ∩ P : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint (fun p => (K.erase A).filter fun B => p ∈ B) := by
      intro p₁ h1 p₂ h2 hne
      rw [Finset.mem_coe] at h1 h2
      rw [Function.onFun, Finset.disjoint_left]; intro B hB1 hB2
      have hBK := Finset.mem_of_mem_erase (Finset.mem_filter.mp hB1).1
      have hBA := Finset.ne_of_mem_erase (Finset.mem_filter.mp hB1).1
      have h2s : ({p₁, p₂} : Finset (Fin 13)) ⊆ B ∩ A := by
        intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB1).2, (Finset.mem_inter.mp h1).1⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hB2).2, (Finset.mem_inter.mp h2).1⟩
      have hc := (Finset.card_le_card h2s).trans (hlinK B hBK A hA hBA)
      rw [Finset.card_pair hne] at hc; omega
    have hu : (A ∩ P).biUnion (fun p => (K.erase A).filter fun B => p ∈ B) = K.erase A := by
      ext B; simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · rintro ⟨_, _, hB, _⟩; exact hB
      · intro hB
        obtain ⟨p, hpP, hpB, hpA⟩ := hinter_in_P B (Finset.mem_of_mem_erase hB) A hA (Finset.ne_of_mem_erase hB)
        exact ⟨p, Finset.mem_inter.mpr ⟨hpA, hpP⟩, hB, hpB⟩
    have hc := Finset.card_biUnion hdj
    rw [hu, Finset.card_erase_of_mem hA, hK7] at hc
    have h2 : ∀ p ∈ A ∩ P, ((K.erase A).filter fun B => p ∈ B).card = 2 := fun p hp => by
      have hfeq : (K.erase A).filter (fun B => p ∈ B) = (K.filter fun B => p ∈ B).erase A := by
        ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hA, (Finset.mem_inter.mp hp).1⟩)]
      have : dK p = 3 := (Finset.mem_filter.mp (Finset.mem_inter.mp hp).2).2; change dK p - 1 = 2; omega
    rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul] at hc; omega
  -- Explicit Fano coordination on P (|P|=7) and K (|K|=7)!
  -- First prove: every pair of distinct points in P lies in a UNIQUE block of K!
  have hpair_uniq_K : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∃! A ∈ K, x ∈ A ∧ y ∈ A := fun x hx y hy hxy => by
    -- The 3 blocks through x cover 1 + 3*2 = 7 points of P, i.e., ALL of P!
    set Sx := K.filter fun A => x ∈ A
    have hSx3 : Sx.card = 3 := (Finset.mem_filter.mp hx).2
    have hdj : (Sx : Set (Finset (Fin 13))).PairwiseDisjoint (fun A => (A ∩ P).erase x) := by
      intro A₁ h1 A₂ h2 hne
      rw [Function.onFun, Finset.disjoint_left]; intro z hz1 hz2
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz1
      have hsub : ({x, z} : Finset (Fin 13)) ⊆ A₁ ∩ A₂ := by
        intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
        · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_of_mem_erase hz1)).1,
            (Finset.mem_inter.mp (Finset.mem_of_mem_erase hz2)).1⟩
      have hc := (Finset.card_le_card hsub).trans (hlinK A₁ (Finset.mem_filter.mp h1).1 A₂ (Finset.mem_filter.mp h2).1 hne)
      rw [Finset.card_pair hzx.symm] at hc; omega
    have hsubP : Sx.biUnion (fun A => (A ∩ P).erase x) ⊆ P.erase x := by
      intro z hz; obtain ⟨A, _, hzA⟩ := Finset.mem_biUnion.mp hz
      exact Finset.mem_erase.mpr ⟨Finset.ne_of_mem_erase hzA, (Finset.mem_inter.mp (Finset.mem_of_mem_erase hzA)).2⟩
    have hcard6 : (Sx.biUnion (fun A => (A ∩ P).erase x)).card = 6 := by
      rw [Finset.card_biUnion hdj]
      have h2 : ∀ A ∈ Sx, ((A ∩ P).erase x).card = 2 := fun A hA => by
        rw [Finset.card_erase_of_mem (Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hA).2, hx⟩),
          hBP3 A (Finset.mem_filter.mp hA).1]
      rw [Finset.sum_congr rfl h2, Finset.sum_const, smul_eq_mul, hSx3]
    have heqP : Sx.biUnion (fun A => (A ∩ P).erase x) = P.erase x :=
      Finset.eq_of_subset_of_card_le hsubP (by rw [Finset.card_erase_of_mem hx, hP7, hcard6])
    have hy_mem : y ∈ Sx.biUnion (fun A => (A ∩ P).erase x) := heqP ▸ Finset.mem_erase.mpr ⟨hxy.symm, hy⟩
    obtain ⟨A, hASx, hyA⟩ := Finset.mem_biUnion.mp hy_mem
    refine ⟨A, ⟨(Finset.mem_filter.mp hASx).1, (Finset.mem_filter.mp hASx).2,
      (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyA)).1⟩, ?_⟩
    rintro B ⟨hBK, hxB, hyB⟩
    by_contra hBA
    have hsub : ({x, y} : Finset (Fin 13)) ⊆ B ∩ A := by
      intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨hxB, (Finset.mem_filter.mp hASx).2⟩
      · exact Finset.mem_inter.mpr ⟨hyB, (Finset.mem_inter.mp (Finset.mem_of_mem_erase hyA)).1⟩
    have hc := (Finset.card_le_card hsub).trans (hlinK B hBK A (Finset.mem_filter.mp hASx).1 hBA)
    rw [Finset.card_pair hxy] at hc; omega
  -- Construct the 7 points p0..p6 and 7 lines B0..B6!
  obtain ⟨B0, hB0K⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
  obtain ⟨p0, p1, p3, h01, h03, h13, hB0P⟩ := Finset.card_eq_three.mp (hBP3 B0 hB0K)
  have hp0P : p0 ∈ P := (Finset.mem_inter.mp (hB0P ▸ by simp : p0 ∈ B0 ∩ P)).2
  have hp1P : p1 ∈ P := (Finset.mem_inter.mp (hB0P ▸ by simp : p1 ∈ B0 ∩ P)).2
  have hp3P : p3 ∈ P := (Finset.mem_inter.mp (hB0P ▸ by simp : p3 ∈ B0 ∩ P)).2
  have hp0B0 : p0 ∈ B0 := (Finset.mem_inter.mp (hB0P ▸ by simp : p0 ∈ B0 ∩ P)).1
  have hp1B0 : p1 ∈ B0 := (Finset.mem_inter.mp (hB0P ▸ by simp : p1 ∈ B0 ∩ P)).1
  have hp3B0 : p3 ∈ B0 := (Finset.mem_inter.mp (hB0P ▸ by simp : p3 ∈ B0 ∩ P)).1
  -- Pick B1 in K \ {B0} through p1, and B4 in K \ {B0} through p0
  have hexB1 : ∃ B1 ∈ K, B1 ≠ B0 ∧ p1 ∈ B1 := by
    have h2 : ((K.filter fun A => p1 ∈ A).erase B0).card = 2 := by
      have h3 : (K.filter fun A => p1 ∈ A).card = 3 := (Finset.mem_filter.mp hp1P).2
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB0K, hp1B0⟩), h3]
    obtain ⟨B1, hB1⟩ := Finset.card_pos.mp (by omega : 0 < ((K.filter fun A => p1 ∈ A).erase B0).card)
    exact ⟨B1, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB1)).1, Finset.ne_of_mem_erase hB1,
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB1)).2⟩
  obtain ⟨B1, hB1K, hB10, hp1B1⟩ := hexB1
  have hexB4 : ∃ B4 ∈ K, B4 ≠ B0 ∧ p0 ∈ B4 := by
    have h2 : ((K.filter fun A => p0 ∈ A).erase B0).card = 2 := by
      have h3 : (K.filter fun A => p0 ∈ A).card = 3 := (Finset.mem_filter.mp hp0P).2
      rw [Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hB0K, hp0B0⟩), h3]
    obtain ⟨B4, hB4⟩ := Finset.card_pos.mp (by omega : 0 < ((K.filter fun A => p0 ∈ A).erase B0).card)
    exact ⟨B4, (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB4)).1, Finset.ne_of_mem_erase hB4,
      (Finset.mem_filter.mp (Finset.mem_of_mem_erase hB4)).2⟩
  obtain ⟨B4, hB4K, hB40, hp0B4⟩ := hexB4
  -- Note B1 != B4 because otherwise {p0, p1} subset B0 cap B1!
  have hB14 : B1 ≠ B4 := fun h => by
    subst h
    have h2 : ({p0, p1} : Finset _) ⊆ B1 ∩ B0 := by
      intro w hw; rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp0B4, hp0B0⟩; exact ⟨hp1B1, hp1B0⟩
    have hc := (Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10)
    rw [Finset.card_pair h01] at hc; omega
  -- Let p4 = B1 cap B4 (in P)
  obtain ⟨p4, hp4P, hp4B1, hp4B4⟩ := hinter_in_P B1 hB1K B4 hB4K hB14
  have hp4_notB0 : p4 ∉ B0 := fun hm => by
    have h1 : p4 ∈ B0 ∩ P := Finset.mem_inter.mpr ⟨hm, hp4P⟩
    rw [hB0P] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1
    rcases h1 with h | h | h
    · rw [h] at hp4B1; have h2 : ({p0, p1} : Finset _) ⊆ B1 ∩ B0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp4B1, hp0B0⟩; exact ⟨hp1B1, hp1B0⟩
      have hc := (Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10); rw [Finset.card_pair h01] at hc; omega
    · rw [h] at hp4B4; have h2 : ({p0, p1} : Finset _) ⊆ B4 ∩ B0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp0B4, hp0B0⟩; exact ⟨hp4B4, hp1B0⟩
      have hc := (Finset.card_le_card h2).trans (hlinK B4 hB4K B0 hB0K hB40); rw [Finset.card_pair h01] at hc; omega
    · rw [h] at hp4B1; have h2 : ({p1, p3} : Finset _) ⊆ B1 ∩ B0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp1B1, hp1B0⟩; exact ⟨hp4B1, hp3B0⟩
      have hc := (Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10); rw [Finset.card_pair h13] at hc; omega
  have h40 : p4 ≠ p0 := fun h => hp4_notB0 (h ▸ hp0B0)
  have h41 : p4 ≠ p1 := fun h => hp4_notB0 (h ▸ hp1B0)
  have h43 : p4 ≠ p3 := fun h => hp4_notB0 (h ▸ hp3B0)
  -- Let p2 be the 3rd point of B1 cap P!
  have hB1_rem : ((B1 ∩ P) \ {p1, p4}).card = 1 := by
    have hsub : ({p1, p4} : Finset _) ⊆ B1 ∩ P := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp1B1, hp1P⟩; exact ⟨hp4B1, hp4P⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hBP3 B1 hB1K, Finset.card_pair h41.symm]
  obtain ⟨p2, hp2_eq⟩ := Finset.card_eq_one.mp hB1_rem
  have hp2_mem : p2 ∈ (B1 ∩ P) \ {p1, p4} := hp2_eq ▸ Finset.mem_singleton_self p2
  have hp2B1 : p2 ∈ B1 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp2_mem).1).1
  have hp2P : p2 ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp2_mem).1).2
  have h21 : p2 ≠ p1 := fun h => (Finset.mem_sdiff.mp hp2_mem).2 (by simp [h])
  have h24 : p2 ≠ p4 := fun h => (Finset.mem_sdiff.mp hp2_mem).2 (by simp [h])
  have hp2_notB0 : p2 ∉ B0 := fun hm => by
    have h2 : ({p1, p2} : Finset _) ⊆ B1 ∩ B0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp1B1, hp1B0⟩; exact ⟨hp2B1, hm⟩
    have hc := (Finset.card_le_card h2).trans (hlinK B1 hB1K B0 hB0K hB10); rw [Finset.card_pair h21.symm] at hc; omega
  have h20 : p2 ≠ p0 := fun h => hp2_notB0 (h ▸ hp0B0)
  have h23 : p2 ≠ p3 := fun h => hp2_notB0 (h ▸ hp3B0)
  have hB1P : B1 ∩ P = {p1, p2, p4} := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hBP3 B1 hB1K, Finset.card_insert_of_notMem (by simp [h21.symm, h41.symm]), Finset.card_pair h24])
    by_cases h14 : w ∈ ({p1, p4} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h14 ⊢; rcases h14 with rfl | rfl <;> simp
    · have : w ∈ (B1 ∩ P) \ {p1, p4} := Finset.mem_sdiff.mpr ⟨hw, h14⟩
      rw [hp2_eq, Finset.mem_singleton] at this; subst this; simp
  -- Let p5 be the 3rd point of B4 cap P!
  have hB4_rem : ((B4 ∩ P) \ {p0, p4}).card = 1 := by
    have hsub : ({p0, p4} : Finset _) ⊆ B4 ∩ P := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp0B4, hp0P⟩; exact ⟨hp4B4, hp4P⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hBP3 B4 hB4K, Finset.card_pair h40.symm]
  obtain ⟨p5, hp5_eq⟩ := Finset.card_eq_one.mp hB4_rem
  have hp5_mem : p5 ∈ (B4 ∩ P) \ {p0, p4} := hp5_eq ▸ Finset.mem_singleton_self p5
  have hp5B4 : p5 ∈ B4 := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp5_mem).1).1
  have hp5P : p5 ∈ P := (Finset.mem_inter.mp (Finset.mem_sdiff.mp hp5_mem).1).2
  have h50 : p5 ≠ p0 := fun h => (Finset.mem_sdiff.mp hp5_mem).2 (by simp [h])
  have h54 : p5 ≠ p4 := fun h => (Finset.mem_sdiff.mp hp5_mem).2 (by simp [h])
  have hp5_notB0 : p5 ∉ B0 := fun hm => by
    have h2 : ({p0, p5} : Finset _) ⊆ B4 ∩ B0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp0B4, hp0B0⟩; exact ⟨hp5B4, hm⟩
    have hc := (Finset.card_le_card h2).trans (hlinK B4 hB4K B0 hB0K hB40); rw [Finset.card_pair h50.symm] at hc; omega
  have hp5_notB1 : p5 ∉ B1 := fun hm => by
    have h2 : ({p4, p5} : Finset _) ⊆ B4 ∩ B1 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp4B4, hp4B1⟩; exact ⟨hp5B4, hm⟩
    have hc := (Finset.card_le_card h2).trans (hlinK B4 hB4K B1 hB1K hB14.symm); rw [Finset.card_pair h54.symm] at hc; omega
  have h51 : p5 ≠ p1 := fun h => hp5_notB0 (h ▸ hp1B0)
  have h53 : p5 ≠ p3 := fun h => hp5_notB0 (h ▸ hp3B0)
  have h52 : p5 ≠ p2 := fun h => hp5_notB1 (h ▸ hp2B1)
  have hB4P : B4 ∩ P = {p4, p5, p0} := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) (by rw [hBP3 B4 hB4K, Finset.card_insert_of_notMem (by simp [h54.symm, h40]), Finset.card_pair h50])
    by_cases h04 : w ∈ ({p0, p4} : Finset _)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h04 ⊢; rcases h04 with rfl | rfl <;> simp
    · have : w ∈ (B4 ∩ P) \ {p0, p4} := Finset.mem_sdiff.mpr ⟨hw, h04⟩
      rw [hp5_eq, Finset.mem_singleton] at this; subst this; simp
  -- Let p6 be the unique remaining point of P \ {p0, p1, p2, p3, p4, p5}!
  set S6 : Finset (Fin 13) := {p0, p1, p2, p3, p4, p5}
  have hS6sub : S6 ⊆ P := fun w hw => by
    simp only [S6, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  have hS6card : S6.card = 6 := by
    dsimp only [S6]
    rw [Finset.card_insert_of_notMem (by simp [h01, h20.symm, h03, h40.symm, h50.symm]),
        Finset.card_insert_of_notMem (by simp [h21.symm, h13, h41.symm, h51.symm]),
        Finset.card_insert_of_notMem (by simp [h23, h24, h52.symm]),
        Finset.card_insert_of_notMem (by simp [h43.symm, h53.symm]),
        Finset.card_pair h54.symm]
  have hPrem : (P \ S6).card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hS6sub, hP7, hS6card]
  obtain ⟨p6, hp6_eq⟩ := Finset.card_eq_one.mp hPrem
  have hp6_mem : p6 ∈ P \ S6 := hp6_eq ▸ Finset.mem_singleton_self p6
  have hp6P : p6 ∈ P := (Finset.mem_sdiff.mp hp6_mem).1
  have hp6_notS6 : p6 ∉ S6 := (Finset.mem_sdiff.mp hp6_mem).2
  have h60 : p6 ≠ p0 := fun h => hp6_notS6 (by simp [S6, h])
  have h61 : p6 ≠ p1 := fun h => hp6_notS6 (by simp [S6, h])
  have h62 : p6 ≠ p2 := fun h => hp6_notS6 (by simp [S6, h])
  have h63 : p6 ≠ p3 := fun h => hp6_notS6 (by simp [S6, h])
  have h64 : p6 ≠ p4 := fun h => hp6_notS6 (by simp [S6, h])
  have h65 : p6 ≠ p5 := fun h => hp6_notS6 (by simp [S6, h])
  have hPeq : P = {p0, p1, p2, p3, p4, p5, p6} := by
    ext w; constructor
    · intro hw
      by_cases h6 : w ∈ S6
      · simp only [S6, Finset.mem_insert, Finset.mem_singleton] at h6 ⊢; rcases h6 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
      · have : w ∈ P \ S6 := Finset.mem_sdiff.mpr ⟨hw, h6⟩
        rw [hp6_eq, Finset.mem_singleton] at this; subst this; simp
    · intro hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  -- Now get the 4 remaining lines B2, B3, B5, B6 via hpair_uniq_K!
  obtain ⟨B2, ⟨hB2K, hp2B2, hp3B2⟩, hB2u⟩ := hpair_uniq_K p2 hp2P p3 hp3P h23
  obtain ⟨B3, ⟨hB3K, hp3B3, hp4B3⟩, hB3u⟩ := hpair_uniq_K p3 hp3P p4 hp4P h43.symm
  obtain ⟨B5, ⟨hB5K, hp5B5, hp6B5⟩, hB5u⟩ := hpair_uniq_K p5 hp5P p6 hp6P h65.symm
  obtain ⟨B6, ⟨hB6K, hp6B6, hp0B6⟩, hB6u⟩ := hpair_uniq_K p6 hp6P p0 hp0P h60
  -- Helper: if A in K contains x, y in P (x != y), and another block C != A in K already contains {x, z} or {y, z}, then z not in A!
  have hnot_mem_of_pair : ∀ (A C : Finset (Fin 13)) (x y z : Fin 13),
      A ∈ K → C ∈ K → x ∈ A → y ∈ A → x ∈ C → z ∈ C → x ≠ z → y ∉ C → z ∉ A := fun A C x y z hA hC hxA hyA hxC hzC hxz hyC hzA => by
    have hAC : A ≠ C := fun h => hyC (h ▸ hyA)
    have h2 : ({x, z} : Finset _) ⊆ A ∩ C := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxA, hxC⟩; exact ⟨hzA, hzC⟩
    have hc := (Finset.card_le_card h2).trans (hlinK A hA C hC hAC); rw [Finset.card_pair hxz] at hc; omega
  -- Helper: identify the 3rd point of any line B in K containing {a, b} once 4 other points of P are ruled out!
  have hthird : ∀ (A : Finset (Fin 13)) (a b c : Fin 13), A ∈ K → a ∈ A → b ∈ A → a ∈ P → b ∈ P → c ∈ P →
      a ≠ b → a ≠ c → b ≠ c → (∀ w ∈ P, w ≠ a → w ≠ b → w ≠ c → w ∉ A) → A ∩ P = {a, b, c} :=
    fun A a b c hAK haA hbA haP hbP hcP hab hac hbc hout => by
      have hcA : c ∈ A := by
        by_contra hnc
        have hsub : A ∩ P ⊆ {a, b} := fun w hw => by
          obtain ⟨hwA, hwP⟩ := Finset.mem_inter.mp hw
          by_contra hnab; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnab
          by_cases hwc : w = c
          · exact hnc (hwc ▸ hwA)
          · exact hout w hwP hnab.1 hnab.2 hwc hwA
        have hc := Finset.card_le_card hsub; rw [hBP3 A hAK, Finset.card_pair hab] at hc; omega
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_)
        (by rw [hBP3 A hAK, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])
      obtain ⟨hwA, hwP⟩ := Finset.mem_inter.mp hw
      by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      exact hout w hwP hnot.1 hnot.2.1 hnot.2.2 hwA
  -- Check B2 cap P = {p2, p3, p5}:
  have hB2P : B2 ∩ P = {p2, p3, p5} := by
    refine hthird B2 p2 p3 p5 hB2K hp2B2 hp3B2 hp2P hp3P hp5P h23 h52.symm h53.symm fun w hw h2 h3 h5 => ?_
    rw [hPeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw | hw | hw <;> subst w
    · exact hnot_mem_of_pair B2 B0 p3 p2 p0 hB2K hB0K hp3B2 hp2B2 hp3B0 hp0B0 h03.symm hp2_notB0
    · exact hnot_mem_of_pair B2 B0 p3 p2 p1 hB2K hB0K hp3B2 hp2B2 hp3B0 hp1B0 h13.symm hp2_notB0
    · exact (h2 rfl).elim
    · exact (h3 rfl).elim
    · exact hnot_mem_of_pair B2 B1 p2 p3 p4 hB2K hB1K hp2B2 hp3B2 hp2B1 hp4B1 h24 (fun h => by
        have h2' : ({p1, p3} : Finset _) ⊆ B1 ∩ B0 := fun z hz => by rw [Finset.mem_inter]; simp at hz; rcases hz with rfl | rfl; exact ⟨hp1B1, hp1B0⟩; exact ⟨h, hp3B0⟩
        have hc := (Finset.card_le_card h2').trans (hlinK B1 hB1K B0 hB0K hB10); rw [Finset.card_pair h13] at hc; omega)
    · exact (h5 rfl).elim
    · -- Rule out p6 in B2: if p6 in B2, then B2 must meet B4 in P, so B2 cap B4 = {p0,p4,p5} cap {p2,p3,p6} = empty! Contradiction!
      intro hp6B2
      have hB24 : B2 ≠ B4 := fun h => by
        have : p3 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h ▸ hp3B2, hp3P⟩
        rw [hB4P] at this; simp [h43.symm, h53.symm, h03.symm] at this
      obtain ⟨z, hzP, hzB2, hzB4⟩ := hinter_in_P B2 hB2K B4 hB4K hB24
      have hB2_eq : B2 ∩ P = {p2, p3, p6} := Finset.eq_of_subset_of_card_le (by
        intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by assumption, by assumption⟩)
        (by rw [hBP3 B2 hB2K, Finset.card_insert_of_notMem (by simp [h23, h62.symm]), Finset.card_pair h63.symm]) |>.symm
      have hz2 : z ∈ B2 ∩ P := Finset.mem_inter.mpr ⟨hzB2, hzP⟩
      have hz4 : z ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨hzB4, hzP⟩
      rw [hB2_eq] at hz2; rw [hB4P] at hz4
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz2 hz4
      rcases hz2 with rfl | rfl | rfl <;> rcases hz4 with h | h | h
      · exact h24 h
      · exact h52.symm h
      · exact h20 h
      · exact h43.symm h
      · exact h53.symm h
      · exact h03.symm h
      · exact h64 h
      · exact h65 h
      · exact h60 h
  -- Check B3 cap P = {p3, p4, p6}:
  have hB3P : B3 ∩ P = {p3, p4, p6} := by
    refine hthird B3 p3 p4 p6 hB3K hp3B3 hp4B3 hp3P hp4P hp6P h43.symm h63.symm h64.symm fun w hw h3 h4 h6 => ?_
    rw [hPeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw | hw | hw <;> subst w
    · exact hnot_mem_of_pair B3 B0 p3 p4 p0 hB3K hB0K hp3B3 hp4B3 hp3B0 hp0B0 h03.symm hp4_notB0
    · exact hnot_mem_of_pair B3 B0 p3 p4 p1 hB3K hB0K hp3B3 hp4B3 hp3B0 hp1B0 h13.symm hp4_notB0
    · exact hnot_mem_of_pair B3 B1 p4 p3 p2 hB3K hB1K hp4B3 hp3B3 hp4B1 hp2B1 h24.symm (fun h => by
        have : p3 ∈ B1 ∩ P := Finset.mem_inter.mpr ⟨h, hp3P⟩; rw [hB1P] at this; simp [h13.symm, h23.symm, h43.symm] at this)
    · exact (h3 rfl).elim
    · exact (h4 rfl).elim
    · exact hnot_mem_of_pair B3 B4 p4 p3 p5 hB3K hB4K hp4B3 hp3B3 hp4B4 hp5B4 h54.symm (fun h => by
        have : p3 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h, hp3P⟩; rw [hB4P] at this; simp [h43.symm, h53.symm, h03.symm] at this)
    · exact (h6 rfl).elim
  -- Check B5 cap P = {p5, p6, p1}:
  have hB5P : B5 ∩ P = {p5, p6, p1} := by
    refine hthird B5 p5 p6 p1 hB5K hp5B5 hp6B5 hp5P hp6P hp1P h65.symm h51 h61 fun w hw h5 h6 h1 => ?_
    rw [hPeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw | hw | hw <;> subst w
    · exact hnot_mem_of_pair B5 B4 p5 p6 p0 hB5K hB4K hp5B5 hp6B5 hp5B4 hp0B4 h50 (fun h => by
        have : p6 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB4P] at this; simp [h64, h65, h60] at this)
    · exact (h1 rfl).elim
    · exact hnot_mem_of_pair B5 B2 p5 p6 p2 hB5K hB2K hp5B5 hp6B5 (Finset.mem_inter.mp (hB2P ▸ by simp : p5 ∈ B2 ∩ P)).1 hp2B2 h52 (fun h => by
        have : p6 ∈ B2 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB2P] at this; simp [h62, h63, h65] at this)
    · exact hnot_mem_of_pair B5 B2 p5 p6 p3 hB5K hB2K hp5B5 hp6B5 (Finset.mem_inter.mp (hB2P ▸ by simp : p5 ∈ B2 ∩ P)).1 hp3B2 h53 (fun h => by
        have : p6 ∈ B2 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB2P] at this; simp [h62, h63, h65] at this)
    · exact hnot_mem_of_pair B5 B4 p5 p6 p4 hB5K hB4K hp5B5 hp6B5 hp5B4 hp4B4 h54 (fun h => by
        have : p6 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB4P] at this; simp [h64, h65, h60] at this)
    · exact (h5 rfl).elim
    · exact (h6 rfl).elim
  -- Check B6 cap P = {p6, p0, p2}:
  have hB6P : B6 ∩ P = {p6, p0, p2} := by
    refine hthird B6 p6 p0 p2 hB6K hp6B6 hp0B6 hp6P hp0P hp2P h60 h62 h20.symm fun w hw h6 h0 h2 => ?_
    rw [hPeq] at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw | hw | hw | hw <;> subst w
    · exact (h0 rfl).elim
    · exact hnot_mem_of_pair B6 B0 p0 p6 p1 hB6K hB0K hp0B6 hp6B6 hp0B0 hp1B0 h01 (fun h => by
        have : p6 ∈ B0 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB0P] at this; simp [h60, h61, h63] at this)
    · exact (h2 rfl).elim
    · exact hnot_mem_of_pair B6 B0 p0 p6 p3 hB6K hB0K hp0B6 hp6B6 hp0B0 hp3B0 h03 (fun h => by
        have : p6 ∈ B0 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB0P] at this; simp [h60, h61, h63] at this)
    · exact hnot_mem_of_pair B6 B4 p0 p6 p4 hB6K hB4K hp0B6 hp6B6 hp0B4 hp4B4 h40.symm (fun h => by
        have : p6 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB4P] at this; simp [h64, h65, h60] at this)
    · exact hnot_mem_of_pair B6 B4 p0 p6 p5 hB6K hB4K hp0B6 hp6B6 hp0B4 hp5B4 h50.symm (fun h => by
        have : p6 ∈ B4 ∩ P := Finset.mem_inter.mpr ⟨h, hp6P⟩; rw [hB4P] at this; simp [h64, h65, h60] at this)
    · exact (h6 rfl).elim
  -- Package eP : Fin 7 ≃ P and B : Fin 7 → Finset (Fin 13)!
  let pFn : Fin 7 → Fin 13 := ![p0, p1, p2, p3, p4, p5, p6]
  have hpFn_mem : ∀ i : Fin 7, pFn i ∈ P := fun i => by fin_cases i <;> assumption
  have hpFn_inj : Function.Injective pFn := fun i j hij => by
    fin_cases i <;> fin_cases j <;> simp only [pFn, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hij
    all_goals first | rfl | exact (h01 hij).elim | exact (h01 hij.symm).elim | exact (h20 hij).elim | exact (h20 hij.symm).elim | exact (h03 hij).elim | exact (h03 hij.symm).elim | exact (h40 hij).elim | exact (h40 hij.symm).elim | exact (h50 hij).elim | exact (h50 hij.symm).elim | exact (h60 hij).elim | exact (h60 hij.symm).elim | exact (h21 hij).elim | exact (h21 hij.symm).elim | exact (h13 hij).elim | exact (h13 hij.symm).elim | exact (h41 hij).elim | exact (h41 hij.symm).elim | exact (h51 hij).elim | exact (h51 hij.symm).elim | exact (h61 hij).elim | exact (h61 hij.symm).elim | exact (h23 hij).elim | exact (h23 hij.symm).elim | exact (h24 hij).elim | exact (h24 hij.symm).elim | exact (h52 hij).elim | exact (h52 hij.symm).elim | exact (h62 hij).elim | exact (h62 hij.symm).elim | exact (h43 hij).elim | exact (h43 hij.symm).elim | exact (h53 hij).elim | exact (h53 hij.symm).elim | exact (h63 hij).elim | exact (h63 hij.symm).elim | exact (h54 hij).elim | exact (h54 hij.symm).elim | exact (h64 hij).elim | exact (h64 hij.symm).elim | exact (h65 hij).elim | exact (h65 hij.symm).elim
  let eP : Fin 7 ≃ P := Equiv.ofBijective (fun i => ⟨pFn i, hpFn_mem i⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun i j h => hpFn_inj (congrArg Subtype.val h), by simp [hP7]⟩)
  let Bfn : Fin 7 → Finset (Fin 13) := ![B0, B1, B2, B3, B4, B5, B6]
  have hBfn_K : ∀ c : Fin 7, Bfn c ∈ K := fun c => by fin_cases c <;> assumption
  have hBfn_P : ∀ c : Fin 7, Bfn c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)} := fun c => by
    fin_cases c <;> dsimp only [Bfn, eP, pFn, Equiv.ofBijective_apply] <;> first | exact hB0P | exact hB1P | exact hB2P | exact hB3P | exact hB4P | exact hB5P | exact hB6P
  have hBfn_inj : Function.Injective Bfn := fun c₁ c₂ h => by
    have hP_eq : Bfn c₁ ∩ P = Bfn c₂ ∩ P := congrArg (· ∩ P) h
    rw [hBfn_P c₁, hBfn_P c₂] at hP_eq
    have hset : ({c₁, c₁ + 1, c₁ + 3} : Finset (Fin 7)) = {c₂, c₂ + 1, c₂ + 3} := by
      ext x; constructor <;> intro hx
      · have h1 : (eP x : Fin 13) ∈ ({(eP c₁ : Fin 13), (eP (c₁ + 1) : Fin 13), (eP (c₁ + 3) : Fin 13)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp
        rw [hP_eq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with h1 | h1 | h1
        · exact Or.inl (eP.injective (Subtype.ext h1))
        · exact Or.inr (Or.inl (eP.injective (Subtype.ext h1)))
        · exact Or.inr (Or.inr (eP.injective (Subtype.ext h1)))
      · have h1 : (eP x : Fin 13) ∈ ({(eP c₂ : Fin 13), (eP (c₂ + 1) : Fin 13), (eP (c₂ + 3) : Fin 13)} : Finset _) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl <;> simp
        rw [← hP_eq] at h1; simp only [Finset.mem_insert, Finset.mem_singleton] at h1 ⊢
        rcases h1 with h1 | h1 | h1
        · exact Or.inl (eP.injective (Subtype.ext h1))
        · exact Or.inr (Or.inl (eP.injective (Subtype.ext h1)))
        · exact Or.inr (Or.inr (eP.injective (Subtype.ext h1)))
    fin_cases c₁ <;> fin_cases c₂ <;> first | rfl | (exfalso; revert hset; decide)
  have hK_eq_img : Finset.univ.image Bfn = K := by
    refine Finset.eq_of_subset_of_card_le (fun X hX => by obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hX; exact hBfn_K c)
      (by rw [Finset.card_image_of_injective _ hBfn_inj, Finset.card_univ, Fintype.card_fin, hK7])
  refine ⟨u, P, Q, eP, Bfn, hu_notW, (Finset.union_sdiff_of_subset (Finset.filter_subset _ _)).symm,
    Finset.disjoint_sdiff, hP7, hQ5, fun c => hKsub (hBfn_K c), hBfn_inj, hBfn_P, ?_, ?_⟩
  · -- Tails Bfn c cap Q are pairwise disjoint!
    intro c₁ c₂ hne
    rw [Finset.disjoint_left]; intro q h1 h2
    have hqQ := (Finset.mem_inter.mp h1).2
    have hsub : ({Bfn c₁, Bfn c₂} : Finset _) ⊆ K.filter fun A => q ∈ A := fun A hA => by
      simp at hA; rcases hA with rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hBfn_K c₁, (Finset.mem_inter.mp h1).1⟩
      · exact Finset.mem_filter.mpr ⟨hBfn_K c₂, (Finset.mem_inter.mp h2).1⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_pair (fun h => hne (hBfn_inj h))] at hc
    change 2 ≤ dK q at hc
    have := hdQ_le1 q hqQ; omega
  · -- Cost budget: 3 * sum |Bfn c cap Q| + sum_{L3 \ K} blockCost <= 9!
    rw [hK_eq_img]
    have hsp : ∑ b ∈ K, blockCost b + ∑ b ∈ L3 L \ K, blockCost b = ∑ b ∈ L3 L, blockCost b := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hKsub]
    have hK_ge : 14 + 3 * ∑ c : Fin 7, (Bfn c ∩ Q).card ≤ ∑ b ∈ K, blockCost b := by
      rw [← hK_eq_img, Finset.sum_image (fun c₁ _ c₂ _ h => hBfn_inj h)]
      have hcard_c : ∀ c : Fin 7, (Bfn c).card = 3 + (Bfn c ∩ Q).card := fun c => by
        have hsubW : Bfn c ⊆ P ∪ Q := by
          have hPQ_eq : P ∪ Q = Wset L := Finset.union_sdiff_of_subset (Finset.filter_subset _ _)
          rw [hPQ_eq]
          intro v hv; exact Finset.mem_biUnion.mpr ⟨Bfn c, hKsub (hBfn_K c), hv⟩
        have hpart : Bfn c = (Bfn c ∩ P) ∪ (Bfn c ∩ Q) := by
          ext v; simp only [Finset.mem_union, Finset.mem_inter]
          constructor
          · intro hv; rcases Finset.mem_union.mp (hsubW hv) with h | h; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, h⟩
          · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
        have hdj : Disjoint (Bfn c ∩ P) (Bfn c ∩ Q) := Finset.disjoint_sdiff.mono Finset.inter_subset_right Finset.inter_subset_right
        have h := congrArg Finset.card hpart
        rw [Finset.card_union_of_disjoint hdj, hBP3 (Bfn c) (hBfn_K c)] at h
        exact h
      have hterm : ∀ c : Fin 7, 2 + 3 * (Bfn c ∩ Q).card ≤ blockCost (Bfn c) := fun c => by
        have h1 := blockCost_ge_linear (Finset.mem_filter.mp (hKsub (hBfn_K c))).2 (hle5 (Bfn c) (Finset.mem_filter.mp (hKsub (hBfn_K c))).1)
        have h2 := hcard_c c; omega
      calc 14 + 3 * ∑ c : Fin 7, (Bfn c ∩ Q).card
          = ∑ _c : Fin 7, 2 + ∑ c : Fin 7, (3 * (Bfn c ∩ Q).card) := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.mul_sum]; rfl
        _ = ∑ c : Fin 7, (2 + 3 * (Bfn c ∩ Q).card) := Finset.sum_add_distrib.symm
        _ ≤ ∑ c : Fin 7, blockCost (Bfn c) := Finset.sum_le_sum fun c _ => hterm c
    omega


/- ### Part 1B: `χ'(L₃) = 7 ∧ |W| = 12 ⇒ ∃ K₇ ⊆ L₃` -/

-- Helper: linear-space injection from blocks hitting two disjoint sets X, Y into X × Y!
private lemma card_blocks_hitting_two_disj {R : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    {X Y : Finset (Fin 13)} (hdj : Disjoint X Y)
    (hX : ∀ B ∈ R, (B ∩ X).Nonempty) (hY : ∀ B ∈ R, (B ∩ Y).Nonempty) :
    R.card ≤ X.card * Y.card := by
  have hpick : ∀ B ∈ R, ∃ p : Fin 13 × Fin 13, p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 ∈ B ∧ p.2 ∈ B := fun B hB => by
    obtain ⟨x, hx⟩ := hX B hB; obtain ⟨y, hy⟩ := hY B hB
    exact ⟨(x, y), (Finset.mem_inter.mp hx).2, (Finset.mem_inter.mp hy).2,
      (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
  let f : Finset (Fin 13) → Fin 13 × Fin 13 := fun B => if h : B ∈ R then Classical.choose (hpick B h) else (0, 0)
  have hinj : Set.InjOn f R := fun B₁ h1 B₂ h2 heq => by
    rw [Finset.mem_coe] at h1 h2
    dsimp only [f] at heq; rw [dif_pos h1, dif_pos h2] at heq
    set p := Classical.choose (hpick B₁ h1)
    have hp1 := Classical.choose_spec (hpick B₁ h1)
    have hp2 := heq ▸ Classical.choose_spec (hpick B₂ h2)
    have hne : p.1 ≠ p.2 := fun h => Finset.disjoint_left.mp hdj hp1.1 (h ▸ hp1.2.1)
    by_contra hBne
    have h2s : ({p.1, p.2} : Finset (Fin 13)) ⊆ B₁ ∩ B₂ := fun w hw => by
      rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hp1.2.2.1, hp2.2.2.1⟩; exact ⟨hp1.2.2.2, hp2.2.2.2⟩
    have hc := (Finset.card_le_card h2s).trans (hlin B₁ h1 B₂ h2 hBne)
    rw [Finset.card_pair hne] at hc; omega
  have hmap : Set.MapsTo f R (X ×ˢ Y : Finset (Fin 13 × Fin 13)) := fun B hB => by
    rw [Finset.mem_coe] at hB ⊢
    dsimp only [f]; rw [dif_pos hB]
    have hp := Classical.choose_spec (hpick B hB)
    exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
  simpa [Finset.card_product] using Finset.card_le_card_of_injOn f hmap hinj

-- Helper: linear-space injection from blocks containing fixed x and hitting Y (x ∉ Y) into Y!
private lemma card_blocks_thru_hitting {R : Finset (Finset (Fin 13))}
    (hlin : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1)
    {x : Fin 13} {Y : Finset (Fin 13)} (hxY : x ∉ Y)
    (hx : ∀ B ∈ R, x ∈ B) (hY : ∀ B ∈ R, (B ∩ Y).Nonempty) :
    R.card ≤ Y.card := by
  have hdj : Disjoint ({x} : Finset (Fin 13)) Y := Finset.disjoint_singleton_left.mpr hxY
  have h := card_blocks_hitting_two_disj hlin hdj (fun B hB => ⟨x, Finset.mem_inter.mpr ⟨hx B hB, Finset.mem_singleton_self x⟩⟩) hY
  simpa using h

-- Helper: in H subset L3 with H.card >= 9 and sum_blockCost <= 23, every block has card in {3, 4} and at most ONE has card = 4 (and ZERO if H.card = 11)!
private lemma card_bounds_of_ge9 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card)
    (H : Finset (Finset (Fin 13))) (hHsub : H ⊆ L3 L) (hH9 : 9 ≤ H.card) :
    (∀ B ∈ H, B.card = 3 ∨ B.card = 4) ∧ (H.filter fun B => B.card = 4).card ≤ 1 ∧
    (H.card = 11 → ∀ B ∈ H, B.card = 3) := by
  have hcostH : ∑ b ∈ H, blockCost b ≤ 23 :=
    (Finset.sum_le_sum_of_subset hHsub).trans (E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55)
  have hle4 : ∀ B ∈ H, B.card = 3 ∨ B.card = 4 := fun B hB => by
    have h3 : 3 ≤ B.card := (Finset.mem_filter.mp (hHsub hB)).2
    by_contra hnot
    have h5 : 5 ≤ B.card := by omega
    have hB9 : 9 ≤ blockCost B := blockCost_ge_9 h5
    have hrest : 2 * (H.card - 1) ≤ ∑ A ∈ H.erase B, blockCost A := by
      calc 2 * (H.card - 1) = ∑ _A ∈ H.erase B, 2 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hB]; ring
        _ ≤ ∑ A ∈ H.erase B, blockCost A := Finset.sum_le_sum fun A hA =>
            blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_of_mem_erase hA))).2
    rw [← Finset.add_sum_erase _ _ hB] at hcostH; omega
  have h4_le1 : (H.filter fun B => B.card = 4).card ≤ 1 := by
    by_contra hgt
    set F4 := H.filter fun B => B.card = 4
    set F3 := H \ F4
    have hsub4 : F4 ⊆ H := Finset.filter_subset _ _
    have hsp : ∑ b ∈ F4, blockCost b + ∑ b ∈ F3, blockCost b = ∑ b ∈ H, blockCost b := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub4]
    have hF3c : F3.card + F4.card = H.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub4]; have := Finset.card_le_card hsub4; omega
    have h4s : 5 * F4.card ≤ ∑ b ∈ F4, blockCost b := by
      calc 5 * F4.card = ∑ _b ∈ F4, 5 := by simp [mul_comm]
        _ ≤ ∑ b ∈ F4, blockCost b := Finset.sum_le_sum fun b hb => blockCost_ge_5 (by rw [(Finset.mem_filter.mp hb).2])
    have h3s : 2 * F3.card ≤ ∑ b ∈ F3, blockCost b := by
      calc 2 * F3.card = ∑ _b ∈ F3, 2 := by simp [mul_comm]
        _ ≤ ∑ b ∈ F3, blockCost b := Finset.sum_le_sum fun b hb => blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_sdiff.mp hb).1)).2
    omega
  refine ⟨hle4, h4_le1, fun h11 B hB => ?_⟩
  rcases hle4 B hB with h3 | h4
  · exact h3
  · exfalso
    have hB5 : 5 ≤ blockCost B := blockCost_ge_5 (by omega)
    have hrest : 20 ≤ ∑ A ∈ H.erase B, blockCost A := by
      calc 20 = ∑ _A ∈ H.erase B, 2 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hB, h11]
        _ ≤ ∑ A ∈ H.erase B, blockCost A := Finset.sum_le_sum fun A hA =>
            blockCost_ge_2 (Finset.mem_filter.mp (hHsub (Finset.mem_of_mem_erase hA))).2
    rw [← Finset.add_sum_erase _ _ hB] at hcostH; omega

-- Geometric Lemma 1: K2_tri_join_bound (all 3-blocks): 2 intersecting 3-blocks meet <= 7 others!
private lemma K2_tri_join_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12)
    {A B : Finset (Fin 13)} (hAL : A ∈ L3 L) (hBL : B ∈ L3 L) (hAB : A ≠ B)
    (hA3 : A.card = 3) (hB3 : B.card = 3) (hmeet : (A ∩ B).Nonempty)
    (R : Finset (Finset (Fin 13))) (hRsub : R ⊆ L3 L)
    (hAR : A ∉ R) (hBR : B ∉ R)
    (hRmeet : ∀ C ∈ R, (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty) :
    R.card ≤ 7 := by
  obtain ⟨x, hx⟩ := hmeet
  have hxA := (Finset.mem_inter.mp hx).1; have hxB := (Finset.mem_inter.mp hx).2
  have hlinR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (hRsub ha)).1 b (Finset.mem_filter.mp (hRsub hb)).1
  set Rx := R.filter fun C => x ∈ C
  set Rnx := R.filter fun C => x ∉ C
  have hRx_le3 : Rx.card ≤ 3 := by
    have hsub : insert A (insert B Rx) ⊆ (L3 L).filter fun C => x ∈ C := fun C hC => by
      simp only [Finset.mem_insert] at hC
      rcases hC with rfl | rfl | hC
      · exact Finset.mem_filter.mpr ⟨hAL, hxA⟩
      · exact Finset.mem_filter.mpr ⟨hBL, hxB⟩
      · exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp hC).1, (Finset.mem_filter.mp hC).2⟩
    have hAnot : A ∉ insert B Rx := by
      intro h; rcases Finset.mem_insert.mp h with h1 | h2
      · exact hAB h1
      · exact hAR (Finset.mem_filter.mp h2).1
    have hBnot : B ∉ Rx := fun h => hBR (Finset.mem_filter.mp h).1
    have hc := (Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 x)
    rw [Finset.card_insert_of_notMem hAnot, Finset.card_insert_of_notMem hBnot] at hc; omega
  have hdj : Disjoint (A.erase x) (B.erase x) := by
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzx : z ≠ x := Finset.ne_of_mem_erase hz1
    have h2 : ({x, z} : Finset _) ⊆ A ∩ B := fun w hw => by
      rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxA, hxB⟩; exact ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
    have hc := (Finset.card_le_card h2).trans (hlin A (Finset.mem_filter.mp hAL).1 B (Finset.mem_filter.mp hBL).1 hAB)
    rw [Finset.card_pair hzx.symm] at hc; omega
  have hRnx_le4 : Rnx.card ≤ 4 := by
    have h := card_blocks_hitting_two_disj (R := Rnx) (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj
      (fun C hC => by
        obtain ⟨z, hz⟩ := (hRmeet C (Finset.mem_filter.mp hC).1).1
        exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hC).2 (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩)
      (fun C hC => by
        obtain ⟨z, hz⟩ := (hRmeet C (Finset.mem_filter.mp hC).1).2
        exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
          Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hC).2 (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩)
    rw [Finset.card_erase_of_mem hxA, Finset.card_erase_of_mem hxB, hA3, hB3] at h; exact h
  have hsum : Rx.card + Rnx.card = R.card := Finset.card_filter_add_card_filter_not _
  omega

-- Geometric Lemma 2: K3_join_bound (with <= 1 4-block in K u R):
--   |R| <= 6, AND if |R| = 6 then there is a block in R with deg_R <= 2 (kills K_{3,3}!)!
private lemma K3_join_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12)
    (K R : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hRsub : R ⊆ L3 L) (hKR : Disjoint K R)
    (hK3 : K.card = 3) (hKclq : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty)
    (hRmeet : ∀ C ∈ R, ∀ A ∈ K, (C ∩ A).Nonempty)
    (hsz34 : ∀ B ∈ K ∪ R, B.card = 3 ∨ B.card = 4)
    (h4le1 : ((K ∪ R).filter fun B => B.card = 4).card ≤ 1) :
    R.card ≤ 6 ∧ (R.card = 6 → ∃ C ∈ R, (InterGraph R C).card ≤ 2) ∧
    ((¬ ∃ v0 : Fin 13, (K.filter fun A => v0 ∈ A).card = 3) → R.card ≤ 5) := by
  obtain ⟨A, B, C, hAB, hAC, hBC, hKeq⟩ := Finset.card_eq_three.mp hK3
  have hAK : A ∈ K := (hKeq ▸ by simp); have hBK : B ∈ K := (hKeq ▸ by simp); have hCK : C ∈ K := hKeq ▸ by simp
  have hlinKR : ∀ a ∈ K ∪ R, ∀ b ∈ K ∪ R, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb => by
    have haL : a ∈ L := (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub ha)).1
    have hbL : b ∈ L := (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub hb)).1
    exact hlin a haL b hbL
  have hlinR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlinKR a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)
  obtain ⟨x, hx⟩ := hKclq A hAK B hBK hAB
  have hxA := (Finset.mem_inter.mp hx).1; have hxB := (Finset.mem_inter.mp hx).2
  by_cases hxC : x ∈ C
  · -- 3-star at x! Pick two of {A, B, C} of card 3!
    have hex2_card3 : ∃ S₁ S₂ : Finset (Fin 13), S₁ ∈ K ∧ S₂ ∈ K ∧ S₁ ≠ S₂ ∧ S₁.card = 3 ∧ S₂.card = 3 := by
      rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3 | hA4
      · rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4
        · exact ⟨A, B, hAK, hBK, hAB, hA3, hB3⟩
        · rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3 | hC4
          · exact ⟨A, C, hAK, hCK, hAC, hA3, hC3⟩
          · exfalso
            have h2 := Finset.card_le_card (show ({B, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by
              simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩)
            rw [Finset.card_pair hBC] at h2; omega
      · rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4
        · rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3 | hC4
          · exact ⟨B, C, hBK, hCK, hBC, hB3, hC3⟩
          · exfalso
            have h2 := Finset.card_le_card (show ({A, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by
              simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩)
            rw [Finset.card_pair hAC] at h2; omega
        · exfalso
          have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by
            simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩)
          rw [Finset.card_pair hAB] at h2; omega
    obtain ⟨S₁, S₂, hS1K, hS2K, hS12, hS1c, hS2c⟩ := hex2_card3
    have hxS : ∀ S ∈ K, x ∈ S := fun S hS => by rw [hKeq] at hS; simp at hS; rcases hS with rfl | rfl | rfl <;> assumption
    set Rx := R.filter fun D => x ∈ D
    set Rnx := R.filter fun D => x ∉ D
    have hRx_le2 : Rx.card ≤ 2 := by
      have hsub : K ∪ Rx ⊆ (L3 L).filter fun D => x ∈ D := fun D hD => by
        rcases Finset.mem_union.mp hD with h | h
        · exact Finset.mem_filter.mpr ⟨hKsub h, hxS D h⟩
        · exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
      have hdjKRx : Disjoint K Rx := hKR.mono_right (Finset.filter_subset _ _)
      have hc := (Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 x)
      rw [Finset.card_union_of_disjoint hdjKRx, hK3] at hc; omega
    have hdj12 : Disjoint (S₁.erase x) (S₂.erase x) := by
      rw [Finset.disjoint_left]; intro z hz1 hz2
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz1
      have h2 : ({x, z} : Finset _) ⊆ S₁ ∩ S₂ := fun w hw => by
        rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxS S₁ hS1K, hxS S₂ hS2K⟩; exact ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR S₁ (Finset.mem_union_left _ hS1K) S₂ (Finset.mem_union_left _ hS2K) hS12)
      rw [Finset.card_pair hzx.symm] at hc; omega
    have hRnx_le4 : Rnx.card ≤ 4 := by
      have h := card_blocks_hitting_two_disj (R := Rnx) (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj12
        (fun D hD => by
          obtain ⟨z, hz⟩ := hRmeet D (Finset.mem_filter.mp hD).1 S₁ hS1K
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hD).2 (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩)
        (fun D hD => by
          obtain ⟨z, hz⟩ := hRmeet D (Finset.mem_filter.mp hD).1 S₂ hS2K
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).1,
            Finset.mem_erase.mpr ⟨fun h => (Finset.mem_filter.mp hD).2 (h ▸ (Finset.mem_inter.mp hz).1), (Finset.mem_inter.mp hz).2⟩⟩⟩)
      rw [Finset.card_erase_of_mem (hxS S₁ hS1K), Finset.card_erase_of_mem (hxS S₂ hS2K), hS1c, hS2c] at h; exact h
    have hsum : Rx.card + Rnx.card = R.card := Finset.card_filter_add_card_filter_not _
    refine ⟨by omega, fun hR6 => ?_, fun hns => ?_⟩
    have hRx2 : Rx.card = 2 := by omega
    obtain ⟨D0, hD0x⟩ := Finset.card_pos.mp (by omega : 0 < Rx.card)
    have hD0R : D0 ∈ R := (Finset.mem_filter.mp hD0x).1
    have hxD0 : x ∈ D0 := (Finset.mem_filter.mp hD0x).2
    refine ⟨D0, hD0R, ?_⟩
    -- Every T in Rnx of card 3 is contained in (A u B u C).erase x, hence DISJOINT from D0!
    have hD0_disj_K : ∀ S ∈ K, ∀ z ∈ S.erase x, z ∉ D0 := fun S hSK z hz hzD0 => by
      have hzx : z ≠ x := Finset.ne_of_mem_erase hz
      have hne : S ≠ D0 := fun h => Finset.disjoint_left.mp hKR hSK (h ▸ hD0R)
      have h2 : ({x, z} : Finset _) ⊆ S ∩ D0 := fun w hw => by
        rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxS S hSK, hxD0⟩; exact ⟨Finset.mem_of_mem_erase hz, hzD0⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR S (Finset.mem_union_left _ hSK) D0 (Finset.mem_union_right _ hD0R) hne)
      rw [Finset.card_pair hzx.symm] at hc; omega
    have hsub_inter : InterGraph R D0 ⊆ Rx.erase D0 ∪ ((K ∪ R).filter fun X => X.card = 4) := fun T hT => by
      obtain ⟨hTer, hTmeet⟩ := Finset.mem_filter.mp hT
      have hTR := Finset.mem_of_mem_erase hTer; have hTD0 := Finset.ne_of_mem_erase hTer
      by_cases hxT : x ∈ T
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hTD0, Finset.mem_filter.mpr ⟨hTR, hxT⟩⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hTR, ?_⟩)
        rcases hsz34 T (Finset.mem_union_right _ hTR) with hT3 | hT4
        · exfalso
          -- T has 3 distinct vertices in A.erase x, B.erase x, C.erase x => T subset (A u B u C).erase x!
          obtain ⟨za, hza⟩ := hRmeet T hTR A hAK; obtain ⟨zb, hzb⟩ := hRmeet T hTR B hBK; obtain ⟨zc, hzc⟩ := hRmeet T hTR C hCK
          have hza' : za ∈ A.erase x := Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ (Finset.mem_inter.mp hza).1), (Finset.mem_inter.mp hza).2⟩
          have hzb' : zb ∈ B.erase x := Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ (Finset.mem_inter.mp hzb).1), (Finset.mem_inter.mp hzb).2⟩
          have hzc' : zc ∈ C.erase x := Finset.mem_erase.mpr ⟨fun h => hxT (h ▸ (Finset.mem_inter.mp hzc).1), (Finset.mem_inter.mp hzc).2⟩
          have hdisj_er : ∀ S1 ∈ K, ∀ S2 ∈ K, S1 ≠ S2 → Disjoint (S1.erase x) (S2.erase x) := fun S1 h1 S2 h2 hne => by
            rw [Finset.disjoint_left]; intro z hz1 hz2
            have hzx := Finset.ne_of_mem_erase hz1
            have h2' : ({x, z} : Finset _) ⊆ S1 ∩ S2 := fun w hw => by
              rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxS S1 h1, hxS S2 h2⟩; exact ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
            have hc := (Finset.card_le_card h2').trans (hlinKR S1 (Finset.mem_union_left _ h1) S2 (Finset.mem_union_left _ h2) hne)
            rw [Finset.card_pair hzx.symm] at hc; omega
          have hab : za ≠ zb := fun h => Finset.disjoint_left.mp (hdisj_er A hAK B hBK hAB) hza' (h ▸ hzb')
          have hac : za ≠ zc := fun h => Finset.disjoint_left.mp (hdisj_er A hAK C hCK hAC) hza' (h ▸ hzc')
          have hbc : zb ≠ zc := fun h => Finset.disjoint_left.mp (hdisj_er B hBK C hCK hBC) hzb' (h ▸ hzc')
          have hTeq : T = {za, zb, zc} := (Finset.eq_of_subset_of_card_le (fun w hw => by
            simp at hw; rcases hw with rfl | rfl | rfl; exact (Finset.mem_inter.mp hza).1; exact (Finset.mem_inter.mp hzb).1; exact (Finset.mem_inter.mp hzc).1)
            (by rw [hT3, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc])).symm
          obtain ⟨w, hw⟩ := hTmeet
          have hwT := (Finset.mem_inter.mp hw).1; have hwD0 := (Finset.mem_inter.mp hw).2
          rw [hTeq] at hwT; simp at hwT
          rcases hwT with rfl | rfl | rfl
          · exact hD0_disj_K A hAK w hza' hwD0
          · exact hD0_disj_K B hBK w hzb' hwD0
          · exact hD0_disj_K C hCK w hzc' hwD0
        · exact hT4
    have hc := (Finset.card_le_card hsub_inter).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hD0x, hRx2] at hc; omega
    · exfalso; refine hns ⟨x, ?_⟩
      have heq : K.filter (fun A => x ∈ A) = K := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (Finset.card_le_card fun S hS => Finset.mem_filter.mpr ⟨hS, hxS S hS⟩)
      rw [heq, hK3]
  · -- Non-star triangle K = {A, B, C}: A cap B = {x}, A cap C = {y}, B cap C = {z}, x, y, z distinct!
    obtain ⟨y, hy⟩ := hKclq A hAK C hCK hAC
    obtain ⟨z, hz⟩ := hKclq B hBK C hCK hBC
    have hyA := (Finset.mem_inter.mp hy).1; have hyC := (Finset.mem_inter.mp hy).2
    have hzB := (Finset.mem_inter.mp hz).1; have hzC := (Finset.mem_inter.mp hz).2
    have hxy : x ≠ y := fun h => hxC (h ▸ hyC)
    have hxz : x ≠ z := fun h => hxC (h ▸ hzC)
    have hyz : y ≠ z := fun h => by
      subst h
      have h2 : ({x, y} : Finset _) ⊆ A ∩ B := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxA, hxB⟩; exact ⟨hyA, hzB⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
      rw [Finset.card_pair hxy] at hc; omega
    have hyB : y ∉ B := fun h => by
      have h2 : ({x, y} : Finset _) ⊆ A ∩ B := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxA, hxB⟩; exact ⟨hyA, h⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
      rw [Finset.card_pair hxy] at hc; omega
    have hzA : z ∉ A := fun h => by
      have h2 : ({x, z} : Finset _) ⊆ A ∩ B := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hxA, hxB⟩; exact ⟨h, hzB⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
      rw [Finset.card_pair hxz] at hc; omega
    -- Partition R into Rx (x in D), Ry (y in D, x not), Rz (z in D, x,y not), and R0 (none of x,y,z in D)!
    set Rx := R.filter fun D => x ∈ D
    set Ry := R.filter fun D => y ∈ D
    set Rz := R.filter fun D => z ∈ D
    set R0 := R.filter fun D => x ∉ D ∧ y ∉ D ∧ z ∉ D
    have hRsub_u : R ⊆ Rx ∪ Ry ∪ Rz ∪ R0 := fun D hD => by
      by_cases h1 : x ∈ D; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, h1⟩)))
      by_cases h2 : y ∈ D; · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, h2⟩)))
      by_cases h3 : z ∈ D; · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, h3⟩))
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, h1, h2, h3⟩)
    -- Every D in Rx avoids y (else {x,y} in D cap A!) and avoids z (else {x,z} in D cap B!), so D hits C \ {y, z}!
    have hRx_le : Rx.card ≤ C.card - 2 := by
      have h := card_blocks_thru_hitting (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
        (x := x) (Y := C \ {y, z}) (by simp [hxC]) (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => by
          have hDR := (Finset.mem_filter.mp hD).1; have hxD := (Finset.mem_filter.mp hD).2
          obtain ⟨w, hw⟩ := hRmeet D hDR C hCK
          have hwD := (Finset.mem_inter.mp hw).1; have hwC := (Finset.mem_inter.mp hw).2
          have hwy : w ≠ y := fun heq => by
            subst heq
            have hne : D ≠ A := fun h => Finset.disjoint_left.mp hKR hAK (h ▸ hDR)
            have h2 : ({x, w} : Finset _) ⊆ D ∩ A := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hxD, hxA⟩; exact ⟨hwD, hyA⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A (Finset.mem_union_left _ hAK) hne)
            rw [Finset.card_pair hxy] at hc; omega
          have hwz : w ≠ z := fun heq => by
            subst heq
            have hne : D ≠ B := fun h => Finset.disjoint_left.mp hKR hBK (h ▸ hDR)
            have h2 : ({x, w} : Finset _) ⊆ D ∩ B := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hxD, hxB⟩; exact ⟨hwD, hzB⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) B (Finset.mem_union_left _ hBK) hne)
            rw [Finset.card_pair hxz] at hc; omega
          exact ⟨w, Finset.mem_inter.mpr ⟨hwD, Finset.mem_sdiff.mpr ⟨hwC, by simp [hwy, hwz]⟩⟩⟩)
      have hsub : ({y, z} : Finset _) ⊆ C := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hyC; exact hzC
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hyz] at h; exact h
    have hRy_le : Ry.card ≤ B.card - 2 := by
      have h := card_blocks_thru_hitting (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
        (x := y) (Y := B \ {x, z}) (by simp [hyB]) (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => by
          have hDR := (Finset.mem_filter.mp hD).1; have hyD := (Finset.mem_filter.mp hD).2
          obtain ⟨w, hw⟩ := hRmeet D hDR B hBK
          have hwD := (Finset.mem_inter.mp hw).1; have hwB := (Finset.mem_inter.mp hw).2
          have hwx : w ≠ x := fun heq => by
            subst heq
            have hne : D ≠ A := fun h => Finset.disjoint_left.mp hKR hAK (h ▸ hDR)
            have h2 : ({w, y} : Finset _) ⊆ D ∩ A := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hwD, hxA⟩; exact ⟨hyD, hyA⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A (Finset.mem_union_left _ hAK) hne)
            rw [Finset.card_pair hxy] at hc; omega
          have hwz : w ≠ z := fun heq => by
            subst heq
            have hne : D ≠ C := fun h => Finset.disjoint_left.mp hKR hCK (h ▸ hDR)
            have h2 : ({y, w} : Finset _) ⊆ D ∩ C := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hyD, hyC⟩; exact ⟨hwD, hzC⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) C (Finset.mem_union_left _ hCK) hne)
            rw [Finset.card_pair hyz] at hc; omega
          exact ⟨w, Finset.mem_inter.mpr ⟨hwD, Finset.mem_sdiff.mpr ⟨hwB, by simp [hwx, hwz]⟩⟩⟩)
      have hsub : ({x, z} : Finset _) ⊆ B := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxB; exact hzB
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxz] at h; exact h
    have hRz_le : Rz.card ≤ A.card - 2 := by
      have h := card_blocks_thru_hitting (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
        (x := z) (Y := A \ {x, y}) (by simp [hzA]) (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => by
          have hDR := (Finset.mem_filter.mp hD).1; have hzD := (Finset.mem_filter.mp hD).2
          obtain ⟨w, hw⟩ := hRmeet D hDR A hAK
          have hwD := (Finset.mem_inter.mp hw).1; have hwA := (Finset.mem_inter.mp hw).2
          have hwx : w ≠ x := fun heq => by
            subst heq
            have hne : D ≠ B := fun h => Finset.disjoint_left.mp hKR hBK (h ▸ hDR)
            have h2 : ({w, z} : Finset _) ⊆ D ∩ B := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hwD, hxB⟩; exact ⟨hzD, hzB⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) B (Finset.mem_union_left _ hBK) hne)
            rw [Finset.card_pair hxz] at hc; omega
          have hwy : w ≠ y := fun heq => by
            subst heq
            have hne : D ≠ C := fun h => Finset.disjoint_left.mp hKR hCK (h ▸ hDR)
            have h2 : ({w, z} : Finset _) ⊆ D ∩ C := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hwD, hyC⟩; exact ⟨hzD, hzC⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) C (Finset.mem_union_left _ hCK) hne)
            rw [Finset.card_pair hyz] at hc; omega
          exact ⟨w, Finset.mem_inter.mpr ⟨hwD, Finset.mem_sdiff.mpr ⟨hwA, by simp [hwx, hwy]⟩⟩⟩)
      have hsub : ({x, y} : Finset _) ⊆ A := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxA; exact hyA
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy] at h; exact h
    -- R0 hits A\{x,y}, B\{x,z}, C\{y,z} (pairwise disjoint!); pick the two of {A,B,C} of card 3 => R0.card <= 1*1 = 1!
    have hdj_AB : Disjoint (A \ {x, y}) (B \ {x, z}) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwA := (Finset.mem_sdiff.mp hw1).1; have hwB := (Finset.mem_sdiff.mp hw2).1
      have hwx : w ≠ x := fun h => (Finset.mem_sdiff.mp hw1).2 (by simp [h])
      have h2 : ({x, w} : Finset _) ⊆ A ∩ B := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hxA, hxB⟩; exact ⟨hwA, hwB⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) B (Finset.mem_union_left _ hBK) hAB)
      rw [Finset.card_pair hwx.symm] at hc; omega
    have hdj_AC : Disjoint (A \ {x, y}) (C \ {y, z}) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwA := (Finset.mem_sdiff.mp hw1).1; have hwC := (Finset.mem_sdiff.mp hw2).1
      have hwy : w ≠ y := fun h => (Finset.mem_sdiff.mp hw1).2 (by simp [h])
      have h2 : ({y, w} : Finset _) ⊆ A ∩ C := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hyA, hyC⟩; exact ⟨hwA, hwC⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR A (Finset.mem_union_left _ hAK) C (Finset.mem_union_left _ hCK) hAC)
      rw [Finset.card_pair hwy.symm] at hc; omega
    have hdj_BC : Disjoint (B \ {x, z}) (C \ {y, z}) := by
      rw [Finset.disjoint_left]; intro w hw1 hw2
      have hwB := (Finset.mem_sdiff.mp hw1).1; have hwC := (Finset.mem_sdiff.mp hw2).1
      have hwz : w ≠ z := fun h => (Finset.mem_sdiff.mp hw1).2 (by simp [h])
      have h2 : ({z, w} : Finset _) ⊆ B ∩ C := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hzB, hzC⟩; exact ⟨hwB, hwC⟩
      have hc := (Finset.card_le_card h2).trans (hlinKR B (Finset.mem_union_left _ hBK) C (Finset.mem_union_left _ hCK) hBC)
      rw [Finset.card_pair hwz.symm] at hc; omega
    have hR0_hits : ∀ D ∈ R0, (D ∩ (A \ {x, y})).Nonempty ∧ (D ∩ (B \ {x, z})).Nonempty ∧ (D ∩ (C \ {y, z})).Nonempty := fun D hD => by
      obtain ⟨hDR, hnx, hny, hnz⟩ := Finset.mem_filter.mp hD
      obtain ⟨wa, hwa⟩ := hRmeet D hDR A hAK; obtain ⟨wb, hwb⟩ := hRmeet D hDR B hBK; obtain ⟨wc, hwc⟩ := hRmeet D hDR C hCK
      refine ⟨⟨wa, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwa).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwa).2, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hnx (h ▸ (Finset.mem_inter.mp hwa).1), fun h => hny (h ▸ (Finset.mem_inter.mp hwa).1)⟩⟩⟩⟩,
        ⟨wb, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwb).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwb).2, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hnx (h ▸ (Finset.mem_inter.mp hwb).1), fun h => hnz (h ▸ (Finset.mem_inter.mp hwb).1)⟩⟩⟩⟩,
        ⟨wc, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hwc).1, Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hwc).2, by simp only [Finset.mem_insert, Finset.mem_singleton, not_or]; exact ⟨fun h => hny (h ▸ (Finset.mem_inter.mp hwc).1), fun h => hnz (h ▸ (Finset.mem_inter.mp hwc).1)⟩⟩⟩⟩⟩
    have hA_rem : (A \ {x, y}).card = A.card - 2 := by
      have hsub : ({x, y} : Finset _) ⊆ A := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxA; exact hyA
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxy]
    have hB_rem : (B \ {x, z}).card = B.card - 2 := by
      have hsub : ({x, z} : Finset _) ⊆ B := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hxB; exact hzB
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hxz]
    have hC_rem : (C \ {y, z}).card = C.card - 2 := by
      have hsub : ({y, z} : Finset _) ⊆ C := fun w hw => by simp at hw; rcases hw with rfl | rfl; exact hyC; exact hzC
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hyz]
    have hR0_le1 : R0.card ≤ 1 := by
      have h12 := card_blocks_hitting_two_disj (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_AB (fun D hD => (hR0_hits D hD).1) (fun D hD => (hR0_hits D hD).2.1)
      have h13 := card_blocks_hitting_two_disj (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_AC (fun D hD => (hR0_hits D hD).1) (fun D hD => (hR0_hits D hD).2.2)
      have h23 := card_blocks_hitting_two_disj (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1) hdj_BC (fun D hD => (hR0_hits D hD).2.1) (fun D hD => (hR0_hits D hD).2.2)
      rw [hA_rem, hB_rem] at h12; rw [hA_rem, hC_rem] at h13; rw [hB_rem, hC_rem] at h23; dsimp only [R0] at *
      rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3 | hA4 <;> rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4 <;> rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3 | hC4
      · simpa [hA3, hB3] using h12
      · simpa [hA3, hB3] using h12
      · simpa [hA3, hC3] using h13
      · exfalso; have h2 := Finset.card_le_card (show ({B, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩); rw [Finset.card_pair hBC] at h2; omega
      · simpa [hB3, hC3] using h23
      · exfalso; have h2 := Finset.card_le_card (show ({A, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩); rw [Finset.card_pair hAC] at h2; omega
      · exfalso; have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩); rw [Finset.card_pair hAB] at h2; omega
      · exfalso; have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩); rw [Finset.card_pair hAB] at h2; omega
    have hsumABC : A.card + B.card + C.card ≤ 10 := by
      rcases hsz34 A (Finset.mem_union_left _ hAK) with hA3 | hA4 <;> rcases hsz34 B (Finset.mem_union_left _ hBK) with hB3 | hB4 <;> rcases hsz34 C (Finset.mem_union_left _ hCK) with hC3 | hC4
      · omega
      · omega
      · omega
      · exfalso; have h2 := Finset.card_le_card (show ({B, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩); rw [Finset.card_pair hBC] at h2; omega
      · omega
      · exfalso; have h2 := Finset.card_le_card (show ({A, C} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hCK, hC4⟩); rw [Finset.card_pair hAC] at h2; omega
      · exfalso; have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩); rw [Finset.card_pair hAB] at h2; omega
      · exfalso; have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hAK, hA4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hBK, hB4⟩); rw [Finset.card_pair hAB] at h2; omega
    have hRle5 : R.card ≤ 5 := by
      have hc := (Finset.card_le_card hRsub_u).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _))
      have hA3 : 3 ≤ A.card := (Finset.mem_filter.mp (hKsub hAK)).2
      have hB3 : 3 ≤ B.card := (Finset.mem_filter.mp (hKsub hBK)).2
      have hC3 : 3 ≤ C.card := (Finset.mem_filter.mp (hKsub hCK)).2
      omega
    exact ⟨by omega, fun h6 => by omega, fun _ => hRle5⟩


-- Geometric Lemma 3: K4_join_bound (with <= 1 4-block in K u R): |R| <= 4!
private lemma K4_join_bound (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12)
    (K R : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hRsub : R ⊆ L3 L) (hKR : Disjoint K R)
    (hK4 : K.card = 4) (hKclq : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty)
    (hRmeet : ∀ C ∈ R, ∀ A ∈ K, (C ∩ A).Nonempty)
    (hsz34 : ∀ B ∈ K ∪ R, B.card = 3 ∨ B.card = 4)
    (h4le1 : ((K ∪ R).filter fun B => B.card = 4).card ≤ 1) :
    R.card ≤ 4 := by
  have hlinKR : ∀ a ∈ K ∪ R, ∀ b ∈ K ∪ R, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub ha)).1 b (Finset.mem_filter.mp (Finset.union_subset hKsub hRsub hb)).1
  have hlinR : ∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlinKR a (Finset.mem_union_right _ ha) b (Finset.mem_union_right _ hb)
  -- Case 1: ∃ v0 with d_K(v0) = 4 (4-star): at most 1 block thru v0 + at most 1 4-block avoiding v0 => |R| <= 2!
  by_cases h4star : ∃ v0 : Fin 13, (K.filter fun A => v0 ∈ A).card = 4
  · obtain ⟨v0, hv0⟩ := h4star
    have hv0_all : ∀ A ∈ K, v0 ∈ A := fun A hA => by
      have heq : K.filter (fun A => v0 ∈ A) = K := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rw [← heq] at hA; exact (Finset.mem_filter.mp hA).2
    set Rx := R.filter fun D => v0 ∈ D
    set Rnx := R.filter fun D => v0 ∉ D
    have hRx1 : Rx.card ≤ 1 := by
      have hsub : K ∪ Rx ⊆ (L3 L).filter fun D => v0 ∈ D := fun D hD => by
        rcases Finset.mem_union.mp hD with h | h
        · exact Finset.mem_filter.mpr ⟨hKsub h, hv0_all D h⟩
        · exact Finset.mem_filter.mpr ⟨hRsub (Finset.mem_filter.mp h).1, (Finset.mem_filter.mp h).2⟩
      have hc := (Finset.card_le_card hsub).trans (deg_L3_le_five_of_W12 L hlin hW12 v0)
      rw [Finset.card_union_of_disjoint (hKR.mono_right (Finset.filter_subset _ _)), hK4] at hc; dsimp only [Rx] at *; omega
    have hRnx1 : Rnx.card ≤ 1 := by
      have hsub : Rnx ⊆ (K ∪ R).filter fun D => D.card = 4 := fun D hD => by
        have hDR := (Finset.mem_filter.mp hD).1; have hnv0 := (Finset.mem_filter.mp hD).2
        have hge4 : 4 ≤ D.card := by
          have h := block_card_ge_of_hits_star (K := insert D K)
            (fun a ha b hb => hlinKR a (by simp at ha; rcases ha with rfl | h; exact Finset.mem_union_right _ hDR; exact Finset.mem_union_left _ h)
              b (by simp at hb; rcases hb with rfl | h; exact Finset.mem_union_right _ hDR; exact Finset.mem_union_left _ h))
            (Finset.mem_insert_self D K) hnv0
            (fun A hA hvA => by
              simp at hA; rcases hA with rfl | hA
              · exact (hnv0 hvA).elim
              · exact (hRmeet D hDR A hA).imp fun z hz => Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hz).2, (Finset.mem_inter.mp hz).1⟩)
          have hfeq : (insert D K).filter (fun A => v0 ∈ A) = K.filter (fun A => v0 ∈ A) := by
            ext A; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
            · rintro ⟨rfl | hA, hvA⟩; exact (hnv0 hvA).elim; exact ⟨hA, hvA⟩
            · rintro ⟨hA, hvA⟩; exact ⟨Or.inr hA, hvA⟩
          rw [hfeq, hv0] at h; exact h
        rcases hsz34 D (Finset.mem_union_right _ hDR) with h3 | h4
        · omega
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hDR, h4⟩
      exact (Finset.card_le_card hsub).trans h4le1
    have hsum := Finset.card_filter_add_card_filter_not (s := R) (p := fun D => v0 ∈ D)
    dsimp only [Rx, Rnx] at *; omega
  · -- Case 2: ∃ v0 with d_K(v0) = 3 (3-star S1, S2, S3 + 4th block A0 with v0 ∉ A0)
    by_cases h3star : ∃ v0 : Fin 13, (K.filter fun A => v0 ∈ A).card = 3
    · obtain ⟨v0, hv0⟩ := h3star
      set Star := K.filter fun A => v0 ∈ A
      have hStar_sub : Star ⊆ K := Finset.filter_subset _ _
      have hrem1 : (K \ Star).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK4, hv0]
      obtain ⟨A0, hA0eq⟩ := Finset.card_eq_one.mp hrem1
      have hA0_mem : A0 ∈ K \ Star := hA0eq ▸ Finset.mem_singleton_self A0
      have hA0K : A0 ∈ K := (Finset.mem_sdiff.mp hA0_mem).1
      have hv0_A0 : v0 ∉ A0 := fun hm => (Finset.mem_sdiff.mp hA0_mem).2 (Finset.mem_filter.mpr ⟨hA0K, hm⟩)
      obtain ⟨S1, S2, S3, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hv0
      have hS1 : S1 ∈ Star := (hSeq ▸ by simp); have hS2 : S2 ∈ Star := (hSeq ▸ by simp); have hS3 : S3 ∈ Star := hSeq ▸ by simp
      have hS1K := hStar_sub hS1; have hS2K := hStar_sub hS2; have hS3K := hStar_sub hS3
      have hv01 := (Finset.mem_filter.mp hS1).2; have hv02 := (Finset.mem_filter.mp hS2).2; have hv03 := (Finset.mem_filter.mp hS3).2
      have hA0ne : A0 ≠ S1 ∧ A0 ≠ S2 ∧ A0 ≠ S3 := ⟨fun h => hv0_A0 (h ▸ hv01), fun h => hv0_A0 (h ▸ hv02), fun h => hv0_A0 (h ▸ hv03)⟩
      obtain ⟨x1, hx1⟩ := hKclq A0 hA0K S1 hS1K hA0ne.1
      obtain ⟨x2, hx2⟩ := hKclq A0 hA0K S2 hS2K hA0ne.2.1
      obtain ⟨x3, hx3⟩ := hKclq A0 hA0K S3 hS3K hA0ne.2.2
      have hx1A := (Finset.mem_inter.mp hx1).1; have hx1S := (Finset.mem_inter.mp hx1).2
      have hx2A := (Finset.mem_inter.mp hx2).1; have hx2S := (Finset.mem_inter.mp hx2).2
      have hx3A := (Finset.mem_inter.mp hx3).1; have hx3S := (Finset.mem_inter.mp hx3).2
      have hxv : x1 ≠ v0 ∧ x2 ≠ v0 ∧ x3 ≠ v0 := ⟨fun h => hv0_A0 (h ▸ hx1A), fun h => hv0_A0 (h ▸ hx2A), fun h => hv0_A0 (h ▸ hx3A)⟩
      have hdisjS : ∀ U ∈ Star, ∀ V ∈ Star, U ≠ V → Disjoint (U.erase v0) (V.erase v0) := fun U hU V hV hne => by
        rw [Finset.disjoint_left]; intro z hz1 hz2
        have hzv := Finset.ne_of_mem_erase hz1
        have h2 : ({v0, z} : Finset _) ⊆ U ∩ V := fun w hw => by
          rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨(Finset.mem_filter.mp hU).2, (Finset.mem_filter.mp hV).2⟩
          exact ⟨Finset.mem_of_mem_erase hz1, Finset.mem_of_mem_erase hz2⟩
        have hc := (Finset.card_le_card h2).trans (hlinKR U (Finset.mem_union_left _ (hStar_sub hU)) V (Finset.mem_union_left _ (hStar_sub hV)) hne)
        rw [Finset.card_pair hzv.symm] at hc; omega
      have hx12 : x1 ≠ x2 := fun h => Finset.disjoint_left.mp (hdisjS S1 hS1 S2 hS2 h12) (Finset.mem_erase.mpr ⟨hxv.1, hx1S⟩) (h ▸ Finset.mem_erase.mpr ⟨hxv.2.1, hx2S⟩)
      have hx13 : x1 ≠ x3 := fun h => Finset.disjoint_left.mp (hdisjS S1 hS1 S3 hS3 h13) (Finset.mem_erase.mpr ⟨hxv.1, hx1S⟩) (h ▸ Finset.mem_erase.mpr ⟨hxv.2.2, hx3S⟩)
      have hx23 : x2 ≠ x3 := fun h => Finset.disjoint_left.mp (hdisjS S2 hS2 S3 hS3 h23) (Finset.mem_erase.mpr ⟨hxv.2.1, hx2S⟩) (h ▸ Finset.mem_erase.mpr ⟨hxv.2.2, hx3S⟩)
      set Rx := R.filter fun D => v0 ∈ D
      set Rnx := R.filter fun D => v0 ∉ D
      -- Rx: any D in Rx meets A0, and CANNOT hit {x1, x2, x3} (else {v0, xi} in D cap Si!), so D hits A0 \ {x1, x2, x3}!
      have hRx_le : Rx.card ≤ A0.card - 3 := by
        have h := card_blocks_thru_hitting (fun a ha b hb => hlinR a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1)
          (x := v0) (Y := A0 \ {x1, x2, x3}) (by simp [hv0_A0]) (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => by
            have hDR := (Finset.mem_filter.mp hD).1; have hv0D := (Finset.mem_filter.mp hD).2
            obtain ⟨w, hw⟩ := hRmeet D hDR A0 hA0K
            have hwD := (Finset.mem_inter.mp hw).1; have hwA := (Finset.mem_inter.mp hw).2
            have hnotx : ∀ (S : Finset (Fin 13)) (hS : S ∈ Star) (xi : Fin 13), xi ∈ S → xi ≠ v0 → w ≠ xi := fun S hS xi hxiS hne hweq => by
              subst hweq
              have hDS : D ≠ S := fun h => Finset.disjoint_left.mp hKR (hStar_sub hS) (h ▸ hDR)
              have h2 : ({v0, w} : Finset _) ⊆ D ∩ S := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hv0D, (Finset.mem_filter.mp hS).2⟩; exact ⟨hwD, hxiS⟩
              have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) S (Finset.mem_union_left _ (hStar_sub hS)) hDS)
              rw [Finset.card_pair hne.symm] at hc; omega
            exact ⟨w, Finset.mem_inter.mpr ⟨hwD, Finset.mem_sdiff.mpr ⟨hwA, by simp [hnotx S1 hS1 x1 hx1S hxv.1, hnotx S2 hS2 x2 hx2S hxv.2.1, hnotx S3 hS3 x3 hx3S hxv.2.2]⟩⟩⟩)
        have hsub : ({x1, x2, x3} : Finset _) ⊆ A0 := fun w hw => by simp at hw; rcases hw with rfl | rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23] at h; exact h
      -- Rnx: every D in Rnx picks 1 from S1\{v0}, 1 from S2\{v0}, 1 from S3\{v0} AND cannot contain 2 of {x1, x2, x3} (else |D cap A0| >= 2!).
      -- Split Rnx by whether D hits x1, x2, x3, or none of {x1,x2,x3} (the last hits A0 \ {x1,x2,x3} AND S1\{v0,x1} AND S2\{v0,x2})!
      -- Even cleaner: EVERY D in Rnx contains at least TWO vertices from (S1\{v0,x1}) u (S2\{v0,x2}) u (S3\{v0,x3}) — specifically a pair from two of those three disjoint sets!
      set U1 := (S1.erase v0).erase x1
      set U2 := (S2.erase v0).erase x2
      set U3 := (S3.erase v0).erase x3
      have hU_card : U1.card = S1.card - 2 ∧ U2.card = S2.card - 2 ∧ U3.card = S3.card - 2 := by
        refine ⟨?_, ?_, ?_⟩
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.1, hx1S⟩), Finset.card_erase_of_mem hv01]; omega
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.2.1, hx2S⟩), Finset.card_erase_of_mem hv02]; omega
        · rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hxv.2.2, hx3S⟩), Finset.card_erase_of_mem hv03]; omega
      have hRnx_pair : ∀ D ∈ Rnx, ((D ∩ U1).Nonempty ∧ (D ∩ U2).Nonempty) ∨ ((D ∩ U1).Nonempty ∧ (D ∩ U3).Nonempty) ∨ ((D ∩ U2).Nonempty ∧ (D ∩ U3).Nonempty) := fun D hD => by
        have hDR := (Finset.mem_filter.mp hD).1; have hnv0 := (Finset.mem_filter.mp hD).2
        have hDA0 : D ≠ A0 := fun h => Finset.disjoint_left.mp hKR hA0K (h ▸ hDR)
        have hnot2 : ∀ (xi xj : Fin 13), xi ∈ A0 → xj ∈ A0 → xi ≠ xj → ¬ (xi ∈ D ∧ xj ∈ D) := fun xi xj hia hja hij ⟨hid, hjd⟩ => by
          have h2 : ({xi, xj} : Finset _) ⊆ D ∩ A0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hid, hia⟩; exact ⟨hjd, hja⟩
          have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A0 (Finset.mem_union_left _ hA0K) hDA0)
          rw [Finset.card_pair hij] at hc; omega
        have hhit_U : ∀ (S : Finset (Fin 13)) (hSK : S ∈ K) (xi : Fin 13), xi ∉ D → (D ∩ ((S.erase v0).erase xi)).Nonempty := fun S hSK xi hxiD => by
          obtain ⟨w, hw⟩ := hRmeet D hDR S hSK
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_erase.mpr ⟨fun h => hxiD (h ▸ (Finset.mem_inter.mp hw).1),
              Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩⟩⟩
        by_cases h1 : x1 ∈ D
        · have h2 : x2 ∉ D := fun hm => hnot2 x1 x2 hx1A hx2A hx12 ⟨h1, hm⟩
          have h3 : x3 ∉ D := fun hm => hnot2 x1 x3 hx1A hx3A hx13 ⟨h1, hm⟩
          exact Or.inr (Or.inr ⟨hhit_U S2 hS2K x2 h2, hhit_U S3 hS3K x3 h3⟩)
        · by_cases h2 : x2 ∈ D
          · have h3 : x3 ∉ D := fun hm => hnot2 x2 x3 hx2A hx3A hx23 ⟨h2, hm⟩
            exact Or.inr (Or.inl ⟨hhit_U S1 hS1K x1 h1, hhit_U S3 hS3K x3 h3⟩)
          · exact Or.inl ⟨hhit_U S1 hS1K x1 h1, hhit_U S2 hS2K x2 h2⟩
      set R12 := Rnx.filter fun D => (D ∩ U1).Nonempty ∧ (D ∩ U2).Nonempty
      set R13 := Rnx.filter fun D => (D ∩ U1).Nonempty ∧ (D ∩ U3).Nonempty
      set R23 := Rnx.filter fun D => (D ∩ U2).Nonempty ∧ (D ∩ U3).Nonempty
      have hRnx_sub : Rnx ⊆ R12 ∪ R13 ∪ R23 := fun D hD => by
        rcases hRnx_pair D hD with h | h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, h⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, h⟩))
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, h⟩)
      have h12_le : R12.card ≤ U1.card * U2.card := card_blocks_hitting_two_disj
        (fun a ha b hb => hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
        ((hdisjS S1 hS1 S2 hS2 h12).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        (fun D hD => (Finset.mem_filter.mp hD).2.1) (fun D hD => (Finset.mem_filter.mp hD).2.2)
      have h13_le : R13.card ≤ U1.card * U3.card := card_blocks_hitting_two_disj
        (fun a ha b hb => hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
        ((hdisjS S1 hS1 S3 hS3 h13).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        (fun D hD => (Finset.mem_filter.mp hD).2.1) (fun D hD => (Finset.mem_filter.mp hD).2.2)
      have h23_le : R23.card ≤ U2.card * U3.card := card_blocks_hitting_two_disj
        (fun a ha b hb => hlinR a (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).1 b (Finset.mem_filter.mp (Finset.mem_filter.mp hb).1).1)
        ((hdisjS S2 hS2 S3 hS3 h23).mono (Finset.erase_subset _ _) (Finset.erase_subset _ _))
        (fun D hD => (Finset.mem_filter.mp hD).2.1) (fun D hD => (Finset.mem_filter.mp hD).2.2)
      have hRnx_le : Rnx.card ≤ U1.card * U2.card + U1.card * U3.card + U2.card * U3.card :=
        (Finset.card_le_card hRnx_sub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_union_le _ _ |>.trans (Nat.add_le_add h12_le h13_le)) h23_le))
      have hsumR := Finset.card_filter_add_card_filter_not (s := R) (p := fun D => v0 ∈ D)
      change Rx.card + Rnx.card = R.card at hsumR
      -- At most one of {A0, S1, S2, S3} has card 4!
      -- If A0 has card 4: S1,S2,S3 all have card 3 -> U1=U2=U3=1 -> Rnx <= 3, Rx <= 1 -> R <= 4!
      -- If A0 has card 3: Rx = 0! And at most one of S1,S2,S3 has card 4 -> Wait: if S1 has card 4, U1=2, U2=U3=1 -> U1*U2 + U1*U3 + U2*U3 = 5?!
      -- WAIT: if S1 has card 4, Rx = 0 and ANY D in Rnx hitting x2 (so D in R13) uses {x2, u3} (1 pair!) —
      -- ONLY 3 pairs total: {x1, u2} (or {u2, u3}=1), {x2, u3} (1), {x3, u2} (1)!!
      -- AHA! Instead of U1xU2+U1xU3+U2xU3, when A0.card = 3, EVERY D in Rnx hits {x1, x2, x3} (A0 = {x1, x2, x3}!)!
      --   - D hits x1: hits U2 and U3 -> card <= U2 * U3!
      --   - D hits x2: hits U1 and U3 -> card <= U1 * U3... no, hits {x2} AND U3 -> card <= U3!
      --   - D hits x3: hits {x3} AND U2 -> card <= U2!
      --   Wait: if S1 has card 4 (U1=2, U2=1, U3=1):
      --     D hits x1: hits U2 (size 1) => <= 1!
      --     D hits x2: hits U3 (size 1) => <= 1!
      --     D hits x3: hits U2 (size 1) => <= 1!
      --   TOTAL Rnx <= 1 + 1 + 1 = 3!!
      rcases hsz34 A0 (Finset.mem_union_left _ hA0K) with hA03 | hA04
      · -- A0.card = 3 => A0 = {x1, x2, x3} and Rx.card = 0!
        have hRx0 : Rx.card = 0 := by omega
        have hA0eq3 : A0 = {x1, x2, x3} := (Finset.eq_of_subset_of_card_le (fun w hw => by
          simp at hw; rcases hw with rfl | rfl | rfl <;> assumption)
          (by rw [hA03, Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23])).symm
        set Dx1 := Rnx.filter fun D => x1 ∈ D
        set Dx2 := Rnx.filter fun D => x2 ∈ D
        set Dx3 := Rnx.filter fun D => x3 ∈ D
        have hRnx_u3 : Rnx ⊆ Dx1 ∪ Dx2 ∪ Dx3 := fun D hD => by
          obtain ⟨w, hw⟩ := hRmeet D (Finset.mem_filter.mp hD).1 A0 hA0K
          have hwA := (Finset.mem_inter.mp hw).2; rw [hA0eq3] at hwA; simp at hwA
          rcases hwA with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hD, (Finset.mem_inter.mp hw).1⟩))
          · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, (Finset.mem_inter.mp hw).1⟩))
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hD, (Finset.mem_inter.mp hw).1⟩)
        have hnot_x : ∀ (i j : Fin 13) (S : Finset (Fin 13)), i ∈ A0 → j ∈ A0 → i ≠ j → j ∈ S → S ∈ K →
            ∀ D ∈ Rnx, i ∈ D → (D ∩ ((S.erase v0).erase j)).Nonempty := fun i j S hia hja hij hjS hSK D hD hiD => by
          have hDR := (Finset.mem_filter.mp hD).1; have hnv0 := (Finset.mem_filter.mp hD).2
          have hDA0 : D ≠ A0 := fun h => Finset.disjoint_left.mp hKR hA0K (h ▸ hDR)
          have hnj : j ∉ D := fun hjD => by
            have h2 : ({i, j} : Finset _) ⊆ D ∩ A0 := fun w hw => by rw [Finset.mem_inter]; simp at hw; rcases hw with rfl | rfl; exact ⟨hiD, hia⟩; exact ⟨hjD, hja⟩
            have hc := (Finset.card_le_card h2).trans (hlinKR D (Finset.mem_union_right _ hDR) A0 (Finset.mem_union_left _ hA0K) hDA0)
            rw [Finset.card_pair hij] at hc; omega
          obtain ⟨w, hw⟩ := hRmeet D hDR S hSK
          exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
            Finset.mem_erase.mpr ⟨fun h => hnj (h ▸ (Finset.mem_inter.mp hw).1),
              Finset.mem_erase.mpr ⟨fun h => hnv0 (h ▸ (Finset.mem_inter.mp hw).1), (Finset.mem_inter.mp hw).2⟩⟩⟩⟩
        have hlinDx : ∀ (S : Finset (Finset (Fin 13))), S ⊆ Rnx → ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (a ∩ b).card ≤ 1 :=
          fun S hS a ha b hb => hlinR a (Finset.mem_filter.mp (hS ha)).1 b (Finset.mem_filter.mp (hS hb)).1
        have hDx1_le : Dx1.card ≤ min U2.card U3.card := Nat.le_min.mpr
          ⟨card_blocks_thru_hitting (hlinDx Dx1 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S1 hS1 S2 hS2 h12) (Finset.mem_erase.mpr ⟨hxv.1, hx1S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x1 x2 S2 hx1A hx2A hx12 hx2S hS2K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
           card_blocks_thru_hitting (hlinDx Dx1 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S1 hS1 S3 hS3 h13) (Finset.mem_erase.mpr ⟨hxv.1, hx1S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x1 x3 S3 hx1A hx3A hx13 hx3S hS3K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
        have hDx2_le : Dx2.card ≤ min U1.card U3.card := Nat.le_min.mpr
          ⟨card_blocks_thru_hitting (hlinDx Dx2 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S2 hS2 S1 hS1 h12.symm) (Finset.mem_erase.mpr ⟨hxv.2.1, hx2S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x2 x1 S1 hx2A hx1A hx12.symm hx1S hS1K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
           card_blocks_thru_hitting (hlinDx Dx2 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S2 hS2 S3 hS3 h23) (Finset.mem_erase.mpr ⟨hxv.2.1, hx2S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x2 x3 S3 hx2A hx3A hx23 hx3S hS3K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
        have hDx3_le : Dx3.card ≤ min U1.card U2.card := Nat.le_min.mpr
          ⟨card_blocks_thru_hitting (hlinDx Dx3 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S3 hS3 S1 hS1 h13.symm) (Finset.mem_erase.mpr ⟨hxv.2.2, hx3S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x3 x1 S1 hx3A hx1A hx13.symm hx1S hS1K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2),
           card_blocks_thru_hitting (hlinDx Dx3 (Finset.filter_subset _ _))
             (fun h => Finset.disjoint_left.mp (hdisjS S3 hS3 S2 hS2 h23.symm) (Finset.mem_erase.mpr ⟨hxv.2.2, hx3S⟩) (Finset.mem_of_mem_erase h))
             (fun D hD => (Finset.mem_filter.mp hD).2) (fun D hD => hnot_x x3 x2 S2 hx3A hx2A hx23.symm hx2S hS2K D (Finset.mem_filter.mp hD).1 (Finset.mem_filter.mp hD).2)⟩
        have hS_sum : S1.card + S2.card + S3.card ≤ 10 := by
          rcases hsz34 S1 (Finset.mem_union_left _ hS1K) with a1 | a1 <;> rcases hsz34 S2 (Finset.mem_union_left _ hS2K) with a2 | a2 <;> rcases hsz34 S3 (Finset.mem_union_left _ hS3K) with a3 | a3
          · omega
          · omega
          · omega
          · exfalso; have h2 := Finset.card_le_card (show ({S2, S3} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K, a2⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS3K, a3⟩); rw [Finset.card_pair h23] at h2; omega
          · omega
          · exfalso; have h2 := Finset.card_le_card (show ({S1, S3} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K, a1⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS3K, a3⟩); rw [Finset.card_pair h13] at h2; omega
          · exfalso; have h2 := Finset.card_le_card (show ({S1, S2} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K, a1⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K, a2⟩); rw [Finset.card_pair h12] at h2; omega
          · exfalso; have h2 := Finset.card_le_card (show ({S1, S2} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS1K, a1⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hS2K, a2⟩); rw [Finset.card_pair h12] at h2; omega
        have hRnx3 : Rnx.card ≤ 3 := by
          have hc := (Finset.card_le_card hRnx_u3).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
          omega
        omega
      · -- A0.card = 4 => S1, S2, S3 all have card 3 => U1=U2=U3=1 => Rnx <= 3, Rx <= 1 => R <= 4!
        have hS3all : S1.card = 3 ∧ S2.card = 3 ∧ S3.card = 3 := by
          have hnot4 : ∀ S ∈ Star, S.card = 3 := fun S hS => by
            rcases hsz34 S (Finset.mem_union_left _ (hStar_sub hS)) with h3 | h4
            · exact h3
            · exfalso
              have hSA : S ≠ A0 := fun h => hv0_A0 (h ▸ (Finset.mem_filter.mp hS).2)
              have h2 := Finset.card_le_card (show ({S, A0} : Finset _) ⊆ (K ∪ R).filter fun X => X.card = 4 from fun X hX => by
                simp at hX; rcases hX with rfl | rfl; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (hStar_sub hS), h4⟩; exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hA0K, hA04⟩)
              rw [Finset.card_pair hSA] at h2; omega
          exact ⟨hnot4 S1 hS1, hnot4 S2 hS2, hnot4 S3 hS3⟩
        rw [hU_card.1, hU_card.2.1, hU_card.2.2, hS3all.1, hS3all.2.1, hS3all.2.2] at hRnx_le
        omega
    · -- Case 3: max deg in K <= 2 (complete quadrilateral: 6 distinct intersection points on 4 blocks!)
      -- Actually: pick ANY 3 blocks K' = K.erase D0 (a non-star K3!), apply K3_join_bound? Wait K3_join_bound gives |R u {D0}| <= 5 => |R| <= 4!!
      -- OH!! MY!! GOD!! ONE LINE!!
      -- If max deg in K <= 2, then K' = K.erase D0 is a NON-STAR K3, and EVERY block in insert D0 R meets all 3 blocks of K'!
      --Wait: K3_join_bound gave R.card <= 5 for non-star K3! Since D0 in insert D0 R, (insert D0 R).card = R.card + 1 <= 5 => R.card <= 4!!
      obtain ⟨D0, hD0K⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
      set K' := K.erase D0
      set R' := insert D0 R
      have hK'3 : K'.card = 3 := by rw [Finset.card_erase_of_mem hD0K, hK4]
      have hKR' : Disjoint K' R' := by
        rw [Finset.disjoint_left]; intro X hX hX'
        rcases Finset.mem_insert.mp hX' with rfl | hXR
        · exact Finset.ne_of_mem_erase hX rfl
        · exact Finset.disjoint_left.mp hKR (Finset.mem_of_mem_erase hX) hXR
      have hu_eq : K' ∪ R' = K ∪ R := by
        ext X; simp only [K', R', Finset.mem_union, Finset.mem_erase, Finset.mem_insert]
        constructor
        · rintro (⟨_, h⟩ | rfl | h); exact Or.inl h; exact Or.inl hD0K; exact Or.inr h
        · rintro (h | h)
          · by_cases hX : X = D0; exact Or.inr (Or.inl hX); exact Or.inl ⟨hX, h⟩
          · exact Or.inr (Or.inr h)
      have hK'nonstar : ¬ ∃ v0 : Fin 13, (K'.filter fun A => v0 ∈ A).card = 3 := fun ⟨v0, hv0⟩ => by
        have hle : (K'.filter fun A => v0 ∈ A).card ≤ (K.filter fun A => v0 ∈ A).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset _ _))
        have hle4 : (K.filter fun A => v0 ∈ A).card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ _)).trans (by omega)
        have hne3 : (K.filter fun A => v0 ∈ A).card ≠ 3 := fun h => h3star ⟨v0, h⟩
        have hne4 : (K.filter fun A => v0 ∈ A).card ≠ 4 := fun h => h4star ⟨v0, h⟩
        omega
      have hD0notR : D0 ∉ R := fun h => Finset.disjoint_left.mp hKR hD0K h
      have h5 := (K3_join_bound L hlin hW12 K' R' ((Finset.erase_subset _ _).trans hKsub)
        (Finset.insert_subset (hKsub hD0K) hRsub) hKR' hK'3
        (fun A hA B hB => hKclq A (Finset.mem_of_mem_erase hA) B (Finset.mem_of_mem_erase hB))
        (fun C hC A hA => by
          rcases Finset.mem_insert.mp hC with hCD | hCR
          · rw [hCD]; exact hKclq D0 hD0K A (Finset.mem_of_mem_erase hA) (Finset.ne_of_mem_erase hA).symm
          · exact hRmeet C hCR A (Finset.mem_of_mem_erase hA))
        (hu_eq.symm ▸ hsz34) (hu_eq.symm ▸ h4le1)).2.2 hK'nonstar
      rw [Finset.card_insert_of_notMem hD0notR] at h5; omega


private lemma subset_Wset_of_mem_L3 (L : Finset (Finset (Fin 13))) {B : Finset (Fin 13)} (hB : B ∈ L3 L) :
    B ⊆ Wset L := fun _ hv => Finset.mem_biUnion.mpr ⟨B, hB, hv⟩


-- Geometric Lemma 4: no_K5_join_3K1
private lemma no_K5_join_3K1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12)
    (K T : Finset (Finset (Fin 13))) (hKsub : K ⊆ L3 L) (hTsub : T ⊆ L3 L) (hKT : Disjoint K T)
    (hK5 : K.card = 5) (hT3 : T.card = 3)
    (hKclq : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty)
    (hTdisj : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint X Y)
    (hmeet : ∀ A ∈ K, ∀ X ∈ T, (A ∩ X).Nonempty)
    (hsz34 : ∀ B ∈ K ∪ T, B.card = 3 ∨ B.card = 4)
    (h4le1 : ((K ∪ T).filter fun B => B.card = 4).card ≤ 1) : False := by
  have hlinKT : ∀ a ∈ K ∪ T, ∀ b ∈ K ∪ T, a ≠ b → (a ∩ b).card ≤ 1 := fun a ha b hb =>
    hlin a (Finset.mem_filter.mp (Finset.union_subset hKsub hTsub ha)).1 b (Finset.mem_filter.mp (Finset.union_subset hKsub hTsub hb)).1
  obtain ⟨T1, T2, T3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
  have hT1 : T1 ∈ T := hTeq ▸ by simp
  have hT2 : T2 ∈ T := hTeq ▸ by simp
  have hT3' : T3 ∈ T := hTeq ▸ by simp
  set U := T.biUnion id
  have hAU_ge3 : ∀ A ∈ K, 3 ≤ (A ∩ U).card := fun A hAK => by
    obtain ⟨x1, hx1⟩ := hmeet A hAK T1 hT1; obtain ⟨x2, hx2⟩ := hmeet A hAK T2 hT2; obtain ⟨x3, hx3⟩ := hmeet A hAK T3 hT3'
    have h12' : x1 ≠ x2 := fun h => Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) (Finset.mem_inter.mp hx1).2 (h ▸ (Finset.mem_inter.mp hx2).2)
    have h13' : x1 ≠ x3 := fun h => Finset.disjoint_left.mp (hTdisj T1 hT1 T3 hT3' h13) (Finset.mem_inter.mp hx1).2 (h ▸ (Finset.mem_inter.mp hx3).2)
    have h23' : x2 ≠ x3 := fun h => Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) (Finset.mem_inter.mp hx2).2 (h ▸ (Finset.mem_inter.mp hx3).2)
    have hsub : ({x1, x2, x3} : Finset _) ⊆ A ∩ U := fun w hw => by
      simp at hw; rcases hw with rfl | rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx1).1, Finset.mem_biUnion.mpr ⟨T1, hT1, (Finset.mem_inter.mp hx1).2⟩⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx2).1, Finset.mem_biUnion.mpr ⟨T2, hT2, (Finset.mem_inter.mp hx2).2⟩⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx3).1, Finset.mem_biUnion.mpr ⟨T3, hT3', (Finset.mem_inter.mp hx3).2⟩⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem (by simp [h12', h13']), Finset.card_pair h23'] at hc; exact hc
  have hmeetU : ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B ∩ U).Nonempty := fun A hA B hB hne => by
    obtain ⟨z, hz⟩ := hKclq A hA B hB hne
    have hzA := (Finset.mem_inter.mp hz).1; have hzB := (Finset.mem_inter.mp hz).2
    by_cases hzU : z ∈ U
    · exact ⟨z, Finset.mem_inter.mpr ⟨hz, hzU⟩⟩
    · exfalso
      have hA4 : A.card = 4 := by
        have hsub : insert z (A ∩ U) ⊆ A := Finset.insert_subset hzA Finset.inter_subset_left
        have hnot : z ∉ A ∩ U := fun h => hzU (Finset.mem_inter.mp h).2
        have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at hc
        have := hAU_ge3 A hA; rcases hsz34 A (Finset.mem_union_left _ hA) with h3 | h4 <;> omega
      have hB4 : B.card = 4 := by
        have hsub : insert z (B ∩ U) ⊆ B := Finset.insert_subset hzB Finset.inter_subset_left
        have hnot : z ∉ B ∩ U := fun h => hzU (Finset.mem_inter.mp h).2
        have hc := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hnot] at hc
        have := hAU_ge3 B hB; rcases hsz34 B (Finset.mem_union_left _ hB) with h3 | h4 <;> omega
      have h2 := Finset.card_le_card (show ({A, B} : Finset _) ⊆ (K ∪ T).filter fun X => X.card = 4 from fun X hX => by
        simp at hX; rcases hX with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hA, hA4⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hB, hB4⟩)
      rw [Finset.card_pair hne] at h2; omega
  let dK (v : Fin 13) : ℕ := (K.filter fun A => v ∈ A).card
  have hdK_le2 : ∀ v ∈ U, dK v ≤ 2 := fun v hvU => by
    by_contra hgt
    have hge3 : 3 ≤ dK v := by omega
    obtain ⟨X0, hX0T, hvX0⟩ := Finset.mem_biUnion.mp hvU
    have hremT : (T.erase X0).card = 2 := by rw [Finset.card_erase_of_mem hX0T, hT3]
    obtain ⟨X1, X2, hX12, hTeq'⟩ := Finset.card_eq_two.mp hremT
    have hX1e : X1 ∈ T.erase X0 := by rw [hTeq']; simp
    have hX2e : X2 ∈ T.erase X0 := by rw [hTeq']; simp
    have hX1T : X1 ∈ T := Finset.mem_of_mem_erase hX1e
    have hX2T : X2 ∈ T := Finset.mem_of_mem_erase hX2e
    have hX10 : X1 ≠ X0 := Finset.ne_of_mem_erase hX1e
    have hX20 : X2 ≠ X0 := Finset.ne_of_mem_erase hX2e
    have hv_notX1 : v ∉ X1 := fun h => Finset.disjoint_left.mp (hTdisj X0 hX0T X1 hX1T hX10.symm) hvX0 h
    have hv_notX2 : v ∉ X2 := fun h => Finset.disjoint_left.mp (hTdisj X0 hX0T X2 hX2T hX20.symm) hvX0 h
    have hdK3 : dK v = 3 := by
      by_contra hne3
      have hge4 : 4 ≤ dK v := by omega
      have hX_ge4 : ∀ X ∈ T, v ∉ X → X.card = 4 := fun X hXT hvX => by
        have h := block_card_ge_of_hits_star (K := insert X K)
          (fun a ha b hb => hlinKT a (by simp at ha; rcases ha with rfl | h; exact Finset.mem_union_right _ hXT; exact Finset.mem_union_left _ h)
            b (by simp at hb; rcases hb with rfl | h; exact Finset.mem_union_right _ hXT; exact Finset.mem_union_left _ h))
          (Finset.mem_insert_self X K) hvX
          (fun A hA hvA => by simp at hA; rcases hA with rfl | hA; exact (hvX hvA).elim; exact hmeet A hA X hXT)
        have hfeq : (insert X K).filter (fun A => v ∈ A) = K.filter (fun A => v ∈ A) := by
          ext A; simp only [Finset.mem_filter, Finset.mem_insert]; constructor
          · rintro ⟨rfl | hA, hvA⟩; exact (hvX hvA).elim; exact ⟨hA, hvA⟩
          · rintro ⟨hA, hvA⟩; exact ⟨Or.inr hA, hvA⟩
        rw [hfeq] at h; change dK v ≤ X.card at h; rcases hsz34 X (Finset.mem_union_right _ hXT) with h3 | h4 <;> omega
      have h2 := Finset.card_le_card (show ({X1, X2} : Finset _) ⊆ (K ∪ T).filter fun X => X.card = 4 from fun X hX => by
        simp at hX; rcases hX with hX | hX
        · rw [hX]; exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hX1T, hX_ge4 X1 hX1T hv_notX1⟩
        · rw [hX]; exact Finset.mem_filter.mpr ⟨Finset.mem_union_right _ hX2T, hX_ge4 X2 hX2T hv_notX2⟩)
      rw [Finset.card_pair hX12] at h2; omega
    set Star := K.filter fun A => v ∈ A
    set Rest := K \ Star
    have hStar_sub : Star ⊆ K := Finset.filter_subset _ _
    have hRest2 : Rest.card = 2 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hStar_sub, hK5]; exact by change 5 - dK v = 2; omega
    have hRest4 : ∀ B ∈ Rest, B.card = 4 := fun B hBR => by
      have hBK := (Finset.mem_sdiff.mp hBR).1
      have hvB : v ∉ B := fun h => (Finset.mem_sdiff.mp hBR).2 (Finset.mem_filter.mpr ⟨hBK, h⟩)
      obtain ⟨w0, hw0⟩ := hmeet B hBK X0 hX0T
      have hw0B := (Finset.mem_inter.mp hw0).1; have hw0X0 := (Finset.mem_inter.mp hw0).2
      have hw0v : w0 ≠ v := fun h => hvB (h ▸ hw0B)
      have hw0_notS : ∀ S ∈ Star, w0 ∉ S := fun S hS hw0S => by
        have hSX0 : S ≠ X0 := fun h => Finset.disjoint_left.mp hKT (hStar_sub hS) (h ▸ hX0T)
        have h2 : ({v, w0} : Finset _) ⊆ S ∩ X0 := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨(Finset.mem_filter.mp hS).2, hvX0⟩; exact ⟨hw0S, hw0X0⟩
        have hc := (Finset.card_le_card h2).trans (hlinKT S (Finset.mem_union_left _ (hStar_sub hS)) X0 (Finset.mem_union_right _ hX0T) hSX0)
        rw [Finset.card_pair hw0v.symm] at hc; omega
      have h3 : 3 ≤ (B.erase w0).card := by
        have hpick : ∀ S ∈ Star, ∃ z ∈ B.erase w0, z ∈ S := fun S hS => by
          obtain ⟨z, hz⟩ := hKclq B hBK S (hStar_sub hS) (fun h => hvB (h ▸ (Finset.mem_filter.mp hS).2))
          exact ⟨z, Finset.mem_erase.mpr ⟨fun h => hw0_notS S hS (h ▸ (Finset.mem_inter.mp hz).2), (Finset.mem_inter.mp hz).1⟩, (Finset.mem_inter.mp hz).2⟩
        let g : Finset (Fin 13) → Fin 13 := fun S => if h : S ∈ Star then Classical.choose (hpick S h) else v
        have hc : Star.card ≤ (B.erase w0).card := Finset.card_le_card_of_injOn g (fun S hS => by rw [Finset.mem_coe] at hS ⊢; dsimp only [g]; rw [dif_pos hS]; exact (Classical.choose_spec (hpick S hS)).1)
          (fun S1 h1 S2 h2 heq => by
            rw [Finset.mem_coe] at h1 h2
            dsimp only [g] at heq; rw [dif_pos h1, dif_pos h2] at heq
            set z := Classical.choose (hpick S1 h1)
            have hz1 := (Classical.choose_spec (hpick S1 h1)).2
            have hz2 := heq ▸ (Classical.choose_spec (hpick S2 h2)).2
            have hzB := Finset.mem_of_mem_erase (Classical.choose_spec (hpick S1 h1)).1
            have hzv : z ≠ v := fun h => hvB (h ▸ hzB)
            by_contra hne
            have h2s : ({v, z} : Finset _) ⊆ S1 ∩ S2 := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩; exact ⟨hz1, hz2⟩
            have hc' := (Finset.card_le_card h2s).trans (hlinKT S1 (Finset.mem_union_left _ (hStar_sub h1)) S2 (Finset.mem_union_left _ (hStar_sub h2)) hne)
            rw [Finset.card_pair hzv.symm] at hc'; omega)
        change dK v ≤ (B.erase w0).card at hc; omega
      rw [Finset.card_erase_of_mem hw0B] at h3
      rcases hsz34 B (Finset.mem_union_left _ hBK) with h3' | h4 <;> omega
    have hsub4 : Rest ⊆ (K ∪ T).filter fun X => X.card = 4 := fun B hB =>
      Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hB).1, hRest4 B hB⟩
    have hc := (Finset.card_le_card hsub4).trans h4le1; omega
  have hsum_dd : ∑ v ∈ U, dK v * (dK v - 1) = 20 := by
    have h4 : ∀ A ∈ K, ∑ v ∈ A ∩ U, (dK v - 1) = 4 := fun A hAK => by
      have hdj : ((A ∩ U : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint (fun v => (K.erase A).filter fun B => v ∈ B) := by
        intro v1 h1 v2 h2 hne
        rw [Finset.mem_coe] at h1 h2
        rw [Function.onFun, Finset.disjoint_left]; intro B hB1 hB2
        have hBK := Finset.mem_of_mem_erase (Finset.mem_filter.mp hB1).1
        have hBA := Finset.ne_of_mem_erase (Finset.mem_filter.mp hB1).1
        have h2s : ({v1, v2} : Finset _) ⊆ B ∩ A := fun u hu => by
          rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
          · exact ⟨(Finset.mem_filter.mp hB1).2, (Finset.mem_inter.mp h1).1⟩
          · exact ⟨(Finset.mem_filter.mp hB2).2, (Finset.mem_inter.mp h2).1⟩
        have hc := (Finset.card_le_card h2s).trans (hlinKT B (Finset.mem_union_left _ hBK) A (Finset.mem_union_left _ hAK) hBA)
        rw [Finset.card_pair hne] at hc; omega
      have hu : (A ∩ U).biUnion (fun v => (K.erase A).filter fun B => v ∈ B) = K.erase A := by
        ext B; simp only [Finset.mem_biUnion, Finset.mem_filter]
        constructor
        · rintro ⟨_, _, hB, _⟩; exact hB
        · intro hB
          obtain ⟨z, hz⟩ := hmeetU B (Finset.mem_of_mem_erase hB) A hAK (Finset.ne_of_mem_erase hB)
          exact ⟨z, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2, (Finset.mem_inter.mp hz).2⟩,
            hB, (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1⟩
      have hc := Finset.card_biUnion hdj
      rw [hu, Finset.card_erase_of_mem hAK, hK5] at hc
      rw [show (4 : ℕ) = 5 - 1 from rfl, hc]
      refine Finset.sum_congr rfl fun v hv => ?_
      have hfeq : (K.erase A).filter (fun B => v ∈ B) = (K.filter fun B => v ∈ B).erase A := by
        ext B; simp only [Finset.mem_filter, Finset.mem_erase]; tauto
      rw [hfeq, Finset.card_erase_of_mem (Finset.mem_filter.mpr ⟨hAK, (Finset.mem_inter.mp hv).1⟩)]
    calc ∑ v ∈ U, dK v * (dK v - 1)
        = ∑ v ∈ U, ∑ A ∈ K, (if v ∈ A then dK v - 1 else 0) :=
            Finset.sum_congr rfl fun v _ => by rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = ∑ A ∈ K, ∑ v ∈ U, (if v ∈ A then dK v - 1 else 0) := Finset.sum_comm
      _ = ∑ A ∈ K, ∑ v ∈ A ∩ U, (dK v - 1) := Finset.sum_congr rfl fun A _ => by
            rw [← Finset.sum_filter]; congr 1; ext v; simp only [Finset.mem_filter, Finset.mem_inter]; tauto
      _ = ∑ _A ∈ K, 4 := Finset.sum_congr rfl h4
      _ = 20 := by rw [Finset.sum_const, smul_eq_mul, hK5]
  have hle_sum : ∑ v ∈ U, dK v * (dK v - 1) ≤ ∑ v ∈ U, dK v :=
    Finset.sum_le_sum fun v hv => by have := hdK_le2 v hv; interval_cases (dK v) <;> decide
  have hsum_le16 : ∑ v ∈ U, dK v ≤ 16 := by
    have h1 : ∑ v ∈ U, dK v = ∑ A ∈ K, (A ∩ U).card := by
      calc ∑ v ∈ U, dK v = ∑ v ∈ U, ∑ A ∈ K, (if v ∈ A then 1 else 0) := Finset.sum_congr rfl fun v _ => by rw [← Finset.card_filter]
        _ = ∑ A ∈ K, ∑ v ∈ U, (if v ∈ A then 1 else 0) := Finset.sum_comm
        _ = ∑ A ∈ K, (A ∩ U).card := Finset.sum_congr rfl fun A _ => by rw [← Finset.card_filter]; congr 1; ext v; simp [and_comm]
    have h2 : ∑ A ∈ K, (A ∩ U).card ≤ ∑ A ∈ K, A.card := Finset.sum_le_sum fun A _ => Finset.card_le_card Finset.inter_subset_left
    have h3 : ∑ A ∈ K, A.card ≤ 16 := by
      have hK_le : ∑ A ∈ K, A.card = ∑ A ∈ K, (3 + if A.card = 4 then 1 else 0) :=
        Finset.sum_congr rfl fun A hA => by rcases hsz34 A (Finset.mem_union_left _ hA) with h | h <;> simp [h]
      rw [hK_le, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, hK5, ← Finset.card_filter]
      have hsub : (K.filter fun A => A.card = 4) ⊆ (K ∪ T).filter fun A => A.card = 4 := Finset.filter_subset_filter _ Finset.subset_union_left
      have := (Finset.card_le_card hsub).trans h4le1; omega
    omega
  omega

-- Helper on Fin 5:
private lemma fin5_c5_color_obstruction : ∀ (f : Fin 5 → Fin 3),
    (∀ i : Fin 5, f i ≠ f (i + 1)) →
    ∃ (c_sing c_dup : Fin 3) (i0 : Fin 5),
      c_sing ≠ c_dup ∧ f i0 = c_dup ∧ f (i0 + 2) = c_dup ∧ f (i0 + 1) ≠ c_sing := by
  intro f hf
  have hfin : ∀ a b c d e : Fin 3, a ≠ b → b ≠ c → c ≠ d → d ≠ e → e ≠ a →
      (a ≠ b ∧ b = d ∧ c ≠ a) ∨
      (b ≠ c ∧ c = e ∧ d ≠ b) ∨
      (c ≠ d ∧ d = a ∧ e ≠ c) ∨
      (d ≠ e ∧ e = b ∧ a ≠ d) ∨
      (e ≠ a ∧ a = c ∧ b ≠ e) := by decide
  have h := hfin (f 0) (f 1) (f 2) (f 3) (f 4) (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
  cases h with
  | inl h => exact ⟨f 0, f 1, 1, h.1, rfl, h.2.1.symm, h.2.2⟩
  | inr h => cases h with
    | inl h => exact ⟨f 1, f 2, 2, h.1, rfl, h.2.1.symm, h.2.2⟩
    | inr h => cases h with
      | inl h => exact ⟨f 2, f 3, 3, h.1, rfl, h.2.1.symm, h.2.2⟩
      | inr h => cases h with
        | inl h => exact ⟨f 3, f 4, 4, h.1, rfl, h.2.1.symm, h.2.2⟩
        | inr h => exact ⟨f 4, f 0, 0, h.1, rfl, h.2.1.symm, h.2.2⟩

private lemma fin5_c5_hits_all3 : ∀ (f : Fin 5 → Fin 3),
    (∀ i : Fin 5, f i ≠ f (i + 1)) →
    ∀ c : Fin 3, ∃ i : Fin 5, f i = c := by
  intro f hf c
  have hfin : ∀ a b c' d e x : Fin 3, a ≠ b → b ≠ c' → c' ≠ d → d ≠ e → e ≠ a →
      a = x ∨ b = x ∨ c' = x ∨ d = x ∨ e = x := by decide
  have h := hfin (f 0) (f 1) (f 2) (f 3) (f 4) c (hf 0) (hf 1) (hf 2) (hf 3) (hf 4)
  cases h with
  | inl h => exact ⟨0, h⟩
  | inr h => cases h with
    | inl h => exact ⟨1, h⟩
    | inr h => cases h with
      | inl h => exact ⟨2, h⟩
      | inr h => cases h with
        | inl h => exact ⟨3, h⟩
        | inr h => exact ⟨4, h⟩

-- Geometric Lemma 5: no_C5_join_C5_join_K1 (all 11 blocks have card 3!)
private lemma no_C5_join_C5_join_K1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (A : Finset (Fin 13)) (hAL : A ∈ L3 L) (hA3 : A.card = 3)
    (C1 C2 : Fin 5 → Finset (Fin 13))
    (hC1L : ∀ i, C1 i ∈ L3 L) (hC2L : ∀ i, C2 i ∈ L3 L)
    (hC1_3 : ∀ i, (C1 i).card = 3) (hC2_3 : ∀ i, (C2 i).card = 3)
    (hC1_disj : ∀ i : Fin 5, Disjoint (C1 i) (C1 (i + 1)))
    (hC2_disj : ∀ i : Fin 5, Disjoint (C2 i) (C2 (i + 1)))
    (hC1_inj : Function.Injective C1)
    (hC1_neA : ∀ i, C1 i ≠ A) (hC2_neA : ∀ i, C2 i ≠ A)
    (hC1_meetA : ∀ i, (C1 i ∩ A).Nonempty) (hC2_meetA : ∀ i, (C2 i ∩ A).Nonempty)
    (hC12_meet : ∀ i j, (C1 i ∩ C2 j).Nonempty) : False := by
  obtain ⟨a0, a1, a2, h01, h02, h12, hAeq⟩ := Finset.card_eq_three.mp hA3
  let pt : Fin 3 → Fin 13 := ![a0, a1, a2]
  have hpt_inj : Function.Injective pt := by
    intro x y hxy; fin_cases x <;> fin_cases y <;> simp [pt] at hxy ⊢
    all_goals first | exact (h01 hxy).elim | exact (h02 hxy).elim | exact (h12 hxy).elim | exact (h01 hxy.symm).elim | exact (h02 hxy.symm).elim | exact (h12 hxy.symm).elim
  have hpt_mem : ∀ c : Fin 3, pt c ∈ A := fun c => by fin_cases c <;> simp [pt, hAeq]
  have hA_pt : ∀ v ∈ A, ∃ c : Fin 3, pt c = v := fun v hv => by
    rw [hAeq] at hv; simp at hv; rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  -- Define f1, f2 : Fin 5 -> Fin 3 picking the unique point of A in C1 i and C2 j!
  have hpick1 : ∀ i : Fin 5, ∃ c : Fin 3, pt c ∈ C1 i := fun i => by
    obtain ⟨v, hv⟩ := hC1_meetA i; obtain ⟨c, rfl⟩ := hA_pt v (Finset.mem_inter.mp hv).2
    exact ⟨c, (Finset.mem_inter.mp hv).1⟩
  have hpick2 : ∀ j : Fin 5, ∃ c : Fin 3, pt c ∈ C2 j := fun j => by
    obtain ⟨v, hv⟩ := hC2_meetA j; obtain ⟨c, rfl⟩ := hA_pt v (Finset.mem_inter.mp hv).2
    exact ⟨c, (Finset.mem_inter.mp hv).1⟩
  let f1 : Fin 5 → Fin 3 := fun i => Classical.choose (hpick1 i)
  let f2 : Fin 5 → Fin 3 := fun j => Classical.choose (hpick2 j)
  have hf1_mem : ∀ i, pt (f1 i) ∈ C1 i := fun i => Classical.choose_spec (hpick1 i)
  have hf2_mem : ∀ j, pt (f2 j) ∈ C2 j := fun j => Classical.choose_spec (hpick2 j)
  have hf1_adj : ∀ i : Fin 5, f1 i ≠ f1 (i + 1) := fun i h =>
    Finset.disjoint_left.mp (hC1_disj i) (hf1_mem i) (h ▸ hf1_mem (i + 1))
  have hf2_adj : ∀ j : Fin 5, f2 j ≠ f2 (j + 1) := fun j h =>
    Finset.disjoint_left.mp (hC2_disj j) (hf2_mem j) (h ▸ hf2_mem (j + 1))
  -- Also uniqueness of intersection with A: if pt c in C1 i, then c = f1 i!
  have hf1_uniq : ∀ i c, pt c ∈ C1 i → c = f1 i := fun i c hc => by
    by_contra hne
    have h2 : ({pt c, pt (f1 i)} : Finset _) ⊆ C1 i ∩ A := fun u hu => by
      rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
      · exact ⟨hc, hpt_mem c⟩
      · exact ⟨hf1_mem i, hpt_mem (f1 i)⟩
    have hc' := (Finset.card_le_card h2).trans (hlin (C1 i) (Finset.mem_filter.mp (hC1L i)).1 A (Finset.mem_filter.mp hAL).1 (hC1_neA i))
    rw [Finset.card_pair (fun heq => hne (hpt_inj heq))] at hc'; omega
  have hf2_uniq : ∀ j c, pt c ∈ C2 j → c = f2 j := fun j c hc => by
    by_contra hne
    have h2 : ({pt c, pt (f2 j)} : Finset _) ⊆ C2 j ∩ A := fun u hu => by
      rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
      · exact ⟨hc, hpt_mem c⟩
      · exact ⟨hf2_mem j, hpt_mem (f2 j)⟩
    have hc' := (Finset.card_le_card h2).trans (hlin (C2 j) (Finset.mem_filter.mp (hC2L j)).1 A (Finset.mem_filter.mp hAL).1 (hC2_neA j))
    rw [Finset.card_pair (fun heq => hne (hpt_inj heq))] at hc'; omega
  -- Apply fin5_c5_color_obstruction to f1 and fin5_c5_hits_all3 to f2!
  obtain ⟨c_sing, c_dup, i0, hsd, hi0, hi2, hi1_ne⟩ := fin5_c5_color_obstruction f1 hf1_adj
  obtain ⟨j0, hj0⟩ := fin5_c5_hits_all3 f2 hf2_adj c_sing
  -- B := C2 j0 contains z := pt c_sing, meets C1 i0 at p, meets C1 (i0+2) at q!
  set B := C2 j0
  set z := pt c_sing
  have hzB : z ∈ B := by dsimp only [z, B]; rw [← hj0]; exact hf2_mem j0
  obtain ⟨p, hp⟩ := hC12_meet i0 j0
  obtain ⟨q, hq⟩ := hC12_meet (i0 + 2) j0
  have hp1 : p ∈ C1 i0 := (Finset.mem_inter.mp hp).1; have hpB : p ∈ B := (Finset.mem_inter.mp hp).2
  have hq1 : q ∈ C1 (i0 + 2) := (Finset.mem_inter.mp hq).1; have hqB : q ∈ B := (Finset.mem_inter.mp hq).2
  have hpz : p ≠ z := fun h => hsd ((hf1_uniq i0 c_sing (by dsimp only [z] at h; rw [← h]; exact hp1)).trans hi0)
  have hqz : q ≠ z := fun h => hsd ((hf1_uniq (i0 + 2) c_sing (by dsimp only [z] at h; rw [← h]; exact hq1)).trans hi2)
  have hpq : p ≠ q := fun h => by
    have hne : C1 i0 ≠ C1 (i0 + 2) := fun heq => by
      have h02' : i0 = i0 + 2 := hC1_inj heq
      fin_cases i0 <;> simp at h02'
    have hp_ne_dup : p ≠ pt c_dup := fun heq => hsd.symm (hf2_uniq j0 c_dup (heq ▸ hpB) |>.trans hj0)
    have h2 : ({p, pt c_dup} : Finset _) ⊆ C1 i0 ∩ C1 (i0 + 2) := fun u hu => by
      rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
      · exact ⟨hp1, h ▸ hq1⟩
      · exact ⟨hi0 ▸ hf1_mem i0, hi2 ▸ hf1_mem (i0 + 2)⟩
    have hc := (Finset.card_le_card h2).trans (hlin (C1 i0) (Finset.mem_filter.mp (hC1L i0)).1 (C1 (i0 + 2)) (Finset.mem_filter.mp (hC1L (i0 + 2))).1 hne)
    rw [Finset.card_pair hp_ne_dup] at hc; omega
  -- So B = {z, p, q}!
  have hBeq : B = {z, p, q} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => by
      simp at hu; rcases hu with rfl | rfl | rfl; exact hzB; exact hpB; exact hqB) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hpz.symm, hqz.symm]), Finset.card_pair hpq, hC2_3 j0]
  -- Now B must meet C1 (i0 + 1), which is disjoint from C1 i0 (so p not in it) and from C1 (i0 + 2) (so q not in it)!
  obtain ⟨w, hw⟩ := hC12_meet (i0 + 1) j0
  have hw1 : w ∈ C1 (i0 + 1) := (Finset.mem_inter.mp hw).1
  have hwB : w ∈ B := (Finset.mem_inter.mp hw).2
  rw [hBeq] at hwB; simp at hwB
  rcases hwB with rfl | rfl | rfl
  · exact hi1_ne (hf1_uniq (i0 + 1) c_sing hw1).symm
  · exact Finset.disjoint_left.mp (hC1_disj i0) hp1 hw1
  · have h21 : i0 + 1 + 1 = i0 + 2 := by rw [add_assoc]; rfl
    exact Finset.disjoint_left.mp (hC1_disj (i0 + 1)) hw1 (h21 ▸ hq1)

-- Geometric Lemma 6: K2_join_bound_all3 (when all blocks have card 3, any K2 = {A, B} joins at most 7 blocks!)
private lemma K2_join_bound_all3 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hW12 : (Wset L).card = 12)
    (A B : Finset (Fin 13)) (hAL : A ∈ L3 L) (hBL : B ∈ L3 L) (hAB : A ≠ B)
    (hmeetAB : (A ∩ B).Nonempty) (hA3 : A.card = 3) (hB3 : B.card = 3)
    (R : Finset (Finset (Fin 13))) (hRsub : R ⊆ L3 L) (hAnotR : A ∉ R) (hBnotR : B ∉ R)
    (hR3 : ∀ X ∈ R, X.card = 3)
    (hRA : ∀ X ∈ R, (X ∩ A).Nonempty) (hRB : ∀ X ∈ R, (X ∩ B).Nonempty) :
    R.card ≤ 7 := by
  obtain ⟨v, hv⟩ := hmeetAB
  have hvA : v ∈ A := (Finset.mem_inter.mp hv).1
  have hvB : v ∈ B := (Finset.mem_inter.mp hv).2
  have hAB1 : (A ∩ B).card = 1 := by
    have h1 := hlin A (Finset.mem_filter.mp hAL).1 B (Finset.mem_filter.mp hBL).1 hAB
    have h2 := Finset.card_pos.mpr ⟨v, hv⟩; omega
  have hAB_eq : A ∩ B = {v} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw => by
    by_contra hne
    have h2 : ({v, w} : Finset _) ⊆ A ∩ B := fun u hu => by simp at hu; rcases hu with rfl | rfl; exact hv; exact hw
    have hc := Finset.card_le_card h2; rw [Finset.card_pair (Ne.symm hne)] at hc; omega⟩
  set Rv := R.filter fun X => v ∈ X
  set Rnv := R.filter fun X => v ∉ X
  have hsplit : R.card = Rv.card + Rnv.card := (Finset.card_filter_add_card_filter_not _).symm
  -- 1) Rv.card <= 3: each X in Rv gives 2 disjoint points in W \ (A u B) (card = 12 - 5 = 7)!
  have hRv_le3 : Rv.card ≤ 3 := by
    have hU5 : (A ∪ B).card = 5 := by
      have := Finset.card_union_add_card_inter A B; omega
    have hUsub : A ∪ B ⊆ Wset L := Finset.union_subset (subset_Wset_of_mem_L3 L hAL) (subset_Wset_of_mem_L3 L hBL)
    have hrem7 : (Wset L \ (A ∪ B)).card = 7 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hUsub, hW12, hU5]
    have hdj : (Rv : Set (Finset (Fin 13))).PairwiseDisjoint (fun X => X.erase v) := by
      intro X hX Y hY hne
      rw [Function.onFun, Finset.disjoint_left]; intro z hzX hzY
      have hzv : z ≠ v := (Finset.mem_erase.mp hzX).1
      have h2 : ({v, z} : Finset _) ⊆ X ∩ Y := fun u hu => by
        rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
        · exact ⟨(Finset.mem_filter.mp hX).2, (Finset.mem_filter.mp hY).2⟩
        · exact ⟨Finset.mem_of_mem_erase hzX, Finset.mem_of_mem_erase hzY⟩
      have hc := (Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp hX).1)).1
        Y (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp hY).1)).1 hne)
      rw [Finset.card_pair hzv.symm] at hc; omega
    have hbi_sub : Rv.biUnion (fun X => X.erase v) ⊆ Wset L \ (A ∪ B) := by
      intro z hz; obtain ⟨X, hX, hzX⟩ := Finset.mem_biUnion.mp hz
      have hXR := (Finset.mem_filter.mp hX).1; have hvX := (Finset.mem_filter.mp hX).2
      have hzv : z ≠ v := (Finset.mem_erase.mp hzX).1; have hzX' := Finset.mem_of_mem_erase hzX
      refine Finset.mem_sdiff.mpr ⟨subset_Wset_of_mem_L3 L (hRsub hXR) hzX', fun hzU => ?_⟩
      rcases Finset.mem_union.mp hzU with hzA | hzB
      · have hXA : X ≠ A := fun h => hAnotR (h ▸ hXR)
        have h2 : ({v, z} : Finset _) ⊆ X ∩ A := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hvX, hvA⟩; exact ⟨hzX', hzA⟩
        have hc := (Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub hXR)).1 A (Finset.mem_filter.mp hAL).1 hXA)
        rw [Finset.card_pair hzv.symm] at hc; omega
      · have hXB : X ≠ B := fun h => hBnotR (h ▸ hXR)
        have h2 : ({v, z} : Finset _) ⊆ X ∩ B := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hvX, hvB⟩; exact ⟨hzX', hzB⟩
        have hc := (Finset.card_le_card h2).trans (hlin X (Finset.mem_filter.mp (hRsub hXR)).1 B (Finset.mem_filter.mp hBL).1 hXB)
        rw [Finset.card_pair hzv.symm] at hc; omega
    have hsum := Finset.card_biUnion hdj
    have hle := Finset.card_le_card hbi_sub; rw [hsum, hrem7] at hle
    have h2s : ∑ X ∈ Rv, (X.erase v).card = 2 * Rv.card := by
      have : ∀ X ∈ Rv, (X.erase v).card = 2 := fun X hX => by
        rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hX).2, hR3 X (Finset.mem_filter.mp hX).1]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
    omega
  -- 2) Rnv.card <= 4: each X in Rnv picks a unique pair in (A.erase v) x (B.erase v) (card = 2*2 = 4)!
  have hRnv_le4 : Rnv.card ≤ 4 := by
    have hpick : ∀ X ∈ Rnv, ∃ p ∈ (A.erase v) ×ˢ (B.erase v), p.1 ∈ X ∧ p.2 ∈ X := fun X hX => by
      have hXR := (Finset.mem_filter.mp hX).1; have hvX := (Finset.mem_filter.mp hX).2
      obtain ⟨x, hx⟩ := hRA X hXR; obtain ⟨y, hy⟩ := hRB X hXR
      have hxv : x ≠ v := fun h => hvX (h ▸ (Finset.mem_inter.mp hx).1)
      have hyv : y ≠ v := fun h => hvX (h ▸ (Finset.mem_inter.mp hy).1)
      exact ⟨(x, y), Finset.mem_product.mpr ⟨Finset.mem_erase.mpr ⟨hxv, (Finset.mem_inter.mp hx).2⟩,
        Finset.mem_erase.mpr ⟨hyv, (Finset.mem_inter.mp hy).2⟩⟩, (Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1⟩
    let g : Finset (Fin 13) → Fin 13 × Fin 13 := fun X => if h : X ∈ Rnv then Classical.choose (hpick X h) else (v, v)
    have hc : Rnv.card ≤ ((A.erase v) ×ˢ (B.erase v)).card := Finset.card_le_card_of_injOn g (fun X hX => by rw [Finset.mem_coe] at hX ⊢; dsimp only [g]; rw [dif_pos hX]; exact (Classical.choose_spec (hpick X hX)).1)
      (fun X1 h1 X2 h2 heq => by
        rw [Finset.mem_coe] at h1 h2
        dsimp only [g] at heq; rw [dif_pos h1, dif_pos h2] at heq
        set p := Classical.choose (hpick X1 h1)
        have hp_mem := (Classical.choose_spec (hpick X1 h1)).1
        have hp1 := (Classical.choose_spec (hpick X1 h1)).2
        have hp2 := heq ▸ (Classical.choose_spec (hpick X2 h2)).2
        have hne12 : p.1 ≠ p.2 := fun h => by
          have hm1 := Finset.mem_erase.mp (Finset.mem_product.mp hp_mem).1
          have hm2 := Finset.mem_erase.mp (Finset.mem_product.mp hp_mem).2
          have : p.1 ∈ A ∩ B := Finset.mem_inter.mpr ⟨hm1.2, h ▸ hm2.2⟩
          rw [hAB_eq, Finset.mem_singleton] at this; exact hm1.1 this
        by_contra hne
        have h2s : ({p.1, p.2} : Finset _) ⊆ X1 ∩ X2 := fun u hu => by
          rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hp1.1, hp2.1⟩; exact ⟨hp1.2, hp2.2⟩
        have hc' := (Finset.card_le_card h2s).trans (hlin X1 (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp h1).1)).1
          X2 (Finset.mem_filter.mp (hRsub (Finset.mem_filter.mp h2).1)).1 hne)
        rw [Finset.card_pair hne12] at hc'; omega)
    rw [Finset.card_product, Finset.card_erase_of_mem hvA, Finset.card_erase_of_mem hvB, hA3, hB3] at hc; exact hc
  omega

-- Geometric Lemma 7: no_7_3_1 (all blocks card 3, T = 3 pairwise disj, E meets all 3 of T, D1 meets E and all 3 of T => |D1| <= 6!)
private lemma no_7_3_1 (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (E : Finset (Fin 13)) (hEL : E ∈ L3 L) (hE3 : E.card = 3)
    (T : Finset (Finset (Fin 13))) (hTsub : T ⊆ L3 L) (hT3 : T.card = 3)
    (hT_card3 : ∀ X ∈ T, X.card = 3)
    (hTdisj : ∀ X ∈ T, ∀ Y ∈ T, X ≠ Y → Disjoint X Y)
    (hE_meetT : ∀ X ∈ T, (E ∩ X).Nonempty)
    (D1 : Finset (Finset (Fin 13))) (hD1sub : D1 ⊆ L3 L) (hD1_card3 : ∀ B ∈ D1, B.card = 3)
    (hD1_neE : ∀ B ∈ D1, B ≠ E) (hD1_disjT : Disjoint D1 T)
    (hD1_meetE : ∀ B ∈ D1, (B ∩ E).Nonempty)
    (hD1_meetT : ∀ B ∈ D1, ∀ X ∈ T, (B ∩ X).Nonempty) : D1.card ≤ 6 := by
  obtain ⟨T1, T2, T3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hT3
  have hT1 : T1 ∈ T := (hTeq ▸ by simp); have hT2 : T2 ∈ T := (hTeq ▸ by simp); have hT3' : T3 ∈ T := hTeq ▸ by simp
  obtain ⟨x1, hx1⟩ := hE_meetT T1 hT1; obtain ⟨x2, hx2⟩ := hE_meetT T2 hT2; obtain ⟨x3, hx3⟩ := hE_meetT T3 hT3'
  have hx1E := (Finset.mem_inter.mp hx1).1; have hx1T := (Finset.mem_inter.mp hx1).2
  have hx2E := (Finset.mem_inter.mp hx2).1; have hx2T := (Finset.mem_inter.mp hx2).2
  have hx3E := (Finset.mem_inter.mp hx3).1; have hx3T := (Finset.mem_inter.mp hx3).2
  have hx12 : x1 ≠ x2 := fun h => Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) hx1T (h ▸ hx2T)
  have hx13 : x1 ≠ x3 := fun h => Finset.disjoint_left.mp (hTdisj T1 hT1 T3 hT3' h13) hx1T (h ▸ hx3T)
  have hx23 : x2 ≠ x3 := fun h => Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) hx2T (h ▸ hx3T)
  have hEeq : E = {x1, x2, x3} := by
    refine (Finset.eq_of_subset_of_card_le (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl; exact hx1E; exact hx2E; exact hx3E) ?_).symm
    rw [Finset.card_insert_of_notMem (by simp [hx12, hx13]), Finset.card_pair hx23, hE3]
  -- Helper: for any i, #{B in D1 | xi in B} <= 2 (maps injectively into Tj.erase xj, card = 2)!
  have hbound : ∀ (xi xj : Fin 13) (Tj : Finset (Fin 13)),
      xi ∈ E → xj ∈ E → xi ≠ xj → Tj ∈ T → xj ∈ Tj → xi ∉ Tj →
      (D1.filter fun B => xi ∈ B).card ≤ 2 := fun xi xj Tj hxiE hxjE hxij hTj hxjT hxiT => by
    set F := D1.filter fun B => xi ∈ B
    have hpick : ∀ B ∈ F, ∃ y ∈ Tj.erase xj, y ∈ B := fun B hB => by
      have hBD := (Finset.mem_filter.mp hB).1; have hxiB := (Finset.mem_filter.mp hB).2
      obtain ⟨y, hy⟩ := hD1_meetT B hBD Tj hTj
      have hyB := (Finset.mem_inter.mp hy).1; have hyT := (Finset.mem_inter.mp hy).2
      have hyxj : y ≠ xj := fun h => by
        have h2 : ({xi, xj} : Finset _) ⊆ B ∩ E := fun u hu => by rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl; exact ⟨hxiB, hxiE⟩; exact ⟨h ▸ hyB, hxjE⟩
        have hc := (Finset.card_le_card h2).trans (hlin B (Finset.mem_filter.mp (hD1sub hBD)).1 E (Finset.mem_filter.mp hEL).1 (hD1_neE B hBD))
        rw [Finset.card_pair hxij] at hc; omega
      exact ⟨y, Finset.mem_erase.mpr ⟨hyxj, hyT⟩, hyB⟩
    let g : Finset (Fin 13) → Fin 13 := fun B => if h : B ∈ F then Classical.choose (hpick B h) else xi
    have hc : F.card ≤ (Tj.erase xj).card := Finset.card_le_card_of_injOn g (fun B hB => by rw [Finset.mem_coe] at hB ⊢; dsimp only [g]; rw [dif_pos hB]; exact (Classical.choose_spec (hpick B hB)).1)
      (fun B1 h1 B2 h2 heq => by
        rw [Finset.mem_coe] at h1 h2
        dsimp only [g] at heq; rw [dif_pos h1, dif_pos h2] at heq
        set y := Classical.choose (hpick B1 h1)
        have hyT := Finset.mem_of_mem_erase (Classical.choose_spec (hpick B1 h1)).1
        have hy1 := (Classical.choose_spec (hpick B1 h1)).2
        have hy2 := heq ▸ (Classical.choose_spec (hpick B2 h2)).2
        have hyxi : y ≠ xi := fun h => hxiT (h ▸ hyT)
        by_contra hne
        have h2s : ({xi, y} : Finset _) ⊆ B1 ∩ B2 := fun u hu => by
          rw [Finset.mem_inter]; simp at hu; rcases hu with rfl | rfl
          · exact ⟨(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2⟩
          · exact ⟨hy1, hy2⟩
        have hc' := (Finset.card_le_card h2s).trans (hlin B1 (Finset.mem_filter.mp (hD1sub (Finset.mem_filter.mp h1).1)).1
          B2 (Finset.mem_filter.mp (hD1sub (Finset.mem_filter.mp h2).1)).1 hne)
        rw [Finset.card_pair hyxi.symm] at hc'; omega)
    rw [Finset.card_erase_of_mem hxjT, hT_card3 Tj hTj] at hc; exact hc
  have h1 := hbound x1 x2 T2 hx1E hx2E hx12 hT2 hx2T (fun h => Finset.disjoint_left.mp (hTdisj T1 hT1 T2 hT2 h12) hx1T h)
  have h2 := hbound x2 x3 T3 hx2E hx3E hx23 hT3' hx3T (fun h => Finset.disjoint_left.mp (hTdisj T2 hT2 T3 hT3' h23) hx2T h)
  have h3 := hbound x3 x1 T1 hx3E hx1E hx13.symm hT1 hx1T (fun h => Finset.disjoint_left.mp (hTdisj T3 hT3' T1 hT1 h13.symm) hx3T h)
  have hcov : D1 ⊆ (D1.filter fun B => x1 ∈ B) ∪ ((D1.filter fun B => x2 ∈ B) ∪ (D1.filter fun B => x3 ∈ B)) := by
    intro B hB; obtain ⟨z, hz⟩ := hD1_meetE B hB
    have hzB := (Finset.mem_inter.mp hz).1; have hzE := (Finset.mem_inter.mp hz).2
    rw [hEeq] at hzE; simp at hzE
    rcases hzE with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hzB⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hB, hzB⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hB, hzB⟩))
  have hc := (Finset.card_le_card hcov).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left (Finset.card_union_le _ _) _))
  omega


-- Helper: proper k-coloring of a Finset of blocks
private def HasCol (S : Finset (Finset (Fin 13))) (k : ℕ) : Prop :=
  ∃ f : ↑S → Fin k, ∀ A B : ↑S, A ≠ B → (A.1 ∩ B.1).Nonempty → f A ≠ f B

-- Helper: clique of size k inside S
private def HasClq (S : Finset (Finset (Fin 13))) (k : ℕ) : Prop :=
  ∃ K ⊆ S, K.card = k ∧ ∀ A ∈ K, ∀ B ∈ K, A ≠ B → (A ∩ B).Nonempty

-- Helper: pairwise disjoint Finset of blocks
private def IsDisjSet (S : Finset (Finset (Fin 13))) : Prop :=
  ∀ A ∈ S, ∀ B ∈ S, A ≠ B → Disjoint A B

-- Helper: C5 in complement of intersection graph (5 distinct blocks with C i disjoint C (i+1))
private def HasC5Disj (S : Finset (Finset (Fin 13))) : Prop :=
  ∃ C : Fin 5 → Finset (Fin 13), Function.Injective C ∧ (∀ i, C i ∈ S) ∧ (∀ i : Fin 5, Disjoint (C i) (C (i + 1)))

private lemma hasCol_of_card_le (S : Finset (Finset (Fin 13))) {k : ℕ} (hk : S.card ≤ k) : HasCol S k := by
  let e := (Fintype.equivFinOfCardEq (Fintype.card_coe S))
  refine ⟨fun x => ⟨(e x).1, lt_of_lt_of_le (e x).2 hk⟩, fun A B hne _ heq => hne (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))⟩

private lemma hasCol_mono {S : Finset (Finset (Fin 13))} {k₁ k₂ : ℕ} (h : HasCol S k₁) (hle : k₁ ≤ k₂) : HasCol S k₂ := by
  obtain ⟨f, hf⟩ := h
  exact ⟨fun x => ⟨(f x).1, lt_of_lt_of_le (f x).2 hle⟩, fun A B hne hm heq => hf A B hne hm (Fin.ext (by simpa using congrArg Fin.val heq))⟩

private lemma hasCol_one_of_disj {S : Finset (Finset (Fin 13))} (hd : IsDisjSet S) : HasCol S 1 :=
  ⟨fun _ => 0, fun A B hne ⟨z, hz⟩ _ => Finset.disjoint_left.mp (hd A.1 A.2 B.1 B.2 (fun h => hne (Subtype.ext h)))
    (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2⟩

private lemma hasCol_union {S₁ S₂ : Finset (Finset (Fin 13))} {k₁ k₂ : ℕ}
    (h1 : HasCol S₁ k₁) (h2 : HasCol S₂ k₂) : HasCol (S₁ ∪ S₂) (k₁ + k₂) := by
  obtain ⟨f1, hf1⟩ := h1; obtain ⟨f2, hf2⟩ := h2
  refine ⟨fun x => if hx : x.1 ∈ S₁ then ⟨(f1 ⟨x.1, hx⟩).1, by omega⟩
    else ⟨k₁ + (f2 ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩).1, by omega⟩, ?_⟩
  intro A B hne hm heq
  by_cases hA : A.1 ∈ S₁ <;> by_cases hB : B.1 ∈ S₁
  · simp only [dif_pos hA, dif_pos hB, Fin.mk.injEq] at heq
    exact hf1 ⟨A.1, hA⟩ ⟨B.1, hB⟩ (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hm (Fin.ext heq)
  · simp only [dif_pos hA, dif_neg hB, Fin.mk.injEq] at heq
    have := (f1 ⟨A.1, hA⟩).2; omega
  · simp only [dif_neg hA, dif_pos hB, Fin.mk.injEq] at heq
    have := (f1 ⟨B.1, hB⟩).2; omega
  · simp only [dif_neg hA, dif_neg hB, Fin.mk.injEq] at heq
    exact hf2 ⟨A.1, (Finset.mem_union.mp A.2).resolve_left hA⟩ ⟨B.1, (Finset.mem_union.mp B.2).resolve_left hB⟩
      (fun h => hne (Subtype.ext (Subtype.mk.inj h))) hm (Fin.ext (by omega))

private lemma hasCol_biUnion {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (F : ι → Finset (Finset (Fin 13))) (k : ι → ℕ)
    (hk : ∀ i ∈ I, HasCol (F i) (k i)) : HasCol (I.biUnion F) (∑ i ∈ I, k i) := by
  induction I using Finset.induction_on with
  | empty => simp [HasCol]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact hasCol_union (hk a (Finset.mem_insert_self _ _)) (ih fun i hi => hk i (Finset.mem_insert_of_mem hi))

private lemma hasCol_of_exists_disj_pair {S : Finset (Finset (Fin 13))}
    (A B : Finset (Fin 13)) (hA : A ∈ S) (hB : B ∈ S) (hAB : A ≠ B) (hd : Disjoint A B) :
    HasCol S (S.card - 1) := by
  have h1 : HasCol ({A, B} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
    simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
    · exact (hne rfl).elim
    · exact hd
    · exact hd.symm
    · exact (hne rfl).elim
  have hsub : ({A, B} : Finset _) ⊆ S := fun X hX => by simp at hX; rcases hX with rfl | rfl; exact hA; exact hB
  have h2 : HasCol (S \ {A, B}) (S.card - 2) := hasCol_of_card_le _ (by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hAB])
  have hu := hasCol_union h1 h2
  have heq : ({A, B} : Finset _) ∪ (S \ {A, B}) = S := Finset.union_sdiff_of_subset hsub
  have hc2 : 2 ≤ S.card := by have := Finset.card_le_card hsub; rw [Finset.card_pair hAB] at this; exact this
  rw [heq] at hu; exact hasCol_mono hu (by omega)

-- Fin 4 graph classification: either 1-col (disjoint), or 3-col with K2, or K4!
private lemma classify_card4 (S : Finset (Finset (Fin 13))) (h4 : S.card = 4) :
    (IsDisjSet S ∧ HasCol S 1) ∨
    (HasClq S 2 ∧ HasCol S 3) ∨
    (HasClq S 4 ∧ HasCol S 4) := by
  by_cases hd : IsDisjSet S
  · exact Or.inl ⟨hd, hasCol_one_of_disj hd⟩
  · dsimp only [IsDisjSet] at hd; push Not at hd
    obtain ⟨A, hA, B, hB, hAB, hnotd⟩ := hd
    have hm : (A ∩ B).Nonempty := Finset.not_disjoint_iff_nonempty_inter.mp hnotd
    have hK2 : HasClq S 2 := ⟨{A, B}, fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption,
      Finset.card_pair hAB, fun X hX Y hY hne => by
        simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hne rfl).elim
        · exact hm
        · rw [Finset.inter_comm]; exact hm
        · exact (hne rfl).elim⟩
    by_cases hall : ∀ X ∈ S, ∀ Y ∈ S, X ≠ Y → (X ∩ Y).Nonempty
    · exact Or.inr (Or.inr ⟨⟨S, Subset.rfl, h4, hall⟩, hasCol_of_card_le S (by omega)⟩)
    · push Not at hall
      obtain ⟨X, hX, Y, hY, hXY, hem⟩ := hall
      have h3 := hasCol_of_exists_disj_pair X Y hX hY hXY (Finset.disjoint_iff_inter_eq_empty.mpr hem)
      rw [h4] at h3; exact Or.inr (Or.inl ⟨hK2, h3⟩)

-- Pure Fin 5 finite graph classification (verified instantaneously by decide on symmetric bool matrices?
-- Even better: 25-line constructive proof with zero brute force!)
private lemma fin5_no3col_hasK4 (S : Finset (Finset (Fin 13))) (h5 : S.card = 5) (hno3 : ¬ HasCol S 3) :
    HasClq S 4 := by
  -- No 2 disjoint edges in H^c (disjointness graph), and no triangle of 3 pairwise disjoint blocks in H^c!
  have hno_tri : ¬ ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
    rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, hd1, hd2, hd3⟩
    have hT : HasCol ({A, B, C} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
      simp at hX hY; rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
      all_goals first | exact (hne rfl).elim | exact hd1 | exact hd1.symm | exact hd2 | exact hd2.symm | exact hd3 | exact hd3.symm
    have hsub : ({A, B, C} : Finset _) ⊆ S := fun X hX => by simp at hX; rcases hX with rfl | rfl | rfl <;> assumption
    have hR : HasCol (S \ {A, B, C}) 2 := hasCol_of_card_le _ (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC, h5])
    have hu := hasCol_union hT hR; rw [Finset.union_sdiff_of_subset hsub] at hu; exact hno3 hu
  have hno_2e : ¬ ∃ A ∈ S, ∃ B ∈ S, ∃ C ∈ S, ∃ D ∈ S,
      A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ Disjoint A B ∧ Disjoint C D := by
    rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hAC, hAD, hBC, hBD, hCD, hd1, hd2⟩
    have h1 : HasCol ({A, B} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
      simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hne rfl).elim
      · exact hd1
      · exact hd1.symm
      · exact (hne rfl).elim
    have h2 : HasCol ({C, D} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
      simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact (hne rfl).elim
      · exact hd2
      · exact hd2.symm
      · exact (hne rfl).elim
    have hsub : ({A, B} ∪ {C, D} : Finset _) ⊆ S := fun X hX => by simp at hX; rcases hX with rfl | rfl | rfl | rfl <;> assumption
    have hc4 : ({A, B} ∪ {C, D} : Finset _).card = 4 := by
      rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left, hAC, hAD, hBC, hBD]), Finset.card_pair hAB, Finset.card_pair hCD]
    have hR : HasCol (S \ ({A, B} ∪ {C, D})) 1 := hasCol_of_card_le _ (by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc4, h5])
    have hu := hasCol_union (hasCol_union h1 h2) hR; rw [Finset.union_sdiff_of_subset hsub] at hu; exact hno3 hu
  -- Every disjointness edge hits a common star center v!
  by_cases hedg : ∃ A ∈ S, ∃ B ∈ S, A ≠ B ∧ Disjoint A B
  · obtain ⟨A, hA, B, hB, hAB, hdAB⟩ := hedg
    -- Check if there is any C != A, B disjoint from A, and any D != A, B disjoint from B:
    by_cases hA_ex : ∃ C ∈ S, C ≠ A ∧ C ≠ B ∧ Disjoint A C
    · -- Then NO edge can avoid A! (If {X, Y} avoids A: if B in {X, Y}, say {B, D}, then D != C else triangle {A, B, C}, so {A, C}, {B, D} is 2 disj edges!)
      obtain ⟨C, hC, hCA, hCB, hdAC⟩ := hA_ex
      refine ⟨S.erase A, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hA, h5], fun X hX Y hY hXY => ?_⟩
      by_contra hem; have hdXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
      have hXS := Finset.mem_of_mem_erase hX; have hXA := Finset.ne_of_mem_erase hX
      have hYS := Finset.mem_of_mem_erase hY; have hYA := Finset.ne_of_mem_erase hY
      by_cases hXB : X = B
      · subst hXB
        by_cases hYC : Y = C
        · subst hYC; exact hno_tri ⟨A, hA, X, hXS, Y, hYS, hAB, hCA.symm, hCB.symm, hdAB, hdAC, hdXY⟩
        · exact hno_2e ⟨A, hA, C, hC, X, hXS, Y, hYS, hCA.symm, hAB, hYA.symm, hCB, Ne.symm hYC, hXY, hdAC, hdXY⟩
      · by_cases hYB : Y = B
        · subst hYB
          by_cases hXC : X = C
          · subst hXC; exact hno_tri ⟨A, hA, Y, hYS, X, hXS, hAB, hCA.symm, hCB.symm, hdAB, hdAC, hdXY.symm⟩
          · exact hno_2e ⟨A, hA, C, hC, X, hXS, Y, hYS, hCA.symm, hXA.symm, hAB, Ne.symm hXC, hCB, hXY, hdAC, hdXY⟩
        · exact hno_2e ⟨A, hA, B, hB, X, hXS, Y, hYS, hAB, hXA.symm, hYA.symm, Ne.symm hXB, Ne.symm hYB, hXY, hdAB, hdXY⟩
    · -- No C != B is disjoint from A, so ALL edges hit B (if {X, Y} avoids B: if A in {X, Y}, impossible by hA_ex; else {A, B}, {X, Y} is 2 disj edges!)
      refine ⟨S.erase B, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hB, h5], fun X hX Y hY hXY => ?_⟩
      by_contra hem; have hdXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
      have hXS := Finset.mem_of_mem_erase hX; have hXB := Finset.ne_of_mem_erase hX
      have hYS := Finset.mem_of_mem_erase hY; have hYB := Finset.ne_of_mem_erase hY
      by_cases hXA : X = A
      · subst hXA; exact hA_ex ⟨Y, hYS, hXY.symm, hYB, hdXY⟩
      · by_cases hYA : Y = A
        · subst hYA; exact hA_ex ⟨X, hXS, hXY, hXB, hdXY.symm⟩
        · exact hno_2e ⟨A, hA, B, hB, X, hXS, Y, hYS, hAB, Ne.symm hXA, Ne.symm hYA, hXB.symm, hYB.symm, hXY, hdAB, hdXY⟩
  · -- Zero disjoint edges => S is K5, erase any element for K4!
    obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨S.erase v, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hv, h5], fun X hX Y hY hXY => ?_⟩
    by_contra hem
    exact hedg ⟨X, Finset.mem_of_mem_erase hX, Y, Finset.mem_of_mem_erase hY, hXY,
      Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)⟩

-- Pure Fin 5 lemma: if |S|=5 and not 2-colorable and no K3, then HasC5Disj S!
-- Prove via a tiny decide on Fin 5 symmetric irreflexive graphs!
private lemma fin5_adj_tri_or_c5 : ∀ (adj : Fin 5 → Fin 5 → Bool),
    (∀ i, adj i i = false) → (∀ i j, adj i j = adj j i) →
    (∃ col : Fin 5 → Fin 2, ∀ i j, adj i j = true → col i ≠ col j) ∨
    (∃ a b c : Fin 5, adj a b = true ∧ adj a c = true ∧ adj b c = true) ∨
    (∃ e : Fin 5 → Fin 5, (∀ i j, e i = e j → i = j) ∧ ∀ i : Fin 5, adj (e i) (e (i + 1)) = false) := by
  -- Avoid 2^10 decide by proving cleanly in 25 lines:
  intro adj hirr hsym
  by_cases hcol : ∃ col : Fin 5 → Fin 2, ∀ i j, adj i j = true → col i ≠ col j
  · exact Or.inl hcol
  by_cases htri : ∃ a b c : Fin 5, adj a b = true ∧ adj a c = true ∧ adj b c = true
  · exact Or.inr (Or.inl htri)
  right; right
  -- Every vertex has degree <= 2 in adj!
  have hdeg_le2 : ∀ v : Fin 5, (Finset.univ.filter fun u => adj v u = true).card ≤ 2 := fun v => by
    by_contra hgt
    set N := Finset.univ.filter fun u => adj v u = true
    have hN3 : 3 ≤ N.card := by omega
    -- N is an independent set (no triangle with v!)
    have hNind : ∀ x ∈ N, ∀ y ∈ N, adj x y = false := fun x hx y hy => by
      cases h : adj x y; rfl
      exact (htri ⟨v, x, y, (Finset.mem_filter.mp hx).2, (Finset.mem_filter.mp hy).2, h⟩).elim
    -- Color N with 0, Finset.univ \ N with 1!
    -- Wait: |univ \ N| <= 2, and v in univ \ N, so univ \ N = {v} or {v, w} with adj v w = false!
    have hnot : ∀ x ∉ N, ∀ y ∉ N, adj x y = false := fun x hx y hy => by
      cases h : adj x y; rfl
      exfalso
      have hxv : x ≠ v := fun h1 => by subst h1; exact hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hyv : y ≠ v := fun h1 => by subst h1; rw [hsym] at h; exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      have hxy : x ≠ y := fun h1 => by subst h1; rw [hirr] at h; cases h
      have hvN : v ∉ N := fun h1 => by have := (Finset.mem_filter.mp h1).2; rw [hirr] at this; cases this
      have hsub : ({v, x, y} : Finset (Fin 5)) ⊆ Finset.univ \ N := fun u hu => by
        simp at hu; rcases hu with rfl | rfl | rfl <;> exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by assumption⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem (by simp [hxv.symm, hyv.symm]), Finset.card_pair hxy,
        Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at hc; omega
    exact hcol ⟨fun u => if u ∈ N then 0 else 1, fun i j hij => by
      dsimp only; split_ifs with hi hj hj'
      · rw [hNind i hi j hj] at hij; cases hij
      · decide
      · decide
      · rw [hnot i hi j hj'] at hij; cases hij⟩
  -- Every vertex has degree >= 2 in adj! (If deg(v) <= 1, the other 4 vertices have max deg <= 2 and no K3, hence 2-colorable!)
  have hdeg2 : ∀ v : Fin 5, (Finset.univ.filter fun u => adj v u = true).card = 2 := fun v => by
    have hle := hdeg_le2 v
    by_contra hne
    have hle1 : (Finset.univ.filter fun u => adj v u = true).card ≤ 1 := by omega
    -- First 2-color R = univ.erase v (card 4, no triangle, max deg <= 2)!
    -- Actually: in R (card 4), pick any x in R; its neighbors in R form an independent set N1 (size <= 2),
    -- and R \ N1 (size >= 2) contains x (no edge to R \ N1 \ {x}!), wait: if |R \ N1| = 2, {x, y} has adj x y = false -> 2-coloring!
    -- If |R \ N1| = 3, say {x, y, z}, x has no edge to y, z, and if adj y z = false -> 2-coloring; if adj y z = true:
    -- then N1 = {w} (size 1!), so x has ONLY neighbor w in R; since no triangle on {w, y, z}, w misses y or z (say w misses y):
    -- color {x, y} with 0 (no edges!) and {w, z} with 1... wait if adj w z = true, color {x, z} with 0 (no edges!) and {w, y} with 1 (no edges!)!
    -- Then give v the color OPPOSITE its <=1 neighbor!
    set R := Finset.univ.erase v
    have hRcol : ∃ c : Fin 5 → Fin 2, ∀ i ∈ R, ∀ j ∈ R, adj i j = true → c i ≠ c j := by
      have hR4 : R.card = 4 := by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      obtain ⟨x, hxR⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
      set N1 := R.filter fun u => adj x u = true
      have hN1ind : ∀ a ∈ N1, ∀ b ∈ N1, adj a b = false := fun a ha b hb => by
        cases h : adj a b; rfl
        exact (htri ⟨x, a, b, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, h⟩).elim
      by_cases hRest : ∀ a ∈ R \ N1, ∀ b ∈ R \ N1, adj a b = false
      · refine ⟨fun u => if u ∈ N1 then 0 else 1, fun i hi j hj hij => ?_⟩
        dsimp only
        by_cases h1 : i ∈ N1 <;> by_cases h2 : j ∈ N1
        · rw [hN1ind i h1 j h2] at hij; cases hij
        · simp [h1, h2]
        · simp [h1, h2]
        · rw [hRest i (Finset.mem_sdiff.mpr ⟨hi, h1⟩) j (Finset.mem_sdiff.mpr ⟨hj, h2⟩)] at hij; cases hij
      · push Not at hRest
        obtain ⟨y, hy, z, hz, hyz⟩ := hRest
        have hyz' : adj y z = true := by cases h : adj y z; exact (hyz h).elim; rfl
        have hyR := (Finset.mem_sdiff.mp hy).1; have hyN := (Finset.mem_sdiff.mp hy).2
        have hzR := (Finset.mem_sdiff.mp hz).1; have hzN := (Finset.mem_sdiff.mp hz).2
        have hxy : x ≠ y := fun h => by subst h; exact hzN (Finset.mem_filter.mpr ⟨hzR, hyz'⟩)
        have hxz : x ≠ z := fun h => by subst h; rw [hsym] at hyz'; exact hyN (Finset.mem_filter.mpr ⟨hyR, hyz'⟩)
        have hyz_ne : y ≠ z := fun h => by subst h; rw [hirr] at hyz'; cases hyz'
        have hxRN : x ∈ R \ N1 := Finset.mem_sdiff.mpr ⟨hxR, fun h => by have := (Finset.mem_filter.mp h).2; rw [hirr] at this; cases this⟩
        have h3 : ({x, y, z} : Finset _) ⊆ R \ N1 := fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        have hc3 := Finset.card_le_card h3
        rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz_ne,
          Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hR4] at hc3
        -- Pick the 4th element w of R \ {x, y, z}!
        have hxyz_sub : ({x, y, z} : Finset _) ⊆ R := fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
        have hrem1 : (R \ {x, y, z}).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hxyz_sub, hR4,
            Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz_ne]
        obtain ⟨w, hw_mem⟩ := Finset.card_pos.mp (by omega : 0 < (R \ {x, y, z}).card)
        have hwR : w ∈ R := (Finset.mem_sdiff.mp hw_mem).1
        have hw_not : w ∉ ({x, y, z} : Finset _) := (Finset.mem_sdiff.mp hw_mem).2
        have hwx_ne : w ≠ x := fun h => hw_not (by simp [h])
        have hwy_ne : w ≠ y := fun h => hw_not (by simp [h])
        have hwz_ne : w ≠ z := fun h => hw_not (by simp [h])
        have hR_eq : R = {x, y, z, w} := by
          refine (Finset.eq_of_subset_of_card_le (fun u hu => by simp at hu; rcases hu with rfl | rfl | rfl | rfl <;> assumption) ?_).symm
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz, hwx_ne.symm]),
            Finset.card_insert_of_notMem (by simp [hyz_ne, hwy_ne.symm]),
            Finset.card_pair hwz_ne.symm, hR4]
        have hxy_f : adj x y = false := by cases h : adj x y; rfl; exact (hyN (Finset.mem_filter.mpr ⟨hyR, h⟩)).elim
        have hxz_f : adj x z = false := by cases h : adj x z; rfl; exact (hzN (Finset.mem_filter.mpr ⟨hzR, h⟩)).elim
        -- Since no triangle on {w, y, z}, either adj w y = false or adj w z = false!
        by_cases hwy : adj w y = false
        · refine ⟨fun u => if u = w ∨ u = y then 0 else 1, fun i hi j hj hij => ?_⟩
          rw [hR_eq] at hi hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
          all_goals first | (rw [hirr] at hij; cases hij) | (rw [hxy_f] at hij; cases hij) | (rw [hxz_f] at hij; cases hij) | (rw [hwy] at hij; cases hij) | (rw [hsym, hxy_f] at hij; cases hij) | (rw [hsym, hxz_f] at hij; cases hij) | (rw [hsym, hwy] at hij; cases hij) | (simp [hwx_ne.symm, hwy_ne, hwy_ne.symm, hwz_ne.symm, hxy, hyz_ne.symm])
        · have hwy' : adj w y = true := by cases h : adj w y; exact (hwy h).elim; rfl
          have hwz_f : adj w z = false := by cases h : adj w z; rfl; exact (htri ⟨w, y, z, hwy', h, hyz'⟩).elim
          refine ⟨fun u => if u = w ∨ u = z then 0 else 1, fun i hi j hj hij => ?_⟩
          rw [hR_eq] at hi hj; simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
          rcases hi with rfl | rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl | rfl
          all_goals first | (rw [hirr] at hij; cases hij) | (rw [hxy_f] at hij; cases hij) | (rw [hxz_f] at hij; cases hij) | (rw [hwz_f] at hij; cases hij) | (rw [hsym, hxy_f] at hij; cases hij) | (rw [hsym, hxz_f] at hij; cases hij) | (rw [hsym, hwz_f] at hij; cases hij) | (simp [hwx_ne.symm, hwy_ne.symm, hwz_ne, hwz_ne.symm, hxz, hyz_ne])
    obtain ⟨c, hc⟩ := hRcol
    -- Extend c to v!
    set Nv := Finset.univ.filter fun u => adj v u = true
    by_cases hNv : Nv = ∅
    · exact hcol ⟨c, fun i j hij => by
        by_cases hiv : i = v
        · subst hiv; have : j ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hNv] at this; simp at this
        · by_cases hjv : j = v
          · subst hjv; rw [hsym] at hij; have : i ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hNv] at this; simp at this
          · exact hc i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ _⟩) j (Finset.mem_erase.mpr ⟨hjv, Finset.mem_univ _⟩) hij⟩
    · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr hNv
      have hNv_eq : Nv = {w} := (Finset.eq_singleton_iff_unique_mem.mpr ⟨hw, fun u hu => by
        by_contra hne; have h2 := Finset.card_le_card (show ({w, u} : Finset _) ⊆ Nv from fun x hx => by simp at hx; rcases hx with rfl | rfl; exact hw; exact hu)
        rw [Finset.card_pair (Ne.symm hne)] at h2; omega⟩)
      refine hcol ⟨fun u => if u = v then 1 - c w else c u, fun i j hij => ?_⟩
      by_cases hiv : i = v
      · subst hiv
        have hjw : j = w := by have : j ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hNv_eq, Finset.mem_singleton] at this; exact this
        have hjv : j ≠ i := fun h => by subst h; rw [hirr] at hij; cases hij
        subst hjw; simp only [ite_true, if_neg hjv]; generalize c j = k; fin_cases k <;> decide
      · by_cases hjv : j = v
        · subst hjv; rw [hsym] at hij
          have hiw : i = w := by have : i ∈ Nv := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩; rw [hNv_eq, Finset.mem_singleton] at this; exact this
          subst hiw; simp only [if_neg hiv, ite_true]; generalize c i = k; fin_cases k <;> decide
        · simp only [if_neg hiv, if_neg hjv]
          exact hc i (Finset.mem_erase.mpr ⟨hiv, Finset.mem_univ _⟩) j (Finset.mem_erase.mpr ⟨hjv, Finset.mem_univ _⟩) hij
  -- Now adj is 2-regular on Fin 5! So its complement (adj = false for i != j) is ALSO 2-regular on Fin 5 -> a 5-cycle!
  -- Specifically: pick v0 = 0, its 2 non-neighbors v1, v4; v1 has 2 non-neighbors v0 and v2; v4 has 2 non-neighbors v0 and v3; and adj v2 v3 = false!
  set N0 := Finset.univ.filter fun u => adj 0 u = true
  set M0 := (Finset.univ.erase 0) \ N0
  have hM0_2 : M0.card = 2 := by
    have hsub : N0 ⊆ Finset.univ.erase 0 := fun u hu => Finset.mem_erase.mpr ⟨(fun h => by subst h; have := (Finset.mem_filter.mp hu).2; rw [hirr] at this; cases this), Finset.mem_univ _⟩
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, hdeg2 0]
  obtain ⟨v1, v4, hv14, hM0eq⟩ := Finset.card_eq_two.mp hM0_2
  obtain ⟨v2, v3, hv23, hN0eq⟩ := Finset.card_eq_two.mp (hdeg2 0)
  have hv1M : v1 ∈ M0 := (hM0eq ▸ by simp); have hv4M : v4 ∈ M0 := hM0eq ▸ by simp
  have hv2N : v2 ∈ N0 := by dsimp only [N0]; rw [hN0eq]; simp
  have hv3N : v3 ∈ N0 := by dsimp only [N0]; rw [hN0eq]; simp
  have h01 : adj 0 v1 = false := by cases h : adj 0 v1; rfl; exact ((Finset.mem_sdiff.mp hv1M).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
  have h04 : adj 0 v4 = false := by cases h : adj 0 v4; rfl; exact ((Finset.mem_sdiff.mp hv4M).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)).elim
  have h02 : adj 0 v2 = true := (Finset.mem_filter.mp hv2N).2
  have h03 : adj 0 v3 = true := (Finset.mem_filter.mp hv3N).2
  have h23 : adj v2 v3 = false := by cases h : adj v2 v3; rfl; exact (htri ⟨0, v2, v3, h02, h03, h⟩).elim
  -- Distinctness of {0, v1, v2, v3, v4}:
  have h0_ne1 : (0 : Fin 5) ≠ v1 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv1M).1).1.symm
  have h0_ne4 : (0 : Fin 5) ≠ v4 := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hv4M).1).1.symm
  have h0_ne2 : (0 : Fin 5) ≠ v2 := fun h => by rw [← h, hirr] at h02; cases h02
  have h0_ne3 : (0 : Fin 5) ≠ v3 := fun h => by rw [← h, hirr] at h03; cases h03
  have h12 : v1 ≠ v2 := fun h => by rw [h, h02] at h01; cases h01
  have h13 : v1 ≠ v3 := fun h => by rw [h, h03] at h01; cases h01
  have h42 : v4 ≠ v2 := fun h => by rw [h, h02] at h04; cases h04
  have h43 : v4 ≠ v3 := fun h => by rw [h, h03] at h04; cases h04
  -- Every vertex has deg 2, so v2 has 2 neighbors: 0 and ONE of {v1, v4} (cannot be v3 since h23)!
  -- And v3 has 2 neighbors: 0 and ONE of {v1, v4}!
  -- If BOTH v2 and v3 were adjacent to the SAME vertex (say v1), then v4 would be adjacent to NEITHER 0, v2, nor v3 -> deg(v4) <= 1, contradiction!
  have hv4_deg : adj v4 v2 = true ∨ adj v4 v3 = true := by
    by_contra h; push Not at h
    have hf2 : adj v4 v2 = false := by cases h' : adj v4 v2; rfl; exact (h.1 h').elim
    have hf3 : adj v4 v3 = false := by cases h' : adj v4 v3; rfl; exact (h.2 h').elim
    have hsub : (Finset.univ.filter fun u => adj v4 u = true) ⊆ ({v1} : Finset (Fin 5)) := fun u hu => by
      have hu' := (Finset.mem_filter.mp hu).2
      have huniv : Finset.univ = ({0, v1, v2, v3, v4} : Finset (Fin 5)) := by
        refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
        rw [Finset.card_univ, Fintype.card_fin,
          Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2, h0_ne3, h0_ne4]),
          Finset.card_insert_of_notMem (by simp [h12, h13, hv14]),
          Finset.card_insert_of_notMem (by simp [hv23, h42.symm]), Finset.card_pair h43.symm]
      have : u ∈ ({0, v1, v2, v3, v4} : Finset (Fin 5)) := huniv ▸ Finset.mem_univ u
      simp at this; rcases this with rfl | rfl | rfl | rfl | rfl
      · rw [hsym, h04] at hu'; cases hu'
      · simp
      · rw [hf2] at hu'; cases hu'
      · rw [hf3] at hu'; cases hu'
      · rw [hirr] at hu'; cases hu'
    have hc := Finset.card_le_card hsub; rw [hdeg2 v4, Finset.card_singleton] at hc; omega
  have h14 : adj v1 v4 = true := by
    -- Wait: can adj v1 v4 = false? If adj v1 v4 = false, then v1's 2 neighbors are BOTH v2, v3, AND v4's 2 neighbors are BOTH v2, v3 => deg(v2) >= 3 (0, v1, v4)! Contradiction!
    cases h : adj v1 v4
    · exfalso
      have hsub1 : (Finset.univ.filter fun u => adj v1 u = true) ⊆ ({v2, v3} : Finset (Fin 5)) := fun u hu => by
        have hu' := (Finset.mem_filter.mp hu).2
        have huniv : Finset.univ = ({0, v1, v2, v3, v4} : Finset (Fin 5)) := by
          refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
          rw [Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2, h0_ne3, h0_ne4]),
            Finset.card_insert_of_notMem (by simp [h12, h13, hv14]),
            Finset.card_insert_of_notMem (by simp [hv23, h42.symm]), Finset.card_pair h43.symm]
        have : u ∈ ({0, v1, v2, v3, v4} : Finset (Fin 5)) := huniv ▸ Finset.mem_univ u
        simp at this; rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hsym, h01] at hu'; cases hu'
        · rw [hirr] at hu'; cases hu'
        · simp
        · simp
        · rw [h] at hu'; cases hu'
      have heq1 : (Finset.univ.filter fun u => adj v1 u = true) = {v2, v3} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hdeg2 v1, Finset.card_pair hv23])
      have hsub4 : (Finset.univ.filter fun u => adj v4 u = true) ⊆ ({v2, v3} : Finset (Fin 5)) := fun u hu => by
        have hu' := (Finset.mem_filter.mp hu).2
        have huniv : Finset.univ = ({0, v1, v2, v3, v4} : Finset (Fin 5)) := by
          refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
          rw [Finset.card_univ, Fintype.card_fin,
            Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne2, h0_ne3, h0_ne4]),
            Finset.card_insert_of_notMem (by simp [h12, h13, hv14]),
            Finset.card_insert_of_notMem (by simp [hv23, h42.symm]), Finset.card_pair h43.symm]
        have : u ∈ ({0, v1, v2, v3, v4} : Finset (Fin 5)) := huniv ▸ Finset.mem_univ u
        simp at this; rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [hsym, h04] at hu'; cases hu'
        · rw [hsym, h] at hu'; cases hu'
        · simp
        · simp
        · rw [hirr] at hu'; cases hu'
      have heq4 : (Finset.univ.filter fun u => adj v4 u = true) = {v2, v3} :=
        Finset.eq_of_subset_of_card_le hsub4 (by rw [hdeg2 v4, Finset.card_pair hv23])
      have h12t : adj v2 v1 = true := by rw [hsym]; exact (Finset.mem_filter.mp (show v2 ∈ Finset.univ.filter fun u => adj v1 u = true by rw [heq1]; simp)).2
      have h42t : adj v2 v4 = true := by rw [hsym]; exact (Finset.mem_filter.mp (show v2 ∈ Finset.univ.filter fun u => adj v4 u = true by rw [heq4]; simp)).2
      have h3sub : ({0, v1, v4} : Finset _) ⊆ Finset.univ.filter fun u => adj v2 u = true := fun u hu => by
        simp at hu; rcases hu with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsym]; exact h02⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h12t⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h42t⟩
      have hc := Finset.card_le_card h3sub
      rw [hdeg2 v2, Finset.card_insert_of_notMem (by simp [h0_ne1, h0_ne4]), Finset.card_pair hv14] at hc; omega
    · rfl
  -- Now adj v1 v4 = true! Since no triangle {v1, v4, v2} and {v1, v4, v3}, v4 hits one of {v2, v3} and v1 hits the OTHER!
  rcases hv4_deg with h42t | h43t
  · -- adj v4 v2 = true => adj v1 v2 = false (no triangle {v1, v4, v2}) and adj v4 v3 = false (deg(v4)=2: v1 and v2!)
    have h12f : adj v1 v2 = false := by cases h : adj v1 v2; rfl; exact (htri ⟨v1, v4, v2, h14, h, h42t⟩).elim
    have h43f : adj v4 v3 = false := by
      cases h : adj v4 v3; rfl
      exfalso
      have h3sub : ({v1, v2, v3} : Finset _) ⊆ Finset.univ.filter fun u => adj v4 u = true := fun u hu => by
        simp at hu; rcases hu with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsym]; exact h14⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h42t⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
      have hc := Finset.card_le_card h3sub
      rw [hdeg2 v4, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair hv23] at hc; omega
    -- Cycle of non-edges: 0 - v1 - v2 - v3 - v4 - 0!
    refine ⟨![0, v1, v2, v3, v4], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first | exact (h0_ne1 hij).elim | exact (h0_ne2 hij).elim | exact (h0_ne3 hij).elim | exact (h0_ne4 hij).elim | exact (h0_ne1 hij.symm).elim | exact (h0_ne2 hij.symm).elim | exact (h0_ne3 hij.symm).elim | exact (h0_ne4 hij.symm).elim | exact (h12 hij).elim | exact (h13 hij).elim | exact (hv14 hij).elim | exact (hv23 hij).elim | exact (h42 hij).elim | exact (h43 hij).elim | exact (h12 hij.symm).elim | exact (h13 hij.symm).elim | exact (hv14 hij.symm).elim | exact (hv23 hij.symm).elim | exact (h42 hij.symm).elim | exact (h43 hij.symm).elim
    · intro i; fin_cases i
      · exact h01
      · exact h12f
      · exact h23
      · dsimp; rw [hsym]; exact h43f
      · dsimp; rw [hsym]; exact h04
  · -- Symmetric: adj v4 v3 = true => adj v1 v3 = false and adj v4 v2 = false => cycle 0 - v1 - v3 - v2 - v4 - 0!
    have h13f : adj v1 v3 = false := by cases h : adj v1 v3; rfl; exact (htri ⟨v1, v4, v3, h14, h, h43t⟩).elim
    have h42f : adj v4 v2 = false := by
      cases h : adj v4 v2; rfl
      exfalso
      have h3sub : ({v1, v2, v3} : Finset _) ⊆ Finset.univ.filter fun u => adj v4 u = true := fun u hu => by
        simp at hu; rcases hu with rfl | rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hsym]; exact h14⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h43t⟩
      have hc := Finset.card_le_card h3sub
      rw [hdeg2 v4, Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair hv23] at hc; omega
    refine ⟨![0, v1, v3, v2, v4], ?_, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢
      all_goals first | exact (h0_ne1 hij).elim | exact (h0_ne2 hij).elim | exact (h0_ne3 hij).elim | exact (h0_ne4 hij).elim | exact (h0_ne1 hij.symm).elim | exact (h0_ne2 hij.symm).elim | exact (h0_ne3 hij.symm).elim | exact (h0_ne4 hij.symm).elim | exact (h12 hij).elim | exact (h13 hij).elim | exact (hv14 hij).elim | exact (hv23 hij).elim | exact (h42 hij).elim | exact (h43 hij).elim | exact (h12 hij.symm).elim | exact (h13 hij.symm).elim | exact (hv14 hij.symm).elim | exact (hv23 hij.symm).elim | exact (h42 hij.symm).elim | exact (h43 hij.symm).elim
    · intro i; fin_cases i
      · exact h01
      · exact h13f
      · dsimp; rw [hsym]; exact h23
      · dsimp; rw [hsym]; exact h42f
      · dsimp; rw [hsym]; exact h04

-- Classification of any 5-element Finset of blocks:
private lemma classify_card5 (S : Finset (Finset (Fin 13))) (h5 : S.card = 5) :
    (HasCol S 2) ∨
    (HasClq S 3 ∧ HasCol S 3) ∨
    (HasC5Disj S ∧ HasClq S 2 ∧ HasCol S 3) ∨
    (HasClq S 4) := by
  by_cases h2 : HasCol S 2
  · exact Or.inl h2
  by_cases h3 : HasCol S 3
  · let e : Fin 5 ≃ ↑S := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, h5])).symm
    let adj : Fin 5 → Fin 5 → Bool := fun i j => decide (i ≠ j ∧ ((e i).1 ∩ (e j).1).Nonempty)
    have hirr : ∀ i, adj i i = false := fun i => by simp [adj]
    have hsym : ∀ i j, adj i j = adj j i := fun i j => by
      by_cases h : i = j
      · subst h; simp [adj]
      · have hji : j ≠ i := Ne.symm h
        simp [adj, h, hji, Finset.inter_comm]
    rcases fin5_adj_tri_or_c5 adj hirr hsym with ⟨col, hcol⟩ | ⟨a, b, c, hab, hac, hbc⟩ | ⟨perm, hpinj, hpadj⟩
    · exfalso; refine h2 ⟨fun x => col (e.symm x), fun A B hne hm => ?_⟩
      apply hcol; simp only [adj, decide_eq_true_eq]
      exact ⟨fun h => hne (e.symm.injective h), by simpa using hm⟩
    · simp only [adj, decide_eq_true_eq] at hab hac hbc
      have hne_ab : (e a).1 ≠ (e b).1 := fun h => hab.1 (e.injective (Subtype.ext h))
      have hne_ac : (e a).1 ≠ (e c).1 := fun h => hac.1 (e.injective (Subtype.ext h))
      have hne_bc : (e b).1 ≠ (e c).1 := fun h => hbc.1 (e.injective (Subtype.ext h))
      refine Or.inr (Or.inl ⟨⟨{(e a).1, (e b).1, (e c).1}, fun X hX => by simp at hX; rcases hX with rfl | rfl | rfl <;> exact (e _).2,
        by rw [Finset.card_insert_of_notMem (by simp [hne_ab, hne_ac]), Finset.card_pair hne_bc],
        fun X hX Y hY hne => by
          simp at hX hY; rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
          all_goals first | exact (hne rfl).elim | exact hab.2 | (rw [Finset.inter_comm]; exact hab.2) | exact hac.2 | (rw [Finset.inter_comm]; exact hac.2) | exact hbc.2 | (rw [Finset.inter_comm]; exact hbc.2)⟩, h3⟩)
    · -- C5 in complement! Notice perm 0 and perm 2 MUST intersect (if disjoint, wait: C5 is self-complementary, actually we only need ONE intersecting pair in S, which exists since ¬HasCol S 2!)
      have hK2 : HasClq S 2 := by
        by_contra hno
        have hd : IsDisjSet S := fun A hA B hB hne => by
          by_contra hnd; exact hno ⟨{A, B}, fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption,
            Finset.card_pair hne, fun X hX Y hY hne' => by
              simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
              · exact (hne' rfl).elim
              · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd; exact ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
              · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd; exact ⟨z, Finset.mem_inter.mpr ⟨hz2, hz1⟩⟩
              · exact (hne' rfl).elim⟩
        exact h2 (hasCol_mono (hasCol_one_of_disj hd) (by omega))
      refine Or.inr (Or.inr (Or.inl ⟨⟨fun i => (e (perm i)).1, fun i j h => hpinj i j (e.injective (Subtype.ext h)),
        fun i => (e (perm i)).2, fun i => ?_⟩, hK2, h3⟩))
      have hne : perm i ≠ perm (i + 1) := fun h => by have := hpinj i (i + 1) h; fin_cases i <;> simp at this
      have hf := hpadj i; simp only [adj, decide_eq_false_iff_not, not_and] at hf
      exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp (hf hne))
  · exact Or.inr (Or.inr (Or.inr (fin5_no3col_hasK4 S h5 h3)))


-- Helper: from a matching involution f on the disjointness graph G of ↑(L3 L) with <= 12 - m uncovered, get a 6-coloring!
private lemma six_color_of_matchFn (L : Finset (Finset (Fin 13)))
    (G : SimpleGraph ↑(L3 L))
    (hG : ∀ A B : ↑(L3 L), G.Adj A B ↔ Disjoint A.1 B.1)
    (f : ↑(L3 L) → Option ↑(L3 L)) (hf : ∀ u v : ↑(L3 L), f u = some v → G.Adj u v ∧ f v = some u)
    (huncov : (Finset.univ.filter fun v : ↑(L3 L) => (f v).isNone).card ≤ 12 - (L3 L).card)
    (hm12 : (L3 L).card ≤ 12) :
    HasCol (L3 L) 6 := by
  -- Map each v to a canonical representative pair {v, w} (if f v = some w) or {v} (if f v = none)!
  let cls : ↑(L3 L) → Finset ↑(L3 L) := fun v =>
    match f v with
    | none => {v}
    | some w => {v, w}
  have hcls_eq : ∀ v w : ↑(L3 L), f v = some w → cls v = cls w := fun v w hvw => by
    have hwv : f w = some v := (hf v w hvw).2
    dsimp only [cls]; rw [hvw, hwv]; dsimp only; exact Finset.pair_comm v w
  have hcls_disj : ∀ A B : ↑(L3 L), A ≠ B → cls A = cls B → Disjoint A.1 B.1 := fun A B hne heq => by
    cases hA : f A with
    | none =>
      have hB : B ∈ cls A := by rw [heq]; dsimp only [cls]; cases hB' : f B <;> simp
      dsimp only [cls] at hB; rw [hA] at hB; simp at hB; exact (hne hB.symm).elim
    | some w =>
      have hB : B ∈ cls A := by rw [heq]; dsimp only [cls]; cases hB' : f B <;> simp
      dsimp only [cls] at hB; rw [hA] at hB; simp at hB
      rcases hB with rfl | rfl
      · exact (hne rfl).elim
      · exact (hG A B).mp (hf A B hA).1
  -- Count the image C = univ.image cls: 2 * |C| = |U| + |L3 L| <= 12 => |C| <= 6!
  set U := Finset.univ.filter fun v : ↑(L3 L) => (f v).isNone
  set M := Finset.univ.filter fun v : ↑(L3 L) => (f v).isSome
  have hUM : U.card + M.card = (L3 L).card := by
    have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset ↑(L3 L))) (p := fun v => (f v).isNone)
    have hMeq : M = Finset.univ.filter fun v : ↑(L3 L) => ¬ (f v).isNone := by
      ext v; simp [M, Option.isSome_iff_ne_none, Option.isNone_iff_eq_none]
    rw [← hMeq, Finset.card_univ, Fintype.card_coe] at this; exact this
  -- Every c in U.image cls has card 1; every c in M.image cls has card 2!
  have hU_img : (U.image cls).card ≤ U.card := Finset.card_image_le
  have hM_img : 2 * (M.image cls).card ≤ M.card := by
    have hfib : ∀ c ∈ M.image cls, 2 ≤ (M.filter fun v => cls v = c).card := fun c hc => by
      obtain ⟨v, hvM, rfl⟩ := Finset.mem_image.mp hc
      obtain ⟨w, hvw⟩ := Option.isSome_iff_exists.mp (Finset.mem_filter.mp hvM).2
      have hwv : f w = some v := (hf v w hvw).2
      have hne : v ≠ w := (hf v w hvw).1.ne
      have hwM : w ∈ M := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hwv]⟩
      have hsub : ({v, w} : Finset _) ⊆ M.filter fun x => cls x = cls v := fun x hx => by
        simp at hx; rcases hx with hx | hx
        · rw [hx]; exact Finset.mem_filter.mpr ⟨hvM, rfl⟩
        · rw [hx]; exact Finset.mem_filter.mpr ⟨hwM, (hcls_eq v w hvw).symm⟩
      have hc2 := Finset.card_le_card hsub; rw [Finset.card_pair hne] at hc2; exact hc2
    have hpart := Finset.card_eq_sum_card_fiberwise (f := cls) (s := M) (t := M.image cls) (fun v hv => Finset.mem_image_of_mem _ hv)
    have h2 : ∑ c ∈ M.image cls, 2 ≤ ∑ c ∈ M.image cls, (M.filter fun v => cls v = c).card := Finset.sum_le_sum hfib
    rw [Finset.sum_const, smul_eq_mul, mul_comm] at h2; omega
  have hall_img : (Finset.univ.image cls).card ≤ 6 := by
    have hsub : Finset.univ.image cls ⊆ U.image cls ∪ M.image cls := fun c hc => by
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hc
      cases h : f v
      · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [h]⟩))
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    omega
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe (Finset.univ.image cls))
  refine ⟨fun v => ⟨(e ⟨cls v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).1,
    lt_of_lt_of_le (e ⟨cls v, Finset.mem_image_of_mem _ (Finset.mem_univ v)⟩).2 hall_img⟩, ?_⟩
  intro A B hne hm heq
  have hceq : cls A = cls B := congrArg Subtype.val (e.injective (Fin.ext (by simpa using congrArg Fin.val heq)))
  obtain ⟨z, hz⟩ := hm
  exact Finset.disjoint_left.mp (hcls_disj A B hne hceq) (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2

-- Helper: merge cliques from pairwise-joining components I into one clique of size >= sum_{C in I} om C!
private lemma exists_clq_of_components (Comps : Finset (Finset (Finset (Fin 13))))
    (hjoin : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → ∀ A ∈ C₁, ∀ B ∈ C₂, (A ∩ B).Nonempty)
    (hdisjC : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂)
    (I : Finset (Finset (Finset (Fin 13)))) (hIsub : I ⊆ Comps)
    (om : Finset (Finset (Fin 13)) → ℕ)
    (hom : ∀ C ∈ I, HasClq C (om C)) :
    HasClq (I.biUnion id) (∑ C ∈ I, om C) := by
  let pickK : Finset (Finset (Fin 13)) → Finset (Finset (Fin 13)) :=
    fun C => if h : C ∈ I then Classical.choose (hom C h) else ∅
  have hKsub : ∀ C ∈ I, pickK C ⊆ C := fun C hC => by dsimp only [pickK]; rw [dif_pos hC]; exact (Classical.choose_spec (hom C hC)).1
  have hKcard : ∀ C ∈ I, (pickK C).card = om C := fun C hC => by dsimp only [pickK]; rw [dif_pos hC]; exact (Classical.choose_spec (hom C hC)).2.1
  have hKclq : ∀ C ∈ I, ∀ A ∈ pickK C, ∀ B ∈ pickK C, A ≠ B → (A ∩ B).Nonempty := fun C hC => by
    dsimp only [pickK]; rw [dif_pos hC]; exact (Classical.choose_spec (hom C hC)).2.2
  refine ⟨I.biUnion pickK, Finset.biUnion_subset.mpr fun C hC => (hKsub C hC).trans (Finset.subset_biUnion_of_mem id hC), ?_, ?_⟩
  · rw [Finset.card_biUnion]
    · exact Finset.sum_congr rfl hKcard
    · intro C₁ h1 C₂ h2 hne
      exact Disjoint.mono (hKsub C₁ h1) (hKsub C₂ h2) (hdisjC C₁ (hIsub h1) C₂ (hIsub h2) hne)
  · intro A hA B hB hAB
    obtain ⟨C₁, hC1, hAC1⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨C₂, hC2, hBC2⟩ := Finset.mem_biUnion.mp hB
    by_cases hCeq : C₁ = C₂
    · subst hCeq; exact hKclq C₁ hC1 A hAC1 B hBC2 hAB
    · exact hjoin C₁ (hIsub hC1) C₂ (hIsub hC2) hCeq A (hKsub C₁ hC1 hAC1) B (hKsub C₂ hC2 hBC2)

-- Helper: extract a subset of exact cardinality k from a clique of size >= k!
private lemma hasClq_le {S : Finset (Finset (Fin 13))} {k₁ k₂ : ℕ} (h : HasClq S k₂) (hle : k₁ ≤ k₂) : HasClq S k₁ := by
  obtain ⟨K, hKsub, hKc, hKclq⟩ := h
  obtain ⟨K', hK'sub, hK'c⟩ := Finset.exists_subset_card_eq (by omega : k₁ ≤ K.card)
  exact ⟨K', hK'sub.trans hKsub, hK'c, fun A hA B hB => hKclq A (hK'sub hA) B (hK'sub hB)⟩

-- Main theorem of Part 1B: chi'(L3) = 7 and |W| = 12 => exists K7 subset L3!
set_option maxHeartbeats 2500000 in
theorem exists_K7_of_H3_H2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (h55 : 55 ≤ L.card) (hW12 : (Wset L).card = 12)
    (hno6 : ¬ HasCol (L3 L) 6) :
    HasClq (L3 L) 7 := by
  set m := (L3 L).card
  have hm_le11 : m ≤ 11 := by
    have h23 := E19N13H3Shared.sum_blockCost_le_23 L hsize hlin hcov h55
    have h2m : 2 * m ≤ ∑ b ∈ L3 L, blockCost b := by
      calc 2 * m = ∑ _b ∈ L3 L, 2 := by simp [m, mul_comm]
        _ ≤ ∑ b ∈ L3 L, blockCost b := Finset.sum_le_sum fun b hb => blockCost_ge_2 (Finset.mem_filter.mp hb).2
    dsimp only [L3, blockCost] at h2m
    omega
  have hm_ge7 : 7 ≤ m := by
    by_contra hlt; exact hno6 (hasCol_of_card_le (L3 L) (by omega))
  -- Case m = 7:
  by_cases hm7 : m = 7
  · refine ⟨L3 L, Subset.rfl, hm7, fun A hA B hB hAB => ?_⟩
    by_contra hem
    have h6 := hasCol_of_exists_disj_pair A B hA hB hAB (Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem))
    exact hno6 (hasCol_mono h6 (by omega))
  -- Case m = 8:
  by_cases hm8 : m = 8
  · -- Disjointness graph on L3 L has no triangle and no 2 disjoint edges -> star -> erase center for K7!
    have hno_tri : ¬ ∃ A ∈ L3 L, ∃ B ∈ L3 L, ∃ C ∈ L3 L, A ≠ B ∧ A ≠ C ∧ B ≠ C ∧ Disjoint A B ∧ Disjoint A C ∧ Disjoint B C := by
      rintro ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC, hd1, hd2, hd3⟩
      have hT : HasCol ({A, B, C} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
        simp at hX hY; rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl
        all_goals first | exact (hne rfl).elim | exact hd1 | exact hd1.symm | exact hd2 | exact hd2.symm | exact hd3 | exact hd3.symm
      have hsub : ({A, B, C} : Finset _) ⊆ L3 L := fun X hX => by simp at hX; rcases hX with rfl | rfl | rfl <;> assumption
      have hR : HasCol (L3 L \ {A, B, C}) 5 := hasCol_of_card_le _ (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_insert_of_notMem (by simp [hAB, hAC]), Finset.card_pair hBC]; omega)
      have hu := hasCol_union hT hR; rw [Finset.union_sdiff_of_subset hsub] at hu; exact hno6 hu
    have hno_2e : ¬ ∃ A ∈ L3 L, ∃ B ∈ L3 L, ∃ C ∈ L3 L, ∃ D ∈ L3 L,
        A ≠ B ∧ A ≠ C ∧ A ≠ D ∧ B ≠ C ∧ B ≠ D ∧ C ≠ D ∧ Disjoint A B ∧ Disjoint C D := by
      rintro ⟨A, hA, B, hB, C, hC, D, hD, hAB, hAC, hAD, hBC, hBD, hCD, hd1, hd2⟩
      have h1 : HasCol ({A, B} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
        simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hne rfl).elim
        · exact hd1
        · exact hd1.symm
        · exact (hne rfl).elim
      have h2 : HasCol ({C, D} : Finset _) 1 := hasCol_one_of_disj fun X hX Y hY hne => by
        simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hne rfl).elim
        · exact hd2
        · exact hd2.symm
        · exact (hne rfl).elim
      have hsub : ({A, B} ∪ {C, D} : Finset _) ⊆ L3 L := fun X hX => by simp at hX; rcases hX with rfl | rfl | rfl | rfl <;> assumption
      have hc4 : ({A, B} ∪ {C, D} : Finset _).card = 4 := by
        rw [Finset.card_union_of_disjoint (by simp [Finset.disjoint_left, hAC, hAD, hBC, hBD]), Finset.card_pair hAB, Finset.card_pair hCD]
      have hR : HasCol (L3 L \ ({A, B} ∪ {C, D})) 4 := hasCol_of_card_le _ (by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hc4]; omega)
      have hu := hasCol_union (hasCol_union h1 h2) hR; rw [Finset.union_sdiff_of_subset hsub] at hu; exact hno6 hu
    by_cases hedg : ∃ A ∈ L3 L, ∃ B ∈ L3 L, A ≠ B ∧ Disjoint A B
    · obtain ⟨A, hA, B, hB, hAB, hdAB⟩ := hedg
      by_cases hA_ex : ∃ C ∈ L3 L, C ≠ A ∧ C ≠ B ∧ Disjoint A C
      · obtain ⟨C, hC, hCA, hCB, hdAC⟩ := hA_ex
        refine ⟨(L3 L).erase A, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hA]; omega, fun X hX Y hY hXY => ?_⟩
        by_contra hem; have hdXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
        have hXS := Finset.mem_of_mem_erase hX; have hXA := Finset.ne_of_mem_erase hX
        have hYS := Finset.mem_of_mem_erase hY; have hYA := Finset.ne_of_mem_erase hY
        by_cases hXB : X = B
        · subst hXB; by_cases hYC : Y = C
          · subst hYC; exact hno_tri ⟨A, hA, X, hXS, Y, hYS, hAB, hCA.symm, hCB.symm, hdAB, hdAC, hdXY⟩
          · exact hno_2e ⟨A, hA, C, hC, X, hXS, Y, hYS, hCA.symm, hAB, hYA.symm, hCB, Ne.symm hYC, hXY, hdAC, hdXY⟩
        · by_cases hYB : Y = B
          · subst hYB; by_cases hXC : X = C
            · subst hXC; exact hno_tri ⟨A, hA, Y, hYS, X, hXS, hAB, hCA.symm, hCB.symm, hdAB, hdAC, hdXY.symm⟩
            · exact hno_2e ⟨A, hA, C, hC, X, hXS, Y, hYS, hCA.symm, hXA.symm, hAB, Ne.symm hXC, hCB, hXY, hdAC, hdXY⟩
          · exact hno_2e ⟨A, hA, B, hB, X, hXS, Y, hYS, hAB, hXA.symm, hYA.symm, Ne.symm hXB, Ne.symm hYB, hXY, hdAB, hdXY⟩
      · refine ⟨(L3 L).erase B, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hB]; omega, fun X hX Y hY hXY => ?_⟩
        by_contra hem; have hdXY : Disjoint X Y := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
        have hXS := Finset.mem_of_mem_erase hX; have hXB := Finset.ne_of_mem_erase hX
        have hYS := Finset.mem_of_mem_erase hY; have hYB := Finset.ne_of_mem_erase hY
        by_cases hXA : X = A
        · subst hXA; exact hA_ex ⟨Y, hYS, hXY.symm, hYB, hdXY⟩
        · by_cases hYA : Y = A
          · subst hYA; exact hA_ex ⟨X, hXS, hXY, hXB, hdXY.symm⟩
          · exact hno_2e ⟨A, hA, B, hB, X, hXS, Y, hYS, hAB, Ne.symm hXA, Ne.symm hYA, hXB.symm, hYB.symm, hXY, hdAB, hdXY⟩
    · obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < (L3 L).card)
      refine ⟨(L3 L).erase v, Finset.erase_subset _ _, by rw [Finset.card_erase_of_mem hv]; omega, fun X hX Y hY hXY => ?_⟩
      by_contra hem; exact hedg ⟨X, Finset.mem_of_mem_erase hX, Y, Finset.mem_of_mem_erase hY, hXY,
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)⟩
  -- Case m in {9, 10, 11}!
  have hm_ge9 : 9 ≤ m := by omega
  have hcb := card_bounds_of_ge9 L hsize hlin hcov h55 (L3 L) Subset.rfl hm_ge9
  have hsz34 : ∀ B ∈ L3 L, B.card = 3 ∨ B.card = 4 := hcb.1
  have h4le1 : ((L3 L).filter fun B => B.card = 4).card ≤ 1 := hcb.2.1
  have hm11_all3 : m = 11 → ∀ B ∈ L3 L, B.card = 3 := hcb.2.2
  -- Define disjointness graph G on ↑(L3 L) and apply OptMCVCPort.tutte_involution_cover!
  let G : SimpleGraph ↑(L3 L) := {
    Adj := fun A B => A ≠ B ∧ Disjoint A.1 B.1
    symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  have hG_adj : ∀ A B : ↑(L3 L), G.Adj A B ↔ Disjoint A.1 B.1 := fun A B =>
    ⟨fun h => h.2, fun hd => ⟨fun h => by
      subst h; have h3 : 3 ≤ A.1.card := (Finset.mem_filter.mp A.2).2
      obtain ⟨v, hv⟩ := Finset.card_pos.mp (by omega : 0 < A.1.card)
      exact Finset.disjoint_left.mp hd hv hv, hd⟩⟩
  have hex_viol : ∃ S : Finset ↑(L3 L),
      S.card + (12 - m) < (((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).coe.oddComponents).ncard := by
    by_contra hno
    push Not at hno
    obtain ⟨f, hf, hunc⟩ := OptMCVCPort.tutte_involution_cover G Finset.univ (12 - m) (fun S => by
      dsimp only
      have hsub : {c ∈ (((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).coe).oddComponents | ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset ↑(L3 L))} =
          (((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).coe).oddComponents := by ext c; simp
      rw [hsub]; exact hno S)
    exact hno6 (six_color_of_matchFn L G hG_adj f hf hunc (by omega))
  obtain ⟨S, hSviol⟩ := hex_viol
  set GS := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).coe
  -- Convert connected components of GS into a Finset Comps of Finset (Finset (Fin 13))!
  let compSet (c : GS.ConnectedComponent) : Finset (Finset (Fin 13)) :=
    (Finset.univ.filter fun x : ↑(L3 L) => ∃ hx : x ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts, GS.connectedComponentMk ⟨x, hx⟩ = c).image Subtype.val
  let Comps : Finset (Finset (Finset (Fin 13))) := (Finset.univ : Finset GS.ConnectedComponent).image compSet
  have hcomp_ne : ∀ c : GS.ConnectedComponent, (compSet c).Nonempty := fun c => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := c.exists_rep
    exact ⟨x.1, Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩, rfl⟩⟩
  have hcomp_sub : ∀ C ∈ Comps, C ⊆ L3 L := fun C hC => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
    intro B hB; obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB; exact x.2
  have hcomp_disjS : ∀ C ∈ Comps, Disjoint C (S.image Subtype.val) := fun C hC => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
    rw [Finset.disjoint_left]; intro B hB hBS
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨y, hyS, hyx⟩ := Finset.mem_image.mp hBS
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    obtain ⟨hxv, _⟩ := (Finset.mem_filter.mp hx).2
    exact hxv.2 hyS
  have hcomp_inj : Function.Injective compSet := fun c₁ c₂ heq => by
    obtain ⟨⟨x, hx⟩, rfl⟩ := c₁.exists_rep
    have hx1 : x.1 ∈ compSet (Quot.mk GS.Reachable ⟨x, hx⟩) :=
      Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, rfl⟩, rfl⟩
    rw [heq] at hx1
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp hx1
    have hxy : y = x := Subtype.ext hyx
    subst hxy
    exact (Finset.mem_filter.mp hy).2.choose_spec
  have hcomp_pwdisj : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → Disjoint C₁ C₂ := fun C₁ h1 C₂ h2 hne => by
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp h2
    rw [Finset.disjoint_left]; intro B hB1 hB2
    obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp hB1
    obtain ⟨y, hy2, hyx⟩ := Finset.mem_image.mp hB2
    have hxy : y = x := Subtype.ext hyx; subst hxy
    have heq1 := (Finset.mem_filter.mp hx1).2.choose_spec
    have heq2 := (Finset.mem_filter.mp hy2).2.choose_spec
    exact hne (congrArg compSet (heq1.symm.trans heq2))
  have hcomp_join : ∀ C₁ ∈ Comps, ∀ C₂ ∈ Comps, C₁ ≠ C₂ → ∀ A ∈ C₁, ∀ B ∈ C₂, (A ∩ B).Nonempty := fun C₁ h1 C₂ h2 hne A hA B hB => by
    obtain ⟨c₁, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨c₂, _, rfl⟩ := Finset.mem_image.mp h2
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
    obtain ⟨hxv, hxc⟩ := (Finset.mem_filter.mp hx).2
    obtain ⟨hyv, hyc⟩ := (Finset.mem_filter.mp hy).2
    by_contra hem
    have hd : Disjoint x.1 y.1 := Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp hem)
    have hadj : GS.Adj ⟨x, hxv⟩ ⟨y, hyv⟩ :=
      SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr ⟨by simp, hxv.2, by simp, hyv.2, (hG_adj x y).mpr hd⟩)
    have hce : c₁ = c₂ := hxc.symm.trans ((SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable).trans hyc)
    exact hne (congrArg compSet hce)
  -- Partition of L3 L \ (S.image Subtype.val) into Comps:
  have hbiU_eq : Comps.biUnion id = L3 L \ S.image Subtype.val := by
    ext B; simp only [Finset.mem_biUnion, id_eq, Finset.mem_sdiff, Finset.mem_image]
    constructor
    · rintro ⟨C, hC, hBC⟩
      exact ⟨hcomp_sub C hC hBC, fun ⟨y, hyS, hyB⟩ => Finset.disjoint_left.mp (hcomp_disjS C hC) hBC (Finset.mem_image.mpr ⟨y, hyS, hyB⟩)⟩
    · rintro ⟨hBL, hBnotS⟩
      have hxv : (⟨B, hBL⟩ : ↑(L3 L)) ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts :=
        ⟨trivial, fun h => hBnotS ⟨⟨B, hBL⟩, h, rfl⟩⟩
      exact ⟨compSet (GS.connectedComponentMk ⟨⟨B, hBL⟩, hxv⟩), Finset.mem_image_of_mem _ (Finset.mem_univ _),
        Finset.mem_image.mpr ⟨⟨B, hBL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxv, rfl⟩, rfl⟩⟩
  set s := S.card
  have hsum_card : ∑ C ∈ Comps, C.card = m - s := by
    have h1 := Finset.card_biUnion (s := Comps) (t := id) (fun C₁ h1 C₂ h2 hne => hcomp_pwdisj C₁ h1 C₂ h2 hne)
    rw [hbiU_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (fun B hB => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB; exact x.2),
      Finset.card_image_of_injective _ Subtype.val_injective] at h1
    exact h1.symm
  -- Count odd components o = (Comps.filter fun C => Odd C.card).card!
  set OddC := Comps.filter fun C => Odd C.card
  set o := OddC.card
  have ho_ge_viol : s + (12 - m) < o := by
    -- Bijection between GS.oddComponents and OddC via compSet!
    have hcard_eq : ∀ c : GS.ConnectedComponent, (compSet c).card = c.supp.ncard := fun c => by
      have h1 : (compSet c).card = (Finset.univ.filter fun x : ↑(L3 L) => ∃ hx : x ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts, GS.connectedComponentMk ⟨x, hx⟩ = c).card :=
        Finset.card_image_of_injective _ Subtype.val_injective
      rw [h1]
      have h2 : c.supp.ncard = (Finset.univ.filter fun v : ↑((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts => GS.connectedComponentMk v = c).card := by
        rw [← Set.ncard_coe_finset]; congr 1; ext v; simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
      rw [h2]
      refine Finset.card_bij (fun x hx => ⟨x, (Finset.mem_filter.mp hx).2.choose⟩) ?_ ?_ ?_
      · intro x hx; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2.choose_spec⟩
      · intro x₁ _ x₂ _ heq; exact congrArg Subtype.val heq
      · intro ⟨x, hx⟩ hmem; exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, (Finset.mem_filter.mp hmem).2⟩, rfl⟩
    have hodd_ncard : GS.oddComponents.ncard = o := by
      have hfin : (Finset.univ.filter fun c : GS.ConnectedComponent => Odd c.supp.ncard).card = GS.oddComponents.ncard := by
        rw [← Set.ncard_coe_finset]; congr 1; ext c
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
        exact (by rw [← Nat.card_coe_set_eq]; rfl : Odd c.supp.ncard ↔ c ∈ GS.oddComponents)
      rw [← hfin]
      refine Finset.card_bij (fun c _ => compSet c) ?_ ?_ ?_
      · intro c hc; refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
        rw [hcard_eq c]; exact (Finset.mem_filter.mp hc).2
      · intro c₁ _ c₂ _ heq; exact hcomp_inj heq
      · intro C hC; obtain ⟨hC1, hCodd⟩ := Finset.mem_filter.mp hC
        obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC1
        exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard_eq c ▸ hCodd⟩, rfl⟩
    rw [← hodd_ncard]; exact hSviol
  -- Parity: m - s and o have the same parity, so o >= s + (14 - m)!
  have ho_ge : s + (14 - m) ≤ o := by
    have hpar : (∑ C ∈ Comps, C.card) % 2 = o % 2 := by
      have hsum_mod : (∑ C ∈ Comps, C.card) % 2 = (∑ C ∈ Comps, C.card % 2) % 2 := by
        induction Comps using Finset.induction_on with
        | empty => simp
        | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha]; omega
      rw [hsum_mod]
      have h1 : ∑ C ∈ Comps, C.card % 2 = o := by
        calc ∑ C ∈ Comps, C.card % 2 = ∑ C ∈ Comps, (if Odd C.card then 1 else 0) :=
              Finset.sum_congr rfl fun C _ => by
                rcases Nat.even_or_odd C.card with ⟨k, hk⟩ | ⟨k, hk⟩
                · rw [hk]; split_ifs with ho
                  · rw [Nat.odd_iff] at ho; omega
                  · omega
                · rw [hk]; split_ifs with ho
                  · omega
                  · exfalso; exact ho ⟨k, rfl⟩
          _ = o := by rw [← Finset.card_filter]
      rw [h1]
    rw [hsum_card] at hpar
    have hs_le : s ≤ m := by have := Finset.card_le_univ S; rw [Fintype.card_coe] at this; exact this
    omega
  -- Also every component C of card = 2 is a disjoint pair (since connected in G)!
  have hcomp_card2_disj : ∀ C ∈ Comps, C.card = 2 → IsDisjSet C := fun C hC h2 => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
    obtain ⟨A, B, hAB, hCeq⟩ := Finset.card_eq_two.mp h2
    have hAC : A ∈ compSet c := (hCeq ▸ by simp); have hBC : B ∈ compSet c := hCeq ▸ by simp
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hAC; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hBC
    obtain ⟨hxv, hxc⟩ := (Finset.mem_filter.mp hx).2; obtain ⟨hyv, hyc⟩ := (Finset.mem_filter.mp hy).2
    have hreach : GS.Reachable ⟨x, hxv⟩ ⟨y, hyv⟩ := SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
    obtain ⟨p⟩ := hreach
    have hxy_ne : (⟨x, hxv⟩ : ↑((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts) ≠ ⟨y, hyv⟩ :=
      fun h => hAB (congrArg (fun z => z.1.1) h)
    -- Walk from x to y in GS (whose component has ONLY {x.1, y.1}) must take first step directly to y!
    cases p with
    | nil => exact (hxy_ne rfl).elim
    | @cons _ z _ hadj _ =>
      have hzC : z.1.1 ∈ compSet c := Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2,
        (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hxc⟩, rfl⟩
      rw [hCeq] at hzC; simp at hzC
      rcases hzC with hzA | hzB
      · exact (hadj.ne (Subtype.ext hzA.symm)).elim
      · have hzy : z = ⟨y, hyv⟩ := Subtype.ext hzB
        subst hzy
        have hd : Disjoint x.1 y.1 := (hG_adj x y).mp (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2
        intro X hX Y hY hne; rw [hCeq] at hX hY; simp at hX hY
        rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
        · exact (hne rfl).elim
        · exact hd
        · exact hd.symm
        · exact (hne rfl).elim
  -- Every component C of card = 3 is either IsDisjSet (chi=1, om=1) OR has a K2 and is 2-colorable (since connected in G => has a disjoint pair)!
  have hcomp_card3 : ∀ C ∈ Comps, C.card = 3 → (IsDisjSet C ∧ HasCol C 1) ∨ (HasClq C 2 ∧ HasCol C 2) := fun C hC h3 => by
    by_cases hd : IsDisjSet C
    · exact Or.inl ⟨hd, hasCol_one_of_disj hd⟩
    · right
      dsimp only [IsDisjSet] at hd; push Not at hd; obtain ⟨A, hA, B, hB, hAB, hnd⟩ := hd
      have hK2 : HasClq C 2 := ⟨{A, B}, fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption, Finset.card_pair hAB,
        fun X hX Y hY hne => by simp at hX hY; rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
                                · exact (hne rfl).elim
                                · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd; exact ⟨z, Finset.mem_inter.mpr ⟨hz1, hz2⟩⟩
                                · obtain ⟨z, hz1, hz2⟩ := Finset.not_disjoint_iff.mp hnd; exact ⟨z, Finset.mem_inter.mpr ⟨hz2, hz1⟩⟩
                                · exact (hne rfl).elim⟩
      -- Connected component of size 3 in G has at least one edge (disjoint pair) => 2-colorable!
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hA; obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hB
      obtain ⟨hxv, hxc⟩ := (Finset.mem_filter.mp hx).2; obtain ⟨hyv, hyc⟩ := (Finset.mem_filter.mp hy).2
      obtain ⟨p⟩ := SimpleGraph.ConnectedComponent.eq.mp (hxc.trans hyc.symm)
      have hxy_ne : (⟨x, hxv⟩ : ↑((⊤ : G.Subgraph).deleteVerts (S : Set ↑(L3 L))).verts) ≠ ⟨y, hyv⟩ :=
        fun h => hAB (congrArg (fun z => z.1.1) h)
      cases p with
      | nil => exact (hxy_ne rfl).elim
      | @cons _ z _ hadj _ =>
        have hzC : z.1.1 ∈ compSet c := Finset.mem_image.mpr ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2,
          (SimpleGraph.ConnectedComponent.eq.mpr hadj.reachable.symm).trans hxc⟩, rfl⟩
        have hxz : x.1 ≠ z.1.1 := fun h => hadj.ne (Subtype.ext (Subtype.ext h))
        have h2col := hasCol_of_exists_disj_pair x.1 z.1.1 hA hzC hxz ((hG_adj x z.1).mp (SimpleGraph.Subgraph.deleteVerts_adj.mp hadj).2.2.2.2)
        rw [h3] at h2col; exact ⟨hK2, h2col⟩
  -- Define om(C) and chi(C) for every C in Comps!
  classical
  let om : Finset (Finset (Fin 13)) → ℕ := fun C =>
    if HasClq C 4 then 4 else if HasClq C 3 then 3 else if HasClq C 2 then 2 else 1
  have hom_clq : ∀ C ∈ Comps, HasClq C (om C) := fun C hC => by
    dsimp only [om]; split_ifs with h4 h3 h2
    · exact h4
    · exact h3
    · exact h2
    · obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨A, hA⟩ := hcomp_ne c
      exact ⟨{A}, Finset.singleton_subset_iff.mpr hA, Finset.card_singleton A, fun X hX Y hY hne => by simp at hX hY; subst hX; subst hY; exact (hne rfl).elim⟩
  have hom_ge1 : ∀ C ∈ Comps, 1 ≤ om C := fun C _ => by dsimp only [om]; split_ifs <;> omega
  -- If sum_{C in Comps} om C >= 7, DONE (exists K7)!
  by_cases hsum7 : 7 ≤ ∑ C ∈ Comps, om C
  · obtain ⟨K, hKsub, hKc, hKclq⟩ := exists_clq_of_components Comps hcomp_join hcomp_pwdisj Comps Subset.rfl om hom_clq
    exact hasClq_le ⟨K, hKsub.trans (by rw [hbiU_eq]; exact Finset.sdiff_subset), hKc, hKclq⟩ hsum7
  -- Otherwise sum_{C in Comps} om C <= 6! Derive False!
  exfalso
  have hsum_om_le6 : ∑ C ∈ Comps, om C ≤ 6 := by omega
  have hktot_le6 : Comps.card ≤ 6 := by
    have h1 : Comps.card ≤ ∑ C ∈ Comps, om C := by
      calc Comps.card = ∑ _C ∈ Comps, 1 := by simp
        _ ≤ ∑ C ∈ Comps, om C := Finset.sum_le_sum hom_ge1
    omega
  -- Define chi(C) with HasCol C (chi C):
  let chi : Finset (Finset (Fin 13)) → ℕ := fun C =>
    if HasCol C 1 then 1 else if HasCol C 2 then 2 else if HasCol C 3 then 3 else C.card
  have hchi_col : ∀ C ∈ Comps, HasCol C (chi C) := fun C _ => by
    dsimp only [chi]; split_ifs with h1 h2 h3
    · exact h1
    · exact h2
    · exact h3
    · exact hasCol_of_card_le C le_rfl
  have hsum_chi_ge7 : 7 ≤ s + ∑ C ∈ Comps, chi C := by
    by_contra hlt
    have hScol : HasCol (S.image Subtype.val) s := hasCol_of_card_le _ (by rw [Finset.card_image_of_injective _ Subtype.val_injective])
    have hRcol : HasCol (Comps.biUnion id) (∑ C ∈ Comps, chi C) := hasCol_biUnion Comps id chi hchi_col
    have hu := hasCol_union hScol hRcol
    rw [hbiU_eq, Finset.union_sdiff_of_subset (fun B hB => by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hB; exact x.2)] at hu
    exact hno6 (hasCol_mono hu (by omega))
  -- General geometric bridge lemmas on subsets I subset Comps!
  have hR_card : ∀ I ⊆ Comps, ((Comps \ I).biUnion id).card = ∑ C ∈ Comps \ I, C.card := fun I _ =>
    Finset.card_biUnion (fun C₁ h1 C₂ h2 hne => hcomp_pwdisj C₁ (Finset.mem_sdiff.mp h1).1 C₂ (Finset.mem_sdiff.mp h2).1 hne)
  have hR_disj : ∀ I ⊆ Comps, Disjoint (I.biUnion id) ((Comps \ I).biUnion id) := fun I hI => by
    rw [Finset.disjoint_left]; intro B h1 h2
    obtain ⟨C₁, hC1, hBC1⟩ := Finset.mem_biUnion.mp h1
    obtain ⟨C₂, hC2, hBC2⟩ := Finset.mem_biUnion.mp h2
    have hne : C₁ ≠ C₂ := fun h => (Finset.mem_sdiff.mp hC2).2 (h ▸ hC1)
    exact Finset.disjoint_left.mp (hcomp_pwdisj C₁ (hI hC1) C₂ (Finset.mem_sdiff.mp hC2).1 hne) hBC1 hBC2
  have hR_meet : ∀ I ⊆ Comps, ∀ A ∈ I.biUnion id, ∀ B ∈ (Comps \ I).biUnion id, (A ∩ B).Nonempty := fun I hI A hA B hB => by
    obtain ⟨C₁, hC1, hAC1⟩ := Finset.mem_biUnion.mp hA
    obtain ⟨C₂, hC2, hBC2⟩ := Finset.mem_biUnion.mp hB
    have hne : C₁ ≠ C₂ := fun h => (Finset.mem_sdiff.mp hC2).2 (h ▸ hC1)
    exact hcomp_join C₁ (hI hC1) C₂ (Finset.mem_sdiff.mp hC2).1 hne A hAC1 B hBC2
  -- Bridge 1 (K4_join): sum_{C in I} om C >= 4 => sum_{C in Comps \ I} C.card <= 4!
  have hK4_join : ∀ I ⊆ Comps, 4 ≤ ∑ C ∈ I, om C → ∑ C ∈ Comps \ I, C.card ≤ 4 := fun I hI h4 => by
    obtain ⟨K, hKsub, hK4, hKclq⟩ := hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun C hC => hom_clq C (hI hC))) h4
    set R := (Comps \ I).biUnion id
    have hKsubL : K ⊆ L3 L := hKsub.trans (Finset.biUnion_subset.mpr fun C hC => hcomp_sub C (hI hC))
    have hRsubL : R ⊆ L3 L := Finset.biUnion_subset.mpr fun C hC => hcomp_sub C (Finset.mem_sdiff.mp hC).1
    have hKR : Disjoint K R := Disjoint.mono_left hKsub (hR_disj I hI)
    have hKR_sub : K ∪ R ⊆ L3 L := Finset.union_subset hKsubL hRsubL
    have hres := K4_join_bound L hlin hW12 K R hKsubL hRsubL hKR hK4 hKclq
      (fun C hC A hA => by rw [Finset.inter_comm]; exact hR_meet I hI A (hKsub hA) C hC)
      (fun B hB => hsz34 B (hKR_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKR_sub)).trans h4le1)
    rw [hR_card I hI] at hres; exact hres
  -- Bridge 2 (K3_join): sum_{C in I} om C >= 3 => sum_{C in Comps \ I} C.card <= 6, and if = 6 then exists C in Comps \ I with sum_{C' != C} C'.card <= 2!
  have hK3_join : ∀ I ⊆ Comps, 3 ≤ ∑ C ∈ I, om C →
      ∑ C ∈ Comps \ I, C.card ≤ 6 ∧
      (∑ C ∈ Comps \ I, C.card = 6 → ∃ C ∈ Comps \ I, ∑ C' ∈ (Comps \ I).erase C, C'.card ≤ 2) := fun I hI h3 => by
    obtain ⟨K, hKsub, hK3, hKclq⟩ := hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun C hC => hom_clq C (hI hC))) h3
    set R := (Comps \ I).biUnion id
    have hKsubL : K ⊆ L3 L := hKsub.trans (Finset.biUnion_subset.mpr fun C hC => hcomp_sub C (hI hC))
    have hRsubL : R ⊆ L3 L := Finset.biUnion_subset.mpr fun C hC => hcomp_sub C (Finset.mem_sdiff.mp hC).1
    have hKR : Disjoint K R := Disjoint.mono_left hKsub (hR_disj I hI)
    have hKR_sub : K ∪ R ⊆ L3 L := Finset.union_subset hKsubL hRsubL
    have hres := K3_join_bound L hlin hW12 K R hKsubL hRsubL hKR hK3 hKclq
      (fun C hC A hA => by rw [Finset.inter_comm]; exact hR_meet I hI A (hKsub hA) C hC)
      (fun B hB => hsz34 B (hKR_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKR_sub)).trans h4le1)
    rw [hR_card I hI] at hres
    refine ⟨hres.1, fun h6 => ?_⟩
    obtain ⟨B0, hB0R, hdeg2⟩ := hres.2.1 h6
    obtain ⟨C0, hC0, hB0C0⟩ := Finset.mem_biUnion.mp hB0R
    refine ⟨C0, hC0, ?_⟩
    -- Every block in ((Comps \ I).erase C0).biUnion id meets B0 (different component!), so sum_{C' != C0} C'.card <= (R.erase B0 filter meets B0).card <= 2!
    have hsub : ((Comps \ I).erase C0).biUnion id ⊆ InterGraph R B0 := by
      intro B' hB'; obtain ⟨C', hC', hB'C'⟩ := Finset.mem_biUnion.mp hB'
      have hC's := Finset.mem_of_mem_erase hC'; have hC'ne := Finset.ne_of_mem_erase hC'
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun heq => Finset.disjoint_left.mp
        (hcomp_pwdisj C' (Finset.mem_sdiff.mp hC's).1 C0 (Finset.mem_sdiff.mp hC0).1 hC'ne) hB'C' (heq ▸ hB0C0),
        Finset.mem_biUnion.mpr ⟨C', hC's, hB'C'⟩⟩,
        hcomp_join C' (Finset.mem_sdiff.mp hC's).1 C0 (Finset.mem_sdiff.mp hC0).1 hC'ne B' hB'C' B0 hB0C0⟩
    have hc := (Finset.card_le_card hsub).trans hdeg2
    have hcard_er := Finset.card_biUnion (s := (Comps \ I).erase C0) (t := id)
      (fun C₁ h1 C₂ h2 hne => hcomp_pwdisj C₁ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h1)).1
        C₂ (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase h2)).1 hne)
    rw [hcard_er] at hc
    exact hc
  -- Bridge 3 (no_K5_join_3K1): sum_{C in I} om C >= 5 => no C in Comps \ I has card = 3 and IsDisjSet C!
  have hK5_3ind : ∀ I ⊆ Comps, 5 ≤ ∑ C ∈ I, om C → ∀ C ∈ Comps \ I, ¬ (C.card = 3 ∧ IsDisjSet C) := fun I hI h5 C hC ⟨hC3, hCd⟩ => by
    obtain ⟨K, hKsub, hK5, hKclq⟩ := hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun X hX => hom_clq X (hI hX))) h5
    have hKsubL : K ⊆ L3 L := hKsub.trans (Finset.biUnion_subset.mpr fun X hX => hcomp_sub X (hI hX))
    have hCsubL : C ⊆ L3 L := hcomp_sub C (Finset.mem_sdiff.mp hC).1
    have hKC : Disjoint K C := Disjoint.mono hKsub (Finset.subset_biUnion_of_mem id hC) (hR_disj I hI)
    have hKC_sub : K ∪ C ⊆ L3 L := Finset.union_subset hKsubL hCsubL
    exact no_K5_join_3K1 L hlin hW12 K C hKsubL hCsubL hKC hK5 hC3 hKclq hCd
      (fun A hA X hX => hR_meet I hI A (hKsub hA) X (Finset.mem_biUnion.mpr ⟨C, hC, hX⟩))
      (fun B hB => hsz34 B (hKC_sub hB)) ((Finset.card_le_card (Finset.filter_subset_filter _ hKC_sub)).trans h4le1)
  -- Bridge 4 (K2_join_all3): m = 11 => sum_{C in I} om C >= 2 => sum_{C in Comps \ I} C.card <= 7!
  have hK2_11 : m = 11 → ∀ I ⊆ Comps, 2 ≤ ∑ C ∈ I, om C → ∑ C ∈ Comps \ I, C.card ≤ 7 := fun hm11 I hI h2 => by
    obtain ⟨K, hKsub, hK2, hKclq⟩ := hasClq_le (exists_clq_of_components Comps hcomp_join hcomp_pwdisj I hI om (fun X hX => hom_clq X (hI hX))) h2
    obtain ⟨A, B, hAB, hKeq⟩ := Finset.card_eq_two.mp hK2
    have hAK : A ∈ K := (hKeq ▸ by simp); have hBK : B ∈ K := hKeq ▸ by simp
    set R := (Comps \ I).biUnion id
    have hKsubL : K ⊆ L3 L := hKsub.trans (Finset.biUnion_subset.mpr fun X hX => hcomp_sub X (hI hX))
    have hRsubL : R ⊆ L3 L := Finset.biUnion_subset.mpr fun X hX => hcomp_sub X (Finset.mem_sdiff.mp hX).1
    have hKR : Disjoint K R := Disjoint.mono_left hKsub (hR_disj I hI)
    have hres := K2_join_bound_all3 L hlin hW12 A B (hKsubL hAK) (hKsubL hBK) hAB (hKclq A hAK B hBK hAB)
      (hm11_all3 hm11 A (hKsubL hAK)) (hm11_all3 hm11 B (hKsubL hBK)) R hRsubL
      (fun h => Finset.disjoint_left.mp hKR hAK h) (fun h => Finset.disjoint_left.mp hKR hBK h)
      (fun X hX => hm11_all3 hm11 X (hRsubL hX))
      (fun X hX => by rw [Finset.inter_comm]; exact hR_meet I hI A (hKsub hAK) X hX)
      (fun X hX => by rw [Finset.inter_comm]; exact hR_meet I hI B (hKsub hBK) X hX)
    rw [hR_card I hI] at hres; exact hres
  -- Helper properties of chi and om by component size:
  have hcard_pos : ∀ C ∈ Comps, 1 ≤ C.card := fun C hC => by
    obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hC; exact Finset.card_pos.mpr (hcomp_ne c)
  have hchi_le1_of_12 : ∀ C ∈ Comps, C.card ≤ 2 → chi C = 1 := fun C hC hle => by
    have hpos := hcard_pos C hC
    have h1 : HasCol C 1 := by
      have : C.card = 1 ∨ C.card = 2 := by omega
      rcases this with h1 | h2
      · exact hasCol_of_card_le C (by omega)
      · exact hasCol_one_of_disj (hcomp_card2_disj C hC h2)
    dsimp only [chi]; rw [if_pos h1]
  have hcard3_prop : ∀ C ∈ Comps, C.card = 3 → (om C = 1 ∧ chi C = 1 ∧ IsDisjSet C) ∨ (2 ≤ om C ∧ chi C ≤ 2) := fun C hC h3 => by
    rcases hcomp_card3 C hC h3 with ⟨hd, h1⟩ | ⟨hK2, h2⟩
    · left; refine ⟨?_, by dsimp only [chi]; rw [if_pos h1], hd⟩
      have hno2 : ¬ HasClq C 2 := fun ⟨K, hKs, hKc, hKclq⟩ => by
        obtain ⟨A, B, hAB, hKeq⟩ := Finset.card_eq_two.mp hKc
        obtain ⟨z, hz⟩ := hKclq A (hKeq ▸ by simp) B (hKeq ▸ by simp) hAB
        exact Finset.disjoint_left.mp (hd A (hKs (hKeq ▸ by simp)) B (hKs (hKeq ▸ by simp)) hAB) (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
      have hno3 : ¬ HasClq C 3 := fun h => hno2 (hasClq_le h (by omega))
      have hno4 : ¬ HasClq C 4 := fun h => hno2 (hasClq_le h (by omega))
      dsimp only [om]; simp [hno4, hno3, hno2]
    · right; refine ⟨?_, ?_⟩
      · dsimp only [om]; split_ifs <;> omega
      · dsimp only [chi]; split_ifs <;> omega
  have hcard4_prop : ∀ C ∈ Comps, C.card = 4 → (om C = 1 ∧ chi C = 1) ∨ (2 ≤ om C ∧ chi C ≤ 3) ∨ (om C = 4) := fun C _ h4 => by
    rcases classify_card4 C h4 with ⟨_, h1⟩ | ⟨hK2, h3⟩ | ⟨hK4, _⟩
    · left; refine ⟨?_, by dsimp only [chi]; rw [if_pos h1]⟩
      -- If om C >= 2, that contradicts chi C = 1!
      have hno2 : ¬ HasClq C 2 := fun ⟨K, hKs, hKc, hKclq⟩ => by
        obtain ⟨A, B, hAB, hKeq⟩ := Finset.card_eq_two.mp hKc
        obtain ⟨f, hf⟩ := h1
        have := hf ⟨A, hKs (hKeq ▸ by simp)⟩ ⟨B, hKs (hKeq ▸ by simp)⟩ (fun h => hAB (congrArg Subtype.val h)) (hKclq A (hKeq ▸ by simp) B (hKeq ▸ by simp) hAB)
        exact this (Subsingleton.elim _ _)
      have hno3 : ¬ HasClq C 3 := fun h => hno2 (hasClq_le h (by omega))
      have hno4 : ¬ HasClq C 4 := fun h => hno2 (hasClq_le h (by omega))
      dsimp only [om]; simp [hno4, hno3, hno2]
    · right; left; exact ⟨by dsimp only [om]; split_ifs <;> omega, by dsimp only [chi]; split_ifs <;> omega⟩
    · right; right; dsimp only [om]; rw [if_pos hK4]
  have hcard5_prop : ∀ C ∈ Comps, C.card = 5 → (chi C ≤ 2) ∨ (3 ≤ om C ∧ chi C ≤ 3) ∨ (HasC5Disj C ∧ 2 ≤ om C ∧ chi C ≤ 3) ∨ (om C = 4) := fun C _ h5 => by
    rcases classify_card5 C h5 with h2 | ⟨hK3, h3⟩ | ⟨hc5, hK2, h3⟩ | hK4
    · left; dsimp only [chi]; split_ifs <;> omega
    · right; left; exact ⟨by dsimp only [om]; split_ifs <;> omega, by dsimp only [chi]; split_ifs <;> omega⟩
    · right; right; left; exact ⟨hc5, by dsimp only [om]; split_ifs <;> omega, by dsimp only [chi]; split_ifs <;> omega⟩
    · right; right; right; dsimp only [om]; rw [if_pos hK4]
  -- Now finish by case split on Comps.card in {3, 4, 5, 6}!
  have ho_le_k : o ≤ Comps.card := Finset.card_le_card (Finset.filter_subset _ _)
  have hktot_ge3 : 3 ≤ Comps.card := by omega
  have hktot_cases : Comps.card = 3 ∨ Comps.card = 4 ∨ Comps.card = 5 ∨ Comps.card = 6 := by omega
  rcases hktot_cases with hk3 | hk4 | hk5 | hk6
  · -- CASE Comps.card = 3: forces m = 11, s = 0, o = 3 (all 3 components odd, sum = 11)!
    have hm11 : m = 11 := by omega
    have hs0 : s = 0 := by omega
    have ho3 : o = 3 := by omega
    have hall_odd : ∀ C ∈ Comps, Odd C.card := fun C hC => by
      have heq : OddC = Comps := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
      rw [← heq] at hC; exact (Finset.mem_filter.mp hC).2
    obtain ⟨C1, C2, C3, h12, h13, h23, hCeq⟩ := Finset.card_eq_three.mp hk3
    have hC1 : C1 ∈ Comps := (hCeq ▸ by simp); have hC2 : C2 ∈ Comps := (hCeq ▸ by simp); have hC3 : C3 ∈ Comps := hCeq ▸ by simp
    have hsum11 : C1.card + C2.card + C3.card = 11 := by
      rw [hCeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum_card; omega
    have hchi7 : 7 ≤ chi C1 + chi C2 + chi C3 := by
      rw [hCeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum_chi_ge7; omega
    have hom6 : om C1 + om C2 + om C3 ≤ 6 := by
      rw [hCeq, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at hsum_om_le6; omega
    -- Helper: kill any (A, B, C) permutation of {C1, C2, C3} with A.card >= B.card >= C.card!
    have hkill3 : ∀ A B D : Finset (Finset (Fin 13)), Comps = {A, B, D} → A ≠ B → A ≠ D → B ≠ D →
        A.card ≥ B.card → B.card ≥ D.card → False := fun A B D hEq hAB hAD hBD hge1 hge2 => by
      have hA : A ∈ Comps := (hEq ▸ by simp); have hB : B ∈ Comps := (hEq ▸ by simp); have hD : D ∈ Comps := hEq ▸ by simp
      have hsum : A.card + B.card + D.card = 11 := by
        rw [hEq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at hsum_card; omega
      have hchi : 7 ≤ chi A + chi B + chi D := by
        rw [hEq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at hsum_chi_ge7; omega
      have hAodd := hall_odd A hA; have hBodd := hall_odd B hB; have hDodd := hall_odd D hD
      have hAp := hcard_pos A hA; have hBp := hcard_pos B hB; have hDp := hcard_pos D hD
      -- Only 4 odd triples (a >= b >= d >= 1, a+b+d=11): (9,1,1), (7,3,1), (5,5,1), (5,3,3)!
      have hcases : (A.card = 9 ∧ B.card = 1 ∧ D.card = 1) ∨ (A.card = 7 ∧ B.card = 3 ∧ D.card = 1) ∨
          (A.card = 5 ∧ B.card = 5 ∧ D.card = 1) ∨ (A.card = 5 ∧ B.card = 3 ∧ D.card = 3) := by
        rcases hAodd with ⟨ka, hka⟩; rcases hBodd with ⟨kb, hkb⟩; rcases hDodd with ⟨kd, hkd⟩; omega
      rcases hcases with ⟨h9, h1, h1'⟩ | ⟨h7, h3, h1⟩ | ⟨h5, h5', h1⟩ | ⟨h5, h3, h3'⟩
      · -- (9, 1, 1): {B, D} has sum om >= 2 joining A (card 9 > 7) => K2_join_all3!
        have hI : ({B, D} : Finset _) ⊆ Comps := fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption
        have h2 : 2 ≤ ∑ X ∈ ({B, D} : Finset _), om X := by rw [Finset.sum_pair hBD]; have := hom_ge1 B hB; have := hom_ge1 D hD; omega
        have hle7 := hK2_11 hm11 {B, D} hI h2
        have hsd : Comps \ {B, D} = {A} := by
          ext X; rw [hEq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨rfl | rfl | rfl, hnot⟩; rfl; exact (hnot (Or.inl rfl)).elim; exact (hnot (Or.inr rfl)).elim
          · rintro rfl; exact ⟨Or.inl rfl, by simp [hAB, hAD]⟩
        rw [hsd, Finset.sum_singleton] at hle7; omega
      · -- (7, 3, 1): if B has om >= 2 then {B, D} has om >= 3 joining A (7 > 6); else B is 3K1 => no_7_3_1!
        rcases hcard3_prop B hB h3 with ⟨_, _, hBd⟩ | ⟨hBom2, _⟩
        · obtain ⟨E, hDeq⟩ := Finset.card_eq_one.mp h1
          have hED : E ∈ D := hDeq ▸ Finset.mem_singleton_self E
          have h6 := no_7_3_1 L hlin E (hcomp_sub D hD hED) (hm11_all3 hm11 E (hcomp_sub D hD hED))
            B (hcomp_sub B hB) h3 (fun X hX => hm11_all3 hm11 X (hcomp_sub B hB hX)) hBd
            (fun X hX => hcomp_join D hD B hB hBD.symm E hED X hX)
            A (hcomp_sub A hA) (fun X hX => hm11_all3 hm11 X (hcomp_sub A hA hX))
            (fun X hX heq => Finset.disjoint_left.mp (hcomp_pwdisj A hA D hD hAD) hX (heq ▸ hED))
            (hcomp_pwdisj A hA B hB hAB)
            (fun X hX => hcomp_join A hA D hD hAD X hX E hED)
            (fun X hX Y hY => hcomp_join A hA B hB hAB X hX Y hY)
          omega
        · have hI : ({B, D} : Finset _) ⊆ Comps := fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption
          have h3o : 3 ≤ ∑ X ∈ ({B, D} : Finset _), om X := by rw [Finset.sum_pair hBD]; have := hom_ge1 D hD; omega
          have hle6 := (hK3_join {B, D} hI h3o).1
          have hsd : Comps \ {B, D} = {A} := by
            ext X; rw [hEq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩; rfl; exact (hnot (Or.inl rfl)).elim; exact (hnot (Or.inr rfl)).elim
            · rintro rfl; exact ⟨Or.inl rfl, by simp [hAB, hAD]⟩
          rw [hsd, Finset.sum_singleton] at hle6; omega
      · -- (5, 5, 1): classify A and B!
        have hDchi : chi D = 1 := hchi_le1_of_12 D hD (by omega)
        have hno_om3 : ∀ X Y : Finset (Finset (Fin 13)), X ∈ Comps → Y ∈ Comps → Comps = {X, Y, D} →
            X ≠ Y → X ≠ D → Y ≠ D → Y.card = 5 → 3 ≤ om X → False := fun X Y hX hY hEq' hXY hXD hYD hY5 hX3 => by
          have hI : ({X, D} : Finset _) ⊆ Comps := fun Z hZ => by simp at hZ; rcases hZ with rfl | rfl <;> assumption
          have h4o : 4 ≤ ∑ Z ∈ ({X, D} : Finset _), om Z := by rw [Finset.sum_pair hXD]; have := hom_ge1 D hD; omega
          have hle4 := hK4_join {X, D} hI h4o
          have hsd : Comps \ {X, D} = {Y} := by
            ext Z; rw [hEq']; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩; exact (hnot (Or.inl rfl)).elim; rfl; exact (hnot (Or.inr rfl)).elim
            · rintro rfl; exact ⟨Or.inr (Or.inl rfl), by simp [hXY.symm, hYD]⟩
          rw [hsd, Finset.sum_singleton] at hle4; omega
        have hEq_sym : Comps = {B, A, D} := by rw [hEq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
        rcases hcard5_prop A hA h5 with hA2 | ⟨hA3, _⟩ | ⟨hAC5, _, hA3⟩ | hA4
        · rcases hcard5_prop B hB h5' with hB2 | ⟨hB3, _⟩ | ⟨_, _, hB3⟩ | hB4
          · omega
          · exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 hB3
          · omega
          · exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 (by omega)
        · exact hno_om3 A B hA hB hEq hAB hAD hBD h5' hA3
        · rcases hcard5_prop B hB h5' with hB2 | ⟨hB3, _⟩ | ⟨hBC5, _, _⟩ | hB4
          · omega
          · exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 hB3
          · -- BOTH A and B are C5! Apply no_C5_join_C5_join_K1!
            obtain ⟨E, hDeq⟩ := Finset.card_eq_one.mp h1
            have hED : E ∈ D := hDeq ▸ Finset.mem_singleton_self E
            obtain ⟨C1', hC1inj, hC1m, hC1d⟩ := hAC5
            obtain ⟨C2', _, hC2m, hC2d⟩ := hBC5
            exact no_C5_join_C5_join_K1 L hlin E (hcomp_sub D hD hED) (hm11_all3 hm11 E (hcomp_sub D hD hED))
              C1' C2' (fun i => hcomp_sub A hA (hC1m i)) (fun i => hcomp_sub B hB (hC2m i))
              (fun i => hm11_all3 hm11 _ (hcomp_sub A hA (hC1m i))) (fun i => hm11_all3 hm11 _ (hcomp_sub B hB (hC2m i)))
              hC1d hC2d hC1inj
              (fun i heq => Finset.disjoint_left.mp (hcomp_pwdisj A hA D hD hAD) (hC1m i) (heq ▸ hED))
              (fun i heq => Finset.disjoint_left.mp (hcomp_pwdisj B hB D hD hBD) (hC2m i) (heq ▸ hED))
              (fun i => hcomp_join A hA D hD hAD _ (hC1m i) E hED)
              (fun i => hcomp_join B hB D hD hBD _ (hC2m i) E hED)
              (fun i j => hcomp_join A hA B hB hAB _ (hC1m i) _ (hC2m j))
          · exact hno_om3 B A hB hA hEq_sym hAB.symm hBD hAD h5 (by omega)
        · exact hno_om3 A B hA hB hEq hAB hAD hBD h5' (by omega)
      · -- (5, 3, 3): if om A = 4 then A joins {B, D} (6 > 4); else chi A <= 3 => BOTH B, D have chi=2 (om >= 2) => {B, D} joins A (5 > 4)!
        have hA_no4 : om A ≠ 4 := fun h4 => by
          have hle4 := hK4_join {A} (Finset.singleton_subset_iff.mpr hA) (by simp [h4])
          have hsd : Comps \ {A} = {B, D} := by
            ext X; rw [hEq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl, hnot⟩; exact (hnot rfl).elim; exact Or.inl rfl; exact Or.inr rfl
            · rintro (rfl | rfl); exact ⟨Or.inr (Or.inl rfl), hAB.symm⟩; exact ⟨Or.inr (Or.inr rfl), hAD.symm⟩
          rw [hsd, Finset.sum_pair hBD] at hle4; omega
        have hAchi : chi A ≤ 3 := by rcases hcard5_prop A hA h5 with h | ⟨_, h⟩ | ⟨_, _, h⟩ | h <;> omega
        rcases hcard3_prop B hB h3 with ⟨_, hB1, _⟩ | ⟨hBom2, hB2⟩
        · rcases hcard3_prop D hD h3' with ⟨_, hD1, _⟩ | ⟨_, hD2⟩ <;> omega
        · rcases hcard3_prop D hD h3' with ⟨_, hD1, _⟩ | ⟨hDom2, _⟩
          · omega
          · have hI : ({B, D} : Finset _) ⊆ Comps := fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption
            have hle4 := hK4_join {B, D} hI (by rw [Finset.sum_pair hBD]; omega)
            have hsd : Comps \ {B, D} = {A} := by
              ext X; rw [hEq]; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl, hnot⟩; rfl; exact (hnot (Or.inl rfl)).elim; exact (hnot (Or.inr rfl)).elim
              · rintro rfl; exact ⟨Or.inl rfl, by simp [hAB, hAD]⟩
            rw [hsd, Finset.sum_singleton] at hle4; omega
    -- Sort {C1, C2, C3} by card and apply hkill3!
    by_cases h12c : C1.card ≥ C2.card
    · by_cases h23c : C2.card ≥ C3.card
      · exact hkill3 C1 C2 C3 hCeq h12 h13 h23 h12c h23c
      · by_cases h13c : C1.card ≥ C3.card
        · exact hkill3 C1 C3 C2 (by rw [hCeq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h13 h12 h23.symm h13c (by omega)
        · exact hkill3 C3 C1 C2 (by rw [hCeq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h13.symm h23.symm h12 (by omega) h12c
    · by_cases h13c : C1.card ≥ C3.card
      · exact hkill3 C2 C1 C3 (by rw [hCeq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h12.symm h23 h13 (by omega) h13c
      · by_cases h23c : C2.card ≥ C3.card
        · exact hkill3 C2 C3 C1 (by rw [hCeq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h23 h12.symm h13.symm h23c (by omega)
        · exact hkill3 C3 C2 C1 (by rw [hCeq]; ext X; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) h23.symm h13.symm h12.symm (by omega) (by omega)
  · -- CASE Comps.card = 4: m - s >= 10, s <= 1!
    have hms10 : 10 ≤ m - s := by omega
    have hs1 : s ≤ 1 := by omega
    -- No component has om >= 3!
    have hom_le2 : ∀ C ∈ Comps, om C ≤ 2 := fun C hC => by
      by_contra hgt
      have h3 : 3 ≤ om C := by omega
      by_cases h4 : om C = 4
      · -- C alone joins Comps.erase C (card sum = m - s - C.card >= 5? Note om C = 4 => C.card <= 5? Wait what if C.card >= 6?!)
        -- If C.card >= 6, then Comps.erase C (3 comps, sum om >= 3) joins C (card >= 6)!
        have hsd : Comps \ {C} = Comps.erase C := by ext X; simp [and_comm]
        have hle4 := hK4_join {C} (Finset.singleton_subset_iff.mpr hC) (by simp [h4])
        rw [hsd] at hle4
        have hsum_er : ∑ X ∈ Comps.erase C, X.card + C.card = m - s := by rw [add_comm, Finset.add_sum_erase _ _ hC, hsum_card]
        -- So C.card >= 6!
        have hC6 : 6 ≤ C.card := by omega
        -- Comps.erase C has card 3, sum om >= 3, joining C (card >= 6)!
        have hI : Comps.erase C ⊆ Comps := Finset.erase_subset _ _
        have h3' : 3 ≤ ∑ X ∈ Comps.erase C, om X := by
          have : (Comps.erase C).card ≤ ∑ X ∈ Comps.erase C, om X := by
            calc (Comps.erase C).card = ∑ _X ∈ Comps.erase C, 1 := by simp
              _ ≤ ∑ X ∈ Comps.erase C, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
          rw [Finset.card_erase_of_mem hC, hk4] at this; exact this
        have hle6 := (hK3_join (Comps.erase C) hI h3').1
        have hsd2 : Comps \ Comps.erase C = {C} := by ext X; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hC, fun hne _ => hne h⟩⟩
        rw [hsd2, Finset.sum_singleton] at hle6
        -- So C.card = 6 (EVEN!) => o <= 3 => m = 11, s = 0, sum_er = 5!
        have hCeq6 : C.card = 6 := by omega
        have hCeven : ¬ Odd C.card := by rw [hCeq6]; rintro ⟨k, hk⟩; omega
        have ho3 : o ≤ 3 := by
          have hsub : OddC ⊆ Comps.erase C := fun X hX => Finset.mem_erase.mpr ⟨fun h => hCeven (h ▸ (Finset.mem_filter.mp hX).2), (Finset.mem_filter.mp hX).1⟩
          have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hC, hk4] at this; exact this
        have hm11 : m = 11 := by omega
        -- Pick ANY 2 components of Comps.erase C (sum om >= 2, sum card <= 4? No, 3 comps summing to 5 => min two sum to <= 3! Wait: sum of 3 pos ints = 5 => largest is <= 3, so sum of TWO smallest is <= 3, leaving >= 2 + 6 = 8 > 7 => contradicts K2_join_all3!)
        obtain ⟨A, B, D, hAB, hAD, hBD, hEeq⟩ := Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hC, hk4] : (Comps.erase C).card = 3)
        have hAe : A ∈ Comps.erase C := (hEeq ▸ by simp); have hBe : B ∈ Comps.erase C := (hEeq ▸ by simp); have hDe : D ∈ Comps.erase C := hEeq ▸ by simp
        have hAp := hcard_pos A (Finset.mem_of_mem_erase hAe); have hBp := hcard_pos B (Finset.mem_of_mem_erase hBe); have hDp := hcard_pos D (Finset.mem_of_mem_erase hDe)
        have h5 : A.card + B.card + D.card = 5 := by rw [hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at hsum_er; omega
        -- One of {A, B, D} has card >= 2 (say X), and the other two {Y, Z} have sum om >= 2 joining {C, X} (sum >= 8 > 7)!
        have hkill2 : ∀ X Y Z : Finset (Finset (Fin 13)), Comps.erase C = {X, Y, Z} → X ≠ Y → X ≠ Z → Y ≠ Z → 2 ≤ X.card → False :=
          fun X Y Z hE' hXY hXZ hYZ hX2 => by
            have hXe : X ∈ Comps.erase C := by rw [hE']; simp
            have hYe : Y ∈ Comps.erase C := by rw [hE']; simp
            have hZe : Z ∈ Comps.erase C := by rw [hE']; simp
            have hY : Y ∈ Comps := Finset.mem_of_mem_erase hYe
            have hZ : Z ∈ Comps := Finset.mem_of_mem_erase hZe
            have hX : X ∈ Comps := Finset.mem_of_mem_erase hXe
            have hXC : X ≠ C := Finset.ne_of_mem_erase hXe
            have hYC : Y ≠ C := Finset.ne_of_mem_erase hYe
            have hZC : Z ≠ C := Finset.ne_of_mem_erase hZe
            have hI : ({Y, Z} : Finset _) ⊆ Comps := fun W hW => by simp at hW; rcases hW with rfl | rfl <;> assumption
            have hle7 := hK2_11 hm11 {Y, Z} hI (by rw [Finset.sum_pair hYZ]; have := hom_ge1 Y hY; have := hom_ge1 Z hZ; omega)
            have hsd3 : Comps \ {Y, Z} = {C, X} := by
              ext W; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hWC, hnot⟩
                by_cases hWC' : W = C; exact Or.inl hWC'
                have hWe : W ∈ Comps.erase C := Finset.mem_erase.mpr ⟨hWC', hWC⟩
                rw [hE'] at hWe; simp at hWe; rcases hWe with rfl | rfl | rfl
                · exact Or.inr rfl
                · exact (hnot (Or.inl rfl)).elim
                · exact (hnot (Or.inr rfl)).elim
              · rintro (rfl | rfl)
                · exact ⟨hC, by simp [hYC.symm, hZC.symm]⟩
                · exact ⟨hX, by simp [hXY, hXZ]⟩
            rw [hsd3, Finset.sum_pair hXC.symm] at hle7; omega
        by_cases hA2 : 2 ≤ A.card; exact hkill2 A B D hEeq hAB hAD hBD hA2
        by_cases hB2 : 2 ≤ B.card; exact hkill2 B A D (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAB.symm hBD hAD hB2
        exact hkill2 D A B (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAD.symm hBD.symm hAB (by omega)
      · -- om C = 3! Every other X in Comps.erase C gives {C, X} of om >= 4 joining the remaining 2 components (sum <= 4)!
        have hom_le4 : om C ≤ 4 := by dsimp only [om]; split_ifs <;> omega
        have hom3 : om C = 3 := by omega
        obtain ⟨A, B, D, hAB, hAD, hBD, hEeq⟩ := Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hC, hk4] : (Comps.erase C).card = 3)
        have hAe : A ∈ Comps.erase C := (hEeq ▸ by simp); have hBe : B ∈ Comps.erase C := (hEeq ▸ by simp); have hDe : D ∈ Comps.erase C := hEeq ▸ by simp
        have hAC : A ≠ C := Finset.ne_of_mem_erase hAe; have hBC : B ≠ C := Finset.ne_of_mem_erase hBe; have hDC : D ≠ C := Finset.ne_of_mem_erase hDe
        have hA : A ∈ Comps := Finset.mem_of_mem_erase hAe; have hB : B ∈ Comps := Finset.mem_of_mem_erase hBe; have hD : D ∈ Comps := Finset.mem_of_mem_erase hDe
        -- Check sum of ANY 2 of {A, B, D} <= 4 (by K4_join with {C, third})!
        have hpair_le4 : ∀ X Y Z : Finset (Finset (Fin 13)), Comps.erase C = {X, Y, Z} → X ≠ Y → X ≠ Z → Y ≠ Z → Y.card + Z.card ≤ 4 :=
          fun X Y Z hE' hXY hXZ hYZ => by
            have hXe : X ∈ Comps.erase C := by rw [hE']; simp
            have hYe : Y ∈ Comps.erase C := by rw [hE']; simp
            have hZe : Z ∈ Comps.erase C := by rw [hE']; simp
            have hX : X ∈ Comps := Finset.mem_of_mem_erase hXe
            have hY : Y ∈ Comps := Finset.mem_of_mem_erase hYe
            have hZ : Z ∈ Comps := Finset.mem_of_mem_erase hZe
            have hXC : X ≠ C := Finset.ne_of_mem_erase hXe
            have hYC : Y ≠ C := Finset.ne_of_mem_erase hYe
            have hZC : Z ≠ C := Finset.ne_of_mem_erase hZe
            have hle4 := hK4_join {C, X} (fun W hW => by simp at hW; rcases hW with rfl | rfl <;> assumption)
              (by rw [Finset.sum_pair hXC.symm]; have := hom_ge1 X hX; omega)
            have hsd : Comps \ {C, X} = {Y, Z} := by
              ext W; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hWC, hnot⟩
                have hWe : W ∈ Comps.erase C := Finset.mem_erase.mpr ⟨fun h => hnot (Or.inl h), hWC⟩
                rw [hE'] at hWe; simp at hWe; rcases hWe with rfl | rfl | rfl
                · exact (hnot (Or.inr rfl)).elim
                · exact Or.inl rfl
                · exact Or.inr rfl
              · rintro (rfl | rfl)
                · exact ⟨hY, by simp [hYC, hXY.symm]⟩
                · exact ⟨hZ, by simp [hZC, hXZ.symm]⟩
            rw [hsd, Finset.sum_pair hYZ] at hle4; exact hle4
        have hBD4 := hpair_le4 A B D hEeq hAB hAD hBD
        have hAD4 := hpair_le4 B A D (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAB.symm hBD hAD
        have hAB4 := hpair_le4 D A B (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAD.symm hBD.symm hAB
        -- Also {A, B, D} has sum om >= 3 joining C => C.card <= 6!
        have hC6 : C.card ≤ 6 := by
          have hI : Comps.erase C ⊆ Comps := Finset.erase_subset _ _
          have h3' : 3 ≤ ∑ X ∈ Comps.erase C, om X := by
            rw [hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD]
            have := hom_ge1 A hA; have := hom_ge1 B hB; have := hom_ge1 D hD; omega
          have hle6 := (hK3_join (Comps.erase C) hI h3').1
          have hsd : Comps \ Comps.erase C = {C} := by ext X; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hC, fun hne _ => hne h⟩⟩
          rw [hsd, Finset.sum_singleton] at hle6; exact hle6
        have hsum_er : C.card + A.card + B.card + D.card = m - s := by
          have h1 := Finset.add_sum_erase Comps Finset.card hC
          rw [hsum_card, hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at h1; omega
        have hAp := hcard_pos A hA; have hBp := hcard_pos B hB; have hDp := hcard_pos D hD
        -- Also if any X in {A, B, D} has card = 3: then {C} u ({A,B,D}.erase X) has om >= 5 joining X => X not 3K1 => om X >= 2 => sum om >= 3+2+1+1=7!
        have hno3_in : ∀ X ∈ Comps.erase C, X.card ≠ 3 := fun X hXe hX3 => by
          have hX : X ∈ Comps := Finset.mem_of_mem_erase hXe
          have hXC : X ≠ C := Finset.ne_of_mem_erase hXe
          have hI : Comps.erase X ⊆ Comps := Finset.erase_subset _ _
          have h5o : 5 ≤ ∑ Y ∈ Comps.erase X, om Y := by
            have hC_in : C ∈ Comps.erase X := Finset.mem_erase.mpr ⟨hXC.symm, hC⟩
            have h1 := Finset.add_sum_erase (Comps.erase X) om hC_in
            have h2 : ((Comps.erase X).erase C).card ≤ ∑ Y ∈ (Comps.erase X).erase C, om Y := by
              calc ((Comps.erase X).erase C).card = ∑ _Y ∈ (Comps.erase X).erase C, 1 := by simp
                _ ≤ ∑ Y ∈ (Comps.erase X).erase C, om Y := Finset.sum_le_sum fun Y hY => hom_ge1 Y (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hY))
            rw [Finset.card_erase_of_mem hC_in, Finset.card_erase_of_mem hX, hk4] at h2; omega
          have hX_in_sd : X ∈ Comps \ Comps.erase X := Finset.mem_sdiff.mpr ⟨hX, Finset.notMem_erase _ _⟩
          rcases hcard3_prop X hX hX3 with ⟨_, _, hXd⟩ | ⟨hXom2, _⟩
          · exact hK5_3ind (Comps.erase X) hI h5o X hX_in_sd ⟨hX3, hXd⟩
          · have h1 := Finset.add_sum_erase Comps om hX; omega
        have hA_ne3 := hno3_in A hAe; have hB_ne3 := hno3_in B hBe; have hD_ne3 := hno3_in D hDe
        -- Now A, B, D <= 2 (since pairwise sum <= 4 and none is 3 and all >= 1)!
        -- Wait: if A, B, D <= 2, then sum(A, B, D) <= 6, AND C.card <= 6!
        -- Actually check parity: C.card + A + B + D >= 10, AND A, B, D in {1, 2}, C.card in {4, 5, 6}!
        -- For every X in {A, B, D}: X.card + (1 if Odd X.card else 0) = 2!
        have hpar_le : ∀ X ∈ Comps.erase C, X.card + (if Odd X.card then 1 else 0) = 2 := fun X hXe => by
          have hXp := hcard_pos X (Finset.mem_of_mem_erase hXe)
          have hXne3 := hno3_in X hXe
          have hXle2 : X.card ≤ 2 := by
            rw [hEeq] at hXe; simp at hXe; rcases hXe with rfl | rfl | rfl <;> omega
          have : X.card = 1 ∨ X.card = 2 := by omega
          rcases this with h | h <;> simp [h, Nat.odd_iff]
        have hodd_sum : o = (if Odd C.card then 1 else 0) + (if Odd A.card then 1 else 0) +
            (if Odd B.card then 1 else 0) + (if Odd D.card then 1 else 0) := by
          have h1 : o = ∑ X ∈ Comps, if Odd X.card then 1 else 0 := by rw [← Finset.card_filter]
          rw [h1, ← Finset.add_sum_erase _ _ hC, hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD]; omega
        have hA2 := hpar_le A hAe; have hB2 := hpar_le B hBe; have hD2 := hpar_le D hDe
        -- So (m - s) + o = C.card + (if Odd C.card then 1 else 0) + 6 <= 6 + 0 + 6 = 12 < 14! Contradicts ho_ge!
        have hCpar : C.card + (if Odd C.card then 1 else 0) ≤ 6 := by
          rcases Nat.even_or_odd C.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · split_ifs with ho
            · rw [Nat.odd_iff] at ho; omega
            · omega
          · split_ifs with ho
            · omega
            · exfalso; exact ho ⟨k, hk⟩
        omega
    -- Now ALL 4 components have om C in {1, 2}!
    -- Also NO component has card >= 6!
    have hcard_le5 : ∀ C ∈ Comps, C.card ≤ 5 := fun C hC => by
      by_contra hgt
      have hC6 : 6 ≤ C.card := by omega
      -- Comps.erase C has card 3, sum om >= 3, joining C (card >= 6) => C.card = 6 (even) => o <= 3 => m = 11, s = 0, sum_er = 5!
      have hI : Comps.erase C ⊆ Comps := Finset.erase_subset _ _
      have h3' : 3 ≤ ∑ X ∈ Comps.erase C, om X := by
        have : (Comps.erase C).card ≤ ∑ X ∈ Comps.erase C, om X := by
          calc (Comps.erase C).card = ∑ _X ∈ Comps.erase C, 1 := by simp
            _ ≤ ∑ X ∈ Comps.erase C, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
        rw [Finset.card_erase_of_mem hC, hk4] at this; exact this
      have hle6 := (hK3_join (Comps.erase C) hI h3').1
      have hsd : Comps \ Comps.erase C = {C} := by ext X; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hC, fun hne _ => hne h⟩⟩
      rw [hsd, Finset.sum_singleton] at hle6
      have hCeq6 : C.card = 6 := by omega
      have hCeven : ¬ Odd C.card := by rw [hCeq6]; rintro ⟨k, hk⟩; omega
      have ho3 : o ≤ 3 := by
        have hsub : OddC ⊆ Comps.erase C := fun X hX => Finset.mem_erase.mpr ⟨fun h => hCeven (h ▸ (Finset.mem_filter.mp hX).2), (Finset.mem_filter.mp hX).1⟩
        have := Finset.card_le_card hsub; rw [Finset.card_erase_of_mem hC, hk4] at this; exact this
      have hm11 : m = 11 := by omega
      have hsum_er : ∑ X ∈ Comps.erase C, X.card = 5 := by
        have h1 := Finset.add_sum_erase Comps Finset.card hC; rw [hsum_card] at h1; omega
      obtain ⟨A, B, D, hAB, hAD, hBD, hEeq⟩ := Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hC, hk4] : (Comps.erase C).card = 3)
      have hAe : A ∈ Comps.erase C := (hEeq ▸ by simp); have hBe : B ∈ Comps.erase C := (hEeq ▸ by simp); have hDe : D ∈ Comps.erase C := hEeq ▸ by simp
      have hAp := hcard_pos A (Finset.mem_of_mem_erase hAe); have hBp := hcard_pos B (Finset.mem_of_mem_erase hBe); have hDp := hcard_pos D (Finset.mem_of_mem_erase hDe)
      have h5 : A.card + B.card + D.card = 5 := by rw [hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at hsum_er; omega
      have hkill2 : ∀ X Y Z : Finset (Finset (Fin 13)), Comps.erase C = {X, Y, Z} → X ≠ Y → X ≠ Z → Y ≠ Z → 2 ≤ X.card → False :=
        fun X Y Z hE' hXY hXZ hYZ hX2 => by
          have hXe : X ∈ Comps.erase C := by rw [hE']; simp
          have hYe : Y ∈ Comps.erase C := by rw [hE']; simp
          have hZe : Z ∈ Comps.erase C := by rw [hE']; simp
          have hY : Y ∈ Comps := Finset.mem_of_mem_erase hYe
          have hZ : Z ∈ Comps := Finset.mem_of_mem_erase hZe
          have hX : X ∈ Comps := Finset.mem_of_mem_erase hXe
          have hXC : X ≠ C := Finset.ne_of_mem_erase hXe
          have hYC : Y ≠ C := Finset.ne_of_mem_erase hYe
          have hZC : Z ≠ C := Finset.ne_of_mem_erase hZe
          have hI2 : ({Y, Z} : Finset _) ⊆ Comps := fun W hW => by simp at hW; rcases hW with rfl | rfl <;> assumption
          have hle7 := hK2_11 hm11 {Y, Z} hI2 (by rw [Finset.sum_pair hYZ]; have := hom_ge1 Y hY; have := hom_ge1 Z hZ; omega)
          have hsd3 : Comps \ {Y, Z} = {C, X} := by
            ext W; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hWC, hnot⟩
              by_cases hWC' : W = C; exact Or.inl hWC'
              have hWe : W ∈ Comps.erase C := Finset.mem_erase.mpr ⟨hWC', hWC⟩
              rw [hE'] at hWe; simp at hWe; rcases hWe with rfl | rfl | rfl
              · exact Or.inr rfl
              · exact (hnot (Or.inl rfl)).elim
              · exact (hnot (Or.inr rfl)).elim
            · rintro (rfl | rfl)
              · exact ⟨hC, by simp [hYC.symm, hZC.symm]⟩
              · exact ⟨hX, by simp [hXY, hXZ]⟩
          rw [hsd3, Finset.sum_pair hXC.symm] at hle7; omega
      by_cases hA2 : 2 ≤ A.card; exact hkill2 A B D hEeq hAB hAD hBD hA2
      by_cases hB2 : 2 ≤ B.card; exact hkill2 B A D (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAB.symm hBD hAD hB2
      exact hkill2 D A B (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAD.symm hBD.symm hAB (by omega)
    -- Now ALL 4 components have card <= 5 and om in {1, 2}!
    -- Count N2 = Comps.filter (om = 2) (card <= 2)!
    set N2 := Comps.filter fun C => om C = 2
    have hN2_le2 : N2.card ≤ 2 := by
      have h1 : ∑ C ∈ Comps, om C = Comps.card + N2.card := by
        have : ∑ C ∈ Comps, om C = ∑ C ∈ Comps, (1 + if om C = 2 then 1 else 0) :=
          Finset.sum_congr rfl fun C hC => by have := hom_ge1 C hC; have := hom_le2 C hC; split_ifs <;> omega
        rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
      omega
    -- Bounds on chi C when om C = 1 vs om C = 2:
    have hchi_om1 : ∀ C ∈ Comps, om C = 1 → (C.card ≤ 4 → chi C = 1) ∧ (C.card = 5 → chi C ≤ 2) := fun C hC h1 => by
      refine ⟨fun hle4 => ?_, fun h5 => ?_⟩
      · have hpos := hcard_pos C hC
        have : C.card ≤ 2 ∨ C.card = 3 ∨ C.card = 4 := by omega
        rcases this with h | h | h
        · exact hchi_le1_of_12 C hC h
        · rcases hcard3_prop C hC h with ⟨_, hc, _⟩ | ⟨h2, _⟩; exact hc; omega
        · rcases hcard4_prop C hC h with ⟨_, hc⟩ | ⟨h2, _⟩ | h4; exact hc; omega; omega
      · rcases hcard5_prop C hC h5 with h2 | ⟨h3, _⟩ | ⟨_, h2, _⟩ | h4 <;> omega
    have hchi_om2 : ∀ C ∈ Comps, om C = 2 → 3 ≤ C.card ∧ chi C ≤ 3 := fun C hC h2 => by
      have hle5 := hcard_le5 C hC; have hpos := hcard_pos C hC
      have hne12 : ¬ C.card ≤ 2 := fun hle => by
        have hcol1 : HasCol C 1 := by
          have : C.card = 1 ∨ C.card = 2 := by omega
          rcases this with hc1 | hc2
          · exact hasCol_of_card_le C (by omega)
          · exact hasCol_one_of_disj (hcomp_card2_disj C hC hc2)
        obtain ⟨K, hKs, hK2, hKclq⟩ := h2 ▸ hom_clq C hC
        obtain ⟨A, B, hAB, hKeq⟩ := Finset.card_eq_two.mp hK2
        obtain ⟨f, hf⟩ := hcol1
        exact hf ⟨A, hKs (hKeq ▸ by simp)⟩ ⟨B, hKs (hKeq ▸ by simp)⟩ (fun h => hAB (congrArg Subtype.val h))
          (hKclq A (hKeq ▸ by simp) B (hKeq ▸ by simp) hAB) (Subsingleton.elim _ _)
      have : C.card = 3 ∨ C.card = 4 ∨ C.card = 5 := by omega
      rcases this with h | h | h
      · rcases hcard3_prop C hC h with ⟨h1, _, _⟩ | ⟨_, hc⟩; omega; omega
      · rcases hcard4_prop C hC h with ⟨h1, _⟩ | ⟨_, hc⟩ | h4; omega; omega; omega
      · rcases hcard5_prop C hC h with hc | ⟨h3, _⟩ | ⟨_, _, hc⟩ | h4 <;> omega
    have hN2_cases : N2.card = 0 ∨ N2.card = 1 ∨ N2.card = 2 := by omega
    rcases hN2_cases with hN0 | hN1 | hN2
    · -- N2 = 0: every C has om = 1! chi C <= 1 if card<=4, <= 2 if card=5!
      -- Since s + sum chi >= 7 and s <= 1, sum chi >= 6 => at least 2 components have card = 5 => sum card >= 5 + 5 + 1 + 1 = 12 > 11!
      set C5 := Comps.filter fun C => C.card = 5
      have hchi_le : ∑ C ∈ Comps, chi C ≤ Comps.card + C5.card := by
        have : ∑ C ∈ Comps, chi C ≤ ∑ C ∈ Comps, (1 + if C.card = 5 then 1 else 0) :=
          Finset.sum_le_sum fun C hC => by
            have hom1 : om C = 1 := by
              by_contra hne; have := hom_ge1 C hC; have := hom_le2 C hC
              have : C ∈ N2 := Finset.mem_filter.mpr ⟨hC, by omega⟩; rw [Finset.card_eq_zero.mp hN0] at this; simp at this
            have hle5 := hcard_le5 C hC; split_ifs with h5
            · have := (hchi_om1 C hC hom1).2 h5; omega
            · have := (hchi_om1 C hC hom1).1 (by omega); omega
        rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter] at this; exact this
      have hC5_ge2 : 2 ≤ C5.card := by omega
      have hcard_ge12 : Comps.card + 4 * C5.card ≤ ∑ C ∈ Comps, C.card := by
        calc Comps.card + 4 * C5.card = ∑ C ∈ Comps, (1 + if C.card = 5 then 4 else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; dsimp only [C5]; ring
          _ ≤ ∑ C ∈ Comps, C.card := Finset.sum_le_sum fun C hC => by have := hcard_pos C hC; split_ifs with h5 <;> omega
      omega
    · -- N2 = 1: one C0 with om = 2 (chi <= 3), three others with om = 1!
      obtain ⟨C0, hN2eq⟩ := Finset.card_eq_one.mp hN1
      have hC0N2 : C0 ∈ N2 := hN2eq ▸ Finset.mem_singleton_self C0
      have hC0 : C0 ∈ Comps := (Finset.mem_filter.mp hC0N2).1
      have hC0om : om C0 = 2 := (Finset.mem_filter.mp hC0N2).2
      have hC0prop := hchi_om2 C0 hC0 hC0om
      -- Check if any C1 in Comps.erase C0 has card = 5!
      by_cases hex5 : ∃ C1 ∈ Comps.erase C0, C1.card = 5
      · -- Then Comps.erase C1 has sum om = 2 + 1 + 1 = 4 joining C1 (card = 5 > 4) => K4_join!
        obtain ⟨C1, hC1e, hC15⟩ := hex5
        have hC1 : C1 ∈ Comps := Finset.mem_of_mem_erase hC1e
        have hC0in : C0 ∈ Comps.erase C1 := Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hC1e).symm, hC0⟩
        have h4o : 4 ≤ ∑ X ∈ Comps.erase C1, om X := by
          have h1 := Finset.add_sum_erase (Comps.erase C1) om hC0in
          have h2 : ((Comps.erase C1).erase C0).card ≤ ∑ X ∈ (Comps.erase C1).erase C0, om X := by
            calc ((Comps.erase C1).erase C0).card = ∑ _X ∈ (Comps.erase C1).erase C0, 1 := by simp
              _ ≤ ∑ X ∈ (Comps.erase C1).erase C0, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hX))
          rw [Finset.card_erase_of_mem hC0in, Finset.card_erase_of_mem hC1, hk4] at h2; omega
        have hle4 := hK4_join (Comps.erase C1) (Finset.erase_subset _ _) h4o
        have hsd : Comps \ Comps.erase C1 = {C1} := by ext X; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hC1, fun hne _ => hne h⟩⟩
        rw [hsd, Finset.sum_singleton] at hle4; omega
      · -- No C1 in Comps.erase C0 has card = 5 => ALL 3 in Comps.erase C0 have chi = 1!
        push Not at hex5
        have hsum_er_chi : ∑ X ∈ Comps.erase C0, chi X = 3 := by
          have h1 : ∀ X ∈ Comps.erase C0, chi X = 1 := fun X hXe => by
            have hX := Finset.mem_of_mem_erase hXe
            have hom1 : om X = 1 := by
              by_contra hne; have := hom_ge1 X hX; have := hom_le2 X hX
              have hXN2 : X ∈ N2 := Finset.mem_filter.mpr ⟨hX, by omega⟩
              rw [hN2eq, Finset.mem_singleton] at hXN2; exact Finset.ne_of_mem_erase hXe hXN2
            exact (hchi_om1 X hX hom1).1 (by have := hcard_le5 X hX; have := hex5 X hXe; omega)
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hC0, hk4]
        have hsum_chi_eq := Finset.add_sum_erase Comps chi hC0
        -- Forces s = 1 (so m = 11, o = 4, ALL 4 components odd!), chi C0 = 3 (so C0.card != 3, hence C0.card = 5!)
        have hs_eq1 : s = 1 := by omega
        have hm11 : m = 11 := by omega
        have ho4 : o = 4 := by omega
        have hall_odd : ∀ X ∈ Comps, Odd X.card := fun X hX => by
          have heq : OddC = Comps := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
          rw [← heq] at hX; exact (Finset.mem_filter.mp hX).2
        have hC0_5 : C0.card = 5 := by
          have h1 := hall_odd C0 hC0; have h2 := hcard_le5 C0 hC0
          have hne3 : C0.card ≠ 3 := fun h3 => by rcases hcard3_prop C0 hC0 h3 with ⟨_, hc, _⟩ | ⟨_, hc⟩ <;> omega
          rcases h1 with ⟨k, hk⟩; omega
        -- Now Comps.erase C0 has 3 odd components summing to 10 - 5 = 5 => must be {3, 1, 1}!
        obtain ⟨A, B, D, hAB, hAD, hBD, hEeq⟩ := Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hC0, hk4] : (Comps.erase C0).card = 3)
        have hsum5 : A.card + B.card + D.card = 5 := by
          have h1 := Finset.add_sum_erase Comps Finset.card hC0
          rw [hsum_card, hEeq, Finset.sum_insert (by simp [hAB, hAD]), Finset.sum_pair hBD] at h1; omega
        -- One of {A, B, D} has card 3 (say X), and the other two {Y, Z} have sum om >= 2 joining {C0, X} (sum = 8 > 7) => K2_join_all3!
        have hkill3 : ∀ X Y Z : Finset (Finset (Fin 13)), Comps.erase C0 = {X, Y, Z} → X ≠ Y → X ≠ Z → Y ≠ Z → X.card = 3 → False :=
          fun X Y Z hE' hXY hXZ hYZ hX3 => by
            have hXe : X ∈ Comps.erase C0 := by rw [hE']; simp
            have hYe : Y ∈ Comps.erase C0 := by rw [hE']; simp
            have hZe : Z ∈ Comps.erase C0 := by rw [hE']; simp
            have hY : Y ∈ Comps := Finset.mem_of_mem_erase hYe
            have hZ : Z ∈ Comps := Finset.mem_of_mem_erase hZe
            have hX : X ∈ Comps := Finset.mem_of_mem_erase hXe
            have hXC : X ≠ C0 := Finset.ne_of_mem_erase hXe
            have hYC : Y ≠ C0 := Finset.ne_of_mem_erase hYe
            have hZC : Z ≠ C0 := Finset.ne_of_mem_erase hZe
            have hI : ({Y, Z} : Finset _) ⊆ Comps := fun W hW => by simp at hW; rcases hW with rfl | rfl <;> assumption
            have hle7 := hK2_11 hm11 {Y, Z} hI (by rw [Finset.sum_pair hYZ]; have := hom_ge1 Y hY; have := hom_ge1 Z hZ; omega)
            have hsd : Comps \ {Y, Z} = {C0, X} := by
              ext W; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨hWC, hnot⟩
                by_cases hWC' : W = C0; exact Or.inl hWC'
                have hWe : W ∈ Comps.erase C0 := Finset.mem_erase.mpr ⟨hWC', hWC⟩
                rw [hE'] at hWe; simp at hWe; rcases hWe with rfl | rfl | rfl
                · exact Or.inr rfl
                · exact (hnot (Or.inl rfl)).elim
                · exact (hnot (Or.inr rfl)).elim
              · rintro (rfl | rfl)
                · exact ⟨hC0, by simp [hYC.symm, hZC.symm]⟩
                · exact ⟨hX, by simp [hXY, hXZ]⟩
            rw [hsd, Finset.sum_pair hXC.symm] at hle7; omega
        have hAe : A ∈ Comps.erase C0 := by rw [hEeq]; simp
        have hBe : B ∈ Comps.erase C0 := by rw [hEeq]; simp
        have hDe : D ∈ Comps.erase C0 := by rw [hEeq]; simp
        have hAo := hall_odd A (Finset.mem_of_mem_erase hAe)
        have hBo := hall_odd B (Finset.mem_of_mem_erase hBe)
        have hDo := hall_odd D (Finset.mem_of_mem_erase hDe)
        have h3or : A.card = 3 ∨ B.card = 3 ∨ D.card = 3 := by
          rcases hAo with ⟨ka, hka⟩; rcases hBo with ⟨kb, hkb⟩; rcases hDo with ⟨kd, hkd⟩; omega
        rcases h3or with h3 | h3 | h3
        · exact hkill3 A B D hEeq hAB hAD hBD h3
        · exact hkill3 B A D (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAB.symm hBD hAD h3
        · exact hkill3 D A B (by rw [hEeq]; ext W; simp only [Finset.mem_insert, Finset.mem_singleton]; exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩) hAD.symm hBD.symm hAB h3
    · -- N2 = 2: two C0, C1 with om = 2, two C2, C3 with om = 1!
      obtain ⟨C0, C1, h01, hN2eq⟩ := Finset.card_eq_two.mp hN2
      have hC0N2 : C0 ∈ N2 := (hN2eq ▸ by simp); have hC1N2 : C1 ∈ N2 := hN2eq ▸ by simp
      have hC0 : C0 ∈ Comps := (Finset.mem_filter.mp hC0N2).1; have hC0om : om C0 = 2 := (Finset.mem_filter.mp hC0N2).2
      have hC1 : C1 ∈ Comps := (Finset.mem_filter.mp hC1N2).1; have hC1om : om C1 = 2 := (Finset.mem_filter.mp hC1N2).2
      set Rest := Comps \ N2
      have hRest2 : Rest.card = 2 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hk4, hN2]
      obtain ⟨C2, C3, h23, hReq⟩ := Finset.card_eq_two.mp hRest2
      have hC2R : C2 ∈ Rest := (hReq ▸ by simp); have hC3R : C3 ∈ Rest := hReq ▸ by simp
      have hC2 : C2 ∈ Comps := (Finset.mem_sdiff.mp hC2R).1; have hC3 : C3 ∈ Comps := (Finset.mem_sdiff.mp hC3R).1
      -- 1) C0.card <= 4 and C1.card <= 4 (by K4_join with Comps.erase C0, sum om = 2+1+1 = 4)!
      have hN2_le4 : ∀ X ∈ N2, X.card ≤ 4 := fun X hXN => by
        have hX := (Finset.mem_filter.mp hXN).1; have hXom := (Finset.mem_filter.mp hXN).2
        have h4o : 4 ≤ ∑ Y ∈ Comps.erase X, om Y := by
          have h1 := Finset.add_sum_erase Comps om hX
          have hsum6 : ∑ Y ∈ Comps, om Y = 6 := by
            have : ∑ Y ∈ Comps, om Y = Comps.card + N2.card := by
              have : ∑ Y ∈ Comps, om Y = ∑ Y ∈ Comps, (1 + if om Y = 2 then 1 else 0) :=
                Finset.sum_congr rfl fun Y hY => by have := hom_ge1 Y hY; have := hom_le2 Y hY; split_ifs <;> omega
              rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
            omega
          omega
        have hle4 := hK4_join (Comps.erase X) (Finset.erase_subset _ _) h4o
        have hsd : Comps \ Comps.erase X = {X} := by ext Y; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hX, fun hne _ => hne h⟩⟩
        rw [hsd, Finset.sum_singleton] at hle4; exact hle4
      -- 2) Rest has sum card <= 4 (by K4_join with N2, sum om = 4), and neither C2 nor C3 has card = 3 (by no_K5_join_3K1)!
      have hRest_le4 : C2.card + C3.card ≤ 4 := by
        have h4o : 4 ≤ ∑ X ∈ N2, om X := by rw [hN2eq, Finset.sum_pair h01]; omega
        have hle4 := hK4_join N2 (Finset.filter_subset _ _) h4o
        change ∑ C ∈ Rest, C.card ≤ 4 at hle4
        rw [hReq, Finset.sum_pair h23] at hle4; exact hle4
      have hRest_ne3 : ∀ X ∈ Rest, X.card ≠ 3 := fun X hXR hX3 => by
        have hX := (Finset.mem_sdiff.mp hXR).1
        have hXom1 : om X = 1 := by
          have := hom_ge1 X hX; have := hom_le2 X hX
          have hnot2 : om X ≠ 2 := fun h => (Finset.mem_sdiff.mp hXR).2 (Finset.mem_filter.mpr ⟨hX, h⟩)
          omega
        have h5o : 5 ≤ ∑ Y ∈ Comps.erase X, om Y := by
          have h1 := Finset.add_sum_erase Comps om hX
          have hsum6 : ∑ Y ∈ Comps, om Y = 6 := by
            have : ∑ Y ∈ Comps, om Y = Comps.card + N2.card := by
              have : ∑ Y ∈ Comps, om Y = ∑ Y ∈ Comps, (1 + if om Y = 2 then 1 else 0) :=
                Finset.sum_congr rfl fun Y hY => by have := hom_ge1 Y hY; have := hom_le2 Y hY; split_ifs <;> omega
              rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
            omega
          omega
        rcases hcard3_prop X hX hX3 with ⟨_, _, hXd⟩ | ⟨h2, _⟩
        · exact hK5_3ind (Comps.erase X) (Finset.erase_subset _ _) h5o X (Finset.mem_sdiff.mpr ⟨hX, Finset.notMem_erase _ _⟩) ⟨hX3, hXd⟩
        · omega
      -- Now C0, C1 in {3, 4} => card + odd = 4; C2, C3 in {1, 2} => card + odd = 2 => (m-s) + o = 4+4+2+2 = 12 < 14!
      have hC0_34 : C0.card + (if Odd C0.card then 1 else 0) = 4 := by
        have h1 := (hchi_om2 C0 hC0 hC0om).1; have h2 := hN2_le4 C0 hC0N2
        rcases Nat.even_or_odd C0.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · split_ifs with ho
          · rw [Nat.odd_iff] at ho; omega
          · omega
        · split_ifs with ho
          · omega
          · exfalso; exact ho ⟨k, hk⟩
      have hC1_34 : C1.card + (if Odd C1.card then 1 else 0) = 4 := by
        have h1 := (hchi_om2 C1 hC1 hC1om).1; have h2 := hN2_le4 C1 hC1N2
        rcases Nat.even_or_odd C1.card with ⟨k, hk⟩ | ⟨k, hk⟩
        · split_ifs with ho
          · rw [Nat.odd_iff] at ho; omega
          · omega
        · split_ifs with ho
          · omega
          · exfalso; exact ho ⟨k, hk⟩
      have hC2_12 : C2.card + (if Odd C2.card then 1 else 0) = 2 := by
        have h1 := hcard_pos C2 hC2; have h2 := hcard_pos C3 hC3; have h3 := hRest_ne3 C2 hC2R
        have : C2.card = 1 ∨ C2.card = 2 := by omega
        rcases this with h | h <;> simp [h, Nat.odd_iff]
      have hC3_12 : C3.card + (if Odd C3.card then 1 else 0) = 2 := by
        have h1 := hcard_pos C2 hC2; have h2 := hcard_pos C3 hC3; have h3 := hRest_ne3 C3 hC3R
        have : C3.card = 1 ∨ C3.card = 2 := by omega
        rcases this with h | h <;> simp [h, Nat.odd_iff]
      have hsplit_sum : ∀ f : Finset (Finset (Fin 13)) → ℕ, ∑ X ∈ Comps, f X = f C0 + f C1 + f C2 + f C3 := fun f => by
        have hsubN2 : N2 ⊆ Comps := Finset.filter_subset _ _
        rw [← Finset.sum_sdiff hsubN2]
        change ∑ x ∈ Rest, f x + ∑ x ∈ N2, f x = f C0 + f C1 + f C2 + f C3
        rw [hN2eq, hReq, Finset.sum_pair h01, Finset.sum_pair h23]; omega
      have h1 := hsplit_sum Finset.card; rw [hsum_card] at h1
      have h2 := hsplit_sum (fun X => if Odd X.card then 1 else 0)
      have ho_eq : o = ∑ X ∈ Comps, if Odd X.card then 1 else 0 := by rw [← Finset.card_filter]
      omega
  · -- CASE Comps.card = 5: every C has card <= 4 (by K4_join on Comps.erase C)!
    have hcard_le4 : ∀ C ∈ Comps, C.card ≤ 4 := fun C hC => by
      have h4o : 4 ≤ ∑ X ∈ Comps.erase C, om X := by
        have : (Comps.erase C).card ≤ ∑ X ∈ Comps.erase C, om X := by
          calc (Comps.erase C).card = ∑ _X ∈ Comps.erase C, 1 := by simp
            _ ≤ ∑ X ∈ Comps.erase C, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
        rw [Finset.card_erase_of_mem hC, hk5] at this; exact this
      have hle4 := hK4_join (Comps.erase C) (Finset.erase_subset _ _) h4o
      have hsd : Comps \ Comps.erase C = {C} := by ext X; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_singleton, not_and]; exact ⟨fun ⟨h1, h2⟩ => by_contra fun hne => h2 hne h1, fun h => ⟨h ▸ hC, fun hne _ => hne h⟩⟩
      rw [hsd, Finset.sum_singleton] at hle4; exact hle4
    -- At most ONE component has om >= 2 (and it has om = 2)!
    set N2 := Comps.filter fun C => 2 ≤ om C
    have hN2_le1 : N2.card ≤ 1 := by
      have h1 : Comps.card + N2.card ≤ ∑ C ∈ Comps, om C := by
        calc Comps.card + N2.card = ∑ C ∈ Comps, (1 + if 2 ≤ om C then 1 else 0) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.card_filter]
          _ ≤ ∑ C ∈ Comps, om C := Finset.sum_le_sum fun C hC => by have := hom_ge1 C hC; split_ifs <;> omega
      omega
    by_cases hN0 : N2.card = 0
    · -- ALL 5 components have om = 1 and card <= 4 => chi = 1 for all 5 => s >= 2 => m = 11, s = 2, m-s = 9, o = 5!
      have hchi_all1 : ∀ C ∈ Comps, chi C = 1 := fun C hC => by
        have hom1 : om C = 1 := by
          have := hom_ge1 C hC
          have hnot2 : ¬ 2 ≤ om C := fun h => by
            have : C ∈ N2 := Finset.mem_filter.mpr ⟨hC, h⟩; rw [Finset.card_eq_zero.mp hN0] at this; simp at this
          omega
        have hle4 := hcard_le4 C hC
        have : C.card ≤ 2 ∨ C.card = 3 ∨ C.card = 4 := by omega
        rcases this with h | h | h
        · exact hchi_le1_of_12 C hC h
        · rcases hcard3_prop C hC h with ⟨_, hc, _⟩ | ⟨h2, _⟩; exact hc; omega
        · rcases hcard4_prop C hC h with ⟨_, hc⟩ | ⟨h2, _⟩ | h4; exact hc; omega; omega
      have hsum_chi5 : ∑ C ∈ Comps, chi C = 5 := by rw [Finset.sum_congr rfl hchi_all1, Finset.sum_const, smul_eq_mul, hk5]
      have hs2 : s = 2 := by omega
      have hm11 : m = 11 := by omega
      have ho5 : o = 5 := by omega
      have hall_odd : ∀ C ∈ Comps, Odd C.card := fun C hC => by
        have heq : OddC = Comps := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
        rw [← heq] at hC; exact (Finset.mem_filter.mp hC).2
      -- Every C has card in {1, 3}, and sum = 9 across 5 comps => exactly TWO of card 3 and THREE of card 1!
      set C3s := Comps.filter fun C => C.card = 3
      have hC3s_2 : C3s.card = 2 := by
        have h1 : ∑ C ∈ Comps, C.card = Comps.card + 2 * C3s.card := by
          have : ∑ C ∈ Comps, C.card = ∑ C ∈ Comps, (1 + if C.card = 3 then 2 else 0) :=
            Finset.sum_congr rfl fun C hC => by
              have := hcard_pos C hC; have := hcard_le4 C hC; rcases hall_odd C hC with ⟨k, hk⟩
              split_ifs <;> omega
          rw [this, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul]; dsimp only [C3s]; ring
        omega
      -- Comps \ C3s has 3 comps of card 1 (sum om = 3) joining C3s (sum = 6, two comps of card 3 => each has other = 3 > 2) => contradicts K3_join!
      set I := Comps \ C3s
      have hI3 : I.card = 3 := by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.filter_subset _ _), hk5, hC3s_2]
      have h3o : 3 ≤ ∑ C ∈ I, om C := by
        calc 3 = ∑ _C ∈ I, 1 := by rw [Finset.sum_const, smul_eq_mul, hI3]
          _ ≤ ∑ C ∈ I, om C := Finset.sum_le_sum fun C hC => hom_ge1 C (Finset.mem_sdiff.mp hC).1
      have hsd : Comps \ I = C3s := Finset.sdiff_sdiff_eq_self (Finset.filter_subset _ _)
      have h6 : ∑ C ∈ Comps \ I, C.card = 6 := by
        rw [hsd, Finset.sum_congr rfl fun C hC => (Finset.mem_filter.mp hC).2, Finset.sum_const, smul_eq_mul, hC3s_2]
      obtain ⟨C0, hC0, hle2⟩ := (hK3_join I Finset.sdiff_subset h3o).2 h6
      rw [hsd] at hC0 hle2
      have hsum_er3 : ∑ C' ∈ C3s.erase C0, C'.card = 3 := by
        have h1 := Finset.add_sum_erase C3s Finset.card hC0
        have hC03 : C0.card = 3 := (Finset.mem_filter.mp hC0).2
        rw [hsd] at h6; omega
      omega
    · -- N2.card = 1: unique C0 with om C0 = 2, all 4 others have om = 1!
      have hN1 : N2.card = 1 := by omega
      obtain ⟨C0, hN2eq⟩ := Finset.card_eq_one.mp hN1
      have hC0N2 : C0 ∈ N2 := hN2eq ▸ Finset.mem_singleton_self C0
      have hC0 : C0 ∈ Comps := (Finset.mem_filter.mp hC0N2).1
      have hC0om : om C0 = 2 := by
        have h1 := (Finset.mem_filter.mp hC0N2).2
        have h2 := Finset.add_sum_erase Comps om hC0
        have h3 : (Comps.erase C0).card ≤ ∑ X ∈ Comps.erase C0, om X := by
          calc (Comps.erase C0).card = ∑ _X ∈ Comps.erase C0, 1 := by simp
            _ ≤ ∑ X ∈ Comps.erase C0, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
        rw [Finset.card_erase_of_mem hC0, hk5] at h3; omega
      -- Every X in Comps.erase C0 has om X = 1, and card <= 2 (cannot be 3 by no_K5_join_3K1, cannot be 4 by K4_join with C0 + 2 others)!
      have hother_le2 : ∀ X ∈ Comps.erase C0, X.card ≤ 2 := fun X hXe => by
        have hX := Finset.mem_of_mem_erase hXe
        have hXom1 : om X = 1 := by
          have := hom_ge1 X hX
          have hnot2 : ¬ 2 ≤ om X := fun h => by
            have hXN : X ∈ N2 := Finset.mem_filter.mpr ⟨hX, h⟩
            rw [hN2eq, Finset.mem_singleton] at hXN; exact Finset.ne_of_mem_erase hXe hXN
          omega
        have hle4 := hcard_le4 X hX
        by_contra hgt
        have h34 : X.card = 3 ∨ X.card = 4 := by omega
        rcases h34 with h3 | h4
        · -- Comps.erase X has sum om = 2 + 1 + 1 + 1 = 5 joining X (3K1) => no_K5_join_3K1!
          have h5o : 5 ≤ ∑ Y ∈ Comps.erase X, om Y := by
            have h1 := Finset.add_sum_erase Comps om hX
            have hsum6 : ∑ Y ∈ Comps, om Y = 6 := by
              have h2 := Finset.add_sum_erase Comps om hC0
              have h3' : ∀ Y ∈ Comps.erase C0, om Y = 1 := fun Y hYe => by
                have hY := Finset.mem_of_mem_erase hYe; have := hom_ge1 Y hY
                have hnot2 : ¬ 2 ≤ om Y := fun h => by have hYN : Y ∈ N2 := Finset.mem_filter.mpr ⟨hY, h⟩; rw [hN2eq, Finset.mem_singleton] at hYN; exact Finset.ne_of_mem_erase hYe hYN
                omega
              rw [Finset.sum_congr rfl h3', Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem hC0, hk5] at h2; omega
            omega
          rcases hcard3_prop X hX h3 with ⟨_, _, hXd⟩ | ⟨h2, _⟩
          · exact hK5_3ind (Comps.erase X) (Finset.erase_subset _ _) h5o X (Finset.mem_sdiff.mpr ⟨hX, Finset.notMem_erase _ _⟩) ⟨h3, hXd⟩
          · omega
        · -- X.card = 4! Pick any Y in (Comps.erase C0).erase X (card 3 >= 1); then Comps \ {X, Y} has C0 + 2 others (sum om = 4) joining {X, Y} (sum >= 5)!
          obtain ⟨Y, hYe⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hXe, Finset.card_erase_of_mem hC0, hk5]; omega : 0 < ((Comps.erase C0).erase X).card)
          have hYX : Y ≠ X := Finset.ne_of_mem_erase hYe
          have hY : Y ∈ Comps := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hYe)
          have hYC0 : Y ≠ C0 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hYe)
          set I := Comps \ {X, Y}
          have hC0I : C0 ∈ I := Finset.mem_sdiff.mpr ⟨hC0, by simp [(Finset.ne_of_mem_erase hXe).symm, hYC0.symm]⟩
          have hI3 : I.card = 3 := by
            have hsub : ({X, Y} : Finset _) ⊆ Comps := fun Z hZ => by simp at hZ; rcases hZ with rfl | rfl <;> assumption
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hYX.symm, hk5]
          have h4o : 4 ≤ ∑ Z ∈ I, om Z := by
            have h1 := Finset.add_sum_erase I om hC0I
            have h2 : (I.erase C0).card ≤ ∑ Z ∈ I.erase C0, om Z := by
              calc (I.erase C0).card = ∑ _Z ∈ I.erase C0, 1 := by simp
                _ ≤ ∑ Z ∈ I.erase C0, om Z := Finset.sum_le_sum fun Z hZ => hom_ge1 Z (Finset.mem_sdiff.mp (Finset.mem_of_mem_erase hZ)).1
            rw [Finset.card_erase_of_mem hC0I, hI3] at h2; omega
          have hle4' := hK4_join I Finset.sdiff_subset h4o
          have hsd : Comps \ I = {X, Y} := Finset.sdiff_sdiff_eq_self (fun Z hZ => by simp at hZ; rcases hZ with rfl | rfl <;> assumption)
          rw [hsd, Finset.sum_pair hYX.symm] at hle4'
          have := hcard_pos Y hY; omega
      -- Now EVERY X in Comps.erase C0 has card in {1, 2} => card + odd = 2; and C0 has card <= 4 => card + odd <= 4!
      -- Total: (m - s) + o <= 4 + 4*2 = 12 < 14! Contradicts ho_ge!
      have hpar_all : ∑ X ∈ Comps, (X.card + if Odd X.card then 1 else 0) ≤ 12 := by
        rw [← Finset.add_sum_erase _ _ hC0]
        have hC0p : C0.card + (if Odd C0.card then 1 else 0) ≤ 4 := by
          have := hcard_le4 C0 hC0
          rcases Nat.even_or_odd C0.card with ⟨k, hk⟩ | ⟨k, hk⟩
          · split_ifs with ho
            · rw [Nat.odd_iff] at ho; omega
            · omega
          · split_ifs with ho
            · omega
            · exfalso; exact ho ⟨k, hk⟩
        have hrestp : ∑ X ∈ Comps.erase C0, (X.card + if Odd X.card then 1 else 0) = 8 := by
          have h1 : ∀ X ∈ Comps.erase C0, X.card + (if Odd X.card then 1 else 0) = 2 := fun X hXe => by
            have := hcard_pos X (Finset.mem_of_mem_erase hXe); have := hother_le2 X hXe
            have : X.card = 1 ∨ X.card = 2 := by omega
            rcases this with h | h <;> simp [h, Nat.odd_iff]
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hC0, hk5]
        omega
      rw [Finset.sum_add_distrib, hsum_card, ← Finset.card_filter] at hpar_all
      change m - s + o ≤ 12 at hpar_all
      omega
  · -- CASE Comps.card = 6: every C has om = 1!
    have hom_all1 : ∀ C ∈ Comps, om C = 1 := fun C hC => by
      have h1 := Finset.add_sum_erase Comps om hC
      have h2 : (Comps.erase C).card ≤ ∑ X ∈ Comps.erase C, om X := by
        calc (Comps.erase C).card = ∑ _X ∈ Comps.erase C, 1 := by simp
          _ ≤ ∑ X ∈ Comps.erase C, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
      rw [Finset.card_erase_of_mem hC, hk6] at h2; have := hom_ge1 C hC; omega
    -- Every C has card <= 3 (by K4_join on any 4 others: sum of remaining 2 <= 4, each >= 1 => <= 3)!
    have hcard_le3 : ∀ C ∈ Comps, C.card ≤ 3 := fun C hC => by
      obtain ⟨D, hDe⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem hC, hk6]; omega : 0 < (Comps.erase C).card)
      have hD := Finset.mem_of_mem_erase hDe; have hDC := Finset.ne_of_mem_erase hDe
      set I := Comps \ {C, D}
      have hI4 : I.card = 4 := by
        have hsub : ({C, D} : Finset _) ⊆ Comps := fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Finset.card_pair hDC.symm, hk6]
      have h4o : 4 ≤ ∑ X ∈ I, om X := by
        calc 4 = ∑ _X ∈ I, 1 := by rw [Finset.sum_const, smul_eq_mul, hI4]
          _ ≤ ∑ X ∈ I, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_sdiff.mp hX).1
      have hle4 := hK4_join I Finset.sdiff_subset h4o
      have hsd : Comps \ I = {C, D} := Finset.sdiff_sdiff_eq_self (fun X hX => by simp at hX; rcases hX with rfl | rfl <;> assumption)
      rw [hsd, Finset.sum_pair hDC.symm] at hle4
      have := hcard_pos D hD; omega
    -- No C has card = 3 (since om C = 1 => 3K1, joined by Comps.erase C of sum om = 5 => no_K5_join_3K1)!
    have hcard_le2 : ∀ C ∈ Comps, C.card ≤ 2 := fun C hC => by
      have hle3 := hcard_le3 C hC
      by_contra hgt
      have h3 : C.card = 3 := by omega
      have h5o : 5 ≤ ∑ X ∈ Comps.erase C, om X := by
        calc 5 = ∑ _X ∈ Comps.erase C, 1 := by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hC, hk6]
          _ ≤ ∑ X ∈ Comps.erase C, om X := Finset.sum_le_sum fun X hX => hom_ge1 X (Finset.mem_of_mem_erase hX)
      rcases hcard3_prop C hC h3 with ⟨_, _, hCd⟩ | ⟨h2, _⟩
      · exact hK5_3ind (Comps.erase C) (Finset.erase_subset _ _) h5o C (Finset.mem_sdiff.mpr ⟨hC, Finset.notMem_erase _ _⟩) ⟨h3, hCd⟩
      · have := hom_all1 C hC; omega
    -- So ALL 6 components have card in {1, 2} => card + odd = 2 => (m - s) + o = 6*2 = 12 < 14! Contradicts ho_ge!
    have hpar12 : ∑ X ∈ Comps, (X.card + if Odd X.card then 1 else 0) = 12 := by
      have h1 : ∀ X ∈ Comps, X.card + (if Odd X.card then 1 else 0) = 2 := fun X hX => by
        have := hcard_pos X hX; have := hcard_le2 X hX
        have : X.card = 1 ∨ X.card = 2 := by omega
        rcases this with h | h <;> simp [h, Nat.odd_iff]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, hk6]
    rw [Finset.sum_add_distrib, hsum_card, ← Finset.card_filter] at hpar12
    change m - s + o = 12 at hpar12
    omega

end E19N13H3H2Proof

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1

/-- H1: Fano core with `extra = L3 \ K` 2-colorable (`r in {0, 1, 2}`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∀ (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13)),
      u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id →
      (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q →
      Disjoint P Q → P.card = 7 → Q.card = 5 →
      (∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card) →
      Function.Injective B →
      (∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)}) →
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q)) →
      3 * (∑ c : Fin 7, (B c ∩ Q).card) +
        ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9 →
      (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → c3 A ≠ c3 B') →
      (∃ cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin 2,
        ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B') →
      ∃ c : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → c A ≠ c B'

/-- H2: Fano core with `extra = L3 \ K` NOT 2-colorable (`r in {3, 4}`). -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    55 ≤ L.card →
    (∀ b ∈ L, b.card ≤ 5) →
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 12 →
    ∀ (u : Fin 13) (P Q : Finset (Fin 13)) (eP : Fin 7 ≃ P) (B : Fin 7 → Finset (Fin 13)),
      u ∉ (L.filter fun b => 3 ≤ b.card).biUnion id →
      (L.filter fun b => 3 ≤ b.card).biUnion id = P ∪ Q →
      Disjoint P Q → P.card = 7 → Q.card = 5 →
      (∀ c : Fin 7, B c ∈ L.filter fun b => 3 ≤ b.card) →
      Function.Injective B →
      (∀ c : Fin 7, B c ∩ P = {(eP c : Fin 13), (eP (c + 1) : Fin 13), (eP (c + 3) : Fin 13)}) →
      (∀ c₁ c₂ : Fin 7, c₁ ≠ c₂ → Disjoint (B c₁ ∩ Q) (B c₂ ∩ Q)) →
      3 * (∑ c : Fin 7, (B c ∩ Q).card) +
        ∑ b ∈ (L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B, (b.card * (b.card - 1) / 2 - 1) ≤ 9 →
      (∃ c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7,
        ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → c3 A ≠ c3 B') →
      (¬ ∃ cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin 2,
        ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B') →
      ∃ c : L → Fin 13, ∀ A B' : L, A ≠ B' → (A.val ∩ B'.val).Nonempty → c A ≠ c B'

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2.H2 := by
  intro h1 h2 L hsize hlin hcov h55 _ _ hle5 hW12 hno6 h7col
  obtain ⟨K, hKsub, hK7, hKclq⟩ :=
    E19N13H3H2Proof.exists_K7_of_H3_H2 L hsize hlin hcov h55 hW12 hno6
  obtain ⟨u, P, Q, eP, B, hu, hW, hPQ, hP7, hQ5, hBL3, hBinj, hBP, hBQ, hcost⟩ :=
    E19N13H3H2Proof.fano_core_of_K7 L hsize hlin hcov h55 hle5 hW12 K hKsub hK7 hKclq
  by_cases h2col : ∃ cex : ↑((L.filter fun b => 3 ≤ b.card) \ Finset.univ.image B) → Fin 2,
      ∀ A B', A ≠ B' → (A.1 ∩ B'.1).Nonempty → cex A ≠ cex B'
  · exact h1 L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost h7col h2col
  · exact h2 L hsize hlin hcov h55 hle5 hW12 u P Q eP B hu hW hPQ hP7 hQ5 hBL3 hBinj hBP hBQ hcost h7col h2col

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R2_H2_R1
