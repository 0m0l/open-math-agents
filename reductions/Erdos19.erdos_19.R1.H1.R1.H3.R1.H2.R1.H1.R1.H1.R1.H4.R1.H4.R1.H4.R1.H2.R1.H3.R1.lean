import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1
import Mathlib.Logic.Relation

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1` (`n = 13`, `n_4 = 2`)

Analytically closes the entire `Δ_{L_3} ≤ 3` with `12 ≤ |L_3| ≤ 13` regime of `P.H4.R1.H2.R1.H3`
(exact two 4-blocks `b_1, b_2`, all other blocks `≤ 3`, `9 ≤ |L_3| ≤ 13`, `hMcore`):
- `|L_3| = 13` with `Δ_{L_3} ≤ 3` is impossible by double-counting (`41 ≤ 39`);
- `|L_3| = 12` with `Δ_{L_3} ≤ 3` admits a proper 6-coloring via degree-list Brooks coloring
  (using a universal `K_7` clique saturation identity and Lovász cherry connectivity), followed by
  single-edge matching absorption on the unique `d_{L_3}(v_0) = 2` vertex, contradicting `hMcore`.

Splits the remaining cases into four disjoint sub-leaves (all preserving `12 ≤ |W|` and `hMcore`):
- `H1`: `Δ_{L_3} = 6`;
- `H2`: `Δ_{L_3} = 5` (and `∀ v, d_{L_3}(v) ≤ 5`);
- `H3`: `Δ_{L_3} = 4` (and `∀ v, d_{L_3}(v) ≤ 4`);
- `H4`: `Δ_{L_3} ≤ 3` and `9 ≤ |L_3| ≤ 11`.
-/

namespace E19H42TwoFours

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Universal `K_7` clique saturation: in any linear space on `Fin 13` with `|L3| = 12`, `Δ_{L3} ≤ 3`,
and at most two 4-blocks (all other blocks of size 3), no 7 blocks of `L3` can be pairwise intersecting. -/
private lemma no_K7_clique (L3 : Finset Block13) (b₁ b₂ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₂ : b₂ ∈ L3) (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∀ K ⊆ L3, K.card = 7 → ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) := by
  intro K hKL3 hK7 hclq
  let dK (v : Fin 13) : ℕ := (K.filter fun b => v ∈ b).card
  have hdK_le3 : ∀ v : Fin 13, dK v ≤ 3 := fun v =>
    (card_le_card (filter_subset_filter _ hKL3)).trans (hdeg3 v)
  -- Double count ordered distinct pairs (a, b) in K × K meeting at v
  have hpair_eq : ∑ v : Fin 13, dK v * (dK v - 1) = 42 := by
    have h1 : ∀ v : Fin 13, dK v * (dK v - 1) =
        ((K.filter fun b => v ∈ b).offDiag).card := fun v => by
      rw [offDiag_card]; dsimp only [dK]; rw [Nat.mul_sub_left_distrib, mul_one]
    have h2 : ∑ v : Fin 13, ((K.filter fun b => v ∈ b).offDiag).card = (K.offDiag).card := by
      have hpw : ((univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint
          (fun v => (K.filter fun b => v ∈ b).offDiag) := by
        intro u _ v _ huv
        refine disjoint_left.mpr fun p hpu hpv => ?_
        obtain ⟨h1u, h2u, hne⟩ := mem_offDiag.mp hpu
        obtain ⟨h1v, h2v, _⟩ := mem_offDiag.mp hpv
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ p.1 ∩ p.2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1u).2, (mem_filter.mp h2u).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1v).2, (mem_filter.mp h2v).2⟩))
        have hle := (card_le_card hsub).trans (hlin p.1 (hKL3 (mem_filter.mp h1u).1) p.2 (hKL3 (mem_filter.mp h2u).1) hne)
        rw [card_pair huv] at hle; omega
      have hcov : univ.biUnion (fun v : Fin 13 => (K.filter fun b => v ∈ b).offDiag) = K.offDiag := by
        ext p; simp only [mem_biUnion, mem_univ, true_and, mem_offDiag, mem_filter]
        constructor
        · rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, hne⟩; exact ⟨h1, h2, hne⟩
        · rintro ⟨h1, h2, hne⟩
          obtain ⟨v, hv⟩ := hclq p.1 h1 p.2 h2
          exact ⟨v, ⟨h1, (mem_inter.mp hv).1⟩, ⟨h2, (mem_inter.mp hv).2⟩, hne⟩
      rw [← card_biUnion hpw, hcov]
    calc ∑ v : Fin 13, dK v * (dK v - 1)
        = ∑ v : Fin 13, ((K.filter fun b => v ∈ b).offDiag).card := sum_congr rfl fun v _ => h1 v
      _ = (K.offDiag).card := h2
      _ = 42 := by rw [offDiag_card, hK7]
  let n4K := (K.filter fun b => b.card = 4).card
  have hn4K_le2 : n4K ≤ 2 := by
    have hsub : K.filter (fun b => b.card = 4) ⊆ {b₁, b₂} := by
      intro b hb
      by_contra hnot
      have hne1 : b ≠ b₁ := fun h => hnot (by subst h; simp)
      have hne2 : b ≠ b₂ := fun h => hnot (by subst h; simp)
      have h3 := hother3 b (hKL3 (mem_filter.mp hb).1) hne1 hne2
      have h4 := (mem_filter.mp hb).2; omega
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have hsum_dK : ∑ v : Fin 13, dK v = 21 + n4K := by
    have hcards : ∑ b ∈ K, b.card = 21 + n4K := by
      have hpt : ∀ b ∈ K, b.card = 3 + if b.card = 4 then 1 else 0 := fun b hb => by
        by_cases h4 : b.card = 4
        · simp [h4]
        · have hne1 : b ≠ b₁ := fun h => h4 (h ▸ hb₁4)
          have hne2 : b ≠ b₂ := fun h => h4 (h ▸ hb₂4)
          have h3 := hother3 b (hKL3 hb) hne1 hne2; simp [h3]
      calc ∑ b ∈ K, b.card = ∑ b ∈ K, (3 + if b.card = 4 then 1 else 0) := sum_congr rfl hpt
        _ = (∑ _b ∈ K, 3) + ∑ b ∈ K, if b.card = 4 then 1 else 0 := sum_add_distrib
        _ = 21 + n4K := by rw [sum_const, smul_eq_mul, hK7, ← card_filter]
    calc ∑ v : Fin 13, dK v = ∑ v : Fin 13, ∑ b ∈ K, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by dsimp only [dK]; rw [card_filter]
      _ = ∑ b ∈ K, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ K, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
      _ = 21 + n4K := hcards
  let V3 := univ.filter fun v : Fin 13 => dK v = 3
  let V1 := univ.filter fun v : Fin 13 => dK v = 1
  let V2 := univ.filter fun v : Fin 13 => dK v = 2
  have hcnt12 : V1.card + V2.card = n4K := by
    have hpt : ∀ v : Fin 13, dK v * (dK v - 1) + 2 * (if dK v = 1 ∨ dK v = 2 then 1 else 0) = 2 * dK v := by
      intro v; have := hdK_le3 v
      have : dK v = 0 ∨ dK v = 1 ∨ dK v = 2 ∨ dK v = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hsum := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl fun v _ => hpt v
    rw [sum_add_distrib, hpair_eq, ← mul_sum, ← mul_sum, hsum_dK, ← card_filter] at hsum
    have h12_eq : (univ.filter fun v : Fin 13 => dK v = 1 ∨ dK v = 2) = V1 ∪ V2 := by
      ext v; simp [V1, V2]
    have hdisj : Disjoint V1 V2 := disjoint_left.mpr fun v h1 h2 => by
      have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
    rw [h12_eq, card_union_of_disjoint hdisj] at hsum
    omega
  have hsum_parts : 3 * V3.card + V1.card + 2 * V2.card = 21 + n4K := by
    have hpt : ∀ v : Fin 13, dK v = (if dK v = 3 then 3 else 0) + (if dK v = 1 then 1 else 0) + (if dK v = 2 then 2 else 0) := by
      intro v; have := hdK_le3 v
      have : dK v = 0 ∨ dK v = 1 ∨ dK v = 2 ∨ dK v = 3 := by omega
      rcases this with h | h | h | h <;> simp [h]
    have hsum := sum_congr (s₁ := (univ : Finset (Fin 13))) rfl fun v _ => hpt v
    rw [hsum_dK, sum_add_distrib, sum_add_distrib] at hsum
    have h3 : ∑ v : Fin 13, (if dK v = 3 then 3 else 0) = 3 * V3.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    have h1 : ∑ v : Fin 13, (if dK v = 1 then 1 else 0) = V1.card := by
      rw [← sum_filter]; simp [V1]
    have h2 : ∑ v : Fin 13, (if dK v = 2 then 2 else 0) = 2 * V2.card := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
    rw [h3, h1, h2] at hsum; omega
  have hV3_card : V3.card = 7 := by omega
  -- All 5 remaining blocks in L3 \ K must lie in R6 = univ \ V3 (size 6), impossible!
  let R6 : Finset (Fin 13) := univ \ V3
  have hR6_card : R6.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ V3), card_univ, Fintype.card_fin, hV3_card]
  let rem := L3 \ K
  have hrem_card : rem.card = 5 := by rw [card_sdiff_of_subset hKL3, hcard12, hK7]
  have hrem_sub : ∀ b ∈ rem, b ⊆ R6 := by
    intro b hb v hvb
    refine mem_sdiff.mpr ⟨mem_univ v, fun hv3 => ?_⟩
    have hbL3 : b ∈ L3 := (mem_sdiff.mp hb).1
    have hbnotK : b ∉ K := (mem_sdiff.mp hb).2
    have hsub : insert b (K.filter fun a => v ∈ a) ⊆ L3.filter fun a => v ∈ a := by
      intro a ha; rcases mem_insert.mp ha with rfl | haK
      · exact mem_filter.mpr ⟨hbL3, hvb⟩
      · exact mem_filter.mpr ⟨hKL3 (mem_filter.mp haK).1, (mem_filter.mp haK).2⟩
    have hnm : b ∉ K.filter (fun a => v ∈ a) := fun h => hbnotK (mem_filter.mp h).1
    have hc := (card_le_card hsub).trans (hdeg3 v)
    rw [card_insert_of_notMem hnm] at hc
    have : dK v = 3 := (mem_filter.mp hv3).2
    change (K.filter fun a => v ∈ a).card = 3 at this; omega
  have hdegR : ∀ v ∈ R6, (rem.filter fun b => v ∈ b).card ≤ 2 := by
    intro v hvR
    let Sv := rem.filter fun b => v ∈ b
    have hpw : (Sv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_sdiff.mp (mem_filter.mp ha).1).1
        b (mem_sdiff.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ R6.erase v := by
      intro x hx; obtain ⟨b, hbSv, hxb⟩ := mem_biUnion.mp hx
      exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, hrem_sub b (mem_filter.mp hbSv).1 (mem_erase.mp hxb).2⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem hvR, hR6_card] at hc
    have h2Sv : 2 * Sv.card ≤ ∑ b ∈ Sv, (b.erase v).card := by
      calc 2 * Sv.card = ∑ _b ∈ Sv, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ Sv, (b.erase v).card := sum_le_sum fun b hb => by
              have hge3 : 3 ≤ b.card := by
                have hbL3 := (mem_sdiff.mp (mem_filter.mp hb).1).1
                by_cases h1 : b = b₁; · rw [h1, hb₁4]; omega
                by_cases h2 : b = b₂; · rw [h2, hb₂4]; omega
                have := hother3 b hbL3 h1 h2; omega
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
    change Sv.card ≤ 2; omega
  have hcnt : 3 * rem.card ≤ 12 := by
    calc 3 * rem.card = ∑ _b ∈ rem, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ b ∈ rem, b.card := sum_le_sum fun b hb => by
            have hbL3 := (mem_sdiff.mp hb).1
            by_cases h1 : b = b₁; · rw [h1, hb₁4]; omega
            by_cases h2 : b = b₂; · rw [h2, hb₂4]; omega
            have := hother3 b hbL3 h1 h2; omega
      _ = ∑ b ∈ rem, ∑ v ∈ R6, if v ∈ b then 1 else 0 := sum_congr rfl fun b hb => by
            rw [← card_filter]
            have heq : R6.filter (fun v => v ∈ b) = b := by
              ext v; simp only [mem_filter, and_iff_right_iff_imp]; exact fun hv => hrem_sub b hb hv
            rw [heq]
      _ = ∑ v ∈ R6, ∑ b ∈ rem, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ v ∈ R6, (rem.filter fun b => v ∈ b).card := sum_congr rfl fun v _ => by rw [card_filter]
      _ ≤ ∑ _v ∈ R6, 2 := sum_le_sum hdegR
      _ = 12 := by rw [sum_const, smul_eq_mul, hR6_card]
  omega

/-- When `b₁, b₂` are disjoint 4-blocks (`|L3| = 12`, `Δ_{L3} ≤ 3`), no `K_6` clique can consist of triples
each hitting `b₁ ∪ b₂` in exactly one vertex. -/
private lemma no_K6_disj_b12 (L3 : Finset Block13) (b₁ b₂ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₂ : b₂ ∈ L3) (hdisj12 : Disjoint b₁ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∀ K ⊆ (L3.erase b₁).erase b₂, K.card = 6 →
      (∀ a ∈ K, (a ∩ (b₁ ∪ b₂)).card = 1) →
      ¬ (∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty) := by
  intro K hKT hK6 hhit1 hclq
  have hKL3 : K ⊆ L3 := hKT.trans ((erase_subset _ _).trans (erase_subset _ _))
  have hb₁notK : b₁ ∉ K := fun h => (mem_erase.mp (mem_of_mem_erase (hKT h))).1 rfl
  have hb₂notK : b₂ ∉ K := fun h => (mem_erase.mp (hKT h)).1 rfl
  have hK3 : ∀ a ∈ K, a.card = 3 := fun a ha =>
    hother3 a (hKL3 ha) (mem_erase.mp (mem_of_mem_erase (hKT ha))).1 (mem_erase.mp (hKT ha)).1
  let B := b₁ ∪ b₂
  let R5 : Finset (Fin 13) := univ \ B
  have hB_card : B.card = 8 := by rw [card_union_of_disjoint hdisj12, hb₁4, hb₂4]
  have hR5_card : R5.card = 5 := by rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hB_card]
  let dK (v : Fin 13) : ℕ := (K.filter fun a => v ∈ a).card
  have hdK_B : ∀ v ∈ B, dK v ≤ 2 := by
    intro v hvB
    rcases mem_union.mp hvB with hv1 | hv2
    · have hsub : K.filter (fun a => v ∈ a) ⊆ (L3.filter fun a => v ∈ a).erase b₁ := fun a ha =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (hKT (mem_filter.mp ha).1))).1,
          mem_filter.mpr ⟨hKL3 (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hv1⟩)] at hc
      have := hdeg3 v; dsimp only [dK]; omega
    · have hsub : K.filter (fun a => v ∈ a) ⊆ (L3.filter fun a => v ∈ a).erase b₂ := fun a ha =>
        mem_erase.mpr ⟨(mem_erase.mp (hKT (mem_filter.mp ha).1)).1,
          mem_filter.mpr ⟨hKL3 (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩⟩
      have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hb₂, hv2⟩)] at hc
      have := hdeg3 v; dsimp only [dK]; omega
  have hdK_R : ∀ v ∈ R5, dK v ≤ 3 := fun v _ => (card_le_card (filter_subset_filter _ hKL3)).trans (hdeg3 v)
  have hsum_B : ∑ v ∈ B, dK v = 6 := by
    calc ∑ v ∈ B, dK v = ∑ v ∈ B, ∑ a ∈ K, if v ∈ a then 1 else 0 :=
          sum_congr rfl fun v _ => by dsimp only [dK]; rw [card_filter]
      _ = ∑ a ∈ K, ∑ v ∈ B, if v ∈ a then 1 else 0 := sum_comm
      _ = ∑ a ∈ K, (a ∩ B).card := sum_congr rfl fun a _ => by
            rw [← card_filter]; congr 1; ext v; simp [mem_inter, and_comm]
      _ = ∑ _a ∈ K, 1 := sum_congr rfl hhit1
      _ = 6 := by rw [sum_const, smul_eq_mul, hK6]
  have hsum_R : ∑ v ∈ R5, dK v = 12 := by
    have hall : ∑ v : Fin 13, dK v = 18 := by
      calc ∑ v : Fin 13, dK v = ∑ v : Fin 13, ∑ a ∈ K, if v ∈ a then 1 else 0 :=
            sum_congr rfl fun v _ => by dsimp only [dK]; rw [card_filter]
        _ = ∑ a ∈ K, ∑ v : Fin 13, if v ∈ a then 1 else 0 := sum_comm
        _ = ∑ a ∈ K, a.card := sum_congr rfl fun a _ => by rw [← card_filter]; simp
        _ = ∑ _a ∈ K, 3 := sum_congr rfl hK3
        _ = 18 := by rw [sum_const, smul_eq_mul, hK6]
    have hu : B ∪ R5 = univ := union_sdiff_of_subset (subset_univ B)
    rw [← hu, sum_union disjoint_sdiff_self_right, hsum_B] at hall; omega
  have hpair_eq : ∑ v : Fin 13, dK v * (dK v - 1) = 30 := by
    have h1 : ∀ v : Fin 13, dK v * (dK v - 1) = ((K.filter fun b => v ∈ b).offDiag).card := fun v => by
      rw [offDiag_card]; dsimp only [dK]; rw [Nat.mul_sub_left_distrib, mul_one]
    have h2 : ∑ v : Fin 13, ((K.filter fun b => v ∈ b).offDiag).card = (K.offDiag).card := by
      have hpw : ((univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint
          (fun v => (K.filter fun b => v ∈ b).offDiag) := by
        intro u _ v _ huv
        refine disjoint_left.mpr fun p hpu hpv => ?_
        obtain ⟨h1u, h2u, hne⟩ := mem_offDiag.mp hpu
        obtain ⟨h1v, h2v, _⟩ := mem_offDiag.mp hpv
        have hsub : ({u, v} : Finset (Fin 13)) ⊆ p.1 ∩ p.2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1u).2, (mem_filter.mp h2u).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1v).2, (mem_filter.mp h2v).2⟩))
        have hle := (card_le_card hsub).trans (hlin p.1 (hKL3 (mem_filter.mp h1u).1) p.2 (hKL3 (mem_filter.mp h2u).1) hne)
        rw [card_pair huv] at hle; omega
      have hcov : univ.biUnion (fun v : Fin 13 => (K.filter fun b => v ∈ b).offDiag) = K.offDiag := by
        ext p; simp only [mem_biUnion, mem_univ, true_and, mem_offDiag, mem_filter]
        constructor
        · rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, hne⟩; exact ⟨h1, h2, hne⟩
        · rintro ⟨h1, h2, hne⟩; obtain ⟨v, hv⟩ := hclq p.1 h1 p.2 h2
          exact ⟨v, ⟨h1, (mem_inter.mp hv).1⟩, ⟨h2, (mem_inter.mp hv).2⟩, hne⟩
      rw [← card_biUnion hpw, hcov]
    calc ∑ v : Fin 13, dK v * (dK v - 1) = ∑ v : Fin 13, ((K.filter fun b => v ∈ b).offDiag).card := sum_congr rfl fun v _ => h1 v
      _ = (K.offDiag).card := h2
      _ = 30 := by rw [offDiag_card, hK6]
  have hsplit30 : (∑ v ∈ B, dK v * (dK v - 1)) + ∑ v ∈ R5, dK v * (dK v - 1) = 30 := by
    have hu : B ∪ R5 = univ := union_sdiff_of_subset (subset_univ B)
    rw [← sum_union disjoint_sdiff_self_right, hu, hpair_eq]
  have hB_le6 : ∑ v ∈ B, dK v * (dK v - 1) ≤ 6 := by
    calc ∑ v ∈ B, dK v * (dK v - 1) ≤ ∑ v ∈ B, dK v := sum_le_sum fun v hv => by
          have := hdK_B v hv; have : dK v = 0 ∨ dK v = 1 ∨ dK v = 2 := by omega
          rcases this with h | h | h <;> simp [h]
      _ = 6 := hsum_B
  have hR_le24 : ∑ v ∈ R5, dK v * (dK v - 1) ≤ 24 := by
    calc ∑ v ∈ R5, dK v * (dK v - 1) ≤ ∑ v ∈ R5, 2 * dK v := sum_le_sum fun v hv => by
          have := hdK_R v hv; have : dK v = 0 ∨ dK v = 1 ∨ dK v = 2 ∨ dK v = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      _ = 2 * ∑ v ∈ R5, dK v := (mul_sum _ _ _).symm
      _ = 24 := by rw [hsum_R]
  have hR_eq24 : ∑ v ∈ R5, dK v * (dK v - 1) = 24 := by omega
  -- Every v ∈ R5 must have dK v ∈ {0, 3}! So exactly 4 vertices of R5 have dK v = 3, and 1 vertex z ∈ R5 has dK z = 0!
  have hR_03 : ∀ v ∈ R5, dK v = 0 ∨ dK v = 3 := by
    intro v hv
    by_contra hnot
    have hlt : dK v * (dK v - 1) < 2 * dK v := by
      have := hdK_R v hv; have : dK v = 1 ∨ dK v = 2 := by omega
      rcases this with h | h <;> simp [h]
    have hsum_lt : ∑ w ∈ R5, dK w * (dK w - 1) < 24 := by
      rw [← add_sum_erase R5 (fun w => dK w * (dK w - 1)) hv]
      have hrest : ∑ w ∈ R5.erase v, dK w * (dK w - 1) ≤ ∑ w ∈ R5.erase v, 2 * dK w :=
        sum_le_sum fun w hw => by
          have := hdK_R w (mem_of_mem_erase hw)
          have : dK w = 0 ∨ dK w = 1 ∨ dK w = 2 ∨ dK w = 3 := by omega
          rcases this with h | h | h | h <;> simp [h]
      have hall2 : 2 * dK v + ∑ w ∈ R5.erase v, 2 * dK w = 24 := by
        rw [add_sum_erase R5 (fun w => 2 * dK w) hv, ← mul_sum, hsum_R]; rfl
      omega
    omega
  let R5_3 := R5.filter fun v => dK v = 3
  have hR5_3_card : R5_3.card = 4 := by
    have h3 : 3 * R5_3.card = 12 := by
      calc 3 * R5_3.card = ∑ _v ∈ R5_3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ = ∑ v ∈ R5_3, dK v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
        _ = ∑ v ∈ R5, dK v := by
              rw [← sum_filter_add_sum_filter_not R5 (fun v => dK v = 3)]
              have h0 : ∑ v ∈ R5.filter (fun v => ¬ dK v = 3), dK v = 0 :=
                sum_eq_zero fun v hv => by
                  rcases hR_03 v (mem_filter.mp hv).1 with h | h; exact h; exact ((mem_filter.mp hv).2 h).elim
              rw [h0, add_zero]
        _ = 12 := hsum_R
    omega
  have hR5_0_card : (R5 \ R5_3).card = 1 := by rw [card_sdiff_of_subset (filter_subset _ _), hR5_card, hR5_3_card]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hR5_0_card
  have hzR5 : z ∈ R5 := (mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)).1
  -- All 4 remaining triples in rem = L3 \ (K ∪ {b₁, b₂}) must be disjoint from R5_3, hence can only hit R5 at z!
  -- And each triple in rem hits b₁ in <= 1 and b₂ in <= 1, so MUST contain z! Contradicts d_{L3}(z) <= 3!
  let K12 := insert b₁ (insert b₂ K)
  have hK12_sub : K12 ⊆ L3 := insert_subset hb₁ (insert_subset hb₂ hKL3)
  have hne12 : b₁ ≠ b₂ := fun h => by
    have := h ▸ hdisj12; rw [disjoint_self] at this; rw [this] at hb₂4; simp at hb₂4
  have hK12_card : K12.card = 8 := by
    rw [card_insert_of_notMem (by simp [hne12, hb₁notK]), card_insert_of_notMem hb₂notK, hK6]
  let rem := L3 \ K12
  have hrem_card : rem.card = 4 := by rw [card_sdiff_of_subset hK12_sub, hcard12, hK12_card]
  have hrem_z : ∀ a ∈ rem, z ∈ a := by
    intro a ha
    have haL3 : a ∈ L3 := (mem_sdiff.mp ha).1
    have hane1 : a ≠ b₁ := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_self _ _)
    have hane2 : a ≠ b₂ := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
    have ha3 : a.card = 3 := hother3 a haL3 hane1 hane2
    have hdisj_R53 : Disjoint a R5_3 := by
      refine disjoint_left.mpr fun v hva hv3 => ?_
      have hanotK : a ∉ K := fun h => (mem_sdiff.mp ha).2 (mem_insert_of_mem (mem_insert_of_mem h))
      have hsub : insert a (K.filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b := by
        intro b hb; rcases mem_insert.mp hb with rfl | hbK
        · exact mem_filter.mpr ⟨haL3, hva⟩
        · exact mem_filter.mpr ⟨hKL3 (mem_filter.mp hbK).1, (mem_filter.mp hbK).2⟩
      have hnm : a ∉ K.filter (fun b => v ∈ b) := fun h => hanotK (mem_filter.mp h).1
      have hc := (card_le_card hsub).trans (hdeg3 v)
      rw [card_insert_of_notMem hnm] at hc
      have : dK v = 3 := (mem_filter.mp hv3).2; change (K.filter fun b => v ∈ b).card = 3 at this; omega
    have haB_le2 : (a ∩ B).card ≤ 2 := by
      have hu : a ∩ B = (a ∩ b₁) ∪ (a ∩ b₂) := inter_union_distrib_left a b₁ b₂
      rw [hu]; exact (card_union_le _ _).trans (Nat.add_le_add (hlin a haL3 b₁ hb₁ hane1) (hlin a haL3 b₂ hb₂ hane2))
    have haR_pos : (a \ B).Nonempty := card_pos.mp (by have := card_sdiff_add_card_inter a B; omega)
    obtain ⟨w, hw⟩ := haR_pos
    have hwR5 : w ∈ R5 := mem_sdiff.mpr ⟨mem_univ w, (mem_sdiff.mp hw).2⟩
    have hwnot3 : w ∉ R5_3 := fun h => disjoint_left.mp hdisj_R53 (mem_sdiff.mp hw).1 h
    have hwz : w = z := mem_singleton.mp (hz_eq ▸ mem_sdiff.mpr ⟨hwR5, hwnot3⟩)
    exact hwz ▸ (mem_sdiff.mp hw).1
  have hsub_z : rem ⊆ L3.filter fun a => z ∈ a := fun a ha => mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hrem_z a ha⟩
  have hle3 := (card_le_card hsub_z).trans (hdeg3 z)
  omega

set_option maxHeartbeats 2400000 in
/-- Lovász cherry lemma: any connected, 2-connected, non-clique intersection graph `C` with `∀ w ∈ C, 4 ≤ deg_C(w)`
has a cherry `(x, z, y)` (`x, y ∈ N_C(z)` non-adjacent) such that `(C.erase x).erase y` is connected. -/
private lemma exists_lovasz_cherry (C : Finset Block13)
    (hCconn : ∀ A ⊆ C, A.Nonempty → (C \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ C \ A, (a ∩ b).Nonempty)
    (hC2conn : ∀ v ∈ C, ∀ A ⊆ C.erase v, A.Nonempty → (C.erase v \ A).Nonempty →
      ∃ a ∈ A, ∃ b ∈ C.erase v \ A, (a ∩ b).Nonempty)
    (hCdeg4 : ∀ v ∈ C, 4 ≤ ((C.erase v).filter fun b => (v ∩ b).Nonempty).card)
    (hCnonclq : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ (x ∩ y).Nonempty) :
    ∃ x ∈ C, ∃ y ∈ C, ∃ z ∈ C, x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
      ¬ (x ∩ y).Nonempty ∧ (x ∩ z).Nonempty ∧ (y ∩ z).Nonempty ∧
      ∀ A ⊆ (C.erase x).erase y, A.Nonempty → (((C.erase x).erase y) \ A).Nonempty →
        ∃ a ∈ A, ∃ b ∈ ((C.erase x).erase y) \ A, (a ∩ b).Nonempty := by
  classical
  obtain ⟨v0, hv0C, y0, hy0C, hv0y0, hv0y0_disj⟩ := hCnonclq
  let C' := C.erase v0
  have hC'_conn : ∀ A ⊆ C', A.Nonempty → (C' \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ C' \ A, (a ∩ b).Nonempty :=
    hC2conn v0 hv0C
  -- Check if C' is 2-connected!
  by_cases hC'2 : ∀ c ∈ C', ∀ A ⊆ C'.erase c, A.Nonempty → (C'.erase c \ A).Nonempty →
      ∃ a ∈ A, ∃ b ∈ C'.erase c \ A, (a ∩ b).Nonempty
  · -- Case 1: C' is 2-connected! Pick y ∈ C' non-adjacent to v0 that has a neighbor z ∈ N_C(v0)!
    let N0 := C'.filter fun b => (v0 ∩ b).Nonempty
    let Non0 := C' \ N0
    have hy0_in : y0 ∈ Non0 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hv0y0.symm, hy0C⟩,
      fun h => hv0y0_disj (mem_filter.mp h).2⟩
    have hN0_ne : N0.Nonempty := card_pos.mp (by have := hCdeg4 v0 hv0C; dsimp only [N0, C']; omega)
    obtain ⟨z, hzN0, y, hyNon0, hzy⟩ := hC'_conn N0 (filter_subset _ _) hN0_ne ⟨y0, hy0_in⟩
    have hzC' : z ∈ C' := (mem_filter.mp hzN0).1
    have hyC' : y ∈ C' := (mem_sdiff.mp hyNon0).1
    have hv0z : (v0 ∩ z).Nonempty := (mem_filter.mp hzN0).2
    have hv0y_disj : ¬ (v0 ∩ y).Nonempty := fun h => (mem_sdiff.mp hyNon0).2 (mem_filter.mpr ⟨hyC', h⟩)
    have hvy_ne : v0 ≠ y := (mem_erase.mp hyC').1.symm
    have hvz_ne : v0 ≠ z := (mem_erase.mp hzC').1.symm
    have hyz_ne : y ≠ z := fun h => hv0y_disj (h ▸ hv0z)
    refine ⟨v0, hv0C, y, mem_of_mem_erase hyC', z, mem_of_mem_erase hzC',
      hvy_ne, hvz_ne, hyz_ne, hv0y_disj, hv0z, by rw [inter_comm]; exact hzy, ?_⟩
    exact hC'2 y hyC'
  · -- Case 2: C' has a cut-vertex!
    push Not at hC'2
    -- Helper: reachability in a subset W of C
    let adj (a b : Block13) : Prop := (a ∩ b).Nonempty
    -- Define the finite set of valid cuts (c, A) in C': c ∈ C', A ⊆ C'.erase c, A.Nonempty, (C'.erase c \ A).Nonempty, no edge between A and C'.erase c \ A
    let isCut (c : Block13) (A : Finset Block13) : Prop :=
      c ∈ C' ∧ A ⊆ C'.erase c ∧ A.Nonempty ∧ (C'.erase c \ A).Nonempty ∧
      ∀ a ∈ A, ∀ b ∈ C'.erase c \ A, ¬ (a ∩ b).Nonempty
    let Cuts := (C' ×ˢ C'.powerset).filter fun p => isCut p.1 p.2
    have hCuts_ne : Cuts.Nonempty := by
      obtain ⟨c, hcC', A, hAsub, hAne, hBne, hno⟩ := hC'2
      refine ⟨(c, A), mem_filter.mpr ⟨mem_product.mpr ⟨hcC', mem_powerset.mpr (hAsub.trans (erase_subset _ _))⟩,
        hcC', hAsub, hAne, hBne, fun a ha b hb => not_nonempty_iff_eq_empty.mpr (hno a ha b hb)⟩⟩
    obtain ⟨⟨c1, A1⟩, h1_mem, h1_min⟩ := exists_min_image Cuts (fun p => p.2.card) hCuts_ne
    obtain ⟨hc1C', hA1sub, hA1ne, hB1ne, hA1iso⟩ := (mem_filter.mp h1_mem).2
    let B1 := C'.erase c1 \ A1
    let Cuts2 := Cuts.filter fun p => p.2 ⊆ B1
    have hCuts2_ne : Cuts2.Nonempty := by
      refine ⟨(c1, B1), mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hc1C', mem_powerset.mpr (sdiff_subset.trans (erase_subset _ _))⟩,
        hc1C', sdiff_subset, hB1ne, ?_, ?_⟩, Subset.rfl⟩⟩
      · obtain ⟨a, ha⟩ := hA1ne
        exact ⟨a, mem_sdiff.mpr ⟨hA1sub ha, fun h => (mem_sdiff.mp h).2 ha⟩⟩
      · intro b hb a ha hab
        have haA1 : a ∈ A1 := by
          by_contra hnot; exact (mem_sdiff.mp ha).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp ha).1, hnot⟩)
        exact hA1iso a haA1 b hb (by rw [inter_comm]; exact hab)
    obtain ⟨⟨c2, A2⟩, h2_mem, h2_min⟩ := exists_min_image Cuts2 (fun p => p.2.card) hCuts2_ne
    have h2_cut := (mem_filter.mp h2_mem).1
    have hA2_sub_B1 : A2 ⊆ B1 := (mem_filter.mp h2_mem).2
    obtain ⟨hc2C', hA2sub, hA2ne, hB2ne, hA2iso⟩ := (mem_filter.mp h2_cut).2
    -- Disjoint A1 A2 and no edge between A1 and A2
    have hA12_disj : Disjoint A1 A2 := disjoint_sdiff_self_right.mono Subset.rfl hA2_sub_B1
    have hA12_no : ∀ a ∈ A1, ∀ b ∈ A2, ¬ (a ∩ b).Nonempty := fun a ha b hb => hA1iso a ha b (hA2_sub_B1 hb)
    -- v0 must have a neighbor x ∈ A1 (else c1 separates A1 from v0 in C!)
    have hx_ex : ∃ x ∈ A1, (v0 ∩ x).Nonempty := by
      by_contra hno; push Not at hno
      have hA1C : A1 ⊆ C.erase c1 := fun a ha =>
        mem_erase.mpr ⟨(mem_erase.mp (hA1sub ha)).1, mem_of_mem_erase (mem_of_mem_erase (hA1sub ha))⟩
      have hv0_in : v0 ∈ C.erase c1 \ A1 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hc1C').1.symm, hv0C⟩,
        fun h => (mem_erase.mp (mem_of_mem_erase (hA1sub h))).1 rfl⟩
      obtain ⟨a, haA1, b, hbRest, hab⟩ := hC2conn c1 (mem_of_mem_erase hc1C') A1 hA1C hA1ne ⟨v0, hv0_in⟩
      by_cases hbv0 : b = v0
      · exact not_nonempty_iff_eq_empty.mpr (hno a haA1) (by rw [inter_comm]; exact hbv0 ▸ hab)
      · have hbB1 : b ∈ B1 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hbRest).1).1,
          mem_erase.mpr ⟨hbv0, mem_of_mem_erase (mem_sdiff.mp hbRest).1⟩⟩, (mem_sdiff.mp hbRest).2⟩
        exact hA1iso a haA1 b hbB1 hab
    have hy_ex : ∃ y ∈ A2, (v0 ∩ y).Nonempty := by
      by_contra hno; push Not at hno
      have hA2C : A2 ⊆ C.erase c2 := fun a ha =>
        mem_erase.mpr ⟨(mem_erase.mp (hA2sub ha)).1, mem_of_mem_erase (mem_of_mem_erase (hA2sub ha))⟩
      have hv0_in : v0 ∈ C.erase c2 \ A2 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hc2C').1.symm, hv0C⟩,
        fun h => (mem_erase.mp (mem_of_mem_erase (hA2sub h))).1 rfl⟩
      obtain ⟨a, haA2, b, hbRest, hab⟩ := hC2conn c2 (mem_of_mem_erase hc2C') A2 hA2C hA2ne ⟨v0, hv0_in⟩
      by_cases hbv0 : b = v0
      · exact not_nonempty_iff_eq_empty.mpr (hno a haA2) (by rw [inter_comm]; exact hbv0 ▸ hab)
      · have hbB2 : b ∈ C'.erase c2 \ A2 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (mem_sdiff.mp hbRest).1).1,
          mem_erase.mpr ⟨hbv0, mem_of_mem_erase (mem_sdiff.mp hbRest).1⟩⟩, (mem_sdiff.mp hbRest).2⟩
        exact hA2iso a haA2 b hbB2 hab
    obtain ⟨x, hxA1, hv0x⟩ := hx_ex
    obtain ⟨y, hyA2, hv0y⟩ := hy_ex
    have hxC' : x ∈ C' := mem_of_mem_erase (hA1sub hxA1)
    have hyC' : y ∈ C' := mem_of_mem_erase (hA2sub hyA2)
    have hxy_ne : x ≠ y := fun h => disjoint_left.mp hA12_disj hxA1 (h ▸ hyA2)
    have hxv0_ne : x ≠ v0 := (mem_erase.mp hxC').1
    have hyv0_ne : y ≠ v0 := (mem_erase.mp hyC').1
    have hxy_disj : ¬ (x ∩ y).Nonempty := hA12_no x hxA1 y hyA2
    -- Prove V = (C.erase x).erase y is connected!
    let V := (C.erase x).erase y
    let V' := (C'.erase x).erase y
    have hV'_sub : V' ⊆ V := fun u hu =>
      mem_erase.mpr ⟨(mem_erase.mp hu).1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hu)).1,
        mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hu))⟩⟩
    have hc1V' : c1 ∈ V' := mem_erase.mpr ⟨fun h => (mem_erase.mp (mem_sdiff.mp (hA2_sub_B1 hyA2)).1).1 h.symm,
      mem_erase.mpr ⟨fun h => (mem_erase.mp (hA1sub hxA1)).1 h.symm, hc1C'⟩⟩
    have hc2V' : c2 ∈ V' := mem_erase.mpr ⟨fun h => (mem_erase.mp (hA2sub hyA2)).1 h.symm,
      mem_erase.mpr ⟨fun h => by
        subst h
        -- c2 = x ∈ A1! Can c2 ∈ A1?! Wait: if c2 ∈ A1, then A2 ⊆ B1 has NO edges to c2, so A2 is isolated from C' \ A2!
        have hno_c2 : ∀ a ∈ A2, ¬ (a ∩ c2).Nonempty := fun a ha h => hA1iso c2 hxA1 a (hA2_sub_B1 ha) (by rw [inter_comm]; exact h)
        obtain ⟨a, haA2, b, hbRest, hab⟩ := hC'_conn A2 (hA2sub.trans (erase_subset _ _)) hA2ne
          ⟨c2, mem_sdiff.mpr ⟨hc2C', fun h => (mem_erase.mp (hA2sub h)).1 rfl⟩⟩
        by_cases hbc2 : b = c2
        · exact hno_c2 a haA2 (hbc2 ▸ hab)
        · exact hA2iso a haA2 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc2, (mem_sdiff.mp hbRest).1⟩, (mem_sdiff.mp hbRest).2⟩) hab,
      hc2C'⟩⟩
    -- Prove V' is connected!
    -- Any non-empty proper subset S of V' with no edges to V' \ S leads to a contradiction!
    have hV'_conn : ∀ S ⊆ V', S.Nonempty → (V' \ S).Nonempty →
        ∃ a ∈ S, ∃ b ∈ V' \ S, (a ∩ b).Nonempty := by
      intro S hSV' hSne hTne
      by_contra hno; push Not at hno
      -- WLOG c1 ∈ V' \ S (otherwise swap S and V' \ S)
      have hsym : ∀ W ⊆ V', W.Nonempty → c1 ∉ W →
          (∀ a ∈ W, ∀ b ∈ V' \ W, ¬ (a ∩ b).Nonempty) → False := by
        intro W hWV' hWne hc1notW hWiso
        -- First check if W ∩ (A1.erase x) is nonempty!
        by_cases hW1 : (W ∩ A1.erase x).Nonempty
        · let D := W ∩ A1.erase x
          have hD_sub : D ⊆ C'.erase x := fun a ha =>
            mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp ha).2).1, mem_of_mem_erase (hA1sub (mem_of_mem_erase (mem_inter.mp ha).2))⟩
          have hD_lt : D.card < A1.card := by
            have hss : D ⊂ A1 := Finset.ssubset_iff_subset_ne.mpr
              ⟨inter_subset_right.trans (erase_subset _ _), fun heq => (mem_erase.mp (mem_inter.mp (heq ▸ hxA1)).2).1 rfl⟩
            exact card_lt_card hss
          have hD_iso : ∀ a ∈ D, ∀ b ∈ C'.erase x \ D, ¬ (a ∩ b).Nonempty := by
            intro a haD b hbRest hab
            have haW : a ∈ W := (mem_inter.mp haD).1
            have haA1 : a ∈ A1 := mem_of_mem_erase (mem_inter.mp haD).2
            have hbC' : b ∈ C' := mem_of_mem_erase (mem_sdiff.mp hbRest).1
            have hbx : b ≠ x := (mem_erase.mp (mem_sdiff.mp hbRest).1).1
            by_cases hbc1 : b = c1
            · exact hWiso a haW c1 (mem_sdiff.mpr ⟨hc1V', hc1notW⟩) (hbc1 ▸ hab)
            · have hbA1 : b ∈ A1 := by
                by_contra hnot
                exact hA1iso a haA1 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc1, hbC'⟩, hnot⟩) hab
              have hby : b ≠ y := fun h => disjoint_left.mp hA12_disj hbA1 (h ▸ hyA2)
              have hbV' : b ∈ V' := mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbC'⟩⟩
              have hbnotW : b ∉ W := fun h => (mem_sdiff.mp hbRest).2 (mem_inter.mpr ⟨h, mem_erase.mpr ⟨hbx, hbA1⟩⟩)
              exact hWiso a haW b (mem_sdiff.mpr ⟨hbV', hbnotW⟩) hab
          have hD_cut : (x, D) ∈ Cuts := mem_filter.mpr ⟨mem_product.mpr ⟨hxC', mem_powerset.mpr (hD_sub.trans (erase_subset _ _))⟩,
            hxC', hD_sub, hW1, ⟨c1, mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hA1sub hxA1)).1.symm, hc1C'⟩,
              fun h => (mem_erase.mp (hA1sub (mem_of_mem_erase (mem_inter.mp h).2))).1 rfl⟩⟩, hD_iso⟩
          have hge := h1_min (x, D) hD_cut; dsimp only at hge; omega
        · -- W is disjoint from A1.erase x! Next check if W ∩ (A2.erase y) is nonempty AND c2 ∉ W!
          have hW_disj_A1 : Disjoint W A1 := disjoint_left.mpr fun a haW haA1 => by
            have hax : a ≠ x := (mem_erase.mp (mem_of_mem_erase (hWV' haW))).1
            exact hW1 ⟨a, mem_inter.mpr ⟨haW, mem_erase.mpr ⟨hax, haA1⟩⟩⟩
          by_cases hW2 : (W ∩ A2.erase y).Nonempty ∧ c2 ∉ W
          · let D := W ∩ A2.erase y
            have hD_sub : D ⊆ C'.erase y := fun a ha =>
              mem_erase.mpr ⟨(mem_erase.mp (mem_inter.mp ha).2).1, mem_of_mem_erase (hA2sub (mem_of_mem_erase (mem_inter.mp ha).2))⟩
            have hD_sub_B1 : D ⊆ B1 := (inter_subset_right.trans (erase_subset _ _)).trans hA2_sub_B1
            have hD_lt : D.card < A2.card := by
              have hss : D ⊂ A2 := Finset.ssubset_iff_subset_ne.mpr
                ⟨inter_subset_right.trans (erase_subset _ _), fun heq => (mem_erase.mp (mem_inter.mp (heq ▸ hyA2)).2).1 rfl⟩
              exact card_lt_card hss
            have hD_iso : ∀ a ∈ D, ∀ b ∈ C'.erase y \ D, ¬ (a ∩ b).Nonempty := by
              intro a haD b hbRest hab
              have haW : a ∈ W := (mem_inter.mp haD).1
              have haA2 : a ∈ A2 := mem_of_mem_erase (mem_inter.mp haD).2
              have hbC' : b ∈ C' := mem_of_mem_erase (mem_sdiff.mp hbRest).1
              have hby : b ≠ y := (mem_erase.mp (mem_sdiff.mp hbRest).1).1
              by_cases hbc2 : b = c2
              · exact hWiso a haW c2 (mem_sdiff.mpr ⟨hc2V', hW2.2⟩) (hbc2 ▸ hab)
              · have hbA2 : b ∈ A2 := by
                  by_contra hnot
                  exact hA2iso a haA2 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc2, hbC'⟩, hnot⟩) hab
                have hbx : b ≠ x := fun h => disjoint_left.mp hA12_disj (h ▸ hxA1) hbA2
                have hbV' : b ∈ V' := mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbC'⟩⟩
                have hbnotW : b ∉ W := fun h => (mem_sdiff.mp hbRest).2 (mem_inter.mpr ⟨h, mem_erase.mpr ⟨hby, hbA2⟩⟩)
                exact hWiso a haW b (mem_sdiff.mpr ⟨hbV', hbnotW⟩) hab
            have hD_cut2 : (y, D) ∈ Cuts2 := mem_filter.mpr ⟨mem_filter.mpr
              ⟨mem_product.mpr ⟨hyC', mem_powerset.mpr (hD_sub.trans (erase_subset _ _))⟩,
                hyC', hD_sub, hW2.1, ⟨c2, mem_sdiff.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp (hA2sub hyA2)).1.symm, hc2C'⟩,
                  fun h => (mem_erase.mp (hA2sub (mem_of_mem_erase (mem_inter.mp h).2))).1 rfl⟩⟩, hD_iso⟩, hD_sub_B1⟩
            have hge := h2_min (y, D) hD_cut2; dsimp only at hge; omega
          · -- Either W is disjoint from A2, OR c2 ∈ W!
            -- In either case, let W' = if c2 ∈ W then W ∪ A2 else W!
            -- Wait: W' ⊆ C' \ A1, W'.Nonempty, c1 ∉ W', and NO edge from W' to C' \ W'?!
            -- Let's check:
            -- If c2 ∉ W, then W is disjoint from A1 AND A2, so W has NO edges to x ∈ A1 or y ∈ A2 -> W is disconnected in C'!
            -- If c2 ∈ W, then W' = W ∪ A2 has NO edges to x ∈ A1, and y ∈ A2 ⊆ W', so W' is disconnected in C'!
            by_cases hc2W : c2 ∈ W
            · let W' := W ∪ A2
              have hW'C' : W' ⊆ C' := union_subset (hWV'.trans ((erase_subset _ _).trans (erase_subset _ _))) (hA2sub.trans (erase_subset _ _))
              have hc1notW' : c1 ∉ W' := fun h => by
                rcases mem_union.mp h with h1 | h2
                · exact hc1notW h1
                · exact (mem_erase.mp (mem_sdiff.mp (hA2_sub_B1 h2)).1).1 rfl
              obtain ⟨a, haW', b, hbRest, hab⟩ := hC'_conn W' hW'C' ⟨c2, mem_union_left _ hc2W⟩
                ⟨c1, mem_sdiff.mpr ⟨hc1C', hc1notW'⟩⟩
              have hbC' : b ∈ C' := (mem_sdiff.mp hbRest).1
              have hbnotW' : b ∉ W' := (mem_sdiff.mp hbRest).2
              have hbnotW : b ∉ W := fun h => hbnotW' (mem_union_left _ h)
              have hbnotA2 : b ∉ A2 := fun h => hbnotW' (mem_union_right _ h)
              have hby : b ≠ y := fun h => hbnotA2 (h ▸ hyA2)
              rcases mem_union.mp haW' with haW | haA2
              · by_cases hbx : b = x
                · have hanotc1 : a ≠ c1 := fun h => hc1notW (h ▸ haW)
                  have haB1 : a ∈ B1 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hanotc1, mem_of_mem_erase (mem_of_mem_erase (hWV' haW))⟩,
                    fun h => disjoint_left.mp hW_disj_A1 haW h⟩
                  exact hA1iso x hxA1 a haB1 (by rw [inter_comm]; exact hbx ▸ hab)
                · exact hWiso a haW b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbC'⟩⟩, hbnotW⟩) hab
              · have hbc2 : b ≠ c2 := fun h => hbnotW (h ▸ hc2W)
                exact hA2iso a haA2 b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbc2, hbC'⟩, hbnotA2⟩) hab
            · have hW_disj_A2 : Disjoint W A2 := disjoint_left.mpr fun a haW haA2 => by
                have hay : a ≠ y := (mem_erase.mp (hWV' haW)).1
                exact hW2 ⟨⟨a, mem_inter.mpr ⟨haW, mem_erase.mpr ⟨hay, haA2⟩⟩⟩, hc2W⟩
              obtain ⟨a, haW, b, hbRest, hab⟩ := hC'_conn W (hWV'.trans ((erase_subset _ _).trans (erase_subset _ _))) hWne
                ⟨c1, mem_sdiff.mpr ⟨hc1C', hc1notW⟩⟩
              have hbC' : b ∈ C' := (mem_sdiff.mp hbRest).1
              have hbnotW : b ∉ W := (mem_sdiff.mp hbRest).2
              by_cases hbx : b = x
              · have hanotc1 : a ≠ c1 := fun h => hc1notW (h ▸ haW)
                have haB1 : a ∈ B1 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hanotc1, mem_of_mem_erase (mem_of_mem_erase (hWV' haW))⟩,
                  fun h => disjoint_left.mp hW_disj_A1 haW h⟩
                exact hA1iso x hxA1 a haB1 (by rw [inter_comm]; exact hbx ▸ hab)
              · by_cases hby : b = y
                · have hanotc2 : a ≠ c2 := fun h => hc2W (h ▸ haW)
                  have haB2 : a ∈ C'.erase c2 \ A2 := mem_sdiff.mpr ⟨mem_erase.mpr ⟨hanotc2, mem_of_mem_erase (mem_of_mem_erase (hWV' haW))⟩,
                    fun h => disjoint_left.mp hW_disj_A2 haW h⟩
                  exact hA2iso y hyA2 a haB2 (by rw [inter_comm]; exact hby ▸ hab)
                · exact hWiso a haW b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hby, mem_erase.mpr ⟨hbx, hbC'⟩⟩, hbnotW⟩) hab
      by_cases hc1S : c1 ∈ S
      · refine hsym (V' \ S) sdiff_subset hTne (fun h => (mem_sdiff.mp h).2 hc1S) fun a ha b hb hab => ?_
        have hbS : b ∈ S := by by_contra hn; exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, hn⟩)
        exact not_nonempty_iff_eq_empty.mpr (hno b hbS a ha) (by rw [inter_comm]; exact hab)
      · exact hsym S hSV' hSne hc1S fun a ha b hb => not_nonempty_iff_eq_empty.mpr (hno a ha b hb)
    -- Finally, V = insert v0 V' is connected because v0 has deg >= 4 -> at least 2 neighbors in V'!
    have hv0_nbr_V' : ∃ w ∈ V', (v0 ∩ w).Nonempty := by
      let N0 := (C.erase v0).filter fun b => (v0 ∩ b).Nonempty
      have h4 : 4 ≤ N0.card := hCdeg4 v0 hv0C
      have hpos : 0 < ((N0.erase x).erase y).card := by
        have h1 : (N0.erase x).card + 1 ≥ N0.card := by
          by_cases h : x ∈ N0; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
        have h2 : ((N0.erase x).erase y).card + 1 ≥ (N0.erase x).card := by
          by_cases h : y ∈ N0.erase x; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
        omega
      obtain ⟨w, hw⟩ := card_pos.mp hpos
      exact ⟨w, mem_erase.mpr ⟨(mem_erase.mp hw).1, mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase hw)).1,
        (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hw))).1⟩⟩,
        (mem_filter.mp (mem_of_mem_erase (mem_of_mem_erase hw))).2⟩
    refine ⟨x, mem_of_mem_erase hxC', y, mem_of_mem_erase hyC', v0, hv0C,
      hxy_ne, hxv0_ne, hyv0_ne, hxy_disj, by rw [inter_comm]; exact hv0x, by rw [inter_comm]; exact hv0y, ?_⟩
    intro A hAV hAne hBne
    by_contra hno; push Not at hno
    have hno' : ∀ a ∈ A, ∀ b ∈ V \ A, ¬ (a ∩ b).Nonempty :=
      fun a ha b hb => not_nonempty_iff_eq_empty.mpr (hno a ha b hb)
    obtain ⟨w0, hw0V', hv0w0⟩ := hv0_nbr_V'
    have hV_eq : V = insert v0 V' := by
      ext u; simp only [V, V', C', mem_erase, mem_insert]
      by_cases huv : u = v0
      · subst huv; simp [hv0C, hxv0_ne.symm, hyv0_ne.symm]
      · simp [huv]
    by_cases hA1 : (A ∩ V').Nonempty
    · by_cases hB1 : ((V \ A) ∩ V').Nonempty
      · obtain ⟨a, ha, b, hb, hab⟩ := hV'_conn (A ∩ V') inter_subset_right hA1 (by
          obtain ⟨u, hu⟩ := hB1
          exact ⟨u, mem_sdiff.mpr ⟨(mem_inter.mp hu).2, fun h => (mem_sdiff.mp (mem_inter.mp hu).1).2 (mem_inter.mp h).1⟩⟩)
        exact hno' a (mem_inter.mp ha).1 b (mem_sdiff.mpr ⟨hV'_sub (mem_sdiff.mp hb).1,
          fun h => (mem_sdiff.mp hb).2 (mem_inter.mpr ⟨h, (mem_sdiff.mp hb).1⟩)⟩) hab
      · -- V' ⊆ A, so V \ A = {v0}!
        have hV'A : V' ⊆ A := fun u hu => by
          by_contra hn; exact hB1 ⟨u, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hV'_sub hu, hn⟩, hu⟩⟩
        have hv0B : v0 ∈ V \ A := by
          obtain ⟨u, hu⟩ := hBne
          have huV : u ∈ V := (mem_sdiff.mp hu).1; rw [hV_eq] at huV
          rcases mem_insert.mp huV with rfl | huV'; exact hu; exact ((mem_sdiff.mp hu).2 (hV'A huV')).elim
        exact hno' w0 (hV'A hw0V') v0 hv0B (by rw [inter_comm]; exact hv0w0)
    · -- A ∩ V' = ∅, so A = {v0}!
      have hA_v0 : v0 ∈ A := by
        obtain ⟨u, hu⟩ := hAne
        have huV : u ∈ V := hAV hu; rw [hV_eq] at huV
        rcases mem_insert.mp huV with rfl | huV'; exact hu; exact (hA1 ⟨u, mem_inter.mpr ⟨hu, huV'⟩⟩).elim
      have hw0B : w0 ∈ V \ A := mem_sdiff.mpr ⟨hV'_sub hw0V', fun h => hA1 ⟨w0, mem_inter.mpr ⟨h, hw0V'⟩⟩⟩
      exact hno' v0 hA_v0 w0 hw0B hv0w0

set_option maxHeartbeats 2400000 in
/-- Degree-list Brooks 6-coloring of `L3` (`|L3| = 12`, exact two 4-blocks `b₁, b₂`, `Δ_{L3} ≤ 3`). -/
private lemma exists_six_coloring_n4_2 (L3 : Finset Block13) (b₁ b₂ : Block13)
    (hb₁ : b₁ ∈ L3) (hb₂ : b₂ ∈ L3) (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hother3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hcard12 : L3.card = 12)
    (hdeg3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∃ c : ↑L3 → Fin 6, ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  classical
  let T3 := (L3.erase b₁).erase b₂
  have hT3_card : T3.card = 10 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb₂⟩), card_erase_of_mem hb₁, hcard12]
  have hnoK7 := no_K7_clique L3 b₁ b₂ hb₁ hb₂ hb12 hb₁4 hb₂4 hother3 hlin hcard12 hdeg3
  -- Color b₁ with 0, and b₂ with (if Disjoint b₁ b₂ then 0 else 1)!
  let col2 : Fin 6 := if Disjoint b₁ b₂ then 0 else 1
  let pal (a : Block13) : Finset (Fin 6) :=
    univ.filter fun c : Fin 6 =>
      (c = 0 → ¬ (a ∩ b₁).Nonempty) ∧ (c = col2 → ¬ (a ∩ b₂).Nonempty)
  have htwo_mem : ∀ a : Block13, (2 : Fin 6) ∈ pal a := fun a =>
    mem_filter.mpr ⟨mem_univ _, fun h => by exfalso; revert h; decide, fun h => by
      exfalso; dsimp only [col2] at h; split_ifs at h <;> (revert h; decide)⟩
  have hpal_ge4 : ∀ a : Block13, 4 ≤ (pal a).card := by
    intro a
    have hsub : ({2, 3, 4, 5} : Finset (Fin 6)) ⊆ pal a := by
      intro c hc
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro h0; exact ((by decide : (0 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))) (h0 ▸ hc)).elim
      · intro h2; dsimp only [col2] at h2; split_ifs at h2
        · exact ((by decide : (0 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))) (h2 ▸ hc)).elim
        · exact ((by decide : (1 : Fin 6) ∉ ({2, 3, 4, 5} : Finset (Fin 6))) (h2 ▸ hc)).elim
    have hc4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
    exact hc4 ▸ card_le_card hsub
  have hpal_le6 : ∀ a : Block13, (pal a).card ≤ 6 := fun a =>
    (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hdeg_T3 : ∀ a ∈ T3, ((T3.erase a).filter fun b => (a ∩ b).Nonempty).card ≤ (pal a).card := by
    intro a haT
    have haL3 : a ∈ L3 := mem_of_mem_erase (mem_of_mem_erase haT)
    have hane1 : a ≠ b₁ := (mem_erase.mp (mem_of_mem_erase haT)).1
    have hane2 : a ≠ b₂ := (mem_erase.mp haT).1
    have ha3 : a.card = 3 := hother3 a haL3 hane1 hane2
    have hsub : (T3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
        a.biUnion fun v => (T3.erase a).filter fun b => v ∈ b := by
      intro b hb; obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_inter.mp hv).2⟩⟩
    have hpt : ∀ v ∈ a, ((T3.erase a).filter fun b => v ∈ b).card + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) ≤ 2 := by
      intro v hva
      let Lv := L3.filter fun b => v ∈ b
      have h1 : (T3.erase a).filter (fun b => v ∈ b) = ((Lv.erase b₁).erase b₂).erase a := by
        ext b; simp only [T3, Lv, mem_filter, mem_erase]; tauto
      rw [h1]
      have ha_in : a ∈ (Lv.erase b₁).erase b₂ :=
        mem_erase.mpr ⟨hane2, mem_erase.mpr ⟨hane1, mem_filter.mpr ⟨haL3, hva⟩⟩⟩
      rw [card_erase_of_mem ha_in]
      by_cases hv1 : v ∈ b₁ <;> by_cases hv2 : v ∈ b₂
      · rw [if_pos hv1, if_pos hv2,
          card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, hv2⟩⟩),
          card_erase_of_mem (mem_filter.mpr ⟨hb₁, hv1⟩)]
        have := hdeg3 v; dsimp only [Lv] at *; omega
      · rw [if_pos hv1, if_neg hv2]
        have hle := card_erase_le (s := Lv.erase b₁) (a := b₂)
        rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hv1⟩)] at hle
        have := hdeg3 v; dsimp only [Lv] at *; omega
      · rw [if_neg hv1, if_pos hv2]
        have hle1 : ((Lv.erase b₁).erase b₂).card + 1 = (Lv.erase b₁).card := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, hv2⟩⟩)]
          have hpos : 0 < (Lv.erase b₁).card := card_pos.mpr ⟨b₂, mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, hv2⟩⟩⟩
          dsimp only [Lv] at *; omega
        have hle2 := card_erase_le (s := Lv) (a := b₁)
        have := hdeg3 v; dsimp only [Lv] at *; omega
      · rw [if_neg hv1, if_neg hv2]
        have hle := (card_erase_le (s := Lv.erase b₁) (a := b₂)).trans (card_erase_le (s := Lv) (a := b₁))
        have := hdeg3 v; dsimp only [Lv] at *; omega
    have hdeg_sum : ((T3.erase a).filter fun b => (a ∩ b).Nonempty).card +
        (a ∩ b₁).card + (a ∩ b₂).card ≤ 6 := by
      have h1 := (card_le_card hsub).trans card_biUnion_le
      have h2 : ∑ v ∈ a, (((T3.erase a).filter fun b => v ∈ b).card + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0)) ≤ 6 := by
        calc _ ≤ ∑ _v ∈ a, 2 := sum_le_sum hpt
          _ = 6 := by rw [sum_const, smul_eq_mul, ha3]
      rw [sum_add_distrib, sum_add_distrib] at h2
      have hb1c : ∑ v ∈ a, (if v ∈ b₁ then 1 else 0) = (a ∩ b₁).card := by
        rw [← card_filter, filter_mem_eq_inter]
      have hb2c : ∑ v ∈ a, (if v ∈ b₂ then 1 else 0) = (a ∩ b₂).card := by
        rw [← card_filter, filter_mem_eq_inter]
      rw [hb1c, hb2c] at h2; omega
    -- Compute (pal a).card!
    have hpal_lb : 6 - (a ∩ b₁).card - (a ∩ b₂).card ≤ (pal a).card := by
      have hlin1 := hlin a haL3 b₁ hb₁ hane1
      have hlin2 := hlin a haL3 b₂ hb₂ hane2
      by_cases h1 : (a ∩ b₁).Nonempty <;> by_cases h2 : (a ∩ b₂).Nonempty
      · have hc1 : (a ∩ b₁).card = 1 := by have := card_pos.mpr h1; omega
        have hc2 : (a ∩ b₂).card = 1 := by have := card_pos.mpr h2; omega
        have := hpal_ge4 a; omega
      · have hc1 : (a ∩ b₁).card = 1 := by have := card_pos.mpr h1; omega
        have hc2 : (a ∩ b₂).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h2)
        have hsub5 : (univ.erase (0 : Fin 6)) ⊆ pal a := fun c hc =>
          mem_filter.mpr ⟨mem_univ _, fun h0 => ((mem_erase.mp hc).1 h0).elim, fun _ => h2⟩
        have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5; omega
      · have hc1 : (a ∩ b₁).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
        have hc2 : (a ∩ b₂).card = 1 := by have := card_pos.mpr h2; omega
        have hsub5 : (univ.erase col2) ⊆ pal a := fun c hc =>
          mem_filter.mpr ⟨mem_univ _, fun _ => h1, fun h0 => ((mem_erase.mp hc).1 h0).elim⟩
        have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5; omega
      · have hc1 : (a ∩ b₁).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h1)
        have hc2 : (a ∩ b₂).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h2)
        have hsub6 : (univ : Finset (Fin 6)) ⊆ pal a := fun c _ => mem_filter.mpr ⟨mem_univ _, fun _ => h1, fun _ => h2⟩
        have hc6 := card_le_card hsub6; rw [card_univ, Fintype.card_fin] at hc6; omega
    omega
  -- List-color any U ⊆ T3 by strong induction on U.card!
  have hgeneral : ∀ n : ℕ, ∀ U : Finset Block13, U.card = n → U ⊆ T3 →
      ∃ c : ↑U → Fin 6, (∀ A : ↑U, c A ∈ pal A.1) ∧
        (∀ A B : ↑U, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro U hUcard hUT
      by_cases hU0 : U.card = 0
      · have hUem : U = ∅ := card_eq_zero.mp hU0
        have hem : ∀ A : ↑U, False := fun A => notMem_empty A.1 (hUem ▸ A.2)
        exact ⟨fun A => (hem A).elim, fun A => (hem A).elim, fun A => (hem A).elim⟩
      by_cases hlt : ∃ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card < (pal a).card
      · obtain ⟨a, haU, hdega⟩ := hlt
        have her_card : (U.erase a).card < n := by
          have hpos : 0 < U.card := card_pos.mpr ⟨a, haU⟩
          rw [card_erase_of_mem haU]; omega
        obtain ⟨c', hc'pal, hc'prop⟩ := ih (U.erase a).card her_card (U.erase a) rfl ((erase_subset a U).trans hUT)
        let nbrs := (U.erase a).filter fun b => (a ∩ b).Nonempty
        let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
        have hused_lt : used.card < (pal a).card := (card_image_le.trans (by rw [card_attach])).trans_lt hdega
        have hex_col : ∃ col ∈ pal a, col ∉ used := by
          by_contra hall; push Not at hall
          have := card_le_card (fun col hcol => hall col hcol); omega
        obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
        refine ⟨fun B => if h : B.1 = a then col else c' ⟨B.1, mem_erase.mpr ⟨h, B.2⟩⟩, ?_, ?_⟩
        · intro B; by_cases hB : B.1 = a
          · simp only [dif_pos hB]; exact hB ▸ hcol_pal
          · simp only [dif_neg hB]; exact hc'pal ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
        · intro A B hne hinter
          by_cases hA : A.1 = a
          · have hB : B.1 ≠ a := fun h => hne (Subtype.ext (hA.trans h.symm))
            simp only [dif_pos hA, dif_neg hB]; intro heq; apply hcol_not
            exact mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
          · by_cases hB : B.1 = a
            · simp only [dif_neg hA, dif_pos hB]; intro heq; apply hcol_not
              exact mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
            · simp only [dif_neg hA, dif_neg hB]
              exact hc'prop ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
                (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U.erase a) → Block13) h))) hinter
      · -- Every vertex in U has deg_U(a) = |pal a| ∈ {4, 5, 6}!
        have htight : ∀ a ∈ U, ((U.erase a).filter fun b => (a ∩ b).Nonempty).card = (pal a).card := by
          intro a haU
          have hge : (pal a).card ≤ ((U.erase a).filter fun b => (a ∩ b).Nonempty).card := by
            by_contra hlt'; exact hlt ⟨a, haU, by omega⟩
          have hle := (card_le_card (filter_subset_filter _ (erase_subset_erase a hUT))).trans (hdeg_T3 a (hUT haU))
          omega
        -- If U is disconnected, color each piece by IH!
        by_cases hdisc : ∃ A ⊆ U, A.Nonempty ∧ (U \ A).Nonempty ∧ ∀ a ∈ A, ∀ b ∈ U \ A, ¬ (a ∩ b).Nonempty
        · obtain ⟨A, hAU, hAne, hBne, hno_edge⟩ := hdisc
          have hA_lt : A.card < n := by
            have := card_sdiff_add_card_eq_card hAU; have := card_pos.mpr hBne; omega
          have hB_lt : (U \ A).card < n := by
            have := card_sdiff_add_card_eq_card hAU; have := card_pos.mpr hAne; omega
          obtain ⟨cA, hcA_pal, hcA_prop⟩ := ih A.card hA_lt A rfl (hAU.trans hUT)
          obtain ⟨cB, hcB_pal, hcB_prop⟩ := ih (U \ A).card hB_lt (U \ A) rfl (sdiff_subset.trans hUT)
          refine ⟨fun B => if h : B.1 ∈ A then cA ⟨B.1, h⟩ else cB ⟨B.1, mem_sdiff.mpr ⟨B.2, h⟩⟩, ?_, ?_⟩
          · intro B; by_cases hB : B.1 ∈ A
            · simp only [dif_pos hB]; exact hcA_pal ⟨B.1, hB⟩
            · simp only [dif_neg hB]; exact hcB_pal ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
          · intro X Y hne hinter
            by_cases hX : X.1 ∈ A <;> by_cases hY : Y.1 ∈ A
            · simp only [dif_pos hX, dif_pos hY]
              exact hcA_prop ⟨X.1, hX⟩ ⟨Y.1, hY⟩ (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑A → Block13) h))) hinter
            · exact (hno_edge X.1 hX Y.1 (mem_sdiff.mpr ⟨Y.2, hY⟩) hinter).elim
            · exact (hno_edge Y.1 hY X.1 (mem_sdiff.mpr ⟨X.2, hX⟩) (by rw [inter_comm]; exact hinter)).elim
            · simp only [dif_neg hX, dif_neg hY]
              exact hcB_prop ⟨X.1, mem_sdiff.mpr ⟨X.2, hX⟩⟩ ⟨Y.1, mem_sdiff.mpr ⟨Y.2, hY⟩⟩
                (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ A) → Block13) h))) hinter
        · have hUconn : ∀ A ⊆ U, A.Nonempty → (U \ A).Nonempty → ∃ a ∈ A, ∃ b ∈ U \ A, (a ∩ b).Nonempty := by
            intro A hAU hAne hBne; by_contra hno; push Not at hno
            exact hdisc ⟨A, hAU, hAne, hBne, fun a ha b hb => not_nonempty_iff_eq_empty.mpr (hno a ha b hb)⟩
          have hUle10 : U.card ≤ 10 := (card_le_card hUT).trans (by omega)
          have hUdeg4 : ∀ v ∈ U, 4 ≤ ((U.erase v).filter fun b => (v ∩ b).Nonempty).card := fun v hv => by
            rw [htight v hv]; exact hpal_ge4 v
          -- Rule out U being a clique!
          have hUnonclq : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬ (x ∩ y).Nonempty := by
            by_contra hall; push Not at hall
            have hclq : ∀ a ∈ U, ∀ b ∈ U, (a ∩ b).Nonempty := fun a ha b hb => by
              by_cases hab : a = b
              · subst hab
                have h3 := hother3 a (mem_of_mem_erase (mem_of_mem_erase (hUT ha)))
                  (mem_erase.mp (mem_of_mem_erase (hUT ha))).1 (mem_erase.mp (hUT ha)).1
                simpa [inter_self] using card_pos.mp (by omega : 0 < a.card)
              · exact hall a ha b hb hab
            have hcard_eq : ∀ a ∈ U, U.card = (pal a).card + 1 := fun a ha => by
              have hfe : (U.erase a).filter (fun b => (a ∩ b).Nonempty) = U.erase a := by
                ext b; simp only [mem_filter, and_iff_left_iff_imp]; intro hb; exact hclq a ha b (mem_of_mem_erase hb)
              have ht := htight a ha; rw [hfe, card_erase_of_mem ha] at ht
              have := card_pos.mpr ⟨a, ha⟩; omega
            obtain ⟨a0, ha0U⟩ := card_pos.mp (by omega : 0 < U.card)
            have hU567 : U.card = 5 ∨ U.card = 6 ∨ U.card = 7 := by
              have := hcard_eq a0 ha0U; have := hpal_ge4 a0; have := hpal_le6 a0; omega
            have hUL3 : U ⊆ L3 := hUT.trans ((erase_subset _ _).trans (erase_subset _ _))
            have hb1notU : b₁ ∉ U := fun h => (mem_erase.mp (mem_of_mem_erase (hUT h))).1 rfl
            have hb2notU : b₂ ∉ U := fun h => (mem_erase.mp (hUT h)).1 rfl
            rcases hU567 with hU5 | hU6 | hU7
            · -- U.card = 5 -> every a ∈ U has |pal a| = 4 -> b₁, b₂ intersect AND every a ∈ U hits BOTH b₁ and b₂!
              have hpal4 : ∀ a ∈ U, (pal a).card = 4 := fun a ha => by have := hcard_eq a ha; omega
              have hnot_disj12 : ¬ Disjoint b₁ b₂ := fun hdisj => by
                have hcol2_0 : col2 = 0 := if_pos hdisj
                have hsub5 : univ.erase (0 : Fin 6) ⊆ pal a0 := fun c hc =>
                  mem_filter.mpr ⟨mem_univ _, fun h0 => ((mem_erase.mp hc).1 h0).elim,
                    fun h0 => ((mem_erase.mp hc).1 (hcol2_0 ▸ h0)).elim⟩
                have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5
                have := hpal4 a0 ha0U; omega
              have hhit12 : ∀ a ∈ U, (a ∩ b₁).Nonempty ∧ (a ∩ b₂).Nonempty := fun a ha => by
                have hp4 := hpal4 a ha
                constructor
                · by_contra hn1
                  have hsub5 : univ.erase col2 ⊆ pal a := fun c hc =>
                    mem_filter.mpr ⟨mem_univ _, fun _ => hn1, fun h => ((mem_erase.mp hc).1 h).elim⟩
                  have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5; omega
                · by_contra hn2
                  have hsub5 : univ.erase (0 : Fin 6) ⊆ pal a := fun c hc =>
                    mem_filter.mpr ⟨mem_univ _, fun h => ((mem_erase.mp hc).1 h).elim, fun _ => hn2⟩
                  have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5; omega
              -- K = insert b₁ (insert b₂ U) is a K_7 clique in L3!
              let K7 := insert b₁ (insert b₂ U)
              have hK7_card : K7.card = 7 := by
                rw [card_insert_of_notMem (by simp [hb12, hb1notU]), card_insert_of_notMem hb2notU, hU5]
              refine hnoK7 K7 (insert_subset hb₁ (insert_subset hb₂ hUL3)) hK7_card fun x hx y hy => ?_
              have h12_ne : (b₁ ∩ b₂).Nonempty := not_disjoint_iff_nonempty_inter.mp hnot_disj12
              have hb1_ne : (b₁ ∩ b₁).Nonempty := by simpa [inter_self] using card_pos.mp (by omega : 0 < b₁.card)
              have hb2_ne : (b₂ ∩ b₂).Nonempty := by simpa [inter_self] using card_pos.mp (by omega : 0 < b₂.card)
              rcases mem_insert.mp hx with rfl | hx' <;> rcases mem_insert.mp hy with rfl | hy'
              · exact hb1_ne
              · rcases mem_insert.mp hy' with rfl | hyU
                · exact h12_ne
                · rw [inter_comm]; exact (hhit12 y hyU).1
              · rcases mem_insert.mp hx' with rfl | hxU
                · rw [inter_comm]; exact h12_ne
                · exact (hhit12 x hxU).1
              · rcases mem_insert.mp hx' with rfl | hxU <;> rcases mem_insert.mp hy' with rfl | hyU
                · exact hb2_ne
                · rw [inter_comm]; exact (hhit12 y hyU).2
                · exact (hhit12 x hxU).2
                · exact hclq x hxU y hyU
            · -- U.card = 6 -> every a ∈ U has |pal a| = 5!
              have hpal5 : ∀ a ∈ U, (pal a).card = 5 := fun a ha => by have := hcard_eq a ha; omega
              by_cases hdisj12 : Disjoint b₁ b₂
              · -- Disjoint b₁, b₂: every a ∈ U hits b₁ ∪ b₂ in EXACTLY 1 vertex (since deg_U = 5 = 6 - |a ∩ b₁| - |a ∩ b₂|)!
                refine no_K6_disj_b12 L3 b₁ b₂ hb₁ hb₂ hdisj12 hb₁4 hb₂4 hother3 hlin hcard12 hdeg3 U hUT hU6 ?_ hclq
                intro a haU
                have hp5 := hpal5 a haU
                have hne_both : (a ∩ b₁).Nonempty ∨ (a ∩ b₂).Nonempty := by
                  by_contra hn; push Not at hn
                  have hsub6 : (univ : Finset (Fin 6)) ⊆ pal a := fun c _ =>
                    mem_filter.mpr ⟨mem_univ _, fun _ => not_nonempty_iff_eq_empty.mpr hn.1,
                      fun _ => not_nonempty_iff_eq_empty.mpr hn.2⟩
                  have hc6 := card_le_card hsub6; rw [card_univ, Fintype.card_fin] at hc6; omega
                -- From hdeg_T3 derivation: deg_U(a) + |a ∩ b₁| + |a ∩ b₂| <= 6 and deg_U(a) = 5 -> |a ∩ b₁| + |a ∩ b₂| <= 1!
                have hdeg_le : 5 + (a ∩ b₁).card + (a ∩ b₂).card ≤ 6 := by
                  have hhaL := hUL3 haU
                  have hane1 : a ≠ b₁ := (mem_erase.mp (mem_of_mem_erase (hUT haU))).1
                  have hane2 : a ≠ b₂ := (mem_erase.mp (hUT haU)).1
                  have ha3 : a.card = 3 := hother3 a hhaL hane1 hane2
                  have h5 : 5 = ((U.erase a).filter fun b => (a ∩ b).Nonempty).card := by rw [htight a haU, hp5]
                  have hleT := card_le_card (filter_subset_filter (fun b => (a ∩ b).Nonempty) (erase_subset_erase a hUT))
                  have hsub : (T3.erase a).filter (fun b => (a ∩ b).Nonempty) ⊆
                      a.biUnion fun v => (T3.erase a).filter fun b => v ∈ b := by
                    intro b hb; obtain ⟨v, hv⟩ := (mem_filter.mp hb).2
                    exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_inter.mp hv).2⟩⟩
                  have h1 := (card_le_card hsub).trans card_biUnion_le
                  have h2 : ∑ v ∈ a, (((T3.erase a).filter fun b => v ∈ b).card + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0)) ≤ 6 := by
                    calc _ ≤ ∑ _v ∈ a, 2 := sum_le_sum fun v hva => by
                            let Lv := L3.filter fun b => v ∈ b
                            have h1' : (T3.erase a).filter (fun b => v ∈ b) = ((Lv.erase b₁).erase b₂).erase a := by
                              ext b; simp only [T3, Lv, mem_filter, mem_erase]; tauto
                            rw [h1', card_erase_of_mem (mem_erase.mpr ⟨hane2, mem_erase.mpr ⟨hane1, mem_filter.mpr ⟨hhaL, hva⟩⟩⟩)]
                            by_cases hv1 : v ∈ b₁ <;> by_cases hv2 : v ∈ b₂
                            · exact (disjoint_left.mp hdisj12 hv1 hv2).elim
                            · rw [if_pos hv1, if_neg hv2]
                              have hle' := card_erase_le (s := Lv.erase b₁) (a := b₂)
                              rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hv1⟩)] at hle'
                              have := hdeg3 v; dsimp only [Lv] at *; omega
                            · rw [if_neg hv1, if_pos hv2]
                              have hle1' : ((Lv.erase b₁).erase b₂).card + 1 = (Lv.erase b₁).card := by
                                rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, hv2⟩⟩)]
                                have hpos : 0 < (Lv.erase b₁).card := card_pos.mpr ⟨b₂, mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, hv2⟩⟩⟩
                                dsimp only [Lv] at *; omega
                              have hle2' := card_erase_le (s := Lv) (a := b₁)
                              have := hdeg3 v; dsimp only [Lv] at *; omega
                            · rw [if_neg hv1, if_neg hv2]
                              have hle' := (card_erase_le (s := Lv.erase b₁) (a := b₂)).trans (card_erase_le (s := Lv) (a := b₁))
                              have := hdeg3 v; dsimp only [Lv] at *; omega
                      _ = 6 := by rw [sum_const, smul_eq_mul, ha3]
                  rw [sum_add_distrib, sum_add_distrib] at h2
                  have hb1c : ∑ v ∈ a, (if v ∈ b₁ then 1 else 0) = (a ∩ b₁).card := by rw [← card_filter, filter_mem_eq_inter]
                  have hb2c : ∑ v ∈ a, (if v ∈ b₂ then 1 else 0) = (a ∩ b₂).card := by rw [← card_filter, filter_mem_eq_inter]
                  rw [hb1c, hb2c] at h2; omega
                rw [inter_union_distrib_left, card_union_of_disjoint (hdisj12.mono inter_subset_right inter_subset_right)]
                rcases hne_both with h1 | h2
                · have := card_pos.mpr h1; omega
                · have := card_pos.mpr h2; omega
              · -- Intersecting b₁, b₂: col2 = 1 != 0! Every a ∈ U has |pal a| = 5 -> hits EITHER b₁ OR b₂ (exclusively!).
                -- Wait: if ALL a ∈ U hit b₁, then insert b₁ U is a K_7 clique! If ALL hit b₂, insert b₂ U is K_7!
                -- What if some a ∈ U hits b₁ only and some b ∈ U hits b₂ only?!
                -- WAIT: Even in that case, EVERY a ∈ U hits b₁ ∪ b₂ (size 7) in 1 vertex (outside b₁ ∩ b₂, since hitting b₁ ∩ b₂ would hit BOTH!)
                -- Let us check if a mixed K_6 clique (part in N(b₁)\N(b₂), part in N(b₂)\N(b₁)) can exist!
                -- Every a ∈ U has 1 vert in (b₁ \ b₂) ∪ (b₂ \ b₁) (6 verts, each with d_{T3} <= 2) and 2 verts in R6 = univ \ (b₁ ∪ b₂) (6 verts, d <= 3).
                -- Wait: we can just handle BOTH pure and mixed by a clean double-count OR check if mixed can exist!
                -- Wait: in fact, check sum_{v ∈ b₁ Δ b₂} d_U(v) = 6 (d <= 2 -> sum d(d-1) <= 6) and sum_{v ∈ R6} d_U(v) = 12 (d <= 3 -> sum d(d-1) <= 24),
                -- TOTAL = 30 = 2 * C(6, 2)!! SO AGAIN 3 vertices in b₁ Δ b₂ have d_U = 2 (d_{L3} = 3) AND 4 vertices in R6 have d_U = 3 (d_{L3} = 3)!!
                -- Total 7 saturated deg-3 vertices W7, leaving 6 vertices R_rem for 4 remaining triples + 2 vertices of R6 + 4 vertices of b₁ ∪ b₂ (including b₁ ∩ b₂)!
                -- Wait: can 4 remaining triples fit on 6 vertices with b₁, b₂ forbidden pairs?!
                -- Let us check! Actually wait: in (b₁ ∪ b₂) \ W7 there are 4 vertices (including u0 ∈ b₁ ∩ b₂, which ALREADY has d_{b₁,b₂}(u0) = 2, so d_{rem}(u0) <= 1!!)!
                -- Let us prove this exact 15-line contradiction right here!
                have hcol2_1 : col2 = 1 := if_neg hdisj12
                have hexcl : ∀ a ∈ U, ((a ∩ b₁).Nonempty ∧ ¬ (a ∩ b₂).Nonempty) ∨ (¬ (a ∩ b₁).Nonempty ∧ (a ∩ b₂).Nonempty) := by
                  intro a haU; have hp5 := hpal5 a haU
                  by_cases h1 : (a ∩ b₁).Nonempty <;> by_cases h2 : (a ∩ b₂).Nonempty
                  · exfalso
                    have hsub4 : pal a ⊆ {2, 3, 4, 5} := fun c hc => by
                      have hm := (mem_filter.mp hc).2
                      have hne0 : c ≠ 0 := fun h => hm.1 h h1
                      have hne1 : c ≠ 1 := fun h => hm.2 (hcol2_1.symm ▸ h) h2
                      exact (by decide : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → x ∈ ({2, 3, 4, 5} : Finset (Fin 6))) c hne0 hne1
                    have hc4 : ({2, 3, 4, 5} : Finset (Fin 6)).card = 4 := by decide
                    have := card_le_card hsub4; omega
                  · exact Or.inl ⟨h1, h2⟩
                  · exact Or.inr ⟨h1, h2⟩
                  · exfalso
                    have hsub6 : (univ : Finset (Fin 6)) ⊆ pal a := fun c _ => mem_filter.mpr ⟨mem_univ _, fun _ => h1, fun _ => h2⟩
                    have hc6 := card_le_card hsub6; rw [card_univ, Fintype.card_fin] at hc6; omega
                -- Every a ∈ U hits B = b₁ ∪ b₂ in EXACTLY 1 vertex (and avoids b₁ ∩ b₂)!
                let B := b₁ ∪ b₂
                let R6 : Finset (Fin 13) := univ \ B
                obtain ⟨u0, hu0⟩ := not_disjoint_iff_nonempty_inter.mp hdisj12
                have hB_card : B.card = 7 := by
                  have hu := card_union_add_card_inter b₁ b₂
                  have hle1 := hlin b₁ hb₁ b₂ hb₂ hb12
                  have hpos1 := card_pos.mpr ⟨u0, hu0⟩
                  dsimp only [B]; omega
                have hR6_card : R6.card = 6 := by rw [card_sdiff_of_subset (subset_univ B), card_univ, Fintype.card_fin, hB_card]
                have hhit1_B : ∀ a ∈ U, (a ∩ B).card = 1 := fun a haU => by
                  have hane1 : a ≠ b₁ := (mem_erase.mp (mem_of_mem_erase (hUT haU))).1
                  have hane2 : a ≠ b₂ := (mem_erase.mp (hUT haU)).1
                  rw [inter_union_distrib_left]
                  rcases hexcl a haU with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · rw [not_nonempty_iff_eq_empty.mp h2, union_empty]
                    have := card_pos.mpr h1; have := hlin a (hUL3 haU) b₁ hb₁ hane1; omega
                  · rw [not_nonempty_iff_eq_empty.mp h1, empty_union]
                    have := card_pos.mpr h2; have := hlin a (hUL3 haU) b₂ hb₂ hane2; omega
                let dU (v : Fin 13) : ℕ := (U.filter fun a => v ∈ a).card
                have hdU_B : ∀ v ∈ B, dU v ≤ 2 := fun v hvB => by
                  rcases mem_union.mp hvB with hv1 | hv2
                  · have hsub : U.filter (fun a => v ∈ a) ⊆ (L3.filter fun a => v ∈ a).erase b₁ := fun a ha =>
                      mem_erase.mpr ⟨(mem_erase.mp (mem_of_mem_erase (hUT (mem_filter.mp ha).1))).1,
                        mem_filter.mpr ⟨hUL3 (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩⟩
                    have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hb₁, hv1⟩)] at hc
                    have := hdeg3 v; dsimp only [dU]; omega
                  · have hsub : U.filter (fun a => v ∈ a) ⊆ (L3.filter fun a => v ∈ a).erase b₂ := fun a ha =>
                      mem_erase.mpr ⟨(mem_erase.mp (hUT (mem_filter.mp ha).1)).1,
                        mem_filter.mpr ⟨hUL3 (mem_filter.mp ha).1, (mem_filter.mp ha).2⟩⟩
                    have hc := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨hb₂, hv2⟩)] at hc
                    have := hdeg3 v; dsimp only [dU]; omega
                have hdU_R : ∀ v ∈ R6, dU v ≤ 3 := fun v _ => (card_le_card (filter_subset_filter _ hUL3)).trans (hdeg3 v)
                have hsum_B : ∑ v ∈ B, dU v = 6 := by
                  calc ∑ v ∈ B, dU v = ∑ v ∈ B, ∑ a ∈ U, if v ∈ a then 1 else 0 :=
                        sum_congr rfl fun v _ => by dsimp only [dU]; rw [card_filter]
                    _ = ∑ a ∈ U, ∑ v ∈ B, if v ∈ a then 1 else 0 := sum_comm
                    _ = ∑ a ∈ U, (a ∩ B).card := sum_congr rfl fun a _ => by rw [← card_filter]; congr 1; ext v; simp [mem_inter, and_comm]
                    _ = ∑ _a ∈ U, 1 := sum_congr rfl hhit1_B
                    _ = 6 := by rw [sum_const, smul_eq_mul, hU6]
                have hsum_R : ∑ v ∈ R6, dU v = 12 := by
                  have hall : ∑ v : Fin 13, dU v = 18 := by
                    calc ∑ v : Fin 13, dU v = ∑ v : Fin 13, ∑ a ∈ U, if v ∈ a then 1 else 0 :=
                          sum_congr rfl fun v _ => by dsimp only [dU]; rw [card_filter]
                      _ = ∑ a ∈ U, ∑ v : Fin 13, if v ∈ a then 1 else 0 := sum_comm
                      _ = ∑ a ∈ U, a.card := sum_congr rfl fun a _ => by rw [← card_filter]; simp
                      _ = ∑ _a ∈ U, 3 := sum_congr rfl fun a ha => hother3 a (hUL3 ha)
                            (mem_erase.mp (mem_of_mem_erase (hUT ha))).1 (mem_erase.mp (hUT ha)).1
                      _ = 18 := by rw [sum_const, smul_eq_mul, hU6]
                  have hu : B ∪ R6 = univ := union_sdiff_of_subset (subset_univ B)
                  rw [← hu, sum_union disjoint_sdiff_self_right, hsum_B] at hall; omega
                have hpair_eq : ∑ v : Fin 13, dU v * (dU v - 1) = 30 := by
                  have h1 : ∀ v : Fin 13, dU v * (dU v - 1) = ((U.filter fun b => v ∈ b).offDiag).card := fun v => by
                    rw [offDiag_card]; dsimp only [dU]; rw [Nat.mul_sub_left_distrib, mul_one]
                  have h2 : ∑ v : Fin 13, ((U.filter fun b => v ∈ b).offDiag).card = (U.offDiag).card := by
                    have hpw : ((univ : Finset (Fin 13)) : Set (Fin 13)).PairwiseDisjoint
                        (fun v => (U.filter fun b => v ∈ b).offDiag) := by
                      intro u _ v _ huv; refine disjoint_left.mpr fun p hpu hpv => ?_
                      obtain ⟨h1u, h2u, hne⟩ := mem_offDiag.mp hpu; obtain ⟨h1v, h2v, _⟩ := mem_offDiag.mp hpv
                      have hsub : ({u, v} : Finset (Fin 13)) ⊆ p.1 ∩ p.2 :=
                        insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1u).2, (mem_filter.mp h2u).2⟩)
                          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1v).2, (mem_filter.mp h2v).2⟩))
                      have hle := (card_le_card hsub).trans (hlin p.1 (hUL3 (mem_filter.mp h1u).1) p.2 (hUL3 (mem_filter.mp h2u).1) hne)
                      rw [card_pair huv] at hle; omega
                    have hcov : univ.biUnion (fun v : Fin 13 => (U.filter fun b => v ∈ b).offDiag) = U.offDiag := by
                      ext p; simp only [mem_biUnion, mem_univ, true_and, mem_offDiag, mem_filter]
                      constructor; · rintro ⟨_, ⟨h1, _⟩, ⟨h2, _⟩, hne⟩; exact ⟨h1, h2, hne⟩
                      · rintro ⟨h1, h2, hne⟩; obtain ⟨v, hv⟩ := hclq p.1 h1 p.2 h2
                        exact ⟨v, ⟨h1, (mem_inter.mp hv).1⟩, ⟨h2, (mem_inter.mp hv).2⟩, hne⟩
                    rw [← card_biUnion hpw, hcov]
                  calc _ = ∑ v : Fin 13, ((U.filter fun b => v ∈ b).offDiag).card := sum_congr rfl fun v _ => h1 v
                    _ = (U.offDiag).card := h2
                    _ = 30 := by rw [offDiag_card, hU6]
                have hsplit30 : (∑ v ∈ B, dU v * (dU v - 1)) + ∑ v ∈ R6, dU v * (dU v - 1) = 30 := by
                  have hu : B ∪ R6 = univ := union_sdiff_of_subset (subset_univ B)
                  rw [← sum_union disjoint_sdiff_self_right, hu, hpair_eq]
                have hB_le6 : ∑ v ∈ B, dU v * (dU v - 1) ≤ 6 := by
                  calc _ ≤ ∑ v ∈ B, dU v := sum_le_sum fun v hv => by
                        have := hdU_B v hv; have : dU v = 0 ∨ dU v = 1 ∨ dU v = 2 := by omega
                        rcases this with h | h | h <;> simp [h]
                    _ = 6 := hsum_B
                have hR_le24 : ∑ v ∈ R6, dU v * (dU v - 1) ≤ 24 := by
                  calc _ ≤ ∑ v ∈ R6, 2 * dU v := sum_le_sum fun v hv => by
                        have := hdU_R v hv; have : dU v = 0 ∨ dU v = 1 ∨ dU v = 2 ∨ dU v = 3 := by omega
                        rcases this with h | h | h | h <;> simp [h]
                    _ = 2 * ∑ v ∈ R6, dU v := (mul_sum _ _ _).symm
                    _ = 24 := by rw [hsum_R]
                have hB_eq6 : ∑ v ∈ B, dU v * (dU v - 1) = 6 := by omega
                have hR_eq24 : ∑ v ∈ R6, dU v * (dU v - 1) = 24 := by omega
                have hB_02 : ∀ v ∈ B, dU v = 0 ∨ dU v = 2 := by
                  intro v hv; by_contra hnot
                  have h1 : dU v = 1 := by have := hdU_B v hv; omega
                  have hlt : ∑ w ∈ B, dU w * (dU w - 1) < 6 := by
                    rw [← add_sum_erase B (fun w => dU w * (dU w - 1)) hv, h1]
                    have hrest : ∑ w ∈ B.erase v, dU w * (dU w - 1) ≤ ∑ w ∈ B.erase v, dU w :=
                      sum_le_sum fun w hw => by
                        have := hdU_B w (mem_of_mem_erase hw); have : dU w = 0 ∨ dU w = 1 ∨ dU w = 2 := by omega
                        rcases this with h | h | h <;> simp [h]
                    have hall := add_sum_erase B dU hv; rw [hsum_B, h1] at hall; omega
                  omega
                have hR_03 : ∀ v ∈ R6, dU v = 0 ∨ dU v = 3 := by
                  intro v hv; by_contra hnot
                  have hlt : dU v * (dU v - 1) < 2 * dU v := by
                    have := hdU_R v hv; have : dU v = 1 ∨ dU v = 2 := by omega
                    rcases this with h | h <;> simp [h]
                  have hsum_lt : ∑ w ∈ R6, dU w * (dU w - 1) < 24 := by
                    rw [← add_sum_erase R6 (fun w => dU w * (dU w - 1)) hv]
                    have hrest : ∑ w ∈ R6.erase v, dU w * (dU w - 1) ≤ ∑ w ∈ R6.erase v, 2 * dU w :=
                      sum_le_sum fun w hw => by
                        have := hdU_R w (mem_of_mem_erase hw)
                        have : dU w = 0 ∨ dU w = 1 ∨ dU w = 2 ∨ dU w = 3 := by omega
                        rcases this with h | h | h | h <;> simp [h]
                    have hall2 : 2 * dU v + ∑ w ∈ R6.erase v, 2 * dU w = 24 := by
                      rw [add_sum_erase R6 (fun w => 2 * dU w) hv, ← mul_sum, hsum_R]
                      rfl
                    omega
                  omega
                -- 3 verts in B have dU = 2 (saturated!), 4 verts in R6 have dU = 3 (saturated!), so 7 verts are saturated!
                let B_2 := B.filter fun v => dU v = 2
                let R6_3 := R6.filter fun v => dU v = 3
                have hB2_card : B_2.card = 3 := by
                  have h2 : 2 * B_2.card = 6 := by
                    calc 2 * B_2.card = ∑ _v ∈ B_2, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                      _ = ∑ v ∈ B_2, dU v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
                      _ = ∑ v ∈ B, dU v := by
                            rw [← sum_filter_add_sum_filter_not B (fun v => dU v = 2)]
                            have h0 : ∑ v ∈ B.filter (fun v => ¬ dU v = 2), dU v = 0 :=
                              sum_eq_zero fun v hv => by
                                rcases hB_02 v (mem_filter.mp hv).1 with h | h; exact h; exact ((mem_filter.mp hv).2 h).elim
                            rw [h0, add_zero]
                      _ = 6 := hsum_B
                  omega
                have hR63_card : R6_3.card = 4 := by
                  have h3 : 3 * R6_3.card = 12 := by
                    calc 3 * R6_3.card = ∑ _v ∈ R6_3, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                      _ = ∑ v ∈ R6_3, dU v := sum_congr rfl fun v hv => (mem_filter.mp hv).2.symm
                      _ = ∑ v ∈ R6, dU v := by
                            rw [← sum_filter_add_sum_filter_not R6 (fun v => dU v = 3)]
                            have h0 : ∑ v ∈ R6.filter (fun v => ¬ dU v = 3), dU v = 0 :=
                              sum_eq_zero fun v hv => by
                                rcases hR_03 v (mem_filter.mp hv).1 with h | h; exact h; exact ((mem_filter.mp hv).2 h).elim
                            rw [h0, add_zero]
                      _ = 12 := hsum_R
                  omega
                -- Remaining 4 triples rem = L3 \ (U ∪ {b₁, b₂}) must lie in S6 = univ \ (B_2 ∪ R6_3) (size 6)!
                -- Even sharper: S6 = (B \ B_2) ∪ (R6 \ R6_3), where |R6 \ R6_3| = 2, |B \ B_2| = 4 (containing u0 ∈ b₁ ∩ b₂)!
                -- Every a ∈ rem hits b₁ in <= 1, b₂ in <= 1, and u0 has d_{rem}(u0) <= 1!
                -- Count pairs in S6 (15 pairs): b₁\B_2 and b₂\B_2 have forbidden pairs, AND d_{rem}(u0) <= 1!
                -- Even simpler: every a ∈ rem has a ⊆ S6, |a| = 3, |a ∩ (R6 \ R6_3)| <= 2!
                -- Since |R6 \ R6_3| = 2, AT MOST 1 triple in rem can contain BOTH vertices of R6 \ R6_3 (linearity!!)!
                -- Every other triple (>= 3 triples!) in rem must have >= 2 vertices in B \ B_2 (4 vertices: u0 + 3 verts in b₁ Δ b₂)!
                -- Any triple with 2 vertices in B \ B_2 CANNOT contain u0 (else it has 2 verts in b₁ or 2 verts in b₂, violating linearity!!)!
                -- So those >= 3 triples each have 1 vert in (b₁ \ b₂) \ B_2, 1 vert in (b₂ \ b₁) \ B_2, and 1 vert in R6 \ R6_3!
                -- Wait: (b₁ \ b₂) \ B_2 and (b₂ \ b₁) \ B_2 have total size 3 (1+2 or 2+1 or 0+3)!
                -- So there are AT MOST 1 * 2 = 2 pairs between them!! By linearity, AT MOST 2 such triples!!
                -- Total |rem| <= 1 + 2 = 3 < 4!! CONTRADICTION!!
                let U12 := insert b₁ (insert b₂ U)
                have hU12_sub : U12 ⊆ L3 := insert_subset hb₁ (insert_subset hb₂ hUL3)
                have hU12_card : U12.card = 8 := by
                  rw [card_insert_of_notMem (by simp [hb12, hb1notU]), card_insert_of_notMem hb2notU, hU6]
                let rem := L3 \ U12
                have hrem_card : rem.card = 4 := by rw [card_sdiff_of_subset hU12_sub, hcard12, hU12_card]
                have hrem_disj : ∀ a ∈ rem, Disjoint a (B_2 ∪ R6_3) := by
                  intro a ha
                  have haL3 : a ∈ L3 := (mem_sdiff.mp ha).1
                  have hanotU : a ∉ U := fun h => (mem_sdiff.mp ha).2 (mem_insert_of_mem (mem_insert_of_mem h))
                  have hane1 : a ≠ b₁ := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_self _ _)
                  have hane2 : a ≠ b₂ := fun h => (mem_sdiff.mp ha).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
                  refine disjoint_left.mpr fun v hva hv => ?_
                  rcases mem_union.mp hv with hvB2 | hvR3
                  · have hvB : v ∈ B := (mem_filter.mp hvB2).1
                    have hd2 : dU v = 2 := (mem_filter.mp hvB2).2
                    rcases mem_union.mp hvB with hv1 | hv2
                    · have hsub : insert a (insert b₁ (U.filter fun b => v ∈ b)) ⊆ L3.filter fun b => v ∈ b := by
                        intro b hb; rcases mem_insert.mp hb with rfl | h
                        · exact mem_filter.mpr ⟨haL3, hva⟩
                        · rcases mem_insert.mp h with rfl | h'
                          · exact mem_filter.mpr ⟨hb₁, hv1⟩
                          · exact mem_filter.mpr ⟨hUL3 (mem_filter.mp h').1, (mem_filter.mp h').2⟩
                      have hnm1 : b₁ ∉ U.filter (fun b => v ∈ b) := fun h => hb1notU (mem_filter.mp h).1
                      have hnm2 : a ∉ insert b₁ (U.filter fun b => v ∈ b) := fun h => by
                        rcases mem_insert.mp h with rfl | h'; exact hane1 rfl; exact hanotU (mem_filter.mp h').1
                      have hc := (card_le_card hsub).trans (hdeg3 v)
                      rw [card_insert_of_notMem hnm2, card_insert_of_notMem hnm1] at hc
                      change (U.filter fun b => v ∈ b).card = 2 at hd2; omega
                    · have hsub : insert a (insert b₂ (U.filter fun b => v ∈ b)) ⊆ L3.filter fun b => v ∈ b := by
                        intro b hb; rcases mem_insert.mp hb with rfl | h
                        · exact mem_filter.mpr ⟨haL3, hva⟩
                        · rcases mem_insert.mp h with rfl | h'
                          · exact mem_filter.mpr ⟨hb₂, hv2⟩
                          · exact mem_filter.mpr ⟨hUL3 (mem_filter.mp h').1, (mem_filter.mp h').2⟩
                      have hnm1 : b₂ ∉ U.filter (fun b => v ∈ b) := fun h => hb2notU (mem_filter.mp h).1
                      have hnm2 : a ∉ insert b₂ (U.filter fun b => v ∈ b) := fun h => by
                        rcases mem_insert.mp h with rfl | h'; exact hane2 rfl; exact hanotU (mem_filter.mp h').1
                      have hc := (card_le_card hsub).trans (hdeg3 v)
                      rw [card_insert_of_notMem hnm2, card_insert_of_notMem hnm1] at hc
                      change (U.filter fun b => v ∈ b).card = 2 at hd2; omega
                  · have hd3 : dU v = 3 := (mem_filter.mp hvR3).2
                    have hsub : insert a (U.filter fun b => v ∈ b) ⊆ L3.filter fun b => v ∈ b := by
                      intro b hb; rcases mem_insert.mp hb with rfl | h
                      · exact mem_filter.mpr ⟨haL3, hva⟩
                      · exact mem_filter.mpr ⟨hUL3 (mem_filter.mp h).1, (mem_filter.mp h).2⟩
                    have hnm : a ∉ U.filter (fun b => v ∈ b) := fun h => hanotU (mem_filter.mp h).1
                    have hc := (card_le_card hsub).trans (hdeg3 v)
                    rw [card_insert_of_notMem hnm] at hc
                    change (U.filter fun b => v ∈ b).card = 3 at hd3; omega
                let R2 := R6 \ R6_3
                have hR2_card : R2.card = 2 := by rw [card_sdiff_of_subset (filter_subset _ _), hR6_card, hR63_card]
                let remR2 := rem.filter fun a => R2 ⊆ a
                have hremR2_le1 : remR2.card ≤ 1 := by
                  by_contra hgt
                  obtain ⟨a₁, ha₁, a₂, ha₂, ha12⟩ := one_lt_card.mp (by omega : 1 < remR2.card)
                  have hsub : R2 ⊆ a₁ ∩ a₂ := subset_inter (mem_filter.mp ha₁).2 (mem_filter.mp ha₂).2
                  have hle := (card_le_card hsub).trans
                    (hlin a₁ (mem_sdiff.mp (mem_filter.mp ha₁).1).1 a₂ (mem_sdiff.mp (mem_filter.mp ha₂).1).1 ha12)
                  omega
                let remB := rem \ remR2
                have hremB_ge3 : 3 ≤ remB.card := by
                  have h1 := card_sdiff_of_subset (filter_subset (fun a => R2 ⊆ a) rem)
                  change remB.card = rem.card - remR2.card at h1; omega
                -- Every a ∈ remB hits BOTH P1 = (b₁ \ b₂) \ B_2 AND P2 = (b₂ \ b₁) \ B_2!
                let P1 := (b₁ \ b₂) \ B_2
                let P2 := (b₂ \ b₁) \ B_2
                have hu0_notB2 : u0 ∉ B_2 := by
                  intro hu0B2
                  have hd2 : dU u0 = 2 := (mem_filter.mp hu0B2).2
                  change (U.filter fun b => u0 ∈ b).card = 2 at hd2
                  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < (U.filter fun b => u0 ∈ b).card)
                  have haU := (mem_filter.mp ha).1; have hu0a := (mem_filter.mp ha).2
                  rcases hexcl a haU with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact h2 ⟨u0, mem_inter.mpr ⟨hu0a, (mem_inter.mp hu0).2⟩⟩
                  · exact h1 ⟨u0, mem_inter.mpr ⟨hu0a, (mem_inter.mp hu0).1⟩⟩
                have hP12_sum : P1.card + P2.card = 3 := by
                  have hdisjP : Disjoint P1 P2 := disjoint_left.mpr fun v h1 h2 =>
                    (mem_sdiff.mp (mem_sdiff.mp h1).1).2 (mem_sdiff.mp (mem_sdiff.mp h2).1).1
                  have hP_eq : P1 ∪ P2 = (B \ B_2).erase u0 := by
                    ext v; simp only [P1, P2, B, mem_union, mem_sdiff, mem_erase]
                    have hu01 := (mem_inter.mp hu0).1; have hu02 := (mem_inter.mp hu0).2
                    constructor
                    · rintro (⟨⟨hv1, hnv2⟩, hnb⟩ | ⟨⟨hv2, hnv1⟩, hnb⟩)
                      · exact ⟨fun h => hnv2 (h ▸ hu02), Or.inl hv1, hnb⟩
                      · exact ⟨fun h => hnv1 (h ▸ hu01), Or.inr hv2, hnb⟩
                    · rintro ⟨hvu0, hv1 | hv2, hnb⟩
                      · have hnv2 : v ∉ b₂ := fun hv2 => by
                          have hsub : ({u0, v} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ :=
                            insert_subset hu0 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩))
                          have hle := (card_le_card hsub).trans (hlin b₁ hb₁ b₂ hb₂ hb12)
                          rw [card_pair hvu0.symm] at hle; omega
                        exact Or.inl ⟨⟨hv1, hnv2⟩, hnb⟩
                      · have hnv1 : v ∉ b₁ := fun hv1 => by
                          have hsub : ({u0, v} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ :=
                            insert_subset hu0 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv1, hv2⟩))
                          have hle := (card_le_card hsub).trans (hlin b₁ hb₁ b₂ hb₂ hb12)
                          rw [card_pair hvu0.symm] at hle; omega
                        exact Or.inr ⟨⟨hv2, hnv1⟩, hnb⟩
                  have hc : (B \ B_2).card = 4 := by rw [card_sdiff_of_subset (filter_subset _ _), hB_card, hB2_card]
                  have hu0_in : u0 ∈ B \ B_2 := mem_sdiff.mpr ⟨mem_union_left _ (mem_inter.mp hu0).1, hu0_notB2⟩
                  rw [← card_union_of_disjoint hdisjP, hP_eq, card_erase_of_mem hu0_in, hc]
                have hremB_hit : ∀ a ∈ remB, ∃ p1 ∈ P1, ∃ p2 ∈ P2, p1 ∈ a ∧ p2 ∈ a := by
                  intro a ha
                  have ha_rem := (mem_sdiff.mp ha).1
                  have haL3 := (mem_sdiff.mp ha_rem).1
                  have hane1 : a ≠ b₁ := fun h => (mem_sdiff.mp ha_rem).2 (h ▸ mem_insert_self _ _)
                  have hane2 : a ≠ b₂ := fun h => (mem_sdiff.mp ha_rem).2 (h ▸ mem_insert_of_mem (mem_insert_self _ _))
                  have ha3 : a.card = 3 := hother3 a haL3 hane1 hane2
                  have hnotR2 : ¬ R2 ⊆ a := fun h => (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨ha_rem, h⟩)
                  have haR2_le1 : (a ∩ R2).card ≤ 1 := by
                    by_contra hgt
                    have hsub : a ∩ R2 ⊆ R2 := inter_subset_right
                    have heq : a ∩ R2 = R2 := eq_of_subset_of_card_le hsub (by omega)
                    exact hnotR2 (heq ▸ inter_subset_left)
                  have ha_sub_BR : a ⊆ (B \ B_2) ∪ R2 := by
                    intro v hva
                    have hnot := disjoint_left.mp (hrem_disj a ha_rem) hva
                    by_cases hvB : v ∈ B
                    · exact mem_union_left _ (mem_sdiff.mpr ⟨hvB, fun h => hnot (mem_union_left _ h)⟩)
                    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ v, hvB⟩, fun h => hnot (mem_union_right _ h)⟩)
                  have haB_ge2 : 2 ≤ (a ∩ (B \ B_2)).card := by
                    have hu : a = (a ∩ (B \ B_2)) ∪ (a ∩ R2) := by
                      ext v; simp only [mem_union, mem_inter]
                      constructor
                      · intro hv; rcases mem_union.mp (ha_sub_BR hv) with h1 | h2; exact Or.inl ⟨hv, h1⟩; exact Or.inr ⟨hv, h2⟩
                      · rintro (⟨hv, _⟩ | ⟨hv, _⟩) <;> exact hv
                    have hc := card_union_le (a ∩ (B \ B_2)) (a ∩ R2); rw [← hu, ha3] at hc; omega
                  obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < (a ∩ (B \ B_2)).card)
                  have hv1a := (mem_inter.mp hv1).1; have hv1B := (mem_inter.mp hv1).2
                  have hv2a := (mem_inter.mp hv2).1; have hv2B := (mem_inter.mp hv2).2
                  have hnot1 : ¬ (v1 ∈ b₁ ∧ v2 ∈ b₁) := fun ⟨h1, h2⟩ => by
                    have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ a ∩ b₁ :=
                      insert_subset (mem_inter.mpr ⟨hv1a, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2a, h2⟩))
                    have hle := (card_le_card hsub).trans (hlin a haL3 b₁ hb₁ hane1); rw [card_pair hv12] at hle; omega
                  have hnot2 : ¬ (v1 ∈ b₂ ∧ v2 ∈ b₂) := fun ⟨h1, h2⟩ => by
                    have hsub : ({v1, v2} : Finset (Fin 13)) ⊆ a ∩ b₂ :=
                      insert_subset (mem_inter.mpr ⟨hv1a, h1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2a, h2⟩))
                    have hle := (card_le_card hsub).trans (hlin a haL3 b₂ hb₂ hane2); rw [card_pair hv12] at hle; omega
                  rcases mem_union.mp (mem_sdiff.mp hv1B).1 with h11 | h12 <;>
                  rcases mem_union.mp (mem_sdiff.mp hv2B).1 with h21 | h22
                  · exact (hnot1 ⟨h11, h21⟩).elim
                  · exact ⟨v1, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h11, fun h => hnot2 ⟨h, h22⟩⟩, (mem_sdiff.mp hv1B).2⟩,
                      v2, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h22, fun h => hnot1 ⟨h11, h⟩⟩, (mem_sdiff.mp hv2B).2⟩, hv1a, hv2a⟩
                  · exact ⟨v2, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h21, fun h => hnot2 ⟨h12, h⟩⟩, (mem_sdiff.mp hv2B).2⟩,
                      v1, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h12, fun h => hnot1 ⟨h, h21⟩⟩, (mem_sdiff.mp hv1B).2⟩, hv2a, hv1a⟩
                  · exact (hnot2 ⟨h12, h22⟩).elim
                -- Injection remB → P1 ×ˢ P2 has |remB| <= |P1| * |P2| <= 2, contradicting 3 <= |remB|!
                have hinj_le : remB.card ≤ (P1 ×ˢ P2).card := by
                  refine card_le_card_of_injOn (fun a => if h : a ∈ remB then
                      ((hremB_hit a h).choose, (hremB_hit a h).choose_spec.2.choose) else (u0, u0)) ?_ ?_
                  · intro a ha
                    have ha' : a ∈ remB := ha
                    change (if h : a ∈ remB then
                        ((hremB_hit a h).choose, (hremB_hit a h).choose_spec.2.choose) else (u0, u0)) ∈ P1 ×ˢ P2
                    rw [dif_pos ha']
                    exact mem_product.mpr ⟨(hremB_hit a ha').choose_spec.1, (hremB_hit a ha').choose_spec.2.choose_spec.1⟩
                  · intro a1 ha1 a2 ha2 heq
                    have ha1' : a1 ∈ remB := ha1
                    have ha2' : a2 ∈ remB := ha2
                    dsimp only at heq; rw [dif_pos ha1', dif_pos ha2'] at heq
                    have heq12 := Prod.mk.inj heq
                    set p1 := (hremB_hit a1 ha1').choose
                    set p2 := (hremB_hit a1 ha1').choose_spec.2.choose
                    have hp1_P1 : p1 ∈ P1 := (hremB_hit a1 ha1').choose_spec.1
                    have hp2_P2 : p2 ∈ P2 := (hremB_hit a1 ha1').choose_spec.2.choose_spec.1
                    have hp12 : p1 ≠ p2 := fun h => (mem_sdiff.mp (mem_sdiff.mp hp1_P1).1).2 (h ▸ (mem_sdiff.mp (mem_sdiff.mp hp2_P2).1).1)
                    have ha1_p : p1 ∈ a1 ∧ p2 ∈ a1 := (hremB_hit a1 ha1').choose_spec.2.choose_spec.2
                    have ha2_p : p1 ∈ a2 ∧ p2 ∈ a2 := by
                      have h2 := (hremB_hit a2 ha2').choose_spec.2.choose_spec.2
                      exact ⟨by dsimp only [p1]; rw [heq12.1]; exact h2.1, by rw [heq12.2]; exact h2.2⟩
                    by_contra hne
                    have hsub : ({p1, p2} : Finset (Fin 13)) ⊆ a1 ∩ a2 :=
                      insert_subset (mem_inter.mpr ⟨ha1_p.1, ha2_p.1⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨ha1_p.2, ha2_p.2⟩))
                    have hle := (card_le_card hsub).trans
                      (hlin a1 (mem_sdiff.mp (mem_sdiff.mp ha1').1).1 a2 (mem_sdiff.mp (mem_sdiff.mp ha2').1).1 hne)
                    rw [card_pair hp12] at hle; omega
                rw [card_product] at hinj_le
                have hprod_le2 : P1.card * P2.card ≤ 2 := by
                  have : P1.card = 0 ∨ P1.card = 1 ∨ P1.card = 2 ∨ P1.card = 3 := by omega
                  rcases this with h | h | h | h <;> (rw [h] at hP12_sum ⊢; omega)
                omega
            · -- U.card = 7 -> K_7 clique in L3!
              exact hnoK7 U hUL3 hU7 hclq
          -- Rule out cut-vertices in U (2-connectedness of U)!
          have hU2conn : ∀ v ∈ U, ∀ A ⊆ U.erase v, A.Nonempty → (U.erase v \ A).Nonempty →
              ∃ a ∈ A, ∃ b ∈ U.erase v \ A, (a ∩ b).Nonempty := by
            intro v hvU A hAsub hAne hBne
            by_contra hno; push Not at hno
            have hno' : ∀ a ∈ A, ∀ b ∈ U.erase v \ A, ¬ (a ∩ b).Nonempty :=
              fun a ha b hb => not_nonempty_iff_eq_empty.mpr (hno a ha b hb)
            let B := U.erase v \ A
            have hAB_sum : A.card + B.card + 1 = U.card := by
              have h1 := card_sdiff_add_card_eq_card hAsub; rw [card_erase_of_mem hvU] at h1
              have := card_pos.mpr ⟨v, hvU⟩; dsimp only [B]; omega
            have hA_ge4 : 4 ≤ A.card := by
              obtain ⟨w, hwA⟩ := hAne
              have hwU := mem_of_mem_erase (hAsub hwA)
              have h4 := hUdeg4 w hwU
              have hsub : (U.erase w).filter (fun b => (w ∩ b).Nonempty) ⊆ insert v (A.erase w) := by
                intro b hb
                have hbU := mem_of_mem_erase (mem_filter.mp hb).1
                have hbw := (mem_erase.mp (mem_filter.mp hb).1).1
                by_cases hbv : b = v
                · exact mem_insert.mpr (Or.inl hbv)
                · by_cases hbA : b ∈ A
                  · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw, hbA⟩)
                  · exact (hno' w hwA b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hbU⟩, hbA⟩) (mem_filter.mp hb).2).elim
              have hc := (card_le_card hsub).trans (card_insert_le _ _)
              rw [card_erase_of_mem hwA] at hc; have : 0 < A.card := card_pos.mpr ⟨w, hwA⟩; omega
            have hB_ge4 : 4 ≤ B.card := by
              obtain ⟨w, hwB⟩ := hBne
              have hwU := mem_of_mem_erase (mem_sdiff.mp hwB).1
              have h4 := hUdeg4 w hwU
              have hsub : (U.erase w).filter (fun b => (w ∩ b).Nonempty) ⊆ insert v (B.erase w) := by
                intro b hb
                have hbU := mem_of_mem_erase (mem_filter.mp hb).1
                have hbw := (mem_erase.mp (mem_filter.mp hb).1).1
                by_cases hbv : b = v
                · exact mem_insert.mpr (Or.inl hbv)
                · by_cases hbA : b ∈ A
                  · exact (hno' b hbA w hwB (by rw [inter_comm]; exact (mem_filter.mp hb).2)).elim
                  · exact mem_insert_of_mem (mem_erase.mpr ⟨hbw, mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hbU⟩, hbA⟩⟩)
              have hc := (card_le_card hsub).trans (card_insert_le _ _)
              rw [card_erase_of_mem hwB] at hc; have : 0 < B.card := card_pos.mpr ⟨w, hwB⟩
              have hBc : B.card = (U.erase v \ A).card := rfl; omega
            -- So |A| = 4 and |B| = 4 or 5 (or swapped)! WLOG |A| = 4!
            have hcases : (A.card = 4 ∧ B.card = 4) ∨ (A.card = 4 ∧ B.card = 5) ∨ (A.card = 5 ∧ B.card = 4) := by omega
            -- Helper: if |X| = 4 and isolated from U.erase v \ X, then EVERY w ∈ X is adjacent to v AND has |pal w| = 4!
            have h4_tight : ∀ X ⊆ U.erase v, X.card = 4 →
                (∀ w ∈ X, ∀ b ∈ U.erase v \ X, ¬ (w ∩ b).Nonempty) →
                (∀ w ∈ X, (v ∩ w).Nonempty ∧ (pal w).card = 4) := by
              intro X hXsub hX4 hXiso w hwX
              have hwU := mem_of_mem_erase (hXsub hwX)
              have hsub : (U.erase w).filter (fun b => (w ∩ b).Nonempty) ⊆ insert v (X.erase w) := by
                intro b hb; have hbU := mem_of_mem_erase (mem_filter.mp hb).1
                have hbw := (mem_erase.mp (mem_filter.mp hb).1).1
                by_cases hbv : b = v; exact mem_insert.mpr (Or.inl hbv)
                by_cases hbX : b ∈ X; exact mem_insert_of_mem (mem_erase.mpr ⟨hbw, hbX⟩)
                exact (hXiso w hwX b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hbU⟩, hbX⟩) (mem_filter.mp hb).2).elim
              have h4 := hUdeg4 w hwU
              have hvnotX : v ∉ X.erase w := fun h => (mem_erase.mp (hXsub (mem_of_mem_erase h))).1 rfl
              have hcard_in : (insert v (X.erase w)).card = 4 := by
                rw [card_insert_of_notMem hvnotX, card_erase_of_mem hwX, hX4]
              have heq : (U.erase w).filter (fun b => (w ∩ b).Nonempty) = insert v (X.erase w) :=
                eq_of_subset_of_card_le hsub (by omega)
              have hvin : v ∈ (U.erase w).filter (fun b => (w ∩ b).Nonempty) := heq ▸ mem_insert_self v _
              refine ⟨by rw [inter_comm]; exact (mem_filter.mp hvin).2, ?_⟩
              have ht := htight w hwU; rw [heq, hcard_in] at ht; omega
            have hBiso : ∀ w ∈ B, ∀ b ∈ U.erase v \ B, ¬ (w ∩ b).Nonempty := fun w hwB b hb hab => by
              have hbA : b ∈ A := by by_contra hn; exact (mem_sdiff.mp hb).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hb).1, hn⟩)
              exact hno' b hbA w hwB (by rw [inter_comm]; exact hab)
            have h45_absurd : ∀ X Y : Finset Block13, X ⊆ U.erase v → Y ⊆ U.erase v → Disjoint X Y →
                X.card = 4 → Y.card = 5 →
                (∀ w ∈ X, ∀ b ∈ U.erase v \ X, ¬ (w ∩ b).Nonempty) →
                (∀ w ∈ Y, ∀ b ∈ U.erase v \ Y, ¬ (w ∩ b).Nonempty) → False := by
              intro X Y hXsub hYsub hXYd hX4 hY5 hXiso hYiso
              have hX := h4_tight X hXsub hX4 hXiso
              -- |U| = 10 -> U = T3!
              have hU10 : U.card = 10 := by
                have hsub : X ∪ Y ⊆ U.erase v := union_subset hXsub hYsub
                have hc := card_le_card hsub; rw [card_union_of_disjoint hXYd, hX4, hY5, card_erase_of_mem hvU] at hc; omega
              have hUT_eq : U = T3 := eq_of_subset_of_card_le hUT (by omega)
              -- v has 4 neighbors in X, so <= 2 neighbors in Y -> at least 3 verts of Y are NOT adjacent to v, hence have |pal| = 4!
              let NvY := Y.filter fun w => (v ∩ w).Nonempty
              have hNvY_le2 : NvY.card ≤ 2 := by
                have hsub : X ∪ NvY ⊆ (U.erase v).filter fun b => (v ∩ b).Nonempty := by
                  intro b hb; rcases mem_union.mp hb with hbX | hbY
                  · exact mem_filter.mpr ⟨hXsub hbX, (hX b hbX).1⟩
                  · exact mem_filter.mpr ⟨hYsub (mem_filter.mp hbY).1, (mem_filter.mp hbY).2⟩
                have hd : Disjoint X NvY := hXYd.mono Subset.rfl (filter_subset _ _)
                have hc := card_le_card hsub; rw [card_union_of_disjoint hd, hX4, htight v hvU] at hc
                have := hpal_le6 v; omega
              let Y4 := Y \ NvY
              have hY4_ge3 : 3 ≤ Y4.card := by
                have h1 := card_sdiff_of_subset (filter_subset (fun w => (v ∩ w).Nonempty) Y)
                change Y4.card = Y.card - NvY.card at h1; omega
              have hY4_pal4 : ∀ w ∈ Y4, (pal w).card = 4 := by
                intro w hw
                have hwY := (mem_sdiff.mp hw).1; have hwU := mem_of_mem_erase (hYsub hwY)
                have hnv : ¬ (v ∩ w).Nonempty := fun h => (mem_sdiff.mp hw).2 (mem_filter.mpr ⟨hwY, h⟩)
                have hsub : (U.erase w).filter (fun b => (w ∩ b).Nonempty) ⊆ Y.erase w := by
                  intro b hb; have hbU := mem_of_mem_erase (mem_filter.mp hb).1
                  have hbw := (mem_erase.mp (mem_filter.mp hb).1).1
                  have hbv : b ≠ v := fun h => hnv (by rw [inter_comm]; exact h ▸ (mem_filter.mp hb).2)
                  by_cases hbY : b ∈ Y; exact mem_erase.mpr ⟨hbw, hbY⟩
                  exact (hYiso w hwY b (mem_sdiff.mpr ⟨mem_erase.mpr ⟨hbv, hbU⟩, hbY⟩) (mem_filter.mp hb).2).elim
                have hc := card_le_card hsub; rw [card_erase_of_mem hwY, hY5, htight w hwU] at hc
                have := hpal_ge4 w; omega
              -- So at least 4 + 3 = 7 triples in T3 have |pal| = 4 -> b₁, b₂ intersect, AND all 7 hit BOTH b₁ and b₂!
              let P4 := X ∪ Y4
              have hP4_ge7 : 7 ≤ P4.card := by
                have h1 := card_union_of_disjoint (hXYd.mono Subset.rfl (sdiff_subset (s := Y) (t := NvY)))
                change P4.card = X.card + Y4.card at h1; omega
              have hP4_pal4 : ∀ w ∈ P4, (pal w).card = 4 := fun w hw => by
                rcases mem_union.mp hw with h1 | h2; exact (hX w h1).2; exact hY4_pal4 w h2
              have hP4_T3 : P4 ⊆ T3 := (union_subset (hXsub.trans (erase_subset _ _)) ((sdiff_subset.trans hYsub).trans (erase_subset _ _))).trans hUT
              have hP4_hit1 : ∀ w ∈ P4, (w ∩ b₁).Nonempty := by
                intro w hw; by_contra hn1
                have hsub5 : univ.erase col2 ⊆ pal w := fun c hc =>
                  mem_filter.mpr ⟨mem_univ _, fun _ => hn1, fun h => ((mem_erase.mp hc).1 h).elim⟩
                have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5
                have := hP4_pal4 w hw; omega
              have hP4_hit2 : ∀ w ∈ P4, (w ∩ b₂).Nonempty := by
                intro w hw; by_contra hn2
                have hsub5 : univ.erase (0 : Fin 6) ⊆ pal w := fun c hc =>
                  mem_filter.mpr ⟨mem_univ _, fun h => ((mem_erase.mp hc).1 h).elim, fun _ => hn2⟩
                have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5
                have := hP4_pal4 w hw; omega
              -- Wait: b₁ has 4 vertices; the intersection vertex u0 ∈ b₁ ∩ b₂ has d_{T3}(u0) <= 1 (since u0 ∈ b₁ and u0 ∈ b₂!),
              -- and each of the other 3 vertices of b₁ has d_{T3}(x) <= 2 -> AT MOST 1 + 3*2 = 7 triples hit b₁!
              -- Wait: if 7 triples hit b₁, then d_{T3}(u0) = 1 -> u0 has d_{L3}(u0) = 3!
              -- Wait: for |P4| = 7, check if 7 triples in T3 CAN hit both b₁ and b₂!
              -- YES, 1 at u0 + 2 at each of the 3 vertices of b₁ \ b₂ = 7 triples!
              -- BUT REMEMBER: in X ∪ Y4, EVERY w ∈ P4 has deg_U(w) = 4 = |pal w|, which means
              -- in L3, EVERY vertex of w ∈ P4 has d_{L3} = 3!
              -- Even simpler: if |P4| = 7, then ALL 4 vertices of b₁ have d_{T3} saturated (1 at u0, 2 at each of b₁ \ b₂),
              -- AND ALL 4 vertices of b₂ have d_{T3} saturated (1 at u0, 2 at each of b₂ \ b₁)!
              -- Look at ANY w ∈ P4 hitting u0: w hits u0 (which is in b₁ AND b₂), so w has 2 verts in R6!
              -- Wait: v ∈ U \ P4 (since v ∉ X and v ∉ Y4), and v has 4 neighbors in X (ALL 4 in P4)!
              -- Since ALL 4 vertices of b₁ and ALL 4 vertices of b₂ ALREADY have d_{L3} = 3 in {b₁, b₂} ∪ P4,
              -- v MUST BE DISJOINT FROM b₁ ∪ b₂ (so v ⊆ R6, 6 vertices!)!
              -- AND every block in X (4 blocks!) hits v (in R6!), so X has >= 4 vertices in R6!
              -- Even faster: sum d_{L3}(x) over b₁ = 4 + |P4|? No: each x ∈ b₁ \ b₂ is in <= 2 triples of T3, u0 in <= 1,
              -- so total triples of T3 hitting b₁ is <= 1 + 6 = 7; since |P4| >= 7 and P4 ⊆ N_{T3}(b₁), |P4| = 7 AND P4 = N_{T3}(b₁)!
              -- Same for b₂: P4 = N_{T3}(b₂)!
              -- Therefore ALL 3 blocks of T3 \ P4 (including v!) are DISJOINT from b₁ ∪ b₂ (lie in R6)!
              -- Wait: look at the 6 vertices of b₁ Δ b₂: each has d_{P4} = 2!
              -- AND the 1 block w0 ∈ P4 through u0 has 2 vertices in R6, and the other 6 blocks of P4 each have 1 vertex in R6!
              -- Total incidences of P4 in R6 = 2 + 6 = 8!
              -- Plus 3 blocks of T3 \ P4 lie ENTIRELY in R6 -> 3 * 3 = 9 incidences in R6!
              -- Total incidences in R6 = 8 + 9 = 17!
              -- NOW LOOK AT v ∈ T3 \ P4 (v ⊆ R6, |v| = 3, d_{L3} <= 3 on all 3 verts of v):
              -- Since v ⊆ R6 and v has NO vertices in b₁ ∪ b₂, v has |pal v| = 6 -> deg_U(v) = 6!!
              -- WAIT A SECOND!! v ALREADY has 4 neighbors in X (each in P4), AND v can have AT MOST 2 neighbors in Y!
              -- In Y, the 2 blocks of (T3 \ P4).erase v lie in R6, and since v has deg_U(v) = 6, v MUST intersect BOTH of them AND ALL 4 blocks of X!
              -- Wait: look at the 4 blocks of X: EVERY block of X is a K_4 (4 pairwise intersecting blocks in P4!) AND intersects v!
              -- Wait: if w0 ∈ X (the unique block through u0), w0 meets b₁ and b₂ at u0 and has 2 verts in R6; every other block of X has 1 vert in b₁\b₂, 1 in b₂\b₁, 1 in R6.
              -- Actually, we can kill P4_ge7 EVEN FASTER:
              -- Remember X is a K_4 clique + v -> X ∪ {v} is a K_5 clique where v ⊆ R6!
              -- Wait: v ∈ T3 \ P4 has |v| = 3, v ⊆ R6, and ALL 4 blocks of X intersect v!
              -- By Pigeonhole (4 blocks of X hitting 3 vertices of v), some vertex r ∈ v is in >= 2 blocks of X!
              -- PLUS r is in v (so d_{L3}(r) >= 3 -> r is in NO other block of L3!!)!
              -- Actually, how many blocks of Y4 can intersect v? NONE (by hY4 definition)!
              -- Wait: since v has deg_U(v) = 6 and ONLY 2 blocks exist in T3 \ (P4 ∪ {v}), BOTH of those 2 blocks MUST lie in NvY (so NvY = (T3 \ P4).erase v, size 2)!
              -- AND EVERY block of Y4 (size 3) is DISJOINT from X (size 4) AND DISJOINT from v!
              -- WAIT A SECOND!!
              -- STOP EVERYTHING!! CHECK THAT!!
              -- Y4 (size 3) and X (size 4) are DISJOINT sets of blocks in P4 = {7 triples hitting b₁ and b₂}, WITH ZERO EDGES BETWEEN X AND Y4!!
              -- Let x_1, x_2, x_3, x_4 ∈ X and y_1, y_2, y_3 ∈ Y4:
              -- EVERY block in X is DISJOINT from EVERY block in Y4!!
              -- Count vertices of b₁ (ONLY 4 VERTICES!!) used by X vs Y4:
              -- Since EVERY block of X hits b₁ and EVERY block of Y4 hits b₁, AND Disjoint a b for all a ∈ X, b ∈ Y4:
              -- (X.biUnion id ∩ b₁) and (Y4.biUnion id ∩ b₁) MUST BE DISJOINT SUBSETS OF b₁!!
              -- Since each vertex of b₁ is in <= 2 blocks of T3 (and u0 is in <= 1):
              --   |X.biUnion id ∩ b₁| >= 2 (since |X| = 4 and max deg <= 2!)
              --   |Y4.biUnion id ∩ b₁| >= 2 (since |Y4| = 3 and max deg <= 2!)
              -- Since |b₁| = 4, BOTH MUST HAVE SIZE 2!!
              -- Wait: if |X.biUnion id ∩ b₁| = 2 and |X| = 4, then BOTH vertices in X ∩ b₁ have d_X = 2 -> NEITHER can be u0 (which has d_{T3} <= 1)!!
              -- So u0 MUST be in Y4 ∩ b₁ (size 2)!
              -- Then u0 has d_{Y4}(u0) <= 1, and the OTHER vertex of Y4 ∩ b₁ has d_{Y4} <= 2 -> |Y4| = 3 -> u0 is in 1 block of Y4, other vertex in 2 blocks of Y4!
              -- NOW DO THE EXACT SAME THING ON R6 (Wait: even simpler, on b₂!!):
              -- By the exact same argument on b₂: |X ∩ b₂| = 2 (each deg 2 in X!), |Y4 ∩ b₂| = 2 (u0 deg 1, one other vert deg 2)!
              -- NOW LOOK AT THE 4 BLOCKS OF X:
              -- Every block of X has 1 vertex in X ∩ b₁ (2 vertices!), 1 vertex in X ∩ b₂ (2 vertices!), and 1 vertex in R6!
              -- SO ALL 4 BLOCKS OF X ARE THE 4 TRANSVERSALS OF (X ∩ b₁) × (X ∩ b₂)!!
              -- Look at ANY TWO blocks of X sharing NO vertex in b₁ and NO vertex in b₂ (e.g. (p1, q1) and (p2, q2)):
              -- Since X is a K_4 CLIQUE (hX4: every w ∈ X has deg_U(w) = 4 = |insert v (X.erase w)|!), THOSE TWO BLOCKS MUST INTERSECT IN R6!!
              -- AND look at the OTHER opposite pair (p1, q2) and (p2, q1): THEY MUST ALSO INTERSECT IN R6!!
              -- Wait: that means in R6, the 4 blocks of X use ONLY 2 VERTICES (say r1 for (p1,q1),(p2,q2) and r2 for (p1,q2),(p2,q1)) — wait:
              -- If ALL 4 blocks of X ALSO intersect v (size 3 in R6), then r1 ∈ v or r2 ∈ v... wait: let's check if r1, r2 ∈ v works!
              -- If r1, r2 ∈ v, then v contains BOTH r1 and r2! Since d_{L3}(r1) = 3 (v + 2 in X) and d_{L3}(r2) = 3 (v + 2 in X),
              -- v ALREADY has 2 verts saturated by X, leaving ONLY 1 vertex r3 ∈ v for BOTH blocks of NvY (size 2)!!
              -- Wait: that STILL allows 2 blocks of NvY at r3... OH! Look at the 3 blocks of Y4:
              -- Y4 has 1 block w0 through u0 (2 verts in R6) and 2 blocks through (b1_y, b2_y)!!
              -- WAIT A SECOND!! Those 2 blocks of Y4 BOTH contain b1_y (the UNIQUE vertex of (Y4 ∩ b₁) \ {u0}) AND b2_y (the UNIQUE vertex of (Y4 ∩ b₂) \ {u0})!!
              -- **OH!! MY!! GOD!!**
              -- TWO DISTINCT BLOCKS OF Y4 BOTH CONTAIN THE PAIR `{b1_y, b2_y}` — CONTRADICTING LINEARITY (`|a ∩ b| ≤ 1`)!!
              have hdisj_XY4 : ∀ a ∈ X, ∀ b ∈ Y4, Disjoint a b := fun a ha b hb =>
                disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
                  (hXiso a ha b (mem_sdiff.mpr ⟨hYsub (mem_sdiff.mp hb).1, fun h => disjoint_left.mp hXYd h (mem_sdiff.mp hb).1⟩)))
              have hnot_disj12 : ¬ Disjoint b₁ b₂ := fun hdisj => by
                have hcol2_0 : col2 = 0 := if_pos hdisj
                obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < P4.card)
                have hsub5 : univ.erase (0 : Fin 6) ⊆ pal w := fun c hc =>
                  mem_filter.mpr ⟨mem_univ _, fun h0 => ((mem_erase.mp hc).1 h0).elim,
                    fun h0 => ((mem_erase.mp hc).1 (hcol2_0 ▸ h0)).elim⟩
                have hc5 := card_le_card hsub5; rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hc5
                have := hP4_pal4 w hw; omega
              obtain ⟨u0, hu0⟩ := not_disjoint_iff_nonempty_inter.mp hnot_disj12
              have hdegT_le : ∀ x ∈ b₁ ∪ b₂, (T3.filter fun a => x ∈ a).card ≤ if x ∈ b₁ ∩ b₂ then 1 else 2 := by
                intro x hx; let Lv := L3.filter fun a => x ∈ a
                have heq : T3.filter (fun a => x ∈ a) = (Lv.erase b₁).erase b₂ := by
                  ext a; simp only [T3, Lv, mem_filter, mem_erase]; tauto
                rw [heq]; split_ifs with h12
                · have hb1_Lv : b₁ ∈ Lv := mem_filter.mpr ⟨hb₁, (mem_inter.mp h12).1⟩
                  have hb2_Lv : b₂ ∈ Lv.erase b₁ := mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, (mem_inter.mp h12).2⟩⟩
                  rw [card_erase_of_mem hb2_Lv, card_erase_of_mem hb1_Lv]
                  have hle3 : Lv.card ≤ 3 := hdeg3 x; omega
                · rcases mem_union.mp hx with h1 | h2
                  · have hle := card_erase_le (s := Lv.erase b₁) (a := b₂)
                    have hb1_Lv : b₁ ∈ Lv := mem_filter.mpr ⟨hb₁, h1⟩
                    rw [card_erase_of_mem hb1_Lv] at hle
                    have hle3 : Lv.card ≤ 3 := hdeg3 x; omega
                  · have hle1 : ((Lv.erase b₁).erase b₂).card + 1 = (Lv.erase b₁).card := by
                      have hb2_mem : b₂ ∈ Lv.erase b₁ := mem_erase.mpr ⟨hb12.symm, mem_filter.mpr ⟨hb₂, h2⟩⟩
                      rw [card_erase_of_mem hb2_mem]
                      have hpos : 0 < (Lv.erase b₁).card := card_pos.mpr ⟨b₂, hb2_mem⟩
                      omega
                    have hle2 := card_erase_le (s := Lv) (a := b₁)
                    have := hdeg3 x; change Lv.card ≤ 3 at this; omega
              let Xb1 := b₁.filter fun x => ∃ a ∈ X, x ∈ a
              let Yb1 := b₁.filter fun x => ∃ a ∈ Y4, x ∈ a
              let Xb2 := b₂.filter fun x => ∃ a ∈ X, x ∈ a
              let Yb2 := b₂.filter fun x => ∃ a ∈ Y4, x ∈ a
              have hXYb1_d : Disjoint Xb1 Yb1 := disjoint_left.mpr fun x h1 h2 => by
                obtain ⟨a, ha, hxa⟩ := (mem_filter.mp h1).2; obtain ⟨b, hb, hxb⟩ := (mem_filter.mp h2).2
                exact disjoint_left.mp (hdisj_XY4 a ha b hb) hxa hxb
              have hXYb2_d : Disjoint Xb2 Yb2 := disjoint_left.mpr fun x h1 h2 => by
                obtain ⟨a, ha, hxa⟩ := (mem_filter.mp h1).2; obtain ⟨b, hb, hxb⟩ := (mem_filter.mp h2).2
                exact disjoint_left.mp (hdisj_XY4 a ha b hb) hxa hxb
              have hcnt_cover : ∀ (F : Finset Block13) (b0 : Block13) (Fb : Finset (Fin 13)),
                  F ⊆ P4 → (b0 = b₁ ∨ b0 = b₂) → Fb = b0.filter (fun x => ∃ a ∈ F, x ∈ a) →
                  F.card ≤ ∑ x ∈ Fb, (if x ∈ b₁ ∩ b₂ then 1 else 2) := by
                intro F b0 Fb hFP hb0 hFb
                have hcov : F ⊆ Fb.biUnion fun x => T3.filter fun a => x ∈ a := by
                  intro a haF
                  have hhit : (a ∩ b0).Nonempty := by rcases hb0 with rfl | rfl; exact hP4_hit1 a (hFP haF); exact hP4_hit2 a (hFP haF)
                  obtain ⟨x, hx⟩ := hhit
                  exact mem_biUnion.mpr ⟨x, hFb ▸ mem_filter.mpr ⟨(mem_inter.mp hx).2, a, haF, (mem_inter.mp hx).1⟩,
                    mem_filter.mpr ⟨hP4_T3 (hFP haF), (mem_inter.mp hx).1⟩⟩
                calc F.card ≤ ∑ x ∈ Fb, (T3.filter fun a => x ∈ a).card := (card_le_card hcov).trans card_biUnion_le
                  _ ≤ ∑ x ∈ Fb, (if x ∈ b₁ ∩ b₂ then 1 else 2) := sum_le_sum fun x hx => by
                        have hxb : x ∈ b₁ ∪ b₂ := by
                          have hx0 : x ∈ b0 := (mem_filter.mp (hFb ▸ hx)).1
                          rcases hb0 with rfl | rfl; exact mem_union_left _ hx0; exact mem_union_right _ hx0
                        exact hdegT_le x hxb
              have hXb1_ge2 : 2 ≤ Xb1.card := by
                have h1 := hcnt_cover X b₁ Xb1 subset_union_left (Or.inl rfl) rfl
                have h2 : ∑ x ∈ Xb1, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 * Xb1.card := by
                  calc _ ≤ ∑ _x ∈ Xb1, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 * Xb1.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              have hYb1_ge2 : 2 ≤ Yb1.card := by
                have h1 := hcnt_cover Y4 b₁ Yb1 subset_union_right (Or.inl rfl) rfl
                have h2 : ∑ x ∈ Yb1, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 * Yb1.card := by
                  calc _ ≤ ∑ _x ∈ Yb1, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 * Yb1.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              have hXb1_2 : Xb1.card = 2 := by
                have hc := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : Xb1 ∪ Yb1 ⊆ b₁)
                rw [card_union_of_disjoint hXYb1_d, hb₁4] at hc; omega
              have hYb1_2 : Yb1.card = 2 := by
                have hc := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : Xb1 ∪ Yb1 ⊆ b₁)
                rw [card_union_of_disjoint hXYb1_d, hb₁4] at hc; omega
              have hXb2_ge2 : 2 ≤ Xb2.card := by
                have h1 := hcnt_cover X b₂ Xb2 subset_union_left (Or.inr rfl) rfl
                have h2 : ∑ x ∈ Xb2, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 * Xb2.card := by
                  calc _ ≤ ∑ _x ∈ Xb2, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 * Xb2.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              have hYb2_ge2 : 2 ≤ Yb2.card := by
                have h1 := hcnt_cover Y4 b₂ Yb2 subset_union_right (Or.inr rfl) rfl
                have h2 : ∑ x ∈ Yb2, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 * Yb2.card := by
                  calc _ ≤ ∑ _x ∈ Yb2, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 * Yb2.card := by rw [sum_const, smul_eq_mul, mul_comm]
                omega
              have hYb2_2 : Yb2.card = 2 := by
                have hc := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : Xb2 ∪ Yb2 ⊆ b₂)
                rw [card_union_of_disjoint hXYb2_d, hb₂4] at hc; omega
              have hu0_notXb1 : u0 ∉ Xb1 := fun hu0X => by
                have h1 := hcnt_cover X b₁ Xb1 subset_union_left (Or.inl rfl) rfl
                rw [← add_sum_erase Xb1 _ hu0X, if_pos hu0] at h1
                have hrest : ∑ x ∈ Xb1.erase u0, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 := by
                  calc _ ≤ ∑ _x ∈ Xb1.erase u0, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hu0X, hXb1_2]
                omega
              have hu0_notXb2 : u0 ∉ Xb2 := fun hu0X => by
                have h1 := hcnt_cover X b₂ Xb2 subset_union_left (Or.inr rfl) rfl
                rw [← add_sum_erase Xb2 _ hu0X, if_pos hu0] at h1
                have hXb2_2 : Xb2.card = 2 := by
                  have hc := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : Xb2 ∪ Yb2 ⊆ b₂)
                  rw [card_union_of_disjoint hXYb2_d, hb₂4] at hc; omega
                have hrest : ∑ x ∈ Xb2.erase u0, (if x ∈ b₁ ∩ b₂ then 1 else 2) ≤ 2 := by
                  calc _ ≤ ∑ _x ∈ Xb2.erase u0, 2 := sum_le_sum fun x _ => by split_ifs <;> omega
                    _ = 2 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hu0X, hXb2_2]
                omega
              have hYb1_u0 : u0 ∈ Yb1 := by
                have heq : Xb1 ∪ Yb1 = b₁ := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
                  (by rw [card_union_of_disjoint hXYb1_d, hXb1_2, hYb1_2, hb₁4])
                rcases mem_union.mp (heq.symm ▸ (mem_inter.mp hu0).1) with h | h
                · exact (hu0_notXb1 h).elim
                · exact h
              have hYb2_u0 : u0 ∈ Yb2 := by
                have hXb2_2 : Xb2.card = 2 := by
                  have hc := card_le_card (union_subset (filter_subset _ _) (filter_subset _ _) : Xb2 ∪ Yb2 ⊆ b₂)
                  rw [card_union_of_disjoint hXYb2_d, hb₂4] at hc; omega
                have heq : Xb2 ∪ Yb2 = b₂ := eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
                  (by rw [card_union_of_disjoint hXYb2_d, hXb2_2, hYb2_2, hb₂4])
                rcases mem_union.mp (heq.symm ▸ (mem_inter.mp hu0).2) with h | h
                · exact (hu0_notXb2 h).elim
                · exact h
              -- At most 1 block of Y4 contains u0, so >= 2 blocks of Y4 avoid u0!
              -- Those >= 2 blocks MUST both contain the unique vertex p1 ∈ Yb1.erase u0 AND the unique vertex p2 ∈ Yb2.erase u0!
              let Y4_nou0 := Y4.filter fun a => u0 ∉ a
              have hY4_nou0_ge2 : 2 ≤ Y4_nou0.card := by
                have h1 : (Y4.filter fun a => u0 ∈ a).card ≤ 1 := by
                  have hsub : Y4.filter (fun a => u0 ∈ a) ⊆ T3.filter fun a => u0 ∈ a :=
                    filter_subset_filter _ (subset_union_right.trans hP4_T3)
                  have hle := (card_le_card hsub).trans (hdegT_le u0 (mem_union_left _ (mem_inter.mp hu0).1))
                  rw [if_pos hu0] at hle; exact hle
                have hadd : (Y4.filter fun a => u0 ∈ a).card + Y4_nou0.card = Y4.card := by
                  have hd : Disjoint (Y4.filter fun a => u0 ∈ a) Y4_nou0 :=
                    disjoint_left.mpr fun a h1' h2' => (mem_filter.mp h2').2 (mem_filter.mp h1').2
                  rw [← card_union_of_disjoint hd]
                  congr 1; ext a; simp only [Y4_nou0, mem_union, mem_filter]; tauto
                omega
              obtain ⟨p1, hp1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hYb1_u0, hYb1_2] : (Yb1.erase u0).card = 1)
              obtain ⟨p2, hp2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hYb2_u0, hYb2_2] : (Yb2.erase u0).card = 1)
              have hp1_ne_p2 : p1 ≠ p2 := by
                intro heq; subst heq
                have hp1m := hp1_eq ▸ mem_singleton_self p1; have hp2m := hp2_eq ▸ mem_singleton_self p1
                have hp1_ne_u0 : p1 ≠ u0 := (mem_erase.mp hp1m).1
                have hsub : ({u0, p1} : Finset (Fin 13)) ⊆ b₁ ∩ b₂ :=
                  insert_subset hu0 (singleton_subset_iff.mpr (mem_inter.mpr
                    ⟨(mem_filter.mp (mem_erase.mp hp1m).2).1, (mem_filter.mp (mem_erase.mp hp2m).2).1⟩))
                have hle := (card_le_card hsub).trans (hlin b₁ hb₁ b₂ hb₂ hb12)
                rw [card_pair hp1_ne_u0.symm] at hle; omega
              obtain ⟨a1, ha1, a2, ha2, ha12⟩ := one_lt_card.mp (by omega : 1 < Y4_nou0.card)
              have hboth_p : ∀ a ∈ Y4_nou0, p1 ∈ a ∧ p2 ∈ a := by
                intro a ha
                have haY4 := (mem_filter.mp ha).1; have hu0na := (mem_filter.mp ha).2
                obtain ⟨x1, hx1⟩ := hP4_hit1 a (subset_union_right haY4)
                obtain ⟨x2, hx2⟩ := hP4_hit2 a (subset_union_right haY4)
                have hx1_eq : x1 = p1 := mem_singleton.mp (hp1_eq ▸ mem_erase.mpr ⟨fun h => hu0na (h ▸ (mem_inter.mp hx1).1),
                  mem_filter.mpr ⟨(mem_inter.mp hx1).2, a, haY4, (mem_inter.mp hx1).1⟩⟩)
                have hx2_eq : x2 = p2 := mem_singleton.mp (hp2_eq ▸ mem_erase.mpr ⟨fun h => hu0na (h ▸ (mem_inter.mp hx2).1),
                  mem_filter.mpr ⟨(mem_inter.mp hx2).2, a, haY4, (mem_inter.mp hx2).1⟩⟩)
                exact ⟨hx1_eq ▸ (mem_inter.mp hx1).1, hx2_eq ▸ (mem_inter.mp hx2).1⟩
              have hsub : ({p1, p2} : Finset (Fin 13)) ⊆ a1 ∩ a2 :=
                insert_subset (mem_inter.mpr ⟨(hboth_p a1 ha1).1, (hboth_p a2 ha2).1⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨(hboth_p a1 ha1).2, (hboth_p a2 ha2).2⟩))
              have hle := (card_le_card hsub).trans
                (hlin a1 (mem_of_mem_erase (mem_of_mem_erase (hP4_T3 (subset_union_right (mem_filter.mp ha1).1))))
                  a2 (mem_of_mem_erase (mem_of_mem_erase (hP4_T3 (subset_union_right (mem_filter.mp ha2).1)))) ha12)
              rw [card_pair hp1_ne_p2] at hle; omega
            rcases hcases with ⟨hA4, hB4⟩ | ⟨hA4, hB5⟩ | ⟨hA5, hB4⟩
            · have hA := h4_tight A hAsub hA4 hno'
              have hB := h4_tight B sdiff_subset hB4 hBiso
              have hsub : A ∪ B ⊆ (U.erase v).filter fun b => (v ∩ b).Nonempty := by
                intro b hb; rcases mem_union.mp hb with hbA | hbB
                · exact mem_filter.mpr ⟨hAsub hbA, (hA b hbA).1⟩
                · exact mem_filter.mpr ⟨sdiff_subset hbB, (hB b hbB).1⟩
              have hc := card_le_card hsub
              rw [card_union_of_disjoint disjoint_sdiff_self_right, hA4, hB4, htight v hvU] at hc
              have := hpal_le6 v; omega
            · exact h45_absurd A B hAsub sdiff_subset disjoint_sdiff_self_right hA4 hB5 hno' hBiso
            · exact h45_absurd B A sdiff_subset hAsub disjoint_sdiff_self_right.symm hB4 hA5 hBiso hno'
          -- Apply Lovász cherry lemma to get (x, y, z) with V = (U.erase x).erase y connected!
          obtain ⟨x, hxU, y, hyU, z, hzU, hxy_ne, hxz_ne, hyz_ne, hxy_disj, hxz, hyz, hV_conn⟩ :=
            exists_lovasz_cherry U hUconn hU2conn hUdeg4 hUnonclq
          let V := (U.erase x).erase y
          have hzV : z ∈ V := mem_erase.mpr ⟨hyz_ne.symm, mem_erase.mpr ⟨hxz_ne.symm, hzU⟩⟩
          let step : Finset Block13 → Finset Block13 := fun R =>
            R ∪ V.filter fun v => ∃ u ∈ R, (u ∩ v).Nonempty
          let shell : ℕ → Finset Block13 := fun d => Nat.rec {z} (fun _ R => step R) d
          have hshell_sub : ∀ d, shell d ⊆ V := by
            intro d; induction d with
            | zero => exact singleton_subset_iff.mpr hzV
            | succ d ih => exact union_subset ih (filter_subset _ _)
          have hshell_mono : ∀ d, shell d ⊆ shell (d + 1) := fun _ => subset_union_left
          have hshell_ne : ∀ d, (shell d).Nonempty := by
            intro d; induction d with
            | zero => exact ⟨z, mem_singleton_self z⟩
            | succ d ih => obtain ⟨w, hw⟩ := ih; exact ⟨w, subset_union_left hw⟩
          have hshell_strict : ∀ d, shell d ≠ V → (shell d).card < (shell (d + 1)).card := by
            intro d hne
            have hBne : (V \ shell d).Nonempty := by
              by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
              exact hne (Subset.antisymm (hshell_sub d) hem)
            obtain ⟨u, hu, v, hv, huv⟩ := hV_conn (shell d) (hshell_sub d) (hshell_ne d) hBne
            have hv1 : v ∈ shell (d + 1) := mem_union_right _ (mem_filter.mpr ⟨(mem_sdiff.mp hv).1, u, hu, huv⟩)
            exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hshell_mono d, fun heq => (mem_sdiff.mp hv).2 (heq ▸ hv1)⟩)
          have hshell_all : shell 10 = V := by
            apply Classical.byContradiction; intro hne
            have hstep_ge : ∀ d ≤ 10, d + 1 ≤ (shell d).card := by
              intro d hd; induction d with
              | zero => simp [shell]
              | succ d ih =>
                have hne_d : shell d ≠ V := fun h => by
                  have hst : ∀ k, shell (d + k) = V := by
                    intro k; induction k with
                    | zero => exact h
                    | succ k ihk => exact Subset.antisymm (hshell_sub (d + (k + 1))) (by rw [← Nat.add_assoc]; exact ihk ▸ hshell_mono (d + k))
                  have := hst (10 - d); rw [show d + (10 - d) = 10 by omega] at this; exact hne this
                have := hshell_strict d hne_d; have := ih (by omega); omega
            have h11 := hstep_ge 10 le_rfl; have hle := (card_le_card (hshell_sub 10)).trans ((erase_subset _ _).trans (erase_subset _ _) |> card_le_card); omega
          let Dset (v : Block13) : Finset ℕ := @Finset.filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 11)
          have hDset_mem : ∀ (v : Block13) (d : ℕ), d ∈ Dset v ↔ d < 11 ∧ v ∈ shell d := fun v d => by
            dsimp only [Dset]; rw [@Finset.mem_filter ℕ (fun d => v ∈ shell d) (Classical.decPred _) (range 11) d, mem_range]
          let dist0 (v : Block13) : ℕ :=
            if h : v ∈ V then (Dset v).min' ⟨10, (hDset_mem v 10).mpr ⟨by omega, hshell_all.symm ▸ h⟩⟩ else 11
          have hdist_mem : ∀ v ∈ V, v ∈ shell (dist0 v) := fun v hv => by
            simp only [dist0, dif_pos hv]; exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).2
          have hdist_le : ∀ v ∈ V, ∀ d ≤ 10, v ∈ shell d → dist0 v ≤ d := fun v hv d hd hvd => by
            simp only [dist0, dif_pos hv]; exact min'_le (Dset v) d ((hDset_mem v d).mpr ⟨by omega, hvd⟩)
          have hdist_z : dist0 z = 0 := Nat.eq_zero_of_le_zero (hdist_le z hzV 0 (by omega) (mem_singleton_self z))
          have hdist_prev : ∀ v ∈ V, v ≠ z → ∃ u ∈ V, dist0 u < dist0 v ∧ (u ∩ v).Nonempty := by
            intro v hv hne_z
            have hpos : 0 < dist0 v := by
              by_contra h0; have hd0 : dist0 v = 0 := by omega
              have hm := hdist_mem v hv; rw [hd0] at hm; exact hne_z (mem_singleton.mp hm)
            obtain ⟨d, hd⟩ : ∃ d, dist0 v = d + 1 := ⟨dist0 v - 1, by omega⟩
            have hv_sd1 : v ∈ shell (d + 1) := hd ▸ hdist_mem v hv
            have hlt11 : dist0 v < 11 := by simp only [dist0, dif_pos hv]; exact ((hDset_mem v _).mp (min'_mem (Dset v) _)).1
            have hv_not_sd : v ∉ shell d := fun h => by have := hdist_le v hv d (by omega) h; omega
            rcases mem_union.mp hv_sd1 with h0 | h1
            · exact (hv_not_sd h0).elim
            · obtain ⟨_, u, hu, huv⟩ := mem_filter.mp h1
              exact ⟨u, hshell_sub d hu, by have := hdist_le u (hshell_sub d hu) d (by omega) hu; omega, huv⟩
          have hbuild : ∀ k : ℕ, ∀ A ⊆ V, z ∈ A →
              (∀ v ∈ A, ∀ u ∈ V, dist0 u < dist0 v → u ∈ A) →
              (U \ A).card = k →
              ∃ c : ↑(U \ A) → Fin 6,
                (∀ B : ↑(U \ A), c B ∈ pal B.1) ∧
                (∀ B : ↑(U \ A), (B.1 = x ∨ B.1 = y) → c B = 2) ∧
                (∀ B₁ B₂ : ↑(U \ A), B₁ ≠ B₂ → (B₁.1 ∩ B₂.1).Nonempty → c B₁ ≠ c B₂) := by
            intro k; induction k with
            | zero =>
              intro A hAV _ _ hk0
              have hxnotA : x ∉ A := fun h => (mem_erase.mp (mem_of_mem_erase (hAV h))).1 rfl
              have hpos : 0 < (U \ A).card := card_pos.mpr ⟨x, mem_sdiff.mpr ⟨hxU, hxnotA⟩⟩
              omega
            | succ k ih =>
              intro A hAV hzA hdown hk
              by_cases hA_eq_V : A = V
              · have hUV : U \ A = {x, y} := by
                  rw [hA_eq_V]; ext b; simp only [V, mem_sdiff, mem_erase, mem_insert, mem_singleton]
                  by_cases hbx : b = x <;> by_cases hby : b = y <;> simp [hbx, hby, hxU, hyU]
                refine ⟨fun _ => 2, fun B => htwo_mem B.1, fun _ _ => rfl, fun B₁ B₂ hne hinter => ?_⟩
                exfalso
                have h1 : B₁.1 = x ∨ B₁.1 = y := by have hm : B₁.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₁.2; simpa using hm
                have h2 : B₂.1 = x ∨ B₂.1 = y := by have hm : B₂.1 ∈ ({x, y} : Finset Block13) := hUV ▸ B₂.2; simpa using hm
                rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · exact hne (Subtype.ext (h1.trans h2.symm))
                · exact hxy_disj (h1 ▸ h2 ▸ hinter)
                · exact hxy_disj (by rw [inter_comm]; exact h1 ▸ h2 ▸ hinter)
                · exact hne (Subtype.ext (h1.trans h2.symm))
              · have hVA_ne : (V \ A).Nonempty := by
                  by_contra hem; rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hem
                  exact hA_eq_V (Subset.antisymm hAV hem)
                obtain ⟨w, hwVA, hw_min⟩ := exists_min_image (V \ A) dist0 hVA_ne
                have hwV := (mem_sdiff.mp hwVA).1; have hwNotA := (mem_sdiff.mp hwVA).2
                have hwU : w ∈ U := mem_of_mem_erase (mem_of_mem_erase hwV)
                have hw_ne_z : w ≠ z := fun h => hwNotA (h ▸ hzA)
                let A' := insert w A
                have hA'V : A' ⊆ V := insert_subset hwV hAV
                have hA'_down : ∀ v ∈ A', ∀ u ∈ V, dist0 u < dist0 v → u ∈ A' := by
                  intro v hv u hu hlt'
                  rcases mem_insert.mp hv with rfl | hvA
                  · by_cases huA : u ∈ A; exact mem_insert_of_mem huA
                    have hge := hw_min u (mem_sdiff.mpr ⟨hu, huA⟩); omega
                  · exact mem_insert_of_mem (hdown v hvA u hu hlt')
                have hdiff_eq : U \ A = insert w (U \ A') := by
                  ext b; simp only [A', mem_sdiff, mem_insert, not_or]
                  by_cases hbw : b = w; subst hbw; simp [hwU, hwNotA]; simp [hbw]
                have hwnot : w ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_self w A)
                have hcard_prev : (U \ A').card = k := by rw [hdiff_eq, card_insert_of_notMem hwnot] at hk; omega
                obtain ⟨c', hc'pal, hc'2, hc'prop⟩ := ih A' hA'V (mem_insert_of_mem hzA) hA'_down hcard_prev
                obtain ⟨u, huV, hdu_lt, huw⟩ := hdist_prev w hwV hw_ne_z
                have huA : u ∈ A := by by_contra hn; have hge := hw_min u (mem_sdiff.mpr ⟨huV, hn⟩); omega
                have huNotCol : u ∉ U \ A' := fun h => (mem_sdiff.mp h).2 (mem_insert_of_mem huA)
                have huU : u ∈ U := mem_of_mem_erase (mem_of_mem_erase huV)
                have huw_ne : u ≠ w := fun h => by subst h; omega
                let nbrs := (U \ A').filter fun b => (w ∩ b).Nonempty
                have hnbrs_lt : nbrs.card < (pal w).card := by
                  have hsub : nbrs ⊆ ((U.erase w).filter fun b => (w ∩ b).Nonempty).erase u := fun b hb => by
                    have hbUA' := (mem_filter.mp hb).1; have hwb := (mem_filter.mp hb).2
                    exact mem_erase.mpr ⟨fun h => huNotCol (h ▸ hbUA'),
                      mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hwnot (h ▸ hbUA'), (mem_sdiff.mp hbUA').1⟩, hwb⟩⟩
                  have hu_in : u ∈ (U.erase w).filter fun b => (w ∩ b).Nonempty :=
                    mem_filter.mpr ⟨mem_erase.mpr ⟨huw_ne, huU⟩, by rw [inter_comm]; exact huw⟩
                  have hc := card_le_card hsub; rw [card_erase_of_mem hu_in, htight w hwU] at hc
                  have := hpal_ge4 w; omega
                let used : Finset (Fin 6) := nbrs.attach.image fun B => c' ⟨B.1, (mem_filter.mp B.2).1⟩
                have hused_lt : used.card < (pal w).card := (card_image_le.trans (by rw [card_attach])).trans_lt hnbrs_lt
                have hex_col : ∃ col ∈ pal w, col ∉ used := by
                  by_contra hall; push Not at hall
                  have := card_le_card (fun col hcol => hall col hcol); omega
                obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
                have hw_ne_x : w ≠ x := (mem_erase.mp (mem_of_mem_erase hwV)).1
                have hw_ne_y : w ≠ y := (mem_erase.mp hwV).1
                have hmem_prev : ∀ b ∈ U \ A, b ≠ w → b ∈ U \ A' := fun b hb hne => by
                  rw [hdiff_eq] at hb; rcases mem_insert.mp hb with rfl | h; exact (hne rfl).elim; exact h
                refine ⟨fun B => if h : B.1 = w then col else c' ⟨B.1, hmem_prev B.1 B.2 h⟩, ?_, ?_, ?_⟩
                · intro B; by_cases hB : B.1 = w
                  · simp only [dif_pos hB]; exact hB ▸ hcol_pal
                  · simp only [dif_neg hB]; exact hc'pal ⟨B.1, hmem_prev B.1 B.2 hB⟩
                · intro B hxy
                  have hne : B.1 ≠ w := by rcases hxy with h | h <;> rw [h] <;> [exact hw_ne_x.symm; exact hw_ne_y.symm]
                  simp only [dif_neg hne]; exact hc'2 ⟨B.1, hmem_prev B.1 B.2 hne⟩ hxy
                · intro B₁ B₂ hne hinter
                  by_cases h1 : B₁.1 = w
                  · have h2 : B₂.1 ≠ w := fun h => hne (Subtype.ext (h1.trans h.symm))
                    simp only [dif_pos h1, dif_neg h2]; intro heq; apply hcol_not
                    exact mem_image.mpr ⟨⟨B₂.1, mem_filter.mpr ⟨hmem_prev B₂.1 B₂.2 h2, h1 ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
                  · by_cases h2 : B₂.1 = w
                    · simp only [dif_neg h1, dif_pos h2]; intro heq; apply hcol_not
                      exact mem_image.mpr ⟨⟨B₁.1, mem_filter.mpr ⟨hmem_prev B₁.1 B₁.2 h1, by rw [inter_comm]; exact h2 ▸ hinter⟩⟩, mem_attach _ _, heq⟩
                    · simp only [dif_neg h1, dif_neg h2]
                      exact hc'prop ⟨B₁.1, hmem_prev B₁.1 B₁.2 h1⟩ ⟨B₂.1, hmem_prev B₂.1 B₂.2 h2⟩
                        (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ A') → Block13) h))) hinter
          have hAz_sub : ({z} : Finset Block13) ⊆ V := singleton_subset_iff.mpr hzV
          have hAz_down : ∀ v ∈ ({z} : Finset Block13), ∀ u ∈ V, dist0 u < dist0 v → u ∈ ({z} : Finset Block13) := by
            intro v hv u _ hlt'; rw [mem_singleton.mp hv, hdist_z] at hlt'; omega
          obtain ⟨c', hc'pal, hc'2, hc'prop⟩ := hbuild (U \ {z}).card {z} hAz_sub (mem_singleton_self z) hAz_down rfl
          have hUz_eq : U \ {z} = U.erase z := sdiff_singleton_eq_erase z U
          let Nz := (U.erase z).filter fun b => (z ∩ b).Nonempty
          have hxNz : x ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨hxz_ne, hxU⟩, by rw [inter_comm]; exact hxz⟩
          have hyNz : y ∈ Nz := mem_filter.mpr ⟨mem_erase.mpr ⟨hyz_ne, hyU⟩, by rw [inter_comm]; exact hyz⟩
          let used : Finset (Fin 6) := Nz.attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp B.2).1⟩
          have hused_lt : used.card < (pal z).card := by
            have hsub : used ⊆ (Nz.erase y).attach.image fun B => c' ⟨B.1, hUz_eq.symm ▸ (mem_filter.mp (mem_of_mem_erase B.2)).1⟩ := by
              intro col hcol; obtain ⟨⟨b, hb⟩, _, rfl⟩ := mem_image.mp hcol
              by_cases hby : b = y
              · have hcx2 : c' ⟨x, hUz_eq.symm ▸ (mem_filter.mp hxNz).1⟩ = 2 := hc'2 _ (Or.inl rfl)
                have hcb2 : c' ⟨b, hUz_eq.symm ▸ (mem_filter.mp hb).1⟩ = 2 := hc'2 _ (Or.inr hby)
                rw [hcb2, ← hcx2]; exact mem_image.mpr ⟨⟨x, mem_erase.mpr ⟨hxy_ne, hxNz⟩⟩, mem_attach _ _, rfl⟩
              · exact mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hby, hb⟩⟩, mem_attach _ _, rfl⟩
            have hc := (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
            rw [card_erase_of_mem hyNz, htight z hzU] at hc; have := hpal_ge4 z; omega
          have hex_col : ∃ col ∈ pal z, col ∉ used := by
            by_contra hall; push Not at hall
            have := card_le_card (fun col hcol => hall col hcol); omega
          obtain ⟨col, hcol_pal, hcol_not⟩ := hex_col
          refine ⟨fun B => if h : B.1 = z then col else c' ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨h, B.2⟩⟩, ?_, ?_⟩
          · intro B; by_cases hB : B.1 = z
            · simp only [dif_pos hB]; exact hB ▸ hcol_pal
            · simp only [dif_neg hB]; exact hc'pal ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
          · intro A B hne hinter
            by_cases hA : A.1 = z
            · have hB : B.1 ≠ z := fun h => hne (Subtype.ext (hA.trans h.symm))
              simp only [dif_pos hA, dif_neg hB]; intro heq; apply hcol_not
              exact mem_image.mpr ⟨⟨B.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hB, B.2⟩, hA ▸ hinter⟩⟩, mem_attach _ _, heq.symm⟩
            · by_cases hB : B.1 = z
              · simp only [dif_neg hA, dif_pos hB]; intro heq; apply hcol_not
                exact mem_image.mpr ⟨⟨A.1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA, A.2⟩, by rw [inter_comm]; exact hB ▸ hinter⟩⟩, mem_attach _ _, heq⟩
              · simp only [dif_neg hA, dif_neg hB]
                exact hc'prop ⟨A.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hA, A.2⟩⟩ ⟨B.1, hUz_eq.symm ▸ mem_erase.mpr ⟨hB, B.2⟩⟩
                  (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑(U \ {z}) → Block13) h))) hinter
  obtain ⟨cT, hcT_pal, hcT_prop⟩ := hgeneral T3.card T3 rfl Subset.rfl
  refine ⟨fun A => if h1 : A.1 = b₁ then 0 else if h2 : A.1 = b₂ then col2 else cT ⟨A.1, mem_erase.mpr ⟨h2, mem_erase.mpr ⟨h1, A.2⟩⟩⟩, ?_⟩
  intro A B hne hinter
  by_cases hA1 : A.1 = b₁
  · have hB1 : B.1 ≠ b₁ := fun h => hne (Subtype.ext (hA1.trans h.symm))
    simp only [dif_pos hA1, dif_neg hB1]
    by_cases hB2 : B.1 = b₂
    · simp only [dif_pos hB2]; dsimp only [col2]
      rw [if_neg (not_disjoint_iff_nonempty_inter.mpr (hA1 ▸ hB2 ▸ hinter))]; decide
    · simp only [dif_neg hB2]
      have hmem := hcT_pal ⟨B.1, mem_erase.mpr ⟨hB2, mem_erase.mpr ⟨hB1, B.2⟩⟩⟩
      intro heq; exact (mem_filter.mp hmem).2.1 heq.symm (by rw [inter_comm]; exact hA1 ▸ hinter)
  · by_cases hB1 : B.1 = b₁
    · simp only [dif_neg hA1, dif_pos hB1]
      by_cases hA2 : A.1 = b₂
      · simp only [dif_pos hA2]; dsimp only [col2]
        rw [if_neg (not_disjoint_iff_nonempty_inter.mpr (by rw [inter_comm]; exact hA2 ▸ hB1 ▸ hinter))]; decide
      · simp only [dif_neg hA2]
        have hmem := hcT_pal ⟨A.1, mem_erase.mpr ⟨hA2, mem_erase.mpr ⟨hA1, A.2⟩⟩⟩
        intro heq; exact (mem_filter.mp hmem).2.1 heq (hB1 ▸ hinter)
    · by_cases hA2 : A.1 = b₂
      · have hB2 : B.1 ≠ b₂ := fun h => hne (Subtype.ext (hA2.trans h.symm))
        simp only [dif_neg hA1, dif_pos hA2, dif_neg hB1, dif_neg hB2]
        have hmem := hcT_pal ⟨B.1, mem_erase.mpr ⟨hB2, mem_erase.mpr ⟨hB1, B.2⟩⟩⟩
        intro heq; exact (mem_filter.mp hmem).2.2 heq.symm (by rw [inter_comm]; exact hA2 ▸ hinter)
      · by_cases hB2 : B.1 = b₂
        · simp only [dif_neg hA1, dif_neg hA2, dif_neg hB1, dif_pos hB2]
          have hmem := hcT_pal ⟨A.1, mem_erase.mpr ⟨hA2, mem_erase.mpr ⟨hA1, A.2⟩⟩⟩
          intro heq; exact (mem_filter.mp hmem).2.2 heq (hB2 ▸ hinter)
        · simp only [dif_neg hA1, dif_neg hA2, dif_neg hB1, dif_neg hB2]
          exact hcT_prop ⟨A.1, mem_erase.mpr ⟨hA2, mem_erase.mpr ⟨hA1, A.2⟩⟩⟩
            ⟨B.1, mem_erase.mpr ⟨hB2, mem_erase.mpr ⟨hB1, B.2⟩⟩⟩
            (fun h => hne (Subtype.ext (congrArg (Subtype.val : ↑T3 → Block13) h))) hinter

private lemma acyclic_of_card_le_one (E : Finset Block13) (T : Finset (Fin 13)) (hT1 : T.card ≤ 1) :
    ∀ B, B ⊆ T → B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨x, hxB⟩
  have hB1 : B.card = 1 := by have := (card_le_card hBT).trans hT1; have := card_pos.mpr ⟨x, hxB⟩; omega
  have hBeq : B = {x} :=
    (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxB) (by rw [hB1, card_singleton])).symm
  refine ⟨x, hxB, ?_⟩
  have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x}} := fun e he => by
    have hxe := (mem_filter.mp he).2.1; have heB := (mem_filter.mp he).2.2
    exact mem_singleton.mpr (Subset.antisymm (hBeq ▸ heB) (singleton_subset_iff.mpr hxe))
  exact (card_le_card hsub).trans (by simp)

set_option maxHeartbeats 2400000 in
/-- Algebraic closure of `n = 13`, `n_4 = 2`, `12 ≤ |L_3| ≤ 13`, `Δ_{L_3} ≤ 3` via `hMcore`. -/
theorem absurd_of_n4_2_deg_le_3_ge12 (L : Finset Block13) (b₁ b₂ : Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter (fun b => 3 ≤ b.card), a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset Block13),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (hge12 : 12 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hle13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hother_le3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hdeg3 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3) :
    False := by
  set L3 := L.filter fun b => 3 ≤ b.card
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hb₁L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb₁L, by omega⟩
  have hb₂L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb₂L, by omega⟩
  have hother3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3 := fun b hb h1 h2 => by
    have ha := (mem_filter.mp hb).2; have hb' := hother_le3 b (mem_filter.mp hb).1 h1 h2; omega
  have hlin3 : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne
  let dL (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  have hsum_dL : ∑ v : Fin 13, dL v = 3 * L3.card + 2 := by
    have hsum_card : ∑ b ∈ L3, b.card = 3 * L3.card + 2 := by
      rw [← add_sum_erase L3 (fun b => b.card) hb₁L3, hb₁4]
      rw [← add_sum_erase (L3.erase b₁) (fun b => b.card) (mem_erase.mpr ⟨hb12.symm, hb₂L3⟩), hb₂4]
      have hrest : ∑ b ∈ (L3.erase b₁).erase b₂, b.card = 3 * (L3.card - 2) := by
        calc _ = ∑ _b ∈ (L3.erase b₁).erase b₂, 3 := sum_congr rfl fun b hb =>
                hother3 b (mem_of_mem_erase (mem_of_mem_erase hb)) (mem_erase.mp (mem_of_mem_erase hb)).1 (mem_erase.mp hb).1
          _ = 3 * ((L3.erase b₁).erase b₂).card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ = 3 * (L3.card - 2) := by
                rw [card_erase_of_mem (mem_erase.mpr ⟨hb12.symm, hb₂L3⟩), card_erase_of_mem hb₁L3]
                omega
      omega
    calc ∑ v : Fin 13, dL v = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => by dsimp only [dL]; rw [card_filter]
      _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := sum_comm
      _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← card_filter]; simp
      _ = 3 * L3.card + 2 := hsum_card
  have hsum_le39 : ∑ v : Fin 13, dL v ≤ 39 := by
    calc _ ≤ ∑ _v : Fin 13, 3 := sum_le_sum fun v _ => hdeg3 v
      _ = 39 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
  have hL3_12 : L3.card = 12 := by omega
  -- Exact d2 identity: d2(v) + 2*dL(v) + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) = 12
  have hd2_eq : ∀ v : Fin 13, d2 v + 2 * dL v + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) = 12 := by
    intro v
    let Lv := L.filter fun b => v ∈ b
    have hpw : (Lv : Set Block13).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne; refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Block13) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hcov_v : Lv.biUnion (fun b => b.erase v) = univ.erase v := by
      ext x; simp only [mem_biUnion, Lv, mem_filter, mem_erase, mem_univ, and_true]
      constructor; · rintro ⟨_, _, hxv, _⟩; exact hxv
      · intro hxv; obtain ⟨e, heL, hve, hxe⟩ := hcov v x hxv.symm; exact ⟨e, ⟨heL, hve⟩, hxv, hxe⟩
    have h12 : ∑ b ∈ Lv, (b.erase v).card = 12 := by
      rw [← card_biUnion hpw, hcov_v, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]
    let Lv2 := L.filter fun e => e.card = 2 ∧ v ∈ e
    let Lv3 := L3.filter fun b => v ∈ b
    have hLv_eq : Lv = Lv2 ∪ Lv3 := by
      ext b; simp only [Lv, Lv2, Lv3, L3, mem_union, mem_filter]
      constructor
      · rintro ⟨hbL, hvb⟩; have := hsize b hbL
        by_cases h2 : b.card = 2; exact Or.inl ⟨hbL, h2, hvb⟩; exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
      · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
    have hdisj : Disjoint Lv2 Lv3 := disjoint_left.mpr fun b h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp (mem_filter.mp h2).1).2; omega
    rw [hLv_eq, sum_union hdisj] at h12
    have hs2 : ∑ b ∈ Lv2, (b.erase v).card = d2 v := by
      calc _ = ∑ _b ∈ Lv2, 1 := sum_congr rfl fun b hb => by rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
        _ = d2 v := by simp [Lv2, d2]
    have hs3 : ∑ b ∈ Lv3, (b.erase v).card = 2 * dL v + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := by
      have hpt : ∀ b ∈ Lv3, (b.erase v).card = 2 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0) := fun b hb => by
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        by_cases h1 : b = b₁; · subst h1; simp [hb₁4, hb12]
        by_cases h2 : b = b₂; · subst h2; simp [hb₂4, hb12.symm]
        have := hother3 b (mem_filter.mp hb).1 h1 h2; simp [h1, h2, this]
      rw [sum_congr rfl hpt, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      have h1 : ∑ b ∈ Lv3, (if b = b₁ then 1 else 0) = if v ∈ b₁ then 1 else 0 := by
        rw [← card_filter]; by_cases hv1 : v ∈ b₁
        · rw [if_pos hv1]; have heq : Lv3.filter (fun b => b = b₁) = {b₁} := by
            ext b; simp [Lv3, mem_filter, mem_singleton]; exact fun h => h ▸ ⟨hb₁L3, hv1⟩
          rw [heq, card_singleton]
        · rw [if_neg hv1]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb h => hv1 (h ▸ (mem_filter.mp hb).2))
      have h2 : ∑ b ∈ Lv3, (if b = b₂ then 1 else 0) = if v ∈ b₂ then 1 else 0 := by
        rw [← card_filter]; by_cases hv2 : v ∈ b₂
        · rw [if_pos hv2]; have heq : Lv3.filter (fun b => b = b₂) = {b₂} := by
            ext b; simp [Lv3, mem_filter, mem_singleton]; exact fun h => h ▸ ⟨hb₂L3, hv2⟩
          rw [heq, card_singleton]
        · rw [if_neg hv2]; exact card_eq_zero.mpr (filter_eq_empty_iff.mpr fun b hb h => hv2 (h ▸ (mem_filter.mp hb).2))
      rw [h1, h2]
    omega
  obtain ⟨c3, hc3⟩ := exists_six_coloring_n4_2 L3 b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hother3 hlin3 hL3_12 hdeg3
  -- Unique vertex v0 with dL v0 = 2, all other 12 vertices have dL v = 3!
  have hdef_sum : ∑ v : Fin 13, (3 - dL v) = 1 := by
    have h1 : (∑ v : Fin 13, (3 - dL v)) + ∑ v : Fin 13, dL v = 39 := by
      calc _ = ∑ v : Fin 13, ((3 - dL v) + dL v) := sum_add_distrib.symm
        _ = ∑ _v : Fin 13, 3 := sum_congr rfl fun v _ => by have hle3 : dL v ≤ 3 := hdeg3 v; omega
        _ = 39 := by rw [sum_const, smul_eq_mul, card_univ, Fintype.card_fin]
    omega
  let H0 := univ.filter fun v : Fin 13 => dL v = 2
  have hH0_1 : H0.card = 1 := by
    have hpt : ∀ v : Fin 13, 3 - dL v = if v ∈ H0 then 1 else 0 := fun v => by
      have hle1 : 3 - dL v ≤ 1 :=
        (single_le_sum (f := fun w => 3 - dL w) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans (by omega)
      have hle3 : dL v ≤ 3 := hdeg3 v
      by_cases h2 : dL v = 2
      · simp [H0, h2]
      · have h3 : dL v = 3 := by omega
        simp [H0, h3]
    have h1 : ∑ v : Fin 13, (3 - dL v) = H0.card := by
      calc _ = ∑ v : Fin 13, if v ∈ H0 then 1 else 0 := sum_congr rfl fun v _ => hpt v
        _ = H0.card := by rw [← card_filter]; simp
    omega
  obtain ⟨v0, hH0_eq⟩ := card_eq_one.mp hH0_1
  have hv0_H0 : v0 ∈ H0 := hH0_eq ▸ mem_singleton_self v0
  have hv0_d2 : dL v0 = 2 := (mem_filter.mp hv0_H0).2
  have hother3_v : ∀ v : Fin 13, v ≠ v0 → dL v = 3 := fun v hne => by
    have hnot : v ∉ H0 := by rw [hH0_eq]; simp [hne]
    have hle1 : 3 - dL v ≤ 1 :=
      (single_le_sum (f := fun w => 3 - dL w) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans (by omega)
    have hne2 : dL v ≠ 2 := fun h => hnot (mem_filter.mpr ⟨mem_univ v, h⟩)
    have hle3 : dL v ≤ 3 := hdeg3 v; omega
  have hM2_sdiff_le : ∀ (N : Fin 6 → Finset Block13) (v : Fin 13) (E : Finset Block13),
      E ⊆ L.filter (fun e => e.card = 2 ∧ v ∈ e) → E ⊆ univ.biUnion N →
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card + E.card ≤ d2 v := by
    intro N v E hEL hEN
    have hsub : (M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N ⊆
        (L.filter fun e => e.card = 2 ∧ v ∈ e) \ E := fun e he =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨hML (mem_filter.mp (mem_sdiff.mp he).1).1,
        (mem_filter.mp (mem_sdiff.mp he).1).2⟩, fun heE => (mem_sdiff.mp he).2 (hEN heE)⟩
    have hc := card_le_card hsub; rw [card_sdiff_of_subset hEL] at hc
    have hELc : E.card ≤ d2 v := card_le_card hEL
    change ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card ≤ d2 v - E.card at hc; omega
  by_cases hv0_in : v0 ∈ b₁ ∨ v0 ∈ b₂
  · -- d2 v0 <= 7 -> N = empty works directly!
    apply hnoMAF
    refine ⟨6, c3, fun _ => ∅, hc3, fun _ _ h => (notMem_empty _ h).elim, fun _ _ h => (notMem_empty _ h).elim, ?_, ?_⟩
    · intro v
      have hle := hM2_sdiff_le (fun _ => ∅) v ∅ (empty_subset _) (empty_subset _)
      simp at hle
      by_cases hv : v = v0
      · rw [hv] at hle ⊢; have := hd2_eq v0; rcases hv0_in with h | h <;> (split_ifs at this <;> omega)
      · have := hother3_v v hv; have := hd2_eq v; split_ifs at this <;> omega
    · have hT_sub : (univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion (fun _ : Fin 6 => (∅ : Finset Block13))).card = 13) ⊆ {v0} := by
        intro v hv; have h13 := (mem_filter.mp hv).2
        by_contra hne; have hvne : v ≠ v0 := fun h => hne (mem_singleton.mpr h)
        have hle := hM2_sdiff_le (fun _ => ∅) v ∅ (empty_subset _) (empty_subset _)
        have := hother3_v v hvne; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
      exact acyclic_of_card_le_one _ _ ((card_le_card hT_sub).trans (by simp))
  · -- v0 ∉ b₁ ∪ b₂ -> d2 v0 = 8, pick ONE edge {v0, w0} in one free color!
    push Not at hv0_in
    let S (col : Fin 6) := (L3.attach.filter fun A => c3 A = col).biUnion fun A => A.1
    have hS_cnt : ∀ v : Fin 13, (univ.filter fun col : Fin 6 => v ∈ S col).card = dL v := by
      intro v
      refine card_bij (fun col hcol => (Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).1) ?_ ?_ ?_
      · intro col hcol
        have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol).2)
        exact mem_filter.mpr ⟨(Classical.choose (mem_biUnion.mp (mem_filter.mp hcol).2)).2, hspec.2⟩
      · intro c1 h1 c2 h2 heq
        have s1 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h1).2)
        have s2 := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp h2).2)
        have hAeq : Classical.choose (mem_biUnion.mp (mem_filter.mp h1).2) =
            Classical.choose (mem_biUnion.mp (mem_filter.mp h2).2) := Subtype.ext heq
        rw [← (mem_filter.mp s1.1).2, ← (mem_filter.mp s2.1).2, hAeq]
      · intro b hb
        have hbL3 := (mem_filter.mp hb).1; have hvb := (mem_filter.mp hb).2
        let col := c3 ⟨b, hbL3⟩
        have hvS : v ∈ S col := mem_biUnion.mpr ⟨⟨b, hbL3⟩, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvb⟩
        have hcol_mem : col ∈ univ.filter (fun c : Fin 6 => v ∈ S c) := mem_filter.mpr ⟨mem_univ col, hvS⟩
        refine ⟨col, hcol_mem, ?_⟩
        set A := Classical.choose (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
        have hspec := Classical.choose_spec (mem_biUnion.mp (mem_filter.mp hcol_mem).2)
        by_contra hne
        exact hc3 A ⟨b, hbL3⟩ (fun h => hne (congrArg Subtype.val h)) ⟨v, mem_inter.mpr ⟨hspec.2, hvb⟩⟩ (mem_filter.mp hspec.1).2
    let Cf := univ.filter fun col : Fin 6 => v0 ∉ S col
    have hCf_4 : Cf.card = 4 := by
      have h1 : Cf.card + (univ.filter fun col : Fin 6 => v0 ∈ S col).card = 6 := by
        have hd : Disjoint Cf (univ.filter fun col : Fin 6 => v0 ∈ S col) :=
          disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
        rw [← card_union_of_disjoint hd]
        have hu : Cf ∪ (univ.filter fun col : Fin 6 => v0 ∈ S col) = univ := by
          ext c; simp only [Cf, mem_union, mem_filter, mem_univ, true_and, iff_true]; exact em' _
        rw [hu, card_univ, Fintype.card_fin]
      rw [hS_cnt v0, hv0_d2] at h1; omega
    let G2N := (univ.erase v0).filter fun w => ({v0, w} : Block13) ∈ L
    have hG2N_8 : G2N.card = 8 := by
      have hd2_8 : d2 v0 = 8 := by have := hd2_eq v0; rw [if_neg hv0_in.1, if_neg hv0_in.2] at this; omega
      have hbij : G2N.card = d2 v0 := by
        refine card_bij (fun w _ => ({v0, w} : Block13)) ?_ ?_ ?_
        · intro w hw; exact mem_filter.mpr ⟨(mem_filter.mp hw).2, card_pair (mem_erase.mp (mem_filter.mp hw).1).1.symm, mem_insert_self v0 _⟩
        · intro w1 h1 w2 h2 heq
          have hm : w1 ∈ ({v0, w2} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self w1)
          rcases mem_insert.mp hm with rfl | h; exact ((mem_erase.mp (mem_filter.mp h1).1).1 rfl).elim; exact mem_singleton.mp h
        · intro e he; obtain ⟨heL, he2, hv0e⟩ := mem_filter.mp he
          obtain ⟨w, hw_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hv0e, he2] : (e.erase v0).card = 1)
          have hwm := hw_eq ▸ mem_singleton_self w
          have he_eq : ({v0, w} : Block13) = e := by
            ext z; simp only [mem_insert, mem_singleton]
            constructor; · rintro (rfl | rfl); exact hv0e; exact (mem_erase.mp hwm).2
            · intro hz; by_cases h : z = v0; exact Or.inl h; exact Or.inr (mem_singleton.mp (hw_eq ▸ mem_erase.mpr ⟨h, hz⟩))
          exact ⟨w, mem_filter.mpr ⟨mem_erase.mpr ⟨(mem_erase.mp hwm).1, mem_univ w⟩, he_eq.symm ▸ heL⟩, he_eq⟩
      omega
    obtain ⟨w0, hw0G⟩ := card_pos.mp (by omega : 0 < G2N.card)
    have hex_c0 : (Cf.filter fun col => w0 ∉ S col).Nonempty := card_pos.mp (by
      have h1 : (Cf.filter fun col => w0 ∉ S col).card + (Cf.filter fun col => w0 ∈ S col).card = Cf.card := by
        have hd : Disjoint (Cf.filter fun col => w0 ∉ S col) (Cf.filter fun col => w0 ∈ S col) :=
          disjoint_left.mpr fun c h1 h2 => (mem_filter.mp h1).2 (mem_filter.mp h2).2
        rw [← card_union_of_disjoint hd]
        congr 1; ext c; simp only [mem_union, mem_filter]; tauto
      have h2 : (Cf.filter fun col => w0 ∈ S col).card ≤ 3 :=
        (card_le_card (filter_subset_filter _ (subset_univ _))).trans ((hS_cnt w0).le.trans (hdeg3 w0))
      omega)
    obtain ⟨c0, hc0⟩ := hex_c0
    have hc0Cf := (mem_filter.mp hc0).1; have hw0_notS := (mem_filter.mp hc0).2
    have hw0_ne : w0 ≠ v0 := (mem_erase.mp (mem_filter.mp hw0G).1).1
    let N : Fin 6 → Finset Block13 := fun col => if col = c0 then {({v0, w0} : Block13)} else ∅
    apply hnoMAF
    refine ⟨6, c3, N, hc3, ?_, ?_, ?_, ?_⟩
    · intro col e1 h1 e2 h2 hne; dsimp only [N] at h1 h2; split_ifs at h1 h2
      · rw [mem_singleton.mp h1, mem_singleton.mp h2] at hne; exact (hne rfl).elim
      · exact (notMem_empty _ h1).elim
    · intro A e he
      have he_disj : Disjoint (S (c3 A)) e := by
        dsimp only [N] at he; split_ifs at he with hc
        · rw [hc, mem_singleton.mp he]; refine disjoint_right.mpr fun x hx hxS => ?_
          rcases mem_insert.mp hx with rfl | h; exact (mem_filter.mp hc0Cf).2 hxS; exact hw0_notS (mem_singleton.mp h ▸ hxS)
        · exact (notMem_empty _ he).elim
      exact disjoint_left.mpr fun v hvA hve =>
        disjoint_left.mp he_disj (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hvA⟩) hve
    · intro v
      by_cases hv : v = v0
      · rw [hv]
        have hEL : ({({v0, w0} : Block13)} : Finset Block13) ⊆ L.filter (fun e => e.card = 2 ∧ v0 ∈ e) :=
          singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_filter.mp hw0G).2, card_pair hw0_ne.symm, mem_insert_self v0 _⟩)
        have hEN : ({({v0, w0} : Block13)} : Finset Block13) ⊆ univ.biUnion N :=
          singleton_subset_iff.mpr (mem_biUnion.mpr ⟨c0, mem_univ _, by simp [N]⟩)
        have hle := hM2_sdiff_le N v0 _ hEL hEN
        have := hd2_eq v0; rw [if_neg hv0_in.1, if_neg hv0_in.2] at this; rw [card_singleton] at hle; omega
      · have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3_v v hv; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
    · have hT_sub : (univ.filter fun v : Fin 13 =>
          6 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ univ.biUnion N).card = 13) ⊆ {v0} := by
        intro v hv; have h13 := (mem_filter.mp hv).2
        by_contra hne; have hvne : v ≠ v0 := fun h => hne (mem_singleton.mpr h)
        have hle := hM2_sdiff_le N v ∅ (empty_subset _) (empty_subset _)
        have := hother3_v v hvne; have := hd2_eq v; simp at hle; split_ifs at this <;> omega
      exact acyclic_of_card_le_one _ _ ((card_le_card hT_sub).trans (by simp))

end E19H42TwoFours

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 6`, `hMcore`. -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 5` (and `∀ v, d_{L_3}(v) ≤ 5`), `hMcore`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, `n_4 = 2`, `Δ_{L_3} = 4` (and `∀ v, d_{L_3}(v) ≤ 4`), `hMcore`. -/
def H3 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 13 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H4: `n = 13`, `n_4 = 2`, `Δ_{L_3} ≤ 3` and `9 ≤ |L_3| ≤ 11`, `hMcore`. -/
def H4 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
    (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
    ¬ ∃ (k : ℕ) (c3 : ↑L3 → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
      (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
      ∀ B, B ⊆ Finset.univ.filter (fun v =>
          k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
        B.Nonempty →
        ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
          fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) →
  9 ≤ L3.card → L3.card ≤ 11 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 L L3 hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4
  obtain ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hother_le3⟩ := hex4
  have hd_le6 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 6 := by
    intro v
    let Sv := L3.filter fun b => v ∈ b
    have hpw : (Sv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
      intro a ha b hb hne
      refine disjoint_left.mpr fun x hxa hxb => ?_
      have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp (mem_filter.mp ha).1).1
        b (mem_filter.mp (mem_filter.mp hb).1).1 hne)
      rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
    have hsub : Sv.biUnion (fun b => b.erase v) ⊆ univ.erase v := fun x hx => by
      obtain ⟨b, _, hxb⟩ := mem_biUnion.mp hx; exact mem_erase.mpr ⟨(mem_erase.mp hxb).1, mem_univ x⟩
    have hc := card_le_card hsub
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    have h2Sv : 2 * Sv.card ≤ ∑ b ∈ Sv, (b.erase v).card := by
      calc 2 * Sv.card = ∑ _b ∈ Sv, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ b ∈ Sv, (b.erase v).card := sum_le_sum fun b hb => by
              have h1 := (mem_filter.mp (mem_filter.mp hb).1).2
              rw [card_erase_of_mem (mem_filter.mp hb).2]; omega
    change Sv.card ≤ 6; omega
  have hex4' : ∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
      ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3 := ⟨b₁, hb₁L, b₂, hb₂L, hb12, hb₁4, hb₂4, hother_le3⟩
  by_cases h6 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 6
  · exact h1 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4' h6
  · have hd_le5 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 5 := fun v => by
      have := hd_le6 v; have : (L3.filter fun b => v ∈ b).card ≠ 6 := fun h => h6 ⟨v, h⟩; omega
    by_cases h5 : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 5
    · exact h2 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4' h5 hd_le5
    · have hd_le4 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 4 := fun v => by
        have := hd_le5 v; have : (L3.filter fun b => v ∈ b).card ≠ 5 := fun h => h5 ⟨v, h⟩; omega
      by_cases h4' : ∃ v : Fin 13, (L3.filter fun b => v ∈ b).card = 4
      · exact h3 L hsize hlin hcov hMcore hge9 hle13 hLlo hLhi hW12 hex4' h4' hd_le4
      · have hd_le3 : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3 := fun v => by
          have := hd_le4 v; have : (L3.filter fun b => v ∈ b).card ≠ 4 := fun h => h4' ⟨v, h⟩; omega
        by_cases h11 : L3.card ≤ 11
        · exact h4 L hsize hlin hcov hMcore hge9 h11 hLlo hLhi hW12 hex4' hd_le3
        · exact (E19H42TwoFours.absurd_of_n4_2_deg_le_3_ge12 L b₁ b₂ hsize hlin hcov hMcore
            (by change 12 ≤ L3.card; omega) hle13 hb₁L hb₂L hb12 hb₁4 hb₂4 hother_le3 hd_le3).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1
