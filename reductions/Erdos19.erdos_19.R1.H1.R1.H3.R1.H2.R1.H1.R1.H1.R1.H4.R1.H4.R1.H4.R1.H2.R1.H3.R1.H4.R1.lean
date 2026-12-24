import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H4.R1`

Regime: `n = 13`, two 4-blocks `b₁, b₂`, `9 ≤ |L_3| ≤ 11`, `12 ≤ |W|`, max degree `≤ 3`.

Provides the shared solo-4-block `k = 7` maximal-absorption closer (`close_of_k7_solo_bstar`),
balanced 7-coloring (`exists_solo7_bal`), dynamic-future staircase engine (`close_of_schedule`),
and 6-tier lexicographic optimal schedule existence + move/swap lemmas (`exists_opt_schedule`,
`move1_big_E4_E5`, `swap_big_E4_E5`, `swap_big_small_E4_absurd`), and splits `|L_3| ∈ {9, 10, 11}`
into three sub-cases:
- `H1`: `|L_3| = 11` (`n_3 = 9` triples);
- `H2`: `|L_3| = 10` (`n_3 = 8` triples);
- `H3`: `|L_3| = 9` (`n_3 = 7` triples).
-/

namespace E19H42TwoFoursH4

open Finset
open scoped Classical

/-- Pair-degree identity for two distinct 4-blocks `b₁, b₂` and all other blocks of size at most 3. -/
lemma deg_eq_12_n4_two (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₂L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : Finset (Fin 13)) ⊆ a ∩ b :=
      insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
    have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hne)
    rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
  have hcov_u : Bv.biUnion (fun b => b.erase v) = univ.erase v := by
    ext x
    simp only [mem_biUnion, Bv, mem_filter, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨_, _, hne, _⟩; exact hne
    · intro hne
      obtain ⟨e, heL, hve, hxe⟩ := hcov v x hne.symm
      exact ⟨e, ⟨heL, hve⟩, hne, hxe⟩
  have h12 : ∑ b ∈ Bv, (b.erase v).card = 12 := by
    have hc := congrArg Finset.card hcov_u
    rw [card_biUnion hpw, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin] at hc
    exact hc
  let B2 := L.filter fun e => e.card = 2 ∧ v ∈ e
  let B3 := (L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b
  have hdisj : Disjoint B2 B3 := disjoint_left.mpr fun b h2 h3 => by
    have := (mem_filter.mp h2).2.1
    have := (mem_filter.mp (mem_filter.mp h3).1).2
    omega
  have hunion : Bv = B2 ∪ B3 := by
    ext b; simp only [Bv, B2, B3, mem_filter, mem_union]
    constructor
    · rintro ⟨hbL, hvb⟩
      have h2 := hsize b hbL
      by_cases hc : b.card = 2
      · exact Or.inl ⟨hbL, hc, hvb⟩
      · exact Or.inr ⟨⟨hbL, by omega⟩, hvb⟩
    · rintro (⟨hbL, _, hvb⟩ | ⟨⟨hbL, _⟩, hvb⟩) <;> exact ⟨hbL, hvb⟩
  rw [hunion, sum_union hdisj] at h12
  have hs2 : ∑ b ∈ B2, (b.erase v).card = B2.card := by
    calc _ = ∑ _b ∈ B2, 1 := sum_congr rfl fun b hb => by
            rw [card_erase_of_mem (mem_filter.mp hb).2.2, (mem_filter.mp hb).2.1]
      _ = B2.card := by simp
  have hs3 : ∑ b ∈ B3, (b.erase v).card =
      2 * B3.card + (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := by
    have hstep : ∑ b ∈ B3, (b.erase v).card =
        ∑ b ∈ B3, ((2 + if b = b₁ then 1 else 0) + if b = b₂ then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        by_cases h1 : b = b₁
        · rw [if_pos h1, if_neg (h1.symm ▸ hb12), h1, hb₁4]
        · by_cases h2 : b = b₂
          · rw [if_neg h1, if_pos h2, h2, hb₂4]
          · rw [if_neg h1, if_neg h2]; have hle := hb3 b hbL h1 h2; omega
    rw [hstep, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm,
        sum_ite_eq' B3 b₁ (fun _ => 1), sum_ite_eq' B3 b₂ (fun _ => 1)]
    have hiff1 : b₁ ∈ B3 ↔ v ∈ b₁ := by
      simp only [B3, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨⟨hb₁L, by omega⟩, h⟩⟩
    have hiff2 : b₂ ∈ B3 ↔ v ∈ b₂ := by
      simp only [B3, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨⟨hb₂L, by omega⟩, h⟩⟩
    by_cases hv1 : v ∈ b₁ <;> by_cases hv2 : v ∈ b₂ <;> simp [hiff1, hiff2, hv1, hv2]
  rw [hs2, hs3] at h12
  change B2.card + 2 * B3.card + _ + _ = 12
  omega

/-- Star acyclicity: if every edge of `E` inside `T` contains `s`, then `T` is acyclic. -/
lemma star_acyclic (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2)
    (T : Finset (Fin 13)) (s : Fin 13)
    (hstar : ∀ e ∈ E, e ⊆ T → s ∈ e) :
    ∀ B ⊆ T, B.Nonempty → ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  intro B hBT ⟨y, hyB⟩
  by_cases hex : ∃ x ∈ B, x ≠ s
  · obtain ⟨x, hxB, hxs⟩ := hex
    refine ⟨x, hxB, ?_⟩
    have hsub : (E.filter fun e => x ∈ e ∧ e ⊆ B) ⊆ {{x, s}} := by
      intro e he
      obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
      have hse : s ∈ e := hstar e heE (heB.trans hBT)
      exact mem_singleton.mpr (eq_of_subset_of_card_le
        (insert_subset hxe (singleton_subset_iff.mpr hse))
        (by rw [card_pair hxs, hE2 e heE])).symm
    exact (card_le_card hsub).trans (by simp)
  · push Not at hex
    refine ⟨y, hyB, ?_⟩
    have hB1 : B.card ≤ 1 :=
      (card_le_card (show B ⊆ {s} from fun z hz => mem_singleton.mpr (hex z hz))).trans (by simp)
    have h0 : (E.filter fun e => y ∈ e ∧ e ⊆ B).card = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro e he
      have := (card_le_card (mem_filter.mp he).2.2).trans hB1
      rw [hE2 e (mem_filter.mp he).1] at this; omega
    omega

set_option maxHeartbeats 1600000 in
/-- Close `hMcore` from a 7-colouring with `bstar` alone in colour `6` and a family `N0` of matchings
(colour `6` unused) that leaves at most `6` residual pairs at every point with `d_{L_3} ≤ 2`,
and at most `5` at such points of `bstar` other than `s`. -/
theorem close_of_k7_solo_bstar (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (bstar bother : Finset (Fin 13)) (hbstarL : bstar ∈ L) (hbotherL : bother ∈ L)
    (hbbne : bstar ≠ bother) (hbstar4 : bstar.card = 4) (hbother4 : bother.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L.filter fun b => 3 ≤ b.card, a ∈ M) ∧
      (∀ a ∈ M, 13 ≤ ((M.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k) (N : Fin k → Finset (Finset (Fin 13))),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        (∀ c, ∀ e₁ ∈ N c, ∀ e₂ ∈ N c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ A e, e ∈ N (c3 A) → Disjoint A.1 e) ∧
        (∀ v, k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ 13) ∧
        ∀ B, B ⊆ Finset.univ.filter (fun v =>
            k + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13) →
          B.Nonempty →
          ∃ x ∈ B, (((M.filter fun e => e.card = 2) \ Finset.univ.biUnion N).filter
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = 6 → A.1 = bstar)
    (N0 : Fin 7 → Finset (Finset (Fin 13)))
    (hN0_sub : ∀ c, N0 c ⊆ L.filter fun e => e.card = 2)
    (hN0_match : ∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hN0_disjB : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), ∀ e ∈ N0 (c3 A), Disjoint A.1 e)
    (hN0_pdisj : ∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂))
    (hN0_6 : N0 6 = ∅)
    (s : Fin 13)
    (hP6 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6)
    (hP5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
      v ∈ bstar →
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let L2 := L.filter fun e => e.card = 2
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let rem (F : Fin 7 → Finset (Finset (Fin 13))) (v : Fin 13) : ℕ :=
    ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion F).card
  let Valid (F : Fin 7 → Finset (Finset (Fin 13))) : Prop :=
    (∀ c, F c ⊆ L2) ∧
    (∀ c, ∀ e₁ ∈ F c, ∀ e₂ ∈ F c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
    (∀ A : ↑L3, ∀ e ∈ F (c3 A), Disjoint A.1 e) ∧
    (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (F c₁) (F c₂)) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → rem F v ≤ rem N0 v) ∧
    (∀ v : Fin 13, d3 v ≤ 2 → v ∉ bstar → (∃ e ∈ F 6, v ∈ e) → rem F v ≤ 5)
  have hL2_le78 : L2.card ≤ 78 := by
    have hsub : L2 ⊆ (univ : Finset (Fin 13)).powersetCard 2 := fun e he =>
      mem_powersetCard.mpr ⟨subset_univ e, (mem_filter.mp he).2⟩
    exact (card_le_card hsub).trans (by rw [card_powersetCard, card_univ, Fintype.card_fin]; decide)
  have hV0 : Valid N0 := ⟨hN0_sub, hN0_match, hN0_disjB, hN0_pdisj, fun _ _ => le_rfl,
    fun v _ _ ⟨e, he, _⟩ => by rw [hN0_6] at he; exact absurd he (notMem_empty e)⟩
  let Q (m : ℕ) : Prop := ∃ F, Valid F ∧ 78 - (Finset.univ.biUnion F).card = m
  have hQex : ∃ m, Q m := ⟨78 - (Finset.univ.biUnion N0).card, N0, hV0, rfl⟩
  obtain ⟨N, hVN, hNkey⟩ := Nat.find_spec hQex
  have hNmax : ∀ F, Valid F → (Finset.univ.biUnion F).card ≤ (Finset.univ.biUnion N).card := by
    intro F hVF
    have hF78 : (Finset.univ.biUnion F).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVF.1 c)).trans hL2_le78
    have hN78 : (Finset.univ.biUnion N).card ≤ 78 :=
      (card_le_card (biUnion_subset.mpr fun c _ => hVN.1 c)).trans hL2_le78
    have hle : 78 - (Finset.univ.biUnion N).card ≤ 78 - (Finset.univ.biUnion F).card := by
      rw [hNkey]; exact Nat.find_min' hQex ⟨F, hVF, rfl⟩
    omega
  obtain ⟨hN_sub, hN_match, hN_disjB, hN_pdisj, hN_P, hN_6⟩ := hVN
  have hdegv : ∀ v : Fin 13,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v +
        (if v ∈ bstar then 1 else 0) + (if v ∈ bother then 1 else 0) = 12 :=
    fun v => deg_eq_12_n4_two L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4 hb3 v
  have hrem_le : ∀ v : Fin 13, rem N v ≤ (L.filter fun e => e.card = 2 ∧ v ∈ e).card :=
    fun v => card_le_card sdiff_subset
  have hrem_le6 : ∀ v : Fin 13, rem N v ≤ 6 := fun v => by
    by_cases hv : d3 v ≤ 2
    · exact (hN_P v hv).trans (hP6 v hv)
    · have h12 := hdegv v
      have hle := hrem_le v
      have hd := hdeg v
      change d3 v ≤ 3 at hd
      split_ifs at h12 <;> omega
  have hfree : ∀ x : Fin 13, rem N x = 6 → x ≠ s → x ∉ bstar ∧ ∀ e' ∈ N 6, x ∉ e' := by
    intro x hx6 hxs
    have h12 := hdegv x
    have hle := hrem_le x
    have hd := hdeg x
    change d3 x ≤ 3 at hd
    have hxb : x ∉ bstar := by
      intro hxb
      rw [if_pos hxb] at h12
      by_cases hd2 : d3 x ≤ 2
      · have := (hN_P x hd2).trans (hP5 x hd2 hxs hxb)
        change rem N x ≤ 5 at this
        omega
      · split_ifs at h12 <;> omega
    refine ⟨hxb, fun e' he' hxe' => ?_⟩
    rw [if_neg hxb] at h12
    by_cases hd2 : d3 x ≤ 2
    · have := hN_6 x hd2 hxb ⟨e', he', hxe'⟩
      omega
    · have he'L2 := mem_filter.mp (hN_sub 6 he')
      have hmem : e' ∈ (L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ Finset.univ.biUnion N :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨he'L2.1, he'L2.2, hxe'⟩,
          mem_biUnion.mpr ⟨6, mem_univ _, he'⟩⟩
      have hpos : 0 < ((L.filter fun e => e.card = 2 ∧ x ∈ e) ∩ Finset.univ.biUnion N).card :=
        card_pos.mpr ⟨e', hmem⟩
      have hsp := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ x ∈ e)
        (Finset.univ.biUnion N)
      change rem N x + _ = _ at hsp
      split_ifs at h12 <;> omega
  have hstar_L : ∀ e ∈ L2 \ Finset.univ.biUnion N,
      e ⊆ Finset.univ.filter (fun v : Fin 13 => rem N v = 6) → s ∈ e := by
    intro e he hesub
    by_contra hsnot
    obtain ⟨heL2, henotN⟩ := mem_sdiff.mp he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.mp (mem_filter.mp heL2).2
    have hu6 : rem N u = 6 := (mem_filter.mp (hesub (mem_insert_self u {w}))).2
    have hw6 : rem N w = 6 := (mem_filter.mp (hesub (mem_insert_of_mem (mem_singleton_self w)))).2
    have hus : u ≠ s := fun h => hsnot (h ▸ mem_insert_self u {w})
    have hws : w ≠ s := fun h => hsnot (h ▸ mem_insert_of_mem (mem_singleton_self w))
    obtain ⟨hub, huE⟩ := hfree u hu6 hus
    obtain ⟨hwb, hwE⟩ := hfree w hw6 hws
    let N' : Fin 7 → Finset (Finset (Fin 13)) := fun c =>
      if c = 6 then insert ({u, w} : Finset (Fin 13)) (N 6) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : Finset (Fin 13)) (Finset.univ.biUnion N) := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_insert, N']
      constructor
      · rintro ⟨c, hc⟩; split_ifs at hc with h
        · rcases mem_insert.mp hc with rfl | hc'
          · exact Or.inl rfl
          · exact Or.inr ⟨6, hc'⟩
        · exact Or.inr ⟨c, hc⟩
      · rintro (rfl | ⟨c, hc⟩)
        · exact ⟨6, by simp⟩
        · by_cases h : c = 6
          · subst h; exact ⟨6, by simp [hc]⟩
          · exact ⟨c, by simp [h, hc]⟩
    have hremN' : ∀ v : Fin 13, rem N' v ≤ rem N v := fun v => by
      have hsub : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' ⊆
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N := by
        rw [hbi']; exact sdiff_subset_sdiff Subset.rfl (subset_insert _ _)
      exact card_le_card hsub
    have hrem5 : ∀ v : Fin 13, v ∈ ({u, w} : Finset (Fin 13)) → rem N v = 6 → rem N' v ≤ 5 := by
      intro v hv hv6
      have hmem : ({u, w} : Finset (Fin 13)) ∈
          (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N :=
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hv⟩, henotN⟩
      have heq : (L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N' =
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).erase {u, w} := by
        rw [hbi', sdiff_insert]
      change ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N').card ≤ 5
      rw [heq, card_erase_of_mem hmem]
      change rem N v - 1 ≤ 5
      omega
    have hVN' : Valid N' := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro c; dsimp only [N']; split_ifs with h
        · exact insert_subset heL2 (hN_sub 6)
        · exact hN_sub c
      · intro c e₁ h1 e₂ h2 hne; dsimp only [N'] at h1 h2; split_ifs at h1 h2 with h
        · rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact disjoint_left.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact huE e₂ h2' hxe
              · exact hwE e₂ h2' hxe
          · exact disjoint_right.mpr fun x hx hxe => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact huE e₁ h1' hxe
              · exact hwE e₁ h1' hxe
          · exact hN_match 6 e₁ h1' e₂ h2' hne
        · exact hN_match c e₁ h1 e₂ h2 hne
      · intro A e he; dsimp only [N'] at he; split_ifs at he with h
        · rcases mem_insert.mp he with rfl | he'
          · rw [hc6 A h]
            exact disjoint_right.mpr fun x hx hxA => by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl
              · exact hub hxA
              · exact hwb hxA
          · exact hN_disjB A e (h ▸ he')
        · exact hN_disjB A e he
      · intro c₁ c₂ hne; dsimp only [N']; split_ifs with h1 h2 h3
        · exact absurd (h1.trans h2.symm) hne
        · subst h1
          exact disjoint_insert_left.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₂, mem_univ _, h⟩), hN_pdisj 6 c₂ hne⟩
        · subst h3
          exact disjoint_insert_right.mpr
            ⟨fun h => henotN (mem_biUnion.mpr ⟨c₁, mem_univ _, h⟩), hN_pdisj c₁ 6 hne⟩
        · exact hN_pdisj c₁ c₂ hne
      · intro v hv
        exact (hremN' v).trans (hN_P v hv)
      · rintro v hv hvb ⟨e', he', hve'⟩
        have he'' : e' ∈ insert ({u, w} : Finset (Fin 13)) (N 6) := by
          simpa [N'] using he'
        rcases mem_insert.mp he'' with rfl | he6
        · have hv6 : rem N v = 6 := by
            simp only [mem_insert, mem_singleton] at hve'
            rcases hve' with rfl | rfl
            · exact hu6
            · exact hw6
          exact hrem5 v hve' hv6
        · exact (hremN' v).trans (hN_6 v hv hvb ⟨e', he6, hve'⟩)
    have hle := hNmax N' hVN'
    rw [hbi', card_insert_of_notMem henotN] at hle
    omega
  obtain ⟨M, hML, _, _, hnoMAF⟩ := hMcore
  have hM_le : ∀ v : Fin 13,
      ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card ≤ rem N v := fun v =>
    card_le_card (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl)
  apply hnoMAF
  refine ⟨7, c3, N, hc3, hN_match, hN_disjB, fun v => ?_, ?_⟩
  · have := hM_le v; have := hrem_le6 v; omega
  · let TM := Finset.univ.filter fun v : Fin 13 =>
      7 + ((M.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N).card = 13
    have hTM_sub : TM ⊆ Finset.univ.filter fun v : Fin 13 => rem N v = 6 := fun v hv => by
      have h13 := (mem_filter.mp hv).2
      have := hM_le v; have := hrem_le6 v
      exact mem_filter.mpr ⟨mem_univ v, by omega⟩
    exact star_acyclic _ (fun e he => (mem_filter.mp (mem_sdiff.mp he).1).2) TM s fun e he heTM =>
      hstar_L e (sdiff_subset_sdiff (filter_subset_filter _ hML) Subset.rfl he) (heTM.trans hTM_sub)

/- Step 1: Balanced 7-coloring via `OptMCVC.tutte_involution_cover` -/

/-- Any 7-clique `K ⊆ L_3` (pairwise intersecting blocks) saturates 7 vertices (`d_K(v) = 3`),
and contains `b₁` or `b₂` (since `|b₁ ∪ b₂| ≥ 7 > 13 - 7`). -/
lemma clique7_sat_disjoint (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hb₂L3 : b₂ ∈ L3)
    (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (K : Finset (Finset (Fin 13))) (hKL3 : K ⊆ L3) (hK7 : K.card = 7)
    (hKint : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty) :
    (Finset.univ.filter fun v : Fin 13 => (K.filter fun b => v ∈ b).card = 3).card = 7 ∧
    (b₁ ∈ K ∨ b₂ ∈ K) := by
  let dK (v : Fin 13) : ℕ := (K.filter fun b => v ∈ b).card
  have hdK_le3 : ∀ v : Fin 13, dK v ≤ 3 := fun v =>
    (card_le_card (filter_subset_filter _ hKL3)).trans (hdeg v)
  -- Double-count ordered pairs (a, b) of distinct blocks in K: each pair shares exactly 1 vertex!
  have hpair_sum : ∑ v : Fin 13, dK v * (dK v - 1) = 42 := by
    have h1 : ∀ v : Fin 13, dK v * (dK v - 1) =
        ∑ a ∈ K, ∑ b ∈ K.erase a, if v ∈ a ∧ v ∈ b then 1 else 0 := fun v => by
      have hL : ∑ a ∈ K, ∑ b ∈ K.erase a, (if v ∈ a ∧ v ∈ b then (1 : ℕ) else 0) =
          ∑ a ∈ K, if v ∈ a then ((K.erase a).filter fun b => v ∈ b).card else 0 := by
        refine sum_congr rfl fun a _ => ?_
        by_cases hva : v ∈ a
        · simp only [hva, true_and, if_true, ← sum_filter, sum_const, smul_eq_mul, mul_one]
        · simp [hva]
      rw [hL, ← sum_filter]
      have hterm : ∀ a ∈ K.filter fun b => v ∈ b, ((K.erase a).filter fun b => v ∈ b).card = dK v - 1 := by
        intro a ha
        have hmem : a ∈ K.filter fun b => v ∈ b := ha
        rw [← card_erase_of_mem hmem]
        congr 1; ext b; simp [mem_erase, mem_filter]; tauto
      rw [sum_congr rfl hterm, sum_const, smul_eq_mul]
    calc ∑ v : Fin 13, dK v * (dK v - 1)
        = ∑ v : Fin 13, ∑ a ∈ K, ∑ b ∈ K.erase a, if v ∈ a ∧ v ∈ b then 1 else 0 :=
          sum_congr rfl fun v _ => h1 v
      _ = ∑ a ∈ K, ∑ v : Fin 13, ∑ b ∈ K.erase a, if v ∈ a ∧ v ∈ b then 1 else 0 := sum_comm
      _ = ∑ a ∈ K, ∑ b ∈ K.erase a, ∑ v : Fin 13, if v ∈ a ∧ v ∈ b then 1 else 0 :=
          sum_congr rfl fun _ _ => sum_comm
      _ = ∑ a ∈ K, ∑ b ∈ K.erase a, (a ∩ b).card := by
          refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          congr 1; ext v; simp [mem_inter]
      _ = ∑ a ∈ K, ∑ _b ∈ K.erase a, 1 := by
          refine sum_congr rfl fun a ha => sum_congr rfl fun b hb => ?_
          have hne := (mem_erase.mp hb).1
          have hbK := (mem_erase.mp hb).2
          have hge := card_pos.mpr (hKint a ha b hbK hne.symm)
          have hle := hlin a (hKL3 ha) b (hKL3 hbK) hne.symm
          omega
      _ = 42 := by
          have hs : ∀ a ∈ K, ∑ _b ∈ K.erase a, (1 : ℕ) = 6 := fun a ha => by
            rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem ha, hK7]
          rw [sum_congr rfl hs, sum_const, smul_eq_mul, hK7]
  -- Sum of block sizes in K is 21 + |K ∩ {b₁, b₂}| ≤ 23.
  have hsum_dK : ∑ v : Fin 13, dK v = ∑ b ∈ K, b.card := by
    trans ∑ v : Fin 13, ∑ b ∈ K, if v ∈ b then 1 else 0
    · refine sum_congr rfl fun v _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    · rw [sum_comm]
      refine sum_congr rfl fun b _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1; ext v; simp
  have hsum_le : ∑ b ∈ K, b.card = 21 + (if b₁ ∈ K then 1 else 0) + (if b₂ ∈ K then 1 else 0) := by
    have hstep : ∑ b ∈ K, b.card = ∑ b ∈ K, ((3 + if b = b₁ then 1 else 0) + if b = b₂ then 1 else 0) :=
      sum_congr rfl fun b hb => by
        by_cases h1 : b = b₁
        · rw [if_pos h1, if_neg (h1.symm ▸ hb12), h1, hb₁4]
        · by_cases h2 : b = b₂
          · rw [if_neg h1, if_pos h2, h2, hb₂4]
          · rw [if_neg h1, if_neg h2, hb3 b (hKL3 hb) h1 h2]
    rw [hstep, sum_add_distrib, sum_add_distrib, sum_const, hK7, smul_eq_mul,
        sum_ite_eq' K b₁ (fun _ => 1), sum_ite_eq' K b₂ (fun _ => 1)]
  let S3 := Finset.univ.filter fun v : Fin 13 => dK v = 3
  let S2 := Finset.univ.filter fun v : Fin 13 => dK v = 2
  let S1 := Finset.univ.filter fun v : Fin 13 => dK v = 1
  have hpair_eq : 6 * S3.card + 2 * S2.card = 42 := by
    have hterm : ∀ v : Fin 13, dK v * (dK v - 1) =
        (if dK v = 3 then 6 else 0) + (if dK v = 2 then 2 else 0) := fun v => by
      have := hdK_le3 v
      interval_cases (dK v) <;> simp
    have hs := sum_congr rfl fun v (_ : v ∈ univ) => hterm v
    rw [hpair_sum, sum_add_distrib] at hs
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hs
    change 42 = S3.card * 6 + S2.card * 2 at hs
    omega
  have hsum_eq : 3 * S3.card + 2 * S2.card + S1.card =
      21 + (if b₁ ∈ K then 1 else 0) + (if b₂ ∈ K then 1 else 0) := by
    have hterm : ∀ v : Fin 13, dK v =
        (if dK v = 3 then 3 else 0) + (if dK v = 2 then 2 else 0) + (if dK v = 1 then 1 else 0) :=
      fun v => by have := hdK_le3 v; interval_cases (dK v) <;> simp
    have hs := sum_congr rfl fun v (_ : v ∈ univ) => hterm v
    rw [hsum_dK, hsum_le, sum_add_distrib, sum_add_distrib] at hs
    simp only [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul] at hs
    change _ = S3.card * 3 + S2.card * 2 + S1.card * 1 at hs
    omega
  -- Check S3.card = 7: 2 * hsum_eq - hpair_eq gives 2*S2 + 2*S1 = 2*(b1in+b2in) ≤ 4, so S2 ≤ 2,
  -- and 6*S3 + 2*S2 = 42 forces S2 = 0 (since 2*S2 ≡ 0 mod 6 and S2 ≤ 2) and S3 = 7!
  have hS3_7 : S3.card = 7 := by
    split_ifs at hsum_eq <;> omega
  refine ⟨hS3_7, ?_⟩
  -- If neither b₁ nor b₂ is in K, both b₁ and b₂ are disjoint from S3, so b₁ ∪ b₂ ⊆ univ \ S3 (card 6),
  -- contradicting |b₁ ∪ b₂| = 4 + 4 - |b₁ ∩ b₂| ≥ 7!
  by_contra hneither
  push Not at hneither
  obtain ⟨hb1_not, hb2_not⟩ := hneither
  have hdisj_S3 : ∀ b ∈ L3, b ∉ K → Disjoint b S3 := by
    intro b hbL3 hbnotK
    refine disjoint_left.mpr fun v hvb hvS3 => ?_
    have hv3 : (K.filter fun a => v ∈ a).card = 3 := (mem_filter.mp hvS3).2
    have hsub : insert b (K.filter fun a => v ∈ a) ⊆ L3.filter fun a => v ∈ a :=
      insert_subset (mem_filter.mpr ⟨hbL3, hvb⟩) (filter_subset_filter _ hKL3)
    have hbnotF : b ∉ K.filter fun a => v ∈ a := fun h => hbnotK (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hbnotF, hv3] at hle
    have := hdeg v
    omega
  have hsub_compl : b₁ ∪ b₂ ⊆ Finset.univ \ S3 := by
    intro v hv
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvS3 => ?_⟩
    rcases mem_union.mp hv with h1 | h2
    · exact disjoint_left.mp (hdisj_S3 b₁ hb₁L3 hb1_not) h1 hvS3
    · exact disjoint_left.mp (hdisj_S3 b₂ hb₂L3 hb2_not) h2 hvS3
  have hle_u := card_le_card hsub_compl
  have hsd := card_sdiff_add_card_inter (Finset.univ : Finset (Fin 13)) S3
  rw [univ_inter, card_univ, Fintype.card_fin, hS3_7] at hsd
  have hu := card_union_add_card_inter b₁ b₂
  have hint := hlin b₁ hb₁L3 b₂ hb₂L3 hb12
  omega

/-- There is a choice `bstar ∈ {b₁, b₂}` (with `bother` the other 4-block) such that
`L3.erase bstar` contains no 7-clique of pairwise intersecting blocks. -/
lemma exists_bstar_no_K7 (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hb₂L3 : b₂ ∈ L3)
    (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∃ bstar bother : Finset (Fin 13),
      ((bstar = b₁ ∧ bother = b₂) ∨ (bstar = b₂ ∧ bother = b₁)) ∧
      ¬ ∃ K ⊆ L3.erase bstar, K.card = 7 ∧
        ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty := by
  by_cases h1 : ∃ K ⊆ L3.erase b₁, K.card = 7 ∧ ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).Nonempty
  · refine ⟨b₂, b₁, Or.inr ⟨rfl, rfl⟩, ?_⟩
    rintro ⟨K₂, hK2sub, hK27, hK2int⟩
    obtain ⟨K₁, hK1sub, hK17, hK1int⟩ := h1
    have hK1L3 : K₁ ⊆ L3 := hK1sub.trans (erase_subset _ _)
    have hK2L3 : K₂ ⊆ L3 := hK2sub.trans (erase_subset _ _)
    obtain ⟨hS1_7, hK1_b⟩ := clique7_sat_disjoint L3 hlin b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hb3 hdeg K₁ hK1L3 hK17 hK1int
    obtain ⟨hS2_7, hK2_b⟩ := clique7_sat_disjoint L3 hlin b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hb3 hdeg K₂ hK2L3 hK27 hK2int
    have hb1_not_K1 : b₁ ∉ K₁ := fun h => (mem_erase.mp (hK1sub h)).1 rfl
    have hb2_not_K2 : b₂ ∉ K₂ := fun h => (mem_erase.mp (hK2sub h)).1 rfl
    have hb2_K1 : b₂ ∈ K₁ := hK1_b.resolve_left hb1_not_K1
    have hb1_K2 : b₁ ∈ K₂ := hK2_b.resolve_right hb2_not_K2
    -- Every vertex of S1 := {d_{K1}=3} has d_{L3}=3 already in K1, so b₁ ∉ K1 is disjoint from S1.
    -- Wait: K1 has 7 blocks and K2 has 7 blocks with b1 ∈ K2 \ K1, b2 ∈ K1 \ K2, so |L3| ≤ 11 implies |K1 ∩ K2| ≥ 3!
    -- Even better: EVERY block in K1 \ K2 is disjoint from S2 (card 7), and EVERY block in K2 \ K1 is disjoint from S1 (card 7)!
    -- In particular, b₂ ∈ K₁ \ K₂ is disjoint from S2, and every vertex v ∈ S1 ∩ S2 has all 3 of its L3-blocks in K1 ∩ K2!
    -- Wait: since |S1| = 7 and |S2| = 7 in Fin 13, |S1 ∩ S2| ≥ 1!
    -- Pick v ∈ S1 ∩ S2! Then all 3 blocks of K₁ containing v are in K₁ ∩ K₂ (since d_{K1}(v) = d_{K2}(v) = d_{L3}(v) = 3)!
    -- Wait: b₂ ∈ K₁ \ K₂ intersects EVERY block of K₁ (including all 3 blocks at v), in a point OTHER than v (since b₂ ∉ K₂ ⇒ v ∉ b₂)!
    -- Wait: in K₁, every point of S1 has degree 3 and every block of K₁ has 3 points in S1!
    -- Wait: for b₂ ∈ K₁ (size 4), b₂ has 3 points in S1 and 1 point outside S1!
    -- Wait: since b₂ ∉ K₂, b₂ is DISJOINT from S2! So ALL 3 points of b₂ ∩ S1 lie in S1 \ S2!
    -- Thus |S1 \ S2| ≥ 3, hence |S1 ∩ S2| ≤ 4, so |S1 ∪ S2| = 7 + 7 - |S1 ∩ S2| ≥ 10.
    -- Even simpler: b₁ ∈ K₂ \ K₁ has 3 points in S2 \ S1, and b₂ ∈ K₁ \ K₂ has 3 points in S1 \ S2,
    -- Wait: |S1 \ S2| ≥ 3 and |S2 \ S1| ≥ 3 gives |S1 ∩ S2| ≤ 4, wait: what if |S1 ∩ S2| = 1?
    -- Wait: in S1 (Fano plane!), ANY 3 blocks containing v ∈ S1 ∩ S2 cover ALL 7 points of S1!
    -- Since all 3 of those blocks are in K₂, EVERY point of S1 is covered by a block of K₂!
    -- Wait: if x ∈ S1 ∩ b₂, x is in one of those 3 blocks t ∈ K₁ ∩ K₂!
    -- Wait: does every point of S1 lie in S2? No, t ∈ K₂ only has 3 points in S2!
    -- WAIT A SECOND! If t ∈ K₁ ∩ K₂ is a TRIPLE, t has ALL 3 of its points in S1 (since ∑_{S1} d_{K1} = 21 = 7*3)
    -- AND ALL 3 of its points in S2 (since t is a triple in K₂, all 3 of its points are in S2!!)!
    -- BOOM!! EVERY TRIPLE t ∈ K₁ ∩ K₂ HAS t ⊆ S1 ∩ S2!!
    -- Since v ∈ S1 ∩ S2 has 3 blocks in K₁ ∩ K₂, and NONE of them is b₁ (∉ K₁) or b₂ (∉ K₂),
    -- ALL THREE blocks at v are TRIPLES in K₁ ∩ K₂!
    -- Those 3 triples cover 1 + 3*2 = 7 distinct points (ALL OF S1!), so S1 ⊆ S2, hence S1 = S2!
    -- Then b₂ ∈ K₁ hits S1 = S2 (contradicting b₂ ∉ K₂ disjoint from S2!!)!
    let S1 := Finset.univ.filter fun v : Fin 13 => (K₁.filter fun b => v ∈ b).card = 3
    let S2 := Finset.univ.filter fun v : Fin 13 => (K₂.filter fun b => v ∈ b).card = 3
    have hS1c : S1.card = 7 := hS1_7
    have hS2c : S2.card = 7 := hS2_7
    have hS1_inter_S2 : (S1 ∩ S2).Nonempty := by
      have hu := card_union_add_card_inter S1 S2
      have hle : (S1 ∪ S2).card ≤ 13 := (card_le_univ _).trans (by simp)
      exact card_pos.mp (by omega)
    obtain ⟨v0, hv0⟩ := hS1_inter_S2
    have hv0_1 : (K₁.filter fun b => v0 ∈ b).card = 3 := (mem_filter.mp (mem_inter.mp hv0).1).2
    have hv0_2 : (K₂.filter fun b => v0 ∈ b).card = 3 := (mem_filter.mp (mem_inter.mp hv0).2).2
    have hK1v_eq_L3 : K₁.filter (fun b => v0 ∈ b) = L3.filter (fun b => v0 ∈ b) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hK1L3) (by have := hdeg v0; omega)
    have hK2v_eq_L3 : K₂.filter (fun b => v0 ∈ b) = L3.filter (fun b => v0 ∈ b) :=
      eq_of_subset_of_card_le (filter_subset_filter _ hK2L3) (by have := hdeg v0; omega)
    have hsame_v0 : K₁.filter (fun b => v0 ∈ b) = K₂.filter (fun b => v0 ∈ b) :=
      hK1v_eq_L3.trans hK2v_eq_L3.symm
    have htriple_sub_S2 : ∀ t ∈ K₂, t.card = 3 → t ⊆ S2 := by
      intro t htK2 ht3
      have hsum_t : ∑ x ∈ t, ((K₂.filter fun b => x ∈ b).card - 1) = 6 := by
        have hstep : ∑ x ∈ t, ((K₂.filter fun b => x ∈ b).card - 1) =
            ∑ x ∈ t, ((K₂.erase t).filter fun b => x ∈ b).card := by
          refine sum_congr rfl fun x hx => ?_
          have hmem : t ∈ K₂.filter fun b => x ∈ b := mem_filter.mpr ⟨htK2, hx⟩
          rw [← card_erase_of_mem hmem]
          congr 1; ext b; simp [mem_erase, mem_filter]; tauto
        rw [hstep]
        have hswap : ∑ x ∈ t, ((K₂.erase t).filter fun b => x ∈ b).card =
            ∑ b ∈ K₂.erase t, (b ∩ t).card := by
          trans ∑ x ∈ t, ∑ b ∈ K₂.erase t, if x ∈ b then 1 else 0
          · refine sum_congr rfl fun x _ => ?_
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          · rw [sum_comm]
            refine sum_congr rfl fun b _ => ?_
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
            congr 1; ext x; simp [mem_inter]; tauto
        rw [hswap]
        have h1 : ∑ b ∈ K₂.erase t, (b ∩ t).card = ∑ _b ∈ K₂.erase t, 1 := by
          refine sum_congr rfl fun b hb => ?_
          have hne := (mem_erase.mp hb).1
          have hbK2 := (mem_erase.mp hb).2
          have hge := card_pos.mpr (hK2int b hbK2 t htK2 hne)
          have hle := hlin b (hK2L3 hbK2) t (hK2L3 htK2) hne
          omega
        rw [h1, sum_const, smul_eq_mul, mul_one, card_erase_of_mem htK2, hK27]
      intro x hxt
      refine mem_filter.mpr ⟨mem_univ x, ?_⟩
      by_contra hne3
      have hle2 : (K₂.filter fun b => x ∈ b).card - 1 ≤ 1 := by
        have := (card_le_card (filter_subset_filter _ hK2L3)).trans (hdeg x); omega
      have hrest : ∀ y ∈ t.erase x, (K₂.filter fun b => y ∈ b).card - 1 ≤ 2 := fun y _ => by
        have := (card_le_card (filter_subset_filter _ hK2L3)).trans (hdeg y); omega
      have hsp := add_sum_erase t (fun y => (K₂.filter fun b => y ∈ b).card - 1) hxt
      have hsum_er := (sum_le_sum hrest).trans (by rw [sum_const, smul_eq_mul, card_erase_of_mem hxt, ht3])
      omega
    let Tv := K₁.filter fun b => v0 ∈ b
    have hTv_card_eq : Tv.card = 3 := hv0_1
    have hTv_sub_S2 : Tv.biUnion id ⊆ S2 := by
      refine biUnion_subset.mpr fun t ht => ?_
      have htK1 : t ∈ K₁ := (mem_filter.mp ht).1
      have ht2 : t ∈ K₂.filter (fun b => v0 ∈ b) := by rwa [← hsame_v0]
      have htK2 : t ∈ K₂ := (mem_filter.mp ht2).1
      have ht3 : t.card = 3 := hb3 t (hK1L3 htK1) (fun h => hb1_not_K1 (h ▸ htK1)) (fun h => hb2_not_K2 (h ▸ htK2))
      exact htriple_sub_S2 t htK2 ht3
    have hTv_card : (Tv.biUnion id).card = 7 := by
      have hpw : (Tv : Set (Finset (Fin 13))).PairwiseDisjoint (fun t => t.erase v0) := by
        intro a ha b hb hne
        refine disjoint_left.mpr fun x hxa hxb => ?_
        have hsub : ({v0, x} : Finset (Fin 13)) ⊆ a ∩ b :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp ha).2, (mem_filter.mp hb).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_erase.mp hxa).2, (mem_erase.mp hxb).2⟩))
        have hle := (card_le_card hsub).trans (hlin a (hK1L3 (mem_filter.mp ha).1) b (hK1L3 (mem_filter.mp hb).1) hne)
        rw [card_pair (mem_erase.mp hxa).1.symm] at hle; omega
      have heq : Tv.biUnion id = insert v0 (Tv.biUnion fun t => t.erase v0) := by
        ext x; simp only [mem_biUnion, id_eq, mem_insert, mem_erase]
        constructor
        · rintro ⟨t, ht, hxt⟩
          by_cases hxv : x = v0
          · exact Or.inl hxv
          · exact Or.inr ⟨t, ht, hxv, hxt⟩
        · rintro (rfl | ⟨t, ht, _, hxt⟩)
          · obtain ⟨t, ht⟩ := card_pos.mp (by omega : 0 < Tv.card)
            exact ⟨t, ht, (mem_filter.mp ht).2⟩
          · exact ⟨t, ht, hxt⟩
      have hv0_not : v0 ∉ Tv.biUnion fun t => t.erase v0 := by
        simp only [mem_biUnion, mem_erase]; rintro ⟨_, _, hne, _⟩; exact hne rfl
      rw [heq, card_insert_of_notMem hv0_not, card_biUnion hpw]
      have hs : ∑ t ∈ Tv, (t.erase v0).card = ∑ _t ∈ Tv, 2 := by
        refine sum_congr rfl fun t ht => ?_
        have htK1 : t ∈ K₁ := (mem_filter.mp ht).1
        have ht2 : t ∈ K₂.filter (fun b => v0 ∈ b) := by rwa [← hsame_v0]
        have htK2 : t ∈ K₂ := (mem_filter.mp ht2).1
        have ht3 : t.card = 3 := hb3 t (hK1L3 htK1) (fun h => hb1_not_K1 (h ▸ htK1)) (fun h => hb2_not_K2 (h ▸ htK2))
        rw [card_erase_of_mem (mem_filter.mp ht).2, ht3]
      rw [hs, sum_const, smul_eq_mul, hTv_card_eq]
    have hTv_eq_S2 : Tv.biUnion id = S2 := eq_of_subset_of_card_le hTv_sub_S2 (by omega)
    obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < Tv.card)
    have ht0_K1 : t0 ∈ K₁ := (mem_filter.mp ht0).1
    have ht0_2 : t0 ∈ K₂.filter (fun b => v0 ∈ b) := by rwa [← hsame_v0]
    have ht0_K2 : t0 ∈ K₂ := (mem_filter.mp ht0_2).1
    have hne_b2 : b₂ ≠ t0 := fun h => hb2_not_K2 (h ▸ ht0_K2)
    obtain ⟨w, hw⟩ := hK1int b₂ hb2_K1 t0 ht0_K1 hne_b2
    have hw_S2 : w ∈ S2 := hTv_eq_S2 ▸ mem_biUnion.mpr ⟨t0, ht0, (mem_inter.mp hw).2⟩
    have hw_dK2 : (K₂.filter fun b => w ∈ b).card = 3 := (mem_filter.mp hw_S2).2
    have hsub : insert b₂ (K₂.filter fun b => w ∈ b) ⊆ L3.filter fun b => w ∈ b :=
      insert_subset (mem_filter.mpr ⟨hb₂L3, (mem_inter.mp hw).1⟩) (filter_subset_filter _ hK2L3)
    have hnot : b₂ ∉ K₂.filter fun b => w ∈ b := fun h => hb2_not_K2 (mem_filter.mp h).1
    have hle := card_le_card hsub
    rw [card_insert_of_notMem hnot, hw_dK2] at hle
    have := hdeg w; omega
  · exact ⟨b₁, b₂, Or.inl ⟨rfl, rfl⟩, h1⟩

/-- Balanced 7-coloring of `L3` (`9 ≤ L3.card ≤ 11`, two 4-blocks, `Δ ≤ 3`):
`bstar` is alone in color `6`, and `T' := L3.erase bstar` is 6-colored with every color class
having 1 or 2 blocks (specifically, exact matching of size `T'.card - 6` in the disjointness graph). -/
lemma exists_solo7_bal (L3 : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L3, ∀ b ∈ L3, a ≠ b → (a ∩ b).card ≤ 1)
    (hge9 : 9 ≤ L3.card) (hle11 : L3.card ≤ 11)
    (b₁ b₂ : Finset (Fin 13)) (hb₁L3 : b₁ ∈ L3) (hb₂L3 : b₂ ∈ L3)
    (hb12 : b₁ ≠ b₂) (hb₁4 : b₁.card = 4) (hb₂4 : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) :
    ∃ (bstar bother : Finset (Fin 13)) (c3 : ↑L3 → Fin 7),
      ((bstar = b₁ ∧ bother = b₂) ∨ (bstar = b₂ ∧ bother = b₁)) ∧
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar) ∧
      (∀ c : Fin 6, 1 ≤ (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card) ∧
      (∀ c : Fin 6, (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).card ≤ 2) := by
  obtain ⟨bstar, bother, hchoice, hnoK7⟩ :=
    exists_bstar_no_K7 L3 hlin b₁ b₂ hb₁L3 hb₂L3 hb12 hb₁4 hb₂4 hb3 hdeg
  have hbstarL3 : bstar ∈ L3 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbotherL3 : bother ∈ L3 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbbne : bstar ≠ bother := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact hb12; exact hb12.symm
  have hbstar4 : bstar.card = 4 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hbother4 : bother.card = 4 := by rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption
  have hb3' : ∀ b ∈ L3, b ≠ bstar → b ≠ bother → b.card = 3 := by
    intro b hb h1 h2
    rcases hchoice with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hb3 b hb h1 h2
    · exact hb3 b hb h2 h1
  let T' : Finset (Finset (Fin 13)) := L3.erase bstar
  have hT'_card : T'.card = L3.card - 1 := card_erase_of_mem hbstarL3
  have hm_ge : 8 ≤ T'.card := by omega
  have hm_le : T'.card ≤ 10 := by omega
  let m := T'.card
  let G : SimpleGraph ↑T' := {
    Adj := fun u v => u ≠ v ∧ Disjoint u.1 v.1
    symm := ⟨fun _ _ ⟨hne, hd⟩ => ⟨hne.symm, hd.symm⟩⟩
    loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩
  }
  -- Every triple u ∈ T' (u ≠ bother) has degree ≥ m - 7 in G (since u meets ≤ 6 other blocks of L3).
  let Ttri : Finset ↑T' := Finset.univ.filter fun u : ↑T' => u.1 ≠ bother
  have hdeg_tri : ∀ u ∈ Ttri, m - 7 ≤ (Finset.univ.filter fun w : ↑T' => G.Adj u w).card := by
    intro u hu
    have huL3 : u.1 ∈ L3 := (mem_erase.mp u.2).2
    have hu_ne_bs : u.1 ≠ bstar := (mem_erase.mp u.2).1
    have hu_ne_bo : u.1 ≠ bother := (mem_filter.mp hu).2
    have hu3 : u.1.card = 3 := hb3' u.1 huL3 hu_ne_bs hu_ne_bo
    have hmeet : ((T'.erase u.1).filter fun b => ¬ Disjoint u.1 b).card ≤ 6 := by
      have hsub : ((T'.erase u.1).filter fun b => ¬ Disjoint u.1 b) ⊆
          u.1.biUnion fun v => (L3.filter fun b => v ∈ b).erase u.1 := by
        intro b hb
        obtain ⟨hbT, hnd⟩ := mem_filter.mp hb
        obtain ⟨hne, hbT'⟩ := mem_erase.mp hbT
        obtain ⟨v, hvu, hvb⟩ := not_disjoint_iff.mp hnd
        exact mem_biUnion.mpr ⟨v, hvu, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨(mem_erase.mp hbT').2, hvb⟩⟩⟩
      have h2 : ∀ v ∈ u.1, ((L3.filter fun b => v ∈ b).erase u.1).card ≤ 2 := fun v hv => by
        rw [card_erase_of_mem (mem_filter.mpr ⟨huL3, hv⟩)]; have := hdeg v; omega
      have hsum := (sum_le_sum h2).trans (by rw [sum_const, hu3, smul_eq_mul])
      exact ((card_le_card hsub).trans card_biUnion_le).trans hsum
    have hdisj_eq : (Finset.univ.filter fun w : ↑T' => G.Adj u w).card =
        ((T'.erase u.1).filter fun b => Disjoint u.1 b).card := by
      refine card_bij (fun w _ => w.1) (fun w hw => ?_) (fun _ _ _ _ h => Subtype.ext h) (fun b hb => ?_)
      · obtain ⟨hne, hd⟩ := (mem_filter.mp hw).2
        exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun h => hne (Subtype.ext h.symm), w.2⟩, hd⟩
      · obtain ⟨hbE, hd⟩ := mem_filter.mp hb
        obtain ⟨hne, hbT'⟩ := mem_erase.mp hbE
        exact ⟨⟨b, hbT'⟩, mem_filter.mpr ⟨mem_univ _, fun h => hne (congrArg Subtype.val h).symm, hd⟩, rfl⟩
    rw [hdisj_eq]
    have hsp := card_filter_add_card_filter_not (s := T'.erase u.1) (p := fun b => Disjoint u.1 b)
    rw [card_erase_of_mem u.2] at hsp
    change m - 7 ≤ _
    omega
  -- Apply Tutte with T = univ and d = 12 - m!
  have htutte : ∀ S : Finset ↑T',
      let GS := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).coe
      ({c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset ↑T')}).ncard ≤ S.card + (12 - m) := by
    intro S
    dsimp only
    set GS := ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).coe
    set good := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ (Finset.univ : Finset ↑T')}
    by_contra hgt
    push Not at hgt
    let goodF : Finset GS.ConnectedComponent := (Set.toFinite good).toFinset
    have hgood_card : goodF.card = good.ncard :=
      (Set.ncard_eq_toFinset_card good (Set.toFinite good)).symm
    let compV (c : GS.ConnectedComponent) : Finset ↑T' :=
      Finset.univ.filter fun v => ∃ hv : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).verts,
        (⟨v, hv⟩ : ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).verts) ∈ c.supp
    have hcomp_card_eq : ∀ c : GS.ConnectedComponent, (compV c).card = Nat.card c.supp := fun c => by
      rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
      let f : {v : ↑T' // v ∈ compV c} → c.supp := fun v =>
        ⟨⟨v.1, (mem_filter.mp v.2).2.choose⟩, (mem_filter.mp v.2).2.choose_spec⟩
      exact Nat.card_congr (Equiv.ofBijective f ⟨fun a b h => Subtype.ext (congrArg (fun z => z.1.1) h),
        fun ⟨⟨v, hv⟩, hmem⟩ => ⟨⟨v, mem_filter.mpr ⟨mem_univ _, hv, hmem⟩⟩, Subtype.ext (Subtype.ext rfl)⟩⟩)
    -- Parity of total vertices in GS equals parity of number of odd components!
    have hcomp_part : (Finset.univ : Finset GS.ConnectedComponent).biUnion compV = Finset.univ \ S := by
      ext v
      simp only [mem_biUnion, mem_univ, true_and, compV, mem_filter, mem_sdiff]
      constructor
      · rintro ⟨_, hv, _⟩; exact hv.2
      · intro hv
        have hv' : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).verts := ⟨trivial, hv⟩
        exact ⟨GS.connectedComponentMk ⟨v, hv'⟩, hv', rfl⟩
    have hcomp_disj : ((Finset.univ : Finset GS.ConnectedComponent) : Set GS.ConnectedComponent).PairwiseDisjoint compV := by
      intro c₁ _ c₂ _ hne
      refine disjoint_left.mpr fun v h1 h2 => ?_
      obtain ⟨hv, hm1⟩ := (mem_filter.mp h1).2
      obtain ⟨_, hm2⟩ := (mem_filter.mp h2).2
      exact hne (((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ ⟨v, hv⟩).mp hm1).symm.trans
        ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ ⟨v, hv⟩).mp hm2))
    have htot_verts : ∑ c : GS.ConnectedComponent, (compV c).card = m - S.card := by
      have h1 := congrArg Finset.card hcomp_part
      rw [card_biUnion hcomp_disj, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_coe] at h1
      exact h1
    have hpar : (∑ c : GS.ConnectedComponent, (compV c).card) % 2 = goodF.card % 2 := by
      have hgood_iff : ∀ c : GS.ConnectedComponent, c ∈ goodF ↔ (compV c).card % 2 = 1 := fun c => by
        rw [Set.Finite.mem_toFinset]
        change (Odd (Nat.card c.supp) ∧ ∀ x ∈ c.supp, x.1 ∈ Finset.univ) ↔ (compV c).card % 2 = 1
        rw [hcomp_card_eq c, Nat.odd_iff]
        simp
      have hmod : ∀ (s : Finset GS.ConnectedComponent),
          (∑ c ∈ s, (compV c).card) % 2 = (s.filter fun c => (compV c).card % 2 = 1).card % 2 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [sum_insert ha, filter_insert]
          split_ifs with h1
          · rw [card_insert_of_notMem (fun h => ha (mem_filter.mp h).1)]; omega
          · omega
      rw [hmod]
      congr 1
      have : (Finset.univ.filter fun c : GS.ConnectedComponent => (compV c).card % 2 = 1) = goodF := by
        ext c; simp [hgood_iff]
      rw [this]
    have hr_le : goodF.card ≤ m - S.card := by
      have hpos : ∀ c ∈ goodF, 1 ≤ (compV c).card := fun c hc => by
        have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
        obtain ⟨x, hx⟩ := c.nonempty_supp
        exact card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2, hx⟩⟩
      have h1 := sum_le_sum hpos
      rw [sum_const, smul_eq_mul, mul_one] at h1
      exact h1.trans ((sum_le_sum_of_subset (subset_univ goodF)).trans (le_of_eq htot_verts))
    have hS_le_m : S.card ≤ m := by
      have := card_le_univ S; rw [Fintype.card_coe] at this; exact this
    have hr_ge : S.card + 14 - m ≤ goodF.card := by omega
    have hS_le : S.card ≤ m - 7 := by omega
    by_cases hSeq : S.card = m - 7
    · -- S.card = m - 7 and goodF.card = 7 = m - S.card: every vertex in univ \ S is an isolated component,
      -- so all 7 blocks in (univ \ S) are pairwise intersecting (K_7 clique in T')!
      have hcard7 : (Finset.univ \ S).card = 7 := by
        rw [card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_coe]; omega
      have hgood7 : goodF.card = 7 := by omega
      have hall_one : ∀ c ∈ goodF, (compV c).card = 1 := by
        intro c hc
        by_contra hne1
        have hge2 : 2 ≤ (compV c).card := by
          have hcg : c ∈ good := (Set.Finite.mem_toFinset _).mp hc
          obtain ⟨x, hx⟩ := c.nonempty_supp
          have h1 : 1 ≤ (compV c).card := card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2, hx⟩⟩
          omega
        have hpos : ∀ c' ∈ goodF.erase c, 1 ≤ (compV c').card := fun c' hc' => by
          have hcg : c' ∈ good := (Set.Finite.mem_toFinset _).mp (mem_erase.mp hc').2
          obtain ⟨x, hx⟩ := c'.nonempty_supp
          exact card_pos.mpr ⟨x.1, mem_filter.mpr ⟨mem_univ _, x.2, hx⟩⟩
        have hsp := add_sum_erase goodF (fun c' => (compV c').card) hc
        have hsum_er := sum_le_sum hpos
        rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hc, hgood7] at hsum_er
        have hle_tot := (sum_le_sum_of_subset (subset_univ goodF)).trans (le_of_eq htot_verts)
        omega
      let K : Finset (Finset (Fin 13)) := (Finset.univ \ S).image Subtype.val
      apply hnoK7
      refine ⟨K, ?_, ?_, ?_⟩
      · intro b hb; obtain ⟨u, _, rfl⟩ := mem_image.mp hb; exact u.2
      · rw [card_image_of_injective _ Subtype.val_injective, hcard7]
      · intro a ha b hb hab
        obtain ⟨u, hu, rfl⟩ := mem_image.mp ha
        obtain ⟨v, hv, rfl⟩ := mem_image.mp hb
        by_contra hdisj_not
        have hdisj : Disjoint u.1 v.1 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj_not)
        have hu_del : u ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).verts := ⟨trivial, (mem_sdiff.mp hu).2⟩
        have hv_del : v ∈ ((⊤ : G.Subgraph).deleteVerts (S : Set ↑T')).verts := ⟨trivial, (mem_sdiff.mp hv).2⟩
        have hadj : GS.Adj ⟨u, hu_del⟩ ⟨v, hv_del⟩ :=
          SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
            ⟨by simp, hu_del.2, by simp, hv_del.2,
              show (⊤ : G.Subgraph).Adj u v from ⟨fun h => hab (congrArg Subtype.val h), hdisj⟩⟩)
        let cu := GS.connectedComponentMk ⟨u, hu_del⟩
        have hcu_good : cu ∈ goodF := by
          have hgood_sub : goodF.biUnion compV = Finset.univ \ S := by
            refine eq_of_subset_of_card_le (hcomp_part ▸ biUnion_subset_biUnion_of_subset_left compV (subset_univ _)) ?_
            rw [card_biUnion (hcomp_disj.subset (subset_univ _)),
                sum_congr rfl fun c hc => hall_one c hc, sum_const, smul_eq_mul, mul_one, hgood7, hcard7]
          obtain ⟨c', hc', huc'⟩ := mem_biUnion.mp (hgood_sub.symm ▸ hu)
          obtain ⟨_, hmem⟩ := (mem_filter.mp huc').2
          have heq : c' = cu := ((SimpleGraph.ConnectedComponent.mem_supp_iff c' ⟨u, hu_del⟩).mp hmem).symm
          exact heq ▸ hc'
        have hv_in : v ∈ compV cu :=
          mem_filter.mpr ⟨mem_univ _, hv_del,
            (SimpleGraph.ConnectedComponent.mem_supp_iff cu ⟨v, hv_del⟩).mpr
              (SimpleGraph.ConnectedComponent.eq.mpr (SimpleGraph.Adj.reachable hadj).symm)⟩
        have hu_in : u ∈ compV cu := mem_filter.mpr ⟨mem_univ _, hu_del, rfl⟩
        have hpair : ({u, v} : Finset ↑T') ⊆ compV cu := insert_subset hu_in (singleton_subset_iff.mpr hv_in)
        have hle := card_le_card hpair
        rw [card_pair (fun h => hab (congrArg Subtype.val h)), hall_one cu hcu_good] at hle
        omega
    · -- S.card ≤ m - 8: at least good.ncard - 1 odd components lie wholly in Ttri (only ≤ 1 contains bother)!
      have hS_lt : S.card ≤ m - 8 := by omega
      set good_tri := {c ∈ GS.oddComponents | ∀ x ∈ c.supp, x.1 ∈ Ttri}
      have hpack := OptMCVC.tutteset_component_size_bound G Ttri S (m - 7) (by convert hdeg_tri)
      dsimp only at hpack
      rw [Fintype.card_coe] at hpack
      -- Show good.ncard ≤ good_tri.ncard + 1 (at most 1 component in good contains bother!).
      let gtF : Finset GS.ConnectedComponent := (Set.toFinite good_tri).toFinset
      have hgt_card : gtF.card = good_tri.ncard :=
        (Set.ncard_eq_toFinset_card good_tri (Set.toFinite good_tri)).symm
      have hdiff_le1 : (goodF \ gtF).card ≤ 1 := by
        refine card_le_one.mpr fun c₁ hc₁ c₂ hc₂ => ?_
        have h1 : c₁ ∈ good ∧ c₁ ∉ good_tri := by
          have := mem_sdiff.mp hc₁
          exact ⟨(Set.Finite.mem_toFinset _).mp this.1, fun h => this.2 ((Set.Finite.mem_toFinset _).mpr h)⟩
        have h2 : c₂ ∈ good ∧ c₂ ∉ good_tri := by
          have := mem_sdiff.mp hc₂
          exact ⟨(Set.Finite.mem_toFinset _).mp this.1, fun h => this.2 ((Set.Finite.mem_toFinset _).mpr h)⟩
        have hex1 : ∃ x ∈ c₁.supp, x.1.1 = bother := by
          by_contra h; push Not at h
          exact h1.2 ⟨h1.1.1, fun x hx => mem_filter.mpr ⟨mem_univ _, h x hx⟩⟩
        have hex2 : ∃ x ∈ c₂.supp, x.1.1 = bother := by
          by_contra h; push Not at h
          exact h2.2 ⟨h2.1.1, fun x hx => mem_filter.mpr ⟨mem_univ _, h x hx⟩⟩
        obtain ⟨x₁, hx₁, heq1⟩ := hex1
        obtain ⟨x₂, hx₂, heq2⟩ := hex2
        have hx_eq : x₁ = x₂ := Subtype.ext (Subtype.ext (heq1.trans heq2.symm))
        rw [hx_eq] at hx₁
        exact ((SimpleGraph.ConnectedComponent.mem_supp_iff c₁ x₂).mp hx₁).symm.trans
          ((SimpleGraph.ConnectedComponent.mem_supp_iff c₂ x₂).mp hx₂)
      have hsub_gt : gtF ⊆ goodF := fun c hc => by
        have hcg : c ∈ good_tri := (Set.Finite.mem_toFinset _).mp hc
        exact (Set.Finite.mem_toFinset _).mpr ⟨hcg.1, fun _ _ => mem_univ _⟩
      have hsp := card_sdiff_add_card_eq_card hsub_gt
      have hgt_ge : S.card + 13 - m ≤ good_tri.ncard := by omega
      have hD : max 1 (m - 7 + 1 - S.card) = m - 6 - S.card := by omega
      rw [hD] at hpack
      have hprod : (S.card + 13 - m) * (m - 6 - S.card) + S.card ≤ m :=
        (Nat.add_le_add_right (Nat.mul_le_mul_right _ hgt_ge) S.card).trans hpack
      -- Check all s ≤ m - 8 with 8 ≤ m ≤ 10!
      have hdiff : m - S.card = 8 ∨ m - S.card = 9 ∨ m - S.card = 10 := by omega
      rcases hdiff with h | h | h
      · have h1 : S.card + 13 - m = 5 := by omega
        have h2 : m - 6 - S.card = 2 := by omega
        rw [h1, h2] at hprod; omega
      · have h1 : S.card + 13 - m = 4 := by omega
        have h2 : m - 6 - S.card = 3 := by omega
        rw [h1, h2] at hprod; omega
      · have h1 : S.card + 13 - m = 3 := by omega
        have h2 : m - 6 - S.card = 4 := by omega
        rw [h1, h2] at hprod; omega
  obtain ⟨f, hf_match, hf_none⟩ := OptMCVC.tutte_involution_cover G Finset.univ (12 - m) htutte
  -- Let P be the set of matched pairs {u, v} (with f u = some v) and U be the unmatched vertices.
  -- Since 2 * P.card + U.card = m and U.card ≤ 12 - m, we have P.card + U.card ≤ 6,
  -- and P.card ≥ m - 6! If P.card > m - 6, drop P.card - (m - 6) pairs into singletons to get EXACTLY 6 classes!
  let U : Finset ↑T' := Finset.univ.filter fun u : ↑T' => (f u).isNone
  let M : Finset ↑T' := Finset.univ.filter fun u : ↑T' => (f u).isSome
  have hMU_disj : Disjoint M U := disjoint_left.mpr fun u h1 h2 => by
    have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2
    cases h : f u <;> simp [h] at *
  have hMU_union : M ∪ U = Finset.univ := by
    ext u; simp only [M, U, mem_union, mem_filter, mem_univ, true_and]
    cases h : f u <;> simp
  have hMU_sum : M.card + U.card = m := by
    have := congrArg Finset.card hMU_union
    rw [card_union_of_disjoint hMU_disj, card_univ, Fintype.card_coe] at this
    exact this
  let P : Finset (Finset ↑T') := M.image fun u => match f u with | some v => {u, v} | none => {u}
  have hP_card2 : ∀ C ∈ P, C.card = 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a.1 b.1 := by
    intro C hC
    obtain ⟨u, huM, rfl⟩ := mem_image.mp hC
    obtain ⟨v, hfv⟩ := Option.isSome_iff_exists.mp (mem_filter.mp huM).2
    have hguv : G.Adj u v := (hf_match u v hfv).1
    simp only [hfv]
    refine ⟨card_pair hguv.1, fun a ha b hb hab => ?_⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact absurd rfl hab
    · exact hguv.2
    · exact hguv.2.symm
    · exact absurd rfl hab
  have hP_pw : (P : Set (Finset ↑T')).PairwiseDisjoint id := by
    intro C₁ h1 C₂ h2 hne
    obtain ⟨u₁, hu₁, rfl⟩ := mem_image.mp h1
    obtain ⟨u₂, hu₂, rfl⟩ := mem_image.mp h2
    obtain ⟨v₁, hv₁⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hu₁).2
    obtain ⟨v₂, hv₂⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hu₂).2
    rw [hv₁, hv₂] at hne ⊢
    dsimp only at hne ⊢
    refine disjoint_left.mpr fun x hx1 hx2 => ?_
    have hfv1 : f v₁ = some u₁ := (hf_match u₁ v₁ hv₁).2
    have hfv2 : f v₂ = some u₂ := (hf_match u₂ v₂ hv₂).2
    simp only [id_eq, mem_insert, mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with rfl | rfl
    · have : v₁ = v₂ := Option.some.inj (hv₁.symm.trans hv₂); subst this; exact hne rfl
    · have : v₁ = u₂ := Option.some.inj (hv₁.symm.trans hfv2); subst this
      exact hne (by ext z; simp only [mem_insert, mem_singleton]; tauto)
    · have : u₁ = v₂ := Option.some.inj (hfv1.symm.trans hv₂); subst this
      exact hne (by ext z; simp only [mem_insert, mem_singleton]; tauto)
    · have : u₁ = u₂ := Option.some.inj (hfv1.symm.trans hfv2); subst this; exact hne rfl
  have hP_biU : P.biUnion id = M := by
    ext x; simp only [mem_biUnion, id_eq, P, mem_image]
    constructor
    · rintro ⟨_, ⟨u, huM, rfl⟩, hx⟩
      obtain ⟨v, hfv⟩ := Option.isSome_iff_exists.mp (mem_filter.mp huM).2
      simp only [hfv, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huM
      · exact mem_filter.mpr ⟨mem_univ _, by rw [(hf_match u x hfv).2]; rfl⟩
    · intro hxM
      obtain ⟨w, hfw⟩ := Option.isSome_iff_exists.mp (mem_filter.mp hxM).2
      exact ⟨{x, w}, ⟨x, hxM, by simp [hfw]⟩, mem_insert_self x {w}⟩
  have h2P_eq_M : 2 * P.card = M.card := by
    have h := congrArg Finset.card hP_biU
    rw [card_biUnion hP_pw] at h
    have hs : ∑ C ∈ P, (id C).card = ∑ _C ∈ P, 2 := sum_congr rfl fun C hC => (hP_card2 C hC).1
    rw [hs, sum_const, smul_eq_mul] at h
    omega
  have hP_ge : m - 6 ≤ P.card := by
    have hf' : U.card ≤ 12 - m := hf_none
    omega
  obtain ⟨P', hP'sub, hP'card⟩ := exists_subset_card_eq hP_ge
  let U' : Finset ↑T' := Finset.univ \ P'.biUnion id
  have hP'biU_card : (P'.biUnion id).card = 2 * (m - 6) := by
    rw [card_biUnion (hP_pw.subset hP'sub)]
    have hs : ∑ C ∈ P', (id C).card = ∑ _C ∈ P', 2 :=
      sum_congr rfl fun C hC => (hP_card2 C (hP'sub hC)).1
    rw [hs, sum_const, smul_eq_mul, hP'card]; omega
  have hU'_card : U'.card = 12 - m := by
    have h : U'.card = (Finset.univ : Finset ↑T').card - (P'.biUnion id).card :=
      card_sdiff_of_subset (subset_univ _)
    rw [card_univ, Fintype.card_coe, hP'biU_card] at h
    omega
  let 𝒞 : Finset (Finset ↑T') := P' ∪ U'.image (fun u => ({u} : Finset ↑T'))
  have hPU'_disj : Disjoint P' (U'.image fun u => ({u} : Finset ↑T')) := by
    refine disjoint_left.mpr fun C hCP hCU => ?_
    obtain ⟨u, _, rfl⟩ := mem_image.mp hCU
    have := (hP_card2 {u} (hP'sub hCP)).1
    simp at this
  have h𝒞_card : 𝒞.card = 6 := by
    rw [card_union_of_disjoint hPU'_disj, card_image_of_injective _ singleton_injective, hP'card, hU'_card]
    omega
  have h𝒞_pw : (𝒞 : Set (Finset ↑T')).PairwiseDisjoint id := by
    intro C₁ h1 C₂ h2 hne
    rcases mem_union.mp h1 with h1P | h1U <;> rcases mem_union.mp h2 with h2P | h2U
    · exact hP_pw (hP'sub h1P) (hP'sub h2P) hne
    · obtain ⟨u, huU, rfl⟩ := mem_image.mp h2U
      refine disjoint_right.mpr fun x hx hxC => ?_
      rw [mem_singleton.mp hx] at hxC
      exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨C₁, h1P, hxC⟩)
    · obtain ⟨u, huU, rfl⟩ := mem_image.mp h1U
      refine disjoint_left.mpr fun x hx hxC => ?_
      rw [mem_singleton.mp hx] at hxC
      exact (mem_sdiff.mp huU).2 (mem_biUnion.mpr ⟨C₂, h2P, hxC⟩)
    · obtain ⟨u₁, _, rfl⟩ := mem_image.mp h1U
      obtain ⟨u₂, _, rfl⟩ := mem_image.mp h2U
      exact disjoint_singleton.mpr fun h => hne (congrArg _ h)
  have h𝒞_cov : ∀ u : ↑T', ∃ C ∈ 𝒞, u ∈ C := fun u => by
    by_cases hu : u ∈ P'.biUnion id
    · obtain ⟨C, hCP, huC⟩ := mem_biUnion.mp hu
      exact ⟨C, mem_union_left _ hCP, huC⟩
    · exact ⟨{u}, mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr ⟨mem_univ u, hu⟩)), mem_singleton_self u⟩
  have h𝒞_props : ∀ C ∈ 𝒞, 1 ≤ C.card ∧ C.card ≤ 2 ∧ ∀ a ∈ C, ∀ b ∈ C, a ≠ b → Disjoint a.1 b.1 := by
    intro C hC
    rcases mem_union.mp hC with hCP | hCU
    · obtain ⟨hc2, hd⟩ := hP_card2 C (hP'sub hCP)
      exact ⟨by omega, by omega, hd⟩
    · obtain ⟨u, _, rfl⟩ := mem_image.mp hCU
      exact ⟨by simp, by simp, fun a ha b hb hab =>
        absurd ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm) hab⟩
  -- Biject 𝒞 with Fin 6!
  have hcard_eq : Fintype.card ↑𝒞 = Fintype.card (Fin 6) := by
    rw [Fintype.card_coe, Fintype.card_fin, h𝒞_card]
  let e : ↑𝒞 ≃ Fin 6 := Fintype.equivOfCardEq hcard_eq
  choose cl hcl_mem hcl_in using h𝒞_cov
  have hcl_uniq : ∀ u : ↑T', ∀ C ∈ 𝒞, u ∈ C → cl u = C := fun u C hC huC => by
    by_contra hne
    exact disjoint_left.mp (h𝒞_pw (hcl_mem u) hC hne) (hcl_in u) huC
  let c3 : ↑L3 → Fin 7 := fun A =>
    if h : A.1 = bstar then 6 else (e ⟨cl ⟨A.1, mem_erase.mpr ⟨h, A.2⟩⟩, hcl_mem _⟩).castSucc
  refine ⟨bstar, bother, c3, hchoice, ?_, ?_, ?_, ?_⟩
  · -- Proper coloring
    intro A B hAB hne_int hc_eq
    dsimp only [c3] at hc_eq
    by_cases hA : A.1 = bstar <;> by_cases hB : B.1 = bstar
    · exact hAB (Subtype.ext (hA.trans hB.symm))
    · rw [dif_pos hA, dif_neg hB] at hc_eq
      exact (Fin.castSucc_lt_last _).ne hc_eq.symm
    · rw [dif_neg hA, dif_pos hB] at hc_eq
      exact (Fin.castSucc_lt_last _).ne hc_eq
    · rw [dif_neg hA, dif_neg hB] at hc_eq
      have hcast := Fin.castSucc_injective 6 hc_eq
      let uA : ↑T' := ⟨A.1, mem_erase.mpr ⟨hA, A.2⟩⟩
      let uB : ↑T' := ⟨B.1, mem_erase.mpr ⟨hB, B.2⟩⟩
      have heq : cl uA = cl uB := congrArg Subtype.val (e.injective hcast)
      have huB_in : uB ∈ cl uA := heq ▸ hcl_in uB
      have hdisj := (h𝒞_props (cl uA) (hcl_mem uA)).2.2 uA (hcl_in uA) uB huB_in
        (fun h => hAB (Subtype.ext (congrArg (fun z : ↑T' => z.1) h)))
      exact (disjoint_iff_inter_eq_empty.mp hdisj ▸ hne_int).ne_empty rfl
  · -- c3 A = 6 ↔ A.1 = bstar
    intro A; dsimp only [c3]
    by_cases hA : A.1 = bstar
    · rw [dif_pos hA]; simp [hA]
    · rw [dif_neg hA]
      exact ⟨fun h => absurd h (Fin.castSucc_lt_last _).ne, fun h => absurd h hA⟩
  · -- Every color c : Fin 6 has ≥ 1 block
    intro c
    let C := (e.symm c).1
    have hC_mem : C ∈ 𝒞 := (e.symm c).2
    have hC_pos : 0 < C.card := by have := (h𝒞_props C hC_mem).1; omega
    obtain ⟨u, huC⟩ := card_pos.mp hC_pos
    refine card_pos.mpr ⟨⟨u.1, (mem_erase.mp u.2).2⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    dsimp only [c3]
    rw [dif_neg (mem_erase.mp u.2).1]
    have hcl_eq : cl u = C := hcl_uniq u C hC_mem huC
    have hsub_eq : (⟨cl u, hcl_mem u⟩ : ↑𝒞) = e.symm c := Subtype.ext hcl_eq
    change (e ⟨cl u, hcl_mem u⟩).castSucc = c.castSucc
    rw [hsub_eq, e.apply_symm_apply]
  · -- Every color c : Fin 6 has ≤ 2 blocks
    intro c
    let C := (e.symm c).1
    have hC_mem : C ∈ 𝒞 := (e.symm c).2
    have hsub : (Finset.univ.filter fun A : ↑L3 => c3 A = c.castSucc).image (fun A => A.1) ⊆
        C.image Subtype.val := by
      intro b hb
      obtain ⟨A, hA, rfl⟩ := mem_image.mp hb
      have hcA : c3 A = c.castSucc := (mem_filter.mp hA).2
      dsimp only [c3] at hcA
      have hne : A.1 ≠ bstar := fun h => by rw [dif_pos h] at hcA; exact (Fin.castSucc_lt_last c).ne hcA.symm
      rw [dif_neg hne] at hcA
      have hcast := Fin.castSucc_injective 6 hcA
      have heq : cl ⟨A.1, mem_erase.mpr ⟨hne, A.2⟩⟩ = C := by
        have := congrArg (fun z => (e.symm z).1) hcast
        simpa [C] using this
      exact mem_image_of_mem Subtype.val (heq ▸ hcl_in ⟨A.1, mem_erase.mpr ⟨hne, A.2⟩⟩)
    have h1 := card_le_card hsub
    rw [card_image_of_injective _ Subtype.val_injective,
        card_image_of_injective _ Subtype.val_injective] at h1
    exact h1.trans (h𝒞_props C hC_mem).2.1


/-- Staircase matching theorem: if `f : Fin r → Fin 13` is injective and `deg_E(f i) ≥ i + 1`
for every `i : Fin r`, then `E` contains a matching covering every `f i`. -/
lemma staircase_matching (E : Finset (Finset (Fin 13))) (hE2 : ∀ e ∈ E, e.card = 2) :
    ∀ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f →
      (∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f i ∈ e).card) →
      ∃ M ⊆ E, (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        ∀ i : Fin r, ∃ e ∈ M, f i ∈ e := by
  intro r
  induction r with
  | zero =>
    intro f _ _
    exact ⟨∅, empty_subset E, fun _ h => absurd h (notMem_empty _), fun i => Fin.elim0 i⟩
  | succ r ih =>
    intro f hfinj hdeg
    let f' : Fin r → Fin 13 := fun i => f ⟨i.1, by omega⟩
    have hf'inj : Function.Injective f' := fun i j hij =>
      Fin.ext (Fin.mk.inj (hfinj hij))
    have hdeg' : ∀ i : Fin r, i.1 + 1 ≤ (E.filter fun e => f' i ∈ e).card := fun i =>
      hdeg ⟨i.1, by omega⟩
    obtain ⟨M0, hM0E, hM0match, hM0cov⟩ := ih f' hf'inj hdeg'
    let A' : Finset (Fin 13) := univ.image f'
    have hA'card : A'.card = r := by rw [card_image_of_injective _ hf'inj, card_univ, Fintype.card_fin]
    let M' : Finset (Finset (Fin 13)) := M0.filter fun e => (e ∩ A').Nonempty
    have hM'E : M' ⊆ E := (filter_subset _ M0).trans hM0E
    have hM'match : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 =>
      hM0match e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1
    have hM'cov : ∀ u ∈ A', ∃ e ∈ M', u ∈ e := fun u hu => by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hu
      obtain ⟨e, heM0, hfe⟩ := hM0cov i
      exact ⟨e, mem_filter.mpr ⟨heM0, ⟨f' i, mem_inter.mpr ⟨hfe, mem_image_of_mem f' (mem_univ i)⟩⟩⟩, hfe⟩
    let v : Fin 13 := f ⟨r, by omega⟩
    have hvnotA' : v ∉ A' := fun hv => by
      obtain ⟨i, _, hi⟩ := mem_image.mp hv
      have hEq : (⟨i.1, by omega⟩ : Fin (r + 1)) = ⟨r, by omega⟩ := hfinj hi
      have := Fin.mk.inj hEq; omega
    by_cases hvcov : ∃ e ∈ M', v ∈ e
    · refine ⟨M', hM'E, hM'match, fun i => ?_⟩
      by_cases hi : i.1 < r
      · have hfeq : f i = f' ⟨i.1, hi⟩ := rfl
        rw [hfeq]; exact hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
      · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
        rw [hfeq]; exact hvcov
    · push Not at hvcov
      -- Define BAD = vertices in internal edges of M' plus outside endpoints of external edges of M'
      let badPart (e : (Finset (Fin 13))) : (Finset (Fin 13)) := if e ⊆ A' then e else e \ A'
      let BAD : Finset (Fin 13) := M'.biUnion badPart
      have hbad_le : BAD.card ≤ r := by
        have h1 : BAD.card ≤ ∑ e ∈ M', (badPart e).card := card_biUnion_le
        have h2 : ∑ e ∈ M', (badPart e).card = ∑ e ∈ M', (e ∩ A').card := by
          refine sum_congr rfl fun e he => ?_
          have he2 : e.card = 2 := hE2 e (hM'E he)
          have hne : (e ∩ A').Nonempty := (mem_filter.mp he).2
          have hpos : 1 ≤ (e ∩ A').card := card_pos.mpr hne
          have hsplit : (e ∩ A').card + (e \ A').card = e.card := card_inter_add_card_sdiff e A'
          dsimp only [badPart]
          split_ifs with hsub
          · rw [inter_eq_left.mpr hsub]
          · have hlt : (e ∩ A').card < 2 := by
              by_contra hge
              have heq : e ∩ A' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
              exact hsub (heq ▸ inter_subset_right)
            omega
        have hpw : (M' : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e ∩ A') := fun e₁ h1 e₂ h2 hne =>
          (hM'match e₁ h1 e₂ h2 hne).mono inter_subset_left inter_subset_left
        have hsubA : M'.biUnion (fun e => e ∩ A') ⊆ A' := biUnion_subset.mpr fun _ _ => inter_subset_right
        have h3 : ∑ e ∈ M', (e ∩ A').card ≤ r := by
          rw [← card_biUnion hpw]
          exact (card_le_card hsubA).trans (le_of_eq hA'card)
        omega
      -- Neighbors of v in E
      let Ev := E.filter fun e => v ∈ e
      let Nv : Finset (Fin 13) := Ev.biUnion fun e => e.erase v
      have hNv_card : Nv.card = Ev.card := by
        have hpw : (Ev : Set (Finset (Fin 13))).PairwiseDisjoint (fun e => e.erase v) := fun e₁ h1 e₂ h2 hne =>
          disjoint_left.mpr fun w hw1 hw2 => by
            have he1 : e₁.card = 2 := hE2 e₁ (mem_filter.mp h1).1
            have he2 : e₂.card = 2 := hE2 e₂ (mem_filter.mp h2).1
            have hvw : v ≠ w := (mem_erase.mp hw1).1.symm
            have h1eq : e₁ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_erase.mp hw1).2))
              (by rw [card_pair hvw, he1])).symm
            have h2eq : e₂ = {v, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_erase.mp hw2).2))
              (by rw [card_pair hvw, he2])).symm
            exact hne (h1eq.trans h2eq.symm)
        rw [card_biUnion hpw]
        calc ∑ e ∈ Ev, (e.erase v).card
            = ∑ _e ∈ Ev, 1 := sum_congr rfl fun e he => by
                rw [card_erase_of_mem (mem_filter.mp he).2, hE2 e (mem_filter.mp he).1]
          _ = Ev.card := by simp
      have hNv_ge : r + 1 ≤ Nv.card := by rw [hNv_card]; exact hdeg ⟨r, by omega⟩
      have hex_w : ∃ w ∈ Nv, w ∉ BAD := by
        by_contra hall; push Not at hall
        have := card_le_card (show Nv ⊆ BAD from hall); omega
      obtain ⟨w, hwNv, hwnotBAD⟩ := hex_w
      obtain ⟨evw, hevw_Ev, hw_er⟩ := mem_biUnion.mp hwNv
      have hevw_E : evw ∈ E := (mem_filter.mp hevw_Ev).1
      have hv_evw : v ∈ evw := (mem_filter.mp hevw_Ev).2
      have hvw_ne : v ≠ w := (mem_erase.mp hw_er).1.symm
      have hw_evw : w ∈ evw := (mem_erase.mp hw_er).2
      have hevw_eq : evw = {v, w} := (eq_of_subset_of_card_le
        (insert_subset hv_evw (singleton_subset_iff.mpr hw_evw))
        (by rw [card_pair hvw_ne, hE2 evw hevw_E])).symm
      have hvw_E : ({v, w} : (Finset (Fin 13))) ∈ E := hevw_eq ▸ hevw_E
      by_cases hwM' : ∃ e0 ∈ M', w ∈ e0
      · obtain ⟨e0, he0M', hwe0⟩ := hwM'
        have hnot_sub : ¬ (e0 ⊆ A') := fun hsub =>
          hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by dsimp only [badPart]; rw [if_pos hsub]; exact hwe0⟩)
        have hwA' : w ∈ A' := by
          by_contra hwnotA'
          exact hwnotBAD (mem_biUnion.mpr ⟨e0, he0M', by
            dsimp only [badPart]; rw [if_neg hnot_sub]; exact mem_sdiff.mpr ⟨hwe0, hwnotA'⟩⟩)
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) (M'.erase e0)
        have hME : M ⊆ E := insert_subset hvw_E ((erase_subset _ _).trans hM'E)
        have hdisj_new : ∀ e ∈ M'.erase e0, Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e (mem_of_mem_erase he) hxe
            · exact disjoint_left.mp (hM'match e0 he0M' e (mem_of_mem_erase he) (mem_erase.mp he).1.symm) hwe0 hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · let u := f' ⟨i.1, hi⟩
          have huA' : u ∈ A' := mem_image_of_mem f' (mem_univ _)
          by_cases huw : u = w
          · exact ⟨{v, w}, mem_insert_self _ _, by change u ∈ {v, w}; rw [huw]; simp⟩
          · obtain ⟨e, heM', hue⟩ := hM'cov u huA'
            have hene0 : e ≠ e0 := fun heq => by
              subst heq
              have hpair : ({u, w} : (Finset (Fin 13))) ⊆ e := insert_subset hue (singleton_subset_iff.mpr hwe0)
              have he_eq : e = {u, w} := (eq_of_subset_of_card_le hpair (by rw [card_pair huw, hE2 e (hM'E heM')])).symm
              exact hnot_sub (he_eq ▸ insert_subset huA' (singleton_subset_iff.mpr hwA'))
            exact ⟨e, mem_insert_of_mem (mem_erase.mpr ⟨hene0, heM'⟩), hue⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩
      · push Not at hwM'
        let M : Finset (Finset (Fin 13)) := insert ({v, w} : (Finset (Fin 13))) M'
        have hME : M ⊆ E := insert_subset hvw_E hM'E
        have hdisj_new : ∀ e ∈ M', Disjoint ({v, w} : (Finset (Fin 13))) e := fun e he =>
          disjoint_left.mpr fun x hx hxe => by
            simp only [mem_insert, mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvcov e he hxe
            · exact hwM' e he hxe
        have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
          rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
          · exact absurd rfl hne
          · exact hdisj_new e₂ h2'
          · exact (hdisj_new e₁ h1').symm
          · exact hM'match e₁ h1' e₂ h2' hne
        refine ⟨M, hME, hMmatch, fun i => ?_⟩
        by_cases hi : i.1 < r
        · obtain ⟨e, heM', hfe⟩ := hM'cov (f' ⟨i.1, hi⟩) (mem_image_of_mem f' (mem_univ _))
          exact ⟨e, mem_insert_of_mem heM', hfe⟩
        · have hfeq : f i = v := congrArg f (Fin.ext (by have := i.2; change i.1 = r; omega))
          exact ⟨{v, w}, mem_insert_self _ _, hfeq ▸ mem_insert_self v {w}⟩

/-- Dynamic sequential precover with `future_in_A` slack and `staircase_matching`. -/
lemma build_precover_dynamic_future (L : Finset (Finset (Fin 13)))
    {k m : ℕ} (S : Fin k → Finset (Fin 13))
    (cols : Fin m → Fin k) (hcols_inj : Function.Injective cols)
    (need : Fin 13 → ℕ)
    (A : Fin m → Finset (Fin 13))
    (hneed : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun t : Fin m => v ∈ A t).card)
    (hstair : ∀ t : Fin m, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ f i ∉ S (cols t')).card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (S (cols t))).card) :
    ∃ N0 : Fin k → Finset (Finset (Fin 13)),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ c, ∀ e ∈ N0 c, Disjoint e (S c)) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      (∀ v : Fin 13, need v ≤
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion N0).card) := by
  let L2 := L.filter fun e => e.card = 2
  suffices hstep : ∀ (s : ℕ) (hs : s ≤ m),
      ∃ M : Fin s → Finset (Finset (Fin 13)),
        (∀ i : Fin s, M i ⊆ L2) ∧
        (∀ i : Fin s, ∀ e₁ ∈ M i, ∀ e₂ ∈ M i, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
        (∀ i : Fin s, ∀ e ∈ M i, Disjoint e (S (cols ⟨i.1, lt_of_lt_of_le i.2 hs⟩))) ∧
        (∀ i j : Fin s, i ≠ j → Disjoint (M i) (M j)) ∧
        (∀ v : Fin 13,
          need v - (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card ≤
          ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ Finset.univ.biUnion M).card) by
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := hstep m le_rfl
    let N0 : Fin k → Finset (Finset (Fin 13)) := fun c =>
      if h : ∃ i : Fin m, cols i = c then M h.choose else ∅
    have hN0_eq : ∀ i : Fin m, N0 (cols i) = M i := fun i => by
      have hex : ∃ j : Fin m, cols j = cols i := ⟨i, rfl⟩
      simp only [N0, dif_pos hex]
      exact congrArg M (hcols_inj hex.choose_spec)
    have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion M := by
      ext e; simp only [mem_biUnion, mem_univ, true_and]
      constructor
      · rintro ⟨c, hc⟩
        dsimp only [N0] at hc
        split_ifs at hc with hex
        · exact ⟨hex.choose, hc⟩
        · exact absurd hc (notMem_empty e)
      · rintro ⟨i, hi⟩
        exact ⟨cols i, by rw [hN0_eq i]; exact hi⟩
    refine ⟨N0, ?_, ?_, ?_, ?_, ?_⟩
    · intro c; dsimp only [N0]; split_ifs with hex; exact hsub hex.choose; exact empty_subset _
    · intro c; dsimp only [N0]; split_ifs with hex; exact hmatch hex.choose; exact fun _ h => absurd h (notMem_empty _)
    · intro c e he
      dsimp only [N0] at he; split_ifs at he with hex
      · rw [← hex.choose_spec]; exact hdisjS hex.choose e he
      · exact absurd he (notMem_empty e)
    · intro c₁ c₂ hne
      dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hpdisj h1.choose h2.choose (fun h => hne (h1.choose_spec.symm.trans (congrArg cols h |>.trans h2.choose_spec)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _
    · intro v
      rw [hbi_eq]
      have h0 : (Finset.univ.filter fun t' : Fin m => m ≤ t'.1 ∧ v ∈ A t').card = 0 := by
        rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro t' ht'; have := (mem_filter.mp ht').2.1; omega
      have hv := hcov v; rw [h0, Nat.sub_zero] at hv; exact hv
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i,
            fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun v => ?_⟩
    have hfilt : (Finset.univ.filter fun t' : Fin m => 0 ≤ t'.1 ∧ v ∈ A t') =
        (Finset.univ.filter fun t' : Fin m => v ∈ A t') := by
      ext t'; simp
    rw [hfilt]; have := hneed v; omega
  | succ s ih =>
    intro hsm
    obtain ⟨M, hsub, hmatch, hdisjS, hpdisj, hcov⟩ := ih (by omega)
    let t : Fin m := ⟨s, by omega⟩
    let usedE : Finset (Finset (Fin 13)) := Finset.univ.biUnion M
    let mdegPrev : Fin 13 → ℕ := fun v =>
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE).card
    let fut (v : Fin 13) : ℕ := (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t').card
    let Eavail : Finset (Finset (Fin 13)) := (L2 \ usedE).filter fun e => Disjoint e (S (cols t))
    have hEavail2 : ∀ e ∈ Eavail, e.card = 2 := fun e he =>
      (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
    -- Bound mdegPrev v ≤ pf(t, v)
    have hmdeg_le_pf : ∀ v : Fin 13,
        mdegPrev v ≤ (Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')).card := by
      intro v
      let Ev := (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
      let Tv := Finset.univ.filter fun t' : Fin m => t'.1 < t.1 ∧ v ∉ S (cols t')
      have hex_col : ∀ e ∈ Ev, ∃ i : Fin s, e ∈ M i := fun e he => by
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp (mem_inter.mp he).2; exact ⟨i, hi⟩
      let g : (Finset (Fin 13)) → Fin m := fun e =>
        if h : e ∈ Ev then ⟨(hex_col e h).choose.1, by omega⟩ else t
      have hg_maps : ∀ e ∈ Ev, g e ∈ Tv := fun e he => by
        simp only [g, dif_pos he, Tv, mem_filter, mem_univ, true_and]
        refine ⟨(hex_col e he).choose.2, fun hvS => ?_⟩
        exact disjoint_left.mp (hdisjS (hex_col e he).choose e (hex_col e he).choose_spec) (mem_filter.mp (mem_inter.mp he).1).2.2 hvS
      have hg_inj : Set.InjOn g Ev := fun e₁ h1 e₂ h2 hge => by
        dsimp only [g] at hge; rw [dif_pos (mem_coe.mp h1), dif_pos (mem_coe.mp h2)] at hge
        have hi_eq : (hex_col e₁ (mem_coe.mp h1)).choose = (hex_col e₂ (mem_coe.mp h2)).choose := Fin.ext (Fin.mk.inj hge)
        by_contra hne
        have hdj := hmatch (hex_col e₁ (mem_coe.mp h1)).choose e₁ (hex_col e₁ (mem_coe.mp h1)).choose_spec e₂ (hi_eq ▸ (hex_col e₂ (mem_coe.mp h2)).choose_spec) hne
        exact disjoint_left.mp hdj (mem_filter.mp (mem_inter.mp (mem_coe.mp h1)).1).2.2 (mem_filter.mp (mem_inter.mp (mem_coe.mp h2)).1).2.2
      exact card_le_card_of_injOn g hg_maps hg_inj
    -- Restrict f to active indices I_act = {i : Fin r | mdegPrev (f i) + fut (f i) < need (f i)}
    obtain ⟨r, f, hfinj, hAf, hfdeg⟩ := hstair t
    let Iact : Finset (Fin r) := Finset.univ.filter fun i : Fin r => mdegPrev (f i) + fut (f i) < need (f i)
    let emb : Fin Iact.card ↪o Fin r := Iact.orderEmbOfFin rfl
    let fAct : Fin Iact.card → Fin 13 := fun j => f (emb j)
    have hfAct_inj : Function.Injective fAct := hfinj.comp emb.injective
    have hfAct_deg : ∀ j : Fin Iact.card, j.1 + 1 ≤ (Eavail.filter fun e => fAct j ∈ e).card := by
      intro j
      have hj_le : j.1 ≤ (emb j).1 := by
        have hmono : ∀ n : ℕ, ∀ (a : Fin Iact.card), a.1 = n → a.1 ≤ (emb a).1 := by
          intro n
          induction n with
          | zero => intro a ha; omega
          | succ n ihn =>
            intro a ha
            let a' : Fin Iact.card := ⟨n, by omega⟩
            have hlt : a' < a := by change n < a.1; omega
            have h1 := ihn a' rfl
            have h2 : emb a' < emb a := emb.strictMono hlt
            change n ≤ (emb a').1 at h1
            have h3 : (emb a').1 < (emb a).1 := h2
            omega
        exact hmono j.1 j rfl
      have hmemI : emb j ∈ Iact := orderEmbOfFin_mem Iact rfl j
      have hact : mdegPrev (f (emb j)) + fut (f (emb j)) < need (f (emb j)) := (mem_filter.mp hmemI).2
      have hle_pf := hmdeg_le_pf (f (emb j))
      have hdeg_all := hfdeg (emb j)
      let v := f (emb j)
      let AllAvail := (L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (S (cols t))
      have hsub_av : AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) ⊆ Eavail.filter fun e => v ∈ e := by
        intro e he
        obtain ⟨heA, henotU⟩ := mem_sdiff.mp he
        obtain ⟨he2v, hdj⟩ := mem_filter.mp heA
        obtain ⟨heL, hec2, hve⟩ := mem_filter.mp he2v
        have hnotUsed : e ∉ usedE := fun hu => henotU (mem_inter.mpr ⟨he2v, hu⟩)
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_filter.mpr ⟨heL, hec2⟩, hnotUsed⟩, hdj⟩, hve⟩
      have hc1 : AllAvail.card ≤ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card + mdegPrev v := by
        have hsu : AllAvail ⊆ (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)) ∪
            ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE) := fun e he => by
          by_cases h : e ∈ (L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE
          · exact mem_union_right _ h
          · exact mem_union_left _ (mem_sdiff.mpr ⟨he, h⟩)
        exact (card_le_card hsu).trans (card_union_le _ _)
      have hc2' : (AllAvail \ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ usedE)).card ≤
          (Eavail.filter fun e => fAct j ∈ e).card := by
        convert card_le_card hsub_av using 2
      change (emb j).1 + 1 + min _ (need v - 1 - fut v) ≤ AllAvail.card at hdeg_all
      change mdegPrev v + fut v < need v at hact
      change mdegPrev v ≤ _ at hle_pf
      omega
    obtain ⟨Mnew, hMnewE, hMnew_match, hMnew_cov⟩ := staircase_matching Eavail hEavail2 Iact.card fAct hfAct_inj hfAct_deg
    -- Extend M to Fin (s + 1)
    let M' : Fin (s + 1) → Finset (Finset (Fin 13)) := fun i =>
      if h : i.1 < s then M ⟨i.1, h⟩ else Mnew
    have hM'bi : Finset.univ.biUnion M' = usedE ∪ Mnew := by
      ext e; simp only [mem_biUnion, mem_univ, true_and, mem_union, usedE]
      constructor
      · rintro ⟨i, hi⟩; dsimp only [M'] at hi; split_ifs at hi with h
        · exact Or.inl ⟨⟨i.1, h⟩, hi⟩
        · exact Or.inr hi
      · rintro (⟨i, hi⟩ | hi)
        · exact ⟨⟨i.1, by omega⟩, by simp [M', i.2, hi]⟩
        · exact ⟨⟨s, by omega⟩, by simp [M', hi]⟩
    have hMnew_disj_used : Disjoint Mnew usedE := disjoint_left.mpr fun e h1 h2 =>
      (mem_sdiff.mp (mem_filter.mp (hMnewE h1)).1).2 h2
    refine ⟨M', ?_, ?_, ?_, ?_, ?_⟩
    · intro i; dsimp only [M']; split_ifs with h
      · exact hsub ⟨i.1, h⟩
      · exact hMnewE.trans ((filter_subset _ _).trans sdiff_subset)
    · intro i; dsimp only [M']; split_ifs with h
      · exact hmatch ⟨i.1, h⟩
      · exact hMnew_match
    · intro i e he; dsimp only [M'] at he; split_ifs at he with h
      · exact hdisjS ⟨i.1, h⟩ e he
      · have hti : (⟨i.1, lt_of_lt_of_le i.2 hsm⟩ : Fin m) = t := Fin.ext (by have := i.2; change i.1 = s; omega)
        rw [hti]; exact (mem_filter.mp (hMnewE he)).2
    · intro i j hij; dsimp only [M']; split_ifs with hi hj hj
      · exact hpdisj ⟨i.1, hi⟩ ⟨j.1, hj⟩ (fun h => hij (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨i.1, hi⟩, mem_univ _, h1⟩) h2
      · exact disjoint_left.mpr fun e h1 h2 => disjoint_right.mp hMnew_disj_used (mem_biUnion.mpr ⟨⟨j.1, hj⟩, mem_univ _, h2⟩) h1
      · exact absurd (Fin.ext (by omega)) hij
    · intro v
      rw [hM'bi]
      have hfut_rel : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t').card =
          (if v ∈ A t then 1 else 0) + fut v := by
        have hdisj_f : Disjoint (if v ∈ A t then ({t} : Finset (Fin m)) else ∅)
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          split_ifs
          · refine disjoint_left.mpr fun x h1 h2 => ?_
            rw [mem_singleton.mp h1] at h2; have := (mem_filter.mp h2).2.1; omega
          · exact disjoint_empty_left _
        have hun : (Finset.univ.filter fun t' : Fin m => s ≤ t'.1 ∧ v ∈ A t') =
            (if v ∈ A t then ({t} : Finset (Fin m)) else ∅) ∪
            (Finset.univ.filter fun t' : Fin m => t.1 < t'.1 ∧ v ∈ A t') := by
          ext t'; simp only [mem_filter, mem_univ, true_and, mem_union]
          by_cases ht' : t' = t
          · subst ht'; split_ifs with hv <;> simp [t, hv]
          · have hne : t'.1 ≠ s := fun h => ht' (Fin.ext h)
            split_ifs <;> simp [t, ht'] <;> omega
        rw [hun, card_union_of_disjoint hdisj_f]
        split_ifs <;> simp [fut]
      have hcov_prev := hcov v
      rw [hfut_rel] at hcov_prev
      have hfilt_eq : (Finset.univ.filter fun t' : Fin m => s + 1 ≤ t'.1 ∧ v ∈ A t').card = fut v := rfl
      rw [hfilt_eq]
      have hmono : mdegPrev v ≤ ((L.filter fun e => e.card = 2 ∧ v ∈ e) ∩ (usedE ∪ Mnew)).card :=
        card_le_card (inter_subset_inter_left subset_union_left)
      by_cases hvA : v ∈ A t
      · rw [if_pos hvA] at hcov_prev
        by_cases hact : mdegPrev v + fut v < need v
        · obtain ⟨i, _, rfl⟩ := mem_image.mp (hAf ▸ hvA)
          have hiI : i ∈ Iact := mem_filter.mpr ⟨mem_univ i, hact⟩
          have hex_j : ∃ j : Fin Iact.card, emb j = i := by
            have := Finset.range_orderEmbOfFin Iact rfl
            have hm : i ∈ Set.range emb := by rw [this]; exact hiI
            exact hm
          obtain ⟨j, hj⟩ := hex_j
          obtain ⟨e, heMnew, hve⟩ := hMnew_cov j
          dsimp only [fAct] at hve; rw [hj] at hve
          have heL2v : e ∈ L.filter fun e => e.card = 2 ∧ f i ∈ e := by
            have heL2 := (mem_sdiff.mp (mem_filter.mp (hMnewE heMnew)).1).1
            exact mem_filter.mpr ⟨(mem_filter.mp heL2).1, (mem_filter.mp heL2).2, hve⟩
          have he_not_prev : e ∉ (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE := fun h =>
            disjoint_left.mp hMnew_disj_used heMnew (mem_inter.mp h).2
          have hsub_ins : insert e ((L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ usedE) ⊆
              (L.filter fun e => e.card = 2 ∧ f i ∈ e) ∩ (usedE ∪ Mnew) :=
            insert_subset (mem_inter.mpr ⟨heL2v, mem_union_right _ heMnew⟩)
              (inter_subset_inter_left subset_union_left)
          have hinc := card_le_card hsub_ins
          rw [card_insert_of_notMem he_not_prev] at hinc
          change mdegPrev (f i) + 1 ≤ _ at hinc
          change need (f i) - fut (f i) ≤ _
          change need (f i) - (1 + fut (f i)) ≤ mdegPrev (f i) at hcov_prev
          omega
        · omega
      · rw [if_neg hvA] at hcov_prev
        change need v - (0 + fut v) ≤ mdegPrev v at hcov_prev
        omega

lemma exists_antitone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e j) ≤ f (e i)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmax, _, hmax⟩ := Finset.exists_max_image Finset.univ f Finset.univ_nonempty
    let f' : Fin k → ℕ := fun i => f (cmax.succAbove i)
    obtain ⟨e', he'⟩ := exists_antitone_perm k f'
    let toFun : Fin (k + 1) → Fin (k + 1) :=
      Fin.cases cmax (fun i => cmax.succAbove (e' i))
    have hinj : Function.Injective toFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne cmax (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne cmax (e' i))
        | succ j =>
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_zero]
      exact hmax (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_succ]
        exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

lemma exists_monotone_perm : ∀ (k : ℕ) (f : Fin k → ℕ),
    ∃ e : Fin k ≃ Fin k, ∀ i j : Fin k, i ≤ j → f (e i) ≤ f (e j)
  | 0, _ => ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | k + 1, f => by
    obtain ⟨cmin, _, hmin⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    let f' : Fin k → ℕ := fun i => f (cmin.succAbove i)
    obtain ⟨e', he'⟩ := exists_monotone_perm k f'
    let toFun : Fin (k + 1) → Fin (k + 1) :=
      Fin.cases cmin (fun i => cmin.succAbove (e' i))
    have hinj : Function.Injective toFun := by
      intro a b hab
      cases a using Fin.cases with
      | zero =>
        cases b using Fin.cases with
        | zero => rfl
        | succ j =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab.symm (Fin.succAbove_ne cmin (e' j))
      | succ i =>
        cases b using Fin.cases with
        | zero =>
          simp only [toFun, Fin.cases_zero, Fin.cases_succ] at hab
          exact absurd hab (Fin.succAbove_ne cmin (e' i))
        | succ j =>
          simp only [toFun, Fin.cases_succ] at hab
          exact congrArg Fin.succ (e'.injective (Fin.succAbove_right_injective hab))
    let e : Fin (k + 1) ≃ Fin (k + 1) :=
      Equiv.ofBijective toFun (Finite.injective_iff_bijective.mp hinj)
    refine ⟨e, fun i j hij => ?_⟩
    cases i using Fin.cases with
    | zero =>
      simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_zero]
      exact hmin (toFun j) (mem_univ _)
    | succ i' =>
      cases j using Fin.cases with
      | zero => exact absurd hij (by simp)
      | succ j' =>
        simp only [e, Equiv.ofBijective_apply, toFun, Fin.cases_succ]
        exact he' i' j' (Fin.succ_le_succ_iff.mp hij)

/-- Sort a finite set `At` ascending by `score : Fin 13 → ℕ` and check the staircase condition
`∀ t_val, (At.filter (score · < t_val)).card < t_val` (Wait: equivalently, for every `k ≥ 1`,
`|(At.filter (score · < k))| < k`, i.e., `∀ x ∈ At, ...` — even simpler, `∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b`!). -/
lemma exists_staircase_enum (At : Finset (Fin 13)) (score : Fin 13 → ℕ)
    (hcnt : ∀ b : ℕ, (At.filter fun v => score v ≤ b).card ≤ b) :
    ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ At = Finset.univ.image f ∧
      ∀ i : Fin r, i.1 + 1 ≤ score (f i) := by
  let e0 : Fin At.card ≃ ↑At := (Fintype.equivFinOfCardEq (Fintype.card_coe At)).symm
  obtain ⟨perm, hmono⟩ := exists_monotone_perm At.card (fun i => score (e0 i).1)
  let f : Fin At.card → Fin 13 := fun i => (e0 (perm i)).1
  have hf_inj : Function.Injective f := fun i j hij =>
    perm.injective (e0.injective (Subtype.ext hij))
  have hf_img : At = Finset.univ.image f := by
    ext v; simp only [mem_image, mem_univ, true_and, f]
    constructor
    · intro hv
      refine ⟨perm.symm (e0.symm ⟨v, hv⟩), ?_⟩
      simp
    · rintro ⟨i, rfl⟩; exact (e0 (perm i)).2
  refine ⟨At.card, f, hf_inj, hf_img, fun i => ?_⟩
  by_contra hlt
  have hle : score (f i) ≤ i.1 := by omega
  let sub : Finset (Fin 13) := (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).image f
  have hsub_le : sub ⊆ At.filter fun v => score v ≤ i.1 := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hv
    have hji : j ≤ i := (mem_filter.mp hj).2
    refine mem_filter.mpr ⟨(e0 (perm j)).2, (hmono j i hji).trans hle⟩
  have hcard_sub : sub.card = i.1 + 1 := by
    rw [card_image_of_injective _ hf_inj]
    have hbij : (Finset.univ.filter fun j : Fin At.card => j.1 ≤ i.1).card = i.1 + 1 := by
      refine (card_bij (fun j hj => (⟨j.1, by have := (mem_filter.mp hj).2; omega⟩ : Fin (i.1 + 1)))
        (fun _ _ => mem_univ _)
        (fun a _ b _ h => Fin.ext (Fin.mk.inj h))
        (fun x _ => ⟨⟨x.1, by have := x.2; have := i.2; omega⟩,
          mem_filter.mpr ⟨mem_univ _, show x.1 ≤ i.1 by have := x.2; omega⟩, Fin.ext rfl⟩)).trans
        (by rw [card_univ, Fintype.card_fin])
    exact hbij
  have := (card_le_card hsub_le).trans (hcnt i.1)
  omega


/-- Lower bound on the pairs at `v` that avoid `Sc` (`v ∉ Sc`), two 4-blocks `bstar, bother`. -/
lemma avail_lb_two (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (bstar bother : Finset (Fin 13)) (hbstarL : bstar ∈ L) (hbotherL : bother ∈ L)
    (hbbne : bstar ≠ bother) (hbstar4 : bstar.card = 4) (hbother4 : bother.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3)
    (Sc : Finset (Fin 13))
    (v : Fin 13) (hvnotSc : v ∉ Sc) :
    12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
        (if v ∈ bstar then 1 else 0) - (if v ∈ bother then 1 else 0) - Sc.card ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e Sc).card := by
  let Ev := L.filter fun e => e.card = 2 ∧ v ∈ e
  have h12 := deg_eq_12_n4_two L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4 hb3 v
  have hEv_card : Ev.card + 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ bstar then 1 else 0) + (if v ∈ bother then 1 else 0) = 12 := h12
  let Ebad := Ev.filter fun e => ¬ Disjoint e Sc
  have hsplit : (Ev.filter fun e => Disjoint e Sc).card + Ebad.card = Ev.card :=
    card_filter_add_card_filter_not _
  have hbad_le : Ebad.card ≤ Sc.card := by
    have hmap : ∀ e ∈ Ebad, ∃ w ∈ Sc, e = {v, w} := by
      intro e he
      have heEv : e ∈ Ev := (mem_filter.mp he).1
      obtain ⟨w, hwe, hwSc⟩ := not_disjoint_iff.mp (mem_filter.mp he).2
      have hwne_v : w ≠ v := fun h => hvnotSc (h ▸ hwSc)
      exact ⟨w, hwSc, (eq_of_subset_of_card_le
        (insert_subset (mem_filter.mp heEv).2.2 (singleton_subset_iff.mpr hwe))
        (by rw [card_pair hwne_v.symm, (mem_filter.mp heEv).2.1])).symm⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Ebad then (hmap e h).choose else v)
      (fun e he => by
        have he' : e ∈ Ebad := mem_coe.mp he
        dsimp only; rw [dif_pos he']; exact mem_coe.mpr (hmap e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Ebad := mem_coe.mp h1
        have h2' : e2 ∈ Ebad := mem_coe.mp h2
        dsimp only at heq; rw [dif_pos h1', dif_pos h2'] at heq
        rw [(hmap e1 h1').choose_spec.2, (hmap e2 h2').choose_spec.2, heq])
  change 12 - 2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card -
      (if v ∈ bstar then 1 else 0) - (if v ∈ bother then 1 else 0) - Sc.card ≤
      (Ev.filter fun e => Disjoint e Sc).card
  omega

end E19H42TwoFoursH4

namespace E19H42TwoFoursH4Sched

open Finset E19H42TwoFoursH4
open scoped Classical

/-- Any `ReflTransGen` augmenting path from `c_hi` to `c_end ≠ c_hi` in a valid schedule `S`
produces a valid schedule `S'` with `load(c_hi)` decreased by `1`, `load(c_end)` increased by `1`,
and every other round's load unchanged. -/
lemma exists_path_shift
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ)
    (S : Fin 13 → Finset (Fin 6))
    (hS_card : ∀ v, (S v).card = need v)
    (hS_forced : ∀ v, forced v ⊆ S v)
    (hS_disj : ∀ v, Disjoint (S v) (forbid v))
    (c_hi c_end : Fin 6) (hne_he : c_hi ≠ c_end)
    (hreach : Relation.ReflTransGen
      (fun c1 c2 => ∃ v : Fin 13, c1 ∈ S v ∧ c1 ∉ forced v ∧ c2 ∉ S v ∧ c2 ∉ forbid v)
      c_hi c_end) :
    ∃ S' : Fin 13 → Finset (Fin 6),
      (∀ v, (S' v).card = need v) ∧
      (∀ v, forced v ⊆ S' v) ∧
      (∀ v, Disjoint (S' v) (forbid v)) ∧
      1 ≤ (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card ∧
      (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S' v).card =
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).card - 1 ∧
      (Finset.univ.filter fun v : Fin 13 => c_end ∈ S' v).card =
        (Finset.univ.filter fun v : Fin 13 => c_end ∈ S v).card + 1 ∧
      ∀ c : Fin 6, c ≠ c_hi → c ≠ c_end →
        (Finset.univ.filter fun v : Fin 13 => c ∈ S' v).card =
          (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card := by
  let step : Fin 6 → Fin 6 → Prop := fun c1 c2 =>
    ∃ v : Fin 13, c1 ∈ S v ∧ c1 ∉ forced v ∧ c2 ∉ S v ∧ c2 ∉ forbid v
  let Qp (k : ℕ) : Prop := ∃ (p : Fin (k + 1) → Fin 6),
    p 0 = c_hi ∧ p ⟨k, Nat.lt_succ_self k⟩ = c_end ∧
    ∀ j : Fin k, step (p ⟨j.1, Nat.lt_succ_of_lt j.2⟩) (p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩)
  have hQp : ∃ k, Qp k := by
    clear hne_he
    induction hreach with
    | refl => exact ⟨0, fun _ => c_hi, rfl, rfl, fun j => Fin.elim0 j⟩
    | @tail b c _ hbc ih =>
      obtain ⟨k, p, hp0, hpk, hst⟩ := ih
      refine ⟨k + 1, fun i => if h : i.1 ≤ k then p ⟨i.1, Nat.lt_succ_of_le h⟩ else c,
        by simp [hp0], by simp, fun j => ?_⟩
      by_cases hj : j.1 < k
      · have h1 : j.1 ≤ k := Nat.le_of_lt hj
        have h2 : j.1 + 1 ≤ k := hj
        simp only [h1, h2, dite_true]
        exact hst ⟨j.1, hj⟩
      · have hjk : j.1 = k := by have := j.2; omega
        have h1 : j.1 ≤ k := by omega
        have h2 : ¬ j.1 + 1 ≤ k := by omega
        simp only [h1, h2, dite_true, dite_false]
        have hpj : p ⟨j.1, Nat.lt_succ_of_le h1⟩ = b := by
          rw [show (⟨j.1, Nat.lt_succ_of_le h1⟩ : Fin (k + 1)) = ⟨k, Nat.lt_succ_self k⟩ from Fin.ext hjk, hpk]
        rw [hpj]; exact hbc
  have hmin_ex : ∃ kmin : ℕ, Qp kmin ∧ ∀ k' < kmin, ¬ Qp k' :=
    ⟨Nat.find hQp, Nat.find_spec hQp, fun k' hlt => Nat.find_min hQp hlt⟩
  obtain ⟨kmin, ⟨p, hp0, hpk, hstep⟩, hk_min⟩ := hmin_ex
  have hp_inj : Function.Injective p := by
    have hno_lt : ∀ i₁ i₂ : Fin (kmin + 1), i₁.1 < i₂.1 → p i₁ ≠ p i₂ := by
      intro i₁ i₂ hlt heq
      let k' := kmin - (i₂.1 - i₁.1)
      have hk'_lt : k' < kmin := by have := i₂.2; omega
      apply hk_min k' hk'_lt
      let q : Fin (k' + 1) → Fin 6 := fun t =>
        if h : t.1 ≤ i₁.1 then p ⟨t.1, by have := i₂.2; omega⟩
        else p ⟨t.1 + (i₂.1 - i₁.1), by have := t.2; have := i₂.2; omega⟩
      refine ⟨q, by simp [q, hp0], ?_, fun j => ?_⟩
      · dsimp only [q]
        by_cases h1 : k' ≤ i₁.1
        · have hi2 : i₂.1 = kmin := by have := i₂.2; omega
          have hq0 : (⟨k', by have := i₂.2; omega⟩ : Fin (kmin + 1)) = i₁ := Fin.ext (by dsimp; omega)
          rw [dif_pos h1, hq0, heq]
          rw [show i₂ = ⟨kmin, Nat.lt_succ_self kmin⟩ from Fin.ext hi2, hpk]
        · rw [dif_neg h1]
          rw [show (⟨k' + (i₂.1 - i₁.1), by have := i₂.2; omega⟩ : Fin (kmin + 1)) =
              ⟨kmin, Nat.lt_succ_self kmin⟩ from Fin.ext (by dsimp; omega), hpk]
      · dsimp only [q]
        by_cases hj1 : j.1 < i₁.1
        · rw [dif_pos (by omega), dif_pos (by omega)]
          exact hstep ⟨j.1, by have := i₂.2; omega⟩
        · by_cases hj2 : j.1 = i₁.1
          · rw [dif_pos (by omega), dif_neg (by omega)]
            have hA : (⟨j.1, by have := i₂.2; omega⟩ : Fin (kmin + 1)) = i₁ := Fin.ext (by dsimp; omega)
            have hB : (⟨j.1 + 1 + (i₂.1 - i₁.1), by have := j.2; have := i₂.2; omega⟩ : Fin (kmin + 1)) =
                ⟨i₂.1 + 1, by have := j.2; have := i₂.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hA, heq, hB]
            exact hstep ⟨i₂.1, by have := j.2; have := i₂.2; omega⟩
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have hB : (⟨j.1 + 1 + (i₂.1 - i₁.1), by have := j.2; have := i₂.2; omega⟩ : Fin (kmin + 1)) =
                ⟨j.1 + (i₂.1 - i₁.1) + 1, by have := j.2; have := i₂.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hB]
            exact hstep ⟨j.1 + (i₂.1 - i₁.1), by have := j.2; have := i₂.2; omega⟩
    intro i₁ i₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hno_lt i₁ i₂ hlt heq
    · exact hno_lt i₂ i₁ hgt heq.symm
  have hk_pos : 1 ≤ kmin := by
    by_contra h0
    have hk0 : kmin = 0 := by omega
    exact hne_he (hp0.symm.trans ((congrArg p (Fin.ext (by dsimp; omega))).trans hpk))
  have hstep' := hstep
  choose vs hvs_in hvs_nf hvs_notS hvs_notF using hstep'
  have hvs_inj : Function.Injective vs := by
    have hno_lt : ∀ j₁ j₂ : Fin kmin, j₁.1 < j₂.1 → vs j₁ ≠ vs j₂ := by
      intro j₁ j₂ hlt heq
      have hshort : step (p ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩) (p ⟨j₂.1 + 1, Nat.succ_lt_succ j₂.2⟩) :=
        ⟨vs j₁, hvs_in j₁, hvs_nf j₁, heq ▸ hvs_notS j₂, heq ▸ hvs_notF j₂⟩
      let d := j₂.1 - j₁.1
      let k' := kmin - d
      have hk'_lt : k' < kmin := by have := j₂.2; omega
      apply hk_min k' hk'_lt
      let q : Fin (k' + 1) → Fin 6 := fun t =>
        if h : t.1 ≤ j₁.1 then p ⟨t.1, by have := j₂.2; omega⟩
        else p ⟨t.1 + d, by have := t.2; have := j₂.2; omega⟩
      refine ⟨q, by simp [q, hp0], ?_, fun j => ?_⟩
      · dsimp only [q]
        rw [dif_neg (by have := j₂.2; omega)]
        rw [show (⟨k' + d, by have := j₂.2; omega⟩ : Fin (kmin + 1)) =
            ⟨kmin, Nat.lt_succ_self kmin⟩ from Fin.ext (by dsimp; omega), hpk]
      · dsimp only [q]
        by_cases hj1 : j.1 < j₁.1
        · rw [dif_pos (by omega), dif_pos (by omega)]
          exact hstep ⟨j.1, by have := j₂.2; omega⟩
        · by_cases hj2 : j.1 = j₁.1
          · rw [dif_pos (by omega), dif_neg (by omega)]
            have hA : (⟨j.1, by have := j₂.2; omega⟩ : Fin (kmin + 1)) = ⟨j₁.1, Nat.lt_succ_of_lt j₁.2⟩ :=
              Fin.ext (by dsimp; omega)
            have hB : (⟨j.1 + 1 + d, by have := j.2; have := j₂.2; omega⟩ : Fin (kmin + 1)) =
                ⟨j₂.1 + 1, Nat.succ_lt_succ j₂.2⟩ := Fin.ext (by dsimp; omega)
            rw [hA, hB]; exact hshort
          · rw [dif_neg (by omega), dif_neg (by omega)]
            have hB : (⟨j.1 + 1 + d, by have := j.2; have := j₂.2; omega⟩ : Fin (kmin + 1)) =
                ⟨j.1 + d + 1, by have := j.2; have := j₂.2; omega⟩ := Fin.ext (by dsimp; omega)
            rw [hB]; exact hstep ⟨j.1 + d, by have := j.2; have := j₂.2; omega⟩
    intro j₁ j₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
    · exact hno_lt j₁ j₂ hlt heq
    · exact hno_lt j₂ j₁ hgt heq.symm
  let S' : Fin 13 → Finset (Fin 6) := fun v =>
    if h : ∃ j : Fin kmin, vs j = v then
      let j := h.choose
      insert (p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ((S v).erase (p ⟨j.1, Nat.lt_succ_of_lt j.2⟩))
    else S v
  have hS'_vs : ∀ j : Fin kmin,
      S' (vs j) = insert (p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩) ((S (vs j)).erase (p ⟨j.1, Nat.lt_succ_of_lt j.2⟩)) := by
    intro j
    have hex : ∃ j' : Fin kmin, vs j' = vs j := ⟨j, rfl⟩
    dsimp only [S']; rw [dif_pos hex]
    have hjeq : hex.choose = j := hvs_inj hex.choose_spec
    rw [hjeq]
  have hS'_other : ∀ v : Fin 13, (∀ j : Fin kmin, vs j ≠ v) → S' v = S v := fun v hv => by
    dsimp only [S']; rw [dif_neg (by push Not; exact hv)]
  refine ⟨S', ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ j : Fin kmin, vs j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [hS'_vs j, card_insert_of_notMem (fun h => hvs_notS j (mem_erase.mp h).2),
          card_erase_of_mem (hvs_in j)]
      have hpos : 1 ≤ (S (vs j)).card := card_pos.mpr ⟨_, hvs_in j⟩
      have := hS_card (vs j); omega
    · push Not at hv; rw [hS'_other v hv]; exact hS_card v
  · intro v
    by_cases hv : ∃ j : Fin kmin, vs j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [hS'_vs j]
      intro c hc
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hvs_nf j (h ▸ hc), hS_forced (vs j) hc⟩)
    · push Not at hv; rw [hS'_other v hv]; exact hS_forced v
  · intro v
    by_cases hv : ∃ j : Fin kmin, vs j = v
    · obtain ⟨j, rfl⟩ := hv
      rw [hS'_vs j]
      exact disjoint_insert_left.mpr ⟨hvs_notF j, (hS_disj (vs j)).mono_left (erase_subset _ _)⟩
    · push Not at hv; rw [hS'_other v hv]; exact hS_disj v
  · exact card_pos.mpr ⟨vs ⟨0, hk_pos⟩, mem_filter.mpr ⟨mem_univ _, hp0 ▸ hvs_in ⟨0, hk_pos⟩⟩⟩
  · have hsub : (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S' v) =
        (Finset.univ.filter fun v : Fin 13 => c_hi ∈ S v).erase (vs ⟨0, hk_pos⟩) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_erase]
      by_cases hv : ∃ j : Fin kmin, vs j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [hS'_vs j, mem_insert, mem_erase]
        have hne_succ : c_hi ≠ p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := fun h => by
          have := congrArg Fin.val (hp_inj (hp0.trans h)); dsimp at this; omega
        by_cases hj0 : j = ⟨0, hk_pos⟩
        · subst hj0; simp [hp0, hne_succ]
        · have hne_cur : c_hi ≠ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := fun h => by
            have := congrArg Fin.val (hp_inj (hp0.trans h)); dsimp at this
            exact hj0 (Fin.ext this.symm)
          have hne_v : vs j ≠ vs ⟨0, hk_pos⟩ := fun h => hj0 (hvs_inj h)
          simp [hne_succ, hne_cur, hne_v]
      · push Not at hv
        rw [hS'_other v hv]
        have hne_v : v ≠ vs ⟨0, hk_pos⟩ := fun h => hv ⟨0, hk_pos⟩ h.symm
        simp [hne_v]
    rw [hsub, card_erase_of_mem (mem_filter.mpr ⟨mem_univ _, hp0 ▸ hvs_in ⟨0, hk_pos⟩⟩)]
  · let jlast : Fin kmin := ⟨kmin - 1, by omega⟩
    have hplast : p ⟨jlast.1 + 1, Nat.succ_lt_succ jlast.2⟩ = c_end := by
      rw [← hpk]; exact congrArg p (Fin.ext (by dsimp [jlast]; omega))
    have hsub : (Finset.univ.filter fun v : Fin 13 => c_end ∈ S' v) =
        insert (vs jlast) (Finset.univ.filter fun v : Fin 13 => c_end ∈ S v) := by
      ext v; simp only [mem_filter, mem_univ, true_and, mem_insert]
      by_cases hv : ∃ j : Fin kmin, vs j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [hS'_vs j, mem_insert, mem_erase]
        have hne_cur : c_end ≠ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := fun h => by
          have := congrArg Fin.val (hp_inj (hpk.trans h)); dsimp at this; have := j.2; omega
        by_cases hjl : j = jlast
        · subst hjl; simp [hplast]
        · have hne_succ : c_end ≠ p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := fun h => by
            have := congrArg Fin.val (hp_inj (hpk.trans h)); dsimp at this
            exact hjl (Fin.ext (by dsimp [jlast]; have := j.2; omega))
          have hne_v : vs j ≠ vs jlast := fun h => hjl (hvs_inj h)
          simp [hne_succ, hne_cur, hne_v]
      · push Not at hv
        rw [hS'_other v hv]
        have hne_v : v ≠ vs jlast := fun h => hv jlast h.symm
        simp [hne_v]
    have hnot_in : vs jlast ∉ Finset.univ.filter fun v : Fin 13 => c_end ∈ S v := by
      rw [mem_filter]; rintro ⟨_, hm⟩; exact hvs_notS jlast (hplast.symm ▸ hm)
    rw [hsub, card_insert_of_notMem hnot_in]
  · intro c hchi hcend
    by_cases hcp : ∃ t : Fin (kmin + 1), p t = c
    · obtain ⟨t, rfl⟩ := hcp
      have ht0 : 0 < t.1 := by
        by_contra h; exact hchi (hp0 ▸ congrArg p (Fin.ext (by dsimp; omega)))
      have htk : t.1 < kmin := by
        by_contra h; exact hcend (hpk ▸ congrArg p (Fin.ext (by dsimp; have := t.2; omega)))
      let j_in : Fin kmin := ⟨t.1 - 1, by omega⟩
      let j_out : Fin kmin := ⟨t.1, htk⟩
      have hjeq : (⟨j_in.1 + 1, Nat.succ_lt_succ j_in.2⟩ : Fin (kmin + 1)) = t :=
        Fin.ext (by dsimp [j_in]; omega)
      have hjout_eq : (⟨j_out.1, Nat.lt_succ_of_lt j_out.2⟩ : Fin (kmin + 1)) = t :=
        Fin.ext rfl
      have hsub : (Finset.univ.filter fun v : Fin 13 => p t ∈ S' v) =
          insert (vs j_in) ((Finset.univ.filter fun v : Fin 13 => p t ∈ S v).erase (vs j_out)) := by
        ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_erase]
        by_cases hv : ∃ j : Fin kmin, vs j = v
        · obtain ⟨j, rfl⟩ := hv
          rw [hS'_vs j, mem_insert, mem_erase]
          by_cases hj1 : j = j_in
          · subst hj1
            have hne_o : vs j_in ≠ vs j_out := fun h => by
              have := congrArg Fin.val (hvs_inj h); dsimp [j_in, j_out] at this; omega
            simp [hjeq, hne_o]
          · by_cases hj2 : j = j_out
            · subst hj2
              have hne_i : vs j_out ≠ vs j_in := fun h => by
                have := congrArg Fin.val (hvs_inj h); dsimp [j_in, j_out] at this; omega
              have hne_s : p t ≠ p ⟨j_out.1 + 1, Nat.succ_lt_succ j_out.2⟩ := fun h => by
                have := congrArg Fin.val (hp_inj h); dsimp [j_out] at this; omega
              simp [hne_i, hne_s, hjout_eq]
            · have hne_i : vs j ≠ vs j_in := fun h => hj1 (hvs_inj h)
              have hne_o : vs j ≠ vs j_out := fun h => hj2 (hvs_inj h)
              have hne_s : p t ≠ p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := fun h => by
                have := congrArg Fin.val (hp_inj h); dsimp at this
                exact hj1 (Fin.ext (by dsimp [j_in]; omega))
              have hne_c : p t ≠ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := fun h => by
                have := congrArg Fin.val (hp_inj h); dsimp at this
                exact hj2 (Fin.ext (by dsimp [j_out]; omega))
              simp [hne_i, hne_o, hne_s, hne_c]
        · push Not at hv
          rw [hS'_other v hv]
          have hne_i : v ≠ vs j_in := fun h => hv j_in h.symm
          have hne_o : v ≠ vs j_out := fun h => hv j_out h.symm
          simp [hne_i, hne_o]
      have hmem_out : vs j_out ∈ Finset.univ.filter fun v : Fin 13 => p t ∈ S v :=
        mem_filter.mpr ⟨mem_univ _, hjout_eq ▸ hvs_in j_out⟩
      have hnot_in : vs j_in ∉ (Finset.univ.filter fun v : Fin 13 => p t ∈ S v).erase (vs j_out) := by
        intro h; exact hvs_notS j_in (hjeq.symm ▸ (mem_filter.mp (mem_erase.mp h).2).2)
      rw [hsub, card_insert_of_notMem hnot_in, card_erase_of_mem hmem_out]
      have hpos : 1 ≤ (Finset.univ.filter fun v : Fin 13 => p t ∈ S v).card := card_pos.mpr ⟨_, hmem_out⟩
      omega
    · push Not at hcp
      congr 1; ext v; simp only [mem_filter, mem_univ, true_and]
      by_cases hv : ∃ j : Fin kmin, vs j = v
      · obtain ⟨j, rfl⟩ := hv
        rw [hS'_vs j, mem_insert, mem_erase]
        have h1 : c ≠ p ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := (hcp _).symm
        have h2 : c ≠ p ⟨j.1, Nat.lt_succ_of_lt j.2⟩ := (hcp _).symm
        simp [h1, h2]
      · push Not at hv; rw [hS'_other v hv]

set_option maxHeartbeats 800000 in
/-- Weighted global energy-minimized schedule with forced sets and 4-tier lexicographic energy. -/
lemma exists_opt_schedule
    (w : Fin 6 → ℕ) (small big : Finset (Fin 6))
    (hsmall_disj : Disjoint small big)
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ)
    (bstarNoS0 : Finset (Fin 13))
    (hforbid_disj : ∀ v, Disjoint (forced v) (forbid v))
    (hforced_le : ∀ v, (forced v).card ≤ need v)
    (hfeas : ∀ v, need v + (forbid v).card ≤ 6) :
    let load (S : Fin 13 → Finset (Fin 6)) (c : Fin 6) : ℕ :=
      (Finset.univ.filter fun v : Fin 13 => c ∈ S v).card
    let isBad (S : Fin 13 → Finset (Fin 6)) (v : Fin 13) : Prop :=
      (v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S v) small
    let E1 (S : Fin 13 → Finset (Fin 6)) : ℕ := ∑ c : Fin 6, (load S c + w c) ^ 2
    let E2 (S : Fin 13 → Finset (Fin 6)) : ℕ := ∑ c ∈ small, (load S c) ^ 2
    let E4 (S : Fin 13 → Finset (Fin 6)) : ℕ :=
      ∑ c ∈ big, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ isBad S v).card ^ 2
    let E5 (S : Fin 13 → Finset (Fin 6)) : ℕ :=
      ∑ c ∈ big, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (S v ∩ small).card ≤ 1).card ^ 2
    let w3 : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => w c = 3
    let E6 (S : Fin 13 → Finset (Fin 6)) : ℕ :=
      ∑ c ∈ small, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ small).card ≤ 1)).card ^ 2
    let E7 (S : Fin 13 → Finset (Fin 6)) : ℕ :=
      ∑ c ∈ w3, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ w3).card ≤ 1)).card ^ 2
    let Valid (S : Fin 13 → Finset (Fin 6)) : Prop :=
      (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v))
    ∃ S : Fin 13 → Finset (Fin 6),
      Valid S ∧
      (∀ S', Valid S' → E1 S ≤ E1 S') ∧
      (∀ S', Valid S' → E1 S' = E1 S → E2 S ≤ E2 S') ∧
      (∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S ≤ E4 S') ∧
      (∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S ≤ E5 S') ∧
      (∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S' = E5 S → E6 S ≤ E6 S') ∧
      (∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S' = E5 S → E6 S' = E6 S → E7 S ≤ E7 S') ∧
      (∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
        c_hi ∈ R ∧
        (∀ c ∈ R, load S c_hi + w c_hi - 1 ≤ load S c + w c) ∧
        (c_hi ∈ small → ∀ c ∈ R, c ∈ big → load S c_hi + w c_hi ≤ load S c + w c) ∧
        (c_hi ∈ small → ∀ c ∈ R, c ∈ small →
          load S c + w c + 1 = load S c_hi + w c_hi → load S c_hi ≤ load S c + 1) ∧
        (∀ c ∈ R, ∀ v : Fin 13, c ∈ S v → c ∉ forced v →
          ∀ c' ∉ R, c' ∈ S v ∨ c' ∈ forbid v)) := by
  intro load isBad E1 E2 E4 E5 w3 E6 E7 Valid
  have hex0 : ∃ S, Valid S := by
    have h1 : ∀ v : Fin 13, ∃ Sv : Finset (Fin 6),
        Sv.card = need v ∧ forced v ⊆ Sv ∧ Disjoint Sv (forbid v) := by
      intro v
      let remPool := (Finset.univ \ forbid v) \ forced v
      have hcard_pool : need v - (forced v).card ≤ remPool.card := by
        have h1 : (Finset.univ \ forbid v).card = 6 - (forbid v).card := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        have hsub_f : forced v ⊆ Finset.univ \ forbid v := fun c hc =>
          mem_sdiff.mpr ⟨mem_univ c, disjoint_left.mp (hforbid_disj v) hc⟩
        have h2 : remPool.card = (Finset.univ \ forbid v).card - (forced v).card :=
          card_sdiff_of_subset hsub_f
        have := hfeas v; have := hforced_le v; omega
      obtain ⟨T, hTsub, hTcard⟩ := exists_subset_card_eq hcard_pool
      have hdisj_fT : Disjoint (forced v) T := disjoint_right.mpr fun c hc =>
        (mem_sdiff.mp (hTsub hc)).2
      refine ⟨forced v ∪ T, ?_, subset_union_left, ?_⟩
      · rw [card_union_of_disjoint hdisj_fT, hTcard]; have := hforced_le v; omega
      · exact disjoint_union_left.mpr ⟨hforbid_disj v,
          disjoint_left.mpr fun c hc => (mem_sdiff.mp (mem_sdiff.mp (hTsub hc)).1).2⟩
    choose S hSc hSf hSd using h1
    exact ⟨S, hSc, hSf, hSd⟩
  have hE7_lt : ∀ S, E7 S < 1100 := fun S => by
    have h1 : ∀ c ∈ w3, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ w3).card ≤ 1)).card ^ 2 ≤ 169 :=
      fun c _ => by
        have hle : (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ w3).card ≤ 1)).card ≤ 13 :=
          (card_le_univ _).trans (by simp)
        nlinarith
    have hw6 : w3.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    change ∑ c ∈ w3, _ < 1100; nlinarith
  have hE6_lt : ∀ S, 1100 * E6 S + E7 S < 1200000 := fun S => by
    have h1 : ∀ c ∈ small, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ small).card ≤ 1)).card ^ 2 ≤ 169 :=
      fun c _ => by
        have hle : (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (v ∈ bstarNoS0 ∨ (S v ∩ small).card ≤ 1)).card ≤ 13 :=
          (card_le_univ _).trans (by simp)
        nlinarith
    have hsm6 : small.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    have h7 := hE7_lt S
    change 1100 * (∑ c ∈ small, _) + E7 S < 1200000; nlinarith
  have hE5_lt : ∀ S, 1200000 * E5 S + 1100 * E6 S + E7 S < 1300000000 := fun S => by
    have h1 : ∀ c ∈ big, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (S v ∩ small).card ≤ 1).card ^ 2 ≤ 169 :=
      fun c _ => by
        have hle : (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ (S v ∩ small).card ≤ 1).card ≤ 13 :=
          (card_le_univ _).trans (by simp)
        nlinarith
    have hbig6 : big.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    have h6 := hE6_lt S
    change 1200000 * (∑ c ∈ big, _) + 1100 * E6 S + E7 S < 1300000000
    nlinarith
  have hE4_lt : ∀ S, 1300000000 * E4 S + 1200000 * E5 S + 1100 * E6 S + E7 S < 1400000000000 := fun S => by
    have h1 : ∀ c ∈ big, (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ isBad S v).card ^ 2 ≤ 169 :=
      fun c _ => by
        have hle : (Finset.univ.filter fun v : Fin 13 => c ∈ S v ∧ isBad S v).card ≤ 13 :=
          (card_le_univ _).trans (by simp)
        nlinarith
    have hbig6 : big.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    have h5 := hE5_lt S
    change 1300000000 * (∑ c ∈ big, _) + 1200000 * E5 S + 1100 * E6 S + E7 S < 1400000000000
    nlinarith
  have hE2_lt : ∀ S, 1400000000000 * E2 S + 1300000000 * E4 S + 1200000 * E5 S + 1100 * E6 S + E7 S < 1500000000000000 := fun S => by
    have h1 : ∀ c ∈ small, (load S c) ^ 2 ≤ 169 := fun c _ => by
      have hle : load S c ≤ 13 := (card_le_univ _).trans (by simp)
      nlinarith
    have hsm6 : small.card ≤ 6 := (card_le_univ _).trans (by simp)
    have hs := (sum_le_sum h1).trans (by rw [sum_const, smul_eq_mul])
    have h4 := hE4_lt S
    change 1400000000000 * (∑ c ∈ small, _) + 1300000000 * E4 S + 1200000 * E5 S + 1100 * E6 S + E7 S < 1500000000000000
    nlinarith
  let E (S : Fin 13 → Finset (Fin 6)) : ℕ :=
    1500000000000000 * E1 S + 1400000000000 * E2 S + 1300000000 * E4 S + 1200000 * E5 S + 1100 * E6 S + E7 S
  let P (e : ℕ) : Prop := ∃ S, Valid S ∧ E S = e
  have hPex : ∃ e, P e := by obtain ⟨S, hS⟩ := hex0; exact ⟨E S, S, hS, rfl⟩
  obtain ⟨S, hVS, hSE⟩ := Nat.find_spec hPex
  have hmin : ∀ S', Valid S' → E S ≤ E S' := fun S' hV' => by
    rw [hSE]; exact Nat.find_min' hPex ⟨S', hV', rfl⟩
  have hminE1 : ∀ S', Valid S' → E1 S ≤ E1 S' := fun S' hV' => by
    have hm := hmin S' hV'; have hlt := hE2_lt S'; dsimp only [E] at hm; omega
  have hminE2 : ∀ S', Valid S' → E1 S' = E1 S → E2 S ≤ E2 S' := fun S' hV' h1 => by
    have hm := hmin S' hV'; have hlt := hE4_lt S'; dsimp only [E] at hm; omega
  have hminE4 : ∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S ≤ E4 S' := fun S' hV' h1 h2 => by
    have hm := hmin S' hV'; have hlt := hE5_lt S'; dsimp only [E] at hm; omega
  have hminE5 : ∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S ≤ E5 S' :=
    fun S' hV' h1 h2 h4 => by
      have hm := hmin S' hV'; have hlt := hE6_lt S'; dsimp only [E] at hm; omega
  have hminE6 : ∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S' = E5 S → E6 S ≤ E6 S' :=
    fun S' hV' h1 h2 h4 h5 => by
      have hm := hmin S' hV'; have hlt := hE7_lt S'; dsimp only [E] at hm; omega
  have hminE7 : ∀ S', Valid S' → E1 S' = E1 S → E2 S' = E2 S → E4 S' = E4 S → E5 S' = E5 S → E6 S' = E6 S → E7 S ≤ E7 S' :=
    fun S' hV' h1 h2 h4 h5 h6 => by
      have hm := hmin S' hV'; dsimp only [E] at hm; omega
  let step : Fin 6 → Fin 6 → Prop := fun c1 c2 =>
    ∃ v : Fin 13, c1 ∈ S v ∧ c1 ∉ forced v ∧ c2 ∉ S v ∧ c2 ∉ forbid v
  have hsplit_univ : ∀ (c1 c2 : Fin 6), c1 ≠ c2 → ∀ f : Fin 6 → ℕ,
      ∑ c : Fin 6, f c = f c1 + f c2 + ∑ c ∈ (Finset.univ.erase c1).erase c2, f c := fun c1 c2 hne f => by
    rw [← add_sum_erase Finset.univ f (mem_univ c1),
        ← add_sum_erase (Finset.univ.erase c1) f (mem_erase.mpr ⟨hne.symm, mem_univ c2⟩)]
    ring
  have hno_path_E1 : ∀ c_hi c_end : Fin 6,
      load S c_end + w c_end + 2 ≤ load S c_hi + w c_hi →
      ¬ Relation.ReflTransGen step c_hi c_end := by
    intro c_hi c_end hgap hreach
    have hne_he : c_hi ≠ c_end := fun h => by rw [h] at hgap; omega
    obtain ⟨S', h1, h2, h3, hpos_hi, hload_hi, hload_end, hload_other⟩ :=
      exists_path_shift forbid forced need S hVS.1 hVS.2.1 hVS.2.2 c_hi c_end hne_he hreach
    have hpos_hi' : 1 ≤ load S c_hi := hpos_hi
    have hload_hi' : load S' c_hi = load S c_hi - 1 := hload_hi
    have hload_end' : load S' c_end = load S c_end + 1 := hload_end
    have hload_other' : ∀ c, c ≠ c_hi → c ≠ c_end → load S' c = load S c := hload_other
    have hrest : ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, (load S' c + w c) ^ 2 =
        ∑ c ∈ (Finset.univ.erase c_hi).erase c_end, (load S c + w c) ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hload_other' c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    have hsq : (load S c_hi - 1 + w c_hi) ^ 2 + (load S c_end + 1 + w c_end) ^ 2 <
        (load S c_hi + w c_hi) ^ 2 + (load S c_end + w c_end) ^ 2 := by
      zify [hpos_hi']; nlinarith
    have hE1_lt : E1 S' < E1 S := by
      change ∑ c : Fin 6, (load S' c + w c) ^ 2 < ∑ c : Fin 6, (load S c + w c) ^ 2
      rw [hsplit_univ c_hi c_end hne_he (fun c => (load S c + w c) ^ 2),
          hsplit_univ c_hi c_end hne_he (fun c => (load S' c + w c) ^ 2),
          hrest, hload_hi', hload_end']
      omega
    have := hminE1 S' ⟨h1, h2, h3⟩; omega
  have hcut_all : ∀ c_hi : Fin 6, ∃ R : Finset (Fin 6),
      c_hi ∈ R ∧
      (∀ c ∈ R, load S c_hi + w c_hi - 1 ≤ load S c + w c) ∧
      (c_hi ∈ small → ∀ c ∈ R, c ∈ big → load S c_hi + w c_hi ≤ load S c + w c) ∧
      (c_hi ∈ small → ∀ c ∈ R, c ∈ small →
        load S c + w c + 1 = load S c_hi + w c_hi → load S c_hi ≤ load S c + 1) ∧
      (∀ c ∈ R, ∀ v : Fin 13, c ∈ S v → c ∉ forced v →
        ∀ c' ∉ R, c' ∈ S v ∨ c' ∈ forbid v) := by
    intro c_hi
    let R : Finset (Fin 6) := Finset.univ.filter fun c => Relation.ReflTransGen step c_hi c
    refine ⟨R, mem_filter.mpr ⟨mem_univ _, Relation.ReflTransGen.refl⟩, ?_, ?_, ?_, ?_⟩
    · intro c hcR; by_contra hlt
      exact hno_path_E1 c_hi c (by omega) (mem_filter.mp hcR).2
    · intro hhi_sm c hcR hc_big
      have hge1 : load S c_hi + w c_hi - 1 ≤ load S c + w c := by
        by_contra hlt; exact hno_path_E1 c_hi c (by omega) (mem_filter.mp hcR).2
      by_contra hlt
      have heq1 : load S c + w c + 1 = load S c_hi + w c_hi := by omega
      have hne_he : c_hi ≠ c := fun h => disjoint_left.mp hsmall_disj hhi_sm (h ▸ hc_big)
      obtain ⟨S', h1, h2, h3, hpos_hi, hload_hi, hload_end, hload_other⟩ :=
        exists_path_shift forbid forced need S hVS.1 hVS.2.1 hVS.2.2 c_hi c hne_he (mem_filter.mp hcR).2
      have hpos_hi' : 1 ≤ load S c_hi := hpos_hi
      have hload_hi' : load S' c_hi = load S c_hi - 1 := hload_hi
      have hload_end' : load S' c = load S c + 1 := hload_end
      have hload_other' : ∀ x, x ≠ c_hi → x ≠ c → load S' x = load S x := hload_other
      have hE1_eq : E1 S' = E1 S := by
        have hrest : ∑ x ∈ (Finset.univ.erase c_hi).erase c, (load S' x + w x) ^ 2 =
            ∑ x ∈ (Finset.univ.erase c_hi).erase c, (load S x + w x) ^ 2 :=
          sum_congr rfl fun x hx => by
            rw [hload_other' x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
        have hsq : (load S c_hi - 1 + w c_hi) ^ 2 + (load S c + 1 + w c) ^ 2 =
            (load S c_hi + w c_hi) ^ 2 + (load S c + w c) ^ 2 := by
          zify [hpos_hi']; nlinarith
        change ∑ x : Fin 6, (load S' x + w x) ^ 2 = ∑ x : Fin 6, (load S x + w x) ^ 2
        rw [hsplit_univ c_hi c hne_he (fun x => (load S x + w x) ^ 2),
            hsplit_univ c_hi c hne_he (fun x => (load S' x + w x) ^ 2),
            hrest, hload_hi', hload_end']; omega
      have hE2_lt : E2 S' < E2 S := by
        have hrest : ∑ x ∈ small.erase c_hi, (load S' x) ^ 2 = ∑ x ∈ small.erase c_hi, (load S x) ^ 2 :=
          sum_congr rfl fun x hx => by
            rw [hload_other' x (mem_erase.mp hx).1
              (fun h => disjoint_left.mp hsmall_disj (mem_erase.mp hx).2 (h ▸ hc_big))]
        have hsq : (load S c_hi - 1) ^ 2 < (load S c_hi) ^ 2 := by zify [hpos_hi']; nlinarith
        change ∑ x ∈ small, (load S' x) ^ 2 < ∑ x ∈ small, (load S x) ^ 2
        rw [← add_sum_erase small (fun x => (load S x) ^ 2) hhi_sm,
            ← add_sum_erase small (fun x => (load S' x) ^ 2) hhi_sm,
            hrest, hload_hi']; omega
      have := hminE2 S' ⟨h1, h2, h3⟩ hE1_eq; omega
    · intro hhi_sm c hcR hc_sm heq1
      by_contra hlt
      have hgap2 : load S c + 2 ≤ load S c_hi := by omega
      have hne_he : c_hi ≠ c := fun h => by rw [h] at hgap2; omega
      obtain ⟨S', h1, h2, h3, hpos_hi, hload_hi, hload_end, hload_other⟩ :=
        exists_path_shift forbid forced need S hVS.1 hVS.2.1 hVS.2.2 c_hi c hne_he (mem_filter.mp hcR).2
      have hpos_hi' : 1 ≤ load S c_hi := hpos_hi
      have hload_hi' : load S' c_hi = load S c_hi - 1 := hload_hi
      have hload_end' : load S' c = load S c + 1 := hload_end
      have hload_other' : ∀ x, x ≠ c_hi → x ≠ c → load S' x = load S x := hload_other
      have hE1_eq : E1 S' = E1 S := by
        have hrest : ∑ x ∈ (Finset.univ.erase c_hi).erase c, (load S' x + w x) ^ 2 =
            ∑ x ∈ (Finset.univ.erase c_hi).erase c, (load S x + w x) ^ 2 :=
          sum_congr rfl fun x hx => by
            rw [hload_other' x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
        have hsq : (load S c_hi - 1 + w c_hi) ^ 2 + (load S c + 1 + w c) ^ 2 =
            (load S c_hi + w c_hi) ^ 2 + (load S c + w c) ^ 2 := by
          zify [hpos_hi']; nlinarith
        change ∑ x : Fin 6, (load S' x + w x) ^ 2 = ∑ x : Fin 6, (load S x + w x) ^ 2
        rw [hsplit_univ c_hi c hne_he (fun x => (load S x + w x) ^ 2),
            hsplit_univ c_hi c hne_he (fun x => (load S' x + w x) ^ 2),
            hrest, hload_hi', hload_end']; omega
      have hE2_lt : E2 S' < E2 S := by
        have hsp_sm : ∀ f : Fin 6 → ℕ, ∑ x ∈ small, f x =
            f c_hi + f c + ∑ x ∈ (small.erase c_hi).erase c, f x := fun f => by
          rw [← add_sum_erase small f hhi_sm,
              ← add_sum_erase (small.erase c_hi) f (mem_erase.mpr ⟨hne_he.symm, hc_sm⟩)]
          ring
        have hrest : ∑ x ∈ (small.erase c_hi).erase c, (load S' x) ^ 2 =
            ∑ x ∈ (small.erase c_hi).erase c, (load S x) ^ 2 :=
          sum_congr rfl fun x hx => by
            rw [hload_other' x (mem_erase.mp (mem_erase.mp hx).2).1 (mem_erase.mp hx).1]
        have hsq : (load S c_hi - 1) ^ 2 + (load S c + 1) ^ 2 <
            (load S c_hi) ^ 2 + (load S c) ^ 2 := by zify [hpos_hi']; nlinarith
        change ∑ x ∈ small, (load S' x) ^ 2 < ∑ x ∈ small, (load S x) ^ 2
        rw [hsp_sm (fun x => (load S x) ^ 2), hsp_sm (fun x => (load S' x) ^ 2),
            hrest, hload_hi', hload_end']; omega
      have := hminE2 S' ⟨h1, h2, h3⟩ hE1_eq; omega
    · intro c hcR v hvS hvnf c' hc'notR
      by_contra hboth; push Not at hboth
      exact hc'notR (mem_filter.mpr ⟨mem_univ _,
        Relation.ReflTransGen.tail (mem_filter.mp hcR).2 ⟨v, hvS, hvnf, hboth.1, hboth.2⟩⟩)
  exact ⟨S, hVS, hminE1, hminE2, hminE4, hminE5, hminE6, hminE7, hcut_all⟩

end E19H42TwoFoursH4Sched

namespace E19H42TwoFoursH4Main

open Finset E19H42TwoFoursH4 E19H42TwoFoursH4Sched
open scoped Classical

/-- Bridge from any schedule `S : Fin 13 → Finset (Fin 6)` and round ordering `ord : Fin 6 ≃ Fin 6`
satisfying the dynamic-future staircase count condition to `False` (via `build_precover_dynamic_future`
and `close_of_k7_solo_bstar`). -/
lemma close_of_schedule (L L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (bstar bother : Finset (Fin 13)) (hbstarL : bstar ∈ L) (hbotherL : bother ∈ L)
    (hbbne : bstar ≠ bother) (hbstar4 : bstar.card = 4) (hbother4 : bother.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ bstar → b ≠ bother → b.card ≤ 3)
    (hdeg : ∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3)
    (hMcore : ∃ M ⊆ L, (∀ a ∈ L3, a ∈ M) ∧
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
            fun e => x ∈ e ∧ e ⊆ B).card ≤ 1)
    (c3 : ↑L3 → Fin 7)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc6 : ∀ A : ↑L3, c3 A = 6 ↔ A.1 = bstar)
    (U : Fin 6 → Finset (Fin 13))
    (hU : ∀ c : Fin 6, ∀ A : ↑L3, c3 A = c.castSucc → A.1 ⊆ U c)
    (s0 : Fin 13)
    (S : Fin 13 → Finset (Fin 6))
    (ord : Fin 6 ≃ Fin 6)
    (hS_card : ∀ v : Fin 13,
      let d3v := (L3.filter fun b => v ∈ b).card
      let d2v := 12 - 2 * d3v - (if v ∈ bstar then 1 else 0) - (if v ∈ bother then 1 else 0)
      let basev := if v ∈ bstar ∧ v ≠ s0 then 5 else 6
      (S v).card = d2v - basev)
    (hS_disj : ∀ v : Fin 13, ∀ c ∈ S v, v ∉ U c)
    (hstair : ∀ idx : Fin 6, ∀ b : ℕ,
      let c := ord idx
      ((Finset.univ.filter fun v : Fin 13 => c ∈ S v).filter fun v : Fin 13 =>
        (if v ∈ bstar ∧ v ≠ s0 then 5 else 6) + 1 +
          (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ord j ∈ S v).card - (U c).card ≤ b).card ≤ b) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  let d3 : Fin 13 → ℕ := fun v => (L3.filter fun b => v ∈ b).card
  let d2 : Fin 13 → ℕ := fun v => 12 - 2 * d3 v - (if v ∈ bstar then 1 else 0) - (if v ∈ bother then 1 else 0)
  let base : Fin 13 → ℕ := fun v => if v ∈ bstar ∧ v ≠ s0 then 5 else 6
  let need : Fin 13 → ℕ := fun v => d2 v - base v
  let A : Fin 6 → Finset (Fin 13) := fun idx => Finset.univ.filter fun v : Fin 13 => ord idx ∈ S v
  have hA_card_eq : ∀ v : Fin 13, (Finset.univ.filter fun idx : Fin 6 => v ∈ A idx).card = need v := by
    intro v
    have hbij : (Finset.univ.filter fun idx : Fin 6 => v ∈ A idx).card = (S v).card := by
      refine card_bij (fun idx _ => ord idx)
        (fun idx hidx => (mem_filter.mp (mem_filter.mp hidx).2).2)
        (fun i _ j _ h => ord.injective h)
        (fun c hc => ⟨ord.symm c, mem_filter.mpr ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, by simp [hc]⟩⟩,
          ord.apply_symm_apply c⟩)
    rw [hbij]; exact hS_card v
  have hpf_eq : ∀ (v : Fin 13) (idx : Fin 6), v ∈ A idx →
      (Finset.univ.filter fun t' : Fin 6 => t'.1 < idx.1 ∧ v ∈ A t').card +
      (Finset.univ.filter fun t' : Fin 6 => idx.1 < t'.1 ∧ v ∈ A t').card + 1 = need v := by
    intro v idx hv
    let all := Finset.univ.filter fun t' : Fin 6 => v ∈ A t'
    let lt := Finset.univ.filter fun t' : Fin 6 => t'.1 < idx.1 ∧ v ∈ A t'
    let gt := Finset.univ.filter fun t' : Fin 6 => idx.1 < t'.1 ∧ v ∈ A t'
    have hpart : all = insert idx (lt ∪ gt) := by
      ext t; simp only [all, lt, gt, mem_filter, mem_univ, true_and, mem_insert, mem_union]
      constructor
      · intro ht
        rcases lt_trichotomy t.1 idx.1 with h1 | h2 | h3
        · exact Or.inr (Or.inl ⟨h1, ht⟩)
        · exact Or.inl (Fin.ext h2)
        · exact Or.inr (Or.inr ⟨h3, ht⟩)
      · rintro (rfl | ⟨_, ht⟩ | ⟨_, ht⟩) <;> assumption
    have hdisj : Disjoint lt gt := disjoint_left.mpr fun t h1 h2 => by
      have := (mem_filter.mp h1).2.1; have := (mem_filter.mp h2).2.1; omega
    have hnot : idx ∉ lt ∪ gt := by
      simp only [lt, gt, mem_union, mem_filter]; rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> omega
    have hc := congrArg Finset.card hpart
    rw [card_insert_of_notMem hnot, card_union_of_disjoint hdisj] at hc
    have hall_eq : all.card = need v := hA_card_eq v
    dsimp only [lt, gt] at hc; omega
  obtain ⟨N6, hN6_sub, hN6_match, hN6_disjU, hN6_pdisj, hN6_cov⟩ :=
    build_precover_dynamic_future L U ord ord.injective need A (fun v => le_of_eq (hA_card_eq v).symm)
      (fun idx => by
        let sc : Fin 13 → ℕ := fun v =>
          base v + 1 + (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ord j ∈ S v).card - (U (ord idx)).card
        obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A idx) sc (hstair idx)
        refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
        have hfi_mem : f i ∈ A idx := hfimg ▸ mem_image_of_mem f (mem_univ i)
        have hfi_S : ord idx ∈ S (f i) := (mem_filter.mp hfi_mem).2
        have hfi_notU : f i ∉ U (ord idx) := hS_disj (f i) (ord idx) hfi_S
        have hav := avail_lb_two L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4
          hb3 (U (ord idx)) (f i) hfi_notU
        have hpf := hpf_eq (f i) idx hfi_mem
        have hmin_le : min (Finset.univ.filter fun t' : Fin 6 => t'.1 < idx.1 ∧ f i ∉ U (ord t')).card
            (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => idx.1 < t'.1 ∧ f i ∈ A t').card) ≤
            need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => idx.1 < t'.1 ∧ f i ∈ A t').card :=
          min_le_right _ _
        have hfut_eq : (Finset.univ.filter fun j : Fin 6 => idx < j ∧ ord j ∈ S (f i)).card =
            (Finset.univ.filter fun t' : Fin 6 => idx.1 < t'.1 ∧ f i ∈ A t').card := by
          congr 1; ext j; simp only [A, mem_filter, mem_univ, true_and]; rfl
        have h1 := hfi i
        have hpos_need : 1 ≤ need (f i) := by
          have := hA_card_eq (f i)
          have hpos : 1 ≤ (Finset.univ.filter fun t' : Fin 6 => f i ∈ A t').card :=
            card_pos.mpr ⟨idx, mem_filter.mpr ⟨mem_univ _, hfi_mem⟩⟩
          omega
        change d2 (f i) - (U (ord idx)).card ≤ _ at hav
        dsimp only [sc] at h1
        rw [hfut_eq] at h1
        have hneed_def : need (f i) = d2 (f i) - base (f i) := rfl
        have hbase_le : base (f i) + need (f i) = d2 (f i) := by omega
        omega)
  let N0 : Fin 7 → Finset (Finset (Fin 13)) := fun c => if h : c.1 < 6 then N6 ⟨c.1, h⟩ else ∅
  have hbi_eq : Finset.univ.biUnion N0 = Finset.univ.biUnion N6 := by
    ext e; simp only [mem_biUnion, mem_univ, true_and, N0]
    constructor
    · rintro ⟨c, hc⟩; split_ifs at hc with h
      · exact ⟨⟨c.1, h⟩, hc⟩
      · exact absurd hc (notMem_empty _)
    · rintro ⟨c, hc⟩; exact ⟨c.castSucc, by simp [c.2, hc]⟩
  have hN0_6 : N0 6 = ∅ := by simp [N0]
  refine close_of_k7_solo_bstar L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4
    hb3 hdeg hMcore c3 hc3 (fun A h => (hc6 A).mp h) N0
    (fun c => by dsimp only [N0]; split_ifs with h; exact hN6_sub _; exact empty_subset _)
    (fun c e₁ h1 e₂ h2 hne => by
      dsimp only [N0] at h1 h2; split_ifs at h1 h2 with h
      · exact hN6_match _ e₁ h1 e₂ h2 hne
      · exact absurd h1 (notMem_empty _))
    (fun A e he => by
      dsimp only [N0] at he; split_ifs at he with h
      · have hA_sub : A.1 ⊆ U ⟨(c3 A).1, h⟩ := hU ⟨(c3 A).1, h⟩ A (Fin.ext rfl)
        exact (hN6_disjU ⟨(c3 A).1, h⟩ e he).symm.mono_left hA_sub
      · exact absurd he (notMem_empty _))
    (fun c₁ c₂ hne => by
      dsimp only [N0]; split_ifs with h1 h2 h3
      · exact hN6_pdisj ⟨c₁.1, h1⟩ ⟨c₂.1, h2⟩ (fun h => hne (Fin.ext (Fin.mk.inj h)))
      · exact disjoint_empty_right _
      · exact disjoint_empty_left _
      · exact disjoint_empty_left _)
    hN0_6 s0
    (fun v _ => by
      have h12 := deg_eq_12_n4_two L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4 hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN6_cov v
      rw [← hbi_eq] at hcv
      have hd3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = d3 v := rfl
      rw [hd3_eq] at h12
      dsimp only [need, d2, base] at hcv
      by_cases hvs : v = s0
      · subst hvs; by_cases hvb : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
          simp only [hvb, hbo, ne_eq, not_true_eq_false, and_false, ↓reduceIte] at h12 hcv <;> omega
      · by_cases hvb : v ∈ bstar <;> by_cases hbo : v ∈ bother <;>
          simp only [hvb, hbo, hvs, ne_eq, not_false_eq_true, and_true, ↓reduceIte] at h12 hcv <;> omega)
    (fun v _ hvb hvs => by
      have h12 := deg_eq_12_n4_two L hsize hlin hcov bstar bother hbstarL hbotherL hbbne hbstar4 hbother4 hb3 v
      have hsp := card_inter_add_card_sdiff (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion N0)
      have hcv := hN6_cov v
      rw [← hbi_eq] at hcv
      have hd3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = d3 v := rfl
      rw [hd3_eq] at h12
      dsimp only [need, d2, base] at hcv
      by_cases hbo : v ∈ bother <;>
        simp only [hvb, hbo, hvs, ne_eq, not_false_eq_true, and_self, ↓reduceIte] at h12 hcv <;> omega)

/- ## Section 1: 1-Move and 2-Swap Optimality Lemmas -/

private lemma sq_shift_lt {a b : ℕ} (h : b + 2 ≤ a) :
    (a - 1) ^ 2 + (b + 1) ^ 2 < a ^ 2 + b ^ 2 := by
  have h1 : 1 ≤ a := by omega
  zify [h1]; nlinarith

/-- Helper: splitting a sum over `s : Finset (Fin 6)` at two distinct elements `c1, c2 ∈ s`. -/
lemma sum_split2 {s : Finset (Fin 6)} {c1 c2 : Fin 6} (h1 : c1 ∈ s) (h2 : c2 ∈ s) (hne : c1 ≠ c2)
    (f : Fin 6 → ℕ) :
    ∑ c ∈ s, f c = f c1 + f c2 + ∑ c ∈ (s.erase c1).erase c2, f c := by
  rw [← add_sum_erase s f h1, ← add_sum_erase (s.erase c1) f (mem_erase.mpr ⟨hne.symm, h2⟩)]
  ring

/-- Moving a single vertex `v` from `c1` to `c2` produces a valid schedule `S'` with predictable loads. -/
lemma move1_build
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ)
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (v : Fin 13) (c1 c2 : Fin 6)
    (hc1 : c1 ∈ S v) (hnf : c1 ∉ forced v) (hc2 : c2 ∉ S v) (hnotf : c2 ∉ forbid v) :
    let S' : Fin 13 → Finset (Fin 6) := Function.update S v (insert c2 ((S v).erase c1))
    ((∀ x, (S' x).card = need x) ∧ (∀ x, forced x ⊆ S' x) ∧ (∀ x, Disjoint (S' x) (forbid x))) ∧
    c1 ≠ c2 ∧
    1 ≤ (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card ∧
    (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x).card =
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card - 1 ∧
    (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x).card =
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + 1 ∧
    (∀ c : Fin 6, c ≠ c1 → c ≠ c2 →
      (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card =
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card) := by
  have hne : c1 ≠ c2 := fun h => hc2 (h ▸ hc1)
  intro S'
  have hV' : (∀ x, (S' x).card = need x) ∧ (∀ x, forced x ⊆ S' x) ∧ (∀ x, Disjoint (S' x) (forbid x)) := by
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_⟩
    · by_cases hx : x = v
      · subst hx; simp only [S', Function.update_self]
        rw [card_insert_of_notMem (fun h => hc2 (mem_erase.mp h).2), card_erase_of_mem hc1]
        have hpos : 1 ≤ (S x).card := card_pos.mpr ⟨c1, hc1⟩
        have := hV.1 x; omega
      · simp only [S', Function.update_of_ne hx]; exact hV.1 x
    · by_cases hx : x = v
      · subst hx; simp only [S', Function.update_self]
        intro c hc; exact mem_insert_of_mem (mem_erase.mpr ⟨fun h => hnf (h ▸ hc), hV.2.1 x hc⟩)
      · simp only [S', Function.update_of_ne hx]; exact hV.2.1 x
    · by_cases hx : x = v
      · subst hx; simp only [S', Function.update_self]
        exact disjoint_insert_left.mpr ⟨hnotf, (hV.2.2 x).mono_left (erase_subset _ _)⟩
      · simp only [S', Function.update_of_ne hx]; exact hV.2.2 x
  have hpos1 : 1 ≤ (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card :=
    card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hc1⟩⟩
  have hlc1 : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x).card =
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card - 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x) =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).erase v := by
      ext x; simp only [S', mem_filter, mem_univ, true_and, mem_erase]
      by_cases hx : x = v
      · subst hx; simp [hne]
      · simp [hx]
    rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hc1⟩)]
  have hlc2 : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x).card =
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + 1 := by
    have heq : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x) =
        insert v (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x) := by
      ext x; simp only [S', mem_filter, mem_univ, true_and, mem_insert]
      by_cases hx : x = v
      · subst hx; simp
      · simp [hx]
    rw [heq, card_insert_of_notMem (a := v) (fun h => hc2 (mem_filter.mp h).2)]
  have hloth : ∀ c : Fin 6, c ≠ c1 → c ≠ c2 →
      (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card =
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card := by
    intro c h1 h2; congr 1; ext x; simp only [S', mem_filter, mem_univ, true_and]
    by_cases hx : x = v
    · subst hx; simp [h1, h2]
    · simp [Function.update_of_ne hx]
  exact ⟨hV', hne, hpos1, hlc1, hlc2, hloth⟩

/-- 1-move bound on `E1`: any movable `(v, c1 → c2)` implies `L c1 ≤ L c2 + 1`. -/
lemma move1_E1_bound
    (w : Fin 6 → ℕ) (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ)
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (hminE1 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 ≤
      ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2)
    (v : Fin 13) (c1 c2 : Fin 6)
    (hc1 : c1 ∈ S v) (hnf : c1 ∉ forced v) (hc2 : c2 ∉ S v) (hnotf : c2 ∉ forbid v) :
    (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card + w c1 ≤
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + w c2 + 1 := by
  let S' : Fin 13 → Finset (Fin 6) := Function.update S v (insert c2 ((S v).erase c1))
  obtain ⟨hV', hne, hpos1, hlc1, hlc2, hloth⟩ := move1_build forbid forced need S hV v c1 c2 hc1 hnf hc2 hnotf
  have hle := hminE1 S' hV'
  rw [sum_split2 (mem_univ c1) (mem_univ c2) hne, sum_split2 (mem_univ c1) (mem_univ c2) hne] at hle
  have hrest : ∑ c ∈ (Finset.univ.erase c1).erase c2,
      ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
      ∑ c ∈ (Finset.univ.erase c1).erase c2,
      ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 :=
    sum_congr rfl fun c hc => by
      rw [hloth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
  rw [hrest, hlc1, hlc2] at hle
  by_contra hgt
  have hsq : ((Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card - 1 + w c1) ^ 2 +
      ((Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + 1 + w c2) ^ 2 <
      ((Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card + w c1) ^ 2 +
      ((Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + w c2) ^ 2 := by
    zify [hpos1]; nlinarith
  omega

/-- 1-move within `big` when `L c2 + 1 = L c1`: preserves `E1, E2` and all `isBad`/`low2` flags,
bounding `badCnt c1 ≤ badCnt c2 + 1` (if `isBad S v`) and `low2Cnt c1 ≤ low2Cnt c2 + 1` (if `¬ isBad S v` and `low2 S v`). -/
lemma move1_big_E4_E5
    (w : Fin 6 → ℕ) (small big : Finset (Fin 6)) (hdisj : Disjoint small big)
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ) (bstarNoS0 : Finset (Fin 13))
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (hminE4 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
       ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2) →
      (∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
       ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2) →
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 ≤
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2)
    (hminE5 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
       ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2) →
      (∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
       ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2) →
      (∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
       ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2) →
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ (S x ∩ small).card ≤ 1).card ^ 2 ≤
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ small).card ≤ 1).card ^ 2)
    (v : Fin 13) (c1 c2 : Fin 6) (hc1b : c1 ∈ big) (hc2b : c2 ∈ big)
    (hLeq : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + w c2 + 1 =
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card + w c1)
    (hc1 : c1 ∈ S v) (hnf : c1 ∉ forced v) (hc2 : c2 ∉ S v) (hnotf : c2 ∉ forbid v) :
    (((v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S v) small) →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ≤
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card + 1) ∧
    (¬ ((v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S v) small) → (S v ∩ small).card ≤ 1 →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ (S x ∩ small).card ≤ 1).card ≤
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ (S x ∩ small).card ≤ 1).card + 1) := by
  let S' : Fin 13 → Finset (Fin 6) := Function.update S v (insert c2 ((S v).erase c1))
  obtain ⟨hV', hne, hpos1, hlc1, hlc2, hloth⟩ := move1_build forbid forced need S hV v c1 c2 hc1 hnf hc2 hnotf
  have hE1_eq : ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
      ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 := by
    rw [sum_split2 (mem_univ c1) (mem_univ c2) hne, sum_split2 (mem_univ c1) (mem_univ c2) hne]
    have hrest : ∑ c ∈ (Finset.univ.erase c1).erase c2,
        ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
        ∑ c ∈ (Finset.univ.erase c1).erase c2,
        ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 :=
      sum_congr rfl fun c hc => by
        rw [hloth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1]
    rw [hrest, hlc1, hlc2]
    have hsq : ((Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card - 1 + w c1) ^ 2 +
        ((Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + 1 + w c2) ^ 2 =
        ((Finset.univ.filter fun x : Fin 13 => c1 ∈ S x).card + w c1) ^ 2 +
        ((Finset.univ.filter fun x : Fin 13 => c2 ∈ S x).card + w c2) ^ 2 := by
      zify [hpos1]; nlinarith
    omega
  have hE2_eq : ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
      ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2 :=
    sum_congr rfl fun c hc => by
      rw [hloth c (fun h => disjoint_left.mp hdisj hc (h ▸ hc1b))
        (fun h => disjoint_left.mp hdisj hc (h ▸ hc2b))]
  have hsm_eq : ∀ x : Fin 13, S' x ∩ small = S x ∩ small := fun x => by
    by_cases hx : x = v
    · subst hx; ext c; simp only [S', Function.update_self, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hcS⟩, hcs⟩
        · exact absurd hc2b (disjoint_left.mp hdisj hcs)
        · exact ⟨hcS, hcs⟩
      · rintro ⟨hcS, hcs⟩
        exact ⟨Or.inr ⟨fun h => disjoint_left.mp hdisj hcs (h ▸ hc1b), hcS⟩, hcs⟩
    · simp only [S', Function.update_of_ne hx]
  have hdisj_iff : ∀ x : Fin 13, Disjoint (S' x) small ↔ Disjoint (S x) small := fun x => by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty, hsm_eq x]
  have hfilt_shift : ∀ (P : Fin 13 → Prop), P v →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card - 1 ∧
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 1 ∧
      (∀ c : Fin 6, c ≠ c1 → c ≠ c2 →
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card) ∧
      1 ≤ (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card := by
    intro P hPv
    refine ⟨?_, ?_, ?_, card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hc1, hPv⟩⟩⟩
    · have heq : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x) =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).erase v := by
        ext x; simp only [S', mem_filter, mem_univ, true_and, mem_erase]
        by_cases hx : x = v
        · subst hx; simp [hne]
        · simp [Function.update_of_ne hx, hx]
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hc1, hPv⟩)]
    · have heq : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x) =
          insert v (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x) := by
        ext x; simp only [S', mem_filter, mem_univ, true_and, mem_insert]
        by_cases hx : x = v
        · subst hx; simp [hPv]
        · simp [Function.update_of_ne hx, hx]
      rw [heq, card_insert_of_notMem (a := v) (fun h => hc2 (mem_filter.mp h).2.1)]
    · intro c h1 h2; congr 1; ext x; simp only [S', mem_filter, mem_univ, true_and]
      by_cases hx : x = v
      · subst hx; simp [h1, h2]
      · simp [Function.update_of_ne hx]
  constructor
  · intro hvBad
    let P : Fin 13 → Prop := fun x => (x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small
    have hE4_le := hminE4 S' hV' hE1_eq hE2_eq
    have hcongr : ∀ c : Fin 6,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
          ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card =
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card := fun c => by
      congr 1; ext x; simp only [P, mem_filter, mem_univ, true_and, hdisj_iff x]
    have hE4_rw : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 :=
      sum_congr rfl fun c _ => by rw [hcongr c]
    rw [hE4_rw] at hE4_le
    obtain ⟨hs1, hs2, hsoth, hposP⟩ := hfilt_shift P hvBad
    rw [sum_split2 hc1b hc2b hne, sum_split2 hc1b hc2b hne] at hE4_le
    have hrest : ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 =
        ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card ^ 2 :=
      sum_congr rfl fun c hc => congrArg (· ^ 2) (by
        convert hsoth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1)
    have hE4_le' :
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card ^ 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 := by
      convert hE4_le using 2
    have hs1' : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card - 1 := by convert hs1
    have hs2' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 1 := by convert hs2
    rw [hrest, hs1', hs2'] at hE4_le'
    by_contra hgt
    have hgt' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card := by
      have h1 : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
            ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card := by congr 1
      have h2 : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧
            ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card := by congr 1
      omega
    have hsq := sq_shift_lt hgt'
    omega
  · intro hvNotBad hvLow2
    have hE4_eq : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 :=
      sum_congr rfl fun c _ => by
        congr 2; ext x; simp only [mem_filter, mem_univ, true_and, hdisj_iff x]
        by_cases hx : x = v
        · subst hx; simp [hvNotBad]
        · simp [S', Function.update_of_ne hx]
    let Q : Fin 13 → Prop := fun x => (S x ∩ small).card ≤ 1
    have hE5_le := hminE5 S' hV' hE1_eq hE2_eq hE4_eq
    have hE5_rw : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ small).card ≤ 1).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 :=
      sum_congr rfl fun c _ => by
        congr 2; ext x; simp only [Q, mem_filter, mem_univ, true_and, hsm_eq x]
    rw [hE5_rw] at hE5_le
    obtain ⟨hs1, hs2, hsoth, hposQ⟩ := hfilt_shift Q hvLow2
    rw [sum_split2 hc1b hc2b hne, sum_split2 hc1b hc2b hne] at hE5_le
    have hrest : ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 =
        ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ Q x).card ^ 2 :=
      sum_congr rfl fun c hc => congrArg (· ^ 2) (by
        convert hsoth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1)
    have hE5_le' :
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ Q x).card ^ 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ Q x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ Q x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 := by
      convert hE5_le using 2
    have hs1' : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ Q x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card - 1 := by convert hs1
    have hs2' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ Q x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card + 1 := by convert hs2
    rw [hrest, hs1', hs2'] at hE5_le'
    by_contra hgt
    have hgt' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card + 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card := by
      have h1 : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ (S x ∩ small).card ≤ 1).card := by congr 1
      have h2 : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card =
          (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ (S x ∩ small).card ≤ 1).card := by congr 1
      omega
    have hsq := sq_shift_lt hgt'
    omega

/-- Swapping `v` (`c1 → c2`) and `u` (`c2 → c1`) for `v ≠ u` produces a valid schedule `S'`
with EVERY color's load unchanged (`E1` and `E2` unchanged!). -/
lemma swap2_build
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ)
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (v u : Fin 13) (hvu : v ≠ u) (c1 c2 : Fin 6)
    (hvc1 : c1 ∈ S v) (hvnf : c1 ∉ forced v) (hvc2 : c2 ∉ S v) (hvnotf : c2 ∉ forbid v)
    (huc2 : c2 ∈ S u) (hunf : c2 ∉ forced u) (huc1 : c1 ∉ S u) (hunotf : c1 ∉ forbid u) :
    let S1 : Fin 13 → Finset (Fin 6) := Function.update S v (insert c2 ((S v).erase c1))
    let S' : Fin 13 → Finset (Fin 6) := Function.update S1 u (insert c1 ((S u).erase c2))
    ((∀ x, (S' x).card = need x) ∧ (∀ x, forced x ⊆ S' x) ∧ (∀ x, Disjoint (S' x) (forbid x))) ∧
    c1 ≠ c2 ∧
    (∀ c : Fin 6, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card =
      (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card) := by
  intro S1 S'
  obtain ⟨hV1, hne, hpos1, hlc1, hlc2, hloth1⟩ := move1_build forbid forced need S hV v c1 c2 hvc1 hvnf hvc2 hvnotf
  have hS1u : S1 u = S u := Function.update_of_ne hvu.symm _ _
  have huc2' : c2 ∈ S1 u := hS1u ▸ huc2
  have huc1' : c1 ∉ S1 u := hS1u ▸ huc1
  have hS'eq : S' = Function.update S1 u (insert c1 ((S1 u).erase c2)) := by simp only [S', hS1u]
  obtain ⟨hV2, _, _, hlc2', hlc1', hloth2⟩ := move1_build forbid forced need S1 hV1 u c2 c1 huc2' hunf huc1' hunotf
  rw [← hS'eq] at hV2 hlc2' hlc1' hloth2
  refine ⟨hV2, hne, fun c => ?_⟩
  by_cases h1 : c = c1
  · subst h1; rw [hlc1', hlc1]; omega
  · by_cases h2 : c = c2
    · subst h2; rw [hlc2', hlc2]; omega
    · rw [hloth2 c h2 h1, hloth1 c h1 h2]

/-- Swapping a Type-II bad vertex `v ∈ A c1` (`c1 ∈ big`, `Disjoint (S v) small`) with `u ∈ A c_s`
(`c_s ∈ small`, `¬ isBad S u`, `2 ≤ (S u ∩ small).card`) strictly decreases `E4` while preserving `E1, E2`. -/
lemma swap_big_small_E4_absurd
    (w : Fin 6 → ℕ) (small big : Finset (Fin 6)) (hdisj : Disjoint small big)
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ) (bstarNoS0 : Finset (Fin 13))
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (hminE4 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
       ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2) →
      (∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
       ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2) →
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 ≤
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2)
    (v u : Fin 13) (c1 c_s : Fin 6) (hc1b : c1 ∈ big) (hcs : c_s ∈ small)
    (hvnotb : v ∉ bstarNoS0) (hvdisj : Disjoint (S v) small)
    (hvc1 : c1 ∈ S v) (hvnf : c1 ∉ forced v) (hvnotf : c_s ∉ forbid v)
    (hunotb : u ∉ bstarNoS0) (hu2sm : 2 ≤ (S u ∩ small).card)
    (hucs : c_s ∈ S u) (hunf : c_s ∉ forced u) (huc1 : c1 ∉ S u) (hunotf : c1 ∉ forbid u) :
    False := by
  have hvc_s : c_s ∉ S v := fun h => disjoint_left.mp hvdisj h hcs
  have hvu : v ≠ u := fun h => hvc_s (h ▸ hucs)
  let S1 : Fin 13 → Finset (Fin 6) := Function.update S v (insert c_s ((S v).erase c1))
  let S' : Fin 13 → Finset (Fin 6) := Function.update S1 u (insert c1 ((S u).erase c_s))
  obtain ⟨hV', _, hload_eq⟩ :=
    swap2_build forbid forced need S hV v u hvu c1 c_s hvc1 hvnf hvc_s hvnotf hucs hunf huc1 hunotf
  have hE1_eq : ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
      ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 :=
    sum_congr rfl fun c _ => by rw [hload_eq c]
  have hE2_eq : ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
      ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2 :=
    sum_congr rfl fun c _ => by rw [hload_eq c]
  have hE4_le := hminE4 S' hV' hE1_eq hE2_eq
  have hv_not_bad' : ¬ ((v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S' v) small) := by
    rintro (⟨h, _⟩ | hd)
    · exact hvnotb h
    · have hmem : c_s ∈ S' v := by
        simp only [S', S1, Function.update_of_ne hvu, Function.update_self, mem_insert, true_or]
      exact disjoint_left.mp hd hmem hcs
  have hu_not_bad' : ¬ ((u ∈ bstarNoS0 ∧ need u ≤ 2) ∨ Disjoint (S' u) small) := by
    rintro (⟨h, _⟩ | hd)
    · exact hunotb h
    · have hgt : 1 ≤ ((S u ∩ small).erase c_s).card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hucs, hcs⟩)]; omega
      obtain ⟨c', hc'⟩ := card_pos.mp hgt
      have hc'ne : c' ≠ c_s := (mem_erase.mp hc').1
      have hc'Su : c' ∈ S u := (mem_inter.mp (mem_erase.mp hc').2).1
      have hc'sm : c' ∈ small := (mem_inter.mp (mem_erase.mp hc').2).2
      have hmem : c' ∈ S' u := by
        simp only [S', Function.update_self, mem_insert, mem_erase]
        exact Or.inr ⟨hc'ne, hc'Su⟩
      exact disjoint_left.mp hd hmem hc'sm
  have hsub : ∀ c ∈ big,
      (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)) ⊆
      (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)) := by
    intro c _ x hx
    obtain ⟨_, hcx', hbx'⟩ := mem_filter.mp hx
    have hxv : x ≠ v := fun h => hv_not_bad' (h ▸ hbx')
    have hxu : x ≠ u := fun h => hu_not_bad' (h ▸ hbx')
    have hSx : S' x = S x := by simp only [S', S1, Function.update_of_ne hxu, Function.update_of_ne hxv]
    rw [hSx] at hcx' hbx'
    exact mem_filter.mpr ⟨mem_univ x, hcx', hbx'⟩
  have hstrict :
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card <
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card := by
    refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub c1 hc1b, fun heq => ?_⟩)
    have hmem : v ∈ Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small) :=
      mem_filter.mpr ⟨mem_univ v, hvc1, Or.inr hvdisj⟩
    rw [← heq] at hmem
    exact hv_not_bad' (mem_filter.mp hmem).2.2
  have hsum_lt :
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 <
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 := by
    refine sum_lt_sum (fun c hc => Nat.pow_le_pow_left (card_le_card (hsub c hc)) 2)
      ⟨c1, hc1b, by nlinarith⟩
  omega

/-- Swapping `v ∈ A c1` and `u ∈ A c2` within `big` (`c1 ≠ c2`): preserves `E1, E2` and all `isBad`/`low2` flags! -/
lemma swap_big_E4_E5
    (w : Fin 6 → ℕ) (small big : Finset (Fin 6)) (hdisj : Disjoint small big)
    (forbid forced : Fin 13 → Finset (Fin 6)) (need : Fin 13 → ℕ) (bstarNoS0 : Finset (Fin 13))
    (S : Fin 13 → Finset (Fin 6))
    (hV : (∀ v, (S v).card = need v) ∧ (∀ v, forced v ⊆ S v) ∧ (∀ v, Disjoint (S v) (forbid v)))
    (hminE4 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
       ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2) →
      (∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
       ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2) →
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 ≤
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2)
    (hminE5 : ∀ S' : Fin 13 → Finset (Fin 6), ((∀ v, (S' v).card = need v) ∧ (∀ v, forced v ⊆ S' v) ∧ (∀ v, Disjoint (S' v) (forbid v))) →
      (∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
       ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2) →
      (∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
       ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2) →
      (∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
       ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2) →
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ (S x ∩ small).card ≤ 1).card ^ 2 ≤
      ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ small).card ≤ 1).card ^ 2)
    (v u : Fin 13) (c1 c2 : Fin 6) (hc1b : c1 ∈ big) (hc2b : c2 ∈ big)
    (hvc1 : c1 ∈ S v) (hvnf : c1 ∉ forced v) (hvc2 : c2 ∉ S v) (hvnotf : c2 ∉ forbid v)
    (huc2 : c2 ∈ S u) (hunf : c2 ∉ forced u) (huc1 : c1 ∉ S u) (hunotf : c1 ∉ forbid u) :
    ((((v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S v) small) ∧
      ¬ ((u ∈ bstarNoS0 ∧ need u ≤ 2) ∨ Disjoint (S u) small)) →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ≤
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card + 1) ∧
    (((((v ∈ bstarNoS0 ∧ need v ≤ 2) ∨ Disjoint (S v) small) ↔
      ((u ∈ bstarNoS0 ∧ need u ≤ 2) ∨ Disjoint (S u) small)) ∧
      (S v ∩ small).card ≤ 1 ∧ ¬ ((S u ∩ small).card ≤ 1)) →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ (S x ∩ small).card ≤ 1).card ≤
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ (S x ∩ small).card ≤ 1).card + 1) := by
  have hvu : v ≠ u := fun h => huc1 (h ▸ hvc1)
  let S1 : Fin 13 → Finset (Fin 6) := Function.update S v (insert c2 ((S v).erase c1))
  let S' : Fin 13 → Finset (Fin 6) := Function.update S1 u (insert c1 ((S u).erase c2))
  obtain ⟨hV', hne, hload_eq⟩ :=
    swap2_build forbid forced need S hV v u hvu c1 c2 hvc1 hvnf hvc2 hvnotf huc2 hunf huc1 hunotf
  have hE1_eq : ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card + w c) ^ 2 =
      ∑ c : Fin 6, ((Finset.univ.filter fun x : Fin 13 => c ∈ S x).card + w c) ^ 2 :=
    sum_congr rfl fun c _ => by rw [hload_eq c]
  have hE2_eq : ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x).card ^ 2 =
      ∑ c ∈ small, (Finset.univ.filter fun x : Fin 13 => c ∈ S x).card ^ 2 :=
    sum_congr rfl fun c _ => by rw [hload_eq c]
  have hsm_eq : ∀ x : Fin 13, S' x ∩ small = S x ∩ small := fun x => by
    by_cases hxu : x = u
    · subst hxu; ext c; simp only [S', Function.update_self, mem_inter, mem_insert, mem_erase]
      constructor
      · rintro ⟨rfl | ⟨_, hcS⟩, hcs⟩
        · exact absurd hc1b (disjoint_left.mp hdisj hcs)
        · exact ⟨hcS, hcs⟩
      · rintro ⟨hcS, hcs⟩
        exact ⟨Or.inr ⟨fun h => disjoint_left.mp hdisj hcs (h ▸ hc2b), hcS⟩, hcs⟩
    · simp only [S', Function.update_of_ne hxu]
      by_cases hxv : x = v
      · subst hxv; ext c; simp only [S1, Function.update_self, mem_inter, mem_insert, mem_erase]
        constructor
        · rintro ⟨rfl | ⟨_, hcS⟩, hcs⟩
          · exact absurd hc2b (disjoint_left.mp hdisj hcs)
          · exact ⟨hcS, hcs⟩
        · rintro ⟨hcS, hcs⟩
          exact ⟨Or.inr ⟨fun h => disjoint_left.mp hdisj hcs (h ▸ hc1b), hcS⟩, hcs⟩
      · simp only [S1, Function.update_of_ne hxv]
  have hdisj_iff : ∀ x : Fin 13, Disjoint (S' x) small ↔ Disjoint (S x) small := fun x => by
    rw [Finset.disjoint_iff_inter_eq_empty, Finset.disjoint_iff_inter_eq_empty, hsm_eq x]
  have hfilt_swap : ∀ (P : Fin 13 → Prop), P v → ¬ P u →
      (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card - 1 ∧
      (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 1 ∧
      (∀ c : Fin 6, c ≠ c1 → c ≠ c2 →
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card) ∧
      1 ≤ (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card := by
    intro P hPv hnPu
    refine ⟨?_, ?_, ?_, card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvc1, hPv⟩⟩⟩
    · have heq : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x) =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).erase v := by
        ext x; simp only [S', S1, mem_filter, mem_univ, true_and, mem_erase]
        by_cases hxu : x = u
        · subst hxu; simp [hnPu]
        · by_cases hxv : x = v
          · subst hxv; simp [Function.update_of_ne hvu, hne]
          · simp [Function.update_of_ne hxu, Function.update_of_ne hxv, hxv]
      rw [heq, card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hvc1, hPv⟩)]
    · have heq : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x) =
          insert v (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x) := by
        ext x; simp only [S', S1, mem_filter, mem_univ, true_and, mem_insert]
        by_cases hxu : x = u
        · subst hxu; simp [hnPu, hvu.symm]
        · by_cases hxv : x = v
          · subst hxv; simp [Function.update_of_ne hvu, hPv]
          · simp [Function.update_of_ne hxu, Function.update_of_ne hxv, hxv]
      rw [heq, card_insert_of_notMem (a := v) (fun h => hvc2 (mem_filter.mp h).2.1)]
    · intro c h1 h2; congr 1; ext x; simp only [S', S1, mem_filter, mem_univ, true_and]
      by_cases hxu : x = u
      · subst hxu; simp [h1, h2]
      · by_cases hxv : x = v
        · subst hxv; simp [Function.update_of_ne hvu, h1, h2]
        · simp [Function.update_of_ne hxu, Function.update_of_ne hxv]
  constructor
  · rintro ⟨hvBad, huNotBad⟩
    let P : Fin 13 → Prop := fun x => (x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small
    have hE4_le := hminE4 S' hV' hE1_eq hE2_eq
    have hE4_rw : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 :=
      sum_congr rfl fun c _ => by congr 2; ext x; simp only [P, mem_filter, mem_univ, true_and, hdisj_iff x]
    rw [hE4_rw] at hE4_le
    obtain ⟨hs1, hs2, hsoth, hposP⟩ := hfilt_swap P hvBad huNotBad
    rw [sum_split2 hc1b hc2b hne, sum_split2 hc1b hc2b hne] at hE4_le
    have hrest : ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 =
        ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card ^ 2 :=
      sum_congr rfl fun c hc => congrArg (· ^ 2) (by
        convert hsoth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1)
    have hE4_le' :
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card ^ 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x).card ^ 2 := by
      convert hE4_le using 2
    have hs1' : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card - 1 := by convert hs1
    have hs2' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ P x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 1 := by convert hs2
    rw [hrest, hs1', hs2'] at hE4_le'
    by_contra hgt
    have hgt' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card + 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card := by
      have h1 : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧
            ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card := by congr 1
      have h2 : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ P x).card =
          (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧
            ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card := by congr 1
      omega
    have hsq := sq_shift_lt hgt'
    omega
  · rintro ⟨hbad_iff, hvLow2, huNotLow2⟩
    let P : Fin 13 → Prop := fun x => (x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small
    have hE4_eq : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧
        ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S x) small)).card ^ 2 := by
      refine sum_congr rfl fun c _ => ?_
      have hc_eq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
          ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)).card =
          (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card := by
        have h1 : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧
            ((x ∈ bstarNoS0 ∧ need x ≤ 2) ∨ Disjoint (S' x) small)) =
            Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x := by
          ext x; simp only [P, mem_filter, mem_univ, true_and, hdisj_iff x]
        rw [h1]
        by_cases hPv : P v
        · have hPu : P u := hbad_iff.mp hPv
          by_cases hcc1 : c = c1
          · subst hcc1
            have heq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x) =
                insert u ((Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).erase v) := by
              ext x; simp only [S', S1, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
              by_cases hxu : x = u
              · subst hxu; simp [hPu]
              · by_cases hxv : x = v
                · subst hxv; simp [Function.update_of_ne hvu, hne, hvu]
                · simp [Function.update_of_ne hxu, Function.update_of_ne hxv, hxu, hxv]
            rw [heq, card_insert_of_notMem (a := u) (fun h => huc1 (mem_filter.mp (mem_erase.mp h).2).2.1),
                card_erase_of_mem (mem_filter.mpr ⟨mem_univ v, hvc1, hPv⟩)]
            have hpos : 1 ≤ (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card :=
              card_pos.mpr ⟨v, mem_filter.mpr ⟨mem_univ v, hvc1, hPv⟩⟩
            omega
          · by_cases hcc2 : c = c2
            · subst hcc2
              have heq : (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ P x) =
                  insert v ((Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).erase u) := by
                ext x; simp only [S', S1, mem_filter, mem_univ, true_and, mem_insert, mem_erase]
                by_cases hxu : x = u
                · subst hxu; simp [hne.symm, hvu.symm]
                · by_cases hxv : x = v
                  · subst hxv; simp [Function.update_of_ne hvu, hPv]
                  · simp [Function.update_of_ne hxu, Function.update_of_ne hxv, hxu, hxv]
              rw [heq, card_insert_of_notMem (a := v) (fun h => hvc2 (mem_filter.mp (mem_erase.mp h).2).2.1),
                  card_erase_of_mem (mem_filter.mpr ⟨mem_univ u, huc2, hPu⟩)]
              have hpos : 1 ≤ (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ P x).card :=
                card_pos.mpr ⟨u, mem_filter.mpr ⟨mem_univ u, huc2, hPu⟩⟩
              omega
            · congr 1; ext x; simp only [S', S1, mem_filter, mem_univ, true_and]
              by_cases hxu : x = u
              · subst hxu; simp [hcc1, hcc2]
              · by_cases hxv : x = v
                · subst hxv; simp [Function.update_of_ne hvu, hcc1, hcc2]
                · simp [Function.update_of_ne hxu, Function.update_of_ne hxv]
        · have hnPu : ¬ P u := fun h => hPv (hbad_iff.mpr h)
          congr 1; ext x; simp only [S', S1, mem_filter, mem_univ, true_and]
          by_cases hxu : x = u
          · subst hxu; simp [hnPu]
          · by_cases hxv : x = v
            · subst hxv; simp [hPv]
            · simp [Function.update_of_ne hxu, Function.update_of_ne hxv]
      rw [hc_eq]
    let Q : Fin 13 → Prop := fun x => (S x ∩ small).card ≤ 1
    have hE5_le := hminE5 S' hV' hE1_eq hE2_eq hE4_eq
    have hE5_rw : ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ (S' x ∩ small).card ≤ 1).card ^ 2 =
        ∑ c ∈ big, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 :=
      sum_congr rfl fun c _ => by congr 2; ext x; simp only [Q, mem_filter, mem_univ, true_and, hsm_eq x]
    rw [hE5_rw] at hE5_le
    obtain ⟨hs1, hs2, hsoth, hposQ⟩ := hfilt_swap Q hvLow2 huNotLow2
    rw [sum_split2 hc1b hc2b hne, sum_split2 hc1b hc2b hne] at hE5_le
    have hrest : ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 =
        ∑ c ∈ (big.erase c1).erase c2,
        (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ Q x).card ^ 2 :=
      sum_congr rfl fun c hc => congrArg (· ^ 2) (by
        convert hsoth c (mem_erase.mp (mem_erase.mp hc).2).1 (mem_erase.mp hc).1)
    have hE5_le' :
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S x ∧ Q x).card ^ 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ Q x).card ^ 2 +
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ Q x).card ^ 2 +
        ∑ c ∈ (big.erase c1).erase c2, (Finset.univ.filter fun x : Fin 13 => c ∈ S' x ∧ Q x).card ^ 2 := by
      convert hE5_le using 2
    have hs1' : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S' x ∧ Q x).card =
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card - 1 := by convert hs1
    have hs2' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S' x ∧ Q x).card =
        (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card + 1 := by convert hs2
    rw [hrest, hs1', hs2'] at hE5_le'
    by_contra hgt
    have hgt' : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card + 2 ≤
        (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card := by
      have h1 : (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ Q x).card =
          (Finset.univ.filter fun x : Fin 13 => c1 ∈ S x ∧ (S x ∩ small).card ≤ 1).card := by congr 1
      have h2 : (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ Q x).card =
          (Finset.univ.filter fun x : Fin 13 => c2 ∈ S x ∧ (S x ∩ small).card ≤ 1).card := by congr 1
      omega
    have hsq := sq_shift_lt hgt'
    omega

end E19H42TwoFoursH4Main

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1

open Finset
open scoped Classical

/-- H1: `n = 13`, two 4-blocks, `|L_3| = 11`, `12 ≤ |W|`, max degree `≤ 3`. -/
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
  L3.card = 11 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H2: `n = 13`, two 4-blocks, `|L_3| = 10`, `12 ≤ |W|`, max degree `≤ 3`. -/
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
  L3.card = 10 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- H3: `n = 13`, two 4-blocks, `|L_3| = 9`, `12 ≤ |W|`, max degree `≤ 3`. -/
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
  L3.card = 9 → 33 ≤ L.card → L.card ≤ 54 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, ∃ b₂ ∈ L, b₁ ≠ b₂ ∧ b₁.card = 4 ∧ b₂.card = 4 ∧
    ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c : L → Fin 13, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 L L3 hsize hlin hcov hMcore hge9 hle11 hLlo hLhi hW12 hex4 hdeg
  have hcases : L3.card = 11 ∨ L3.card = 10 ∨ L3.card = 9 := by omega
  rcases hcases with h11 | h10 | h9
  · exact h1 L hsize hlin hcov hMcore h11 hLlo hLhi hW12 hex4 hdeg
  · exact h2 L hsize hlin hcov hMcore h10 hLlo hLhi hW12 hex4 hdeg
  · exact h3 L hsize hlin hcov hMcore h9 hLlo hLhi hW12 hex4 hdeg

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1
