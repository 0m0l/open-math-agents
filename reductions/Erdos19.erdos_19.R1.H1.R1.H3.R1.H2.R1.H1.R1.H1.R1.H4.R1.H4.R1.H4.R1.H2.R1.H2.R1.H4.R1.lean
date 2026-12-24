import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1


/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H2.R1.H4.R1` (`n = 13`, `n_4 = 1`, `Δ_{L_3} ≤ 3`, `|L_3| = 11`)

The regime: one 4-block `b₁`, ten triples, every point on at most 3 blocks of `L_3`
(total deficiency `∑ (3 - d_{L_3}(v)) = 5`), and `hMcore`.

This file proves the closing step (`k = 7` maximal absorption with `b₁` alone in colour `6`):
take a proper 7-colouring of `L_3` in which colour `6` holds only `b₁`, and a family `N0` of
matchings (colour `6` unused) such that every point `v` with `d_{L_3}(v) ≤ 2` has at most `6`
residual pairs, and at most `5` if `v ∈ b₁` (one exception `s`).  Choose a valid family `N` with
the largest number of absorbed pairs.  A residual pair between two points with exactly `6`
residual pairs, both different from `s`, can be added to colour `6` (both ends are outside `b₁`
and carry no colour-`6` pair).  So the tight points form a star with centre `s`, which
contradicts `hMcore`.

Two sub-leaves remain (both without `hMcore`):
- `H1`: a proper 7-colouring of `L_3` with `b₁` alone in colour `6` and at most 2 blocks per colour;
- `H2`: from every such colouring, the family `N0` of matchings described above.
-/

namespace E19H42OneFourBeta

open Finset
open scoped Classical

/-- Pair-degree identity for one 4-block `b₁` and all other blocks of size at most 3. -/
lemma deg_eq_12_n4_one (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
    (v : Fin 13) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card +
      2 * ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card +
      (if v ∈ b₁ then 1 else 0) = 12 := by
  let Bv := L.filter fun b => v ∈ b
  have hpw : (Bv : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => b.erase v) := by
    intro a ha b hb hne
    refine disjoint_left.mpr fun x hxa hxb => ?_
    have hsub : ({v, x} : (Finset (Fin 13))) ⊆ a ∩ b :=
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
  have hs3 : ∑ b ∈ B3, (b.erase v).card = 2 * B3.card + (if v ∈ b₁ then 1 else 0) := by
    have hstep : ∑ b ∈ B3, (b.erase v).card = ∑ b ∈ B3, (2 + if b = b₁ then 1 else 0) :=
      sum_congr rfl fun b hb => by
        have hge := (mem_filter.mp (mem_filter.mp hb).1).2
        have hbL := (mem_filter.mp (mem_filter.mp hb).1).1
        rw [card_erase_of_mem (mem_filter.mp hb).2]
        by_cases hbb : b = b₁
        · rw [if_pos hbb, hbb, hb₁4]
        · rw [if_neg hbb]; have hle := hb3 b hbL hbb; omega
    rw [hstep, sum_add_distrib, sum_const, smul_eq_mul, mul_comm, sum_ite_eq' B3 b₁ (fun _ => 1)]
    have hiff : b₁ ∈ B3 ↔ v ∈ b₁ := by
      simp only [B3, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨⟨hb₁L, by omega⟩, h⟩⟩
    by_cases hvb : v ∈ b₁
    · rw [if_pos (hiff.mpr hvb), if_pos hvb]
    · rw [if_neg (fun h => hvb (hiff.mp h)), if_neg hvb]
  rw [hs2, hs3] at h12
  change B2.card + 2 * B3.card + _ = 12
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
/-- Close `hMcore` from a 7-colouring with `b₁` alone in colour `6` and a family `N0` of matchings
(colour `6` unused) that leaves at most `6` residual pairs at every point with `d_{L_3} ≤ 2`,
and at most `5` at such points of `b₁` other than `s`. -/
theorem close_of_k7_beta_precover (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ : Finset (Fin 13)) (hb₁L : b₁ ∈ L) (hb₁4 : b₁.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3)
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
    (hc6 : ∀ A : ↑(L.filter fun b => 3 ≤ b.card), c3 A = 6 → A.1 = b₁)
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
      v ∈ b₁ →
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
    (∀ v : Fin 13, d3 v ≤ 2 → v ∉ b₁ → (∃ e ∈ F 6, v ∈ e) → rem F v ≤ 5)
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
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card + 2 * d3 v + (if v ∈ b₁ then 1 else 0) = 12 :=
    fun v => deg_eq_12_n4_one L hsize hlin hcov b₁ hb₁L hb₁4 hb3 v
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
  -- A point with exactly 6 residual pairs, other than `s`, is outside `b₁` and free in colour 6.
  have hfree : ∀ x : Fin 13, rem N x = 6 → x ≠ s → x ∉ b₁ ∧ ∀ e' ∈ N 6, x ∉ e' := by
    intro x hx6 hxs
    have h12 := hdegv x
    have hle := hrem_le x
    have hd := hdeg x
    change d3 x ≤ 3 at hd
    have hxb : x ∉ b₁ := by
      intro hxb
      rw [if_pos hxb] at h12
      by_cases hd2 : d3 x ≤ 2
      · have := (hN_P x hd2).trans (hP5 x hd2 hxs hxb)
        change rem N x ≤ 5 at this
        omega
      · omega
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
      omega
  -- No residual pair joins two points with 6 residual pairs outside `{s}`.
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
      if c = 6 then insert ({u, w} : (Finset (Fin 13))) (N 6) else N c
    have hbi' : Finset.univ.biUnion N' = insert ({u, w} : (Finset (Fin 13))) (Finset.univ.biUnion N) := by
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
        have he'' : e' ∈ insert ({u, w} : (Finset (Fin 13))) (N 6) := by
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
  -- Contradict hMcore.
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

end E19H42OneFourBeta

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1

open Finset
open scoped Classical

/-- H1: a proper 7-colouring of `L_3` with the 4-block alone in colour `6` and at most
2 blocks in every colour (`n = 13`, `n_4 = 1`, `Δ_{L_3} ≤ 3`, `|L_3| = 11`). -/
def H1 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∃ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
    (∀ A : ↑L3, c3 A = 6 ↔ A.1.card = 4) ∧
    (∀ c : Fin 7, (Finset.univ.filter fun A : ↑L3 => c3 A = c).card ≤ 2)

/-- H2: from every colouring as in `H1`, a family `N0` of matchings of pairs of `L`
(colour `6` unused, each `N0 c` disjoint from the blocks of colour `c`, the `N0 c` pairwise
disjoint) such that every point `v` with `d_{L_3}(v) ≤ 2` has at most `6` pairs outside `N0`,
and at most `5` when `v` is on the 4-block and `v ≠ s`. -/
def H2 : Prop := ∀ (L : Finset (Finset (Fin 13))),
  let L3 := L.filter fun b => 3 ≤ b.card
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  L3.card = 11 →
  12 ≤ (L3.biUnion id).card →
  (∃ b₁ ∈ L, b₁.card = 4 ∧ ∀ b ∈ L, b ≠ b₁ → b.card ≤ 3) →
  (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 3) →
  ∀ c3 : ↑L3 → Fin 7,
    (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) →
    (∀ A : ↑L3, c3 A = 6 ↔ A.1.card = 4) →
    (∀ c : Fin 7, (Finset.univ.filter fun A : ↑L3 => c3 A = c).card ≤ 2) →
    ∃ (N0 : Fin 7 → Finset (Finset (Fin 13))) (s : Fin 13),
      (∀ c, N0 c ⊆ L.filter fun e => e.card = 2) ∧
      (∀ c, ∀ e₁ ∈ N0 c, ∀ e₂ ∈ N0 c, e₁ ≠ e₂ → Disjoint e₁ e₂) ∧
      (∀ A : ↑L3, ∀ e ∈ N0 (c3 A), Disjoint A.1 e) ∧
      (∀ c₁ c₂, c₁ ≠ c₂ → Disjoint (N0 c₁) (N0 c₂)) ∧
      N0 6 = ∅ ∧
      (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 2 →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 6) ∧
      (∀ v : Fin 13, (L3.filter fun b => v ∈ b).card ≤ 2 → v ≠ s →
        (∃ b ∈ L, b.card = 4 ∧ v ∈ b) →
        ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion N0).card ≤ 5)

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1.H4 := by
  intro h1 h2 L L3 hsize hlin hcov hMcore hL3 _ _ h12 hb₁ex hdeg
  obtain ⟨c3, hc3, hc6, hbal⟩ := h1 L hsize hlin hcov hL3 h12 hb₁ex hdeg
  obtain ⟨N0, s, hsub, hmatch, hdisjB, hpdisj, h6, hP6, hP5⟩ :=
    h2 L hsize hlin hcov hL3 h12 hb₁ex hdeg c3 hc3 hc6 hbal
  obtain ⟨b₁, hb₁L, hb₁4, hb3⟩ := hb₁ex
  have hc6' : ∀ A : ↑L3, c3 A = 6 → A.1 = b₁ := by
    intro A hA
    by_contra hne
    have h4 := (hc6 A).mp hA
    have h3 := hb3 A.1 (mem_filter.mp A.2).1 hne
    omega
  exact (E19H42OneFourBeta.close_of_k7_beta_precover L hsize hlin hcov b₁ hb₁L hb₁4 hb3 hdeg
    hMcore c3 hc3 hc6' N0 hsub hmatch hdisjB hpdisj h6 s hP6
    (fun v hv hvs hvb => hP5 v hv hvs ⟨b₁, hb₁L, hb₁4, hvb⟩)).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H4_R1
