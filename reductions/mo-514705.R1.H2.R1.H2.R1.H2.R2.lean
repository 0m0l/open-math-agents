import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1

-- Reduction mo-514705.R1.H2.R1.H2.R1.H2.R2 of step mo-514705.R1.H2.R1.H2.R1.H2
-- Credit: @JJYYY-JJY

/-! The codimension-five case of the weighted union-closed inequality when all coatoms occur. -/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2

open Finset

private theorem rank_subset {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hG : ∀ D ∈ G, D ⊆ T) (r : ℕ) :
    G.filter (fun D => D.card = r) ⊆ T.powersetCard r := by
  intro D hD
  obtain ⟨hD, hr⟩ := Finset.mem_filter.mp hD
  exact Finset.mem_powersetCard.mpr ⟨hG D hD, hr⟩

private theorem triple_extensions {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) {P : Finset α} (hP : P ∈ T.powersetCard 2) :
    ((G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)).card ≤
      if P ∈ G then 3 else 1 := by
  obtain ⟨hPT, hp⟩ := Finset.mem_powersetCard.mp hP
  let E := (G.filter fun D => D.card = 3).filter (fun D => P ⊆ D)
  have hD (D : Finset α) (h : D ∈ E) : D ∈ G ∧ D.card = 3 ∧ P ⊆ D := by
    simpa [E, Finset.mem_filter, and_assoc] using h
  by_cases hg : P ∈ G
  · rw [if_pos hg]
    calc E.card ≤ ((T \ P).powersetCard 1).card := by
          refine Finset.card_le_card_of_injOn (fun D => D \ P) ?_ ?_
          · intro D hd
            obtain ⟨hdG, hdc, hpd⟩ := hD D hd
            exact Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff_left P (hG D hdG), by
              rw [Finset.card_sdiff_of_subset hpd, hdc, hp]⟩
          · intro D hd D' hd' he
            change D \ P = D' \ P at he
            rw [← Finset.union_sdiff_of_subset (hD D hd).2.2,
              ← Finset.union_sdiff_of_subset (hD D' hd').2.2, he]
      _ = 3 := by rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset hPT, hT, hp]; decide
  · rw [if_neg hg]
    by_contra! hbig
    obtain ⟨D, hd, D', hd', hneq⟩ := Finset.one_lt_card.mp hbig
    obtain ⟨hdG, hdc, hpd⟩ := hD D hd
    obtain ⟨hdG', hdc', hpd'⟩ := hD D' hd'
    have hlt : (D ∩ D').card < 3 := by
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₂ := D') (s₁ := D))
      by_contra! hge
      have heq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₂ := D') (s₁ := D)) (by omega)
      have hsub : D ⊆ D' := heq ▸ Finset.inter_subset_right
      exact hneq (Finset.eq_of_subset_of_card_le hsub (by omega))
    have he := Finset.eq_of_subset_of_card_le (Finset.subset_inter hpd hpd') (by omega)
    exact hg (he ▸ hclosed D hdG D' hdG')

private theorem triple_pair_bound {α : Type*} [DecidableEq α] {T : Finset α}
    {G : Finset (Finset α)} (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) :
    3 * (G.filter (fun D => D.card = 3)).card ≤
      10 + 2 * (G.filter (fun D => D.card = 2)).card := by
  classical
  let Tr := G.filter (fun D => D.card = 3)
  let Pairs := T.powersetCard 2
  have hpairs : Pairs.card = 10 := by simp [Pairs, Finset.card_powersetCard, hT]; decide
  have hin (P : Finset α) :
      (P ∈ Pairs.filter (· ∈ G)) ↔ P ∈ G.filter (fun D => D.card = 2) := by
    simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hG P h.1, h.2⟩, h.1⟩⟩
  have hcount (D : Finset α) (hD : D ∈ Tr) :
      (Pairs.filter fun P => P ⊆ D).card = 3 := by
    obtain ⟨hdG, hdc⟩ := Finset.mem_filter.mp hD
    have he : (Pairs.filter fun P => P ⊆ D) = D.powersetCard 2 := by
      ext P
      simp only [Pairs, Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.trans (hG D hdG), h.2⟩, h.1⟩⟩
    rw [he, Finset.card_powersetCard, hdc]
    decide
  calc
    3 * Tr.card = (∑ D ∈ Tr, ∑ P ∈ Pairs, (if P ⊆ D then 1 else 0)) := by
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
      rw [Finset.sum_congr rfl hcount]
      simp [mul_comm]
    _ = (∑ P ∈ Pairs, (Tr.filter fun D => P ⊆ D).card) := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one]
    _ ≤ (∑ P ∈ Pairs, (if P ∈ G then 3 else 1)) :=
      Finset.sum_le_sum (fun P hP => triple_extensions hT hG hclosed hP)
    _ = 10 + 2 * (G.filter (fun D => D.card = 2)).card := by
      have hsum : (∑ P ∈ Pairs, if P ∈ G then 3 else 1) =
          ∑ P ∈ Pairs, (1 + (if P ∈ G then 2 else 0)) := by
        apply Finset.sum_congr rfl
        intro P _
        split <;> simp_all
      rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, Finset.sum_const,
        nsmul_eq_mul, nsmul_eq_mul, mul_one, hpairs, Finset.ext hin, mul_comm]
      simp

private theorem five_point_complement_average {α : Type*} [DecidableEq α] {T : Finset α}
    (G : Finset (Finset α)) (hT : T.card = 5) (hG : ∀ D ∈ G, D ⊆ T)
    (hclosed : ∀ D ∈ G, ∀ E ∈ G, D ∩ E ∈ G) (h0 : ∅ ∈ G)
    (h1 : ∀ i ∈ T, ({i} : Finset α) ∈ G) :
    0 ≤ ∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ)) := by
  classical
  let L (r : ℕ) := G.filter (fun D => D.card = r)
  have hk (r : ℕ) : (L r).card ≤ (5 : ℕ).choose r := by
    simpa [Finset.card_powersetCard, hT] using Finset.card_le_card (rank_subset hG r)
  have hc0 : (L 0).card = 1 := by
    have hzero : L 0 = {∅} := by
      ext D
      rcases eq_or_ne D ∅ with rfl | hn
      · simp [L, h0]
      · simp [L, hn, Finset.card_eq_zero]
    simp [hzero]
  have hc1 : (L 1).card = 5 := by
    have hL1 : L 1 = T.powersetCard 1 := by
      refine le_antisymm (rank_subset hG 1) ?_
      intro D hD
      obtain ⟨hDT, hd⟩ := Finset.mem_powersetCard.mp hD
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hd
      exact Finset.mem_filter.mpr ⟨h1 i (hDT (Finset.mem_singleton_self i)), by simp⟩
    simp [hL1, Finset.card_powersetCard, hT]
  have hc5 : (L 5).card ≤ 1 := by simpa using hk 5
  have hc4 : (L 4).card ≤ 5 := by simpa using hk 4
  have hc3 : (L 3).card ≤ 10 := (hk 3).trans (by decide)
  have h23 : 3 * (L 3).card ≤ 10 + 2 * (L 2).card := triple_pair_bound hT hG hclosed
  have h6 : ∀ D ∈ G, D.card ∈ Finset.range 6 := by
    intro D hD
    have := Finset.card_le_card (hG D hD)
    rw [hT] at this
    exact Finset.mem_range.mpr (by omega)
  have hexpand : (∑ D ∈ G, ((5 : ℤ) - 2 * (D.card : ℤ))) =
      ∑ r ∈ Finset.range 6, ((L r).card : ℤ) * (5 - 2 * (r : ℤ)) := by
    symm
    calc _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (r : ℤ)) := by
          apply Finset.sum_congr rfl
          intro r _
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ∑ r ∈ Finset.range 6, ∑ D ∈ G with D.card = r, (5 - 2 * (D.card : ℤ)) := by
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun D hD => ?_
        rw [(Finset.mem_filter.mp hD).2]
      _ = _ := Finset.sum_fiberwise_of_maps_to h6 _
  rw [hexpand]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hc0, hc1]
  push_cast
  norm_num
  by_cases heq : (L 4).card = 5
  · have hfull : L 4 = T.powersetCard 4 :=
      Finset.eq_of_subset_of_card_le (rank_subset hG 4) (by simp [heq, Finset.card_powersetCard, hT])
    have hdel : ∀ i ∈ T, T.erase i ∈ G := by
      intro i hi
      have hm : T.erase i ∈ T.powersetCard 4 := by
        exact Finset.mem_powersetCard.mpr ⟨Finset.erase_subset i T, by rw [Finset.card_erase_of_mem hi, hT]⟩
      exact (Finset.mem_filter.mp (hfull ▸ hm)).1
    have hcomp : ∀ E ⊆ T, E.Nonempty → T \ E ∈ G := by
      intro E
      induction E using Finset.induction_on with
      | empty => simp
      | @insert i E hi ih =>
        intro hET _
        have hiT := hET (Finset.mem_insert_self i E)
        by_cases hn : E.Nonempty
        · have hE := ih ((Finset.subset_insert i E).trans hET) hn
          have he : T \ insert i E = T.erase i ∩ (T \ E) := by
            ext x
            simp [and_left_comm]
          rw [he]
          exact hclosed _ (hdel i hiT) _ hE
        · rw [Finset.not_nonempty_iff_eq_empty.mp hn]
          simpa [Finset.sdiff_singleton_eq_erase] using hdel i hiT
    have hL2 : T.powersetCard 2 ⊆ L 2 := by
      intro D hD
      obtain ⟨hd, hdc⟩ := Finset.mem_powersetCard.mp hD
      have hDcomp : (T \ D).card = 3 := by rw [Finset.card_sdiff_of_subset hd, hT, hdc]
      have hg := hcomp (T \ D) Finset.sdiff_subset (Finset.card_pos.mp (by omega))
      rw [Finset.sdiff_sdiff_eq_self hd] at hg
      exact Finset.mem_filter.mpr ⟨hg, hdc⟩
    have hc2 : 10 ≤ (L 2).card := by
      have hle := Finset.card_le_card hL2
      rwa [Finset.card_powersetCard, hT, show (5 : ℕ).choose 2 = 10 by decide] at hle
    omega
  · omega

private theorem five_point_fiber {α : Type*} [DecidableEq α] {U B : Finset α}
    (F : Finset (Finset α)) (hU : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (hunion : ∀ A ∈ F, ∀ A' ∈ F, A ∪ A' ∈ F) (hcoat : ∀ i ∈ U, U.erase i ∈ F)
    (hBU : B ⊆ U) (hfive : (U \ B).card = 5) :
    0 ≤ ∑ A ∈ F with B ⊆ A, (((A \ B).card : ℝ) - (U \ A).card) := by
  classical
  let E := F.filter (fun A => B ⊆ A)
  let G := E.image (fun A => U \ A)
  have hE (A : Finset α) (hA : A ∈ E) : A ∈ F ∧ B ⊆ A := Finset.mem_filter.mp hA
  have hG : ∀ D ∈ G, D ⊆ U \ B := by
    intro D hD
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    exact Finset.sdiff_subset_sdiff_right U (hE A hA).2
  have hInt : ∀ D ∈ G, ∀ D' ∈ G, D ∩ D' ∈ G := by
    intro D hD D' hD'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hD
    obtain ⟨A', hA', rfl⟩ := Finset.mem_image.mp hD'
    refine Finset.mem_image.mpr ⟨A ∪ A', Finset.mem_filter.mpr
      ⟨hunion A (hE A hA).1 A' (hE A' hA').1, (hE A hA).2.trans Finset.subset_union_left⟩, ?_⟩
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have h0 : ∅ ∈ G := Finset.mem_image.mpr ⟨U, Finset.mem_filter.mpr ⟨hU, hBU⟩, by simp⟩
  have h1 : ∀ i ∈ U \ B, ({i} : Finset α) ∈ G := by
    intro i hi
    obtain ⟨hiU, hiB⟩ := Finset.mem_sdiff.mp hi
    refine Finset.mem_image.mpr ⟨U.erase i,
      Finset.mem_filter.mpr ⟨hcoat i hiU, Finset.subset_erase.mpr ⟨hBU, hiB⟩⟩, ?_⟩
    rw [← Finset.sdiff_singleton_eq_erase, Finset.sdiff_sdiff_eq_self]
    simpa using hiU
  have h := five_point_complement_average G hfive hG hInt h0 h1
  have hcast : 0 ≤ ∑ D ∈ G, ((5 : ℝ) - 2 * (D.card : ℝ)) := by exact_mod_cast h
  rw [Finset.sum_image] at hcast
  · refine le_trans hcast (le_of_eq (Finset.sum_congr rfl fun A hA => ?_))
    obtain ⟨hAF, hBA⟩ := hE A hA
    have hAU := hsub A hAF
    have hb := Finset.card_le_card hBA
    have ha := Finset.card_le_card hAU
    have hbc : B.card ≤ U.card := Finset.card_le_card hBU
    have hsplit : (A \ B).card + (U \ A).card = 5 := by
      rw [Finset.card_sdiff_of_subset hBU] at hfive
      rw [Finset.card_sdiff_of_subset hBA, Finset.card_sdiff_of_subset hAU]
      omega
    have hsplit' : ((A \ B).card : ℝ) + (U \ A).card = 5 := by exact_mod_cast hsplit
    linarith
  · intro A hA A' hA' he
    have h := congrArg (fun D => U \ D) he
    simpa only [Finset.sdiff_sdiff_eq_self (hsub A (hE A hA).1),
      Finset.sdiff_sdiff_eq_self (hsub A' (hE A' hA').1)] using h

private theorem layer_restrict {α : Type*} [DecidableEq α] {A U : Finset α} (h : A ⊆ U)
    (m : ℕ) (c : Finset α → ℝ) :
    (∑ B ∈ A.powersetCard m, c B) =
      ∑ B ∈ U.powersetCard m, if B ⊆ A then c B else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext B
  simp only [Finset.mem_filter, Finset.mem_powersetCard]
  exact ⟨fun ⟨hB, hm⟩ => ⟨⟨hB.trans h, hm⟩, hB⟩, fun ⟨⟨_, hm⟩, hB⟩ => ⟨hB, hm⟩⟩

/-- The full coatom layer suffices at codimension five for arbitrary nonnegative layer coefficients. -/
private theorem layer_excess_five {α : Type*} [DecidableEq α] {U : Finset α}
    (F : Finset (Finset α)) (hU : U ∈ F) (hsub : ∀ A ∈ F, A ⊆ U)
    (hunion : ∀ A ∈ F, ∀ A' ∈ F, A ∪ A' ∈ F) (hcoat : ∀ i ∈ U, U.erase i ∈ F)
    (m : ℕ) (hm : U.card = m + 5) (c : Finset α → ℝ) (hc : ∀ B, 0 ≤ c B) :
    (∑ k ∈ U, ∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, c B) ≤
      ∑ k ∈ U, ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, c B := by
  classical
  -- Exchange the sum over coordinates with the rank-m sum as in @qtyan0721's reflection proof.
  let sgn (B A : Finset α) (k : α) : ℝ :=
    if B ⊆ A ∧ k ∉ B then (if k ∈ A then 1 else -1) else 0
  have count (B A : Finset α) (hBA : B ⊆ A) (hAU : A ⊆ U) :
      ∑ k ∈ U, sgn B A k = ((A \ B).card : ℝ) - (U \ A).card := by
    calc
      _ = ∑ k ∈ U, ((if k ∈ A \ B then (1 : ℝ) else 0) -
          (if k ∈ U \ A then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro k hk
        by_cases ha : k ∈ A <;> by_cases hb : k ∈ B <;>
          first | exact False.elim (ha (hBA hb)) | simp [sgn, hBA, ha, hb, hk]
      _ = _ := by
        rw [Finset.sum_sub_distrib]
        have hi : U ∩ (A \ B) = A \ B := Finset.inter_eq_right.mpr
          (Finset.sdiff_subset.trans hAU)
        rw [← Finset.sum_filter, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.filter_mem_eq_inter, hi, Finset.inter_eq_right.mpr Finset.sdiff_subset]
        simp
  have fiber (B : Finset α) (hB : B ∈ U.powersetCard m) :
      0 ≤ ∑ A ∈ F, ∑ k ∈ U, sgn B A k := by
    obtain ⟨hBU, hcard⟩ := Finset.mem_powersetCard.mp hB
    have hfive : (U \ B).card = 5 := by rw [Finset.card_sdiff_of_subset hBU, hm, hcard]; omega
    have h := five_point_fiber F hU hsub hunion hcoat hBU hfive
    rw [Finset.sum_filter] at h
    refine h.trans (le_of_eq (Finset.sum_congr rfl fun A hA => ?_))
    by_cases ha : B ⊆ A
    · rw [if_pos ha, count B A ha (hsub A hA)]
    · simp [sgn, ha]
  have total : 0 ≤ ∑ k ∈ U, ∑ A ∈ F, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
    calc
      0 ≤ ∑ B ∈ U.powersetCard m, c B * ∑ A ∈ F, ∑ k ∈ U, sgn B A k :=
        Finset.sum_nonneg fun B hB => mul_nonneg (hc B) (fiber B hB)
      _ = ∑ A ∈ F, ∑ B ∈ U.powersetCard m, ∑ k ∈ U, c B * sgn B A k := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
      _ = ∑ A ∈ F, ∑ k ∈ U, ∑ B ∈ U.powersetCard m, c B * sgn B A k := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.sum_comm]
      _ = _ := Finset.sum_comm
  apply sub_nonneg.mp
  rw [← Finset.sum_sub_distrib]
  apply le_of_le_of_eq total
  apply Finset.sum_congr rfl
  intro k _
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro A hA
  have hAU := hsub A hA
  by_cases hkA : k ∈ A
  · simp only [hkA, not_true_eq_false, if_false, if_true, sub_zero]
    rw [layer_restrict ((Finset.erase_subset k A).trans hAU) m c]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A ∧ k ∉ B <;> simp [sgn, hkA, Finset.subset_erase, h]
  · simp only [hkA, not_false_eq_true, if_true, if_false, zero_sub]
    rw [layer_restrict hAU m c, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro B _
    by_cases h : B ⊆ A
    · have hkB : k ∉ B := fun hb => hkA (h hb)
      simp [sgn, h, hkB, hkA]
    · simp [sgn, h]


/-- At codimension five, it remains to handle a missing one-point deletion of the top. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, U.card = m + 5 ∧ (∀ A ∈ F, A ⊆ U) ∧ ∃ i ∈ U, U.erase i ∉ F) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

/-- For higher codimensions, retain the original missing-set condition. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (F : Finset (Finset (Fin n))) (x : Fin n → ℝ),
    0 < m →
    (∃ U ∈ F, m + 6 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ m + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) → (∀ i, 0 ≤ x i) →
    ∃ k : Fin n,
      (∑ A ∈ F.filter (k ∉ ·), ∑ B ∈ A.powersetCard m, ∏ i ∈ B, x i) ≤
        ∑ A ∈ F.filter (k ∈ ·), ∑ B ∈ (A.erase k).powersetCard m, ∏ i ∈ B, x i

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R1.H2 := by
  intro hcase5 hcase6 n m F x hm hU hunion hsmall hx
  obtain ⟨U, hUF, hcard, hcover, hhole⟩ := hU
  by_cases heq : U.card = m + 5
  · by_cases hcoat : ∀ i ∈ U, U.erase i ∈ F
    · let c (B : Finset (Fin n)) := ∏ i ∈ B, x i
      have hc (B : Finset (Fin n)) : 0 ≤ c B := Finset.prod_nonneg (fun i _ => hx i)
      have hne : U.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k, _, hk⟩ := Finset.exists_le_of_sum_le hne
        (layer_excess_five F hUF hcover hunion hcoat m heq c hc)
      exact ⟨k, hk⟩
    · have hmissing : ∃ i ∈ U, U.erase i ∉ F := by simpa only [not_forall, exists_prop] using hcoat
      exact hcase5 n m F x hm ⟨U, hUF, heq, hcover, hmissing⟩ hunion hsmall hx
  · exact hcase6 n m F x hm ⟨U, hUF, by omega, hcover, hhole⟩ hunion hsmall hx

end OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R2
