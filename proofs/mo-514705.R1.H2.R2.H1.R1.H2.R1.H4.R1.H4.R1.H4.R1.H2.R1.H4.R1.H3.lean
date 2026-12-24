import OMAReductions.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

open Finset

private lemma absent_point {α : Type*} [DecidableEq α] (G : Finset (Finset α))
    (huc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G) {B : Finset α}
    (hB : B.Nonempty) (hm : B ∉ G) :
    ∃ x ∈ B, ∀ A ∈ G, A ⊆ B → x ∉ A := by
  classical
  have hbig (T : Finset (Finset α)) (hT : T ⊆ G) (hne : T.Nonempty) : T.biUnion id ∈ G := by
    induction T using Finset.induction_on with
    | empty => simp at hne
    | @insert A T _ ih =>
      have hAG : A ∈ G := hT (mem_insert_self _ _)
      by_cases hneT : T.Nonempty
      · rw [biUnion_insert]
        exact huc A hAG _ (ih (fun X hX => hT (mem_insert_of_mem hX)) hneT)
      · rw [not_nonempty_iff_eq_empty.mp hneT]
        simpa using hAG
  let T := G.filter (· ⊆ B)
  have hs : T.biUnion id ⊆ B := by
    intro x hx
    obtain ⟨A, hA, hxA⟩ := mem_biUnion.mp hx
    exact (mem_filter.mp hA).2 hxA
  have hn : ¬ (B ⊆ T.biUnion id) := by
    intro hc
    have he := Subset.antisymm hs hc
    have hTne : T.Nonempty := by
      obtain ⟨x, hx⟩ := hB
      obtain ⟨A, hA, _⟩ := mem_biUnion.mp (hc hx)
      exact ⟨A, hA⟩
    exact hm (he ▸ hbig T (filter_subset _ _) hTne)
  obtain ⟨x, hxB, hxT⟩ := not_subset.mp hn
  exact ⟨x, hxB, fun A hA hAB hxA => hxT (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, hAB⟩, hxA⟩)⟩

private lemma count_incidences {α β : Type*} (R : Finset α) (D : Finset β)
    (rel : α → β → Prop) [DecidableRel rel] (p q : ℕ)
    (hR : ∀ A ∈ R, p ≤ (D.filter (rel A)).card)
    (hD : ∀ B ∈ D, (R.filter (fun A => rel A B)).card ≤ q) :
    p * R.card ≤ q * D.card := by
  calc
    p * R.card = ∑ _ ∈ R, p := by simp [Nat.mul_comm]
    _ ≤ ∑ A ∈ R, (D.filter (rel A)).card := sum_le_sum hR
    _ = ∑ B ∈ D, (R.filter (fun A => rel A B)).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ ≤ ∑ _ ∈ D, q := sum_le_sum hD
    _ = q * D.card := by simp [Nat.mul_comm]

private lemma sum_sizes_by_layer {α : Type*} [DecidableEq α]
    {M : Finset α} (hM : M.card = 7) {R : Finset (Finset α)}
    (hR : ∀ A ∈ R, A ⊆ M) (f : ℕ → ℕ) :
    ∑ A ∈ R, f A.card = ∑ k ∈ range 8, (R.filter (fun A => A.card = k)).card * f k := by
  have hmaps : ∀ A ∈ R, A.card ∈ range 8 := fun A hA =>
    mem_range.mpr ((card_le_card (hR A hA)).trans_lt (by omega))
  rw [← sum_fiberwise_of_maps_to hmaps (fun A => f A.card)]
  refine sum_congr rfl fun k _ => sum_const_nat ?_
  intro A hA
  rw [(mem_filter.mp hA).2]

private lemma average_of_saturated {α : Type*} [DecidableEq α]
    (M : Finset α) (G : Finset (Finset α)) (hM : M.card = 7) (hMG : M ∈ G)
    (hG : ∀ A ∈ G, A ⊆ M) (huc : ∀ A ∈ G, ∀ B ∈ G, A ∪ B ∈ G)
    (Bad : Finset (Finset α)) (hBad : Bad.card ≤ 4)
    (hsat : ∀ A ∈ G, ∀ B ⊆ M, (B.card = 5 ∧ B ∉ Bad) ∨ 6 ≤ B.card →
      A ⊆ B → B ∈ G) :
    7 * G.card ≤ 2 * ∑ A ∈ G, A.card := by
  classical
  let D := M.powerset \ G
  let L (k : ℕ) := D.filter (fun A => A.card = k)
  have LD {k : ℕ} {A : Finset α} (hA : A ∈ L k) := mem_filter.mp hA
  have LM {k : ℕ} {A : Finset α} (hA : A ∈ L k) : A ⊆ M :=
    mem_powerset.mp (mem_sdiff.mp (LD hA).1).1
  have LG {k : ℕ} {A : Finset α} (hA : A ∈ L k) : A ∉ G := (mem_sdiff.mp (LD hA).1).2
  have mkL {k : ℕ} {A : Finset α} (hs : A ⊆ M) (hA : A ∉ G) (hc : A.card = k) : A ∈ L k :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_powerset.mpr hs, hA⟩, hc⟩
  have upper (t k : ℕ) (htk : t ≤ k) (B) (hB : B ∈ L t) :
      ((L k).filter (B ⊆ ·)).card ≤ (7 - t).choose (k - t) := by
    have hs : (L k).filter (B ⊆ ·) ⊆ (M.powersetCard k).filter (B ⊆ ·) := by
      intro A hA
      obtain ⟨hAk, hBA⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨LM hAk, (LD hAk).2⟩, hBA⟩
    have h := card_le_card hs
    rwa [card_filter_powersetCard_subset _ _ _ (LM hB) (by rwa [(LD hB).2]), hM, (LD hB).2] at h
  have low (t k : ℕ) (ht : 0 < t) (htk : t ≤ k) (A) (hA : A ∈ L k) :
      (k - 1).choose (t - 1) ≤ ((L t).filter (· ⊆ A)).card := by
    have hk := (LD hA).2
    obtain ⟨x, hxA, hx⟩ := absent_point G huc (card_pos.mp (by omega)) (LG hA)
    let T := (A.powersetCard t).filter ({x} ⊆ ·)
    have hsub : T ⊆ (L t).filter (· ⊆ A) := by
      intro B hB
      obtain ⟨hBt, hxB⟩ := mem_filter.mp hB
      obtain ⟨hBA, hBc⟩ := mem_powersetCard.mp hBt
      exact mem_filter.mpr ⟨mkL (hBA.trans (LM hA))
        (fun hBG => hx B hBG hBA (singleton_subset_iff.mp hxB)) hBc, hBA⟩
    have h := card_le_card hsub
    change ((A.powersetCard t).filter ({x} ⊆ ·)).card ≤ _ at h
    rwa [card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hxA)
      (by simp; omega), hk, card_singleton] at h
  have high (t k : ℕ) (A) (hA : A ∈ L k)
      (hk : (A.card = 5 ∧ A ∉ Bad) ∨ 6 ≤ A.card) :
      k.choose t ≤ ((L t).filter (· ⊆ A)).card := by
    have hAc := (LD hA).2
    have hs : A.powersetCard t ⊆ (L t).filter (· ⊆ A) := by
      intro B hB
      obtain ⟨hBA, hBc⟩ := mem_powersetCard.mp hB
      exact mem_filter.mpr ⟨mkL (hBA.trans (LM hA))
        (fun hBG => LG hA (hsat B hBG A (LM hA) hk hBA)) hBc, hBA⟩
    simpa [hAc] using card_le_card hs
  have b32 : 2 * (L 3).card ≤ 5 * (L 2).card :=
    count_incidences (L 3) (L 2) (fun A B => B ⊆ A) 2 5
      (low 2 3 (by decide) (by decide)) (upper 2 3 (by decide))
  have b43 : 3 * (L 4).card ≤ 4 * (L 3).card :=
    count_incidences (L 4) (L 3) (fun A B => B ⊆ A) 3 4
      (low 3 4 (by decide) (by decide)) (upper 3 4 (by decide))
  have five_bound (t p q loss : ℕ) (ht : 0 < t) (ht5 : t ≤ 5)
      (hp : p = Nat.choose 5 t) (hq : q = (7 - t).choose (5 - t))
      (hloss : p ≤ Nat.choose 4 (t - 1) + loss) :
      p * (L 5).card ≤ q * (L t).card + 4 * loss := by
    have hrow (A) (hA : A ∈ L 5) :
        p ≤ ((L t).filter (· ⊆ A)).card + if A ∈ Bad then loss else 0 := by
      by_cases hb : A ∈ Bad
      · have h := low t 5 ht ht5 A hA
        simp only [if_pos hb]
        change Nat.choose 4 (t - 1) ≤ _ at h
        omega
      · simpa only [hp, if_neg hb, add_zero] using high t 5 A hA (Or.inl ⟨(LD hA).2, hb⟩)
    have hcol (A) (hA : A ∈ L t) : ((L 5).filter (A ⊆ ·)).card ≤ q := by
      simpa only [hq] using upper t 5 ht5 A hA
    have hcount : ((L 5).filter (· ∈ Bad)).card ≤ 4 := by
      exact (card_le_card (fun A hA => (mem_filter.mp hA).2)).trans hBad
    calc
      p * (L 5).card = ∑ _ ∈ L 5, p := by simp [Nat.mul_comm]
      _ ≤ ∑ A ∈ L 5, (((L t).filter (· ⊆ A)).card + if A ∈ Bad then loss else 0) :=
        sum_le_sum hrow
      _ = (∑ A ∈ L t, ((L 5).filter (A ⊆ ·)).card) + ((L 5).filter (· ∈ Bad)).card * loss := by
        rw [sum_add_distrib, ← sum_filter, sum_const_nat (fun _ _ => rfl)]
        congr 1
        simp only [card_filter]
        rw [sum_comm]
      _ ≤ (∑ _ ∈ L t, q) + 4 * loss :=
        Nat.add_le_add (sum_le_sum hcol) (Nat.mul_le_mul_right loss hcount)
      _ = _ := by simp [Nat.mul_comm]
  have b51 : 5 * (L 5).card ≤ 15 * (L 1).card + 16 :=
    five_bound 1 5 15 4 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b52 : 10 * (L 5).card ≤ 10 * (L 2).card + 24 :=
    five_bound 2 10 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b65 : 6 * (L 6).card ≤ 2 * (L 5).card :=
    count_incidences (L 6) (L 5) (fun A B => B ⊆ A) 6 2
      (fun A hA => high 5 6 A hA (Or.inr (by rw [(LD hA).2]))) (upper 5 6 (by decide))
  have floor52 (h5 : 0 < (L 5).card) : 4 ≤ (L 2).card := by
    obtain ⟨A, hA⟩ := card_pos.mp h5
    exact (low 2 5 (by decide) (by decide) A hA).trans (card_le_card (filter_subset _ _))
  have floor51 (h5 : 0 < (L 5).card) : 1 ≤ (L 1).card := by
    obtain ⟨A, hA⟩ := card_pos.mp h5
    exact (low 1 5 (by decide) (by decide) A hA).trans (card_le_card (filter_subset _ _))
  have floor6 (t : ℕ) (h6 : 0 < (L 6).card) : Nat.choose 6 t ≤ (L t).card := by
    obtain ⟨A, hA⟩ := card_pos.mp h6
    exact (high t 6 A hA (Or.inr (by rw [(LD hA).2]))).trans (card_le_card (filter_subset _ _))
  let B := M.filter (fun x => M.erase x ∉ G)
  have hB6 : (L 6).card ≤ B.card := by
    have hs : L 6 ⊆ B.image M.erase := by
      intro A hA
      have hsd : (M \ A).card = 1 := by rw [card_sdiff_of_subset (LM hA), hM, (LD hA).2]
      obtain ⟨x, hx⟩ := card_eq_one.mp hsd
      have hxM : x ∈ M := (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).1
      have heq : M.erase x = A := by
        have hsA : A ⊆ M.erase x :=
          subset_erase.mpr ⟨LM hA, (mem_sdiff.mp (hx.symm ▸ mem_singleton_self x)).2⟩
        exact (eq_of_subset_of_card_le hsA (by rw [card_erase_of_mem hxM, hM, (LD hA).2])).symm
      exact mem_image.mpr ⟨x, mem_filter.mpr ⟨hxM, heq.symm ▸ LG hA⟩, heq⟩
    exact (card_le_card hs).trans card_image_le
  by_cases h6 : 4 ≤ (L 6).card
  · have inside (A) (hA : A ∈ G) : B ⊆ A := by
      intro x hx
      obtain ⟨hxM, hnx⟩ := mem_filter.mp hx
      by_contra hxA
      apply hnx
      exact hsat A hA (M.erase x) (erase_subset _ _) (Or.inr (by rw [card_erase_of_mem hxM, hM]))
        (subset_erase.mpr ⟨hG A hA, hxA⟩)
    have hsum : ∑ _ ∈ G, 4 ≤ ∑ A ∈ G, A.card :=
      sum_le_sum fun A hA => (h6.trans hB6).trans (card_le_card (inside A hA))
    simp only [sum_const, smul_eq_mul] at hsum
    omega
  have h7zero : (L 7).card = 0 := by
    rw [card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro A hA
    have he := eq_of_subset_of_card_le (LM hA) (by rw [hM, (LD hA).2])
    exact LG hA (he.symm ▸ hMG)
  have b50 (h0 : (L 0).card = 0) : (L 5).card ≤ 4 := by
    have hempty : (∅ : Finset α) ∈ G := by
      by_contra hh
      have hc : 0 < (L 0).card := card_pos.mpr ⟨∅, mkL (empty_subset M) hh card_empty⟩
      omega
    have hs : L 5 ⊆ Bad := by
      intro A hA
      by_contra hah
      exact LG hA (hsat ∅ hempty A (LM hA) (Or.inl ⟨(LD hA).2, hah⟩) (empty_subset _))
    exact (card_le_card hs).trans hBad
  have hmissing : 2 * ∑ A ∈ D, A.card ≤ 7 * D.card := by
    have hfirst := sum_sizes_by_layer hM (R := D)
      (fun A hA => mem_powerset.mp (mem_sdiff.mp hA).1) id
    have hsecond := sum_sizes_by_layer hM (R := D)
      (fun A hA => mem_powerset.mp (mem_sdiff.mp hA).1) (fun _ => 1)
    change (∑ A ∈ D, A.card) = ∑ k ∈ range 8, (L k).card * k at hfirst
    simp only [sum_const, smul_eq_mul, mul_one] at hsecond
    change D.card = ∑ k ∈ range 8, (L k).card at hsecond
    rw [hfirst, hsecond]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add]
    by_cases h5 : 0 < (L 5).card
    · have p52 := floor52 h5
      have p51 := floor51 h5
      by_cases h6pos : 0 < (L 6).card
      · have p60 : 1 ≤ (L 0).card := floor6 0 h6pos
        have p61 : 6 ≤ (L 1).card := floor6 1 h6pos
        have p62 : 15 ≤ (L 2).card := floor6 2 h6pos
        have p65 : 6 ≤ (L 5).card := floor6 5 h6pos
        omega
      · by_cases h0 : (L 0).card = 0
        · have cap5 := b50 h0
          omega
        · omega
    · omega
  have hGsub : G ⊆ M.powerset := fun A hA => mem_powerset.mpr (hG A hA)
  have hdecomp := sum_sdiff (f := fun A : Finset α => A.card) hGsub
  have hcarddecomp := card_sdiff_of_subset hGsub
  have hPcard : M.powerset.card = 128 := by simp [hM]
  have hPsum : ∑ A ∈ M.powerset, A.card = 448 := by
    have hp := sum_sizes_by_layer hM (R := M.powerset)
      (fun A hA => mem_powerset.mp hA) id
    simp only [id_eq] at hp
    rw [hp]
    simp only [← powersetCard_eq_filter, card_powersetCard, hM]
    decide
  change D.card = M.powerset.card - G.card at hcarddecomp
  change (∑ A ∈ D, A.card) + ∑ A ∈ G, A.card = ∑ A ∈ M.powerset, A.card at hdecomp
  have hcardle := card_le_card hGsub
  omega

theorem OMA.solution : OMA.R_mo_514705_R1_H2_R2_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1.H3 := by
  classical
  intro n F M huc hM hfive
  let Bad := M.powersetCard 5 \ F
  have hall (B : Finset (Fin n)) (hBM : B ⊆ M)
      (hb : (B.card = 5 ∧ B ∉ Bad) ∨ 6 ≤ B.card) : B ∈ F := by
    rcases hb with ⟨h5, hb⟩ | h6
    · by_contra hm
      exact hb (mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hBM, h5⟩, hm⟩)
    by_contra hm
    obtain ⟨x, hx, hmiss⟩ := absent_point F huc (card_pos.mp (by omega)) hm
    let T := (B.powersetCard 5).filter ({x} ⊆ ·)
    have hs : T ⊆ Bad := by
      intro A hA
      obtain ⟨hA, hxA⟩ := mem_filter.mp hA
      obtain ⟨hAB, h5⟩ := mem_powersetCard.mp hA
      exact mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hAB.trans hBM, h5⟩,
        fun hf => hmiss A hf hAB (singleton_subset_iff.mp hxA)⟩
    have hTc : T.card = (B.card - 1).choose 4 := by
      exact card_filter_powersetCard_subset _ _ _ (singleton_subset_iff.mpr hx) (by simp)
    have hc : 5 ≤ (B.card - 1).choose 4 := Nat.choose_le_choose 4 (by omega : 5 ≤ B.card - 1)
    have hbound := hc.trans (hTc ▸ (card_le_card hs))
    exact (not_le_of_gt (by omega : 4 < 5)) (hbound.trans hfive)
  let d (A : Finset (Fin n)) := A \ M
  let c (A : Finset (Fin n)) := A ∩ M
  let R := F.image d
  let C (P : Finset (Fin n)) := F.filter (fun A => d A = P)
  let G (P : Finset (Fin n)) := (C P).image c
  have dc (A : Finset (Fin n)) : d A ∪ c A = A := sdiff_union_inter A M
  have cu (A B : Finset (Fin n)) : c (A ∪ B) = c A ∪ c B := by
    ext x
    simp only [c, mem_inter, mem_union]
    tauto
  have du (A B : Finset (Fin n)) : d (A ∪ B) = d A ∪ d B := by
    ext x
    simp only [d, mem_sdiff, mem_union]
    tauto
  have memC {P A : Finset (Fin n)} (hA : A ∈ C P) := mem_filter.mp hA
  have g_average (P : Finset (Fin n)) (hP : P ∈ R) :
      7 * (G P).card ≤ 2 * ∑ A ∈ G P, A.card := by
    have inside (A) (hA : A ∈ G P) : A ⊆ M := by
      obtain ⟨X, -, rfl⟩ := mem_image.mp hA
      exact inter_subset_right
    have uc (A) (hA : A ∈ G P) (B) (hB : B ∈ G P) : A ∪ B ∈ G P := by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hA
      obtain ⟨Y, hY, rfl⟩ := mem_image.mp hB
      refine mem_image.mpr ⟨X ∪ Y, mem_filter.mpr ⟨huc _ (memC hX).1 _ (memC hY).1, ?_⟩, cu _ _⟩
      rw [du, (memC hX).2, (memC hY).2, union_idempotent]
    have sat (A) (hA : A ∈ G P) (B) (hBM : B ⊆ M)
        (hb : (B.card = 5 ∧ B ∉ Bad) ∨ 6 ≤ B.card) (hAB : A ⊆ B) :
        B ∈ G P := by
      obtain ⟨X, hX, rfl⟩ := mem_image.mp hA
      have hdB : d B = ∅ := sdiff_eq_empty_iff_subset.mpr hBM
      have hcB : c B = B := inter_eq_left.mpr hBM
      refine mem_image.mpr ⟨X ∪ B, mem_filter.mpr ⟨huc _ (memC hX).1 B (hall B hBM hb), ?_⟩, ?_⟩
      · rw [du, (memC hX).2, hdB, union_empty]
      · rw [cu, hcB, union_eq_right.mpr hAB]
    obtain ⟨X, hX, hxP⟩ := mem_image.mp hP
    have hcX : c X ∈ G P := mem_image_of_mem _ (mem_filter.mpr ⟨hX, hxP⟩)
    have hmG := sat (c X) hcX M (Subset.refl M) (Or.inr (by omega)) inter_subset_right
    exact average_of_saturated M (G P) hM hmG inside uc Bad hfive sat
  have slices (P : Finset (Fin n)) (hP : P ∈ R) :
      7 * (C P).card ≤ 2 * ∑ A ∈ C P, (c A).card := by
    have hi : Set.InjOn c (C P) := by
      intro A hA B hB h
      rw [← dc A, ← dc B, (memC hA).2, (memC hB).2, h]
    have havg := g_average P hP
    dsimp [G] at havg
    rwa [card_image_of_injOn hi, sum_image hi] at havg
  have hmaps : ∀ A ∈ F, d A ∈ R := fun A hA => mem_image_of_mem d hA
  have htotal : 7 * F.card ≤ 2 * ∑ A ∈ F, (c A).card := by
    have h := sum_le_sum slices
    simp only [← mul_sum] at h
    have hcard := card_eq_sum_card_fiberwise hmaps
    have hsum := sum_fiberwise_of_maps_to hmaps (fun A => (c A).card)
    change F.card = ∑ P ∈ R, (C P).card at hcard
    change (∑ P ∈ R, ∑ A ∈ C P, (c A).card) = ∑ A ∈ F, (c A).card at hsum
    rwa [← hcard, hsum] at h
  have hinc : ∑ A ∈ F, (c A).card = ∑ i ∈ M, (F.filter (i ∈ ·)).card := by
    have he (A : Finset (Fin n)) : c A = M.filter (· ∈ A) := by
      ext i
      simp [c, and_comm]
    simp only [he, card_filter]
    rw [sum_comm]
  rw [hinc, mul_sum, ← hM, ← sum_const_nat (s := M) (m := F.card) (fun _ _ => rfl)] at htotal
  obtain ⟨i, _, hi⟩ := exists_le_of_sum_le (card_pos.mp (by omega) : M.Nonempty) htotal
  exact ⟨i, hi⟩
