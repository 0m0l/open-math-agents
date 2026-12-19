import OMAReductions.R_arxiv_2304_14167_R2
import Mathlib

open Finset OMA.S_arxiv_2304_14167

namespace H1Proof

private def HasSum (S : Finset ℕ) : Prop :=
  ∃ x ∈ S, ∃ y ∈ S, ∃ z ∈ S, x + y = z

private instance decidableHasSum (S : Finset ℕ) : Decidable (HasSum S) := by
  unfold HasSum
  infer_instance

private lemma hasSum_mono {S T : Finset ℕ} (hST : S ⊆ T) (hS : HasSum S) : HasSum T := by
  obtain ⟨x, hx, y, hy, z, hz, heq⟩ := hS
  exact ⟨x, hST hx, y, hST hy, z, hST hz, heq⟩

private lemma hasSum_card_ge_two {S : Finset ℕ} (hpos : ∀ u ∈ S, 0 < u) (hS : HasSum S) :
    2 ≤ S.card := by
  obtain ⟨x, hx, y, hy, z, hz, heq⟩ := hS
  have hypos : 0 < y := hpos y hy
  have hne : x ≠ z := by omega
  have hsub : ({x, z} : Finset ℕ) ⊆ S := by
    intro u hu
    simp only [mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl <;> assumption
  have hcard := card_le_card hsub
  simp [hne] at hcard
  exact hcard

private lemma hasSum_pair_iff {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (hxy : x < y) :
    HasSum ({x, y} : Finset ℕ) ↔ 2 * x = y := by
  constructor
  · rintro ⟨a, ha, b, hb, c, hc, heq⟩
    simp only [mem_insert, mem_singleton] at ha hb hc
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> omega
  · intro h
    exact ⟨x, by simp, x, by simp, y, by simp, by omega⟩

/-! ### Part 1: Elementary fiber bound when A0 has at most 2 good pairs -/

private lemma card_sub_of_pair_sub {A0 P : Finset ℕ} (hA0 : A0.card = 4) (hP : P ⊆ A0)
    (hPcard : P.card = 2) :
    (A0.powerset.filter (fun S => P ⊆ S)).card = 4 := by
  have hbij : (A0.powerset.filter (fun S => P ⊆ S)).card = (A0 \ P).powerset.card := by
    apply card_bij (fun S _ => S \ P)
    · intro S hS
      rw [mem_filter, mem_powerset] at hS
      rw [mem_powerset]
      exact sdiff_subset_sdiff hS.1 subset_rfl
    · intro S1 hS1 S2 hS2 heq
      rw [mem_filter] at hS1 hS2
      calc S1 = (S1 \ P) ∪ P := (sdiff_union_of_subset hS1.2).symm
        _ = (S2 \ P) ∪ P := by rw [heq]
        _ = S2 := sdiff_union_of_subset hS2.2
    · intro R hR
      rw [mem_powerset] at hR
      refine ⟨R ∪ P, ?_, ?_⟩
      · rw [mem_filter, mem_powerset]
        exact ⟨union_subset (hR.trans sdiff_subset) hP, subset_union_right⟩
      · have hdis : Disjoint R P := disjoint_of_subset_left hR sdiff_disjoint
        exact union_sdiff_cancel_right hdis
  rw [hbij, card_powerset, card_sdiff, inter_eq_left.mpr hP, hA0, hPcard]
  norm_num

private lemma card_triples_sub_lt_four {A0 : Finset ℕ} {good F1 : Finset (Finset ℕ)}
    {T : Finset ℕ}
    (hA0 : A0.card = 4)
    (hgood_sub : good ⊆ A0.powerset)
    (hgood_pairs : (good.filter (fun S => S.card = 2)).card ≤ 2)
    (hF1_sub : F1 ⊆ good)
    (hT_sub : T ⊆ A0) (hT_card : T.card = 3)
    (hcross : ∀ S1 ∈ F1, S1 ∩ T ∈ good) :
    (F1.filter (fun S => S.card = 3)).card ≤ 3 := by
  -- There are 4 subsets of A0 of size 3: T itself, plus 3 others of the form A0.erase v for v in T.
  -- Their intersections with T are T.erase v (size 2), which are 3 distinct pairs.
  -- At least one of these 3 pairs is not in good, so at least one 3-subset of A0 is not in F1.
  let img := T.image (fun v => T.erase v)
  have himg_card : img.card = 3 := by
    rw [card_image_of_injOn]
    · exact hT_card
    · intro u hu v hv heq
      dsimp only at heq
      by_contra hne
      have hu' : u ∈ T.erase v := mem_erase.mpr ⟨hne, hu⟩
      rw [← heq] at hu'
      exact (mem_erase.mp hu').1 rfl
  have himg_size2 : ∀ Q ∈ img, Q.card = 2 := by
    intro Q hQ
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hQ
    rw [card_erase_of_mem hv, hT_card]
  have hex : ∃ v ∈ T, T.erase v ∉ good := by
    by_contra hall
    push Not at hall
    have hsub : img ⊆ good.filter (fun S => S.card = 2) := by
      intro Q hQ
      obtain ⟨v, hv, rfl⟩ := mem_image.mp hQ
      exact mem_filter.mpr ⟨hall v hv, by rw [card_erase_of_mem hv, hT_card]⟩
    have := card_le_card hsub
    rw [himg_card] at this
    omega
  obtain ⟨v, hvT, hv_not⟩ := hex
  have hvA0 : v ∈ A0 := hT_sub hvT
  have hnotF1 : A0.erase v ∉ F1 := by
    intro hmem
    have hinter : A0.erase v ∩ T = T.erase v := by
      ext u
      simp only [mem_inter, mem_erase]
      constructor
      · rintro ⟨⟨hne, _⟩, huT⟩
        exact ⟨hne, huT⟩
      · rintro ⟨hne, huT⟩
        exact ⟨⟨hne, hT_sub huT⟩, huT⟩
    have hgood := hcross (A0.erase v) hmem
    rw [hinter] at hgood
    exact hv_not hgood
  have hsub3 : F1.filter (fun S => S.card = 3) ⊆ (A0.powersetCard 3).erase (A0.erase v) := by
    intro S hS
    rw [mem_filter] at hS
    refine mem_erase.mpr ⟨fun heq => hnotF1 (heq ▸ hS.1), ?_⟩
    rw [mem_powersetCard]
    exact ⟨mem_powerset.mp (hgood_sub (hF1_sub hS.1)), hS.2⟩
  have hcard3 : (A0.powersetCard 3).card = 4 := by
    rw [card_powersetCard, hA0]
    decide
  have hmem3 : A0.erase v ∈ A0.powersetCard 3 := by
    rw [mem_powersetCard]
    exact ⟨erase_subset v A0, by rw [card_erase_of_mem hvA0, hA0]⟩
  have hle := card_le_card hsub3
  rw [card_erase_of_mem hmem3, hcard3] at hle
  exact hle

private lemma fiber_card_decomp {A0 : Finset ℕ} {G : Finset (Finset ℕ)}
    (hsub : G ⊆ A0.powerset) (hA0 : A0.card = 4) (hge2 : ∀ S ∈ G, 2 ≤ S.card) :
    G.card = (G.filter (fun S => S.card = 2)).card +
             (G.filter (fun S => S.card = 3)).card +
             (G.filter (fun S => S.card = 4)).card := by
  have hpart : G = G.filter (fun S => S.card = 2) ∪
      (G.filter (fun S => S.card = 3) ∪ G.filter (fun S => S.card = 4)) := by
    ext S
    simp only [mem_union, mem_filter]
    constructor
    · intro hS
      have h1 := hge2 S hS
      have h2 : S.card ≤ 4 := hA0 ▸ card_le_card (mem_powerset.mp (hsub hS))
      have h3 : S.card = 2 ∨ S.card = 3 ∨ S.card = 4 := by omega
      rcases h3 with h3 | h3 | h3
      · left; exact ⟨hS, h3⟩
      · right; left; exact ⟨hS, h3⟩
      · right; right; exact ⟨hS, h3⟩
    · rintro (⟨hS, _⟩ | ⟨hS, _⟩ | ⟨hS, _⟩) <;> exact hS
  have hd1 : Disjoint (G.filter (fun S => S.card = 2))
      (G.filter (fun S => S.card = 3) ∪ G.filter (fun S => S.card = 4)) := by
    rw [disjoint_left]
    intro S h1 h2
    simp only [mem_union, mem_filter] at h1 h2
    omega
  have hd2 : Disjoint (G.filter (fun S => S.card = 3)) (G.filter (fun S => S.card = 4)) := by
    rw [disjoint_left]
    intro S h1 h2
    simp only [mem_filter] at h1 h2
    omega
  conv_lhs => rw [hpart]
  rw [card_union_of_disjoint hd1, card_union_of_disjoint hd2]
  omega

private lemma card_size4_le_one {A0 : Finset ℕ} {G : Finset (Finset ℕ)}
    (hsub : G ⊆ A0.powerset) (hA0 : A0.card = 4) :
    (G.filter (fun S => S.card = 4)).card ≤ 1 := by
  have h1 : G.filter (fun S => S.card = 4) ⊆ {A0} := by
    intro S hS
    rw [mem_filter] at hS
    rw [mem_singleton]
    exact eq_of_subset_of_card_le (mem_powerset.mp (hsub hS.1)) (by omega)
  simpa using card_le_card h1

private lemma card_size3_le_four {A0 : Finset ℕ} {G : Finset (Finset ℕ)}
    (hsub : G ⊆ A0.powerset) (hA0 : A0.card = 4) :
    (G.filter (fun S => S.card = 3)).card ≤ 4 := by
  have h1 : G.filter (fun S => S.card = 3) ⊆ A0.powersetCard 3 := by
    intro S hS
    rw [mem_filter] at hS
    rw [mem_powersetCard]
    exact ⟨mem_powerset.mp (hsub hS.1), hS.2⟩
  have hle := card_le_card h1
  rw [card_powersetCard, hA0] at hle
  simpa using hle

private lemma non_geom_cross_bound {A0 : Finset ℕ} {good F1 F2 : Finset (Finset ℕ)}
    (hA0 : A0.card = 4)
    (hgood_sub : good ⊆ A0.powerset)
    (hgood_ge2 : ∀ S ∈ good, 2 ≤ S.card)
    (hgood_pairs : (good.filter (fun S => S.card = 2)).card ≤ 2)
    (hF1 : F1 ⊆ good) (hF2 : F2 ⊆ good)
    (hcross : ∀ S1 ∈ F1, ∀ S2 ∈ F2, S1 ∩ S2 ∈ good) :
    F1.card + F2.card ≤ 8 := by
  have hgood_card : good.card ≤ 7 := by
    have hd := fiber_card_decomp hgood_sub hA0 hgood_ge2
    have h3 := card_size3_le_four hgood_sub hA0
    have h4 := card_size4_le_one hgood_sub hA0
    omega
  have hF1_le7 : F1.card ≤ 7 := (card_le_card hF1).trans hgood_card
  have hF2_le7 : F2.card ≤ 7 := (card_le_card hF2).trans hgood_card
  by_cases hsmall : F1.card ≤ 1 ∨ F2.card ≤ 1
  · omega
  push Not at hsmall
  obtain ⟨hF1_ge2, hF2_ge2⟩ := hsmall
  -- Helper: if a side contains a pair P, the other side has card <= 4 and all its members contain P.
  have pair_forces_sub : ∀ {X Y : Finset (Finset ℕ)} {P : Finset ℕ},
      X ⊆ good → Y ⊆ good → (∀ S1 ∈ X, ∀ S2 ∈ Y, S1 ∩ S2 ∈ good) →
      P ∈ X → P.card = 2 → ∀ S ∈ Y, P ⊆ S := by
    intro X Y P _ _ hcr hPX hPcard S hSY
    have hgood_inter := hcr P hPX S hSY
    have hge2 := hgood_ge2 (P ∩ S) hgood_inter
    have hsubP : P ∩ S ⊆ P := inter_subset_left
    have heq : P ∩ S = P := eq_of_subset_of_card_le hsubP (by omega)
    intro x hx
    rw [← heq] at hx
    exact (mem_inter.mp hx).2
  have pair_bound : ∀ {X Y : Finset (Finset ℕ)} {P : Finset ℕ},
      X ⊆ good → Y ⊆ good → (∀ S1 ∈ X, ∀ S2 ∈ Y, S1 ∩ S2 ∈ good) →
      P ∈ X → P.card = 2 → Y.card ≤ 4 := by
    intro X Y P hX hY hcr hPX hPcard
    have hPA0 : P ⊆ A0 := mem_powerset.mp (hgood_sub (hX hPX))
    have hYsub : Y ⊆ A0.powerset.filter (fun S => P ⊆ S) := by
      intro S hS
      exact mem_filter.mpr ⟨hgood_sub (hY hS), pair_forces_sub hX hY hcr hPX hPcard S hS⟩
    have hle := card_le_card hYsub
    rw [card_sub_of_pair_sub hA0 hPA0 hPcard] at hle
    exact hle
  -- Helper when one side has a pair P and the other does not have P:
  have one_pair_case : ∀ {X Y : Finset (Finset ℕ)} {P : Finset ℕ},
      X ⊆ good → Y ⊆ good → (∀ S1 ∈ X, ∀ S2 ∈ Y, S1 ∩ S2 ∈ good) →
      2 ≤ Y.card → P ∈ X → P.card = 2 → X.card + Y.card ≤ 8 := by
    intro X Y P hX hY hcr hYge2 hPX hPcard
    have hYle4 := pair_bound hX hY hcr hPX hPcard
    by_cases hPY : P ∈ Y
    · have hXle4 := pair_bound hY hX (fun S2 h2 S1 h1 => by rw [inter_comm]; exact hcr S1 h1 S2 h2)
        hPY hPcard
      omega
    · -- P not in Y, so Y <= (A0.powerset.filter (P <= .)).erase P, card <= 3
      have hPA0 : P ⊆ A0 := mem_powerset.mp (hgood_sub (hX hPX))
      have hYsub : Y ⊆ (A0.powerset.filter (fun S => P ⊆ S)).erase P := by
        intro S hS
        refine mem_erase.mpr ⟨fun heq => hPY (heq ▸ hS), ?_⟩
        exact mem_filter.mpr ⟨hgood_sub (hY hS), pair_forces_sub hX hY hcr hPX hPcard S hS⟩
      have hPmem : P ∈ A0.powerset.filter (fun S => P ⊆ S) :=
        mem_filter.mpr ⟨mem_powerset.mpr hPA0, subset_rfl⟩
      have hYle3 : Y.card ≤ 3 := by
        have hle := card_le_card hYsub
        rw [card_erase_of_mem hPmem, card_sub_of_pair_sub hA0 hPA0 hPcard] at hle
        exact hle
      -- Every element of Y has card >= 3 (since P <= S and S != P)
      have hYge3 : ∀ S ∈ Y, 3 ≤ S.card := by
        intro S hS
        have hPS := pair_forces_sub hX hY hcr hPX hPcard S hS
        have hne : S ≠ P := fun heq => hPY (heq ▸ hS)
        have hlt : P.card < S.card := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hPS, hne.symm⟩)
        omega
      -- Y has card >= 2 and at most one element of card 4, so Y contains a 3-set T
      have hY4 := card_size4_le_one (hY.trans hgood_sub) hA0
      have hYd := fiber_card_decomp (hY.trans hgood_sub) hA0 (fun S hS => hgood_ge2 S (hY hS))
      have hY2 : (Y.filter (fun S => S.card = 2)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        intro S hS
        have := hYge3 S hS
        omega
      have hY3_pos : 0 < (Y.filter (fun S => S.card = 3)).card := by omega
      obtain ⟨T, hT⟩ := card_pos.mp hY3_pos
      rw [mem_filter] at hT
      have hX3 : (X.filter (fun S => S.card = 3)).card ≤ 3 :=
        card_triples_sub_lt_four hA0 hgood_sub hgood_pairs hX
          (mem_powerset.mp (hgood_sub (hY hT.1))) hT.2 (fun S1 hS1 => hcr S1 hS1 T hT.1)
      have hX4 := card_size4_le_one (hX.trans hgood_sub) hA0
      have hXd := fiber_card_decomp (hX.trans hgood_sub) hA0 (fun S hS => hgood_ge2 S (hX hS))
      have hX2_le2 : (X.filter (fun S => S.card = 2)).card ≤ 2 :=
        (card_le_card (filter_subset_filter _ hX)).trans hgood_pairs
      by_cases hYeq3 : Y.card = 3
      · -- Then Y contains TWO distinct 3-sets T1, T2 containing P.
        -- Any pair Q in X must be contained in T1 and in T2, so Q <= T1 ∩ T2 = P, hence Q = P!
        have hY3_ge2 : 2 ≤ (Y.filter (fun S => S.card = 3)).card := by omega
        obtain ⟨T1, hT1, T2, hT2, hTne⟩ := one_lt_card.mp (by omega : 1 < (Y.filter (fun S => S.card = 3)).card)
        rw [mem_filter] at hT1 hT2
        have hX2_le1 : (X.filter (fun S => S.card = 2)).card ≤ 1 := by
          have hsubP : X.filter (fun S => S.card = 2) ⊆ {P} := by
            intro Q hQ
            rw [mem_filter] at hQ
            rw [mem_singleton]
            have hQT1 : Q ⊆ T1 := by
              have h1 := hgood_ge2 (Q ∩ T1) (hcr Q hQ.1 T1 hT1.1)
              have heq := eq_of_subset_of_card_le inter_subset_left (by omega : Q.card ≤ (Q ∩ T1).card)
              intro x hx
              rw [← heq] at hx
              exact (mem_inter.mp hx).2
            have hQT2 : Q ⊆ T2 := by
              have h2 := hgood_ge2 (Q ∩ T2) (hcr Q hQ.1 T2 hT2.1)
              have heq := eq_of_subset_of_card_le inter_subset_left (by omega : Q.card ≤ (Q ∩ T2).card)
              intro x hx
              rw [← heq] at hx
              exact (mem_inter.mp hx).2
            have hPT1 := pair_forces_sub hX hY hcr hPX hPcard T1 hT1.1
            have hPT2 := pair_forces_sub hX hY hcr hPX hPcard T2 hT2.1
            have hPsub : P ⊆ T1 ∩ T2 := subset_inter hPT1 hPT2
            have hT12_lt : (T1 ∩ T2).card < 3 := by
              by_contra hge
              have hT1eq : T1 ∩ T2 = T1 := eq_of_subset_of_card_le inter_subset_left (by omega)
              have hT2eq : T1 ∩ T2 = T2 := eq_of_subset_of_card_le inter_subset_right (by omega)
              exact hTne (hT1eq.symm.trans hT2eq)
            have hT12_eq_P : T1 ∩ T2 = P :=
              (eq_of_subset_of_card_le hPsub (by omega)).symm
            have hQsubP : Q ⊆ P := hT12_eq_P ▸ subset_inter hQT1 hQT2
            exact eq_of_subset_of_card_le hQsubP (by omega)
          simpa using card_le_card hsubP
        omega
      · omega
  by_cases h1 : ∃ P ∈ F1, P.card = 2
  · obtain ⟨P, hP1, hPc⟩ := h1
    exact one_pair_case hF1 hF2 hcross hF2_ge2 hP1 hPc
  · by_cases h2 : ∃ P ∈ F2, P.card = 2
    · obtain ⟨P, hP2, hPc⟩ := h2
      have := one_pair_case hF2 hF1
        (fun S2 hS2 S1 hS1 => by rw [inter_comm]; exact hcross S1 hS1 S2 hS2)
        hF1_ge2 hP2 hPc
      omega
    · -- Neither F1 nor F2 has a 2-set
      push Not at h1 h2
      have hF1_2 : (F1.filter (fun S => S.card = 2)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact h1
      have hF2_2 : (F2.filter (fun S => S.card = 2)).card = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact h2
      have hF1_d := fiber_card_decomp (hF1.trans hgood_sub) hA0 (fun S hS => hgood_ge2 S (hF1 hS))
      have hF2_d := fiber_card_decomp (hF2.trans hgood_sub) hA0 (fun S hS => hgood_ge2 S (hF2 hS))
      have hF1_4 := card_size4_le_one (hF1.trans hgood_sub) hA0
      have hF2_4 := card_size4_le_one (hF2.trans hgood_sub) hA0
      obtain ⟨T2, hT2⟩ := card_pos.mp (by omega : 0 < (F2.filter (fun S => S.card = 3)).card)
      obtain ⟨T1, hT1⟩ := card_pos.mp (by omega : 0 < (F1.filter (fun S => S.card = 3)).card)
      rw [mem_filter] at hT1 hT2
      have hF1_3 := card_triples_sub_lt_four hA0 hgood_sub hgood_pairs hF1
        (mem_powerset.mp (hgood_sub (hF2 hT2.1))) hT2.2 (fun S1 hS1 => hcross S1 hS1 T2 hT2.1)
      have hF2_3 := card_triples_sub_lt_four hA0 hgood_sub hgood_pairs hF2
        (mem_powerset.mp (hgood_sub (hF1 hT1.1))) hT1.2
        (fun S2 hS2 => by rw [inter_comm]; exact hcross T1 hT1.1 S2 hS2)
      omega

/-! ### Part 2: Discrete Shearer Density Lemma and Cross-Intersecting Bound -/

private lemma weighted_prod_le_sum {ι : Type*} [DecidableEq ι] (J : Finset ι) (w z : ι → ℝ)
    (hw : ∀ i ∈ J, 0 ≤ w i) (hW : ∑ i ∈ J, w i ≤ 1) (hz : ∀ i ∈ J, 0 ≤ z i) :
    ∏ i ∈ J, z i ^ w i ≤ (1 - ∑ i ∈ J, w i) + ∑ i ∈ J, w i * z i := by
  let s : Finset (Option ι) := insert none (J.image some)
  let w' : Option ι → ℝ := fun o => match o with
    | none => 1 - ∑ i ∈ J, w i
    | some i => w i
  let z' : Option ι → ℝ := fun o => match o with
    | none => 1
    | some i => z i
  have hnone : none ∉ J.image some := by simp
  have hw' : ∀ o ∈ s, 0 ≤ w' o := by
    intro o ho
    rcases mem_insert.mp ho with rfl | ho
    · simp only [w']; linarith
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      exact hw i hi
  have hsum : ∑ o ∈ s, w' o = 1 := by
    rw [sum_insert hnone, sum_image (by intro a _ b _ h; exact Option.some.inj h)]
    simp only [w']
    ring
  have hz' : ∀ o ∈ s, 0 ≤ z' o := by
    intro o ho
    rcases mem_insert.mp ho with rfl | ho
    · simp only [z']; norm_num
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp ho
      exact hz i hi
  have hgm := Real.geom_mean_le_arith_mean_weighted s w' z' hw' hsum hz'
  rw [prod_insert hnone, prod_image (by intro a _ b _ h; exact Option.some.inj h),
      sum_insert hnone, sum_image (by intro a _ b _ h; exact Option.some.inj h)] at hgm
  simp only [w', z', Real.one_rpow, one_mul, mul_one] at hgm
  exact hgm

private lemma cross_intersecting_card_sum {U : Finset ℕ} {A B : Finset (Finset ℕ)}
    (hA : A ⊆ U.powerset) (hB : B ⊆ U.powerset)
    (hcr : ∀ R1 ∈ A, ∀ R2 ∈ B, ¬ Disjoint R1 R2) :
    A.card + B.card ≤ 2 ^ U.card := by
  let compB := B.image (fun R => U \ R)
  have hcomp_card : compB.card = B.card := by
    apply card_image_of_injOn
    intro R1 hR1 R2 hR2 heq
    have h1 : R1 ⊆ U := mem_powerset.mp (hB hR1)
    have h2 : R2 ⊆ U := mem_powerset.mp (hB hR2)
    have := congrArg (fun X => U \ X) heq
    simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using this
  have hdis : Disjoint A compB := by
    rw [disjoint_left]
    intro R hRA hRB
    obtain ⟨R2, hR2, heq⟩ := mem_image.mp hRB
    apply hcr R hRA R2 hR2
    rw [← heq]
    exact sdiff_disjoint
  have hsub : A ∪ compB ⊆ U.powerset := by
    intro R hR
    rcases mem_union.mp hR with hR | hR
    · exact hA hR
    · obtain ⟨R2, _, rfl⟩ := mem_image.mp hR
      exact mem_powerset.mpr sdiff_subset
  have hle := card_le_card hsub
  rw [card_union_of_disjoint hdis, hcomp_card, card_powerset] at hle
  exact hle

private lemma shearer_density {ι : Type*} [DecidableEq ι]
    (U : Finset ℕ) :
    ∀ (A : Finset (Finset ℕ)), A ⊆ U.powerset →
    ∀ (I : Finset ι) (T : ι → Finset ℕ) (w : ι → ℝ),
    (∀ i ∈ I, T i ⊆ U) →
    (∀ i ∈ I, 0 ≤ w i) →
    (∀ u ∈ U, ∑ i ∈ I.filter (fun i => u ∈ T i), w i ≤ 1) →
    (A.card : ℝ) / (2 : ℝ) ^ U.card ≤
      ∏ i ∈ I, (((A.image (fun R => R ∩ T i)).card : ℝ) / (2 : ℝ) ^ (T i).card) ^ (w i) := by
  induction U using Finset.induction_on with
  | empty =>
    intro A hA I T w hT hw _
    by_cases hAne : A.Nonempty
    · have hAeq : A = {∅} := by
        ext R
        simp only [mem_singleton]
        constructor
        · intro hR
          exact subset_empty.mp (mem_powerset.mp (hA hR))
        · rintro rfl
          obtain ⟨R0, hR0⟩ := hAne
          have hR0e : R0 = ∅ := subset_empty.mp (mem_powerset.mp (hA hR0))
          exact hR0e ▸ hR0
      subst hAeq
      have hTeq : ∀ i ∈ I, T i = ∅ := fun i hi => subset_empty.mp (hT i hi)
      have hprod : ∏ i ∈ I,
          ((((({∅} : Finset (Finset ℕ)).image (fun R => R ∩ T i)).card : ℝ) / (2 : ℝ) ^ (T i).card)) ^ (w i) = 1 := by
        apply prod_eq_one
        intro i hi
        rw [hTeq i hi]
        simp
      rw [hprod]
      simp
    · rw [not_nonempty_iff_eq_empty.mp hAne]
      simp only [card_empty, Nat.cast_zero, zero_div]
      apply prod_nonneg
      intro i hi
      exact Real.rpow_nonneg (by positivity) _
  | @insert x U' hxU' ih =>
    intro A hA I T w hT hw hcov
    by_cases hAne : A.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.mp hAne]
      simp only [card_empty, Nat.cast_zero, zero_div]
      apply prod_nonneg
      intro i hi
      exact Real.rpow_nonneg (by positivity) _
    let A0 : Finset (Finset ℕ) := A.filter (fun R => x ∉ R)
    let A1 : Finset (Finset ℕ) := (A.filter (fun R => x ∈ R)).image (fun R => R.erase x)
    have hA0_sub : A0 ⊆ U'.powerset := by
      intro R hR
      rw [mem_filter] at hR
      rw [mem_powerset]
      intro u hu
      have hu' := mem_powerset.mp (hA hR.1) hu
      exact (mem_insert.mp hu').resolve_left (fun heq => hR.2 (heq ▸ hu))
    have hA1_sub : A1 ⊆ U'.powerset := by
      intro R hR
      obtain ⟨R', hR', rfl⟩ := mem_image.mp hR
      rw [mem_filter] at hR'
      rw [mem_powerset]
      intro u hu
      obtain ⟨hne, hu'⟩ := mem_erase.mp hu
      exact (mem_insert.mp (mem_powerset.mp (hA hR'.1) hu')).resolve_left hne
    have hA1_card : A1.card = (A.filter (fun R => x ∈ R)).card := by
      apply card_image_of_injOn
      intro R1 hR1 R2 hR2 heq
      rw [mem_coe, mem_filter] at hR1 hR2
      have := congrArg (insert x) heq
      simpa [insert_erase hR1.2, insert_erase hR2.2] using this
    have hA_card : A.card = A0.card + A1.card := by
      rw [hA1_card]
      exact (card_filter_add_card_filter_not (s := A) (p := fun R => x ∈ R)).symm.trans (add_comm _ _)
    let T' : ι → Finset ℕ := fun i => (T i).erase x
    have hT'_sub : ∀ i ∈ I, T' i ⊆ U' := by
      intro i hi u hu
      obtain ⟨hne, hu'⟩ := mem_erase.mp hu
      exact (mem_insert.mp (hT i hi hu')).resolve_left hne
    have hcov' : ∀ u ∈ U', ∑ i ∈ I.filter (fun i => u ∈ T' i), w i ≤ 1 := by
      intro u hu
      have hne : u ≠ x := fun heq => hxU' (heq ▸ hu)
      have hfilt : I.filter (fun i => u ∈ T' i) = I.filter (fun i => u ∈ T i) := by
        ext i
        simp only [mem_filter, T', mem_erase, hne, ne_eq, not_false_eq_true, true_and]
      rw [hfilt]
      exact hcov u (mem_insert_of_mem hu)
    -- Apply IH to A0 and A1
    have ih0 := ih A0 hA0_sub I T' w hT'_sub hw hcov'
    have ih1 := ih A1 hA1_sub I T' w hT'_sub hw hcov'
    -- Define densities
    let r : ι → ℝ := fun i => ((A.image (fun R => R ∩ T i)).card : ℝ) / (2 : ℝ) ^ (T i).card
    let p : ι → ℝ := fun i => ((A0.image (fun R => R ∩ T' i)).card : ℝ) / (2 : ℝ) ^ (T' i).card
    let q : ι → ℝ := fun i => ((A1.image (fun R => R ∩ T' i)).card : ℝ) / (2 : ℝ) ^ (T' i).card
    have hr_pos : ∀ i ∈ I, 0 < r i := by
      intro i _
      have hne_img : (A.image (fun R => R ∩ T i)).Nonempty := hAne.image _
      have hpos_card : (0 : ℝ) < (A.image (fun R => R ∩ T i)).card := Nat.cast_pos.mpr (card_pos.mpr hne_img)
      exact div_pos hpos_card (by positivity)
    have hr_prod_pos : 0 < ∏ i ∈ I, r i ^ w i := by
      apply prod_pos
      intro i hi
      exact Real.rpow_pos_of_pos (hr_pos i hi) _
    have hp_nonneg : ∀ i, 0 ≤ p i := fun i => by positivity
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i => by positivity
    -- Compare p i, q i with r i
    have hnot_in : ∀ i ∈ I, x ∉ T i → p i ≤ r i ∧ q i ≤ r i := by
      intro i _ hxTi
      have hTeq : T' i = T i := erase_eq_of_notMem hxTi
      constructor
      · simp only [p, r, hTeq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast card_le_card (by
          intro S hS
          obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
          exact mem_image.mpr ⟨R, (mem_filter.mp hR).1, rfl⟩)
      · simp only [q, r, hTeq]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact_mod_cast card_le_card (by
          intro S hS
          obtain ⟨R, hR, rfl⟩ := mem_image.mp hS
          obtain ⟨R', hR', rfl⟩ := mem_image.mp hR
          refine mem_image.mpr ⟨R', (mem_filter.mp hR').1, ?_⟩
          ext u
          simp only [mem_inter, mem_erase]
          constructor
          · rintro ⟨huR', huT⟩; exact ⟨⟨fun heq => hxTi (heq ▸ huT), huR'⟩, huT⟩
          · rintro ⟨⟨_, huR'⟩, huT⟩; exact ⟨huR', huT⟩)
    have hin : ∀ i ∈ I, x ∈ T i → p i + q i ≤ 2 * r i := by
      intro i _ hxTi
      have hcardT : (T i).card = (T' i).card + 1 := by
        simp only [T']
        exact (card_erase_add_one hxTi).symm
      have hpow : (2 : ℝ) ^ (T i).card = 2 * (2 : ℝ) ^ (T' i).card := by
        rw [hcardT, pow_succ, mul_comm]
      -- Show |A0.image (. & T' i)| + |A1.image (. & T' i)| <= |A.image (. & T i)|
      have hcard_sum : (A0.image (fun R => R ∩ T' i)).card +
          (A1.image (fun R => R ∩ T' i)).card ≤ (A.image (fun R => R ∩ T i)).card := by
        let img0 := A0.image (fun R => R ∩ T' i)
        let img1 := (A1.image (fun R => R ∩ T' i)).image (insert x)
        have himg1_card : img1.card = (A1.image (fun R => R ∩ T' i)).card := by
          apply card_image_of_injOn
          intro S1 hS1 S2 hS2 heq
          obtain ⟨R1, _, rfl⟩ := mem_image.mp hS1
          obtain ⟨R2, _, rfl⟩ := mem_image.mp hS2
          have h1 : x ∉ R1 ∩ T' i := fun hm => (mem_erase.mp (mem_inter.mp hm).2).1 rfl
          have h2 : x ∉ R2 ∩ T' i := fun hm => (mem_erase.mp (mem_inter.mp hm).2).1 rfl
          have := congrArg (fun Z => Z.erase x) heq
          simpa [erase_insert h1, erase_insert h2] using this
        have hdis : Disjoint img0 img1 := by
          rw [disjoint_left]
          intro S hS0 hS1
          obtain ⟨R0, _, rfl⟩ := mem_image.mp hS0
          obtain ⟨S', _, heq⟩ := mem_image.mp hS1
          have hxS : x ∈ R0 ∩ T' i := heq ▸ mem_insert_self x S'
          exact (mem_erase.mp (mem_inter.mp hxS).2).1 rfl
        have hsub_u : img0 ∪ img1 ⊆ A.image (fun R => R ∩ T i) := by
          intro S hS
          rcases mem_union.mp hS with hS | hS
          · obtain ⟨R0, hR0, rfl⟩ := mem_image.mp hS
            rw [mem_filter] at hR0
            refine mem_image.mpr ⟨R0, hR0.1, ?_⟩
            ext u
            simp only [mem_inter, T', mem_erase]
            constructor
            · rintro ⟨huR0, huT⟩; exact ⟨huR0, fun heq => hR0.2 (heq ▸ huR0), huT⟩
            · rintro ⟨huR0, _, huT⟩; exact ⟨huR0, huT⟩
          · obtain ⟨S', hS', rfl⟩ := mem_image.mp hS
            obtain ⟨R1, hR1, rfl⟩ := mem_image.mp hS'
            obtain ⟨R', hR', rfl⟩ := mem_image.mp hR1
            rw [mem_filter] at hR'
            refine mem_image.mpr ⟨R', hR'.1, ?_⟩
            ext u
            simp only [mem_insert, mem_inter, T', mem_erase]
            constructor
            · rintro ⟨huR', huT⟩
              by_cases hux : u = x
              · left; exact hux
              · right; exact ⟨⟨hux, huR'⟩, ⟨hux, huT⟩⟩
            · rintro (rfl | ⟨⟨_, huR'⟩, ⟨_, huT⟩⟩)
              · exact ⟨hR'.2, hxTi⟩
              · exact ⟨huR', huT⟩
        have hle := card_le_card hsub_u
        rw [card_union_of_disjoint hdis, himg1_card] at hle
        exact hle
      simp only [p, q, r, hpow]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (T' i).card := by positivity
      rw [← add_div]
      have hcast : ((A0.image (fun R => R ∩ T' i)).card : ℝ) +
          ((A1.image (fun R => R ∩ T' i)).card : ℝ) ≤ ((A.image (fun R => R ∩ T i)).card : ℝ) := by
        exact_mod_cast hcard_sum
      calc (((A0.image (fun R => R ∩ T' i)).card : ℝ) + ((A1.image (fun R => R ∩ T' i)).card : ℝ)) /
              (2 : ℝ) ^ (T' i).card
          ≤ ((A.image (fun R => R ∩ T i)).card : ℝ) / (2 : ℝ) ^ (T' i).card :=
            div_le_div_of_nonneg_right hcast h2pos.le
        _ = 2 * (((A.image (fun R => R ∩ T i)).card : ℝ) / (2 * (2 : ℝ) ^ (T' i).card)) := by
            field_simp
    -- Now combine using weighted AM-GM on J = I.filter (x in T .)
    let J := I.filter (fun i => x ∈ T i)
    have hW : ∑ i ∈ J, w i ≤ 1 := hcov x (mem_insert_self x U')
    have hratio : ∀ (f : ι → ℝ), (∀ i ∈ I, 0 ≤ f i) →
        (∀ i ∈ I, x ∉ T i → f i ≤ r i) →
        (∏ i ∈ I, f i ^ w i) / (∏ i ∈ I, r i ^ w i) ≤ ∏ i ∈ J, (f i / r i) ^ w i := by
      intro f hf hfn
      rw [← prod_div_distrib]
      have hterm : ∀ i ∈ I, f i ^ w i / r i ^ w i = (f i / r i) ^ w i := by
        intro i hi
        rw [Real.div_rpow (hf i hi) (hr_pos i hi).le]
      rw [prod_congr rfl hterm]
      have hsplit : ∏ i ∈ I, (f i / r i) ^ w i =
          (∏ i ∈ J, (f i / r i) ^ w i) * (∏ i ∈ I.filter (fun i => x ∉ T i), (f i / r i) ^ w i) := by
        exact (prod_filter_mul_prod_filter_not I (fun i => x ∈ T i) (fun i => (f i / r i) ^ w i)).symm
      rw [hsplit]
      have hle1 : ∏ i ∈ I.filter (fun i => x ∉ T i), (f i / r i) ^ w i ≤ 1 := by
        apply prod_le_one
        · intro i hi
          rw [mem_filter] at hi
          exact Real.rpow_nonneg (div_nonneg (hf i hi.1) (hr_pos i hi.1).le) _
        · intro i hi
          rw [mem_filter] at hi
          apply Real.rpow_le_one (div_nonneg (hf i hi.1) (hr_pos i hi.1).le)
          · exact (div_le_one (hr_pos i hi.1)).mpr (hfn i hi.1 hi.2)
          · exact hw i hi.1
      have hnonneg : 0 ≤ ∏ i ∈ J, (f i / r i) ^ w i := by
        apply prod_nonneg
        intro i hi
        rw [mem_filter] at hi
        exact Real.rpow_nonneg (div_nonneg (hf i hi.1) (hr_pos i hi.1).le) _
      calc (∏ i ∈ J, (f i / r i) ^ w i) * (∏ i ∈ I.filter (fun i => x ∉ T i), (f i / r i) ^ w i)
          ≤ (∏ i ∈ J, (f i / r i) ^ w i) * 1 := mul_le_mul_of_nonneg_left hle1 hnonneg
        _ = ∏ i ∈ J, (f i / r i) ^ w i := mul_one _
    have h0_bound : (∏ i ∈ I, p i ^ w i) / (∏ i ∈ I, r i ^ w i) ≤
        (1 - ∑ i ∈ J, w i) + ∑ i ∈ J, w i * (p i / r i) := by
      calc (∏ i ∈ I, p i ^ w i) / (∏ i ∈ I, r i ^ w i)
          ≤ ∏ i ∈ J, (p i / r i) ^ w i := hratio p (fun i _ => hp_nonneg i) (fun i hi hx => (hnot_in i hi hx).1)
        _ ≤ (1 - ∑ i ∈ J, w i) + ∑ i ∈ J, w i * (p i / r i) :=
            weighted_prod_le_sum J w (fun i => p i / r i)
              (fun i hi => hw i (mem_filter.mp hi).1) hW
              (fun i hi => div_nonneg (hp_nonneg i) (hr_pos i (mem_filter.mp hi).1).le)
    have h1_bound : (∏ i ∈ I, q i ^ w i) / (∏ i ∈ I, r i ^ w i) ≤
        (1 - ∑ i ∈ J, w i) + ∑ i ∈ J, w i * (q i / r i) := by
      calc (∏ i ∈ I, q i ^ w i) / (∏ i ∈ I, r i ^ w i)
          ≤ ∏ i ∈ J, (q i / r i) ^ w i := hratio q (fun i _ => hq_nonneg i) (fun i hi hx => (hnot_in i hi hx).2)
        _ ≤ (1 - ∑ i ∈ J, w i) + ∑ i ∈ J, w i * (q i / r i) :=
            weighted_prod_le_sum J w (fun i => q i / r i)
              (fun i hi => hw i (mem_filter.mp hi).1) hW
              (fun i hi => div_nonneg (hq_nonneg i) (hr_pos i (mem_filter.mp hi).1).le)
    have hsum_le2 : ((∏ i ∈ I, p i ^ w i) + (∏ i ∈ I, q i ^ w i)) / (∏ i ∈ I, r i ^ w i) ≤ 2 := by
      rw [add_div]
      have hadd := add_le_add h0_bound h1_bound
      have hcomb : ∑ i ∈ J, w i * (p i / r i) + ∑ i ∈ J, w i * (q i / r i) ≤ 2 * ∑ i ∈ J, w i := by
        rw [← sum_add_distrib, mul_sum]
        apply sum_le_sum
        intro i hi
        have hiI := (mem_filter.mp hi).1
        have hxTi := (mem_filter.mp hi).2
        have hpi := hin i hiI hxTi
        have hrp := hr_pos i hiI
        have hdiv : p i / r i + q i / r i ≤ 2 := by
          rw [← add_div, div_le_iff₀ hrp]
          exact hpi
        have hwi := hw i hiI
        nlinarith
      linarith
    have hcard_ins : (insert x U').card = U'.card + 1 := card_insert_of_notMem hxU'
    have hA_dens : (A.card : ℝ) / (2 : ℝ) ^ (insert x U').card =
        ((A0.card : ℝ) / (2 : ℝ) ^ U'.card + (A1.card : ℝ) / (2 : ℝ) ^ U'.card) / 2 := by
      rw [hA_card, hcard_ins, pow_succ]
      push_cast
      ring
    rw [hA_dens]
    have hnum_le : (A0.card : ℝ) / (2 : ℝ) ^ U'.card + (A1.card : ℝ) / (2 : ℝ) ^ U'.card ≤
        2 * (∏ i ∈ I, r i ^ w i) := by
      have hle := add_le_add ih0 ih1
      have hmul := (div_le_iff₀ hr_prod_pos).mp hsum_le2
      exact hle.trans hmul
    linarith

private lemma shearer_cross_bound {U : Finset ℕ} {A B : Finset (Finset ℕ)}
    (hA : A ⊆ U.powerset) (hB : B ⊆ U.powerset)
    {I : Finset ℕ} (hIne : I.Nonempty) (S : ℕ → Finset ℕ)
    (hS_cov : ∀ u ∈ U, I.card ≤ 4 * (I.filter (fun d => u ∈ S d)).card)
    (hcross : ∀ d ∈ I, ∀ R1 ∈ A, ∀ R2 ∈ B, ¬ Disjoint (R1 ∩ (U \ S d)) (R2 ∩ (U \ S d))) :
    ((A.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
    ((B.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
  let T : ℕ → Finset ℕ := fun d => U \ S d
  let N : ℝ := (I.card : ℝ)
  have hNpos : 0 < N := Nat.cast_pos.mpr (card_pos.mpr hIne)
  let w : ℕ → ℝ := fun _ => (4 : ℝ) / (3 * N)
  have hT_sub : ∀ d ∈ I, T d ⊆ U := fun d _ => sdiff_subset
  have hw_nonneg : ∀ d ∈ I, 0 ≤ w d := fun _ _ => by positivity
  have hcov : ∀ u ∈ U, ∑ d ∈ I.filter (fun d => u ∈ T d), w d ≤ 1 := by
    intro u hu
    rw [sum_const, nsmul_eq_mul]
    have hfilt : I.filter (fun d => u ∈ T d) = I.filter (fun d => u ∉ S d) := by
      ext d
      simp only [mem_filter, T, mem_sdiff, hu, true_and]
    rw [hfilt]
    have hsum_c := card_filter_add_card_filter_not (s := I) (p := fun d => u ∈ S d)
    have h4 := hS_cov u hu
    have h3 : 4 * (I.filter (fun d => u ∉ S d)).card ≤ 3 * I.card := by omega
    have h3r : (4 : ℝ) * ((I.filter (fun d => u ∉ S d)).card : ℝ) ≤ 3 * (I.card : ℝ) := by
      exact_mod_cast h3
    change ((I.filter (fun d => u ∉ S d)).card : ℝ) * ((4 : ℝ) / (3 * (I.card : ℝ))) ≤ 1
    rw [mul_div_assoc', div_le_one (by positivity)]
    linarith
  have hbound : ∀ (X : Finset (Finset ℕ)), X ⊆ U.powerset →
      ((X.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤
        (1 / N) * ∑ d ∈ I, ((X.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card := by
    intro X hX
    have hsh := shearer_density U X hX I T w hT_sub hw_nonneg hcov
    let f : ℕ → ℝ := fun d => ((X.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card
    have hf_nn : ∀ d ∈ I, 0 ≤ f d := fun d _ => by positivity
    have hrpow : ((X.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤
        (∏ d ∈ I, f d ^ w d) ^ ((3 : ℝ) / 4) :=
      Real.rpow_le_rpow (by positivity) hsh (by norm_num)
    have hprod_eq : (∏ d ∈ I, f d ^ w d) ^ ((3 : ℝ) / 4) = ∏ d ∈ I, f d ^ (1 / N) := by
      rw [← Real.finsetProd_rpow I (fun d => f d ^ w d) (fun d hd => Real.rpow_nonneg (hf_nn d hd) _)]
      apply prod_congr rfl
      intro d hd
      rw [← Real.rpow_mul (hf_nn d hd)]
      congr 1
      simp only [w]
      field_simp
    have hgm := Real.geom_mean_le_arith_mean_weighted I (fun _ => 1 / N) f
      (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul]; change N * (1 / N) = 1; field_simp)
      hf_nn
    rw [← mul_sum] at hgm
    exact hrpow.trans (hprod_eq ▸ hgm)
  have hA_b := hbound A hA
  have hB_b := hbound B hB
  have hpair : ∀ d ∈ I,
      ((A.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card +
      ((B.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card ≤ 1 := by
    intro d hd
    have hA' : A.image (fun R => R ∩ T d) ⊆ (T d).powerset := by
      intro S hS
      obtain ⟨R, _, rfl⟩ := mem_image.mp hS
      exact mem_powerset.mpr inter_subset_right
    have hB' : B.image (fun R => R ∩ T d) ⊆ (T d).powerset := by
      intro S hS
      obtain ⟨R, _, rfl⟩ := mem_image.mp hS
      exact mem_powerset.mpr inter_subset_right
    have hcr' : ∀ S1 ∈ A.image (fun R => R ∩ T d), ∀ S2 ∈ B.image (fun R => R ∩ T d), ¬ Disjoint S1 S2 := by
      intro S1 hS1 S2 hS2
      obtain ⟨R1, hR1, rfl⟩ := mem_image.mp hS1
      obtain ⟨R2, hR2, rfl⟩ := mem_image.mp hS2
      exact hcross d hd R1 hR1 R2 hR2
    have hc := cross_intersecting_card_sum hA' hB' hcr'
    have hcr_real : ((A.image (fun R => R ∩ T d)).card : ℝ) +
        ((B.image (fun R => R ∩ T d)).card : ℝ) ≤ (2 : ℝ) ^ (T d).card := by
      exact_mod_cast hc
    rw [← add_div, div_le_one (by positivity)]
    exact hcr_real
  calc ((A.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
       ((B.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4)
      ≤ (1 / N) * ∑ d ∈ I, ((A.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card +
        (1 / N) * ∑ d ∈ I, ((B.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card :=
          add_le_add hA_b hB_b
    _ = (1 / N) * ∑ d ∈ I,
          (((A.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card +
           ((B.image (fun R => R ∩ T d)).card : ℝ) / (2 : ℝ) ^ (T d).card) := by
          rw [← mul_add, ← sum_add_distrib]
    _ ≤ (1 / N) * ∑ _d ∈ I, (1 : ℝ) := by
          gcongr with d hd
          exact hpair d hd
    _ = 1 := by
          rw [sum_const, nsmul_eq_mul, mul_one]
          change (1 / N) * N = 1
          field_simp

/-! ### Part 3: Exact Discrete Counting and Sum-Free Dilates -/

private def inBand (m r : ℕ) : Prop :=
  3 * m ≤ r % (10 * m) ∧ r % (10 * m) < 6 * m

private instance decidableInBand (m r : ℕ) : Decidable (inBand m r) := by
  unfold inBand
  infer_instance

private def countPair (p q : ℕ) : ℕ :=
  ((range (10 * p * q)).filter (fun r => inBand p r ∧ inBand q r)).card

private lemma countPair_comm (p q : ℕ) : countPair p q = countPair q p := by
  unfold countPair
  have h1 : 10 * p * q = 10 * q * p := by ring
  rw [h1]
  congr 1
  ext r
  simp only [mem_filter, and_comm]

private def fiberCount (q a : ℕ) : ℕ :=
  ((range q).filter (fun i => inBand q (10 * i + a))).card

private lemma fiberCount_add_ten (q a : ℕ) (hq : 0 < q) :
    fiberCount q (a + 10) = fiberCount q a := by
  unfold fiberCount
  apply card_bij (fun i _ => (i + 1) % q)
  · intro i hi
    rw [mem_filter, mem_range] at hi ⊢
    refine ⟨Nat.mod_lt _ hq, ?_⟩
    have hmod : (10 * ((i + 1) % q) + a) % (10 * q) = (10 * i + (a + 10)) % (10 * q) := by
      have hdiv : i + 1 = q * ((i + 1) / q) + (i + 1) % q := (Nat.div_add_mod (i + 1) q).symm
      have h1 : 10 * i + (a + 10) = 10 * q * ((i + 1) / q) + (10 * ((i + 1) % q) + a) := by
        linarith
      rw [h1, Nat.mul_add_mod]
    unfold inBand at hi ⊢
    rw [hmod]
    exact hi.2
  · intro i1 hi1 i2 hi2 heq
    rw [mem_filter, mem_range] at hi1 hi2
    by_cases h1 : i1 + 1 < q <;> by_cases h2 : i2 + 1 < q
    · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at heq; omega
    · have : i2 + 1 = q := by omega
      rw [Nat.mod_eq_of_lt h1, this, Nat.mod_self] at heq; omega
    · have : i1 + 1 = q := by omega
      rw [this, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
    · omega
  · intro j hj
    rw [mem_filter, mem_range] at hj
    refine ⟨(j + q - 1) % q, ?_, ?_⟩
    · rw [mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ hq, ?_⟩
      have hstep : ((j + q - 1) % q + 1) % q = j := by
        by_cases hj0 : j = 0
        · subst hj0
          have hq1 : q - 1 < q := by omega
          rw [zero_add, Nat.mod_eq_of_lt hq1, Nat.sub_add_cancel hq, Nat.mod_self]
        · have hj1 : j + q - 1 = q + (j - 1) := by omega
          rw [hj1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j - 1 < q),
              Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hj.1]
      have hmod : (10 * ((j + q - 1) % q) + (a + 10)) % (10 * q) = (10 * j + a) % (10 * q) := by
        have h1 : 10 * ((j + q - 1) % q) + (a + 10) = 10 * ((j + q - 1) % q + 1) + a := by omega
        rw [h1]
        have h2 : 10 * ((j + q - 1) % q + 1) + a =
            10 * q * (((j + q - 1) % q + 1) / q) + (10 * (((j + q - 1) % q + 1) % q) + a) := by
          have hdiv := Nat.div_add_mod ((j + q - 1) % q + 1) q
          linarith
        rw [h2, Nat.mul_add_mod, hstep]
      unfold inBand at hj ⊢
      rw [hmod]
      exact hj.2
    · by_cases hj0 : j = 0
      · subst hj0
        have hq1 : q - 1 < q := by omega
        rw [zero_add, Nat.mod_eq_of_lt hq1, Nat.sub_add_cancel hq, Nat.mod_self]
      · have hj1 : j + q - 1 = q + (j - 1) := by omega
        rw [hj1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : j - 1 < q),
            Nat.sub_add_cancel (by omega : 1 ≤ j), Nat.mod_eq_of_lt hj.1]

private lemma sum_fiberCount_ten (q x : ℕ) (hq : 0 < q) :
    ∑ t ∈ range 10, fiberCount q (x + t) = 3 * q := by
  have h1 : ∑ t ∈ range 10, fiberCount q (x + t) =
      (((range 10 ×ˢ range q).filter (fun p => inBand q (10 * p.2 + (x + p.1))))).card := by
    rw [card_filter, sum_product]
    apply sum_congr rfl
    intro t _
    unfold fiberCount
    rw [card_filter]
  rw [h1]
  have hbij : ((range 10 ×ˢ range q).filter (fun p => inBand q (10 * p.2 + (x + p.1)))).card =
      ((range (10 * q)).filter (fun r => 3 * q ≤ r ∧ r < 6 * q)).card := by
    apply card_bij (fun p _ => (10 * p.2 + (x + p.1)) % (10 * q))
    · intro p hp
      rw [mem_filter] at hp ⊢
      exact ⟨mem_range.mpr (Nat.mod_lt _ (by omega)), hp.2⟩
    · intro p1 hp1 p2 hp2 heq
      rw [mem_filter, mem_product, mem_range, mem_range] at hp1 hp2
      have h10p1 : 10 * p1.2 + p1.1 < 10 * q := by omega
      have h10p2 : 10 * p2.2 + p2.1 < 10 * q := by omega
      have hcongr : (x + (10 * p1.2 + p1.1)) % (10 * q) = (x + (10 * p2.2 + p2.1)) % (10 * q) := by
        have ha : x + (10 * p1.2 + p1.1) = 10 * p1.2 + (x + p1.1) := by omega
        have hb : x + (10 * p2.2 + p2.1) = 10 * p2.2 + (x + p2.1) := by omega
        rw [ha, hb, heq]
      have hmod_eq : (10 * p1.2 + p1.1) = (10 * p2.2 + p2.1) := by
        have hz : ((x + (10 * p1.2 + p1.1) : ℕ) : ZMod (10 * q)) =
            ((x + (10 * p2.2 + p2.1) : ℕ) : ZMod (10 * q)) :=
          (ZMod.natCast_eq_natCast_iff' _ _ _).mpr hcongr
        rw [Nat.cast_add x, Nat.cast_add x] at hz
        have hz2 := add_left_cancel hz
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt h10p1, Nat.mod_eq_of_lt h10p2] at hz2
        exact hz2
      ext <;> omega
    · intro r hr
      rw [mem_filter, mem_range] at hr
      let y := (r + 10 * q - x % (10 * q)) % (10 * q)
      have hy : y < 10 * q := Nat.mod_lt _ (by omega)
      have hmod_r : (10 * (y / 10) + (x + y % 10)) % (10 * q) = r := by
        have hy_eq : 10 * (y / 10) + y % 10 = y := Nat.div_add_mod y 10
        have h1 : 10 * (y / 10) + (x + y % 10) = x + y := by omega
        rw [h1]
        have hxm : x % (10 * q) < 10 * q := Nat.mod_lt _ (by omega)
        have h2 : (x + y) % (10 * q) = (x % (10 * q) + (r + 10 * q - x % (10 * q))) % (10 * q) := by
          simp only [y]
          rw [Nat.add_mod_mod, Nat.mod_add_mod]
        rw [h2]
        have h4 : x % (10 * q) + (r + 10 * q - x % (10 * q)) = r + 10 * q := by omega
        rw [h4, Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]
      refine ⟨(y % 10, y / 10), ?_, hmod_r⟩
      rw [mem_filter, mem_product, mem_range, mem_range]
      refine ⟨⟨Nat.mod_lt _ (by omega), by omega⟩, ?_⟩
      unfold inBand
      rw [hmod_r]
      exact hr.2
  rw [hbij]
  have hico : (range (10 * q)).filter (fun r => 3 * q ≤ r ∧ r < 6 * q) = Ico (3 * q) (6 * q) := by
    ext r
    simp only [mem_filter, mem_range, mem_Ico]
    omega
  rw [hico, Nat.card_Ico]
  omega

private lemma countPair_eq_sum_fiberCount (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    countPair p q = ∑ a ∈ Ico (3 * p) (6 * p), fiberCount q a := by
  -- Biject r with inBand p r and inBand q r to (a, i) with a in Ico and i in range q
  have h1 : ∑ a ∈ Ico (3 * p) (6 * p), fiberCount q a =
      ((Ico (3 * p) (6 * p) ×ˢ range q).filter (fun z => inBand q (10 * z.2 + z.1))).card := by
    rw [card_filter, sum_product]
    apply sum_congr rfl
    intro a _
    unfold fiberCount
    rw [card_filter]
  rw [h1]
  unfold countPair
  have hcop_unit : IsUnit (p : ZMod q) := (ZMod.isUnit_iff_coprime p q).mpr hcop
  apply card_bij (fun r _ => (r % (10 * p), (p * (r / (10 * p))) % q))
  · intro r hr
    rw [mem_filter, mem_range] at hr
    rw [mem_filter, mem_product, mem_Ico, mem_range]
    refine ⟨⟨hr.2.1, Nat.mod_lt _ hq⟩, ?_⟩
    have hmod : (10 * ((p * (r / (10 * p))) % q) + r % (10 * p)) % (10 * q) = r % (10 * q) := by
      have hdiv : r = 10 * p * (r / (10 * p)) + r % (10 * p) := (Nat.div_add_mod r (10 * p)).symm
      have hdiv2 : p * (r / (10 * p)) = q * ((p * (r / (10 * p))) / q) + (p * (r / (10 * p))) % q :=
        (Nat.div_add_mod _ q).symm
      have h3 : r = 10 * q * ((p * (r / (10 * p))) / q) +
          (10 * ((p * (r / (10 * p))) % q) + r % (10 * p)) := by linarith
      conv_rhs => rw [h3]
      rw [Nat.mul_add_mod]
    unfold inBand at hr ⊢
    rw [hmod]
    exact hr.2.2
  · intro r1 hr1 r2 hr2 heq
    rw [mem_filter, mem_range] at hr1 hr2
    have hmod_eq : r1 % (10 * p) = r2 % (10 * p) := congrArg Prod.fst heq
    have hquot_mod : (p * (r1 / (10 * p))) % q = (p * (r2 / (10 * p))) % q := congrArg Prod.snd heq
    have hq1 : r1 / (10 * p) < q := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hr1.1]
    have hq2 : r2 / (10 * p) < q := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]; linarith [hr2.1]
    have hz : ((p * (r1 / (10 * p)) : ℕ) : ZMod q) = ((p * (r2 / (10 * p)) : ℕ) : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff']
      exact hquot_mod
    push_cast at hz
    have hz2 : ((r1 / (10 * p) : ℕ) : ZMod q) = ((r2 / (10 * p) : ℕ) : ZMod q) :=
      hcop_unit.mul_left_cancel hz
    rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hq1, Nat.mod_eq_of_lt hq2] at hz2
    have hd1 := Nat.div_add_mod r1 (10 * p)
    have hd2 := Nat.div_add_mod r2 (10 * p)
    rw [← hd1, ← hd2, hmod_eq, hz2]
  · intro z hz
    rw [mem_filter, mem_product, mem_Ico, mem_range] at hz
    -- Find k in range q whose product with p mod q equals z.2
    have : NeZero q := ⟨by omega⟩
    let k : ℕ := (((hcop_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) * (z.2 : ZMod q)).val
    have hk_lt : k < q := ZMod.val_lt _
    have hpk : (p * k) % q = z.2 := by
      have hz_eq : ((p * k : ℕ) : ZMod q) = (z.2 : ZMod q) := by
        push_cast
        simp only [k, ZMod.natCast_zmod_val]
        rw [← mul_assoc]
        have : (p : ZMod q) * ((hcop_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1 := by
          change (hcop_unit.unit : ZMod q) * ((hcop_unit.unit⁻¹ : (ZMod q)ˣ) : ZMod q) = 1
          exact_mod_cast Units.mul_inv hcop_unit.unit
        rw [this, one_mul]
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hz.1.2] at hz_eq
      exact hz_eq
    refine ⟨10 * p * k + z.1, ?_, ?_⟩
    · rw [mem_filter, mem_range]
      have ha_lt : z.1 < 10 * p := by omega
      have hlt : 10 * p * k + z.1 < 10 * p * q := by
        have : k + 1 ≤ q := hk_lt
        nlinarith
      refine ⟨hlt, ?_, ?_⟩
      · unfold inBand
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
        exact hz.1.1
      · have hmod : (10 * p * k + z.1) % (10 * q) = (10 * z.2 + z.1) % (10 * q) := by
          have hdiv2 : p * k = q * ((p * k) / q) + (p * k) % q := (Nat.div_add_mod _ q).symm
          have h3 : 10 * p * k + z.1 = 10 * q * ((p * k) / q) + (10 * z.2 + z.1) := by linarith
          rw [h3, Nat.mul_add_mod]
        unfold inBand at hz ⊢
        rw [hmod]
        exact hz.2
    · have ha_lt : z.1 < 10 * p := by omega
      ext
      · dsimp only
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ha_lt]
      · dsimp only
        have hq_eq : (10 * p * k + z.1) / (10 * p) = k := by
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt ha_lt, add_zero]
        rw [hq_eq, hpk]

private lemma countPair_ge_blocks (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q) :
    ((3 * p) / 10) * (3 * q) ≤ countPair p q := by
  rw [countPair_eq_sum_fiberCount p q hp hq hcop]
  let m := (3 * p) / 10
  have hsub : Ico (3 * p) (3 * p + 10 * m) ⊆ Ico (3 * p) (6 * p) := by
    intro a ha
    rw [mem_Ico] at ha ⊢
    omega
  have hle : ∑ a ∈ Ico (3 * p) (3 * p + 10 * m), fiberCount q a ≤
      ∑ a ∈ Ico (3 * p) (6 * p), fiberCount q a :=
    sum_le_sum_of_subset hsub
  have hsum_m : ∀ k : ℕ, ∑ a ∈ Ico (3 * p) (3 * p + 10 * k), fiberCount q a = k * (3 * q) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsplit : Ico (3 * p) (3 * p + 10 * (k + 1)) =
          Ico (3 * p) (3 * p + 10 * k) ∪ Ico (3 * p + 10 * k) (3 * p + 10 * k + 10) := by
        ext a
        simp only [mem_Ico, mem_union]
        omega
      have hdis : Disjoint (Ico (3 * p) (3 * p + 10 * k))
          (Ico (3 * p + 10 * k) (3 * p + 10 * k + 10)) := by
        rw [disjoint_left]
        intro a h1 h2
        rw [mem_Ico] at h1 h2
        omega
      rw [hsplit, sum_union hdis, ih]
      have hshift : ∑ a ∈ Ico (3 * p + 10 * k) (3 * p + 10 * k + 10), fiberCount q a =
          ∑ t ∈ range 10, fiberCount q (3 * p + 10 * k + t) := by
        apply sum_bij (fun a _ => a - (3 * p + 10 * k))
        · intro a ha; rw [mem_Ico] at ha; rw [mem_range]; omega
        · intro a1 ha1 a2 ha2 h; rw [mem_Ico] at ha1 ha2; omega
        · intro t ht; rw [mem_range] at ht
          exact ⟨3 * p + 10 * k + t, mem_Ico.mpr (by omega), by omega⟩
        · intro a ha; rw [mem_Ico] at ha; congr 1; omega
      rw [hshift, sum_fiberCount_ten q (3 * p + 10 * k) hq]
      ring
  rw [hsum_m m] at hle
  exact hle

private lemma small_fiber_check :
    ∀ p ∈ ({3, 5, 6, 9, 13} : Finset ℕ), ∀ q ∈ range p,
      0 < q → Nat.Coprime p q →
      3 * p * q ≤ 4 * ∑ a ∈ Ico (3 * p) (6 * p), fiberCount q a := by
  decide

private lemma four_mul_countPair_ge (p q : ℕ) (hp : 0 < p) (hq : 0 < q) (hcop : Nat.Coprime p q)
    (h11 : ¬ (p = 1 ∧ q = 1)) (h12 : ¬ (p = 1 ∧ q = 2)) (h21 : ¬ (p = 2 ∧ q = 1)) :
    3 * p * q ≤ 4 * countPair p q := by
  have hmain : ∀ p q : ℕ, 0 < p → 0 < q → q ≤ p → Nat.Coprime p q →
      ¬ (p = 1 ∧ q = 1) → ¬ (p = 2 ∧ q = 1) → 3 * p * q ≤ 4 * countPair p q := by
    intro p q hp hq hqp hcop h11' h21'
    have hq_lt : q < p := by
      by_contra hge
      have heq : p = q := by omega
      subst heq
      have hp1 : p = 1 := by simpa using hcop
      exact h11' ⟨hp1, hp1⟩
    by_cases hsmall : p ∈ ({3, 5, 6, 9, 13} : Finset ℕ)
    · rw [countPair_eq_sum_fiberCount p q hp hq hcop]
      exact small_fiber_check p hsmall q (mem_range.mpr hq_lt) hq hcop
    · have hblk := countPair_ge_blocks p q hp hq hcop
      simp only [mem_insert, mem_singleton, not_or] at hsmall
      have hp3 : 3 ≤ p := by
        by_contra hlt
        have hp2 : p = 2 := by omega
        have hq1 : q = 1 := by omega
        exact h21' ⟨hp2, hq1⟩
      have h4div : p ≤ 4 * ((3 * p) / 10) := by
        have hcases : p = 4 ∨ p = 7 ∨ p = 8 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨
            p = 14 ∨ p = 15 ∨ p = 16 ∨ p = 17 ∨ 18 ≤ p := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hp18
        all_goals omega
      nlinarith
  by_cases hqp : q ≤ p
  · exact hmain p q hp hq hqp hcop h11 h21
  · rw [countPair_comm, mul_right_comm 3 p q]
    exact hmain q p hq hp (by omega) hcop.symm (by tauto) (by tauto)

/-! ### Part 4: Elementary Real Inequality for the 7 Variables -/

private lemma rpow_four_thirds_convex :
    ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun s : ℝ => s ^ ((4 : ℝ) / 3)) :=
  convexOn_rpow (by norm_num)

private lemma lemma1_poly {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu4 : u ^ 4 ≤ 1 / 2) (hsum : u ^ 3 + v ^ 3 ≤ 1) :
    4 * u ^ 4 + 3 * v ^ 4 ≤ 3 := by
  let s : ℝ := u ^ 3
  have hs0 : 0 ≤ s := by positivity
  have hs_le : s ≤ 3 / 5 := by
    by_contra hgt
    push Not at hgt
    have h1 : (3 / 5 : ℝ) ^ 4 < u ^ 12 := by
      have hlt : (3 / 5 : ℝ) < u ^ 3 := hgt
      have hpow : (3 / 5 : ℝ) ^ 4 < (u ^ 3) ^ 4 :=
        pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
      linarith [show (u ^ 3) ^ 4 = u ^ 12 by ring]
    have h2 : u ^ 12 ≤ (1 / 2 : ℝ) ^ 3 := by
      have : (u ^ 4) ^ 3 ≤ (1 / 2 : ℝ) ^ 3 :=
        pow_le_pow_left₀ (by positivity) hu4 3
      linarith [show (u ^ 4) ^ 3 = u ^ 12 by ring]
    linarith [show (1 / 2 : ℝ) ^ 3 ≤ (3 / 5 : ℝ) ^ 4 by norm_num]
  have hu4_eq : u ^ 4 = s ^ ((4 : ℝ) / 3) := by
    have : s ^ ((4 : ℝ) / 3) = (u ^ (3 : ℕ)) ^ ((4 : ℝ) / 3) := rfl
    rw [this, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu]
    norm_num
  have hv4_le : v ^ 4 ≤ (1 - s) ^ ((4 : ℝ) / 3) := by
    have hv3 : v ^ 3 ≤ 1 - s := by linarith
    have hv4_eq : v ^ 4 = (v ^ 3) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hv]
      norm_num
    rw [hv4_eq]
    exact Real.rpow_le_rpow (by positivity) hv3 (by norm_num)
  -- Use convexity of the 4/3 power on [0, 3/5]
  have hs_comb : s = (1 - 5 / 3 * s) * 0 + (5 / 3 * s) * (3 / 5) := by ring
  have h1s_comb : 1 - s = (1 - 5 / 3 * s) * 1 + (5 / 3 * s) * (2 / 5) := by ring
  have hwa : 0 ≤ 1 - 5 / 3 * s := by linarith
  have hwb : 0 ≤ 5 / 3 * s := by linarith
  have hws : (1 - 5 / 3 * s) + (5 / 3 * s) = 1 := by ring
  have hc1 := rpow_four_thirds_convex.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 3 / 5)) hwa hwb hws
  have hc2 := rpow_four_thirds_convex.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 2 / 5)) hwa hwb hws
  simp only [smul_eq_mul] at hc1 hc2
  rw [← hs_comb] at hc1
  rw [← h1s_comb] at hc2
  have h35 : (3 / 5 : ℝ) ^ ((4 : ℝ) / 3) ≤ 51 / 100 := by
    have hpow : ((3 / 5 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (51 / 100 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have h25 : (2 / 5 : ℝ) ^ ((4 : ℝ) / 3) ≤ 3 / 10 := by
    have hpow : ((2 / 5 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (3 / 10 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have h0 : (0 : ℝ) ^ ((4 : ℝ) / 3) = 0 := by norm_num
  have h1 : (1 : ℝ) ^ ((4 : ℝ) / 3) = 1 := by norm_num
  rw [h0] at hc1
  rw [h1] at hc2
  nlinarith

private lemma lemma2_poly {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu4 : 1 / 2 ≤ u ^ 4) (hsum : u ^ 3 + v ^ 3 ≤ 1) :
    2 * u ^ 4 + 3 * v ^ 4 ≤ 2 := by
  let s : ℝ := u ^ 3
  have hs1 : s ≤ 1 := by
    have : 0 ≤ v ^ 3 := by positivity
    linarith
  have hs_ge : 5 / 9 ≤ s := by
    by_contra hlt
    push Not at hlt
    have h1 : u ^ 12 < (5 / 9 : ℝ) ^ 4 := by
      have hpow : (u ^ 3) ^ 4 < (5 / 9 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
      linarith [show (u ^ 3) ^ 4 = u ^ 12 by ring]
    have h2 : (1 / 2 : ℝ) ^ 3 ≤ u ^ 12 := by
      have : (1 / 2 : ℝ) ^ 3 ≤ (u ^ 4) ^ 3 :=
        pow_le_pow_left₀ (by norm_num) hu4 3
      linarith [show (u ^ 4) ^ 3 = u ^ 12 by ring]
    linarith [show (5 / 9 : ℝ) ^ 4 ≤ (1 / 2 : ℝ) ^ 3 by norm_num]
  have hu4_eq : u ^ 4 = s ^ ((4 : ℝ) / 3) := by
    have : s ^ ((4 : ℝ) / 3) = (u ^ (3 : ℕ)) ^ ((4 : ℝ) / 3) := rfl
    rw [this, ← Real.rpow_natCast u 3, ← Real.rpow_mul hu]
    norm_num
  have hv4_le : v ^ 4 ≤ (1 - s) ^ ((4 : ℝ) / 3) := by
    have hv3 : v ^ 3 ≤ 1 - s := by linarith
    have hv4_eq : v ^ 4 = (v ^ 3) ^ ((4 : ℝ) / 3) := by
      rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hv]
      norm_num
    rw [hv4_eq]
    exact Real.rpow_le_rpow (by positivity) hv3 (by norm_num)
  let t : ℝ := (1 - s) * (9 / 4)
  have ht0 : 0 ≤ t := by simp only [t]; linarith
  have ht1 : 0 ≤ 1 - t := by simp only [t]; linarith
  have hws : (1 - t) + t = 1 := by ring
  have hs_comb : s = (1 - t) * 1 + t * (5 / 9) := by simp only [t]; ring
  have h1s_comb : 1 - s = (1 - t) * 0 + t * (4 / 9) := by simp only [t]; ring
  have hc1 := rpow_four_thirds_convex.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 5 / 9)) ht1 ht0 hws
  have hc2 := rpow_four_thirds_convex.2 (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 0))
    (Set.mem_Ici.mpr (by norm_num : (0 : ℝ) ≤ 4 / 9)) ht1 ht0 hws
  simp only [smul_eq_mul] at hc1 hc2
  rw [← hs_comb] at hc1
  rw [← h1s_comb] at hc2
  have h59 : (5 / 9 : ℝ) ^ ((4 : ℝ) / 3) ≤ 46 / 100 := by
    have hpow : ((5 / 9 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (46 / 100 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have h49 : (4 / 9 : ℝ) ^ ((4 : ℝ) / 3) ≤ 34 / 100 := by
    have hpow : ((4 / 9 : ℝ) ^ ((4 : ℝ) / 3)) ^ (3 : ℕ) ≤ (34 / 100 : ℝ) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have h0 : (0 : ℝ) ^ ((4 : ℝ) / 3) = 0 := by norm_num
  have h1 : (1 : ℝ) ^ ((4 : ℝ) / 3) = 1 := by norm_num
  rw [h1] at hc1
  rw [h0] at hc2
  nlinarith

private lemma lemma3_poly {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu4 : u ^ 4 ≤ 1 / 2) (hv4 : v ^ 4 ≤ 1 / 2) (hsum : u ^ 3 + v ^ 3 ≤ 1) :
    u ^ 4 + v ^ 4 ≤ 5 / 6 := by
  by_cases h1 : u ≤ 5 / 6 ∧ v ≤ 5 / 6
  · have hu' : u ^ 4 ≤ (5 / 6) * u ^ 3 := by
      have : 0 ≤ u ^ 3 := by positivity
      nlinarith
    have hv' : v ^ 4 ≤ (5 / 6) * v ^ 3 := by
      have : 0 ≤ v ^ 3 := by positivity
      nlinarith
    linarith
  · by_cases hu_big : 5 / 6 ≤ u
    · have hu3 : (5 / 6 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu_big 3
      have hv3 : v ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := by linarith [show 1 - (5 / 6 : ℝ) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 by norm_num]
      have hv_le : v ≤ 3 / 4 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hv3
      have hv4' : v ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hv hv_le 4
      linarith [show (3 / 4 : ℝ) ^ 4 ≤ 1 / 3 by norm_num]
    · have hv_big : 5 / 6 ≤ v := by
        by_contra hlt
        exact h1 ⟨by linarith, by linarith⟩
      have hv3 : (5 / 6 : ℝ) ^ 3 ≤ v ^ 3 := pow_le_pow_left₀ (by norm_num) hv_big 3
      have hu3 : u ^ 3 ≤ (3 / 4 : ℝ) ^ 3 := by linarith [show 1 - (5 / 6 : ℝ) ^ 3 ≤ (3 / 4 : ℝ) ^ 3 by norm_num]
      have hu_le : u ≤ 3 / 4 := le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hu3
      have hu4' : u ^ 4 ≤ (3 / 4 : ℝ) ^ 4 := pow_le_pow_left₀ hu hu_le 4
      linarith [show (3 / 4 : ℝ) ^ 4 ≤ 1 / 3 by norm_num]

private lemma rpow_to_fourth {a : ℝ} (ha : 0 ≤ a) :
    ∃ u : ℝ, 0 ≤ u ∧ u ^ 4 = a ∧ u ^ 3 = a ^ ((3 : ℝ) / 4) := by
  refine ⟨a ^ ((1 : ℝ) / 4), Real.rpow_nonneg ha _, ?_, ?_⟩
  · rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul ha]; norm_num
  · rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul ha]; norm_num

private lemma claimA_ineq {a b x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hax : a ≤ x) (hbx : b ≤ 1 - x) (hpow : a ^ ((3 : ℝ) / 4) + b ^ ((3 : ℝ) / 4) ≤ 1) :
    a + b ≤ 1 - (1 / 3) * min x (1 - x) := by
  obtain ⟨u, hu, hu4, hu3⟩ := rpow_to_fourth ha
  obtain ⟨v, hv, hv4, hv3⟩ := rpow_to_fourth hb
  have hsum : u ^ 3 + v ^ 3 ≤ 1 := by linarith
  by_cases ha_half : 1 / 2 ≤ a
  · have h2 := lemma2_poly hu hv (by linarith) hsum
    have hmin : min x (1 - x) ≤ 1 - x := min_le_right x (1 - x)
    linarith
  · by_cases hb_half : 1 / 2 ≤ b
    · have h2 := lemma2_poly hv hu (by linarith) (by linarith)
      have hmin : min x (1 - x) ≤ x := min_le_left x (1 - x)
      linarith
    · have h3 := lemma3_poly hu hv (by linarith) (by linarith) hsum
      have hmin : min x (1 - x) ≤ 1 / 2 := by
        rcases le_total x (1 / 2) with hx | hx
        · exact (min_le_left x (1 - x)).trans hx
        · exact (min_le_right x (1 - x)).trans (by linarith)
      linarith

private lemma seven_var_ineq {x3 x6 x7 x11 x12 x13 x14 : ℝ}
    (hx3 : 0 ≤ x3) (hx6 : 0 ≤ x6) (hx7 : 0 ≤ x7)
    (hx11 : 0 ≤ x11) (hx12 : 0 ≤ x12) (hx13 : 0 ≤ x13) (hx14 : 0 ≤ x14)
    (h3_11 : x3 ≤ x11) (h12_13 : x12 ≤ x13)
    (h11_14 : x11 + x14 ≤ 1) (h13_7 : x13 + x7 ≤ 1) (h11_13 : x11 + x13 ≤ 1)
    (hp_3_14 : x3 ^ ((3 : ℝ) / 4) + x14 ^ ((3 : ℝ) / 4) ≤ 1)
    (hp_12_7 : x12 ^ ((3 : ℝ) / 4) + x7 ^ ((3 : ℝ) / 4) ≤ 1)
    (hp_11_6 : x11 ^ ((3 : ℝ) / 4) + x6 ^ ((3 : ℝ) / 4) ≤ 1)
    (hp_13_6 : x13 ^ ((3 : ℝ) / 4) + x6 ^ ((3 : ℝ) / 4) ≤ 1) :
    x3 + x6 + x7 + x11 + x12 + x13 + x14 ≤ 3 := by
  have hsym : ∀ {a b c d e x y : ℝ},
      0 ≤ a → 0 ≤ b → 0 ≤ c → 0 ≤ d → 0 ≤ e → 0 ≤ x → 0 ≤ y →
      y ≤ x → a ≤ x → b ≤ y → x + e ≤ 1 → y + d ≤ 1 → x + y ≤ 1 →
      a ^ ((3 : ℝ) / 4) + e ^ ((3 : ℝ) / 4) ≤ 1 →
      b ^ ((3 : ℝ) / 4) + d ^ ((3 : ℝ) / 4) ≤ 1 →
      x ^ ((3 : ℝ) / 4) + c ^ ((3 : ℝ) / 4) ≤ 1 →
      a + c + d + x + b + y + e ≤ 3 := by
    intro a b c d e x y ha hb hc hd he hx hy hyx hax hby hxe hyd hxy hae hbd hxc
    have h1 := claimA_ineq ha he hax (by linarith) hae
    have h2 := claimA_ineq hb hd hby (by linarith) hbd
    have hy_half : y ≤ 1 / 2 := by linarith
    have hmin_y : min y (1 - y) = y := min_eq_left (by linarith)
    rw [hmin_y] at h2
    obtain ⟨u, hu, hu4, hu3⟩ := rpow_to_fourth hx
    obtain ⟨w, hw, hw4, hw3⟩ := rpow_to_fourth hc
    have hsum_uw : u ^ 3 + w ^ 3 ≤ 1 := by linarith
    by_cases hx_half : x ≤ 1 / 2
    · have hl1 := lemma1_poly hu hw (by linarith) hsum_uw
      have hmin_x : min x (1 - x) = x := min_eq_left (by linarith)
      rw [hmin_x] at h1
      linarith
    · have hl2 := lemma2_poly hu hw (by linarith) hsum_uw
      have hmin_x : min x (1 - x) = 1 - x := min_eq_right (by linarith)
      rw [hmin_x] at h1
      linarith
  rcases le_total x13 x11 with hle | hle
  · exact hsym hx3 hx12 hx6 hx7 hx14 hx11 hx13 hle h3_11 h12_13 h11_14 h13_7 h11_13
      hp_3_14 hp_12_7 hp_11_6
  · have := hsym hx12 hx3 hx6 hx14 hx7 hx13 hx11 hle h12_13 h3_11 h13_7 h11_14
      (by linarith) hp_12_7 hp_3_14 hp_13_6
    linarith

/-! ### Part 5: Sum-Free Dilate Family and Main Proof Assembly -/

private lemma band_sum_free (T d : ℕ) (S : Finset ℕ)
    (hS : ∀ x ∈ S, inBand T (d * x)) : ¬ HasSum S := by
  rintro ⟨x, hx, y, hy, z, hz, heq⟩
  have h1 := hS x hx
  have h2 := hS y hy
  have h3 := hS z hz
  unfold inBand at h1 h2 h3
  have hdz : (d * z) % (10 * T) = ((d * x) % (10 * T) + (d * y) % (10 * T)) % (10 * T) := by
    rw [← heq, mul_add, Nat.add_mod]
  rw [hdz] at h3
  by_cases hlt : (d * x) % (10 * T) + (d * y) % (10 * T) < 10 * T
  · rw [Nat.mod_eq_of_lt hlt] at h3
    omega
  · have hlt2 : (d * x) % (10 * T) + (d * y) % (10 * T) - 10 * T < 10 * T := by omega
    have hsub : ((d * x) % (10 * T) + (d * y) % (10 * T)) % (10 * T) =
        (d * x) % (10 * T) + (d * y) % (10 * T) - 10 * T := by
      have hge : 10 * T ≤ (d * x) % (10 * T) + (d * y) % (10 * T) := by omega
      have hadd : (d * x) % (10 * T) + (d * y) % (10 * T) =
          10 * T + ((d * x) % (10 * T) + (d * y) % (10 * T) - 10 * T) := by omega
      conv_lhs => rw [hadd]
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt hlt2]
    rw [hsub] at h3
    omega

private lemma mul_inBand_iff (m k r : ℕ) (hk : 0 < k) :
    inBand (k * m) (k * r) ↔ inBand m r := by
  unfold inBand
  have h1 : 10 * (k * m) = k * (10 * m) := by ring
  rw [h1, Nat.mul_mod_mul_left]
  have h3 : 3 * (k * m) = k * (3 * m) := by ring
  have h6 : 6 * (k * m) = k * (6 * m) := by ring
  rw [h3, h6]
  constructor
  · rintro ⟨hl, hr⟩
    exact ⟨Nat.le_of_mul_le_mul_left hl hk, Nat.lt_of_mul_lt_mul_left hr⟩
  · rintro ⟨hl, hr⟩
    exact ⟨Nat.mul_le_mul_left k hl, Nat.mul_lt_mul_of_pos_left hr hk⟩

private lemma dilate_filter_card (T c : ℕ) (hT : 0 < T) (hc : 0 < c) (hdvd : c ∣ T) :
    ((range (10 * T)).filter (fun d => inBand T (d * c))).card = 3 * T := by
  obtain ⟨m, rfl⟩ := hdvd
  have hm : 0 < m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    simp at hT
  have hbij : ((range (10 * (c * m))).filter (fun d => inBand (c * m) (d * c))).card =
      ((range c ×ˢ Ico (3 * m) (6 * m))).card := by
    apply card_bij (fun d _ => (d / (10 * m), d % (10 * m)))
    · intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_product, mem_range, mem_Ico]
      have hdiv : d / (10 * m) < c := by
        rw [Nat.div_lt_iff_lt_mul (by omega)]
        linarith [hd.1]
      have hband : inBand m d := by
        have h1 : d * c = c * d := mul_comm d c
        rw [h1, mul_inBand_iff m c d hc] at hd
        exact hd.2
      exact ⟨hdiv, hband⟩
    · intro d1 _ d2 _ heq
      have h1 : d1 / (10 * m) = d2 / (10 * m) := congrArg Prod.fst heq
      have h2 : d1 % (10 * m) = d2 % (10 * m) := congrArg Prod.snd heq
      have hd1 := Nat.div_add_mod d1 (10 * m)
      have hd2 := Nat.div_add_mod d2 (10 * m)
      rw [← hd1, ← hd2, h1, h2]
    · intro p hp
      rw [mem_product, mem_range, mem_Ico] at hp
      refine ⟨10 * m * p.1 + p.2, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        have hlt : 10 * m * p.1 + p.2 < 10 * (c * m) := by
          have : p.1 + 1 ≤ c := hp.1
          nlinarith
        refine ⟨hlt, ?_⟩
        rw [mul_comm (10 * m * p.1 + p.2) c, mul_inBand_iff m c _ hc]
        unfold inBand
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : p.2 < 10 * m)]
        exact hp.2
      · have hlt2 : p.2 < 10 * m := by omega
        ext
        · dsimp only
          rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hlt2, add_zero]
        · dsimp only
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]
  rw [hbij, card_product, card_range, Nat.card_Ico]
  have hsub : 6 * m - 3 * m = 3 * m := by omega
  rw [hsub]
  ring

private lemma dilate_pair_card (n c u : ℕ)
    (hc_pos : 0 < c) (hc_le : c ≤ n) (hu_pos : 0 < u) (hu_le : u ≤ n) :
    let T := (Nat.factorial n) ^ 2
    let g := Nat.gcd c u
    let q := c / g
    let p := u / g
    let s := T / (p * q * g)
    ((range (10 * T)).filter (fun d => inBand T (d * c) ∧ inBand T (d * u))).card =
      g * s * countPair p q := by
  intro T g q p s
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hc_pos
  have hcq : q * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c u)
  have hup : p * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right c u)
  have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hc_pos (Nat.gcd_dvd_left c u)) hg_pos
  have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right c u)) hg_pos
  have hc_dvd : c ∣ Nat.factorial n := Nat.dvd_factorial hc_pos hc_le
  have hu_dvd : u ∣ Nat.factorial n := Nat.dvd_factorial hu_pos hu_le
  have hcu_dvd : c * u ∣ T := by
    simpa [T, sq] using mul_dvd_mul hc_dvd hu_dvd
  have hpqg_dvd : p * q * g ∣ T := by
    have h1 : p * q * g ∣ c * u := by
      refine ⟨g, ?_⟩
      calc c * u = (q * g) * (p * g) := by rw [hcq, hup]
        _ = p * q * g * g := by ring
    exact h1.trans hcu_dvd
  have hT_eq : T = p * q * g * s := (Nat.mul_div_cancel' hpqg_dvd).symm
  have hT_pos : 0 < T := pow_pos (Nat.factorial_pos n) 2
  have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hT_pos hpqg_dvd) (by positivity)
  -- Helper relating band membership after scaling by s
  have hband_div : ∀ (m r t : ℕ), 0 < m → t < s →
      (inBand (m * s) (s * r + t) ↔ inBand m r) := by
    intro m r t hm ht
    have hmod : (s * r + t) % (10 * (m * s)) = s * (r % (10 * m)) + t := by
      have hdiv : r = 10 * m * (r / (10 * m)) + r % (10 * m) := (Nat.div_add_mod r (10 * m)).symm
      have h1 : s * r + t = 10 * (m * s) * (r / (10 * m)) + (s * (r % (10 * m)) + t) := by
        calc s * r + t = s * (10 * m * (r / (10 * m)) + r % (10 * m)) + t := by rw [← hdiv]
          _ = 10 * (m * s) * (r / (10 * m)) + (s * (r % (10 * m)) + t) := by ring
      have hlt : s * (r % (10 * m)) + t < 10 * (m * s) := by
        have hrm : r % (10 * m) + 1 ≤ 10 * m := Nat.mod_lt r (by omega)
        nlinarith
      rw [h1, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    unfold inBand
    rw [hmod]
    constructor
    · rintro ⟨hl, hr⟩
      constructor
      · by_contra hlt
        have : r % (10 * m) + 1 ≤ 3 * m := by omega
        nlinarith
      · by_contra hge
        have : 6 * m ≤ r % (10 * m) := by omega
        nlinarith
    · rintro ⟨hl, hr⟩
      have hr' : r % (10 * m) + 1 ≤ 6 * m := by omega
      constructor <;> nlinarith
  -- Biject d to (k, t, r) in the product of three ranges
  have hbij : ((range (10 * T)).filter (fun d => inBand T (d * c) ∧ inBand T (d * u))).card =
      ((range g ×ˢ range s) ×ˢ
        ((range (10 * p * q)).filter (fun r => inBand p r ∧ inBand q r))).card := by
    let M := 10 * p * q * s
    have hM_pos : 0 < M := by positivity
    have h10T : 10 * T = g * M := by rw [hT_eq]; simp only [M]; ring
    apply card_bij (fun d _ => ((d / M, (d % M) % s), (d % M) / s))
    · intro d hd
      rw [mem_filter, mem_range] at hd
      rw [mem_product, mem_product, mem_range, mem_range, mem_filter, mem_range]
      have hk : d / M < g := by
        rw [Nat.div_lt_iff_lt_mul hM_pos]
        rw [h10T] at hd
        exact hd.1
      have hw_lt : d % M < M := Nat.mod_lt d hM_pos
      have ht : (d % M) % s < s := Nat.mod_lt _ hs_pos
      have hr_lt : (d % M) / s < 10 * p * q := by
        rw [Nat.div_lt_iff_lt_mul hs_pos]
        simpa [M] using hw_lt
      -- Relate band membership of d times c to band membership of (d % M) / s
      have hwc : inBand T (d * c) ↔ inBand p ((d % M) / s) := by
        have hd_split : d = M * (d / M) + d % M := (Nat.div_add_mod d M).symm
        have hdc : d * c = 10 * T * (q * (d / M)) + (q * g) * (d % M) := by
          calc d * c = (M * (d / M) + d % M) * (q * g) := by rw [← hd_split, hcq]
            _ = (g * M) * (q * (d / M)) + (q * g) * (d % M) := by ring
            _ = 10 * T * (q * (d / M)) + (q * g) * (d % M) := by rw [← h10T]
        have hmod_c : (d * c) % (10 * T) = ((q * g) * (d % M)) % (10 * T) := by
          rw [hdc, Nat.mul_add_mod]
        have hT_qg : T = (q * g) * (p * s) := by rw [hT_eq]; ring
        have h1 : inBand T (d * c) ↔ inBand (p * s) (d % M) := by
          have : inBand T (d * c) ↔ inBand T ((q * g) * (d % M)) := by
            unfold inBand; rw [hmod_c]
          rw [this, hT_qg, mul_inBand_iff (p * s) (q * g) (d % M) (by positivity)]
        rw [h1]
        have hdiv_s : s * ((d % M) / s) + (d % M) % s = d % M := Nat.div_add_mod (d % M) s
        conv_lhs => rw [← hdiv_s]
        exact hband_div p ((d % M) / s) ((d % M) % s) hp_pos ht
      have hwu : inBand T (d * u) ↔ inBand q ((d % M) / s) := by
        have hd_split : d = M * (d / M) + d % M := (Nat.div_add_mod d M).symm
        have hdu : d * u = 10 * T * (p * (d / M)) + (p * g) * (d % M) := by
          calc d * u = (M * (d / M) + d % M) * (p * g) := by rw [← hd_split, hup]
            _ = (g * M) * (p * (d / M)) + (p * g) * (d % M) := by ring
            _ = 10 * T * (p * (d / M)) + (p * g) * (d % M) := by rw [← h10T]
        have hmod_u : (d * u) % (10 * T) = ((p * g) * (d % M)) % (10 * T) := by
          rw [hdu, Nat.mul_add_mod]
        have hT_pg : T = (p * g) * (q * s) := by rw [hT_eq]; ring
        have h1 : inBand T (d * u) ↔ inBand (q * s) (d % M) := by
          have : inBand T (d * u) ↔ inBand T ((p * g) * (d % M)) := by
            unfold inBand; rw [hmod_u]
          rw [this, hT_pg, mul_inBand_iff (q * s) (p * g) (d % M) (by positivity)]
        rw [h1]
        have hdiv_s : s * ((d % M) / s) + (d % M) % s = d % M := Nat.div_add_mod (d % M) s
        conv_lhs => rw [← hdiv_s]
        exact hband_div q ((d % M) / s) ((d % M) % s) hq_pos ht
      exact ⟨⟨hk, ht⟩, hr_lt, hwc.mp hd.2.1, hwu.mp hd.2.2⟩
    · intro d1 _ d2 _ heq
      have hk : d1 / M = d2 / M := congrArg (fun z => z.1.1) heq
      have ht : (d1 % M) % s = (d2 % M) % s := congrArg (fun z => z.1.2) heq
      have hr : (d1 % M) / s = (d2 % M) / s := congrArg Prod.snd heq
      have hw1 := Nat.div_add_mod (d1 % M) s
      have hw2 := Nat.div_add_mod (d2 % M) s
      have hw_eq : d1 % M = d2 % M := by rw [← hw1, ← hw2, hr, ht]
      have hd1 := Nat.div_add_mod d1 M
      have hd2 := Nat.div_add_mod d2 M
      rw [← hd1, ← hd2, hk, hw_eq]
    · intro z hz
      rw [mem_product, mem_product, mem_range, mem_range, mem_filter, mem_range] at hz
      obtain ⟨⟨hk, ht⟩, hr, hbp, hbq⟩ := hz
      let k := z.1.1
      let t := z.1.2
      let r := z.2
      let w := s * r + t
      have hw_lt : w < M := by
        have hr1 : r + 1 ≤ 10 * p * q := hr
        dsimp only [w, M]
        nlinarith
      refine ⟨M * k + w, ?_, ?_⟩
      · rw [mem_filter, mem_range]
        have hlt : M * k + w < 10 * T := by
          have hk1 : k + 1 ≤ g := hk
          rw [h10T]
          nlinarith
        refine ⟨hlt, ?_, ?_⟩
        · have hdc : (M * k + w) * c = 10 * T * (q * k) + (q * g) * w := by
            calc (M * k + w) * c = (M * k + w) * (q * g) := by rw [hcq]
              _ = (g * M) * (q * k) + (q * g) * w := by ring
              _ = 10 * T * (q * k) + (q * g) * w := by rw [← h10T]
          have hT_qg : T = (q * g) * (p * s) := by rw [hT_eq]; ring
          have hmod_c : ((M * k + w) * c) % (10 * T) = ((q * g) * w) % (10 * T) := by
            rw [hdc, Nat.mul_add_mod]
          have h1 : inBand T ((M * k + w) * c) ↔ inBand (p * s) w := by
            have : inBand T ((M * k + w) * c) ↔ inBand T ((q * g) * w) := by
              unfold inBand; rw [hmod_c]
            rw [this, hT_qg, mul_inBand_iff (p * s) (q * g) w (by positivity)]
          rw [h1]
          exact (hband_div p r t hp_pos ht).mpr hbp
        · have hdu : (M * k + w) * u = 10 * T * (p * k) + (p * g) * w := by
            calc (M * k + w) * u = (M * k + w) * (p * g) := by rw [hup]
              _ = (g * M) * (p * k) + (p * g) * w := by ring
              _ = 10 * T * (p * k) + (p * g) * w := by rw [← h10T]
          have hT_pg : T = (p * g) * (q * s) := by rw [hT_eq]; ring
          have hmod_u : ((M * k + w) * u) % (10 * T) = ((p * g) * w) % (10 * T) := by
            rw [hdu, Nat.mul_add_mod]
          have h1 : inBand T ((M * k + w) * u) ↔ inBand (q * s) w := by
            have : inBand T ((M * k + w) * u) ↔ inBand T ((p * g) * w) := by
              unfold inBand; rw [hmod_u]
            rw [this, hT_pg, mul_inBand_iff (q * s) (p * g) w (by positivity)]
          rw [h1]
          exact (hband_div q r t hq_pos ht).mpr hbq
      · have hdivM : (M * k + w) / M = k := by
          rw [Nat.mul_add_div hM_pos, Nat.div_eq_of_lt hw_lt, add_zero]
        have hmodM : (M * k + w) % M = w := by
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hw_lt]
        have hdivs : w / s = r := by
          simp only [w]
          rw [Nat.mul_add_div hs_pos, Nat.div_eq_of_lt ht, add_zero]
        have hmods : w % s = t := by
          simp only [w]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
        exact Prod.ext (Prod.ext (by rw [hdivM]) (by rw [hmodM, hmods])) (by rw [hmodM, hdivs])
  rw [hbij, card_product, card_product, card_range, card_range]
  rfl

private lemma dilate_cross_shearer {n a c : ℕ} {U : Finset ℕ} {A B : Finset (Finset ℕ)}
    (ha : 0 < a) (h8a : 8 * a ≤ n)
    (hc_cases : c = 2 * a ∨ c = 4 * a)
    (hU : U = Icc 1 n \ {a, 2 * a, 4 * a, 8 * a})
    (hA : A ⊆ U.powerset) (hB : B ⊆ U.powerset)
    (hsum : ∀ R1 ∈ A, ∀ R2 ∈ B, HasSum (insert c (R1 ∩ R2))) :
    ((A.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
    ((B.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
  let T := (Nat.factorial n) ^ 2
  have hT_pos : 0 < T := pow_pos (Nat.factorial_pos n) 2
  have hc_pos : 0 < c := by rcases hc_cases with rfl | rfl <;> omega
  have hc_le : c ≤ n := by rcases hc_cases with rfl | rfl <;> omega
  have hc_dvd : c ∣ T := by
    have h1 : c ∣ Nat.factorial n := Nat.dvd_factorial hc_pos hc_le
    exact h1.trans (dvd_pow_self _ (by norm_num))
  let I := (range (10 * T)).filter (fun d => inBand T (d * c))
  have hI_card : I.card = 3 * T := dilate_filter_card T c hT_pos hc_pos hc_dvd
  have hIne : I.Nonempty := card_pos.mp (by omega)
  let S : ℕ → Finset ℕ := fun d => U.filter (fun u => inBand T (d * u))
  apply shearer_cross_bound hA hB hIne S
  · intro u hu
    rw [hU, mem_sdiff, mem_Icc] at hu
    have hu_pos : 0 < u := hu.1.1
    have hu_le : u ≤ n := hu.1.2
    have hu_notA0 : u ≠ a ∧ u ≠ 2 * a ∧ u ≠ 4 * a ∧ u ≠ 8 * a := by
      have := hu.2
      simp only [mem_insert, mem_singleton, not_or] at this
      exact this
    have hfilt : I.filter (fun d => u ∈ S d) =
        (range (10 * T)).filter (fun d => inBand T (d * c) ∧ inBand T (d * u)) := by
      ext d
      simp only [I, S, mem_filter, mem_range, hU, mem_sdiff, mem_Icc]
      tauto
    rw [hfilt, dilate_pair_card n c u hc_pos hc_le hu_pos hu_le]
    let g := Nat.gcd c u
    let q := c / g
    let p := u / g
    let s := T / (p * q * g)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left u hc_pos
    have hcq : q * g = c := Nat.div_mul_cancel (Nat.gcd_dvd_left c u)
    have hup : p * g = u := Nat.div_mul_cancel (Nat.gcd_dvd_right c u)
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd hc_pos (Nat.gcd_dvd_left c u)) hg_pos
    have hp_pos : 0 < p := Nat.div_pos (Nat.le_of_dvd hu_pos (Nat.gcd_dvd_right c u)) hg_pos
    have hcop : Nat.Coprime p q := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have h11 : ¬ (p = 1 ∧ q = 1) := by
      rintro ⟨hp1, hq1⟩
      rw [hp1, one_mul] at hup
      rw [hq1, one_mul] at hcq
      rcases hc_cases with rfl | rfl <;> omega
    have h12 : ¬ (p = 1 ∧ q = 2) := by
      rintro ⟨hp1, hq2⟩
      rw [hp1, one_mul] at hup
      rw [hq2] at hcq
      rcases hc_cases with rfl | rfl <;> omega
    have h21 : ¬ (p = 2 ∧ q = 1) := by
      rintro ⟨hp2, hq1⟩
      rw [hp2] at hup
      rw [hq1, one_mul] at hcq
      rcases hc_cases with rfl | rfl <;> omega
    have hcount := four_mul_countPair_ge p q hp_pos hq_pos hcop h11 h12 h21
    have hpqg_dvd : p * q * g ∣ T := by
      have hcu_dvd : c * u ∣ T := by
        simpa [T, sq] using mul_dvd_mul (Nat.dvd_factorial hc_pos hc_le) (Nat.dvd_factorial hu_pos hu_le)
      have h1 : p * q * g ∣ c * u := ⟨g, by calc c * u = (q * g) * (p * g) := by rw [hcq, hup]
        _ = p * q * g * g := by ring⟩
      exact h1.trans hcu_dvd
    have hT_eq : T = p * q * g * s := (Nat.mul_div_cancel' hpqg_dvd).symm
    rw [hI_card, hT_eq]
    have hcalc : 3 * (p * q * g * s) = g * s * (3 * p * q) := by ring
    rw [hcalc]
    calc g * s * (3 * p * q) ≤ g * s * (4 * countPair p q) := Nat.mul_le_mul_left _ hcount
      _ = 4 * (g * s * countPair p q) := by ring
  · intro d hd R1 hR1 R2 hR2 hdis
    rw [mem_filter] at hd
    have hsub_band : ∀ x ∈ insert c (R1 ∩ R2), inBand T (d * x) := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx12
      · exact hd.2
      · obtain ⟨hx1, hx2⟩ := mem_inter.mp hx12
        have hxU : x ∈ U := mem_powerset.mp (hA hR1) hx1
        by_contra hnot
        have hxT : x ∈ U \ S d := mem_sdiff.mpr ⟨hxU, fun hm => hnot (mem_filter.mp hm).2⟩
        exact disjoint_left.mp hdis (mem_inter.mpr ⟨hx1, hxT⟩) (mem_inter.mpr ⟨hx2, hxT⟩)
    exact band_sum_free T d (insert c (R1 ∩ R2)) hsub_band (hsum R1 hR1 R2 hR2)

private lemma not_hasSum_pair_of_ne {x y : ℕ} (hx : 0 < x) (hy : 0 < y)
    (h1 : x + x ≠ y) (h2 : y + y ≠ x) : ¬ HasSum ({x, y} : Finset ℕ) := by
  rintro ⟨u, hu, v, hv, w, hw, heq⟩
  simp only [mem_insert, mem_singleton] at hu hv hw
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> rcases hw with rfl | rfl <;> omega

private lemma geom_good_mem {a : ℕ} (ha : 0 < a) {S : Finset ℕ}
    (hSA0 : S ⊆ ({a, 2 * a, 4 * a, 8 * a} : Finset ℕ)) (hsum : HasSum S) :
    S ∈ ({({a, 2 * a} : Finset ℕ), {2 * a, 4 * a}, {a, 2 * a, 4 * a}, {a, 2 * a, 8 * a},
          {4 * a, 8 * a}, {a, 4 * a, 8 * a}, {2 * a, 4 * a, 8 * a}, {a, 2 * a, 4 * a, 8 * a}} :
          Finset (Finset ℕ)) := by
  have hcov : ({a, 2 * a} ⊆ S) ∨ ({2 * a, 4 * a} ⊆ S) ∨ ({4 * a, 8 * a} ⊆ S) := by
    obtain ⟨x, hx, y, hy, z, hz, heq⟩ := hsum
    have hx' := hSA0 hx
    have hy' := hSA0 hy
    have hz' := hSA0 hz
    simp only [mem_insert, mem_singleton] at hx' hy' hz'
    rcases hx' with rfl | rfl | rfl | rfl <;>
      rcases hy' with rfl | rfl | rfl | rfl <;>
      rcases hz' with rfl | rfl | rfl | rfl <;> try omega
    · left; intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    · right; left; intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
    · right; right; intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl | rfl <;> assumption
  have hS_eq : ∀ T ⊆ ({a, 2 * a, 4 * a, 8 * a} : Finset ℕ),
      (a ∈ S ↔ a ∈ T) → (2 * a ∈ S ↔ 2 * a ∈ T) →
      (4 * a ∈ S ↔ 4 * a ∈ T) → (8 * a ∈ S ↔ 8 * a ∈ T) → S = T := by
    intro T hTA0 h1 h2 h4 h8
    ext u
    constructor
    · intro hu
      have huA0 := hSA0 hu
      simp only [mem_insert, mem_singleton] at huA0
      rcases huA0 with rfl | rfl | rfl | rfl
      · exact h1.mp hu
      · exact h2.mp hu
      · exact h4.mp hu
      · exact h8.mp hu
    · intro hu
      have huA0 := hTA0 hu
      simp only [mem_insert, mem_singleton] at huA0
      rcases huA0 with rfl | rfl | rfl | rfl
      · exact h1.mpr hu
      · exact h2.mpr hu
      · exact h4.mpr hu
      · exact h8.mpr hu
  by_cases h1 : a ∈ S <;> by_cases h2 : 2 * a ∈ S <;> by_cases h4 : 4 * a ∈ S <;> by_cases h8 : 8 * a ∈ S
  · have : S = {a, 2 * a, 4 * a, 8 * a} := hS_eq _ subset_rfl
      (by simp only [mem_insert, mem_singleton, h1, true_or])
      (by simp only [mem_insert, mem_singleton, h2, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h4, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h8, or_true])
    rw [this]; simp only [mem_insert, mem_singleton, or_true]
  · have : S = {a, 2 * a, 4 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, true_or])
      (by simp only [mem_insert, mem_singleton, h2, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h4, or_true])
      (by simp only [mem_insert, mem_singleton, h8, false_iff, not_or]; omega)
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · have : S = {a, 2 * a, 8 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, true_or])
      (by simp only [mem_insert, mem_singleton, h2, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h4, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h8, or_true])
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · have : S = {a, 2 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, true_or])
      (by simp only [mem_insert, mem_singleton, h2, or_true])
      (by simp only [mem_insert, mem_singleton, h4, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h8, false_iff, not_or]; omega)
    rw [this]; simp only [mem_insert, mem_singleton, true_or]
  · have : S = {a, 4 * a, 8 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, true_or])
      (by simp only [mem_insert, mem_singleton, h2, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h4, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h8, or_true])
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · exfalso; rcases hcov with hc | hc | hc
    · exact h2 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h8 (hc (by simp))
  · exfalso; rcases hcov with hc | hc | hc
    · exact h2 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h4 (hc (by simp))
  · exfalso; rcases hcov with hc | hc | hc
    · exact h2 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h4 (hc (by simp))
  · have : S = {2 * a, 4 * a, 8 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h2, true_or])
      (by simp only [mem_insert, mem_singleton, h4, true_or, or_true])
      (by simp only [mem_insert, mem_singleton, h8, or_true])
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · have : S = {2 * a, 4 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h2, true_or])
      (by simp only [mem_insert, mem_singleton, h4, or_true])
      (by simp only [mem_insert, mem_singleton, h8, false_iff, not_or]; omega)
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · exfalso; rcases hcov with hc | hc | hc
    · exact h1 (hc (by simp))
    · exact h4 (hc (by simp))
    · exact h4 (hc (by simp))
  · exfalso; rcases hcov with hc | hc | hc
    · exact h1 (hc (by simp))
    · exact h4 (hc (by simp))
    · exact h4 (hc (by simp))
  · have : S = {4 * a, 8 * a} := hS_eq _ (by intro x hx; simp only [mem_insert, mem_singleton] at hx ⊢; tauto)
      (by simp only [mem_insert, mem_singleton, h1, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h2, false_iff, not_or]; omega)
      (by simp only [mem_insert, mem_singleton, h4, true_or])
      (by simp only [mem_insert, mem_singleton, h8, or_true])
    rw [this]; simp only [mem_insert, mem_singleton, or_true, true_or]
  · exfalso; rcases hcov with hc | hc | hc
    · exact h1 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h8 (hc (by simp))
  · exfalso; rcases hcov with hc | hc | hc
    · exact h1 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h4 (hc (by simp))
  · exfalso; rcases hcov with hc | hc | hc
    · exact h1 (hc (by simp))
    · exact h2 (hc (by simp))
    · exact h4 (hc (by simp))

private lemma sum_eight_le {α : Type*} [DecidableEq α] (f : α → ℕ)
    (x1 x2 x3 x4 x5 x6 x7 x8 : α) :
    ∑ x ∈ ({x1, x2, x3, x4, x5, x6, x7, x8} : Finset α), f x ≤
      f x1 + f x2 + f x3 + f x4 + f x5 + f x6 + f x7 + f x8 := by
  have hadd : ∀ (a : α) (s : Finset α), ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
    intro a s
    by_cases ha : a ∈ s
    · rw [insert_eq_of_mem ha]; omega
    · rw [sum_insert ha]
  have h1 := hadd x1 {x2, x3, x4, x5, x6, x7, x8}
  have h2 := hadd x2 {x3, x4, x5, x6, x7, x8}
  have h3 := hadd x3 {x4, x5, x6, x7, x8}
  have h4 := hadd x4 {x5, x6, x7, x8}
  have h5 := hadd x5 {x6, x7, x8}
  have h6 := hadd x6 {x7, x8}
  have h7 := hadd x7 {x8}
  have h8 : ∑ x ∈ ({x8} : Finset α), f x = f x8 := sum_singleton _ _
  omega

private lemma geom_case_bound (n a : ℕ) (F : Finset (Finset ℕ))
    (ha : 0 < a) (h8a : 8 * a ≤ n)
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F)
    (hA0F : ({a, 2 * a, 4 * a, 8 * a} : Finset ℕ) ∈ F) :
    4 * F.card ≤ 2 ^ n := by
  let A0 : Finset ℕ := {a, 2 * a, 4 * a, 8 * a}
  let G : Finset ℕ := Icc 1 n
  let U : Finset ℕ := G \ A0
  have hA0_sub : A0 ⊆ G := by
    intro x hx
    simp only [A0, mem_insert, mem_singleton] at hx
    rw [mem_Icc]
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  have hA0_card : A0.card = 4 := by
    simp only [A0]
    rw [card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega),
        card_insert_of_notMem (by simp; omega), card_singleton]
  have hG_card : G.card = n := by simp [G, Nat.card_Icc]
  have hU_card : U.card = n - 4 := by
    rw [card_sdiff, inter_eq_left.mpr hA0_sub, hG_card, hA0_card]
  -- Replace F by its upward closure Fup
  let Fup : Finset (Finset ℕ) := G.powerset.filter (fun B => ∃ A ∈ F, A ⊆ B)
  have hF_sub_Fup : F ⊆ Fup := by
    intro A hA
    exact mem_filter.mpr ⟨mem_powerset.mpr (hF A hA), A, hA, subset_rfl⟩
  have hFup_I : SumIntersecting Fup := by
    intro B1 hB1 B2 hB2
    obtain ⟨A1, hA1, h1⟩ := (mem_filter.mp hB1).2
    obtain ⟨A2, hA2, h2⟩ := (mem_filter.mp hB2).2
    exact hasSum_mono (inter_subset_inter h1 h2) (hI A1 hA1 A2 hA2)
  have hA0_Fup : A0 ∈ Fup := hF_sub_Fup hA0F
  -- The 8 good subsets of A0
  let S3  : Finset ℕ := {a, 2 * a}
  let S6  : Finset ℕ := {2 * a, 4 * a}
  let S7  : Finset ℕ := {a, 2 * a, 4 * a}
  let S11 : Finset ℕ := {a, 2 * a, 8 * a}
  let S12 : Finset ℕ := {4 * a, 8 * a}
  let S13 : Finset ℕ := {a, 4 * a, 8 * a}
  let S14 : Finset ℕ := {2 * a, 4 * a, 8 * a}
  let S15 : Finset ℕ := {a, 2 * a, 4 * a, 8 * a}
  let good8 : Finset (Finset ℕ) := {S3, S6, S7, S11, S12, S13, S14, S15}
  -- Every S subset A0 with HasSum S belongs to good8
  have hgood_mem : ∀ S ⊆ A0, HasSum S → S ∈ good8 := fun _ hS hsum => geom_good_mem ha hS hsum
  -- Define fiber families for each S in good8
  let fib : Finset ℕ → Finset (Finset ℕ) := fun S => U.powerset.filter (fun R => S ∪ R ∈ Fup)
  let U3  := fib S3
  let U6  := fib S6
  let U7  := fib S7
  let U11 := fib S11
  let U12 := fib S12
  let U13 := fib S13
  let U14 := fib S14
  let U15 := fib S15
  -- Show Fup.card <= U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card
  have hFup_le_sum : Fup.card ≤ U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card := by
    have hmap : Fup.card ≤ (good8.biUnion (fun S => (fib S).image (fun R => S ∪ R))).card := by
      apply card_le_card
      intro B hB
      have hBG : B ⊆ G := mem_powerset.mp (mem_filter.mp hB).1
      have hBA0 : B ∩ A0 ∈ good8 := hgood_mem (B ∩ A0) inter_subset_right (hFup_I B hB A0 hA0_Fup)
      rw [mem_biUnion]
      refine ⟨B ∩ A0, hBA0, mem_image.mpr ⟨B \ A0, ?_, ?_⟩⟩
      · rw [mem_filter, mem_powerset]
        refine ⟨sdiff_subset_sdiff hBG subset_rfl, ?_⟩
        have heq : (B ∩ A0) ∪ (B \ A0) = B := by rw [union_comm]; exact sdiff_union_inter B A0
        rw [heq]
        exact hB
      · rw [union_comm]; exact sdiff_union_inter B A0
    have hbi := card_biUnion_le (s := good8) (t := fun S => (fib S).image (fun R => S ∪ R))
    have hsum_le : ∑ S ∈ good8, ((fib S).image (fun R => S ∪ R)).card ≤
        ∑ S ∈ good8, (fib S).card := by
      apply sum_le_sum
      intro S _
      exact card_image_le
    have h8_sum : ∑ S ∈ good8, (fib S).card ≤
        U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card :=
      sum_eight_le (fun S => (fib S).card) S3 S6 S7 S11 S12 S13 S14 S15
    exact hmap.trans (hbi.trans (hsum_le.trans h8_sum))
  -- Monotonicity of fibers
  have hfib_mono : ∀ {X Y : Finset ℕ}, X ⊆ Y → Y ⊆ A0 → fib X ⊆ fib Y := by
    intro X Y hXY hYA0 R hR
    rw [mem_filter] at hR ⊢
    refine ⟨hR.1, ?_⟩
    rw [mem_filter] at hR ⊢
    obtain ⟨_, A, hAF, hAX⟩ := hR.2
    refine ⟨mem_powerset.mpr (union_subset (hYA0.trans hA0_sub) ((mem_powerset.mp hR.1).trans sdiff_subset)),
            A, hAF, hAX.trans (union_subset_union_left hXY)⟩
  have hS3_sub : S3 ⊆ A0 := by
    intro x hx; simp only [S3, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp only [true_or, or_true]
  have hS6_sub : S6 ⊆ A0 := by
    intro x hx; simp only [S6, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp only [true_or, or_true]
  have hS7_sub : S7 ⊆ A0 := by
    intro x hx; simp only [S7, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp only [true_or, or_true]
  have hS11_sub : S11 ⊆ A0 := by
    intro x hx; simp only [S11, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp only [true_or, or_true]
  have hS12_sub : S12 ⊆ A0 := by
    intro x hx; simp only [S12, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp only [true_or, or_true]
  have hS13_sub : S13 ⊆ A0 := by
    intro x hx; simp only [S13, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp only [true_or, or_true]
  have hS14_sub : S14 ⊆ A0 := by
    intro x hx; simp only [S14, A0, mem_insert, mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp only [true_or, or_true]
  have h3_11 : U3.card ≤ U11.card := card_le_card (hfib_mono
    (by intro x hx; simp only [S3, S11, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp only [true_or, or_true]) hS11_sub)
  have h12_13 : U12.card ≤ U13.card := card_le_card (hfib_mono
    (by intro x hx; simp only [S12, S13, mem_insert, mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp only [true_or, or_true]) hS13_sub)
  -- Helper: intersection of (X ∪ R1) and (Y ∪ R2) equals (X ∩ Y) ∪ (R1 ∩ R2)
  have hinter_eq : ∀ {X Y R1 R2 : Finset ℕ}, X ⊆ A0 → Y ⊆ A0 → R1 ⊆ U → R2 ⊆ U →
      (X ∪ R1) ∩ (Y ∪ R2) = (X ∩ Y) ∪ (R1 ∩ R2) := by
    intro X Y R1 R2 hX hY hR1 hR2
    ext u
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨hu1 | hu1, hu2 | hu2⟩
      · left; exact ⟨hu1, hu2⟩
      · exfalso; exact (mem_sdiff.mp (hR2 hu2)).2 (hX hu1)
      · exfalso; exact (mem_sdiff.mp (hR1 hu1)).2 (hY hu2)
      · right; exact ⟨hu1, hu2⟩
    · rintro (⟨hu1, hu2⟩ | ⟨hu1, hu2⟩)
      · exact ⟨Or.inl hu1, Or.inl hu2⟩
      · exact ⟨Or.inr hu1, Or.inr hu2⟩
  -- Global cross-intersections
  have hcross_glob : ∀ {X Y : Finset ℕ}, X ⊆ A0 → Y ⊆ A0 → ¬ HasSum (X ∩ Y) →
      (fib X).card + (fib Y).card ≤ 2 ^ U.card := by
    intro X Y hX hY hnosum
    apply cross_intersecting_card_sum (filter_subset _ _) (filter_subset _ _)
    intro R1 hR1 R2 hR2 hdis
    rw [mem_filter, mem_powerset] at hR1 hR2
    have hsum := hFup_I (X ∪ R1) hR1.2 (Y ∪ R2) hR2.2
    rw [hinter_eq hX hY hR1.1 hR2.1, disjoint_iff_inter_eq_empty.mp hdis, union_empty] at hsum
    exact hnosum hsum
  have h11_14_nat : U11.card + U14.card ≤ 2 ^ U.card := by
    refine hcross_glob (X := S11) (Y := S14) hS11_sub hS14_sub ?_
    have heq : S11 ∩ S14 = {2 * a, 8 * a} := by
      ext u; simp only [S11, S14, mem_inter, mem_insert, mem_singleton]; omega
    rw [heq]
    exact not_hasSum_pair_of_ne (by omega) (by omega) (by omega) (by omega)
  have h13_7_nat : U13.card + U7.card ≤ 2 ^ U.card := by
    refine hcross_glob (X := S13) (Y := S7) hS13_sub hS7_sub ?_
    have heq : S13 ∩ S7 = {a, 4 * a} := by
      ext u; simp only [S13, S7, mem_inter, mem_insert, mem_singleton]; omega
    rw [heq]
    exact not_hasSum_pair_of_ne (by omega) (by omega) (by omega) (by omega)
  have h11_13_nat : U11.card + U13.card ≤ 2 ^ U.card := by
    refine hcross_glob (X := S11) (Y := S13) hS11_sub hS13_sub ?_
    have heq : S11 ∩ S13 = {a, 8 * a} := by
      ext u; simp only [S11, S13, mem_inter, mem_insert, mem_singleton]; omega
    rw [heq]
    exact not_hasSum_pair_of_ne (by omega) (by omega) (by omega) (by omega)
  -- Helper for Shearer cross-bounds when X ∩ Y = {c}
  have hshearer_pair : ∀ {X Y : Finset ℕ} {c : ℕ},
      X ⊆ A0 → Y ⊆ A0 → (c = 2 * a ∨ c = 4 * a) → X ∩ Y = {c} →
      (((fib X).card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
      (((fib Y).card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
    intro X Y c hX hY hcc hXY
    apply dilate_cross_shearer ha h8a hcc rfl (filter_subset _ _) (filter_subset _ _)
    intro R1 hR1 R2 hR2
    rw [mem_filter, mem_powerset] at hR1 hR2
    have hsum := hFup_I (X ∪ R1) hR1.2 (Y ∪ R2) hR2.2
    rw [hinter_eq hX hY hR1.1 hR2.1, hXY, singleton_union] at hsum
    exact hsum
  have hp_3_14 : ((U3.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
      ((U14.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
    refine hshearer_pair (X := S3) (Y := S14) hS3_sub hS14_sub (Or.inl rfl) ?_
    ext u; simp only [S3, S14, mem_inter, mem_insert, mem_singleton]; omega
  have hp_12_7 : ((U12.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
      ((U7.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
    refine hshearer_pair (X := S12) (Y := S7) hS12_sub hS7_sub (Or.inr rfl) ?_
    ext u; simp only [S12, S7, mem_inter, mem_insert, mem_singleton]; omega
  have hp_11_6 : ((U11.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
      ((U6.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
    refine hshearer_pair (X := S11) (Y := S6) hS11_sub hS6_sub (Or.inl rfl) ?_
    ext u; simp only [S11, S6, mem_inter, mem_insert, mem_singleton]; omega
  have hp_13_6 : ((U13.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) +
      ((U6.card : ℝ) / (2 : ℝ) ^ U.card) ^ ((3 : ℝ) / 4) ≤ 1 := by
    refine hshearer_pair (X := S13) (Y := S6) hS13_sub hS6_sub (Or.inr rfl) ?_
    ext u; simp only [S13, S6, mem_inter, mem_insert, mem_singleton]; omega
  -- Apply the seven-variable real inequality
  have h2Upos : (0 : ℝ) < (2 : ℝ) ^ U.card := by positivity
  have hnn : ∀ X : Finset (Finset ℕ), 0 ≤ (X.card : ℝ) / (2 : ℝ) ^ U.card :=
    fun X => div_nonneg (Nat.cast_nonneg _) h2Upos.le
  have hdiv_le : ∀ {X Y : Finset (Finset ℕ)}, X.card + Y.card ≤ 2 ^ U.card →
      (X.card : ℝ) / (2 : ℝ) ^ U.card + (Y.card : ℝ) / (2 : ℝ) ^ U.card ≤ 1 := by
    intro X Y h
    rw [← add_div, div_le_one h2Upos]
    exact_mod_cast h
  have h7 := seven_var_ineq
    (hnn U3) (hnn U6) (hnn U7) (hnn U11) (hnn U12) (hnn U13) (hnn U14)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h3_11) h2Upos.le)
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr h12_13) h2Upos.le)
    (hdiv_le h11_14_nat) (hdiv_le h13_7_nat) (hdiv_le h11_13_nat)
    hp_3_14 hp_12_7 hp_11_6 hp_13_6
  have h15_le : (U15.card : ℝ) / (2 : ℝ) ^ U.card ≤ 1 := by
    rw [div_le_one h2Upos]
    have hle : U15.card ≤ U.powerset.card := card_le_card (filter_subset _ _)
    rw [card_powerset] at hle
    exact_mod_cast hle
  have hsum8_real : ((U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card : ℕ) : ℝ) ≤
      4 * (2 : ℝ) ^ U.card := by
    have hsum_div : ((U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card : ℕ) : ℝ) /
        (2 : ℝ) ^ U.card ≤ 4 := by
      push_cast
      rw [add_div, add_div, add_div, add_div, add_div, add_div, add_div]
      linarith
    exact (div_le_iff₀ h2Upos).mp hsum_div
  have hsum8_nat : U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card ≤ 4 * 2 ^ U.card := by
    exact_mod_cast hsum8_real
  have hF_le : F.card ≤ 4 * 2 ^ (n - 4) := by
    calc F.card ≤ Fup.card := card_le_card hF_sub_Fup
      _ ≤ U3.card + U6.card + U7.card + U11.card + U12.card + U13.card + U14.card + U15.card := hFup_le_sum
      _ ≤ 4 * 2 ^ U.card := hsum8_nat
      _ = 4 * 2 ^ (n - 4) := by rw [hU_card]
  have hn4 : 4 ≤ n := by omega
  have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
    have : n = 4 + (n - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  omega

private lemma non_geom_case_bound (n : ℕ) (F : Finset (Finset ℕ)) (A0 : Finset ℕ)
    (hF : ∀ A ∈ F, A ⊆ Icc 1 n) (hI : SumIntersecting F)
    (hA0F : A0 ∈ F) (hA0card : A0.card = 4)
    (hgood_pairs : ((A0.powerset.filter HasSum).filter (fun S => S.card = 2)).card ≤ 2) :
    4 * F.card ≤ 2 ^ n := by
  let G := Icc 1 n
  let U := G \ A0
  let good := A0.powerset.filter HasSum
  have hA0_sub : A0 ⊆ G := hF A0 hA0F
  have hG_card : G.card = n := by simp [G, Nat.card_Icc]
  have hU_card : U.card = n - 4 := by
    rw [card_sdiff, inter_eq_left.mpr hA0_sub, hG_card, hA0card]
  have hn4 : 4 ≤ n := by
    have := card_le_card hA0_sub
    rw [hA0card, hG_card] at this
    exact this
  let Fib : Finset ℕ → Finset (Finset ℕ) := fun R => good.filter (fun S => S ∪ R ∈ F)
  have hF_sum : F.card = ∑ R ∈ U.powerset, (Fib R).card := by
    have hbij : F.card = (U.powerset.sigma Fib).card := by
      apply card_bij (fun B _ => ⟨B \ A0, B ∩ A0⟩)
      · intro B hB
        rw [mem_sigma, mem_powerset, mem_filter, mem_filter, mem_powerset]
        refine ⟨sdiff_subset_sdiff (hF B hB) subset_rfl, ⟨inter_subset_right, hI B hB A0 hA0F⟩, ?_⟩
        rw [union_comm (B ∩ A0) (B \ A0), sdiff_union_inter B A0]
        exact hB
      · intro B1 _ B2 _ heq
        have h1 : B1 \ A0 = B2 \ A0 := congrArg Sigma.fst heq
        have h2 : B1 ∩ A0 = B2 ∩ A0 := by
          simpa using congrArg Sigma.snd heq
        calc B1 = (B1 \ A0) ∪ (B1 ∩ A0) := (sdiff_union_inter B1 A0).symm
          _ = (B2 \ A0) ∪ (B2 ∩ A0) := by rw [h1, h2]
          _ = B2 := sdiff_union_inter B2 A0
      · intro p hp
        rw [mem_sigma, mem_powerset, mem_filter, mem_filter, mem_powerset] at hp
        refine ⟨p.2 ∪ p.1, hp.2.2, ?_⟩
        have hdis : Disjoint p.1 A0 := disjoint_of_subset_left hp.1 sdiff_disjoint
        have h1 : (p.2 ∪ p.1) \ A0 = p.1 := by
          ext u
          simp only [mem_sdiff, mem_union]
          constructor
          · rintro ⟨hu | hu, hnot⟩
            · exact absurd (hp.2.1.1 hu) hnot
            · exact hu
          · intro hu
            exact ⟨Or.inr hu, disjoint_left.mp hdis hu⟩
        have h2 : (p.2 ∪ p.1) ∩ A0 = p.2 := by
          ext u
          simp only [mem_inter, mem_union]
          constructor
          · rintro ⟨hu | hu, huA0⟩
            · exact hu
            · exact absurd huA0 (disjoint_left.mp hdis hu)
          · intro hu
            exact ⟨Or.inl hu, hp.2.1.1 hu⟩
        exact Sigma.ext h1 (by simp [h2])
    rw [hbij, card_sigma]
  have hcomp_sum : ∑ R ∈ U.powerset, (Fib (U \ R)).card = ∑ R ∈ U.powerset, (Fib R).card := by
    apply sum_bij (fun R _ => U \ R)
    · intro R _; exact mem_powerset.mpr sdiff_subset
    · intro R1 hR1 R2 hR2 heq
      rw [mem_powerset] at hR1 hR2
      have := congrArg (fun X => U \ X) heq
      simpa [Finset.sdiff_sdiff_eq_self hR1, Finset.sdiff_sdiff_eq_self hR2] using this
    · intro R hR
      rw [mem_powerset] at hR
      exact ⟨U \ R, mem_powerset.mpr sdiff_subset, Finset.sdiff_sdiff_eq_self hR⟩
    · intro _ _; rfl
  have hgood_ge2 : ∀ S ∈ good, 2 ≤ S.card := by
    intro S hS
    rw [mem_filter, mem_powerset] at hS
    exact hasSum_card_ge_two (fun u hu => (mem_Icc.mp (hA0_sub (hS.1 hu))).1) hS.2
  have hpair_le8 : ∀ R ∈ U.powerset, (Fib R).card + (Fib (U \ R)).card ≤ 8 := by
    intro R hR
    rw [mem_powerset] at hR
    apply non_geom_cross_bound hA0card (filter_subset _ _) hgood_ge2 hgood_pairs
      (filter_subset _ _) (filter_subset _ _)
    intro S1 hS1 S2 hS2
    rw [mem_filter] at hS1 hS2
    have hS1A0 : S1 ⊆ A0 := mem_powerset.mp (mem_filter.mp hS1.1).1
    have hS2A0 : S2 ⊆ A0 := mem_powerset.mp (mem_filter.mp hS2.1).1
    have hinter : (S1 ∪ R) ∩ (S2 ∪ (U \ R)) = S1 ∩ S2 := by
      ext u
      simp only [mem_inter, mem_union, mem_sdiff]
      constructor
      · rintro ⟨hu1 | hu1, hu2 | ⟨huU, hnotR⟩⟩
        · exact ⟨hu1, hu2⟩
        · exact absurd (hS1A0 hu1) (mem_sdiff.mp huU).2
        · exact absurd (hS2A0 hu2) (mem_sdiff.mp (hR hu1)).2
        · exact absurd hu1 hnotR
      · rintro ⟨hu1, hu2⟩
        exact ⟨Or.inl hu1, Or.inl hu2⟩
    have hsum := hI (S1 ∪ R) hS1.2 (S2 ∪ (U \ R)) hS2.2
    rw [hinter] at hsum
    exact mem_filter.mpr ⟨mem_powerset.mpr (inter_subset_left.trans hS1A0), hsum⟩
  have h2F : 2 * F.card ≤ 8 * 2 ^ (n - 4) := by
    calc 2 * F.card = F.card + F.card := by omega
      _ = ∑ R ∈ U.powerset, (Fib R).card + ∑ R ∈ U.powerset, (Fib (U \ R)).card := by
          rw [hF_sum, hcomp_sum]
      _ = ∑ R ∈ U.powerset, ((Fib R).card + (Fib (U \ R)).card) := (sum_add_distrib).symm
      _ ≤ ∑ _R ∈ U.powerset, 8 := sum_le_sum hpair_le8
      _ = 8 * 2 ^ (n - 4) := by rw [sum_const, card_powerset, hU_card, smul_eq_mul]; ring
  have hpow : 2 ^ n = 16 * 2 ^ (n - 4) := by
    have : n = 4 + (n - 4) := by omega
    conv_lhs => rw [this, pow_add]
    norm_num
  omega

end H1Proof

theorem OMA.solution : OMA.R_arxiv_2304_14167_R2.H1 := by
  intro n F hF hI _hempty hfour
  obtain ⟨A0, hA0F, hA0card⟩ := hfour
  let l := A0.sort (· ≤ ·)
  have hl_len : l.length = 4 := by rw [Finset.length_sort, hA0card]
  have hl_le : l.Pairwise (· ≤ ·) := Finset.pairwise_sort A0 (· ≤ ·)
  have hl_nd : l.Nodup := Finset.sort_nodup A0 (· ≤ ·)
  obtain ⟨a0, a1, a2, a3, hl_eq⟩ : ∃ a0 a1 a2 a3, l = [a0, a1, a2, a3] := by
    match l with
    | [a0, a1, a2, a3] => exact ⟨a0, a1, a2, a3, rfl⟩
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ => simp at hl_len
  rw [hl_eq] at hl_le hl_nd
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true, List.nodup_cons, not_or] at hl_le hl_nd
  have h01 : a0 < a1 := lt_of_le_of_ne hl_le.1.1 hl_nd.1.1
  have h02 : a0 < a2 := lt_of_le_of_ne hl_le.1.2.1 hl_nd.1.2.1
  have h03 : a0 < a3 := lt_of_le_of_ne hl_le.1.2.2 hl_nd.1.2.2
  have h12 : a1 < a2 := lt_of_le_of_ne hl_le.2.1.1 hl_nd.2.1.1
  have h13 : a1 < a3 := lt_of_le_of_ne hl_le.2.1.2 hl_nd.2.1.2
  have h23 : a2 < a3 := lt_of_le_of_ne hl_le.2.2.1 hl_nd.2.2.1
  have hA0_eq : A0 = {a0, a1, a2, a3} := by
    ext x
    have hmem : x ∈ l ↔ x ∈ A0 := Finset.mem_sort (· ≤ ·)
    rw [← hmem, hl_eq]
    simp [mem_insert, mem_singleton]
  have hA0_sub : A0 ⊆ Icc 1 n := hF A0 hA0F
  have ha0_pos : 0 < a0 := (mem_Icc.mp (hA0_sub (by rw [hA0_eq]; simp))).1
  have ha3_le : a3 ≤ n := (mem_Icc.mp (hA0_sub (by rw [hA0_eq]; simp))).2
  by_cases hgeom : a1 = 2 * a0 ∧ a2 = 2 * a1 ∧ a3 = 2 * a2
  · obtain ⟨rfl, rfl, rfl⟩ := hgeom
    have hA0_geom : A0 = {a0, 2 * a0, 4 * a0, 8 * a0} := by
      rw [hA0_eq]; congr 1; ring_nf
    rw [hA0_geom] at hA0F
    exact H1Proof.geom_case_bound n a0 F ha0_pos (by omega) hF hI hA0F
  · apply H1Proof.non_geom_case_bound n F A0 hF hI hA0F hA0card
    -- Show at most 2 pairs in A0 satisfy HasSum
    let P0 : Finset (Finset ℕ) := ({({a0, a1} : Finset ℕ), {a0, a2}, {a0, a3}} : Finset (Finset ℕ)).filter H1Proof.HasSum
    let P1 : Finset (Finset ℕ) := ({({a1, a2} : Finset ℕ), {a1, a3}} : Finset (Finset ℕ)).filter H1Proof.HasSum
    let P2 : Finset (Finset ℕ) := ({({a2, a3} : Finset ℕ)} : Finset (Finset ℕ)).filter H1Proof.HasSum
    have hP0_le1 : P0.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro X hX Y hY
      rw [mem_filter] at hX hY
      simp only [mem_insert, mem_singleton] at hX hY
      rcases hX.1 with rfl | rfl | rfl <;> rcases hY.1 with rfl | rfl | rfl
      all_goals try rfl
      all_goals
        have h1 := (H1Proof.hasSum_pair_iff (by omega) (by omega) (by omega)).mp hX.2
        have h2 := (H1Proof.hasSum_pair_iff (by omega) (by omega) (by omega)).mp hY.2
        omega
    have hP1_le1 : P1.card ≤ 1 := by
      refine card_le_one.mpr ?_
      intro X hX Y hY
      rw [mem_filter] at hX hY
      simp only [mem_insert, mem_singleton] at hX hY
      rcases hX.1 with rfl | rfl <;> rcases hY.1 with rfl | rfl
      all_goals try rfl
      all_goals
        have h1 := (H1Proof.hasSum_pair_iff (by omega) (by omega) (by omega)).mp hX.2
        have h2 := (H1Proof.hasSum_pair_iff (by omega) (by omega) (by omega)).mp hY.2
        omega
    have hP2_le1 : P2.card ≤ 1 := by
      have : P2 ⊆ {{a2, a3}} := filter_subset _ _
      simpa using card_le_card this
    have hnot_all3 : ¬ (P0.card = 1 ∧ P1.card = 1 ∧ P2.card = 1) := by
      rintro ⟨hc0, hc1, hc2⟩
      obtain ⟨X0, hX0⟩ := card_pos.mp (by omega : 0 < P0.card)
      obtain ⟨X1, hX1⟩ := card_pos.mp (by omega : 0 < P1.card)
      obtain ⟨X2, hX2⟩ := card_pos.mp (by omega : 0 < P2.card)
      rw [mem_filter] at hX0 hX1 hX2
      simp only [mem_insert, mem_singleton] at hX0 hX1 hX2
      have ha3 : 2 * a2 = a3 := by
        rcases hX2.1 with rfl
        exact (H1Proof.hasSum_pair_iff (by omega) (by omega) h23).mp hX2.2
      have ha2 : 2 * a1 = a2 := by
        rcases hX1.1 with rfl | rfl
        · exact (H1Proof.hasSum_pair_iff (by omega) (by omega) h12).mp hX1.2
        · have := (H1Proof.hasSum_pair_iff (by omega) (by omega) h13).mp hX1.2; omega
      have ha1 : 2 * a0 = a1 := by
        rcases hX0.1 with rfl | rfl | rfl
        · exact (H1Proof.hasSum_pair_iff (by omega) (by omega) h01).mp hX0.2
        · have := (H1Proof.hasSum_pair_iff (by omega) (by omega) h02).mp hX0.2; omega
        · have := (H1Proof.hasSum_pair_iff (by omega) (by omega) h03).mp hX0.2; omega
      exact hgeom ⟨by omega, by omega, by omega⟩
    have hsub_all : (A0.powerset.filter H1Proof.HasSum).filter (fun S => S.card = 2) ⊆ P0 ∪ P1 ∪ P2 := by
      have hord : ∀ u v : ℕ, u < v → u ∈ A0 → v ∈ A0 → H1Proof.HasSum {u, v} →
          ({u, v} : Finset ℕ) ∈ P0 ∪ P1 ∪ P2 := by
        intro u v huv hu hv hsum
        rw [hA0_eq] at hu hv
        simp only [mem_insert, mem_singleton] at hu hv
        simp only [mem_union, P0, P1, P2, mem_filter, mem_insert, mem_singleton]
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl
        · omega
        · left; left; exact ⟨Or.inl rfl, hsum⟩
        · left; left; exact ⟨Or.inr (Or.inl rfl), hsum⟩
        · left; left; exact ⟨Or.inr (Or.inr rfl), hsum⟩
        · omega
        · omega
        · left; right; exact ⟨Or.inl rfl, hsum⟩
        · left; right; exact ⟨Or.inr rfl, hsum⟩
        · omega
        · omega
        · omega
        · right; exact ⟨rfl, hsum⟩
        · omega
        · omega
        · omega
        · omega
      intro S hS
      rw [mem_filter, mem_filter, mem_powerset] at hS
      obtain ⟨⟨hSA0, hSsum⟩, hScard⟩ := hS
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hScard
      have hx : x ∈ A0 := hSA0 (by simp)
      have hy : y ∈ A0 := hSA0 (by simp)
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · exact hord x y hlt hx hy hSsum
      · rw [pair_comm] at hSsum ⊢
        exact hord y x hgt hy hx hSsum
    have hle := card_le_card hsub_all
    have hu1 := card_union_le (P0 ∪ P1) P2
    have hu2 := card_union_le P0 P1
    omega
