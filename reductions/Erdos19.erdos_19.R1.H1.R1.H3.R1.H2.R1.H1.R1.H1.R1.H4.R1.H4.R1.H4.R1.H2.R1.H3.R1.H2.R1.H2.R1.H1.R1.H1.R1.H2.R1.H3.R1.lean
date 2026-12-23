import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Reduction `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1` (`k_4 = 2` Case 2 assembly)

Reduces Stage 1 `k_4 = 2` Case 2 (`|W_hi| ≤ 2`, Hall-pass) via max-score matching `M` to two
independent subproblems:
- `H1`: Half 1 (`eqq_color_k4_2_case2_half1`), coloring `Eq \ M` in `Fin 7` avoiding `Forb7`;
- `H2`: Half 2 (`eqq_color_k4_2_case2_half2`), extending any `Fin 7`-coloring of `Eq \ M` to `EQQ \ M`.
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

set_option maxHeartbeats 2400000 in
/-- In `k_4 = 2` (`b₁, b₂ ∈ C`, `|Ext| ≤ 6`), every `B7` edge (`List7 e = ∅`) hits `{q₁, q₂}`
and `B7` is a matching (no two distinct edges in `B7` share a vertex). -/
lemma k4_2_B7_matching (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₁ b₂ : Block13) (hb12 : b₁ ≠ b₂) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1C : b₁ ∈ C) (hb2C : b₂ ∈ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let S7 (c : Fin 7) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
    let B7 := EQQ.filter fun e => ∀ c : Fin 7, ¬ Disjoint e (S7 c)
    (∀ e ∈ B7, (e ∩ (b₁ ∪ b₂)).Nonempty) ∧
    (∀ e₁ ∈ B7, ∀ e₂ ∈ B7, e₁ ≠ e₂ → Disjoint e₁ e₂) := by
  intro F Q L3 EQQ S7 B7
  let Ext := L3 \ C
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  -- Unique outer points q₁, q₂ of b₁, b₂ in Q
  have hbQ1 : ∀ B ∈ C, B.card = 4 → (B ∩ Q).card = 1 := fun B hBC hB4 => by
    have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (B ∩ Q) ∪ (B ∩ F) = B := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (B ∩ Q).card + (B ∩ F).card = 4 := by rw [← card_union_of_disjoint hdj, hun, hB4]
    have h3 : (B ∩ F).card = 3 := hBF3 B hBC; omega
  have hC_sub_F_other : ∀ B ∈ C, B ≠ b₁ → B ≠ b₂ → B ⊆ F := fun B hBC h1 h2 => by
    have hBL := (mem_filter.mp (hCL hBC)).1
    have hB3 : B.card = 3 := by have := hb3 B hBL h1 h2; have := (mem_filter.mp (hCL hBC)).2; omega
    have heq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBF3 B hBC, hB3])
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  -- b₁ and b₂ have distinct outer points (they already intersect in F by Fano!)
  have hb12_int_F : (b₁ ∩ b₂ ∩ F).Nonempty := by
    have h1 : (b₁ ∩ F).card = 3 := hBF3 b₁ hb1C; have h2 : (b₂ ∩ F).card = 3 := hBF3 b₂ hb2C
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (b₁ ∩ F).card)
    have hub1 : u ∈ b₁ := (mem_inter.mp hu).1; have huF : u ∈ F := (mem_inter.mp hu).2
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    have hdj12 : Disjoint (b₁ ∩ F) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      notMem_empty x (hno ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩, (mem_inter.mp h1).2⟩)
    let Cu := (C.filter fun B => u ∈ B).erase b₁
    have hCu2 : Cu.card = 2 := by
      rw [card_erase_of_mem (mem_filter.mpr ⟨hb1C, hub1⟩), (mem_filter.mp huF).2]
    -- Every v ∈ b₂ ∩ F has v ≠ u and ∃ B ∈ Cu with v ∈ B!
    have hcov2 : ∀ v ∈ b₂ ∩ F, ∃ B ∈ Cu, v ∈ B := fun v hv => by
      have hvF := (mem_inter.mp hv).2
      have hvu : v ≠ u := fun h => disjoint_left.mp hdj12 hu (h ▸ hv)
      obtain ⟨B, hBC, huB, hvB⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 u huF v hvF hvu.symm
      have hBne1 : B ≠ b₁ := fun h => disjoint_left.mp hdj12 (mem_inter.mpr ⟨h ▸ hvB, hvF⟩) hv
      exact ⟨B, mem_erase.mpr ⟨hBne1, mem_filter.mpr ⟨hBC, huB⟩⟩, hvB⟩
    -- Sum over B ∈ Cu of |B ∩ (b₂ ∩ F)| ≥ 3, so some B ∈ Cu hits b₂ ∩ F in ≥ 2 points -> B = b₂ -> u ∈ b₂!
    have hsum_ge3 : 3 ≤ ∑ B ∈ Cu, (B ∩ (b₂ ∩ F)).card := by
      have hsub : b₂ ∩ F ⊆ Cu.biUnion fun B => B ∩ (b₂ ∩ F) := fun v hv => by
        obtain ⟨B, hBCu, hvB⟩ := hcov2 v hv
        exact mem_biUnion.mpr ⟨B, hBCu, mem_inter.mpr ⟨hvB, hv⟩⟩
      exact (by omega : 3 ≤ (b₂ ∩ F).card).trans ((card_le_card hsub).trans card_biUnion_le)
    have hex2 : ∃ B ∈ Cu, 2 ≤ (B ∩ (b₂ ∩ F)).card := by
      by_contra hall; push Not at hall
      have hle2 : ∑ B ∈ Cu, (B ∩ (b₂ ∩ F)).card ≤ 2 :=
        (sum_le_sum fun B hB => (by have := hall B hB; omega : (B ∩ (b₂ ∩ F)).card ≤ 1)).trans
          (by rw [sum_const, hCu2, smul_eq_mul])
      omega
    obtain ⟨B, hBCu, hB2⟩ := hex2
    have hBC := (mem_filter.mp (mem_of_mem_erase hBCu)).1
    have huB := (mem_filter.mp (mem_of_mem_erase hBCu)).2
    have hBeq2 : B = b₂ := by
      by_contra hne
      have hle1 := (card_le_card (show B ∩ (b₂ ∩ F) ⊆ B ∩ b₂ from fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
        (hlin B (mem_filter.mp (hCL hBC)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hne)
      omega
    exact disjoint_left.mp hdj12 hu (mem_inter.mpr ⟨hBeq2 ▸ huB, huF⟩)
  have hb12_disj_Q : Disjoint (b₁ ∩ Q) (b₂ ∩ Q) := disjoint_left.mpr fun x h1 h2 => by
    obtain ⟨p, hp⟩ := hb12_int_F
    have hpx : p ≠ x := fun h => (mem_sdiff.mp (mem_inter.mp h1).2).2 (h ▸ (mem_inter.mp hp).2)
    have hsub : ({p, x} : Block13) ⊆ b₁ ∩ b₂ :=
      insert_subset (mem_inter.mp hp).1 (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩))
    have hle := (card_le_card hsub).trans (hlin b₁ (mem_filter.mp (hCL hb1C)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hb12)
    rw [card_pair hpx] at hle; omega
  -- Forb7(u) bound: |Forb7 u| ≤ d_Ext(u) + (if u ∈ b₁ ∪ b₂ then 1 else 0)
  let Forb7 (u : Fin 13) : Finset (Fin 7) := Finset.univ.filter fun c => u ∈ S7 c
  have hForb7_le : ∀ u ∈ Q, (Forb7 u).card ≤ (Ext.filter fun b => u ∈ b).card + (if u ∈ b₁ ∪ b₂ then 1 else 0) := fun u huQ => by
    let img := (Ext.filter fun b => u ∈ b).attach.image fun b => c3 ⟨b.1, (mem_sdiff.mp (mem_filter.mp b.2).1).1⟩
    have himg : img.card ≤ (Ext.filter fun b => u ∈ b).card := card_image_le.trans (by rw [card_attach])
    by_cases hu12 : u ∈ b₁ ∪ b₂
    · rw [if_pos hu12]
      rcases mem_union.mp hu12 with hu1 | hu2
      · have hsub : Forb7 u ⊆ insert (c3 ⟨b₁, hCL hb1C⟩) img := fun c hc => by
          obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp (mem_filter.mp hc).2
          obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
          by_cases hBC : b ∈ C
          · by_cases h1 : b = b₁
            · subst h1; exact mem_insert.mpr (Or.inl hcb.symm)
            · by_cases h2 : b = b₂
              · subst h2; exact absurd (mem_inter.mpr ⟨hub, huQ⟩) (disjoint_left.mp hb12_disj_Q (mem_inter.mpr ⟨hu1, huQ⟩))
              · exact absurd (hC_sub_F_other b hBC h1 h2 hub) (mem_sdiff.mp huQ).2
          · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hBC⟩, hub⟩⟩, mem_attach _ _, hcb⟩))
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
      · have hsub : Forb7 u ⊆ insert (c3 ⟨b₂, hCL hb2C⟩) img := fun c hc => by
          obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp (mem_filter.mp hc).2
          obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
          by_cases hBC : b ∈ C
          · by_cases h2 : b = b₂
            · subst h2; exact mem_insert.mpr (Or.inl hcb.symm)
            · by_cases h1 : b = b₁
              · subst h1; exact absurd (mem_inter.mpr ⟨hu2, huQ⟩) (disjoint_left.mp hb12_disj_Q (mem_inter.mpr ⟨hub, huQ⟩))
              · exact absurd (hC_sub_F_other b hBC h1 h2 hub) (mem_sdiff.mp huQ).2
          · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hBC⟩, hub⟩⟩, mem_attach _ _, hcb⟩))
        exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · rw [if_neg hu12, add_zero]
      have hsub : Forb7 u ⊆ img := fun c hc => by
        obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
        have hbnC : b ∉ C := fun hBC => by
          have h1 : b ≠ b₁ := fun h => hu12 (mem_union_left _ (h ▸ hub))
          have h2 : b ≠ b₂ := fun h => hu12 (mem_union_right _ (h ▸ hub))
          exact (mem_sdiff.mp huQ).2 (hC_sub_F_other b hBC h1 h2 hub)
        exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbnC⟩, hub⟩⟩, mem_attach _ _, hcb⟩
      exact (card_le_card hsub).trans himg
  -- Key helper: {u, v} ∈ B7 -> |Forb7 u| + |Forb7 v| ≥ 7 AND Ext(u) ∩ Ext(v) = ∅!
  have hB7_sum : ∀ e ∈ B7, ∀ u v : Fin 13, e = {u, v} → u ≠ v →
      7 ≤ (Forb7 u).card + (Forb7 v).card ∧ Disjoint (Ext.filter fun b => u ∈ b) (Ext.filter fun b => v ∈ b) :=
    fun e heB7 u v heuv huv => by
      have heE := (mem_filter.mp heB7).1
      have hnod := (mem_filter.mp heB7).2
      have hcov7 : Forb7 u ∪ Forb7 v = Finset.univ := by
        ext c; simp only [Forb7, mem_union, mem_filter, mem_univ, true_and, iff_true]
        by_contra hnot; push Not at hnot
        apply hnod c
        refine disjoint_left.mpr fun x hx hxS => ?_
        rcases (by simpa [heuv] using hx : x = u ∨ x = v) with rfl | rfl
        · exact hnot.1 hxS
        · exact hnot.2 hxS
      have h7 : 7 ≤ (Forb7 u).card + (Forb7 v).card := by
        have := card_union_le (Forb7 u) (Forb7 v)
        rw [hcov7, card_univ, Fintype.card_fin] at this; exact this
      have hdj : Disjoint (Ext.filter fun b => u ∈ b) (Ext.filter fun b => v ∈ b) :=
        disjoint_left.mpr fun b hbu hbv => by
          have hbL3 := (mem_sdiff.mp (mem_filter.mp hbu).1).1
          have hbL := (mem_filter.mp hbL3).1; have hb3ge := (mem_filter.mp hbL3).2
          have heL := (mem_filter.mp heE).1
          have hne : e ≠ b := fun h => by rw [← h, heuv, card_pair huv] at hb3ge; omega
          have hsub : e ⊆ e ∩ b := by
            rw [heuv]; exact insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, (mem_filter.mp hbu).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), (mem_filter.mp hbv).2⟩))
          have hle := (card_le_card hsub).trans (hlin e heL b hbL hne)
          rw [heuv, card_pair huv] at hle; omega
      exact ⟨h7, hdj⟩
  constructor
  · intro e heB7
    have heE := (mem_filter.mp heB7).1
    obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp heE).2.1
    have huQ : u ∈ Q := (mem_filter.mp heE).2.2 (heuv ▸ mem_insert_self _ _)
    have hvQ : v ∈ Q := (mem_filter.mp heE).2.2 (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨h7, hdj⟩ := hB7_sum e heB7 u v heuv huv
    have hfu := hForb7_le u huQ; have hfv := hForb7_le v hvQ
    have hduv : (Ext.filter fun b => u ∈ b).card + (Ext.filter fun b => v ∈ b).card ≤ 6 := by
      rw [← card_union_of_disjoint hdj]
      exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hExt_le6
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    have hun : u ∉ b₁ ∪ b₂ := fun h => notMem_empty u (hno ▸ mem_inter.mpr ⟨heuv ▸ mem_insert_self _ _, h⟩)
    have hvn : v ∉ b₁ ∪ b₂ := fun h => notMem_empty v (hno ▸ mem_inter.mpr ⟨heuv ▸ mem_insert_of_mem (mem_singleton_self _), h⟩)
    rw [if_neg hun] at hfu; rw [if_neg hvn] at hfv; omega
  · intro e₁ h1 e₂ h2 hne
    rw [disjoint_left]
    intro x hx1 hx2
    have h1E := (mem_filter.mp h1).1; have h2E := (mem_filter.mp h2).1
    obtain ⟨a, b, hab, h1ab⟩ := card_eq_two.mp (mem_filter.mp h1E).2.1
    obtain ⟨c, d, hcd, h2cd⟩ := card_eq_two.mp (mem_filter.mp h2E).2.1
    have hex_y : ∃ y, y ≠ x ∧ e₁ = {x, y} := by
      rcases (by simpa [h1ab] using hx1 : x = a ∨ x = b) with rfl | rfl
      · exact ⟨b, hab.symm, h1ab⟩
      · exact ⟨a, hab, h1ab.trans (pair_comm a x)⟩
    have hex_z : ∃ z, z ≠ x ∧ e₂ = {x, z} := by
      rcases (by simpa [h2cd] using hx2 : x = c ∨ x = d) with rfl | rfl
      · exact ⟨d, hcd.symm, h2cd⟩
      · exact ⟨c, hcd, h2cd.trans (pair_comm c x)⟩
    obtain ⟨y, hyx, he1⟩ := hex_y; obtain ⟨z, hzx, he2⟩ := hex_z
    have hyz : y ≠ z := fun h => hne (he1.trans (h ▸ he2.symm))
    have hxQ : x ∈ Q := (mem_filter.mp h1E).2.2 (he1 ▸ mem_insert_self _ _)
    have hyQ : y ∈ Q := (mem_filter.mp h1E).2.2 (he1 ▸ mem_insert_of_mem (mem_singleton_self _))
    have hzQ : z ∈ Q := (mem_filter.mp h2E).2.2 (he2 ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨h7_xy, hdj_xy⟩ := hB7_sum e₁ h1 x y he1 hyx.symm
    obtain ⟨h7_xz, hdj_xz⟩ := hB7_sum e₂ h2 x z he2 hzx.symm
    have hfx := hForb7_le x hxQ; have hfy := hForb7_le y hyQ; have hfz := hForb7_le z hzQ
    -- d_EQQ(x) ≥ 2 -> d_Ext(x) ≤ 3!
    have hqx : (EQQ.filter fun e => x ∈ e).card +
        (Ext.filter fun b => x ∈ b).card +
        (Ext.filter fun b => x ∈ b ∧ b ⊆ Q).card +
        (Ext.filter fun b => x ∈ b ∧ b.card = 4).card = 5 := by
      convert (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 x hxQ).1
    have hdx_ge2 : 2 ≤ (EQQ.filter fun e => x ∈ e).card := by
      have hsub : ({e₁, e₂} : Finset Block13) ⊆ EQQ.filter fun e => x ∈ e :=
        insert_subset (mem_filter.mpr ⟨h1E, hx1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2E, hx2⟩))
      have := card_le_card hsub; rw [card_pair hne] at this; exact this
    have hdExt_x_le3 : (Ext.filter fun b => x ∈ b).card ≤ 3 := by
      dsimp only [EQQ, Ext, L3, Q, F] at hqx hdx_ge2 ⊢; omega
    -- |Ext(y) ∩ Ext(z)| ≤ 1 (linearity!)
    have hint_yz : ((Ext.filter fun b => y ∈ b) ∩ (Ext.filter fun b => z ∈ b)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro A hA B hB
      by_contra hAB
      have hAL := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hA).1).1).1).1
      have hBL := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp (mem_inter.mp hB).1).1).1).1
      have hsub : ({y, z} : Block13) ⊆ A ∩ B :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).1).2, (mem_filter.mp (mem_inter.mp hB).1).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).2).2, (mem_filter.mp (mem_inter.mp hB).2).2⟩))
      have hle := (card_le_card hsub).trans (hlin A hAL B hBL hAB)
      rw [card_pair hyz] at hle; omega
    -- Ext(x) disjoint from Ext(y) ∪ Ext(z), so d_Ext(x) + d_Ext(y) + d_Ext(z) - 1 ≤ 6!
    have hdj_x_yz : Disjoint (Ext.filter fun b => x ∈ b) ((Ext.filter fun b => y ∈ b) ∪ (Ext.filter fun b => z ∈ b)) :=
      disjoint_union_right.mpr ⟨hdj_xy, hdj_xz⟩
    have hun_le6 : ((Ext.filter fun b => x ∈ b) ∪ ((Ext.filter fun b => y ∈ b) ∪ (Ext.filter fun b => z ∈ b))).card ≤ 6 :=
      (card_le_card (union_subset (filter_subset _ _) (union_subset (filter_subset _ _) (filter_subset _ _)))).trans hExt_le6
    rw [card_union_of_disjoint hdj_x_yz] at hun_le6
    have hyz_card := card_union_add_card_inter (Ext.filter fun b => y ∈ b) (Ext.filter fun b => z ∈ b)
    -- At most 2 of {x, y, z} can be in b₁ ∪ b₂ (since |(b₁ ∪ b₂) ∩ Q| = 2)!
    have h12_card : ((b₁ ∪ b₂) ∩ Q).card = 2 := by
      have heq : (b₁ ∪ b₂) ∩ Q = (b₁ ∩ Q) ∪ (b₂ ∩ Q) := union_inter_distrib_right b₁ b₂ Q
      rw [heq, card_union_of_disjoint hb12_disj_Q, hbQ1 b₁ hb1C hb1c, hbQ1 b₂ hb2C hb2c]
    have hnot_all3 : ¬ (x ∈ b₁ ∪ b₂ ∧ y ∈ b₁ ∪ b₂ ∧ z ∈ b₁ ∪ b₂) := fun ⟨hx12, hy12, hz12⟩ => by
      have hsub : ({x, y, z} : Block13) ⊆ (b₁ ∪ b₂) ∩ Q :=
        insert_subset (mem_inter.mpr ⟨hx12, hxQ⟩)
          (insert_subset (mem_inter.mpr ⟨hy12, hyQ⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hz12, hzQ⟩)))
      have h3 := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hyx.symm, hzx.symm]), card_pair hyz, h12_card] at h3; omega
    have hk1 : (if x ∈ b₁ ∪ b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hl1 : (if y ∈ b₁ ∪ b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hn1 : (if z ∈ b₁ ∪ b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hcnt2 : (if x ∈ b₁ ∪ b₂ then 1 else 0) + (if y ∈ b₁ ∪ b₂ then 1 else 0) + (if z ∈ b₁ ∪ b₂ then 1 else 0) ≤ 2 := by
      split_ifs with h1 h2 h3
      · exact absurd ⟨h1, h2, h3⟩ hnot_all3
      all_goals omega
    omega

/-- Available `Fin 7` colors for an edge `e` under forbidden sets `Forb7`. -/
private def k42List7 (Forb7 : Fin 13 → Finset (Fin 7)) (e : Block13) : Finset (Fin 7) :=
  Finset.univ.filter fun c => ∀ x ∈ e, c ∉ Forb7 x

/-- Matching score for `k_4 = 2` Case 2: prioritizes `|M ∩ B7|`, `|M|`, `|M ∩ B1|`, `|V(M) ∩ {q₁, q₂}|`. -/
private def k42Score (EQQ : Finset Block13) (Forb7 : Fin 13 → Finset (Fin 7)) (q₁ q₂ : Fin 13)
    (X : Finset Block13) : ℕ :=
  1000 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card +
  100 * X.card +
  10 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card +
  ((X.biUnion id) ∩ {q₁, q₂}).card

private lemma k42List7_pair (Forb7 : Fin 13 → Finset (Fin 7)) (u v : Fin 13) :
    k42List7 Forb7 {u, v} = (Finset.univ \ Forb7 u) \ Forb7 v := by
  ext c; simp only [k42List7, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩, fun ⟨h1, h2⟩ x hx => by rcases hx with rfl | rfl <;> assumption⟩

private lemma k42_at_most_one_B01 (W : Block13) (Forb7 : Fin 13 → Finset (Fin 7))
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (q : Fin 13) (hFq : (Forb7 q).card ≤ 3)
    (w₁ : Fin 13) (hw1 : w₁ ∈ W) (w₂ : Fin 13) (hw2 : w₂ ∈ W) (hw12 : w₁ ≠ w₂)
    (hL1 : (k42List7 Forb7 {q, w₁}).card ≤ 1) (hL2 : (k42List7 Forb7 {q, w₂}).card ≤ 1) : False := by
  let Avq := Finset.univ \ Forb7 q
  have hAvq : 4 ≤ Avq.card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
  have h1 : Avq.card - 1 ≤ (Avq ∩ Forb7 w₁).card := by
    have hs := card_sdiff_add_card_inter Avq (Forb7 w₁)
    rw [← k42List7_pair] at hs; omega
  have h2 : Avq.card - 1 ≤ (Avq ∩ Forb7 w₂).card := by
    have hs := card_sdiff_add_card_inter Avq (Forb7 w₂)
    rw [← k42List7_pair] at hs; omega
  have hu := card_union_add_card_inter (Avq ∩ Forb7 w₁) (Avq ∩ Forb7 w₂)
  have hule : ((Avq ∩ Forb7 w₁) ∪ (Avq ∩ Forb7 w₂)).card ≤ Avq.card :=
    card_le_card (union_subset inter_subset_left inter_subset_left)
  have hint : ((Avq ∩ Forb7 w₁) ∩ (Avq ∩ Forb7 w₂)).card ≤ (Forb7 w₁ ∩ Forb7 w₂).card :=
    card_le_card fun c hc => mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hc).1).2, (mem_inter.mp (mem_inter.mp hc).2).2⟩
  have hle1 := hinterW w₁ hw1 w₂ hw2 hw12
  omega

private lemma k42_M_card_le3 (Q : Block13) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂) :
    2 * M.card = (M.biUnion id).card ∧ M.card ≤ 3 := by
  have h2M : 2 * M.card = (M.biUnion id).card := by
    have hpw : (M : Set Block13).PairwiseDisjoint id := fun a ha b hb hne => hMmatch a ha b hb hne
    rw [card_biUnion hpw]
    calc 2 * M.card = ∑ _m ∈ M, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = ∑ m ∈ M, m.card := sum_congr rfl fun m hm => (hEQQ2 m (hMsub hm)).symm
  have hle6 : (M.biUnion id).card ≤ 6 :=
    (card_le_card (biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm))).trans (by omega)
  exact ⟨h2M, by omega⟩

private lemma k42_M_max_card (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (M' : Finset Block13) (hM'sub : M' ⊆ EQQ) (hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card ≤
      (M' ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card) :
    M'.card ≤ M.card := by
  have hsc := hM_max M' hM'sub hM'm
  have hM3 := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).2
  have hB1M : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card ≤ 3 :=
    (card_le_card inter_subset_left).trans hM3
  have hqM : ((M.biUnion id) ∩ {q₁, q₂}).card ≤ 2 :=
    (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
  unfold k42Score at hsc; omega

private lemma k42_notVM_adj_VM (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (e : Block13) (heEQQ : e ∈ EQQ) (u : Fin 13) (hue : u ∈ e) (hunVM : u ∉ M.biUnion id) :
    ∃ x ∈ e, x ≠ u ∧ x ∈ M.biUnion id := by
  obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hEQQ2 e heEQQ)
  have hex : ∃ x ∈ e, x ≠ u ∧ e = {u, x} := by
    rcases (by simpa [heab] using hue : u = a ∨ u = b) with rfl | rfl
    · exact ⟨b, heab ▸ mem_insert_of_mem (mem_singleton_self _), hab.symm, heab⟩
    · exact ⟨a, heab ▸ mem_insert_self _ _, hab, heab.trans (pair_comm _ _)⟩
  obtain ⟨x, hxe, hxu, heux⟩ := hex
  refine ⟨x, hxe, hxu, ?_⟩
  by_contra hxnVM
  have hdj : ∀ m ∈ M, Disjoint e m := fun m hmM => disjoint_left.mpr fun y hye hym => by
    rw [heux] at hye
    rcases (by simpa using hye : y = u ∨ y = x) with rfl | rfl
    · exact hunVM (mem_biUnion.mpr ⟨m, hmM, hym⟩)
    · exact hxnVM (mem_biUnion.mpr ⟨m, hmM, hym⟩)
  have henM : e ∉ M := fun heM => hunVM (mem_biUnion.mpr ⟨e, heM, hue⟩)
  have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
    (insert e M) (insert_subset heEQQ hMsub)
    (fun e₁ h1 e₂ h2 hne => by
      rcases mem_insert.mp h1 with rfl | h1M <;> rcases mem_insert.mp h2 with rfl | h2M
      · exact absurd rfl hne
      · exact hdj e₂ h2M
      · exact (hdj e₁ h1M).symm
      · exact hMmatch e₁ h1M e₂ h2M hne)
    (card_le_card fun z hz => mem_inter.mpr ⟨mem_insert_of_mem (mem_inter.mp hz).1, (mem_inter.mp hz).2⟩)
  rw [card_insert_of_notMem henM] at hle; omega

private lemma k42_swap_M (q₁ q₂ : Fin 13)
    (EQQ M : Finset Block13) (Forb7 : Fin 13 → Finset (Fin 7))
    (hMsub : M ⊆ EQQ) (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (m : Block13) (hmM : m ∈ M) (e : Block13) (heEQQ : e ∈ EQQ) (henM : e ∉ M)
    (hdj : ∀ m' ∈ M.erase m, Disjoint e m') :
    let B7 := EQQ.filter fun x => (k42List7 Forb7 x).card = 0
    let B1 := EQQ.filter fun x => (k42List7 Forb7 x).card = 1
    1000 * ((if e ∈ B7 then 1 else 0) : ℕ) + 10 * (if e ∈ B1 then 1 else 0) + (((insert e (M.erase m)).biUnion id) ∩ {q₁, q₂}).card ≤
    1000 * ((if m ∈ B7 then 1 else 0) : ℕ) + 10 * (if m ∈ B1 then 1 else 0) + ((M.biUnion id) ∩ {q₁, q₂}).card := by
  intro B7 B1
  let M' := insert e (M.erase m)
  have hM'sub : M' ⊆ EQQ := insert_subset heEQQ ((erase_subset _ _).trans hMsub)
  have hM'm : ∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂ := fun e₁ h1 e₂ h2 hne => by
    rcases mem_insert.mp h1 with rfl | h1' <;> rcases mem_insert.mp h2 with rfl | h2'
    · exact absurd rfl hne
    · exact hdj e₂ h2'
    · exact (hdj e₁ h1').symm
    · exact hMmatch e₁ (mem_of_mem_erase h1') e₂ (mem_of_mem_erase h2') hne
  have hsc := hM_max M' hM'sub hM'm
  have henM' : e ∉ M.erase m := fun h => henM (mem_of_mem_erase h)
  have hM'card : M'.card = M.card := by
    rw [card_insert_of_notMem henM', card_erase_of_mem hmM]
    have hpos : 1 ≤ M.card := card_pos.mpr ⟨m, hmM⟩; omega
  have hupd : ∀ S : Finset Block13, (M' ∩ S).card + (if m ∈ S then 1 else 0) = (M ∩ S).card + (if e ∈ S then 1 else 0) := fun S => by
    have h1 : M' ∩ S = (if e ∈ S then insert e ((M.erase m) ∩ S) else (M.erase m) ∩ S) := by
      ext x; simp only [M', mem_inter, mem_insert, mem_erase]
      split_ifs with heS
      · simp only [mem_insert, mem_inter, mem_erase]
        exact ⟨by rintro ⟨rfl | h, hx⟩; exact Or.inl rfl; exact Or.inr ⟨h, hx⟩,
          by rintro (rfl | ⟨h, hx⟩); exact ⟨Or.inl rfl, heS⟩; exact ⟨Or.inr h, hx⟩⟩
      · simp only [mem_inter, mem_erase]
        exact ⟨by rintro ⟨rfl | h, hx⟩; exact absurd hx heS; exact ⟨h, hx⟩,
          by rintro ⟨h, hx⟩; exact ⟨Or.inr h, hx⟩⟩
    have h2 : (M.erase m) ∩ S = (M ∩ S).erase m := by ext x; simp only [mem_inter, mem_erase]; tauto
    rw [h1, h2]
    have hne_er : e ∉ (M ∩ S).erase m := fun h => henM (mem_inter.mp (mem_of_mem_erase h)).1
    by_cases heS : e ∈ S <;> by_cases hmS : m ∈ S
    · simp only [if_pos heS, if_pos hmS, card_insert_of_notMem hne_er, card_erase_of_mem (mem_inter.mpr ⟨hmM, hmS⟩)]
      have hpos : 1 ≤ (M ∩ S).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hmM, hmS⟩⟩; omega
    · simp only [if_pos heS, if_neg hmS, erase_eq_of_notMem (fun h => hmS (mem_inter.mp h).2), card_insert_of_notMem (fun h => henM (mem_inter.mp h).1)]
    · simp only [if_neg heS, if_pos hmS, card_erase_of_mem (mem_inter.mpr ⟨hmM, hmS⟩)]
      have hpos : 1 ≤ (M ∩ S).card := card_pos.mpr ⟨m, mem_inter.mpr ⟨hmM, hmS⟩⟩; omega
    · simp only [if_neg heS, if_neg hmS, erase_eq_of_notMem (fun h => hmS (mem_inter.mp h).2)]
  have hB7_eq := hupd B7
  have hB1_eq := hupd B1
  unfold k42Score at hsc
  change 1000 * (M' ∩ B7).card + 100 * M'.card + 10 * (M' ∩ B1).card + ((M'.biUnion id) ∩ {q₁, q₂}).card ≤
    1000 * (M ∩ B7).card + 100 * M.card + 10 * (M ∩ B1).card + ((M.biUnion id) ∩ {q₁, q₂}).card at hsc
  dsimp only [M'] at hsc hM'card hB7_eq hB1_eq ⊢
  omega


set_option maxHeartbeats 3200000 in
/-- Stage 1 for `k_4 = 2` Case 2 (`|W_hi| ≤ 2`, Hall-pass `c3` injective on `Ext`):
color `EQQ` in `Fin 8` (with `S 7 = ∅`) by picking a max-score matching `M` for color `7`,
coloring `Eq \ M` in `Fin 7` via `eqq_color_k4_2_case2_half1`, and extending to `EW \ M` via `eqq_color_k4_2_case2_half2`. -/
lemma eqq_color_k4_2_case2 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₁ b₂ : Block13) (hb12 : b₁ ≠ b₂) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1C : b₁ ∈ C) (hb2C : b₂ ∈ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7)
    (hc3_prop : ∀ A B : ↑(L.filter fun b => 3 ≤ b.card), A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_Ext_inj : ∀ c : Fin 7, (((L.filter fun b => 3 ≤ b.card) \ C).filter fun D =>
      ∃ A : ↑(L.filter fun b => 3 ≤ b.card), A.1 = D ∧ c3 A = c).card ≤ 1)
    (hWhi_le2 : (((Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
      fun w => 2 ≤ (((L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).filter
        fun e => e ⊆ (Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
        fun e => w ∈ e).card).card ≤ 2)
    (hHalf1 :
∀ (Q W : Finset (Fin 13)) (q₁ q₂ : Fin 13), q₁ ≠ q₂ →
  q₁ ∈ Q → q₂ ∈ Q → q₁ ∉ W → q₂ ∉ W → Q = insert q₁ (insert q₂ W) → W.card = 4 →
  ∀ (E X : Finset (Finset (Fin 13))),
  (∀ e ∈ E, e.card = 2) → (∀ e ∈ E, e ⊆ Q) → X.card ≤ 6 → (∀ D ∈ X, D.card = 3) →
  (∀ A ∈ X, ∀ B ∈ X, A ≠ B → (A ∩ B).card ≤ 1) → (∀ e ∈ E, ∀ D ∈ X, ¬ e ⊆ D) →
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset _) ∈ E ∨ ∃ D ∈ X, u ∈ D ∧ v ∈ D) →
  ∀ (F7 : Fin 13 → Finset (Fin 7)) (c1 c2 : Fin 7), c1 ≠ c2 →
  ∀ (cE : _ → Fin 7), Set.InjOn cE (X : Set _) →
  (∀ D ∈ X, q₁ ∈ D → cE D ≠ c1) → (∀ D ∈ X, q₂ ∈ D → cE D ≠ c2) →
  (∀ w ∈ W, F7 w = (X.filter (w ∈ ·)).image cE) →
  F7 q₁ = insert c1 ((X.filter (q₁ ∈ ·)).image cE) →
  F7 q₂ = insert c2 ((X.filter (q₂ ∈ ·)).image cE) →
  (∀ w ∈ W, (E.filter (w ∈ ·)).card + (X.filter (w ∈ ·)).card + (X.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5) →
  (E.filter (q₁ ∈ ·)).card + (F7 q₁).card ≤ 6 → (E.filter (q₂ ∈ ·)).card + (F7 q₂).card ≤ 6 →
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (F7 w₁ ∩ F7 w₂).card ≤ 1) →
  let q12 : Finset (Fin 13) := {q₁, q₂}
  (∀ q ∈ q12, ∀ w ∈ W, ({q, w} : Finset _) ∈ E → (F7 q ∩ F7 w).card ≤ 1) →
  (∀ q ∈ q12, ∀ w ∈ W, (F7 q ∩ F7 w).card ≤ 2) →
  (q12 ∈ E → F7 q₁ ∩ F7 q₂ ⊆ {c1, c2}) → (F7 q₁ ∩ F7 q₂).card ≤ 3 →
  let L7 e := univ.filter fun c : Fin 7 => ∀ x ∈ e, c ∉ F7 x
  let sc (Y : Finset _) := 1000 * (Y ∩ E.filter fun e => (L7 e).card = 0).card +
    100 * Y.card + 10 * (Y ∩ E.filter fun e => (L7 e).card = 1).card + (Y.biUnion id ∩ q12).card
  ∀ M ⊆ E, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) →
  (∀ e ∈ E \ M, 1 ≤ (L7 e).card) → (∀ e ∈ E, (L7 e).card = 0 → (e ∩ q12).Nonempty) →
  (∀ M' ⊆ E, (∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b) → sc M' ≤ sc M) →
  let R := (E.filter fun e => ¬ e ⊆ W) \ M
  ∃ col : _ → Fin 7, (∀ e ∈ R, ∀ x ∈ e, col e ∉ F7 x) ∧
    (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b))
    (hHalf2 :
∀ (Q W : Finset (Fin 13)) (q₁ q₂ : Fin 13), q₁ ≠ q₂ →
  q₁ ∈ Q → q₂ ∈ Q → q₁ ∉ W → q₂ ∉ W → Q = insert q₁ (insert q₂ W) → W.card = 4 →
  ∀ (E X : Finset (Finset (Fin 13))),
  (∀ e ∈ E, e.card = 2) → (∀ e ∈ E, e ⊆ Q) → X.card ≤ 6 → (∀ D ∈ X, D.card = 3) →
  (∀ A ∈ X, ∀ B ∈ X, A ≠ B → (A ∩ B).card ≤ 1) → (∀ e ∈ E, ∀ D ∈ X, ¬ e ⊆ D) →
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset _) ∈ E ∨ ∃ D ∈ X, u ∈ D ∧ v ∈ D) →
  (W.filter fun w => 2 ≤ ((E.filter (· ⊆ W)).filter (w ∈ ·)).card).card ≤ 2 →
  ∀ (F7 : Fin 13 → Finset (Fin 7)),
  (∀ w ∈ W, (F7 w).card = (X.filter (w ∈ ·)).card) →
  (F7 q₁).card = 1 + (X.filter (q₁ ∈ ·)).card → (F7 q₂).card = 1 + (X.filter (q₂ ∈ ·)).card →
  (∀ w ∈ W, (E.filter (w ∈ ·)).card + (X.filter (w ∈ ·)).card + (X.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5) →
  (E.filter (q₁ ∈ ·)).card + (F7 q₁).card ≤ 6 → (E.filter (q₂ ∈ ·)).card + (F7 q₂).card ≤ 6 →
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (F7 w₁ ∩ F7 w₂).card ≤ 1) →
  let q12 : Finset (Fin 13) := {q₁, q₂}
  (∀ q ∈ q12, ∀ w ∈ W, ({q, w} : Finset _) ∈ E → (F7 q ∩ F7 w).card ≤ 1) →
  (∀ q ∈ q12, ∀ w ∈ W, (F7 q ∩ F7 w).card ≤ 2) →
  let L7 e := univ.filter fun c : Fin 7 => ∀ x ∈ e, c ∉ F7 x
  let sc (Y : Finset _) := 1000 * (Y ∩ E.filter fun e => (L7 e).card = 0).card +
    100 * Y.card + 10 * (Y ∩ E.filter fun e => (L7 e).card = 1).card + (Y.biUnion id ∩ q12).card
  ∀ M ⊆ E, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) →
  (∀ e ∈ E, (L7 e).card = 0 → (e ∩ q12).Nonempty) →
  (∀ M' ⊆ E, (∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b) → sc M' ≤ sc M) →
  let R := (E.filter fun e => ¬ e ⊆ W) \ M
  ∀ (col_Eq : _ → Fin 7), (∀ e ∈ R, ∀ x ∈ e, col_Eq e ∉ F7 x) →
  (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).Nonempty → col_Eq a ≠ col_Eq b) →
  ∃ col : _ → Fin 7, (∀ e ∈ E \ M, ∀ x ∈ e, col e ∉ F7 x) ∧
    (∀ a ∈ E \ M, ∀ b ∈ E \ M, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b)) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let L3 := L.filter fun b => 3 ≤ b.card
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let c8 : ↑L3 → Fin 8 := fun A => Fin.castSucc (c3 A)
    let S (c : Fin 8) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c8 ⟨b, hb⟩ = c).biUnion id
    ∃ col : Block13 → Fin 8,
      (∀ e ∈ EQQ, Disjoint e (S (col e))) ∧
      (∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  intro F Q L3 EQQ c8 S
  let Ext := L3 \ C
  let W := Q \ (b₁ ∪ b₂)
  let S7 (c : Fin 7) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
  let Forb7 (v : Fin 13) : Finset (Fin 7) := Finset.univ.filter fun c : Fin 7 => v ∈ S7 c
  let c1 : Fin 7 := c3 ⟨b₁, hCL hb1C⟩
  let c2 : Fin 7 := c3 ⟨b₂, hCL hb2C⟩
  let cExt (D : Block13) : Fin 7 := if h : D ∈ L3 then c3 ⟨D, h⟩ else 0
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  -- Unique outer points q₁ ∈ b₁ ∩ Q and q₂ ∈ b₂ ∩ Q
  have hbQ1 : ∀ B ∈ C, B.card = 4 → (B ∩ Q).card = 1 := fun B hBC hB4 => by
    have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (B ∩ Q) ∪ (B ∩ F) = B := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (B ∩ Q).card + (B ∩ F).card = 4 := by rw [← card_union_of_disjoint hdj, hun, hB4]
    have h3 : (B ∩ F).card = 3 := hBF3 B hBC; omega
  have hC_sub_F_other : ∀ B ∈ C, B ≠ b₁ → B ≠ b₂ → B ⊆ F := fun B hBC h1 h2 => by
    have hBL := (mem_filter.mp (hCL hBC)).1
    have hB3 : B.card = 3 := by have := hb3 B hBL h1 h2; have := (mem_filter.mp (hCL hBC)).2; omega
    have heq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBF3 B hBC, hB3])
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  -- b₁ and b₂ intersect in F (Fano!)
  have hb12_int_F : (b₁ ∩ b₂ ∩ F).Nonempty := by
    have h1 : (b₁ ∩ F).card = 3 := hBF3 b₁ hb1C; have h2 : (b₂ ∩ F).card = 3 := hBF3 b₂ hb2C
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (b₁ ∩ F).card)
    have hub1 : u ∈ b₁ := (mem_inter.mp hu).1; have huF : u ∈ F := (mem_inter.mp hu).2
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    have hdj12 : Disjoint (b₁ ∩ F) (b₂ ∩ F) := disjoint_left.mpr fun x hx1 hx2 =>
      notMem_empty x (hno ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp hx1).1, (mem_inter.mp hx2).1⟩, (mem_inter.mp hx1).2⟩)
    -- Every pair {u, v} with v ∈ b₂ ∩ F is covered by some B ∈ C (since |C(u)| = 3 and u ∉ b₂)!
    have hu_nb2 : u ∉ b₂ := fun h => notMem_empty u (hno ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨hub1, h⟩, huF⟩)
    have hCu3 : (C.filter fun B => u ∈ B).card = 3 := (mem_filter.mp huF).2
    have h3lines : ∀ B ∈ C.filter fun B => u ∈ B, B ≠ b₁ → ((B ∩ F).erase u).card = 2 := fun B hB _ => by
      have hBC := (mem_filter.mp hB).1; have huB := (mem_filter.mp hB).2
      rw [card_erase_of_mem (mem_inter.mpr ⟨huB, huF⟩), hBF3 B hBC]
    -- Count F via the 3 lines of C through u: 1 + 3 * 2 = 7 = |F|, so every v ∈ b₂ ∩ F lies on one of the 2 other lines through u!
    have hsubF : ((C.filter fun B => u ∈ B).biUnion fun B => (B ∩ F).erase u) ⊆ F.erase u :=
      biUnion_subset.mpr fun B _ x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_of_mem_erase hx)).2⟩
    have hpw : ((C.filter fun B => u ∈ B) : Set Block13).PairwiseDisjoint fun B => (B ∩ F).erase u := fun A hA B hB hAB =>
      disjoint_left.mpr fun x hx1 hx2 => by
        have hxne : x ≠ u := (mem_erase.mp hx1).1
        have hsub2 : ({u, x} : Block13) ⊆ A ∩ B :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hx1)).1, (mem_inter.mp (mem_of_mem_erase hx2)).1⟩))
        have hle := (card_le_card hsub2).trans (hlin A (mem_filter.mp (hCL (mem_filter.mp hA).1)).1 B (mem_filter.mp (hCL (mem_filter.mp hB).1)).1 hAB)
        rw [card_pair hxne.symm] at hle; omega
    have hcovF : ((C.filter fun B => u ∈ B).biUnion fun B => (B ∩ F).erase u) = F.erase u :=
      eq_of_subset_of_card_le hsubF (by
        rw [card_biUnion hpw, card_erase_of_mem huF, hF7]
        have hsum : ∑ B ∈ C.filter fun B => u ∈ B, ((B ∩ F).erase u).card = 6 := by
          calc ∑ B ∈ C.filter fun B => u ∈ B, ((B ∩ F).erase u).card
              = ∑ _B ∈ C.filter fun B => u ∈ B, 2 := sum_congr rfl fun B hB => by
                  rw [card_erase_of_mem (mem_inter.mpr ⟨(mem_filter.mp hB).2, huF⟩), hBF3 B (mem_filter.mp hB).1]
            _ = 2 * (C.filter fun B => u ∈ B).card := by rw [sum_const, smul_eq_mul, mul_comm]
            _ = 6 := by rw [hCu3]
        omega)
    -- Every v ∈ b₂ ∩ F (3 vertices) lies on one of the 2 lines in (C.filter (u ∈ ·)).erase b₁!
    have hsub2 : b₂ ∩ F ⊆ ((C.filter fun B => u ∈ B).erase b₁).biUnion fun B => B ∩ (b₂ ∩ F) := fun v hv => by
      have hv_er : v ∈ F.erase u := mem_erase.mpr ⟨fun h => hu_nb2 (h ▸ (mem_inter.mp hv).1), (mem_inter.mp hv).2⟩
      obtain ⟨B, hBu, hvB⟩ := mem_biUnion.mp (hcovF.symm ▸ hv_er)
      have hB_ne1 : B ≠ b₁ := fun h => disjoint_left.mp hdj12 (h ▸ mem_of_mem_erase hvB) hv
      exact mem_biUnion.mpr ⟨B, mem_erase.mpr ⟨hB_ne1, hBu⟩, mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hvB)).1, hv⟩⟩
    have hle2 : (b₂ ∩ F).card ≤ 2 := by
      refine (card_le_card hsub2).trans (card_biUnion_le.trans ?_)
      have hterm : ∀ B ∈ (C.filter fun B => u ∈ B).erase b₁, (B ∩ (b₂ ∩ F)).card ≤ 1 := fun B hB => by
        have hBC := (mem_filter.mp (mem_of_mem_erase hB)).1
        have hB_ne2 : B ≠ b₂ := fun h => hu_nb2 (h ▸ (mem_filter.mp (mem_of_mem_erase hB)).2)
        exact (card_le_card (fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_inter.mp (mem_inter.mp hx).2).1⟩)).trans
          (hlin B (mem_filter.mp (hCL hBC)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hB_ne2)
      exact (sum_le_sum hterm).trans (by
        rw [sum_const, card_erase_of_mem (mem_filter.mpr ⟨hb1C, hub1⟩), hCu3, smul_eq_mul])
    omega
  obtain ⟨q₁, hq1_eq⟩ := card_eq_one.mp (hbQ1 b₁ hb1C hb1c)
  obtain ⟨q₂, hq2_eq⟩ := card_eq_one.mp (hbQ1 b₂ hb2C hb2c)
  have hq1_in : q₁ ∈ b₁ ∩ Q := hq1_eq.symm ▸ mem_singleton_self q₁
  have hq2_in : q₂ ∈ b₂ ∩ Q := hq2_eq.symm ▸ mem_singleton_self q₂
  have hq1b1 : q₁ ∈ b₁ := (mem_inter.mp hq1_in).1
  have hq1Q : q₁ ∈ Q := (mem_inter.mp hq1_in).2
  have hq2b2 : q₂ ∈ b₂ := (mem_inter.mp hq2_in).1
  have hq2Q : q₂ ∈ Q := (mem_inter.mp hq2_in).2
  have hq12 : q₁ ≠ q₂ := fun h => by
    obtain ⟨p0, hp0⟩ := hb12_int_F
    have hp0_ne : p0 ≠ q₁ := fun h' => (mem_sdiff.mp hq1Q).2 (h' ▸ (mem_inter.mp hp0).2)
    have hsub2 : ({p0, q₁} : Block13) ⊆ b₁ ∩ b₂ :=
      insert_subset (mem_inter.mp hp0).1 (singleton_subset_iff.mpr (mem_inter.mpr ⟨hq1b1, h ▸ hq2b2⟩))
    have hle := (card_le_card hsub2).trans (hlin b₁ (mem_filter.mp (hCL hb1C)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hb12)
    rw [card_pair hp0_ne] at hle; omega
  have hq1W : q₁ ∉ W := fun h => (mem_sdiff.mp h).2 (mem_union_left _ hq1b1)
  have hq2W : q₂ ∉ W := fun h => (mem_sdiff.mp h).2 (mem_union_right _ hq2b2)
  have hQ_eq : Q = insert q₁ (insert q₂ W) := by
    ext v; simp only [W, mem_insert, mem_sdiff, mem_union]
    constructor
    · intro hvQ
      by_cases h1 : v ∈ b₁
      · exact Or.inl (mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨h1, hvQ⟩))
      · by_cases h2 : v ∈ b₂
        · exact Or.inr (Or.inl (mem_singleton.mp (hq2_eq ▸ mem_inter.mpr ⟨h2, hvQ⟩)))
        · exact Or.inr (Or.inr ⟨hvQ, fun h => h.elim h1 h2⟩)
    · rintro (rfl | rfl | ⟨hvQ, _⟩); exact hq1Q; exact hq2Q; exact hvQ
  have hW4 : W.card = 4 := by
    have := hQ6; rw [hQ_eq, card_insert_of_notMem (by simp [hq12, hq1W]), card_insert_of_notMem hq2W] at this; omega
  have hc12 : c1 ≠ c2 := by
    obtain ⟨p0, hp0⟩ := hb12_int_F
    exact hc3_prop ⟨b₁, hCL hb1C⟩ ⟨b₂, hCL hb2C⟩ (fun h => hb12 (congrArg Subtype.val h)) ⟨p0, (mem_inter.mp hp0).1⟩
  have hExt3 : ∀ D ∈ Ext, D.card = 3 := fun D hDE => by
    have hDL3 := (mem_sdiff.mp hDE).1; have hDnC := (mem_sdiff.mp hDE).2
    have h1 := (mem_filter.mp hDL3).2
    have h2 := hb3 D (mem_filter.mp hDL3).1 (fun h => hDnC (h ▸ hb1C)) (fun h => hDnC (h ▸ hb2C))
    omega
  have hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1 := fun A hA B hB hAB =>
    hlin A (mem_filter.mp (mem_sdiff.mp hA).1).1 B (mem_filter.mp (mem_sdiff.mp hB).1).1 hAB
  have hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D := fun e he D hD hsub => by
    have heL := (mem_filter.mp he).1; have hDL := (mem_filter.mp (mem_sdiff.mp hD).1).1
    have hne : e ≠ D := fun h => by have := (mem_filter.mp he).2.1; have := hExt3 D hD; rw [h] at *; omega
    have hle := (card_le_card (subset_inter (Subset.refl e) hsub)).trans (hlin e heL D hDL hne)
    rw [(mem_filter.mp he).2.1] at hle; omega
  have hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D := fun u huQ v hvQ huv => by
    obtain ⟨B, hBL, huB, hvB⟩ := hcov u v huv
    have hBnC : B ∉ C := fun hBC => by
      by_cases h1 : B = b₁
      · subst h1
        have hu1 : u = q₁ := mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨huB, huQ⟩)
        have hv1 : v = q₁ := mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨hvB, hvQ⟩)
        exact huv (hu1.trans hv1.symm)
      · by_cases h2 : B = b₂
        · subst h2
          have hu2 : u = q₂ := mem_singleton.mp (hq2_eq ▸ mem_inter.mpr ⟨huB, huQ⟩)
          have hv2 : v = q₂ := mem_singleton.mp (hq2_eq ▸ mem_inter.mpr ⟨hvB, hvQ⟩)
          exact huv (hu2.trans hv2.symm)
        · exact (mem_sdiff.mp huQ).2 (hC_sub_F_other B hBC h1 h2 huB)
    by_cases hB2 : B.card = 2
    · left
      have hBeq : B = {u, v} := (eq_of_subset_of_card_le (insert_subset huB (singleton_subset_iff.mpr hvB))
        (by rw [card_pair huv, hB2])).symm
      exact mem_filter.mpr ⟨hBeq ▸ hBL, card_pair huv, insert_subset huQ (singleton_subset_iff.mpr hvQ)⟩
    · right; have := hsize B hBL
      exact ⟨B, mem_sdiff.mpr ⟨mem_filter.mpr ⟨hBL, by omega⟩, hBnC⟩, huB, hvB⟩
  -- Properties of cExt and Forb7
  have hcExt_inj : Set.InjOn cExt (Ext : Set Block13) := fun A hA B hB heq => by
    have hAL3 := (mem_sdiff.mp hA).1; have hBL3 := (mem_sdiff.mp hB).1
    dsimp only [cExt] at heq; rw [dif_pos hAL3, dif_pos hBL3] at heq
    have hle1 := hc3_Ext_inj (c3 ⟨A, hAL3⟩)
    rw [Finset.card_le_one] at hle1
    exact hle1 A (mem_filter.mpr ⟨hA, ⟨A, hAL3⟩, rfl, rfl⟩) B (mem_filter.mpr ⟨hB, ⟨B, hBL3⟩, rfl, heq.symm⟩)
  have hcExt_ne1 : ∀ D ∈ Ext, q₁ ∈ D → cExt D ≠ c1 := fun D hD hq1D => by
    have hDL3 := (mem_sdiff.mp hD).1
    dsimp only [cExt, c1]; rw [dif_pos hDL3]
    exact hc3_prop ⟨D, hDL3⟩ ⟨b₁, hCL hb1C⟩ (fun h => (mem_sdiff.mp hD).2 ((by simpa using congrArg Subtype.val h : D = b₁) ▸ hb1C))
      ⟨q₁, mem_inter.mpr ⟨hq1D, hq1b1⟩⟩
  have hcExt_ne2 : ∀ D ∈ Ext, q₂ ∈ D → cExt D ≠ c2 := fun D hD hq2D => by
    have hDL3 := (mem_sdiff.mp hD).1
    dsimp only [cExt, c2]; rw [dif_pos hDL3]
    exact hc3_prop ⟨D, hDL3⟩ ⟨b₂, hCL hb2C⟩ (fun h => (mem_sdiff.mp hD).2 ((by simpa using congrArg Subtype.val h : D = b₂) ▸ hb2C))
      ⟨q₂, mem_inter.mpr ⟨hq2D, hq2b2⟩⟩
  have hForbW_eq : ∀ w ∈ W, Forb7 w = (Ext.filter fun D => w ∈ D).image cExt := fun w hwW => by
    ext c; simp only [Forb7, S7, mem_filter, mem_univ, true_and, mem_biUnion, id_eq, mem_image]
    constructor
    · rintro ⟨B, ⟨hBL3, hB', hcB⟩, hwB⟩
      have hBnC : B ∉ C := fun hBC => by
        by_cases h1 : B = b₁; exact (mem_sdiff.mp hwW).2 (mem_union_left _ (h1 ▸ hwB))
        by_cases h2 : B = b₂; exact (mem_sdiff.mp hwW).2 (mem_union_right _ (h2 ▸ hwB))
        exact (mem_sdiff.mp (mem_sdiff.mp hwW).1).2 (hC_sub_F_other B hBC h1 h2 hwB)
      exact ⟨B, ⟨mem_sdiff.mpr ⟨hBL3, hBnC⟩, hwB⟩, by dsimp only [cExt]; rw [dif_pos hBL3]; exact hcB⟩
    · rintro ⟨D, ⟨hDE, hwD⟩, hcD⟩
      have hDL3 := (mem_sdiff.mp hDE).1
      dsimp only [cExt] at hcD; rw [dif_pos hDL3] at hcD
      exact ⟨D, ⟨hDL3, hDL3, hcD⟩, hwD⟩
  have hForbq1_eq : Forb7 q₁ = insert c1 ((Ext.filter fun D => q₁ ∈ D).image cExt) := by
    ext c; simp only [Forb7, S7, mem_filter, mem_univ, true_and, mem_biUnion, id_eq, mem_insert, mem_image]
    constructor
    · rintro ⟨B, ⟨hBL3, _, hcB⟩, hq1B⟩
      by_cases hBC : B ∈ C
      · by_cases h1 : B = b₁
        · subst h1; exact Or.inl hcB.symm
        · exfalso
          by_cases h2 : B = b₂
          · subst h2; exact hq12 (mem_singleton.mp (hq2_eq ▸ mem_inter.mpr ⟨hq1B, hq1Q⟩))
          · exact (mem_sdiff.mp hq1Q).2 (hC_sub_F_other B hBC h1 h2 hq1B)
      · exact Or.inr ⟨B, ⟨mem_sdiff.mpr ⟨hBL3, hBC⟩, hq1B⟩, by dsimp only [cExt]; rw [dif_pos hBL3]; exact hcB⟩
    · rintro (rfl | ⟨D, ⟨hDE, hq1D⟩, hcD⟩)
      · exact ⟨b₁, ⟨hCL hb1C, hCL hb1C, rfl⟩, hq1b1⟩
      · have hDL3 := (mem_sdiff.mp hDE).1; dsimp only [cExt] at hcD; rw [dif_pos hDL3] at hcD
        exact ⟨D, ⟨hDL3, hDL3, hcD⟩, hq1D⟩
  have hForbq2_eq : Forb7 q₂ = insert c2 ((Ext.filter fun D => q₂ ∈ D).image cExt) := by
    ext c; simp only [Forb7, S7, mem_filter, mem_univ, true_and, mem_biUnion, id_eq, mem_insert, mem_image]
    constructor
    · rintro ⟨B, ⟨hBL3, _, hcB⟩, hq2B⟩
      by_cases hBC : B ∈ C
      · by_cases h2 : B = b₂
        · subst h2; exact Or.inl hcB.symm
        · exfalso
          by_cases h1 : B = b₁
          · subst h1; exact hq12.symm (mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨hq2B, hq2Q⟩))
          · exact (mem_sdiff.mp hq2Q).2 (hC_sub_F_other B hBC h1 h2 hq2B)
      · exact Or.inr ⟨B, ⟨mem_sdiff.mpr ⟨hBL3, hBC⟩, hq2B⟩, by dsimp only [cExt]; rw [dif_pos hBL3]; exact hcB⟩
    · rintro (rfl | ⟨D, ⟨hDE, hq2D⟩, hcD⟩)
      · exact ⟨b₂, ⟨hCL hb2C, hCL hb2C, rfl⟩, hq2b2⟩
      · have hDL3 := (mem_sdiff.mp hDE).1; dsimp only [cExt] at hcD; rw [dif_pos hDL3] at hcD
        exact ⟨D, ⟨hDL3, hDL3, hcD⟩, hq2D⟩
  -- Degree-vs-Ext tight bound for any v ∈ Q!
  have hdeg_tight_Q : ∀ v ∈ Q, (EQQ.filter fun e => v ∈ e).card +
      (Ext.filter fun D => v ∈ D).card + (Ext.filter fun D => v ∈ D ∧ D ⊆ Q).card ≤ 5 := fun v hvQ => by
    let Bv := (EQQ.filter fun e => v ∈ e) ∪ (Ext.filter fun D => v ∈ D)
    have hdj_EE : Disjoint (EQQ.filter fun e => v ∈ e) (Ext.filter fun D => v ∈ D) :=
      disjoint_left.mpr fun B h1 h2 => by
        have := (mem_filter.mp (mem_filter.mp h1).1).2.1; have := hExt3 B (mem_filter.mp h2).1; omega
    have hpw : (Bv : Set Block13).PairwiseDisjoint fun B => (B ∩ Q).erase v := fun A hA B hB hAB =>
      disjoint_left.mpr fun x hx1 hx2 => by
        have hAL : A ∈ L := by
          rcases mem_union.mp hA with h1 | h2
          · exact (mem_filter.mp (mem_filter.mp h1).1).1
          · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1
        have hBL : B ∈ L := by
          rcases mem_union.mp hB with h1 | h2
          · exact (mem_filter.mp (mem_filter.mp h1).1).1
          · exact (mem_filter.mp (mem_sdiff.mp (mem_filter.mp h2).1).1).1
        have hvA : v ∈ A := by rcases mem_union.mp hA with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2
        have hvB : v ∈ B := by rcases mem_union.mp hB with h1 | h2; exact (mem_filter.mp h1).2; exact (mem_filter.mp h2).2
        have hxne : x ≠ v := (mem_erase.mp hx1).1
        have hsub2 : ({v, x} : Block13) ⊆ A ∩ B :=
          insert_subset (mem_inter.mpr ⟨hvA, hvB⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp (mem_of_mem_erase hx1)).1, (mem_inter.mp (mem_of_mem_erase hx2)).1⟩))
        have hle := (card_le_card hsub2).trans (hlin A hAL B hBL hAB)
        rw [card_pair hxne.symm] at hle; omega
    have hsubQ : (Bv.biUnion fun B => (B ∩ Q).erase v) ⊆ Q.erase v :=
      biUnion_subset.mpr fun B _ x hx => mem_erase.mpr ⟨(mem_erase.mp hx).1, (mem_inter.mp (mem_of_mem_erase hx)).2⟩
    have hsum_le : ∑ B ∈ Bv, ((B ∩ Q).erase v).card ≤ 5 := by
      rw [← card_biUnion hpw]
      exact (card_le_card hsubQ).trans (by rw [card_erase_of_mem hvQ, hQ6])
    rw [sum_union hdj_EE] at hsum_le
    have hE_sum : ∑ e ∈ EQQ.filter fun e => v ∈ e, ((e ∩ Q).erase v).card = (EQQ.filter fun e => v ∈ e).card := by
      calc ∑ e ∈ EQQ.filter fun e => v ∈ e, ((e ∩ Q).erase v).card
          = ∑ _e ∈ EQQ.filter fun e => v ∈ e, 1 := sum_congr rfl fun e he => by
              rw [inter_eq_left.mpr (mem_filter.mp (mem_filter.mp he).1).2.2,
                  card_erase_of_mem (mem_filter.mp he).2, (mem_filter.mp (mem_filter.mp he).1).2.1]
        _ = (EQQ.filter fun e => v ∈ e).card := by rw [sum_const, smul_eq_mul, mul_one]
    have hExt_ge : (Ext.filter fun D => v ∈ D).card + (Ext.filter fun D => v ∈ D ∧ D ⊆ Q).card ≤
        ∑ D ∈ Ext.filter fun D => v ∈ D, ((D ∩ Q).erase v).card := by
      have hterm : ∀ D ∈ Ext.filter fun D => v ∈ D, (if D ⊆ Q then 2 else 1) ≤ ((D ∩ Q).erase v).card := fun D hD => by
        have hDE := (mem_filter.mp hD).1; have hvD := (mem_filter.mp hD).2
        have hD3 := hExt3 D hDE
        have hDF_le1 := hDF1 D (mem_sdiff.mp hDE).1 (mem_sdiff.mp hDE).2
        have hdj_QF : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
        have hun_QF : (D ∩ Q) ∪ (D ∩ F) = D := by
          ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]; by_cases hx : x ∈ F <;> simp [hx]
        have hpart : (D ∩ Q).card + (D ∩ F).card = 3 := by rw [← card_union_of_disjoint hdj_QF, hun_QF, hD3]
        rw [card_erase_of_mem (mem_inter.mpr ⟨hvD, hvQ⟩)]
        split_ifs with hsub
        · rw [inter_eq_left.mpr hsub, hD3]
        · dsimp only [F] at hpart; omega
      calc (Ext.filter fun D => v ∈ D).card + (Ext.filter fun D => v ∈ D ∧ D ⊆ Q).card
          = (∑ _D ∈ Ext.filter fun D => v ∈ D, 1) + ∑ D ∈ Ext.filter fun D => v ∈ D, if D ⊆ Q then 1 else 0 := by
              rw [sum_const, smul_eq_mul, mul_one, ← card_filter, filter_filter]
        _ = ∑ D ∈ Ext.filter fun D => v ∈ D, (if D ⊆ Q then 2 else 1) := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun D _ => by split_ifs <;> omega
        _ ≤ ∑ D ∈ Ext.filter fun D => v ∈ D, ((D ∩ Q).erase v).card := sum_le_sum hterm
    have htot : (EQQ.filter fun e => v ∈ e).card +
        ((Ext.filter fun D => v ∈ D).card + (Ext.filter fun D => v ∈ D ∧ D ⊆ Q).card) ≤ 5 :=
      (Nat.add_le_add (le_of_eq hE_sum.symm) hExt_ge).trans hsum_le
    omega
  have hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5 :=
    fun w hw => hdeg_tight_Q w (mem_sdiff.mp hw).1
  have hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card := by
    rw [hForbq1_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h; exact hcExt_ne1 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card := by
    rw [hForbq2_eq, card_insert_of_notMem (fun h => by
      obtain ⟨D, hD, hDc⟩ := mem_image.mp h; exact hcExt_ne2 D (mem_filter.mp hD).1 (mem_filter.mp hD).2 hDc),
      card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]; omega
  have hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6 := by have := hdeg_tight_Q q₁ hq1Q; omega
  have hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6 := by have := hdeg_tight_Q q₂ hq2Q; omega
  -- Intersection bounds on Forb7!
  have hinter_Ext : ∀ u v : Fin 13, u ≠ v →
      (((Ext.filter fun D => u ∈ D).image cExt) ∩ ((Ext.filter fun D => v ∈ D).image cExt)).card ≤ 1 := fun u v huv => by
    rw [Finset.card_le_one]; intro ca ha cb hb
    obtain ⟨Da1, hDa1, hca1⟩ := mem_image.mp (mem_inter.mp ha).1
    obtain ⟨Da2, hDa2, hca2⟩ := mem_image.mp (mem_inter.mp ha).2
    obtain ⟨Db1, hDb1, hcb1⟩ := mem_image.mp (mem_inter.mp hb).1
    obtain ⟨Db2, hDb2, hcb2⟩ := mem_image.mp (mem_inter.mp hb).2
    have hDa_eq : Da1 = Da2 := hcExt_inj (mem_filter.mp hDa1).1 (mem_filter.mp hDa2).1 (hca1.trans hca2.symm)
    have hDb_eq : Db1 = Db2 := hcExt_inj (mem_filter.mp hDb1).1 (mem_filter.mp hDb2).1 (hcb1.trans hcb2.symm)
    have hDab : Da1 = Db1 := by
      by_contra hne
      have hsub2 : ({u, v} : Block13) ⊆ Da1 ∩ Db1 :=
        insert_subset (mem_inter.mpr ⟨(mem_filter.mp hDa1).2, (mem_filter.mp hDb1).2⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hDa_eq ▸ (mem_filter.mp hDa2).2, hDb_eq ▸ (mem_filter.mp hDb2).2⟩))
      have hle := (card_le_card hsub2).trans (hExt_lin Da1 (mem_filter.mp hDa1).1 Db1 (mem_filter.mp hDb1).1 hne)
      rw [card_pair huv] at hle; omega
    rw [← hca1, ← hcb1, hDab]
  have hinter_Ext_edge : ∀ u v : Fin 13, ({u, v} : Block13) ∈ EQQ →
      Disjoint ((Ext.filter fun D => u ∈ D).image cExt) ((Ext.filter fun D => v ∈ D).image cExt) := fun u v hE =>
    disjoint_left.mpr fun c h1 h2 => by
      obtain ⟨D1, hD1, hc1⟩ := mem_image.mp h1
      obtain ⟨D2, hD2, hc2⟩ := mem_image.mp h2
      have hD12 : D1 = D2 := hcExt_inj (mem_filter.mp hD1).1 (mem_filter.mp hD2).1 (hc1.trans hc2.symm)
      exact hExt_disj_EQQ {u, v} hE D1 (mem_filter.mp hD1).1
        (insert_subset (mem_filter.mp hD1).2 (singleton_subset_iff.mpr (hD12 ▸ (mem_filter.mp hD2).2)))
  have hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1 := fun w₁ h1 w₂ h2 hne => by
    rw [hForbW_eq w₁ h1, hForbW_eq w₂ h2]; exact hinter_Ext w₁ w₂ hne
  have hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1 := fun q hq w hw hE => by
    rcases (by simpa using hq : q = q₁ ∨ q = q₂) with hq1 | hq2
    · rw [hq1] at hE ⊢
      have hsub : Forb7 q₁ ∩ Forb7 w ⊆ {c1} := fun c hc => by
        have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
        rw [hForbq1_eq] at h1; rw [hForbW_eq w hw] at h2
        rcases mem_insert.mp h1 with rfl | h1'
        · exact mem_singleton_self _
        · exact absurd h2 (disjoint_left.mp (hinter_Ext_edge q₁ w hE) h1')
      exact (card_le_card hsub).trans (by rw [card_singleton])
    · rw [hq2] at hE ⊢
      have hsub : Forb7 q₂ ∩ Forb7 w ⊆ {c2} := fun c hc => by
        have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
        rw [hForbq2_eq] at h1; rw [hForbW_eq w hw] at h2
        rcases mem_insert.mp h1 with rfl | h1'
        · exact mem_singleton_self _
        · exact absurd h2 (disjoint_left.mp (hinter_Ext_edge q₂ w hE) h1')
      exact (card_le_card hsub).trans (by rw [card_singleton])
  have hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2 := fun q hq w hw => by
    rcases (by simpa using hq : q = q₁ ∨ q = q₂) with hq1 | hq2
    · rw [hq1]
      have hsub : Forb7 q₁ ∩ Forb7 w ⊆ insert c1 (((Ext.filter fun D => q₁ ∈ D).image cExt) ∩ ((Ext.filter fun D => w ∈ D).image cExt)) := fun c hc => by
        have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
        rw [hForbq1_eq] at h1; rw [hForbW_eq w hw] at h2
        rcases mem_insert.mp h1 with rfl | h1'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨h1', h2⟩)
      have hne : q₁ ≠ w := fun h => hq1W (h ▸ hw)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (hinter_Ext q₁ w hne) 1))
    · rw [hq2]
      have hsub : Forb7 q₂ ∩ Forb7 w ⊆ insert c2 (((Ext.filter fun D => q₂ ∈ D).image cExt) ∩ ((Ext.filter fun D => w ∈ D).image cExt)) := fun c hc => by
        have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
        rw [hForbq2_eq] at h1; rw [hForbW_eq w hw] at h2
        rcases mem_insert.mp h1 with rfl | h1'
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨h1', h2⟩)
      have hne : q₂ ≠ w := fun h => hq2W (h ▸ hw)
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (hinter_Ext q₂ w hne) 1))
  have hinter_q12_edge : ({q₁, q₂} : Block13) ∈ EQQ → Forb7 q₁ ∩ Forb7 q₂ ⊆ {c1, c2} := fun hE c hc => by
    have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
    rw [hForbq1_eq] at h1; rw [hForbq2_eq] at h2
    rcases mem_insert.mp h1 with rfl | h1'
    · exact mem_insert_self _ _
    · rcases mem_insert.mp h2 with rfl | h2'
      · exact mem_insert_of_mem (mem_singleton_self _)
      · exact absurd h2' (disjoint_left.mp (hinter_Ext_edge q₁ q₂ hE) h1')
  have hinter_q12_any : (Forb7 q₁ ∩ Forb7 q₂).card ≤ 3 := by
    have hsub : Forb7 q₁ ∩ Forb7 q₂ ⊆ insert c1 (insert c2 (((Ext.filter fun D => q₁ ∈ D).image cExt) ∩ ((Ext.filter fun D => q₂ ∈ D).image cExt))) := fun c hc => by
      have h1 := (mem_inter.mp hc).1; have h2 := (mem_inter.mp hc).2
      rw [hForbq1_eq] at h1; rw [hForbq2_eq] at h2
      rcases mem_insert.mp h1 with rfl | h1'
      · exact mem_insert_self _ _
      · rcases mem_insert.mp h2 with rfl | h2'
        · exact mem_insert_of_mem (mem_insert_self _ _)
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨h1', h2'⟩))
    exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (hinter_Ext q₁ q₂ hq12) 1)) 1))
  -- B7 matching properties via k4_2_B7_matching!
  have hB7_raw := k4_2_B7_matching L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  have hB7_eq : B7 = EQQ.filter fun e => ∀ c : Fin 7, ¬ Disjoint e (S7 c) := by
    ext e; simp only [B7, k42List7, Forb7, mem_filter, card_eq_zero, Finset.eq_empty_iff_forall_notMem, mem_univ, true_and]
    constructor
    · rintro ⟨heE, h0⟩
      refine ⟨heE, fun c hdj => h0 c fun x hxe hxS => disjoint_left.mp hdj hxe hxS⟩
    · rintro ⟨heE, hno⟩
      refine ⟨heE, fun c hc => hno c (disjoint_left.mpr fun x hxe hxS => hc x hxe hxS)⟩
  have hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty := fun e heE h0 => by
    have heB7 : e ∈ EQQ.filter fun e => ∀ c : Fin 7, ¬ Disjoint e (S7 c) := hB7_eq ▸ mem_filter.mpr ⟨heE, h0⟩
    obtain ⟨x, hx⟩ := hB7_raw.1 e heB7
    have hxQ : x ∈ Q := (mem_filter.mp heE).2.2 (mem_inter.mp hx).1
    refine ⟨x, mem_inter.mpr ⟨(mem_inter.mp hx).1, ?_⟩⟩
    rcases mem_union.mp (mem_inter.mp hx).2 with h1 | h2
    · have hx1 : x = q₁ := mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨h1, hxQ⟩)
      rw [hx1]; exact mem_insert_self _ _
    · have hx2 : x = q₂ := mem_singleton.mp (hq2_eq ▸ mem_inter.mpr ⟨h2, hxQ⟩)
      rw [hx2]; exact mem_insert_of_mem (mem_singleton_self _)
  have hB7_match : ∀ e₁ ∈ B7, ∀ e₂ ∈ B7, e₁ ≠ e₂ → Disjoint e₁ e₂ := by
    rw [hB7_eq]; exact hB7_raw.2
  -- Choose max-k42Score matching M ⊆ EQQ!
  let Matchings := EQQ.powerset.filter fun X => ∀ e₁ ∈ X, ∀ e₂ ∈ X, e₁ ≠ e₂ → Disjoint e₁ e₂
  have hM_ne : Matchings.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), fun _ h => absurd h (notMem_empty _)⟩⟩
  obtain ⟨M, hM_in, hM_max_raw⟩ := Finset.exists_max_image Matchings (k42Score EQQ Forb7 q₁ q₂) hM_ne
  have hMsub : M ⊆ EQQ := mem_powerset.mp (mem_filter.mp hM_in).1
  have hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂ := (mem_filter.mp hM_in).2
  have hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M := fun M' h1 h2 =>
    hM_max_raw M' (mem_filter.mpr ⟨mem_powerset.mpr h1, h2⟩)
  -- B7 ⊆ M (since B7 itself is a valid matching, so score(B7) ≤ score(M) forces |M ∩ B7| ≥ |B7|!)
  have hB7_sub_M : B7 ⊆ M := by
    have hsc := hM_max B7 (filter_subset _ _) hB7_match
    have hM3 := (k42_M_card_le3 Q hQ6 EQQ M (fun e he => (mem_filter.mp he).2.1) (fun e he => (mem_filter.mp he).2.2) hMsub hMmatch).2
    have hB1M : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card ≤ 3 := (card_le_card inter_subset_left).trans hM3
    have hqM : ((M.biUnion id) ∩ {q₁, q₂}).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
    have hsc' : 1000 * B7.card ≤ 1000 * (M ∩ B7).card + 100 * M.card +
        10 * (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card + ((M.biUnion id) ∩ {q₁, q₂}).card := by
      unfold k42Score at hsc
      change 1000 * (B7 ∩ B7).card + 100 * B7.card + _ + _ ≤
        1000 * (M ∩ B7).card + 100 * M.card +
        10 * (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card + ((M.biUnion id) ∩ {q₁, q₂}).card at hsc
      rw [inter_self] at hsc; omega
    have hcard_ge : B7.card ≤ (M ∩ B7).card := by omega
    have heq : M ∩ B7 = B7 := eq_of_subset_of_card_le inter_subset_right hcard_ge
    exact fun e he => (mem_inter.mp (heq.symm ▸ he)).1
  have hList7_pos : ∀ e ∈ EQQ \ M, 1 ≤ (k42List7 Forb7 e).card := fun e he => by
    by_contra h0
    exact (mem_sdiff.mp he).2 (hB7_sub_M (mem_filter.mpr ⟨(mem_sdiff.mp he).1, by omega⟩))
  -- Half 1: color Eq \ M in Fin 7!
  obtain ⟨col_Eq, hEq_d, hEq_p⟩ := hHalf1 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext
    (fun e he => (mem_filter.mp he).2.1) (fun e he => (mem_filter.mp he).2.2) hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ
    Forb7 c1 c2 hc12 cExt hcExt_inj hcExt_ne1 hcExt_ne2 hForbW_eq hForbq1_eq hForbq2_eq hdW_tight hdq1 hdq2
    hinterW hinter_qw1 hinter_qw2 hinter_q12_edge hinter_q12_any M hMsub hMmatch hList7_pos hB7_hits_q hM_max
  -- Half 2: extend to all of EQQ \ M in Fin 7!
  have hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card := fun w hw => by
    rw [hForbW_eq w hw, card_image_of_injOn (hcExt_inj.mono (filter_subset _ _))]
  obtain ⟨col7, h7_d, h7_p⟩ := hHalf2 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext
    (fun e he => (mem_filter.mp he).2.1) (fun e he => (mem_filter.mp he).2.2) hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ
    hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight hdq1 hdq2 hinterW hinter_qw1 hinter_qw2
    M hMsub hMmatch hB7_hits_q hM_max col_Eq hEq_d hEq_p
  -- Assemble Fin 8 coloring: M ↦ 7, EQQ \ M ↦ Fin.castSucc (col7 e)!
  have hS7_empty : S ⟨7, by omega⟩ = ∅ := by
    ext x; simp only [S, c8, mem_biUnion, mem_filter, id_eq, notMem_empty, iff_false]
    rintro ⟨B, ⟨_, _, hc⟩, _⟩
    have := congrArg Fin.val hc; simp only [Fin.val_castSucc] at this; omega
  have hS_cast : ∀ c : Fin 7, S (Fin.castSucc c) = S7 c := fun c => by
    ext x; simp only [S, S7, c8, mem_biUnion, mem_filter, id_eq]
    constructor
    · rintro ⟨B, ⟨hB, hB', hc⟩, hxB⟩; exact ⟨B, ⟨hB, hB', Fin.castSucc_injective _ hc⟩, hxB⟩
    · rintro ⟨B, ⟨hB, hB', hc⟩, hxB⟩; exact ⟨B, ⟨hB, hB', congrArg Fin.castSucc hc⟩, hxB⟩
  refine ⟨fun e => if e ∈ M then ⟨7, by omega⟩ else Fin.castSucc (col7 e), fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
  · dsimp only; by_cases heM : e ∈ M
    · rw [if_pos heM, hS7_empty]; exact disjoint_empty_right _
    · rw [if_neg heM, hS_cast]
      exact disjoint_left.mpr fun x hxe hxS => h7_d e (mem_sdiff.mpr ⟨he, heM⟩) x hxe (mem_filter.mpr ⟨mem_univ _, hxS⟩)
  · dsimp only; by_cases h1M : e₁ ∈ M <;> by_cases h2M : e₂ ∈ M
    · exfalso; obtain ⟨x, hx⟩ := hint
      exact disjoint_left.mp (hMmatch e₁ h1M e₂ h2M hne) (mem_inter.mp hx).1 (mem_inter.mp hx).2
    · rw [if_pos h1M, if_neg h2M]; intro hc
      have := congrArg Fin.val hc; simp only [Fin.val_castSucc] at this; omega
    · rw [if_neg h1M, if_pos h2M]; intro hc
      have := congrArg Fin.val hc; simp only [Fin.val_castSucc] at this; omega
    · rw [if_neg h1M, if_neg h2M]; intro hc
      exact h7_p e₁ (mem_sdiff.mpr ⟨h1, h1M⟩) e₂ (mem_sdiff.mpr ⟨h2, h2M⟩) hne hint (Fin.castSucc_injective _ hc)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-- `H1`: Half 1 (`Eq \ M` admits a proper `Fin 7`-coloring avoiding `Forb7`). -/
def H1 : Prop :=
∀ (Q W : Finset (Fin 13)) (q₁ q₂ : Fin 13), q₁ ≠ q₂ →
  q₁ ∈ Q → q₂ ∈ Q → q₁ ∉ W → q₂ ∉ W → Q = insert q₁ (insert q₂ W) → W.card = 4 →
  ∀ (E X : Finset (Finset (Fin 13))),
  (∀ e ∈ E, e.card = 2) → (∀ e ∈ E, e ⊆ Q) → X.card ≤ 6 → (∀ D ∈ X, D.card = 3) →
  (∀ A ∈ X, ∀ B ∈ X, A ≠ B → (A ∩ B).card ≤ 1) → (∀ e ∈ E, ∀ D ∈ X, ¬ e ⊆ D) →
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset _) ∈ E ∨ ∃ D ∈ X, u ∈ D ∧ v ∈ D) →
  ∀ (F7 : Fin 13 → Finset (Fin 7)) (c1 c2 : Fin 7), c1 ≠ c2 →
  ∀ (cE : _ → Fin 7), Set.InjOn cE (X : Set _) →
  (∀ D ∈ X, q₁ ∈ D → cE D ≠ c1) → (∀ D ∈ X, q₂ ∈ D → cE D ≠ c2) →
  (∀ w ∈ W, F7 w = (X.filter (w ∈ ·)).image cE) →
  F7 q₁ = insert c1 ((X.filter (q₁ ∈ ·)).image cE) →
  F7 q₂ = insert c2 ((X.filter (q₂ ∈ ·)).image cE) →
  (∀ w ∈ W, (E.filter (w ∈ ·)).card + (X.filter (w ∈ ·)).card + (X.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5) →
  (E.filter (q₁ ∈ ·)).card + (F7 q₁).card ≤ 6 → (E.filter (q₂ ∈ ·)).card + (F7 q₂).card ≤ 6 →
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (F7 w₁ ∩ F7 w₂).card ≤ 1) →
  let q12 : Finset (Fin 13) := {q₁, q₂}
  (∀ q ∈ q12, ∀ w ∈ W, ({q, w} : Finset _) ∈ E → (F7 q ∩ F7 w).card ≤ 1) →
  (∀ q ∈ q12, ∀ w ∈ W, (F7 q ∩ F7 w).card ≤ 2) →
  (q12 ∈ E → F7 q₁ ∩ F7 q₂ ⊆ {c1, c2}) → (F7 q₁ ∩ F7 q₂).card ≤ 3 →
  let L7 e := univ.filter fun c : Fin 7 => ∀ x ∈ e, c ∉ F7 x
  let sc (Y : Finset _) := 1000 * (Y ∩ E.filter fun e => (L7 e).card = 0).card +
    100 * Y.card + 10 * (Y ∩ E.filter fun e => (L7 e).card = 1).card + (Y.biUnion id ∩ q12).card
  ∀ M ⊆ E, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) →
  (∀ e ∈ E \ M, 1 ≤ (L7 e).card) → (∀ e ∈ E, (L7 e).card = 0 → (e ∩ q12).Nonempty) →
  (∀ M' ⊆ E, (∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b) → sc M' ≤ sc M) →
  let R := (E.filter fun e => ¬ e ⊆ W) \ M
  ∃ col : _ → Fin 7, (∀ e ∈ R, ∀ x ∈ e, col e ∉ F7 x) ∧
    (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b)

/-- `H2`: Half 2 (extend a proper `Fin 7`-coloring of `Eq \ M` to all of `EQQ \ M`). -/
def H2 : Prop :=
∀ (Q W : Finset (Fin 13)) (q₁ q₂ : Fin 13), q₁ ≠ q₂ →
  q₁ ∈ Q → q₂ ∈ Q → q₁ ∉ W → q₂ ∉ W → Q = insert q₁ (insert q₂ W) → W.card = 4 →
  ∀ (E X : Finset (Finset (Fin 13))),
  (∀ e ∈ E, e.card = 2) → (∀ e ∈ E, e ⊆ Q) → X.card ≤ 6 → (∀ D ∈ X, D.card = 3) →
  (∀ A ∈ X, ∀ B ∈ X, A ≠ B → (A ∩ B).card ≤ 1) → (∀ e ∈ E, ∀ D ∈ X, ¬ e ⊆ D) →
  (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Finset _) ∈ E ∨ ∃ D ∈ X, u ∈ D ∧ v ∈ D) →
  (W.filter fun w => 2 ≤ ((E.filter (· ⊆ W)).filter (w ∈ ·)).card).card ≤ 2 →
  ∀ (F7 : Fin 13 → Finset (Fin 7)),
  (∀ w ∈ W, (F7 w).card = (X.filter (w ∈ ·)).card) →
  (F7 q₁).card = 1 + (X.filter (q₁ ∈ ·)).card → (F7 q₂).card = 1 + (X.filter (q₂ ∈ ·)).card →
  (∀ w ∈ W, (E.filter (w ∈ ·)).card + (X.filter (w ∈ ·)).card + (X.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5) →
  (E.filter (q₁ ∈ ·)).card + (F7 q₁).card ≤ 6 → (E.filter (q₂ ∈ ·)).card + (F7 q₂).card ≤ 6 →
  (∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (F7 w₁ ∩ F7 w₂).card ≤ 1) →
  let q12 : Finset (Fin 13) := {q₁, q₂}
  (∀ q ∈ q12, ∀ w ∈ W, ({q, w} : Finset _) ∈ E → (F7 q ∩ F7 w).card ≤ 1) →
  (∀ q ∈ q12, ∀ w ∈ W, (F7 q ∩ F7 w).card ≤ 2) →
  let L7 e := univ.filter fun c : Fin 7 => ∀ x ∈ e, c ∉ F7 x
  let sc (Y : Finset _) := 1000 * (Y ∩ E.filter fun e => (L7 e).card = 0).card +
    100 * Y.card + 10 * (Y ∩ E.filter fun e => (L7 e).card = 1).card + (Y.biUnion id ∩ q12).card
  ∀ M ⊆ E, (∀ a ∈ M, ∀ b ∈ M, a ≠ b → Disjoint a b) →
  (∀ e ∈ E, (L7 e).card = 0 → (e ∩ q12).Nonempty) →
  (∀ M' ⊆ E, (∀ a ∈ M', ∀ b ∈ M', a ≠ b → Disjoint a b) → sc M' ≤ sc M) →
  let R := (E.filter fun e => ¬ e ⊆ W) \ M
  ∀ (col_Eq : _ → Fin 7), (∀ e ∈ R, ∀ x ∈ e, col_Eq e ∉ F7 x) →
  (∀ a ∈ R, ∀ b ∈ R, a ≠ b → (a ∩ b).Nonempty → col_Eq a ≠ col_Eq b) →
  ∃ col : _ → Fin 7, (∀ e ∈ E \ M, ∀ x ∈ e, col e ∉ F7 x) ∧
    (∀ a ∈ E \ M, ∀ b ∈ E \ M, a ≠ b → (a ∩ b).Nonempty → col a ≠ col b)

set_option maxHeartbeats 2400000 in
theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 L L3 hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 F Q EQQ W hF7 hBF3 hDF1 hb1C hb2C c3 hc3_prop hc3_Ext_inj hWhi_le2
  exact eqq_color_k4_2_case2 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 hc3_prop hc3_Ext_inj hWhi_le2 h1 h2

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

end
