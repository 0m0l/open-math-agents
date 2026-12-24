import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1` (`k_4 = 1` Stage 1 `EQQ` `Fin 8`-coloring)
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

set_option maxHeartbeats 4800000 in
/-- Stage 1 for `k_4 = 1` (`b₁ ∈ C` with outer point `q₁ ∈ Q`, `b₂ ∈ Ext`):
`EQQ` is pure-peelable in `Fin 8` (where `S 7 = ∅`). -/
lemma eqq_color_k4_1 (L : Finset Block13)
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
    (hL3_le13 : (L.filter fun b => 3 ≤ b.card).card ≤ 13)
    (b₁ b₂ : Block13) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card) (hC7 : C.card = 7)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hDF1 : ∀ D ∈ L.filter fun b => 3 ≤ b.card, D ∉ C →
      (D ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card ≤ 1)
    (hb1C : b₁ ∈ C) (hb2nC : b₂ ∉ C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 7) :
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
  have hQ6 : Q.card = 6 := by
    rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by
    rw [card_sdiff_of_subset hCL, hC7]; omega
  have hb2E : b₂ ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hb2L, by omega⟩, hb2nC⟩
  have hExt_er_le5 : (Ext.erase b₂).card ≤ 5 := by
    rw [card_erase_of_mem hb2E]; omega
  -- Unique outer point q₁ of b₁ in Q!
  have hb1Q_card : (b₁ ∩ Q).card = 1 := by
    have hdj : Disjoint (b₁ ∩ Q) (b₁ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₁ ∩ Q) ∪ (b₁ ∩ F) = b₁ := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (b₁ ∩ Q).card + (b₁ ∩ F).card = 4 := by rw [← card_union_of_disjoint hdj, hun, hb1c]
    have h3 : (b₁ ∩ F).card = 3 := hBF3 b₁ hb1C; omega
  obtain ⟨q₁, hq1_eq⟩ := card_eq_one.mp hb1Q_card
  have hq1_mem : q₁ ∈ b₁ ∩ Q := hq1_eq.symm ▸ mem_singleton_self q₁
  have hq1b1 : q₁ ∈ b₁ := (mem_inter.mp hq1_mem).1
  have hq1Q : q₁ ∈ Q := (mem_inter.mp hq1_mem).2
  have hC_sub_F_other : ∀ B ∈ C, B ≠ b₁ → B ⊆ F := fun B hBC hne1 => by
    have hBL := (mem_filter.mp (hCL hBC)).1
    have hne2 : B ≠ b₂ := fun h => hb2nC (h ▸ hBC)
    have hB3 : B.card = 3 := by
      have := hb3 B hBL hne1 hne2; have := (mem_filter.mp (hCL hBC)).2; omega
    have heq : B ∩ F = B := eq_of_subset_of_card_le inter_subset_left (by rw [hBF3 B hBC, hB3])
    intro x hx; exact (mem_inter.mp (heq.symm ▸ hx)).2
  have hC_hit_Q : ∀ B ∈ C, ∀ u ∈ Q, u ∈ B → B = b₁ ∧ u = q₁ := fun B hBC u huQ huB => by
    by_cases hB1 : B = b₁
    · subst hB1
      exact ⟨rfl, mem_singleton.mp (hq1_eq ▸ mem_inter.mpr ⟨huB, huQ⟩)⟩
    · exact absurd (hC_sub_F_other B hBC hB1 huB) (mem_sdiff.mp huQ).2
  -- b₂ ∩ Q has card 3 or 4
  have hb2Q_ge3 : 3 ≤ (b₂ ∩ Q).card := by
    have hdj : Disjoint (b₂ ∩ Q) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (b₂ ∩ Q) ∪ (b₂ ∩ F) = b₂ := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (b₂ ∩ Q).card + (b₂ ∩ F).card = 4 := by rw [← card_union_of_disjoint hdj, hun, hb2c]
    have h1 : (b₂ ∩ F).card ≤ 1 := hDF1 b₂ (mem_filter.mpr ⟨hb2L, by omega⟩) hb2nC; omega
  have hb2Q_le4 : (b₂ ∩ Q).card ≤ 4 := (card_le_card inter_subset_left).trans (le_of_eq hb2c)
  -- Forb(u) ⊆ Fin 8 (always avoids 7!)
  let Forb (u : Fin 13) : Finset (Fin 8) := Finset.univ.filter fun c => u ∈ S c
  have hForb_le : ∀ u ∈ Q, (Forb u).card ≤ (Ext.filter fun b => u ∈ b).card + (if u = q₁ then 1 else 0) := fun u huQ => by
    let img := (Ext.filter fun b => u ∈ b).attach.image fun b => c8 ⟨b.1, (mem_sdiff.mp (mem_filter.mp b.2).1).1⟩
    by_cases huq : u = q₁
    · subst huq; rw [if_pos rfl]
      have hsub : Forb u ⊆ insert (c8 ⟨b₁, hCL hb1C⟩) img := fun c hc => by
        obtain ⟨b, hbF, hqb⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
        by_cases hBC : b ∈ C
        · have hb_eq := (hC_hit_Q b hBC u huQ hqb).1
          subst hb_eq; exact mem_insert.mpr (Or.inl hcb.symm)
        · exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hBC⟩, hqb⟩⟩, mem_attach _ _, hcb⟩))
      have himg : img.card ≤ (Ext.filter fun b => u ∈ b).card := card_image_le.trans (by rw [card_attach])
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
    · rw [if_neg huq, add_zero]
      have hsub : Forb u ⊆ img := fun c hc => by
        obtain ⟨b, hbF, hub⟩ := mem_biUnion.mp (mem_filter.mp hc).2
        obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
        have hbnC : b ∉ C := fun hBC => huq (hC_hit_Q b hBC u huQ hub).2
        exact mem_image.mpr ⟨⟨b, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hbL3, hbnC⟩, hub⟩⟩, mem_attach _ _, hcb⟩
      exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_attach]))
  have hForb_avoid7 : ∀ u : Fin 13, (⟨7, by omega⟩ : Fin 8) ∉ Forb u := fun u h => by
    obtain ⟨b, hbF, _⟩ := mem_biUnion.mp (mem_filter.mp h).2
    obtain ⟨_, hbL3, hcb⟩ := mem_filter.mp hbF
    have hval : (c3 ⟨b, hbL3⟩).1 = 7 := congrArg Fin.val hcb
    have := (c3 ⟨b, hbL3⟩).2; omega
  let List8 (e : Block13) : Finset (Fin 8) := Finset.univ.filter fun c => Disjoint e (S c)
  have hList8_eq : ∀ u v : Fin 13, (List8 {u, v}).card = 8 - (Forb u ∪ Forb v).card := fun u v => by
    have hsub : List8 {u, v} = Finset.univ \ (Forb u ∪ Forb v) := by
      ext c; simp only [List8, Forb, mem_filter, mem_sdiff, mem_union, mem_univ, true_and]
      constructor
      · intro hd h; rcases h with hu | hv
        · exact disjoint_left.mp hd (mem_insert_self _ _) hu
        · exact disjoint_left.mp hd (mem_insert_of_mem (mem_singleton_self _)) hv
      · intro h; refine disjoint_left.mpr fun x hx hxS => ?_
        rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
        · exact h (Or.inl hxS)
        · exact h (Or.inr hxS)
    rw [hsub, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
  have hForb_union_le7 : ∀ u v : Fin 13, (Forb u ∪ Forb v).card ≤ 7 := fun u v => by
    have hsub : Forb u ∪ Forb v ⊆ Finset.univ.erase ⟨7, by omega⟩ := fun c hc =>
      mem_erase.mpr ⟨fun h => by
        subst h; rcases mem_union.mp hc with hu | hv
        · exact hForb_avoid7 u hu
        · exact hForb_avoid7 v hv, mem_univ c⟩
    exact (card_le_card hsub).trans (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin])
  -- Helper: any edge in EQQ cannot have both endpoints in b₂!
  have hno_in_b2 : ∀ e ∈ EQQ, ∀ u ∈ e, ∀ v ∈ e, u ≠ v → ¬ (u ∈ b₂ ∧ v ∈ b₂) := fun e he u hu v hv huv ⟨hub, hvb⟩ => by
    have heL := (mem_filter.mp he).1; have he2 := (mem_filter.mp he).2.1
    have hne : e ≠ b₂ := fun h => by rw [h, hb2c] at he2; omega
    have hsub : ({u, v} : Block13) ⊆ e ∩ b₂ :=
      insert_subset (mem_inter.mpr ⟨hu, hub⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv, hvb⟩))
    have hle := (card_le_card hsub).trans (hlin e heL b₂ hb2L hne)
    rw [card_pair huv] at hle; omega
  -- Helper: for any x ≠ y in Q with {x, y} ∉ EQQ and ¬ (x ∈ b₂ ∧ y ∈ b₂), there is a unique D ∈ Ext.erase b₂ containing x, y!
  have hcov_Ext_er : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ({x, y} : Block13) ∉ EQQ → ¬ (x ∈ b₂ ∧ y ∈ b₂) →
      ∃ D ∈ Ext.erase b₂, x ∈ D ∧ y ∈ D := fun x hxQ y hyQ hxy hnotEQQ hnotb2 => by
    obtain ⟨D, hDL, hxD, hyD⟩ := hcov x y hxy
    have hD_ge2 := hsize D hDL
    by_cases hD2 : D.card = 2
    · have hDeq : D = {x, y} := (eq_of_subset_of_card_le
        (insert_subset hxD (singleton_subset_iff.mpr hyD)) (by rw [card_pair hxy, hD2])).symm
      exfalso; apply hnotEQQ
      refine mem_filter.mpr ⟨hDeq ▸ hDL, by rw [card_pair hxy], fun z hz => ?_⟩
      rcases (by simpa using hz : z = x ∨ z = y) with rfl | rfl <;> assumption
    · have hDL3 : D ∈ L3 := mem_filter.mpr ⟨hDL, by omega⟩
      have hDnC : D ∉ C := fun hDC => by
        have h1 := (hC_hit_Q D hDC x hxQ hxD).2
        have h2 := (hC_hit_Q D hDC y hyQ hyD).2
        exact hxy (h1.trans h2.symm)
      have hDne2 : D ≠ b₂ := fun h => hnotb2 ⟨h ▸ hxD, h ▸ hyD⟩
      exact ⟨D, mem_erase.mpr ⟨hDne2, mem_sdiff.mpr ⟨hDL3, hDnC⟩⟩, hxD, hyD⟩
  -- Helper: if d_in(u) = 0, any D ∈ Ext.erase b₂ containing u has (D ∩ Q).card = 2!
  have hExt_er_Q2 : ∀ u ∈ Q, (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card = 0 →
      ∀ D ∈ Ext.erase b₂, u ∈ D → (D ∩ Q).card = 2 := fun u huQ hdin0 D hDE huD => by
    have hDne2 := (mem_erase.mp hDE).1
    have hDE' := mem_of_mem_erase hDE
    have hDL3 := (mem_sdiff.mp hDE').1; have hDnC := (mem_sdiff.mp hDE').2
    have hDL := (mem_filter.mp hDL3).1; have hDge3 := (mem_filter.mp hDL3).2
    have hDne1 : D ≠ b₁ := fun h => hDnC (h ▸ hb1C)
    have hD3 : D.card = 3 := by have := hb3 D hDL hDne1 hDne2; omega
    have hnotQ : ¬ D ⊆ Q := fun hsq => by
      have : 1 ≤ (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE', huD, hsq⟩⟩
      omega
    have hdj : Disjoint (D ∩ Q) (D ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (D ∩ Q) ∪ (D ∩ F) = D := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (D ∩ Q).card + (D ∩ F).card = 3 := by rw [← card_union_of_disjoint hdj, hun, hD3]
    have hF1 : (D ∩ F).card ≤ 1 := hDF1 D hDL3 hDnC
    have hFpos : 1 ≤ (D ∩ F).card := by
      obtain ⟨f, hfD, hfnQ⟩ := Finset.not_subset.mp hnotQ
      have hfF : f ∈ F := by by_contra h; exact hfnQ (mem_sdiff.mpr ⟨mem_univ f, h⟩)
      exact card_pos.mpr ⟨f, mem_inter.mpr ⟨hfD, hfF⟩⟩
    omega
  -- Apply peel_list_edge_color_k!
  obtain ⟨col, hcolL, hcolP⟩ := peel_list_edge_color_k (by omega) EQQ List8 (by
    intro R hRE hRne
    by_contra hstuck; push Not at hstuck
    -- Core degree bound for every edge {u, v} ∈ R!
    have hdeg_R_bound : ∀ e ∈ R, ∀ u v, e = {u, v} → u ≠ v →
        10 ≤ (R.filter fun e' => u ∈ e').card + (R.filter fun e' => v ∈ e').card + (Forb u ∪ Forb v).card := fun e heR u v heuv huv => by
      have hge := hstuck e heR
      have hsp := edge_nbr_card_split EQQ (fun x hx => (mem_filter.mp hx).2.1) R hRE e heR u v heuv huv
      rw [hsp, heuv, hList8_eq u v] at hge
      have hu_eq : ((R.erase e).filter fun e' => u ∈ e').card + 1 = (R.filter fun e' => u ∈ e').card := by
        have : (R.erase e).filter (fun e' => u ∈ e') = (R.filter fun e' => u ∈ e').erase e := by
          ext x; simp only [mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.mpr ⟨heR, heuv ▸ mem_insert_self _ _⟩)]
        have hpos : 1 ≤ (R.filter fun e' => u ∈ e').card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heR, heuv ▸ mem_insert_self _ _⟩⟩
        omega
      have hv_eq : ((R.erase e).filter fun e' => v ∈ e').card + 1 = (R.filter fun e' => v ∈ e').card := by
        have : (R.erase e).filter (fun e' => v ∈ e') = (R.filter fun e' => v ∈ e').erase e := by
          ext x; simp only [mem_filter, mem_erase]; tauto
        rw [this, card_erase_of_mem (mem_filter.mpr ⟨heR, heuv ▸ mem_insert_of_mem (mem_singleton_self _)⟩)]
        have hpos : 1 ≤ (R.filter fun e' => v ∈ e').card := card_pos.mpr ⟨e, mem_filter.mpr ⟨heR, heuv ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
        omega
      have h7 := hForb_union_le7 u v
      rw [heuv] at hu_eq hv_eq
      omega
    have hu_sum_le : ∀ u ∈ Q,
        (R.filter fun e' => u ∈ e').card + (Forb u).card +
        (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
        (if u ∈ b₂ then 1 else 0) +
        ((EQQ \ R).filter fun e' => u ∈ e').card ≤ 5 + (if u = q₁ then 1 else 0) := fun u huQ => by
      have hqid : (EQQ.filter fun e => u ∈ e).card +
          (Ext.filter fun b => u ∈ b).card +
          (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
          (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5 := by
        convert (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).1
      have hF := hForb_le u huQ
      have hEQQ_part : (R.filter fun e' => u ∈ e').card + ((EQQ \ R).filter fun e' => u ∈ e').card = (EQQ.filter fun e' => u ∈ e').card := by
        have hdj : Disjoint (R.filter fun e' => u ∈ e') ((EQQ \ R).filter fun e' => u ∈ e') :=
          disjoint_filter_filter disjoint_sdiff_self_right
        have hun : (R.filter fun e' => u ∈ e') ∪ ((EQQ \ R).filter fun e' => u ∈ e') = EQQ.filter fun e' => u ∈ e' := by
          ext e; simp only [mem_union, mem_filter, mem_sdiff]
          exact ⟨fun h => h.elim (fun a => ⟨hRE a.1, a.2⟩) (fun a => ⟨a.1.1, a.2⟩),
            fun ⟨he, hue⟩ => by by_cases h : e ∈ R; exact Or.inl ⟨h, hue⟩; exact Or.inr ⟨⟨he, h⟩, hue⟩⟩
        rw [← card_union_of_disjoint hdj, hun]
      have hd4_ge : (if u ∈ b₂ then 1 else 0) ≤ (Ext.filter fun b => u ∈ b ∧ b.card = 4).card := by
        split_ifs with h
        · exact card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, h, hb2c⟩⟩
        · omega
      dsimp only [EQQ, Ext, L3, Q, F] at hqid hF hEQQ_part hd4_ge
      dsimp only [Ext, L3, Q, F, EQQ]
      omega
    -- Split into Case A (q₁ ∈ b₂) vs Case B (q₁ ∉ b₂)!
    by_cases hq1b2 : q₁ ∈ b₂
    · -- CASE A: q₁ ∈ b₂! Every u ∈ Q has deg_R(u) + |Forb(u)| ≤ 5, and u ∈ (b₂ ∩ Q).erase q₁ has ≤ 4!
      have hno_b2_other : ∀ e ∈ R, ∀ u ∈ e, u ∉ (b₂ ∩ Q).erase q₁ := fun e heR u hu hub2 => by
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have heQ := (mem_filter.mp (hRE heR)).2.2
        have hxQ := heQ (hexy ▸ mem_insert_self _ _)
        have hyQ := heQ (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
        have h10 := hdeg_R_bound e heR x y hexy hxy
        have hux := hu_sum_le x hxQ; have huy := hu_sum_le y hyQ
        have hun := card_union_le (Forb x) (Forb y)
        rcases (by simpa [hexy] using hu : u = x ∨ u = y) with rfl | rfl
        · rw [if_pos (mem_inter.mp (mem_of_mem_erase hub2)).1, if_neg (mem_erase.mp hub2).1] at hux
          by_cases hyq : y = q₁
          · subst hyq; rw [if_pos hq1b2, if_pos rfl] at huy; omega
          · rw [if_neg hyq] at huy; omega
        · rw [if_pos (mem_inter.mp (mem_of_mem_erase hub2)).1, if_neg (mem_erase.mp hub2).1] at huy
          by_cases hxq : x = q₁
          · subst hxq; rw [if_pos hq1b2, if_pos rfl] at hux; omega
          · rw [if_neg hxq] at hux; omega
      -- Let U = (Q \ b₂).filter (fun u => ∃ e ∈ R, u ∈ e)!
      let U := (Q \ b₂).filter fun u => ∃ e ∈ R, u ∈ e
      have hU_nonempty : U.Nonempty := by
        obtain ⟨e0, he0R⟩ := hRne
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE he0R)).2.1
        have heQ := (mem_filter.mp (hRE he0R)).2.2
        have hxQ := heQ (hexy ▸ mem_insert_self _ _)
        have hyQ := heQ (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hx : x ∈ b₂
        · have hxq : x = q₁ := by by_contra h; exact hno_b2_other e0 he0R x (hexy ▸ mem_insert_self _ _) (mem_erase.mpr ⟨h, mem_inter.mpr ⟨hx, hxQ⟩⟩)
          have hyn : y ∉ b₂ := fun hy => hno_in_b2 e0 (hRE he0R) x (hexy ▸ mem_insert_self _ _) y (hexy ▸ mem_insert_of_mem (mem_singleton_self _)) hxy ⟨hx, hy⟩
          exact ⟨y, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyQ, hyn⟩, e0, he0R, hexy ▸ mem_insert_of_mem (mem_singleton_self _)⟩⟩
        · exact ⟨x, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxQ, hx⟩, e0, he0R, hexy ▸ mem_insert_self _ _⟩⟩
      -- Every u ∈ U has d_in(u) = 0 and ZERO edges in EQQ \ R!
      have hU_tight : ∀ u ∈ U, (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card = 0 ∧
          ((EQQ \ R).filter fun e' => u ∈ e').card = 0 := fun u huU => by
        obtain ⟨huQb, e, heR, hue⟩ := mem_filter.mp huU
        have huQ := (mem_sdiff.mp huQb).1; have hunb2 := (mem_sdiff.mp huQb).2
        have huq : u ≠ q₁ := fun h => hunb2 (h ▸ hq1b2)
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have heQ := (mem_filter.mp (hRE heR)).2.2
        have hxQ := heQ (hexy ▸ mem_insert_self _ _); have hyQ := heQ (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
        have h10 := hdeg_R_bound e heR x y hexy hxy
        have hux := hu_sum_le x hxQ; have huy := hu_sum_le y hyQ
        have hun := card_union_le (Forb x) (Forb y)
        have hle5 : ∀ w ∈ Q, (R.filter fun e' => w ∈ e').card + (Forb w).card ≤ 5 := fun w hwQ => by
          have hw := hu_sum_le w hwQ
          by_cases hwq : w = q₁
          · subst hwq; rw [if_pos hq1b2, if_pos rfl] at hw; omega
          · rw [if_neg hwq] at hw; omega
        rcases (by simpa [hexy] using hue : u = x ∨ u = y) with rfl | rfl
        · rw [if_neg huq] at hux; have := hle5 y hyQ; omega
        · rw [if_neg huq] at huy; have := hle5 x hxQ; omega
      -- Every pair (u ∈ U, v ∈ (Q \ U).erase q₁) is NOT in R, so NOT in EQQ, so covered by a UNIQUE D ∈ Ext.erase b₂ with D ∩ Q = {u, v}!
      let B2_other := (b₂ ∩ Q).erase q₁
      have hB2o_ge2 : 2 ≤ B2_other.card := by
        rw [card_erase_of_mem (mem_inter.mpr ⟨hq1b2, hq1Q⟩)]; omega
      -- Count distinct blocks in Ext.erase b₂ from pairs (u ∈ U, v ∈ (Q \ U).erase q₁)!
      let Out := (Q \ U).erase q₁
      have hU_sub_Q : U ⊆ Q := fun u hu => (mem_sdiff.mp (mem_filter.mp hu).1).1
      have hq1_nU : q₁ ∉ U := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hq1b2
      have hOut_card : Out.card = 5 - U.card := by
        rw [card_erase_of_mem (mem_sdiff.mpr ⟨hq1Q, hq1_nU⟩), card_sdiff_of_subset hU_sub_Q, hQ6]; omega
      have hpair_to_Ext : ∀ u ∈ U, ∀ v ∈ Out, ∃ D ∈ Ext.erase b₂, u ∈ D ∧ v ∈ D := fun u huU v hvOut => by
        have huQ := hU_sub_Q huU
        have hvQ := (mem_sdiff.mp (mem_of_mem_erase hvOut)).1
        have hvnU := (mem_sdiff.mp (mem_of_mem_erase hvOut)).2
        have hvneq : v ≠ q₁ := (mem_erase.mp hvOut).1
        have huv : u ≠ v := fun h => hvnU (h ▸ huU)
        have hnotR : ({u, v} : Block13) ∉ R := fun hR => by
          by_cases hvb2 : v ∈ b₂
          · exact hno_b2_other {u, v} hR v (mem_insert_of_mem (mem_singleton_self _)) (mem_erase.mpr ⟨hvneq, mem_inter.mpr ⟨hvb2, hvQ⟩⟩)
          · exact hvnU (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvQ, hvb2⟩, {u, v}, hR, mem_insert_of_mem (mem_singleton_self _)⟩)
        have hnotEQQ : ({u, v} : Block13) ∉ EQQ := fun hE => by
          have : 1 ≤ ((EQQ \ R).filter fun e' => u ∈ e').card :=
            card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hE, hnotR⟩, mem_insert_self _ _⟩⟩
          have := (hU_tight u huU).2; omega
        exact hcov_Ext_er u huQ v hvQ huv hnotEQQ (fun h => (mem_sdiff.mp (mem_filter.mp huU).1).2 h.1)
      -- Each D ∈ Ext.erase b₂ covers at most 1 pair (u ∈ U, v ∈ Out) because (D ∩ Q).card = 2 whenever u ∈ D!
      have hprod_le5 : U.card * Out.card ≤ 5 := by
        let fpair : ↑(U ×ˢ Out) → Block13 := fun p =>
          (hpair_to_Ext p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose
        have hf_mem : ∀ p : ↑(U ×ˢ Out), fpair p ∈ Ext.erase b₂ := fun p =>
          (hpair_to_Ext p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose_spec.1
        have hf_inj : Function.Injective fpair := fun p₁ p₂ heq => by
          have hp1 := (hpair_to_Ext p₁.1.1 (mem_product.mp p₁.2).1 p₁.1.2 (mem_product.mp p₁.2).2).choose_spec
          have hp2 := (hpair_to_Ext p₂.1.1 (mem_product.mp p₂.2).1 p₂.1.2 (mem_product.mp p₂.2).2).choose_spec
          have hD2 : (fpair p₁ ∩ Q).card = 2 :=
            hExt_er_Q2 p₁.1.1 (hU_sub_Q (mem_product.mp p₁.2).1) (hU_tight p₁.1.1 (mem_product.mp p₁.2).1).1 (fpair p₁) hp1.1 hp1.2.1
          have hne1 : p₁.1.1 ≠ p₁.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p₁.2).2)).2 (h ▸ (mem_product.mp p₁.2).1)
          have hDQ_eq : fpair p₁ ∩ Q = {p₁.1.1, p₁.1.2} :=
            (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, hU_sub_Q (mem_product.mp p₁.2).1⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p₁.2).2)).1⟩)))
              (by rw [card_pair hne1, hD2])).symm
          have hu2_in : p₂.1.1 ∈ ({p₁.1.1, p₁.1.2} : Block13) :=
            hDQ_eq ▸ mem_inter.mpr ⟨heq ▸ hp2.2.1, hU_sub_Q (mem_product.mp p₂.2).1⟩
          have hv2_in : p₂.1.2 ∈ ({p₁.1.1, p₁.1.2} : Block13) :=
            hDQ_eq ▸ mem_inter.mpr ⟨heq ▸ hp2.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p₂.2).2)).1⟩
          have hu2_eq : p₂.1.1 = p₁.1.1 := by
            rcases (by simpa using hu2_in : p₂.1.1 = p₁.1.1 ∨ p₂.1.1 = p₁.1.2) with h | h
            · exact h
            · exact absurd (h ▸ (mem_product.mp p₂.2).1) (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p₁.2).2)).2
          have hv2_eq : p₂.1.2 = p₁.1.2 := by
            rcases (by simpa using hv2_in : p₂.1.2 = p₁.1.1 ∨ p₂.1.2 = p₁.1.2) with h | h
            · exact absurd (h ▸ (mem_product.mp p₁.2).1) (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p₂.2).2)).2
            · exact h
          exact Subtype.ext (Prod.ext hu2_eq.symm hv2_eq.symm)
        have hcard : (U ×ˢ Out).card ≤ (Ext.erase b₂).card := by
          calc (U ×ˢ Out).card = (Finset.univ : Finset ↑(U ×ˢ Out)).card := by rw [card_univ, Fintype.card_coe]
            _ = (Finset.univ.image fpair).card := (card_image_of_injective _ hf_inj).symm
            _ ≤ (Ext.erase b₂).card := card_le_card (image_subset_iff.mpr fun p _ => hf_mem p)
        rw [card_product] at hcard; omega
      have hU_le3 : U.card ≤ 3 := by
        have hsd := card_sdiff_add_card_inter Q b₂
        rw [inter_comm, hQ6] at hsd
        have hsub : U ⊆ Q \ b₂ := filter_subset _ _
        have := card_le_card hsub; omega
      have hU_pos : 1 ≤ U.card := card_pos.mpr hU_nonempty
      -- U.card * (5 - U.card) ≤ 5 with 1 ≤ U.card ≤ 3 forces U.card = 1!
      have hU1 : U.card = 1 := by
        rw [hOut_card] at hprod_le5
        rcases (show U.card = 1 ∨ U.card = 2 ∨ U.card = 3 by omega) with h | h | h
        · exact h
        · rw [h] at hprod_le5; omega
        · rw [h] at hprod_le5; omega
      -- If U.card = 1 (U = {x0}), then R can ONLY contain {q₁, x0}, so deg_R = 1 + 1 + 7 = 9 < 10!
      obtain ⟨x0, hx0eq⟩ := card_eq_one.mp hU1
      have hR_sub_sing : R ⊆ {{q₁, x0}} := fun e heR => by
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
        have heQ := (mem_filter.mp (hRE heR)).2.2
        have hxQ := heQ (hexy ▸ mem_insert_self _ _); have hyQ := heQ (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
        have hmem_in : ∀ w ∈ e, w = q₁ ∨ w = x0 := fun w hw => by
          by_cases hwb2 : w ∈ b₂
          · by_contra h; exact hno_b2_other e heR w hw (mem_erase.mpr ⟨fun hq => h (Or.inl hq), mem_inter.mpr ⟨hwb2, heQ hw⟩⟩)
          · exact Or.inr (mem_singleton.mp (hx0eq ▸ mem_filter.mpr ⟨mem_sdiff.mpr ⟨heQ hw, hwb2⟩, e, heR, hw⟩))
        have hx' := hmem_in x (hexy ▸ mem_insert_self _ _)
        have hy' := hmem_in y (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
        rw [mem_singleton, hexy]
        rcases hx' with h1 | h1 <;> rcases hy' with h2 | h2
        · exact absurd (h1.trans h2.symm) hxy
        · rw [h1, h2]
        · rw [h1, h2]; exact pair_comm x0 q₁
        · exact absurd (h1.trans h2.symm) hxy
      obtain ⟨e0, he0R⟩ := hRne
      have he0_eq : e0 = {q₁, x0} := mem_singleton.mp (hR_sub_sing he0R)
      have hR_eq : R = {{q₁, x0}} := eq_singleton_iff_unique_mem.mpr ⟨he0_eq ▸ he0R, fun e he => mem_singleton.mp (hR_sub_sing he)⟩
      have hx0ne : q₁ ≠ x0 := fun h => by
        have h2 := (mem_filter.mp (hRE he0R)).2.1
        rw [he0_eq, h, pair_eq_singleton, card_singleton] at h2; omega
      have h10 := hdeg_R_bound e0 he0R q₁ x0 he0_eq hx0ne
      have h7 := hForb_union_le7 q₁ x0
      have hd1 : (R.filter fun e' => q₁ ∈ e').card ≤ 1 := by rw [hR_eq]; exact (card_le_card (filter_subset _ _)).trans (by simp)
      have hd2 : (R.filter fun e' => x0 ∈ e').card ≤ 1 := by rw [hR_eq]; exact (card_le_card (filter_subset _ _)).trans (by simp)
      omega
    · -- CASE B: q₁ ∉ b₂!
      -- Every edge e = {u, v} ∈ R touching b₂ MUST have the other endpoint = q₁!
      have hb2_only_q1 : ∀ e ∈ R, ∀ u v, e = {u, v} → u ≠ v → u ∈ b₂ → v = q₁ := fun e heR u v heuv huv hub2 => by
        have heQ := (mem_filter.mp (hRE heR)).2.2
        have huQ := heQ (heuv ▸ mem_insert_self _ _)
        have hvQ := heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
        have h10 := hdeg_R_bound e heR u v heuv huv
        have hu := hu_sum_le u huQ; have hv := hu_sum_le v hvQ
        have hun := card_union_le (Forb u) (Forb v)
        have huq : u ≠ q₁ := fun h => hq1b2 (h ▸ hub2)
        rw [if_pos hub2, if_neg huq] at hu
        by_contra hvq
        rw [if_neg hvq] at hv; omega
      -- Let S_b2 = (b₂ ∩ Q).filter (fun v => ({q₁, v} : Block13) ∈ R)!
      let S_b2 := (b₂ ∩ Q).filter fun v => ({q₁, v} : Block13) ∈ R
      -- Every v ∈ S_b2 has d_in(v) = 0, (EQQ \ R) at v = 0, |b₂ ∩ Q| = 3 (since ¬ b₂ ⊆ Q!), AND deg_R(q₁) = d_EQQ(q₁)!
      have hSb2_tight : ∀ v ∈ S_b2,
          (Ext.filter fun b => v ∈ b ∧ b ⊆ Q).card = 0 ∧
          ((EQQ \ R).filter fun e' => v ∈ e').card = 0 ∧
          (Ext.filter fun b => q₁ ∈ b ∧ b ⊆ Q).card = 0 ∧
          ((EQQ \ R).filter fun e' => q₁ ∈ e').card = 0 ∧
          (b₂ ∩ Q).card = 3 := fun v hv => by
        have hvQ := (mem_inter.mp (mem_filter.mp hv).1).2
        have hvb2 := (mem_inter.mp (mem_filter.mp hv).1).1
        have heR : ({q₁, v} : Block13) ∈ R := (mem_filter.mp hv).2
        have hvq : v ≠ q₁ := fun h => hq1b2 (h ▸ hvb2)
        have h10 := hdeg_R_bound {q₁, v} heR q₁ v rfl hvq.symm
        have hq := hu_sum_le q₁ hq1Q; have hvu := hu_sum_le v hvQ
        have hun := card_union_le (Forb q₁) (Forb v)
        rw [if_neg hq1b2, if_pos rfl] at hq
        rw [if_pos hvb2, if_neg hvq] at hvu
        have hdin_v0 : (Ext.filter fun b => v ∈ b ∧ b ⊆ Q).card = 0 := by omega
        have hb2_notQ : ¬ b₂ ⊆ Q := fun hsq => by
          have : 1 ≤ (Ext.filter fun b => v ∈ b ∧ b ⊆ Q).card := card_pos.mpr ⟨b₂, mem_filter.mpr ⟨hb2E, hvb2, hsq⟩⟩
          omega
        have hb2Q3 : (b₂ ∩ Q).card = 3 := by
          obtain ⟨f, hfb2, hfnQ⟩ := Finset.not_subset.mp hb2_notQ
          have hsub : b₂ ∩ Q ⊆ b₂.erase f := fun x hx =>
            mem_erase.mpr ⟨fun h => hfnQ (h ▸ (mem_inter.mp hx).2), (mem_inter.mp hx).1⟩
          have hle := (card_le_card hsub).trans (by rw [card_erase_of_mem hfb2, hb2c])
          omega
        exact ⟨hdin_v0, by omega, by omega, by omega, hb2Q3⟩
      -- Let W2 = (Q \ b₂).erase q₁! (size ≤ 2; = 2 when |b₂ ∩ Q| = 3)
      let W2 := (Q \ b₂).erase q₁
      have hW2_card_le2 : W2.card ≤ 2 := by
        have hsd := card_sdiff_add_card_inter Q b₂
        rw [inter_comm, hQ6] at hsd
        rw [card_erase_of_mem (mem_sdiff.mpr ⟨hq1Q, hq1b2⟩)]; omega
      -- Split on S_b2.card = 0 vs S_b2.Nonempty!
      by_cases hSb2_emp : S_b2 = ∅
      · -- Subcase B0: S_b2 = ∅! NO edge of R touches b₂, so R ⊆ pairs inside Q \ b₂ (size ≤ 3)!
        have hR_in_Qnb2 : ∀ e ∈ R, e ⊆ Q \ b₂ := fun e heR w hw => by
          have heQ := (mem_filter.mp (hRE heR)).2.2
          refine mem_sdiff.mpr ⟨heQ hw, fun hwb2 => ?_⟩
          obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
          rcases (by simpa [hexy] using hw : w = x ∨ w = y) with rfl | rfl
          · have hyq := hb2_only_q1 e heR w y hexy hxy hwb2
            rw [hyq] at hexy
            have hmem : w ∈ S_b2 := mem_filter.mpr ⟨mem_inter.mpr ⟨hwb2, heQ hw⟩, (hexy.trans (pair_comm w q₁)) ▸ heR⟩
            exact notMem_empty w (hSb2_emp ▸ hmem)
          · have hxq := hb2_only_q1 e heR w x (hexy.trans (pair_comm x w)) hxy.symm hwb2
            rw [hxq] at hexy
            have hmem : w ∈ S_b2 := mem_filter.mpr ⟨mem_inter.mpr ⟨hwb2, heQ hw⟩, hexy ▸ heR⟩
            exact notMem_empty w (hSb2_emp ▸ hmem)
        -- No edge of R can lie inside W2 (size ≤ 2): else both endpoints need ≥ 3 blocks of Ext.erase b₂ to b₂ ∩ Q -> 6 > 5!
        have hno_in_W2 : ∀ e ∈ R, q₁ ∈ e := fun e heR => by
          by_contra hq1ne
          obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
          have hesub := hR_in_Qnb2 e heR
          have hxQ := (mem_sdiff.mp (hesub (hexy ▸ mem_insert_self _ _))).1
          have hyQ := (mem_sdiff.mp (hesub (hexy ▸ mem_insert_of_mem (mem_singleton_self _)))).1
          have hxnb2 := (mem_sdiff.mp (hesub (hexy ▸ mem_insert_self _ _))).2
          have hynb2 := (mem_sdiff.mp (hesub (hexy ▸ mem_insert_of_mem (mem_singleton_self _)))).2
          have hxq : x ≠ q₁ := fun h => hq1ne (hexy ▸ h ▸ mem_insert_self _ _)
          have hyq : y ≠ q₁ := fun h => hq1ne (hexy ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
          have h10 := hdeg_R_bound e heR x y hexy hxy
          have hux := hu_sum_le x hxQ; have huy := hu_sum_le y hyQ
          have hun := card_union_le (Forb x) (Forb y)
          rw [if_neg hxnb2, if_neg hxq] at hux
          rw [if_neg hynb2, if_neg hyq] at huy
          have hdin_x0 : (Ext.filter fun b => x ∈ b ∧ b ⊆ Q).card = 0 := by omega
          have hdin_y0 : (Ext.filter fun b => y ∈ b ∧ b ⊆ Q).card = 0 := by omega
          have hno_ex_x : ((EQQ \ R).filter fun e' => x ∈ e').card = 0 := by omega
          have hno_ex_y : ((EQQ \ R).filter fun e' => y ∈ e').card = 0 := by omega
          -- Each pair (u ∈ {x, y}, v ∈ b₂ ∩ Q) maps injectively into Ext.erase b₂ (card ≥ 2 * 3 = 6 > 5)!
          have hpair_xy : ∀ u ∈ ({x, y} : Block13), ∀ v ∈ b₂ ∩ Q, ∃ D ∈ Ext.erase b₂, u ∈ D ∧ v ∈ D := fun u hu v hv => by
            have hvQ := (mem_inter.mp hv).2; have hvb2 := (mem_inter.mp hv).1
            have hu_or : u = x ∨ u = y := by simpa using hu
            have huQ : u ∈ Q := by rcases hu_or with rfl | rfl <;> assumption
            have hunb2 : u ∉ b₂ := by rcases hu_or with rfl | rfl <;> assumption
            have huv : u ≠ v := fun h => hunb2 (h ▸ hvb2)
            have hnotR : ({u, v} : Block13) ∉ R := fun hR => (mem_sdiff.mp (hR_in_Qnb2 {u, v} hR (mem_insert_of_mem (mem_singleton_self _)))).2 hvb2
            have hnotEQQ : ({u, v} : Block13) ∉ EQQ := fun hE => by
              have hpos : 1 ≤ ((EQQ \ R).filter fun e' => u ∈ e').card :=
                card_pos.mpr ⟨{u, v}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hE, hnotR⟩, mem_insert_self _ _⟩⟩
              rcases hu_or with rfl | rfl <;> omega
            exact hcov_Ext_er u huQ v hvQ huv hnotEQQ (fun h => hunb2 h.1)
          let fp : ↑(({x, y} : Block13) ×ˢ (b₂ ∩ Q)) → Block13 := fun p =>
            (hpair_xy p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose
          have hfp_inj : Function.Injective fp := fun p₁ p₂ heq => by
            have hp1 := (hpair_xy p₁.1.1 (mem_product.mp p₁.2).1 p₁.1.2 (mem_product.mp p₁.2).2).choose_spec
            have hp2 := (hpair_xy p₂.1.1 (mem_product.mp p₂.2).1 p₂.1.2 (mem_product.mp p₂.2).2).choose_spec
            have hu1_or : p₁.1.1 = x ∨ p₁.1.1 = y := by simpa using (mem_product.mp p₁.2).1
            have hu1Q : p₁.1.1 ∈ Q := by rcases hu1_or with h | h <;> rw [h] <;> assumption
            have hdin1 : (Ext.filter fun b => p₁.1.1 ∈ b ∧ b ⊆ Q).card = 0 := by rcases hu1_or with h | h <;> rw [h] <;> assumption
            have hD2 := hExt_er_Q2 p₁.1.1 hu1Q hdin1 (fp p₁) hp1.1 hp1.2.1
            have hne1 : p₁.1.1 ≠ p₁.1.2 := fun h => by
              have hvb := (mem_inter.mp (mem_product.mp p₁.2).2).1
              rcases hu1_or with h1 | h1
              · rw [h1] at h; exact hxnb2 (h ▸ hvb)
              · rw [h1] at h; exact hynb2 (h ▸ hvb)
            have hDQ : fp p₁ ∩ Q = {p₁.1.1, p₁.1.2} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, hu1Q⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_inter.mp (mem_product.mp p₁.2).2).2⟩)))
              (by rw [card_pair hne1, hD2])).symm
            have hu2_or : p₂.1.1 = x ∨ p₂.1.1 = y := by simpa using (mem_product.mp p₂.2).1
            have hu2Q : p₂.1.1 ∈ Q := by rcases hu2_or with h | h <;> rw [h] <;> assumption
            have hu2_in : p₂.1.1 ∈ ({p₁.1.1, p₁.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.1, hu2Q⟩
            have hv2_in : p₂.1.2 ∈ ({p₁.1.1, p₁.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.2, (mem_inter.mp (mem_product.mp p₂.2).2).2⟩
            have hu2_eq : p₂.1.1 = p₁.1.1 := by
              rcases (by simpa using hu2_in : p₂.1.1 = p₁.1.1 ∨ p₂.1.1 = p₁.1.2) with h | h
              · exact h
              · exfalso; have hvb := (mem_inter.mp (mem_product.mp p₁.2).2).1
                rcases hu2_or with h2 | h2
                · rw [h2] at h; exact hxnb2 (h ▸ hvb)
                · rw [h2] at h; exact hynb2 (h ▸ hvb)
            have hv2_eq : p₂.1.2 = p₁.1.2 := by
              rcases (by simpa using hv2_in : p₂.1.2 = p₁.1.1 ∨ p₂.1.2 = p₁.1.2) with h | h
              · exfalso; have hvb := (mem_inter.mp (mem_product.mp p₂.2).2).1
                rcases hu1_or with h1 | h1
                · rw [h1] at h; exact hxnb2 (h ▸ hvb)
                · rw [h1] at h; exact hynb2 (h ▸ hvb)
              · exact h
            exact Subtype.ext (Prod.ext hu2_eq.symm hv2_eq.symm)
          have hcard : (({x, y} : Block13) ×ˢ (b₂ ∩ Q)).card ≤ (Ext.erase b₂).card := by
            calc _ = (Finset.univ : Finset ↑(({x, y} : Block13) ×ˢ (b₂ ∩ Q))).card := by rw [card_univ, Fintype.card_coe]
              _ = (Finset.univ.image fp).card := (card_image_of_injective _ hfp_inj).symm
              _ ≤ (Ext.erase b₂).card := card_le_card (image_subset_iff.mpr fun p _ => (hpair_xy _ (mem_product.mp p.2).1 _ (mem_product.mp p.2).2).choose_spec.1)
          rw [card_product, card_pair hxy] at hcard; omega
        -- So R is a star at q₁ into W2 (size ≤ 2)! Pick any e0 = {q₁, w} ∈ R: deg_R(q₁) ≤ 2, deg_R(w) = 1, |Forb(q₁) ∪ Forb(w)| ≤ 6 -> 2 + 1 + 6 = 9 < 10!
        obtain ⟨e0, he0R⟩ := hRne
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE he0R)).2.1
        have hq1e0 := hno_in_W2 e0 he0R
        have hor : ∃ w, e0 = {q₁, w} ∧ q₁ ≠ w ∧ w ∈ W2 := by
          rcases (by simpa [hexy] using hq1e0 : q₁ = x ∨ q₁ = y) with rfl | rfl
          · exact ⟨y, hexy, hxy, mem_erase.mpr ⟨hxy.symm, hR_in_Qnb2 e0 he0R (hexy ▸ mem_insert_of_mem (mem_singleton_self _))⟩⟩
          · exact ⟨x, hexy.trans (pair_comm x q₁), hxy.symm, mem_erase.mpr ⟨hxy, hR_in_Qnb2 e0 he0R (hexy ▸ mem_insert_self _ _)⟩⟩
        obtain ⟨w, he0w, hq1w, hwW2⟩ := hor
        have h10 := hdeg_R_bound e0 he0R q₁ w he0w hq1w
        have hR_le2 : R.card ≤ 2 := by
          have hsub : R ⊆ W2.image fun z => ({q₁, z} : Block13) := fun e he => by
            obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (mem_filter.mp (hRE he)).2.1
            rcases (by simpa [heab] using hno_in_W2 e he : q₁ = a ∨ q₁ = b) with rfl | rfl
            · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hR_in_Qnb2 e he (heab ▸ mem_insert_of_mem (mem_singleton_self _))⟩, heab.symm⟩
            · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, hR_in_Qnb2 e he (heab ▸ mem_insert_self _ _)⟩, (heab.trans (pair_comm a q₁)).symm⟩
          exact (card_le_card hsub).trans (card_image_le.trans hW2_card_le2)
        have hdq1_le2 : (R.filter fun e' => q₁ ∈ e').card ≤ 2 := (card_le_card (filter_subset _ _)).trans hR_le2
        have hdw_le1 : (R.filter fun e' => w ∈ e').card ≤ 1 := by
          have hsub : R.filter (fun e' => w ∈ e') ⊆ {e0} := fun e' he' => by
            rw [mem_singleton]
            have he'R := (mem_filter.mp he').1
            have hwe' := (mem_filter.mp he').2
            have hq1e' := hno_in_W2 e' he'R
            have he'2 := (mem_filter.mp (hRE he'R)).2.1
            have heq : e' = {q₁, w} := (eq_of_subset_of_card_le
              (insert_subset hq1e' (singleton_subset_iff.mpr hwe')) (by rw [card_pair hq1w, he'2])).symm
            exact heq.trans he0w.symm
          exact (card_le_card hsub).trans (by simp)
        -- Neither q₁ nor w is in b₂, so Forb q₁ ∪ Forb w ⊆ {c8 b₁} ∪ image of (Ext.erase b₂) -> card ≤ 6!
        have hF_le6 : (Forb q₁ ∪ Forb w).card ≤ 6 := by
          let img := (Ext.erase b₂).attach.image fun b => c8 ⟨b.1, (mem_sdiff.mp (mem_of_mem_erase b.2)).1⟩
          have hsub : Forb q₁ ∪ Forb w ⊆ insert (c8 ⟨b₁, hCL hb1C⟩) img := fun c hc => by
            have hmemS : q₁ ∈ S c ∨ w ∈ S c := by
              rcases mem_union.mp hc with h | h
              · exact Or.inl (mem_filter.mp h).2
              · exact Or.inr (mem_filter.mp h).2
            rcases hmemS with hq | hw
            · obtain ⟨b, hbF, hqb⟩ := mem_biUnion.mp hq
              obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
              by_cases hBC : b ∈ C
              · have := (hC_hit_Q b hBC q₁ hq1Q hqb).1; subst this; exact mem_insert.mpr (Or.inl hcb.symm)
              · have hne2 : b ≠ b₂ := fun h => hq1b2 (h ▸ hqb)
                exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hne2, mem_sdiff.mpr ⟨hbL3, hBC⟩⟩⟩, mem_attach _ _, hcb⟩))
            · obtain ⟨b, hbF, hwb⟩ := mem_biUnion.mp hw
              obtain ⟨hbL3, _, hcb⟩ := mem_filter.mp hbF
              have hwQ : w ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hwW2)).1
              have hwnb2 : w ∉ b₂ := (mem_sdiff.mp (mem_of_mem_erase hwW2)).2
              have hbnC : b ∉ C := fun hBC => hq1w (hC_hit_Q b hBC w hwQ hwb).2.symm
              have hne2 : b ≠ b₂ := fun h => hwnb2 (h ▸ hwb)
              exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨⟨b, mem_erase.mpr ⟨hne2, mem_sdiff.mpr ⟨hbL3, hbnC⟩⟩⟩, mem_attach _ _, hcb⟩))
          have himg : img.card ≤ (Ext.erase b₂).card := card_image_le.trans (by rw [card_attach])
          exact (card_le_card hsub).trans ((card_insert_le _ _).trans (by omega))
        omega
      · -- Subcase B1: S_b2 is nonempty!
        obtain ⟨v_init, hv_init⟩ := nonempty_iff_ne_empty.mpr hSb2_emp
        have hb2Q3 : (b₂ ∩ Q).card = 3 := (hSb2_tight v_init hv_init).2.2.2.2
        have hW2_card : W2.card = 2 := by
          have hsd := card_sdiff_add_card_inter Q b₂
          rw [inter_comm, hQ6, hb2Q3] at hsd
          rw [card_erase_of_mem (mem_sdiff.mpr ⟨hq1Q, hq1b2⟩)]; omega
        -- Every pair (v ∈ S_b2, w ∈ W2) AND every pair (q₁, v' ∈ (b₂ ∩ Q) \ S_b2) gives a DISTINCT block of Ext.erase b₂!
        have hpair_Sb2_W2 : ∀ v ∈ S_b2, ∀ w ∈ W2, ∃ D ∈ Ext.erase b₂, v ∈ D ∧ w ∈ D := fun v hv w hw => by
          have hvQ := (mem_inter.mp (mem_filter.mp hv).1).2; have hvb2 := (mem_inter.mp (mem_filter.mp hv).1).1
          have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
          have hwq := (mem_erase.mp hw).1
          have hvw : v ≠ w := fun h => hwnb2 (h ▸ hvb2)
          have hnotR : ({v, w} : Block13) ∉ R := fun hR => hwq (hb2_only_q1 {v, w} hR v w rfl hvw hvb2)
          have hnotEQQ : ({v, w} : Block13) ∉ EQQ := fun hE => by
            have : 1 ≤ ((EQQ \ R).filter fun e' => v ∈ e').card :=
              card_pos.mpr ⟨{v, w}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hE, hnotR⟩, mem_insert_self _ _⟩⟩
            have := (hSb2_tight v hv).2.1; omega
          exact hcov_Ext_er v hvQ w hwQ hvw hnotEQQ (fun h => hwnb2 h.2)
        have hpair_q1_rem : ∀ v ∈ (b₂ ∩ Q) \ S_b2, ∃ D ∈ Ext.erase b₂, q₁ ∈ D ∧ v ∈ D := fun v hv => by
          have hvb2Q := (mem_sdiff.mp hv).1; have hvnS := (mem_sdiff.mp hv).2
          have hvQ := (mem_inter.mp hvb2Q).2; have hvb2 := (mem_inter.mp hvb2Q).1
          have hqv : q₁ ≠ v := fun h => hq1b2 (h ▸ hvb2)
          have hnotR : ({q₁, v} : Block13) ∉ R := fun hR => hvnS (mem_filter.mpr ⟨hvb2Q, hR⟩)
          have hnotEQQ : ({q₁, v} : Block13) ∉ EQQ := fun hE => by
            have : 1 ≤ ((EQQ \ R).filter fun e' => q₁ ∈ e').card :=
              card_pos.mpr ⟨{q₁, v}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hE, hnotR⟩, mem_insert_self _ _⟩⟩
            have := (hSb2_tight v_init hv_init).2.2.2.1; omega
          exact hcov_Ext_er q₁ hq1Q v hvQ hqv hnotEQQ (fun h => hq1b2 h.1)
        -- Build the two disjoint subsets of Ext.erase b₂!
        let D_SW : Finset Block13 := (S_b2 ×ˢ W2).attach.image fun p =>
          (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose
        let D_q1 : Finset Block13 := ((b₂ ∩ Q) \ S_b2).attach.image fun v =>
          (hpair_q1_rem v.1 v.2).choose
        have hD_SW_card : D_SW.card = 2 * S_b2.card := by
          have hinj : Function.Injective (fun p : ↑(S_b2 ×ˢ W2) =>
              (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose) := fun p₁ p₂ heq => by
            have hp1 := (hpair_Sb2_W2 p₁.1.1 (mem_product.mp p₁.2).1 p₁.1.2 (mem_product.mp p₁.2).2).choose_spec
            have hp2 := (hpair_Sb2_W2 p₂.1.1 (mem_product.mp p₂.2).1 p₂.1.2 (mem_product.mp p₂.2).2).choose_spec
            have hv1 := (mem_product.mp p₁.2).1; have hw1 := (mem_product.mp p₁.2).2
            have hv2 := (mem_product.mp p₂.2).1; have hw2 := (mem_product.mp p₂.2).2
            have hD2 := hExt_er_Q2 p₁.1.1 (mem_inter.mp (mem_filter.mp hv1).1).2 (hSb2_tight p₁.1.1 hv1).1 _ hp1.1 hp1.2.1
            have hne1 : p₁.1.1 ≠ p₁.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase hw1)).2 (h ▸ (mem_inter.mp (mem_filter.mp hv1).1).1)
            have hDQ : (hpair_Sb2_W2 p₁.1.1 hv1 p₁.1.2 hw1).choose ∩ Q = {p₁.1.1, p₁.1.2} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, (mem_inter.mp (mem_filter.mp hv1).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase hw1)).1⟩)))
              (by rw [card_pair hne1, hD2])).symm
            dsimp only at heq
            have hv2_in : p₂.1.1 ∈ ({p₁.1.1, p₁.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.1, (mem_inter.mp (mem_filter.mp hv2).1).2⟩
            have hw2_in : p₂.1.2 ∈ ({p₁.1.1, p₁.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.2, (mem_sdiff.mp (mem_of_mem_erase hw2)).1⟩
            have hv_eq : p₂.1.1 = p₁.1.1 := by
              rcases (by simpa using hv2_in : p₂.1.1 = p₁.1.1 ∨ p₂.1.1 = p₁.1.2) with h | h
              · exact h
              · exact absurd (h ▸ (mem_inter.mp (mem_filter.mp hv2).1).1) (mem_sdiff.mp (mem_of_mem_erase hw1)).2
            have hw_eq : p₂.1.2 = p₁.1.2 := by
              rcases (by simpa using hw2_in : p₂.1.2 = p₁.1.1 ∨ p₂.1.2 = p₁.1.2) with h | h
              · exact absurd (h ▸ (mem_inter.mp (mem_filter.mp hv1).1).1) (mem_sdiff.mp (mem_of_mem_erase hw2)).2
              · exact h
            exact Subtype.ext (Prod.ext hv_eq.symm hw_eq.symm)
          rw [card_image_of_injective _ hinj, card_attach, card_product, hW2_card, mul_comm]
        have hD_q1_card : D_q1.card = 3 - S_b2.card := by
          have hinj : Function.Injective (fun v : ↑((b₂ ∩ Q) \ S_b2) => (hpair_q1_rem v.1 v.2).choose) := fun v₁ v₂ heq => by
            have hp1 := (hpair_q1_rem v₁.1 v₁.2).choose_spec
            have hp2 := (hpair_q1_rem v₂.1 v₂.2).choose_spec
            have hD2 := hExt_er_Q2 q₁ hq1Q (hSb2_tight v_init hv_init).2.2.1 _ hp1.1 hp1.2.1
            have hne1 : q₁ ≠ v₁.1 := fun h => hq1b2 (h ▸ (mem_inter.mp (mem_sdiff.mp v₁.2).1).1)
            have hDQ : (hpair_q1_rem v₁.1 v₁.2).choose ∩ Q = {q₁, v₁.1} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, hq1Q⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_inter.mp (mem_sdiff.mp v₁.2).1).2⟩)))
              (by rw [card_pair hne1, hD2])).symm
            dsimp only at heq
            have hv2_in : v₂.1 ∈ ({q₁, v₁.1} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.2, (mem_inter.mp (mem_sdiff.mp v₂.2).1).2⟩
            rcases (by simpa using hv2_in : v₂.1 = q₁ ∨ v₂.1 = v₁.1) with h | h
            · exact absurd (h ▸ (mem_inter.mp (mem_sdiff.mp v₂.2).1).1) hq1b2
            · exact Subtype.ext h.symm
          rw [card_image_of_injective _ hinj, card_attach, card_sdiff_of_subset (filter_subset _ _), hb2Q3]
        have hD_disj : Disjoint D_SW D_q1 := disjoint_left.mpr fun D h1 h2 => by
          obtain ⟨p, _, rfl⟩ := mem_image.mp h1
          obtain ⟨v, _, heq⟩ := mem_image.mp h2
          have hp1 := (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose_spec
          have hp2 := (hpair_q1_rem v.1 v.2).choose_spec
          have hD2 := hExt_er_Q2 p.1.1 (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2 (hSb2_tight p.1.1 (mem_product.mp p.2).1).1 _ hp1.1 hp1.2.1
          have hne1 : p.1.1 ≠ p.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
          have hDQ : (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose ∩ Q = {p.1.1, p.1.2} := (eq_of_subset_of_card_le
            (insert_subset (mem_inter.mpr ⟨hp1.2.1, (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).1⟩)))
            (by rw [card_pair hne1, hD2])).symm
          have hq1_in : q₁ ∈ ({p.1.1, p.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hp2.2.1, hq1Q⟩
          rcases (by simpa using hq1_in : q₁ = p.1.1 ∨ q₁ = p.1.2) with h | h
          · exact hq1b2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
          · exact (mem_erase.mp (mem_product.mp p.2).2).1 h.symm
        have hD_sub : D_SW ∪ D_q1 ⊆ Ext.erase b₂ := union_subset
          (image_subset_iff.mpr fun p _ => (hpair_Sb2_W2 _ (mem_product.mp p.2).1 _ (mem_product.mp p.2).2).choose_spec.1)
          (image_subset_iff.mpr fun v _ => (hpair_q1_rem _ v.2).choose_spec.1)
        have hD_card : (D_SW ∪ D_q1).card = 3 + S_b2.card := by
          rw [card_union_of_disjoint hD_disj, hD_SW_card, hD_q1_card]
          have hle3 : S_b2.card ≤ 3 := (card_le_card (filter_subset _ _)).trans (le_of_eq hb2Q3)
          omega
        have hSb2_le2 : S_b2.card ≤ 2 := by
          have := (card_le_card hD_sub).trans hExt_er_le5; omega
        -- At most 5 - (3 + S_b2.card) = 2 - S_b2.card blocks remain in (Ext.erase b₂) \ (D_SW ∪ D_q1)!
        let RemExt := (Ext.erase b₂) \ (D_SW ∪ D_q1)
        have hRem_card : RemExt.card ≤ 2 - S_b2.card := by
          rw [card_sdiff_of_subset hD_sub, hD_card]; omega
        -- Note: every D ∈ D_SW ∪ D_q1 has D ∩ Q = {v, w} (with v ∈ S_b2) or {q₁, v'} (with v' ∈ (b₂ ∩ Q) \ S_b2),
        -- so NO block in D_SW ∪ D_q1 can cover {w, v'} (w ∈ W2, v' ∈ (b₂ ∩ Q) \ S_b2) or {w₁, w₂} (W2)!
        have hW2_two : ∃ w₁ w₂, w₁ ≠ w₂ ∧ W2 = {w₁, w₂} := card_eq_two.mp hW2_card
        obtain ⟨w₁, w₂, hw12, hW2_eq⟩ := hW2_two
        have hw1W2 : w₁ ∈ W2 := hW2_eq ▸ mem_insert_self _ _
        have hw2W2 : w₂ ∈ W2 := hW2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        have hw1Q : w₁ ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hw1W2)).1
        have hw2Q : w₂ ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hw2W2)).1
        have hw1nb2 : w₁ ∉ b₂ := (mem_sdiff.mp (mem_of_mem_erase hw1W2)).2
        have hw2nb2 : w₂ ∉ b₂ := (mem_sdiff.mp (mem_of_mem_erase hw2W2)).2
        have hw1q : w₁ ≠ q₁ := (mem_erase.mp hw1W2).1
        have hw2q : w₂ ≠ q₁ := (mem_erase.mp hw2W2).1
        have hD_not_w_v' : ∀ w ∈ W2, ∀ v' ∈ (b₂ ∩ Q) \ S_b2, ∀ D ∈ D_SW ∪ D_q1, ¬ (w ∈ D ∧ v' ∈ D) := fun w hw v' hv' D hD ⟨hwD, hv'D⟩ => by
          have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
          have hv'Q := (mem_inter.mp (mem_sdiff.mp hv').1).2; have hv'b2 := (mem_inter.mp (mem_sdiff.mp hv').1).1
          have hv'nS := (mem_sdiff.mp hv').2
          rcases mem_union.mp hD with h1 | h2
          · obtain ⟨p, _, rfl⟩ := mem_image.mp h1
            have hp1 := (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose_spec
            have hD2 := hExt_er_Q2 p.1.1 (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2 (hSb2_tight p.1.1 (mem_product.mp p.2).1).1 _ hp1.1 hp1.2.1
            have hne1 : p.1.1 ≠ p.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
            have hDQ : (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose ∩ Q = {p.1.1, p.1.2} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).1⟩)))
              (by rw [card_pair hne1, hD2])).symm
            have hv'_in : v' ∈ ({p.1.1, p.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨hv'D, hv'Q⟩
            rcases (by simpa using hv'_in : v' = p.1.1 ∨ v' = p.1.2) with h | h
            · exact hv'nS (h ▸ (mem_product.mp p.2).1)
            · exact (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).2 (h ▸ hv'b2)
          · obtain ⟨v, _, rfl⟩ := mem_image.mp h2
            have hp2 := (hpair_q1_rem v.1 v.2).choose_spec
            have hD2 := hExt_er_Q2 q₁ hq1Q (hSb2_tight v_init hv_init).2.2.1 _ hp2.1 hp2.2.1
            have hne1 : q₁ ≠ v.1 := fun h => hq1b2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)
            have hDQ : (hpair_q1_rem v.1 v.2).choose ∩ Q = {q₁, v.1} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp2.2.1, hq1Q⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2.2.2, (mem_inter.mp (mem_sdiff.mp v.2).1).2⟩)))
              (by rw [card_pair hne1, hD2])).symm
            have hw_in : w ∈ ({q₁, v.1} : Block13) := hDQ ▸ mem_inter.mpr ⟨hwD, hwQ⟩
            rcases (by simpa using hw_in : w = q₁ ∨ w = v.1) with h | h
            · exact (mem_erase.mp hw).1 h
            · exact hwnb2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)
        -- For every w ∈ W2, every pair {w, v'} (v' ∈ (b₂ ∩ Q) \ S_b2) is EITHER in EQQ \ R OR covered by RemExt!
        have hW2_ex_ge : ∀ w ∈ W2,
            ((b₂ ∩ Q) \ S_b2).card - RemExt.card ≤ ((EQQ \ R).filter fun e' => w ∈ e').card := fun w hw => by
          have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
          have hwq := (mem_erase.mp hw).1
          let E_wv := ((b₂ ∩ Q) \ S_b2).filter fun v' => ({w, v'} : Block13) ∈ EQQ \ R
          let C_wv := ((b₂ ∩ Q) \ S_b2).filter fun v' => ({w, v'} : Block13) ∉ EQQ \ R
          have hsp := card_filter_add_card_filter_not (s := (b₂ ∩ Q) \ S_b2) (p := fun v' => ({w, v'} : Block13) ∈ EQQ \ R)
          have hE_le : E_wv.card ≤ ((EQQ \ R).filter fun e' => w ∈ e').card := by
            have hsub : E_wv.image (fun v' => ({w, v'} : Block13)) ⊆ (EQQ \ R).filter fun e' => w ∈ e' :=
              image_subset_iff.mpr fun v' hv' => mem_filter.mpr ⟨(mem_filter.mp hv').2, mem_insert_self _ _⟩
            have hinj : Set.InjOn (fun v' => ({w, v'} : Block13)) E_wv := fun a ha b hb heq => by
              dsimp only at heq
              have hanw : a ≠ w := fun h => hwnb2 (h ▸ (mem_inter.mp (mem_sdiff.mp (mem_filter.mp ha).1).1).1)
              have hmem : a ∈ ({w, b} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases (by simpa using hmem : a = w ∨ a = b) with h | h
              · exact absurd h hanw
              · exact h
            rw [← card_image_of_injOn hinj]; exact card_le_card hsub
          have hC_le : C_wv.card ≤ RemExt.card := by
            have hex : ∀ v' ∈ C_wv, ∃ D ∈ RemExt, w ∈ D ∧ v' ∈ D := fun v' hv' => by
              have hv's := (mem_filter.mp hv').1; have hv'not := (mem_filter.mp hv').2
              have hv'Q := (mem_inter.mp (mem_sdiff.mp hv's).1).2; have hv'b2 := (mem_inter.mp (mem_sdiff.mp hv's).1).1
              have hne : w ≠ v' := fun h => hwnb2 (h ▸ hv'b2)
              have hnotR : ({w, v'} : Block13) ∉ R := fun hR => hwq (hb2_only_q1 {w, v'} hR v' w (pair_comm w v') hne.symm hv'b2)
              have hnotEQQ : ({w, v'} : Block13) ∉ EQQ := fun hE => hv'not (mem_sdiff.mpr ⟨hE, hnotR⟩)
              obtain ⟨D, hDE, hwD, hv'D⟩ := hcov_Ext_er w hwQ v' hv'Q hne hnotEQQ (fun h => hwnb2 h.1)
              exact ⟨D, mem_sdiff.mpr ⟨hDE, fun hDU => hD_not_w_v' w hw v' hv's D hDU ⟨hwD, hv'D⟩⟩, hwD, hv'D⟩
            let fC : ↑C_wv → Block13 := fun v' => (hex v'.1 v'.2).choose
            have hfC_inj : Function.Injective fC := fun a b heq => by
              by_contra hne
              have ha := (hex a.1 a.2).choose_spec; have hb := (hex b.1 b.2).choose_spec
              have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
              have hsub : ({a.1, b.1} : Block13) ⊆ fC a ∩ b₂ :=
                insert_subset (mem_inter.mpr ⟨ha.2.2, (mem_inter.mp (mem_sdiff.mp (mem_filter.mp a.2).1).1).1⟩)
                  (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hb.2.2, (mem_inter.mp (mem_sdiff.mp (mem_filter.mp b.2).1).1).1⟩))
              have hDne2 := (mem_erase.mp (mem_sdiff.mp ha.1).1).1
              have hDL := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp ha.1).1)).1).1
              have hle := (card_le_card hsub).trans (hlin (fC a) hDL b₂ hb2L hDne2)
              rw [card_pair hne_val] at hle; omega
            calc C_wv.card = (Finset.univ : Finset ↑C_wv).card := by rw [card_univ, Fintype.card_coe]
              _ = (Finset.univ.image fC).card := (card_image_of_injective _ hfC_inj).symm
              _ ≤ RemExt.card := card_le_card (image_subset_iff.mpr fun v' _ => (hex v'.1 v'.2).choose_spec.1)
          dsimp only [E_wv, C_wv] at hE_le hC_le hsp; omega
        -- In BOTH S_b2.card = 1 and S_b2.card = 2, ((b₂ ∩ Q) \ S_b2).card - RemExt.card ≥ 1!
        have hdiff_ge1 : 1 ≤ ((b₂ ∩ Q) \ S_b2).card - RemExt.card := by
          have h1 := hRem_card; have h2 := hSb2_le2
          have h3 : ((b₂ ∩ Q) \ S_b2).card = 3 - S_b2.card := by
            rw [card_sdiff_of_subset (filter_subset _ _), hb2Q3]
          omega
        -- Therefore {w₁, w₂} ∉ R (since both w₁, w₂ have ≥ 1 edge in EQQ \ R -> deg_R + |Forb| ≤ 4, 4 + 4 = 8 < 10)!
        have hw12_notR : ({w₁, w₂} : Block13) ∉ R := fun hR => by
          have h10 := hdeg_R_bound {w₁, w₂} hR w₁ w₂ rfl hw12
          have hu1 := hu_sum_le w₁ hw1Q; have hu2 := hu_sum_le w₂ hw2Q
          have hex1 := hdiff_ge1.trans (hW2_ex_ge w₁ hw1W2)
          have hex2 := hdiff_ge1.trans (hW2_ex_ge w₂ hw2W2)
          have hun := card_union_le (Forb w₁) (Forb w₂)
          rw [if_neg hw1nb2, if_neg hw1q] at hu1
          rw [if_neg hw2nb2, if_neg hw2q] at hu2
          omega
        -- Now prove NEITHER {q₁, w₁} NOR {q₁, w₂} can be in R!
        -- For w ∈ W2: either {w₁, w₂} ∈ EQQ \ R (giving +1 MORE edge in EQQ \ R -> total ≥ 2 -> 6 + 3 = 9 < 10!),
        -- OR {w₁, w₂} is covered by a block D_12 ∈ RemExt (leaving RemExt.card - 1 blocks for (b₂ ∩ Q) \ S_b2 -> ≥ 2 edges in EQQ \ R -> 6 + 3 = 9 < 10!)!
        have hW2_ex_ge2 : ∀ w ∈ W2, 2 ≤ ((EQQ \ R).filter fun e' => w ∈ e').card := fun w hw => by
          by_cases h12EQQ : ({w₁, w₂} : Block13) ∈ EQQ
          · have h12mem : ({w₁, w₂} : Block13) ∈ (EQQ \ R).filter fun e' => w ∈ e' :=
              mem_filter.mpr ⟨mem_sdiff.mpr ⟨h12EQQ, hw12_notR⟩, by rcases (by simpa [hW2_eq] using hw : w = w₁ ∨ w = w₂) with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)⟩
            -- Also at least 1 edge {w, v'} (v' ∈ (b₂ ∩ Q) \ S_b2) is in (EQQ \ R).filter (w ∈ ·), DISTINCT from {w₁, w₂}!
            have h1 := hdiff_ge1.trans (hW2_ex_ge w hw)
            -- Actually check directly: ∃ v' ∈ (b₂ ∩ Q) \ S_b2 with {w, v'} ∈ EQQ \ R!
            have hex_wv' : ∃ v' ∈ (b₂ ∩ Q) \ S_b2, ({w, v'} : Block13) ∈ EQQ \ R := by
              by_contra hall; push Not at hall
              -- Every v' ∈ (b₂ ∩ Q) \ S_b2 maps injectively into RemExt (same proof as hC_le), contradicting hdiff_ge1!
              have hle : ((b₂ ∩ Q) \ S_b2).card ≤ RemExt.card := by
                have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
                have hwq := (mem_erase.mp hw).1
                have hex : ∀ v' ∈ (b₂ ∩ Q) \ S_b2, ∃ D ∈ RemExt, w ∈ D ∧ v' ∈ D := fun v' hv' => by
                  have hv'Q := (mem_inter.mp (mem_sdiff.mp hv').1).2; have hv'b2 := (mem_inter.mp (mem_sdiff.mp hv').1).1
                  have hne : w ≠ v' := fun h => hwnb2 (h ▸ hv'b2)
                  have hnotR : ({w, v'} : Block13) ∉ R := fun hR => hwq (hb2_only_q1 {w, v'} hR v' w (pair_comm w v') hne.symm hv'b2)
                  have hnotEQQ : ({w, v'} : Block13) ∉ EQQ := fun hE => hall v' hv' (mem_sdiff.mpr ⟨hE, hnotR⟩)
                  obtain ⟨D, hDE, hwD, hv'D⟩ := hcov_Ext_er w hwQ v' hv'Q hne hnotEQQ (fun h => hwnb2 h.1)
                  exact ⟨D, mem_sdiff.mpr ⟨hDE, fun hDU => hD_not_w_v' w hw v' hv' D hDU ⟨hwD, hv'D⟩⟩, hwD, hv'D⟩
                let fC : ↑((b₂ ∩ Q) \ S_b2) → Block13 := fun v' => (hex v'.1 v'.2).choose
                have hfC_inj : Function.Injective fC := fun a b heq => by
                  by_contra hne
                  have ha := (hex a.1 a.2).choose_spec; have hb := (hex b.1 b.2).choose_spec
                  have hne_val : a.1 ≠ b.1 := fun h => hne (Subtype.ext h)
                  have hsub : ({a.1, b.1} : Block13) ⊆ fC a ∩ b₂ :=
                    insert_subset (mem_inter.mpr ⟨ha.2.2, (mem_inter.mp (mem_sdiff.mp a.2).1).1⟩)
                      (singleton_subset_iff.mpr (mem_inter.mpr ⟨heq ▸ hb.2.2, (mem_inter.mp (mem_sdiff.mp b.2).1).1⟩))
                  have hDne2 := (mem_erase.mp (mem_sdiff.mp ha.1).1).1
                  have hDL := (mem_filter.mp (mem_sdiff.mp (mem_of_mem_erase (mem_sdiff.mp ha.1).1)).1).1
                  have hle := (card_le_card hsub).trans (hlin (fC a) hDL b₂ hb2L hDne2)
                  rw [card_pair hne_val] at hle; omega
                calc ((b₂ ∩ Q) \ S_b2).card = (Finset.univ : Finset ↑((b₂ ∩ Q) \ S_b2)).card := by rw [card_univ, Fintype.card_coe]
                  _ = (Finset.univ.image fC).card := (card_image_of_injective _ hfC_inj).symm
                  _ ≤ RemExt.card := card_le_card (image_subset_iff.mpr fun v' _ => (hex v'.1 v'.2).choose_spec.1)
              omega
            obtain ⟨v', hv's, hv'mem⟩ := hex_wv'
            have hne_e : ({w₁, w₂} : Block13) ≠ {w, v'} := fun heq => by
              have hv'in : v' ∈ ({w₁, w₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
              have hv'b2 := (mem_inter.mp (mem_sdiff.mp hv's).1).1
              rcases (by simpa using hv'in : v' = w₁ ∨ v' = w₂) with h | h
              · exact hw1nb2 (h ▸ hv'b2)
              · exact hw2nb2 (h ▸ hv'b2)
            rw [← card_pair hne_e]
            exact card_le_card (insert_subset h12mem (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'mem, mem_insert_self _ _⟩)))
          · -- {w₁, w₂} ∉ EQQ! Covered by some D12 ∈ Ext.erase b₂!
            obtain ⟨D12, hD12E, hw1D12, hw2D12⟩ := hcov_Ext_er w₁ hw1Q w₂ hw2Q hw12 h12EQQ (fun h => hw1nb2 h.1)
            -- D12 ∉ D_SW ∪ D_q1 (since every D ∈ D_SW ∪ D_q1 has D ∩ Q containing a point of b₂ ∩ Q or q₁, and card 2!)
            have hD12_Rem : D12 ∈ RemExt := mem_sdiff.mpr ⟨hD12E, fun hDU => by
              rcases mem_union.mp hDU with h1 | h2
              · obtain ⟨p, _, rfl⟩ := mem_image.mp h1
                have hp1 := (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose_spec
                have hD2 := hExt_er_Q2 p.1.1 (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2 (hSb2_tight p.1.1 (mem_product.mp p.2).1).1 _ hp1.1 hp1.2.1
                have hne1 : p.1.1 ≠ p.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
                have hDQ : (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose ∩ Q = {p.1.1, p.1.2} := (eq_of_subset_of_card_le
                  (insert_subset (mem_inter.mpr ⟨hp1.2.1, (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).1⟩)))
                  (by rw [card_pair hne1, hD2])).symm
                have hw1_in : w₁ ∈ ({p.1.1, p.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨hw1D12, hw1Q⟩
                have hw2_in : w₂ ∈ ({p.1.1, p.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨hw2D12, hw2Q⟩
                have h1p : w₁ = p.1.2 := by
                  rcases (by simpa using hw1_in : w₁ = p.1.1 ∨ w₁ = p.1.2) with h | h
                  · exact absurd (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1) hw1nb2
                  · exact h
                have h2p : w₂ = p.1.2 := by
                  rcases (by simpa using hw2_in : w₂ = p.1.1 ∨ w₂ = p.1.2) with h | h
                  · exact absurd (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1) hw2nb2
                  · exact h
                exact hw12 (h1p.trans h2p.symm)
              · obtain ⟨v, _, rfl⟩ := mem_image.mp h2
                have hp2 := (hpair_q1_rem v.1 v.2).choose_spec
                have hD2 := hExt_er_Q2 q₁ hq1Q (hSb2_tight v_init hv_init).2.2.1 _ hp2.1 hp2.2.1
                have hne1 : q₁ ≠ v.1 := fun h => hq1b2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)
                have hDQ : (hpair_q1_rem v.1 v.2).choose ∩ Q = {q₁, v.1} := (eq_of_subset_of_card_le
                  (insert_subset (mem_inter.mpr ⟨hp2.2.1, hq1Q⟩)
                    (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2.2.2, (mem_inter.mp (mem_sdiff.mp v.2).1).2⟩)))
                  (by rw [card_pair hne1, hD2])).symm
                have hw1_in : w₁ ∈ ({q₁, v.1} : Block13) := hDQ ▸ mem_inter.mpr ⟨hw1D12, hw1Q⟩
                rcases (by simpa using hw1_in : w₁ = q₁ ∨ w₁ = v.1) with h | h
                · exact hw1q h
                · exact hw1nb2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)⟩
            -- Since D12 ∈ RemExt, RemExt.card ≥ 1, so S_b2.card = 1 and RemExt = {D12} (card 1)!
            -- And D12.card = 3, contains w₁, w₂: so D12 can hit b₂ in AT MOST ONE point!
            -- Wait: if D12 hits b₂ in v' ∈ (b₂ ∩ Q) \ S_b2, then D12 ⊆ Q (so d_in(w) ≥ 1, giving +1 to hu_sum_le! Wait: we want ≥ 2 edges in EQQ \ R OR d_in(w) ≥ 1!).
            -- Even simpler: D12.card = 3 contains w₁, w₂, so D12 can cover AT MOST 1 point of (b₂ ∩ Q) \ S_b2 (which has card 2)!
            -- Wait: if D12 covers 0 points of (b₂ ∩ Q) \ S_b2, then BOTH v' ∈ (b₂ ∩ Q) \ S_b2 give edges {w, v'} ∈ EQQ \ R (2 edges!).
            -- If D12 covers 1 point v' of (b₂ ∩ Q) \ S_b2, then D12 = {w₁, w₂, v'} ⊆ Q (so d_in(w) ≥ 1 AND the OTHER v'' gives 1 edge {w, v''} ∈ EQQ \ R -> d_in(w) + |(EQQ \ R) at w| ≥ 2!).
            -- Let's return `2 ≤ (Ext.filter (fun b => w ∈ b ∧ b ⊆ Q)).card + ((EQQ \ R).filter fun e' => w ∈ e').card` directly!
            -- Wait: here our goal is `2 ≤ ((EQQ \ R)...).card`, so let's handle `d_in + EQQ \ R` in the caller instead!
            exfalso
            have hSb2_1 : S_b2.card = 1 := by
              have h1 : 1 ≤ RemExt.card := card_pos.mpr ⟨D12, hD12_Rem⟩
              have hpos : 1 ≤ S_b2.card := card_pos.mpr ⟨v_init, hv_init⟩
              omega
            have hRem1 : RemExt.card = 1 := by
              have h1 : 1 ≤ RemExt.card := card_pos.mpr ⟨D12, hD12_Rem⟩
              have h2 := hRem_card; omega
            have hRem_eq : RemExt = {D12} := eq_singleton_iff_unique_mem.mpr ⟨hD12_Rem, fun D hD => by
              by_contra hne
              have h2 : 2 ≤ RemExt.card := by rw [← card_pair hne]; exact card_le_card (insert_subset hD (singleton_subset_iff.mpr hD12_Rem))
              omega⟩
            -- Now prove {q₁, w₁}, {q₁, w₂} ∉ R directly, and get contradiction with S_b2.card = 1!
            have hq1_w_notR : ∀ u ∈ W2, ({q₁, u} : Block13) ∉ R := fun u hu hR => by
              have huQ := (mem_sdiff.mp (mem_of_mem_erase hu)).1; have hunb2 := (mem_sdiff.mp (mem_of_mem_erase hu)).2
              have huq := (mem_erase.mp hu).1
              have h10 := hdeg_R_bound {q₁, u} hR q₁ u rfl huq.symm
              have hq := hu_sum_le q₁ hq1Q; have huu := hu_sum_le u huQ
              have hun := card_union_le (Forb q₁) (Forb u)
              rw [if_neg hq1b2, if_pos rfl] at hq
              rw [if_neg hunb2, if_neg huq] at huu
              have hsum_u_le1 : (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card + ((EQQ \ R).filter fun e' => u ∈ e').card ≤ 1 := by omega
              have huD12 : u ∈ D12 := by rcases (by simpa [hW2_eq] using hu : u = w₁ ∨ u = w₂) with rfl | rfl <;> assumption
              have hD12_3 : D12.card = 3 := by
                have hDL3 := (mem_sdiff.mp (mem_of_mem_erase hD12E)).1
                have hDnC := (mem_sdiff.mp (mem_of_mem_erase hD12E)).2
                have hDne1 : D12 ≠ b₁ := fun h => hDnC (h ▸ hb1C)
                have hDne2 : D12 ≠ b₂ := (mem_erase.mp hD12E).1
                have := hb3 D12 (mem_filter.mp hDL3).1 hDne1 hDne2
                have := (mem_filter.mp hDL3).2; omega
              -- Split (b₂ ∩ Q) \ S_b2 into points in D12 (at most 1, and if 1 then D12 ⊆ Q!) and points outside D12 (each gives {u, v'} ∈ EQQ \ R)!
              let B_rem := (b₂ ∩ Q) \ S_b2
              have hBrem_card : B_rem.card = 2 := by
                dsimp only [B_rem]; rw [card_sdiff_of_subset (filter_subset _ _), hb2Q3, hSb2_1]
              have hin_le : (B_rem ∩ D12).card ≤ (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card := by
                by_cases hemp : (B_rem ∩ D12).Nonempty
                · obtain ⟨v0, hv0⟩ := hemp
                  have hv0B := (mem_inter.mp hv0).1; have hv0D := (mem_inter.mp hv0).2
                  have hv0Q := (mem_inter.mp (mem_sdiff.mp hv0B).1).2
                  have hv0b2 := (mem_inter.mp (mem_sdiff.mp hv0B).1).1
                  have hv0_ne1 : v0 ≠ w₁ := fun h => hw1nb2 (h ▸ hv0b2)
                  have hv0_ne2 : v0 ≠ w₂ := fun h => hw2nb2 (h ▸ hv0b2)
                  have hD12_eq : D12 = {v0, w₁, w₂} := (eq_of_subset_of_card_le
                    (insert_subset hv0D (insert_subset hw1D12 (singleton_subset_iff.mpr hw2D12)))
                    (by rw [card_insert_of_notMem (by simp [hv0_ne1, hv0_ne2]), card_pair hw12, hD12_3])).symm
                  have hD12_subQ : D12 ⊆ Q := by
                    rw [hD12_eq]; intro z hz
                    rcases (by simpa using hz : z = v0 ∨ z = w₁ ∨ z = w₂) with rfl | rfl | rfl <;> assumption
                  have hdin1 : 1 ≤ (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card :=
                    card_pos.mpr ⟨D12, mem_filter.mpr ⟨mem_of_mem_erase hD12E, huD12, hD12_subQ⟩⟩
                  have hcap1 : (B_rem ∩ D12).card ≤ 1 := by
                    have hsub : B_rem ∩ D12 ⊆ {v0} := fun z hz => by
                      rw [mem_singleton]
                      have hzb2 := (mem_inter.mp (mem_sdiff.mp (mem_inter.mp hz).1).1).1
                      have hzD : z ∈ ({v0, w₁, w₂} : Block13) := hD12_eq ▸ (mem_inter.mp hz).2
                      rcases (by simpa using hzD : z = v0 ∨ z = w₁ ∨ z = w₂) with h | h | h
                      · exact h
                      · exact absurd (h ▸ hzb2) hw1nb2
                      · exact absurd (h ▸ hzb2) hw2nb2
                    exact (card_le_card hsub).trans (by simp)
                  omega
                · rw [not_nonempty_iff_eq_empty] at hemp; rw [hemp, card_empty]; omega
              have hout_le : (B_rem \ D12).card ≤ ((EQQ \ R).filter fun e' => u ∈ e').card := by
                have hsub : (B_rem \ D12).image (fun v' => ({u, v'} : Block13)) ⊆ (EQQ \ R).filter fun e' => u ∈ e' :=
                  image_subset_iff.mpr fun v' hv' => by
                    have hv'B := (mem_sdiff.mp hv').1; have hv'nD := (mem_sdiff.mp hv').2
                    have hv'Q := (mem_inter.mp (mem_sdiff.mp hv'B).1).2; have hv'b2 := (mem_inter.mp (mem_sdiff.mp hv'B).1).1
                    have huv' : u ≠ v' := fun h => hunb2 (h ▸ hv'b2)
                    have hnotR : ({u, v'} : Block13) ∉ R := fun hR' => huq (hb2_only_q1 {u, v'} hR' v' u (pair_comm u v') huv'.symm hv'b2)
                    have hEQQ' : ({u, v'} : Block13) ∈ EQQ := by
                      by_contra hnotE
                      obtain ⟨D, hDE, huD, hv'D⟩ := hcov_Ext_er u huQ v' hv'Q huv' hnotE (fun h => hunb2 h.1)
                      have hDRem : D ∈ RemExt := mem_sdiff.mpr ⟨hDE, fun hDU => hD_not_w_v' u hu v' hv'B D hDU ⟨huD, hv'D⟩⟩
                      have hDeq : D = D12 := mem_singleton.mp (hRem_eq ▸ hDRem)
                      exact hv'nD (hDeq ▸ hv'D)
                    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hEQQ', hnotR⟩, mem_insert_self _ _⟩
                have hinj : Set.InjOn (fun v' => ({u, v'} : Block13)) (↑(B_rem \ D12) : Set (Fin 13)) := fun a ha b hb heq => by
                  dsimp only at heq
                  have hanu : a ≠ u := fun h => hunb2 (h ▸ (mem_inter.mp (mem_sdiff.mp (mem_sdiff.mp (mem_coe.mp ha)).1).1).1)
                  have hmem : a ∈ ({u, b} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
                  rcases (by simpa using hmem : a = u ∨ a = b) with h | h
                  · exact absurd h hanu
                  · exact h
                rw [← card_image_of_injOn hinj]; exact card_le_card hsub
              have hpart := card_sdiff_add_card_inter B_rem D12
              omega
            -- Since {w₁, w₂} ∉ R, {q₁, w₁} ∉ R, {q₁, w₂} ∉ R, and S_b2 = {v_init}, R = {{q₁, v_init}}!
            have hR_sing : R = {{q₁, v_init}} := by
              have hSb2_eq : S_b2 = {v_init} := eq_singleton_iff_unique_mem.mpr ⟨hv_init, fun v hv => by
                by_contra hne
                have h2 : 2 ≤ S_b2.card := by rw [← card_pair hne]; exact card_le_card (insert_subset hv (singleton_subset_iff.mpr hv_init))
                omega⟩
              refine eq_singleton_iff_unique_mem.mpr ⟨(mem_filter.mp hv_init).2, fun e heR => ?_⟩
              obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (hRE heR)).2.1
              have heQ := (mem_filter.mp (hRE heR)).2.2
              have hxQ := heQ (hexy ▸ mem_insert_self _ _); have hyQ := heQ (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
              by_cases hxb2 : x ∈ b₂
              · have hyq := hb2_only_q1 e heR x y hexy hxy hxb2; rw [hyq] at hexy
                have hxS : x ∈ S_b2 := mem_filter.mpr ⟨mem_inter.mpr ⟨hxb2, hxQ⟩, (hexy.trans (pair_comm x q₁)) ▸ heR⟩
                have hxeq : x = v_init := mem_singleton.mp (hSb2_eq ▸ hxS)
                rw [hexy, hxeq, pair_comm]
              · by_cases hyb2 : y ∈ b₂
                · have hxq := hb2_only_q1 e heR y x (hexy.trans (pair_comm x y)) hxy.symm hyb2; rw [hxq] at hexy
                  have hyS : y ∈ S_b2 := mem_filter.mpr ⟨mem_inter.mpr ⟨hyb2, hyQ⟩, hexy ▸ heR⟩
                  have hyeq : y = v_init := mem_singleton.mp (hSb2_eq ▸ hyS)
                  rw [hexy, hyeq]
                · by_cases hxq : x = q₁
                  · rw [hxq] at hexy hxy
                    have hyW2 : y ∈ W2 := mem_erase.mpr ⟨hxy.symm, mem_sdiff.mpr ⟨hyQ, hyb2⟩⟩
                    exact absurd (hexy ▸ heR) (hq1_w_notR y hyW2)
                  · by_cases hyq : y = q₁
                    · rw [hyq] at hexy hxy
                      have hxW2 : x ∈ W2 := mem_erase.mpr ⟨hxy, mem_sdiff.mpr ⟨hxQ, hxb2⟩⟩
                      exact absurd ((hexy.trans (pair_comm x q₁)) ▸ heR) (hq1_w_notR x hxW2)
                    · have hxW2 : x ∈ W2 := mem_erase.mpr ⟨hxq, mem_sdiff.mpr ⟨hxQ, hxb2⟩⟩
                      have hyW2 : y ∈ W2 := mem_erase.mpr ⟨hyq, mem_sdiff.mpr ⟨hyQ, hyb2⟩⟩
                      have h1 : x = w₁ ∨ x = w₂ := by simpa [hW2_eq] using hxW2
                      have h2 : y = w₁ ∨ y = w₂ := by simpa [hW2_eq] using hyW2
                      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                      · exact absurd (h1.trans h2.symm) hxy
                      · rw [h1, h2] at hexy; exact absurd (hexy ▸ heR) hw12_notR
                      · rw [h1, h2] at hexy; exact absurd ((hexy.trans (pair_comm w₂ w₁)) ▸ heR) hw12_notR
                      · exact absurd (h1.trans h2.symm) hxy
            have hvne : q₁ ≠ v_init := fun h => hq1b2 (h ▸ (mem_inter.mp (mem_filter.mp hv_init).1).1)
            have h10 := hdeg_R_bound {q₁, v_init} (mem_filter.mp hv_init).2 q₁ v_init rfl hvne
            have h7 := hForb_union_le7 q₁ v_init
            have hd1 : (R.filter fun e' => q₁ ∈ e').card ≤ 1 := by rw [hR_sing]; exact (card_le_card (filter_subset _ _)).trans (by simp)
            have hd2 : (R.filter fun e' => v_init ∈ e').card ≤ 1 := by rw [hR_sing]; exact (card_le_card (filter_subset _ _)).trans (by simp)
            omega
        -- Now {w₁, w₂} ∈ EQQ \ R AND every w ∈ W2 has ≥ 2 edges in EQQ \ R -> NEITHER {q₁, w₁} NOR {q₁, w₂} is in R!
        have hq1_w_notR : ∀ w ∈ W2, ({q₁, w} : Block13) ∉ R := fun w hw hR => by
          have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
          have hwq := (mem_erase.mp hw).1
          have h10 := hdeg_R_bound {q₁, w} hR q₁ w rfl hwq.symm
          have hq := hu_sum_le q₁ hq1Q; have hwu := hu_sum_le w hwQ
          have hex2 := hW2_ex_ge2 w hw
          have hun := card_union_le (Forb q₁) (Forb w)
          rw [if_neg hq1b2, if_pos rfl] at hq
          rw [if_neg hwnb2, if_neg hwq] at hwu
          omega
        -- Now {q₁, w₁} and {q₁, w₂} are NOT in R, AND ((EQQ \ R) at q₁) = 0 -> BOTH {q₁, w₁} and {q₁, w₂} MUST be in Ext.erase b₂ (and in RemExt!) -> RemExt.card ≥ 2!
        -- Contradiction since RemExt.card ≤ 2 - S_b2.card ≤ 1!
        have hq1_in_Rem : ∀ w ∈ W2, ∃ D ∈ RemExt, q₁ ∈ D ∧ w ∈ D := fun w hw => by
          have hwQ := (mem_sdiff.mp (mem_of_mem_erase hw)).1; have hwnb2 := (mem_sdiff.mp (mem_of_mem_erase hw)).2
          have hwq := (mem_erase.mp hw).1
          have hnotR := hq1_w_notR w hw
          have hnotEQQ : ({q₁, w} : Block13) ∉ EQQ := fun hE => by
            have : 1 ≤ ((EQQ \ R).filter fun e' => q₁ ∈ e').card :=
              card_pos.mpr ⟨{q₁, w}, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hE, hnotR⟩, mem_insert_self _ _⟩⟩
            have := (hSb2_tight v_init hv_init).2.2.2.1; omega
          obtain ⟨D, hDE, hq1D, hwD⟩ := hcov_Ext_er q₁ hq1Q w hwQ hwq.symm hnotEQQ (fun h => hq1b2 h.1)
          refine ⟨D, mem_sdiff.mpr ⟨hDE, fun hDU => ?_⟩, hq1D, hwD⟩
          rcases mem_union.mp hDU with h1 | h2
          · obtain ⟨p, _, rfl⟩ := mem_image.mp h1
            have hp1 := (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose_spec
            have hD2 := hExt_er_Q2 p.1.1 (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2 (hSb2_tight p.1.1 (mem_product.mp p.2).1).1 _ hp1.1 hp1.2.1
            have hne1 : p.1.1 ≠ p.1.2 := fun h => (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
            have hDQ : (hpair_Sb2_W2 p.1.1 (mem_product.mp p.2).1 p.1.2 (mem_product.mp p.2).2).choose ∩ Q = {p.1.1, p.1.2} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp1.2.1, (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp1.2.2, (mem_sdiff.mp (mem_of_mem_erase (mem_product.mp p.2).2)).1⟩)))
              (by rw [card_pair hne1, hD2])).symm
            have hq1_in : q₁ ∈ ({p.1.1, p.1.2} : Block13) := hDQ ▸ mem_inter.mpr ⟨hq1D, hq1Q⟩
            rcases (by simpa using hq1_in : q₁ = p.1.1 ∨ q₁ = p.1.2) with h | h
            · exact hq1b2 (h ▸ (mem_inter.mp (mem_filter.mp (mem_product.mp p.2).1).1).1)
            · exact (mem_erase.mp (mem_product.mp p.2).2).1 h.symm
          · obtain ⟨v, _, rfl⟩ := mem_image.mp h2
            have hp2 := (hpair_q1_rem v.1 v.2).choose_spec
            have hD2 := hExt_er_Q2 q₁ hq1Q (hSb2_tight v_init hv_init).2.2.1 _ hp2.1 hp2.2.1
            have hne1 : q₁ ≠ v.1 := fun h => hq1b2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)
            have hDQ : (hpair_q1_rem v.1 v.2).choose ∩ Q = {q₁, v.1} := (eq_of_subset_of_card_le
              (insert_subset (mem_inter.mpr ⟨hp2.2.1, hq1Q⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp2.2.2, (mem_inter.mp (mem_sdiff.mp v.2).1).2⟩)))
              (by rw [card_pair hne1, hD2])).symm
            have hw_in : w ∈ ({q₁, v.1} : Block13) := hDQ ▸ mem_inter.mpr ⟨hwD, hwQ⟩
            rcases (by simpa using hw_in : w = q₁ ∨ w = v.1) with h | h
            · exact hwq h
            · exact hwnb2 (h ▸ (mem_inter.mp (mem_sdiff.mp v.2).1).1)
        obtain ⟨D1, hD1R, hq1D1, hw1D1⟩ := hq1_in_Rem w₁ hw1W2
        obtain ⟨D2, hD2R, hq1D2, hw2D2⟩ := hq1_in_Rem w₂ hw2W2
        have hD12_ne : D1 ≠ D2 := fun heq => by
          have hD2 := hExt_er_Q2 q₁ hq1Q (hSb2_tight v_init hv_init).2.2.1 D1 (mem_sdiff.mp hD1R).1 hq1D1
          have hDQ : D1 ∩ Q = {q₁, w₁} := (eq_of_subset_of_card_le
            (insert_subset (mem_inter.mpr ⟨hq1D1, hq1Q⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hw1D1, hw1Q⟩)))
            (by rw [card_pair hw1q.symm, hD2])).symm
          have hw2_in : w₂ ∈ ({q₁, w₁} : Block13) := hDQ ▸ mem_inter.mpr ⟨heq ▸ hw2D2, hw2Q⟩
          rcases (by simpa using hw2_in : w₂ = q₁ ∨ w₂ = w₁) with h | h
          · exact hw2q h
          · exact hw12 h.symm
        have hRem_ge2 : 2 ≤ RemExt.card := by
          rw [← card_pair hD12_ne]; exact card_le_card (insert_subset hD1R (singleton_subset_iff.mpr hD2R))
        have hpos : 1 ≤ S_b2.card := card_pos.mpr ⟨v_init, hv_init⟩
        omega)
  exact ⟨col, fun e he => (mem_filter.mp (hcolL e he)).2, hcolP⟩

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro L L3 hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 F hF7 hBF3 hDF1 hb1C hb2nC c3
  exact eqq_color_k4_1 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2nC c3

end
