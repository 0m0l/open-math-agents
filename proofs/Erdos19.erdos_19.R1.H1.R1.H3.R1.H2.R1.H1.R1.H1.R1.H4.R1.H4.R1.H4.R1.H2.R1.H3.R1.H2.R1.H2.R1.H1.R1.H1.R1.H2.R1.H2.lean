import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2` (`k_4 = 2` Case 1 / Hall-fail Stage 1 `EQQ` `Fin 8`-coloring)
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Pure 4-vertex list-edge-coloring lemma for `K_3, paw, C_4, K_4 - e, K_4` in `Fin 8`:
if `W` has size 4, every `w ∈ W` has `deg_EW(w) + 3 ≤ |avail w|` in `Fin 8`, and at least 3 vertices
of `W` have `deg_EW(w) ≥ 2`, then `EW` admits a proper edge-coloring `colW` with `colW e ∈ avail w`
for all `e ∈ EW, w ∈ e`. -/
lemma color_K4_of_ge_deg_add_3 (W : Block13) (hW4 : W.card = 4)
    (EW : Finset Block13) (hEW2 : ∀ e ∈ EW, e.card = 2) (hEWsub : ∀ e ∈ EW, e ⊆ W)
    (avail : Fin 13 → Finset (Fin 8))
    (hav : ∀ w ∈ W, (EW.filter fun e => w ∈ e).card + 3 ≤ (avail w).card)
    (hhi3 : 3 ≤ (W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card).card) :
    ∃ colW : Block13 → Fin 8,
      (∀ e ∈ EW, ∀ w ∈ e, colW e ∈ avail w) ∧
      (∀ e₁ ∈ EW, ∀ e₂ ∈ EW, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → colW e₁ ≠ colW e₂) := by
  -- First prove the base case: every edge e ∈ EW has both endpoints in W_hi and deg = 2 (i.e. K_3 or C_4)!
  -- Actually prove by strong induction on EW.card, handling:
  -- (a) ∃ e0 ∈ EW such that deleting e0 keeps |W_hi'| ≥ 3 (covers K_4 -> K_4 - e -> C_4 and paw -> K_3!)
  -- (b) Otherwise EVERY e ∈ EW has deg = 2 on both endpoints -> EW is K_3 (card 3) or C_4 (card 4)!
  suffices h : ∀ n : ℕ, ∀ (E : Finset Block13) (av : Fin 13 → Finset (Fin 8)),
      E.card = n →
      (∀ e ∈ E, e.card = 2) → (∀ e ∈ E, e ⊆ W) →
      (∀ w ∈ W, (E.filter fun e => w ∈ e).card + 3 ≤ (av w).card) →
      3 ≤ (W.filter fun w => 2 ≤ (E.filter fun e => w ∈ e).card).card →
      ∃ colW : Block13 → Fin 8,
        (∀ e ∈ E, ∀ w ∈ e, colW e ∈ av w) ∧
        (∀ e₁ ∈ E, ∀ e₂ ∈ E, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → colW e₁ ≠ colW e₂) from
    h EW.card EW avail rfl hEW2 hEWsub hav hhi3
  intro n
  induction n with
  | zero =>
    intro E _ hE0 _ _ _ hhi
    have hEe : E = ∅ := card_eq_zero.mp hE0
    have h0 : (W.filter fun w => 2 ≤ (E.filter fun e => w ∈ e).card).card = 0 := by
      rw [hEe]; simp
    omega
  | succ n ih =>
    intro E av hEn hE2 hEsub havE hhiE
    -- Helper: |av u ∩ av v| ≥ deg(u) + deg(v) - 2 for u, v ∈ W!
    have hL_ge : ∀ u ∈ W, ∀ v ∈ W,
        (E.filter fun e => u ∈ e).card + (E.filter fun e => v ∈ e).card - 2 ≤ (av u ∩ av v).card := fun u hu v hv => by
      have h1 := havE u hu; have h2 := havE v hv
      have h3 := card_union_add_card_inter (av u) (av v)
      have h4 : (av u ∪ av v).card ≤ 8 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
      omega
    -- Check if there is a vertex w3 ∈ W with deg_E(w3) ≥ 3!
    by_cases hex3 : ∃ w3 ∈ W, 3 ≤ (E.filter fun e => w3 ∈ e).card
    · obtain ⟨w3, hw3W, hdeg3⟩ := hex3
      -- Pick an edge e0 ∈ E incident to w3 whose other endpoint u0 either has deg ≥ 3 or deg = 1!
      -- Wait: if w3 has deg = 3 in a 4-vertex graph, w3 is adjacent to ALL 3 other vertices of W!
      -- So either some other vertex has deg = 1 (paw!) -> pick {w3, w1} (deleting keeps all 3 vertices of deg ≥ 2!)
      -- OR all 3 other vertices have deg ≥ 2:
      --   if another vertex has deg = 3 (K_4 or K_4 - e!) -> pick {w3, w3'} (both drop from 3 to 2, so ALL 4 stay ≥ 2!)
      --   Wait: can w3 have deg = 3 and ALL 3 other vertices have deg = 2?!
      --   Sum of degrees = 3 + 2 + 2 + 2 = 9 (ODD!) -> IMPOSSIBLE!!
      have hsum_even : Even (∑ w ∈ W, (E.filter fun e => w ∈ e).card) := by
        have h2E : ∑ w ∈ W, (E.filter fun e => w ∈ e).card = 2 * E.card := by
          calc ∑ w ∈ W, (E.filter fun e => w ∈ e).card
              = ∑ w ∈ W, ∑ e ∈ E, if w ∈ e then 1 else 0 := sum_congr rfl fun w _ => by rw [card_filter]
            _ = ∑ e ∈ E, ∑ w ∈ W, if w ∈ e then 1 else 0 := sum_comm
            _ = ∑ e ∈ E, (e ∩ W).card := sum_congr rfl fun e _ => by
                rw [← card_filter, filter_mem_eq_inter, inter_comm]
            _ = ∑ _e ∈ E, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (hEsub e he), hE2 e he]
            _ = 2 * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
        rw [h2E]; exact ⟨E.card, by omega⟩
      have hdeg_le3 : ∀ w ∈ W, (E.filter fun e => w ∈ e).card ≤ 3 := fun w hw => by
        have hsub : E.filter (fun e => w ∈ e) ⊆ (W.erase w).image fun z => ({w, z} : Block13) := fun e he => by
          obtain ⟨heE, hwe⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hE2 e heE)
          rcases (by simpa [heab] using hwe : w = a ∨ w = b) with rfl | rfl
          · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hEsub e heE (heab ▸ mem_insert_of_mem (mem_singleton_self _))⟩, heab.symm⟩
          · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, hEsub e heE (heab ▸ mem_insert_self _ _)⟩, (heab.trans (pair_comm a w)).symm⟩
        exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_erase_of_mem hw, hW4]))
      have hw3_eq3 : (E.filter fun e => w3 ∈ e).card = 3 := by have := hdeg_le3 w3 hw3W; omega
      -- Every z ∈ W.erase w3 has {w3, z} ∈ E!
      have hw3_all : ∀ z ∈ W.erase w3, ({w3, z} : Block13) ∈ E := by
        let imgs := (W.erase w3).image fun z => ({w3, z} : Block13)
        have hsub : E.filter (fun e => w3 ∈ e) ⊆ imgs := fun e he => by
          obtain ⟨heE, hwe⟩ := mem_filter.mp he
          obtain ⟨a, b, hab, heab⟩ := card_eq_two.mp (hE2 e heE)
          rcases (by simpa [heab] using hwe : w3 = a ∨ w3 = b) with rfl | rfl
          · exact mem_image.mpr ⟨b, mem_erase.mpr ⟨hab.symm, hEsub e heE (heab ▸ mem_insert_of_mem (mem_singleton_self _))⟩, heab.symm⟩
          · exact mem_image.mpr ⟨a, mem_erase.mpr ⟨hab, hEsub e heE (heab ▸ mem_insert_self _ _)⟩, (heab.trans (pair_comm a w3)).symm⟩
        have heq : E.filter (fun e => w3 ∈ e) = imgs := eq_of_subset_of_card_le hsub (by
          have hcard_le : imgs.card ≤ 3 := card_image_le.trans (by rw [card_erase_of_mem hw3W, hW4])
          omega)
        intro z hz
        have hmem : ({w3, z} : Block13) ∈ imgs := mem_image_of_mem _ hz
        rw [← heq] at hmem
        exact (mem_filter.mp hmem).1
      -- There exists u0 ∈ W.erase w3 with deg_E(u0) ≠ 2 (otherwise sum of degrees = 3 + 2 + 2 + 2 = 9, odd)!
      have hex_u0 : ∃ u0 ∈ W.erase w3, (E.filter fun e => u0 ∈ e).card ≠ 2 := by
        by_contra hall; push Not at hall
        have hsum9 : ∑ w ∈ W, (E.filter fun e => w ∈ e).card = 9 := by
          rw [← add_sum_erase W _ hw3W, hw3_eq3, sum_congr rfl hall, sum_const, card_erase_of_mem hw3W, hW4, smul_eq_mul]
        obtain ⟨k, hk⟩ := hsum_even; omega
      obtain ⟨u0, hu0er, hu0ne2⟩ := hex_u0
      have hu0W : u0 ∈ W := mem_of_mem_erase hu0er
      have hu0ne : u0 ≠ w3 := (mem_erase.mp hu0er).1
      let e0 : Block13 := {w3, u0}
      have he0E : e0 ∈ E := hw3_all u0 hu0er
      have hu0_pos : 1 ≤ (E.filter fun e => u0 ∈ e).card :=
        card_pos.mpr ⟨e0, mem_filter.mpr ⟨he0E, mem_insert_of_mem (mem_singleton_self _)⟩⟩
      have hL0_pos : 1 ≤ (av w3 ∩ av u0).card := by
        have := hL_ge w3 hw3W u0 hu0W; omega
      obtain ⟨c0, hc0⟩ := card_pos.mp hL0_pos
      have hc0_w3 : c0 ∈ av w3 := (mem_inter.mp hc0).1
      have hc0_u0 : c0 ∈ av u0 := (mem_inter.mp hc0).2
      let E' := E.erase e0
      let av' : Fin 13 → Finset (Fin 8) := fun w => if w = w3 ∨ w = u0 then (av w).erase c0 else av w
      have hdeg_E' : ∀ w ∈ W, (E'.filter fun e => w ∈ e).card =
          (E.filter fun e => w ∈ e).card - (if w = w3 ∨ w = u0 then 1 else 0) := fun w _ => by
        have hfilt : E'.filter (fun e => w ∈ e) = (E.filter fun e => w ∈ e).erase e0 := by
          ext e; simp only [E', mem_filter, mem_erase]; tauto
        rw [hfilt]
        by_cases hw : w = w3 ∨ w = u0
        · rw [if_pos hw, card_erase_of_mem (mem_filter.mpr ⟨he0E, by rcases hw with rfl | rfl; exact mem_insert_self _ _; exact mem_insert_of_mem (mem_singleton_self _)⟩)]
        · rw [if_neg hw, Nat.sub_zero, erase_eq_of_notMem]
          intro h; apply hw; have := (mem_filter.mp h).2; simpa [e0] using this
      have havE' : ∀ w ∈ W, (E'.filter fun e => w ∈ e).card + 3 ≤ (av' w).card := fun w hw => by
        rw [hdeg_E' w hw]; dsimp only [av']
        have h1 := havE w hw
        by_cases h : w = w3 ∨ w = u0
        · rw [if_pos h, if_pos h]
          rcases h with rfl | rfl
          · rw [card_erase_of_mem hc0_w3]; omega
          · rw [card_erase_of_mem hc0_u0]; omega
        · rw [if_neg h, if_neg h]; omega
      have hhiE' : 3 ≤ (W.filter fun w => 2 ≤ (E'.filter fun e => w ∈ e).card).card := by
        have hsub : (W.filter fun w => 2 ≤ (E.filter fun e => w ∈ e).card) ⊆
            W.filter fun w => 2 ≤ (E'.filter fun e => w ∈ e).card := fun w hw => by
          have hwW := (mem_filter.mp hw).1; have hge2 := (mem_filter.mp hw).2
          refine mem_filter.mpr ⟨hwW, ?_⟩
          rw [hdeg_E' w hwW]
          by_cases h : w = w3 ∨ w = u0
          · rcases h with rfl | rfl
            · rw [if_pos (Or.inl rfl)]; omega
            · rw [if_pos (Or.inr rfl)]; omega
          · rw [if_neg h]; omega
        exact hhiE.trans (card_le_card hsub)
      have hE'card : E'.card = n := by rw [card_erase_of_mem he0E, hEn]; omega
      obtain ⟨col', hcol'av, hcol'p⟩ := ih E' av' hE'card (fun e he => hE2 e (mem_of_mem_erase he))
        (fun e he => hEsub e (mem_of_mem_erase he)) havE' hhiE'
      refine ⟨fun e => if e = e0 then c0 else col' e, fun e he w hw => ?_, fun e1 h1 e2 h2 hne hint => ?_⟩
      · dsimp only; by_cases he0 : e = e0
        · subst he0; rw [if_pos rfl]
          rcases (by simpa [e0] using hw : w = w3 ∨ w = u0) with rfl | rfl <;> assumption
        · rw [if_neg he0]
          have hmem := hcol'av e (mem_erase.mpr ⟨he0, he⟩) w hw
          dsimp only [av'] at hmem; split_ifs at hmem
          · exact mem_of_mem_erase hmem
          · exact hmem
      · dsimp only
        by_cases h10 : e1 = e0
        · subst h10; have h20 : e2 ≠ e0 := hne.symm
          rw [if_pos rfl, if_neg h20]
          obtain ⟨w, hw⟩ := hint
          have hw1 := (mem_inter.mp hw).1; have hw2 := (mem_inter.mp hw).2
          have hmem := hcol'av e2 (mem_erase.mpr ⟨h20, h2⟩) w hw2
          have hwor : w = w3 ∨ w = u0 := by simpa [e0] using hw1
          dsimp only [av'] at hmem; rw [if_pos hwor] at hmem
          exact (mem_erase.mp hmem).1.symm
        · by_cases h20 : e2 = e0
          · subst h20; rw [if_neg h10, if_pos rfl]
            obtain ⟨w, hw⟩ := hint
            have hw1 := (mem_inter.mp hw).1; have hw2 := (mem_inter.mp hw).2
            have hmem := hcol'av e1 (mem_erase.mpr ⟨h10, h1⟩) w hw1
            have hwor : w = w3 ∨ w = u0 := by simpa [e0] using hw2
            dsimp only [av'] at hmem; rw [if_pos hwor] at hmem
            exact (mem_erase.mp hmem).1
          · rw [if_neg h10, if_neg h20]
            exact hcol'p e1 (mem_erase.mpr ⟨h10, h1⟩) e2 (mem_erase.mpr ⟨h20, h2⟩) hne hint
    · -- No vertex of W has deg ≥ 3! Every vertex has deg ≤ 2, and |W_hi| ≥ 3 -> K_3 or C_4!
      push Not at hex3
      let Whi := W.filter fun w => 2 ≤ (E.filter fun e => w ∈ e).card
      have hWhi_eq2 : ∀ w ∈ Whi, (E.filter fun e => w ∈ e).card = 2 := fun w hw => by
        have := hex3 w (mem_filter.mp hw).1; have := (mem_filter.mp hw).2; omega
      have hWhi_ge3 : 3 ≤ Whi.card := hhiE
      have hWhi_le4 : Whi.card ≤ 4 := (card_le_card (filter_subset _ _)).trans (le_of_eq hW4)
      -- Every vertex outside Whi has deg = 0 (since sum of degrees is even, and if |Whi| = 3 then remaining 1 vertex has deg ≤ 1 -> must be 0!)
      have hother0 : ∀ w ∈ W \ Whi, (E.filter fun e => w ∈ e).card = 0 := fun w hw => by
        have hwW := (mem_sdiff.mp hw).1; have hwn := (mem_sdiff.mp hw).2
        have hlt2 : (E.filter fun e => w ∈ e).card ≤ 1 := by
          by_contra hgt; exact hwn (mem_filter.mpr ⟨hwW, by omega⟩)
        have hcard_sd : (W \ Whi).card = 4 - Whi.card := by
          rw [card_sdiff_of_subset (filter_subset _ _), hW4]
        have hWhi3 : Whi.card = 3 := by
          have hpos : 1 ≤ (W \ Whi).card := card_pos.mpr ⟨w, hw⟩; omega
        have hsd_eq : W \ Whi = {w} := eq_singleton_iff_unique_mem.mpr ⟨hw, fun x hx => by
          by_contra hne; have h2 : 2 ≤ (W \ Whi).card := by rw [← card_pair hne]; exact card_le_card (insert_subset hx (singleton_subset_iff.mpr hw))
          omega⟩
        have hsum_even : Even (∑ x ∈ W, (E.filter fun e => x ∈ e).card) := by
          have h2E : ∑ x ∈ W, (E.filter fun e => x ∈ e).card = 2 * E.card := by
            calc ∑ x ∈ W, (E.filter fun e => x ∈ e).card
                = ∑ x ∈ W, ∑ e ∈ E, if x ∈ e then 1 else 0 := sum_congr rfl fun x _ => by rw [card_filter]
              _ = ∑ e ∈ E, ∑ x ∈ W, if x ∈ e then 1 else 0 := sum_comm
              _ = ∑ e ∈ E, (e ∩ W).card := sum_congr rfl fun e _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]
              _ = ∑ _e ∈ E, 2 := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (hEsub e he), hE2 e he]
              _ = 2 * E.card := by rw [sum_const, smul_eq_mul, mul_comm]
          rw [h2E]; exact ⟨E.card, by omega⟩
        have hsum_eq : ∑ x ∈ W, (E.filter fun e => x ∈ e).card = 6 + (E.filter fun e => w ∈ e).card := by
          have hdj : Disjoint Whi (W \ Whi) := disjoint_sdiff_self_right
          have hun : Whi ∪ (W \ Whi) = W := union_sdiff_of_subset (filter_subset _ _)
          rw [← hun, sum_union hdj, hsd_eq, sum_singleton, sum_congr rfl hWhi_eq2, sum_const, hWhi3, smul_eq_mul]
        obtain ⟨k, hk⟩ := hsum_even; omega
      have hE_sub_Whi : ∀ e ∈ E, e ⊆ Whi := fun e he w hw => by
        have hwW := hEsub e he hw
        by_contra hwn
        have h0 := hother0 w (mem_sdiff.mpr ⟨hwW, hwn⟩)
        have hpos : 1 ≤ (E.filter fun e' => w ∈ e').card := card_pos.mpr ⟨e, mem_filter.mpr ⟨he, hw⟩⟩
        omega
      -- Every edge e ∈ E has |L(e)| ≥ 2 (since both endpoints are in Whi with deg = 2 -> |av| ≥ 5)!
      let L (e : Block13) : Finset (Fin 8) := Finset.univ.filter fun c => ∀ w ∈ e, c ∈ av w
      have hL_ge2 : ∀ e ∈ E, 2 ≤ (L e).card := fun e he => by
        obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (hE2 e he)
        have hu := hE_sub_Whi e he (heuv ▸ mem_insert_self _ _)
        have hv := hE_sub_Whi e he (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
        have hL_eq : L e = av u ∩ av v := by
          ext c; simp only [L, mem_filter, mem_univ, true_and, mem_inter, heuv]
          constructor
          · intro h; exact ⟨h u (mem_insert_self _ _), h v (mem_insert_of_mem (mem_singleton_self _))⟩
          · rintro ⟨h1, h2⟩ w hw; rcases (by simpa using hw : w = u ∨ w = v) with rfl | rfl <;> assumption
        rw [hL_eq]
        have h1 := hL_ge u (mem_filter.mp hu).1 v (mem_filter.mp hv).1
        rw [hWhi_eq2 u hu, hWhi_eq2 v hv] at h1; omega
      -- Split on Whi.card = 3 (K_3!) vs Whi.card = 4 (C_4!)!
      by_cases hW3 : Whi.card = 3
      · obtain ⟨a, b, c, hab, hac, hbc, hWhi_eq⟩ := card_eq_three.mp hW3
        have haW : a ∈ Whi := hWhi_eq ▸ mem_insert_self _ _
        have hbW : b ∈ Whi := hWhi_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have hcW : c ∈ Whi := hWhi_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        -- Every edge of E is one of {a,b}, {b,c}, {a,c}, and E.card = 3!
        have hE_eq : E = {{a, b}, {b, c}, {a, c}} := by
          have hsub : E ⊆ {{a, b}, {b, c}, {a, c}} := fun e he => by
            obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e he)
            have hx : x = a ∨ x = b ∨ x = c := by simpa [hWhi_eq] using hE_sub_Whi e he (hexy ▸ mem_insert_self _ _)
            have hy : y = a ∨ y = b ∨ y = c := by simpa [hWhi_eq] using hE_sub_Whi e he (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
            rw [hexy]
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · simp
            · simp
            · simp [pair_comm]
            · exact absurd rfl hxy
            · simp
            · simp [pair_comm]
            · simp [pair_comm]
            · exact absurd rfl hxy
          have hE3 : E.card = 3 := by
            have h2E : 2 * E.card = ∑ x ∈ Whi, (E.filter fun e => x ∈ e).card := by
              calc 2 * E.card = ∑ _e ∈ E, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ = ∑ e ∈ E, (e ∩ Whi).card := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (hE_sub_Whi e he), hE2 e he]
                _ = ∑ e ∈ E, ∑ x ∈ Whi, if x ∈ e then 1 else 0 := sum_congr rfl fun e _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]
                _ = ∑ x ∈ Whi, ∑ e ∈ E, if x ∈ e then 1 else 0 := sum_comm
                _ = ∑ x ∈ Whi, (E.filter fun e => x ∈ e).card := sum_congr rfl fun x _ => by rw [card_filter]
            rw [sum_congr rfl hWhi_eq2, sum_const, hW3, smul_eq_mul] at h2E; omega
          have h3le : ({{a, b}, {b, c}, {a, c}} : Finset Block13).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
          exact eq_of_subset_of_card_le hsub (by omega)
        -- Lists L {a,b}, L {b,c}, L {a,c} cannot all be equal of card 2 (else 2 + 3 + 3 + 3 = 11 > 8)!
        have hLab : ({a, b} : Block13) ∈ E := hE_eq ▸ mem_insert_self _ _
        have hLbc : ({b, c} : Block13) ∈ E := hE_eq ▸ mem_insert_of_mem (mem_insert_self _ _)
        have hLac : ({a, c} : Block13) ∈ E := hE_eq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        have hnot_all2 : ¬ ((L {a, b}).card = 2 ∧ L {b, c} = L {a, b} ∧ L {a, c} = L {a, b}) := by
          rintro ⟨h2, hbc_eq, hac_eq⟩
          let X := L {a, b}
          have hXab : X = av a ∩ av b := by
            ext z; simp only [X, L, mem_filter, mem_univ, true_and, mem_inter]
            exact ⟨fun h => ⟨h a (mem_insert_self _ _), h b (mem_insert_of_mem (mem_singleton_self _))⟩,
              fun ⟨h1, h2⟩ w hw => by rcases (by simpa using hw : w = a ∨ w = b) with rfl | rfl <;> assumption⟩
          have hX2 : X.card = 2 := h2
          have hXbc : X = av b ∩ av c := by
            dsimp only [X]; rw [← hbc_eq]; ext z; simp only [L, mem_filter, mem_univ, true_and, mem_inter]
            exact ⟨fun h => ⟨h b (mem_insert_self _ _), h c (mem_insert_of_mem (mem_singleton_self _))⟩,
              fun ⟨h1, h2⟩ w hw => by rcases (by simpa using hw : w = b ∨ w = c) with rfl | rfl <;> assumption⟩
          have hXac : X = av a ∩ av c := by
            dsimp only [X]; rw [← hac_eq]; ext z; simp only [L, mem_filter, mem_univ, true_and, mem_inter]
            exact ⟨fun h => ⟨h a (mem_insert_self _ _), h c (mem_insert_of_mem (mem_singleton_self _))⟩,
              fun ⟨h1, h2⟩ w hw => by rcases (by simpa using hw : w = a ∨ w = c) with rfl | rfl <;> assumption⟩
          have hd1 : Disjoint (av a \ X) (av b \ X) := disjoint_left.mpr fun z h1 h2 =>
            (mem_sdiff.mp h1).2 (hXab.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
          have hd2 : Disjoint (av a \ X) (av c \ X) := disjoint_left.mpr fun z h1 h2 =>
            (mem_sdiff.mp h1).2 (hXac.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
          have hd3 : Disjoint (av b \ X) (av c \ X) := disjoint_left.mpr fun z h1 h2 =>
            (mem_sdiff.mp h1).2 (hXbc.symm ▸ mem_inter.mpr ⟨(mem_sdiff.mp h1).1, (mem_sdiff.mp h2).1⟩)
          have hXsub_a : X ⊆ av a := hXab ▸ inter_subset_left
          have hXsub_b : X ⊆ av b := hXab ▸ inter_subset_right
          have hXsub_c : X ⊆ av c := hXbc ▸ inter_subset_right
          have ha5 : 5 ≤ (av a).card := by have := havE a (mem_filter.mp haW).1; rw [hWhi_eq2 a haW] at this; omega
          have hb5 : 5 ≤ (av b).card := by have := havE b (mem_filter.mp hbW).1; rw [hWhi_eq2 b hbW] at this; omega
          have hc5 : 5 ≤ (av c).card := by have := havE c (mem_filter.mp hcW).1; rw [hWhi_eq2 c hcW] at this; omega
          have hca : 3 ≤ (av a \ X).card := by rw [card_sdiff_of_subset hXsub_a]; omega
          have hcb : 3 ≤ (av b \ X).card := by rw [card_sdiff_of_subset hXsub_b]; omega
          have hcc : 3 ≤ (av c \ X).card := by rw [card_sdiff_of_subset hXsub_c]; omega
          have hdj_ab_c : Disjoint ((av a \ X) ∪ (av b \ X)) (av c \ X) := disjoint_union_left.mpr ⟨hd2, hd3⟩
          have hle8 : (((av a \ X) ∪ (av b \ X)) ∪ (av c \ X)).card ≤ 8 :=
            (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
          rw [card_union_of_disjoint hdj_ab_c, card_union_of_disjoint hd1] at hle8
          omega
        -- Pick distinct colors c1 ∈ L{a,b}, c2 ∈ L{b,c}, c3 ∈ L{a,c}!
        have h3col : ∃ c1 ∈ L {a, b}, ∃ c2 ∈ L {b, c}, ∃ c3 ∈ L {a, c}, c1 ≠ c2 ∧ c1 ≠ c3 ∧ c2 ≠ c3 := by
          have h1 := hL_ge2 {a, b} hLab; have h2 := hL_ge2 {b, c} hLbc; have h3 := hL_ge2 {a, c} hLac
          by_cases hgt : 3 ≤ (L {a, b}).card
          · obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (L {b, c}).card)
            obtain ⟨c3, hc3⟩ := card_pos.mp (by
              by_cases h : c2 ∈ L {a, c}
              · rw [card_erase_of_mem h]; omega
              · rw [erase_eq_of_notMem h]; omega : 0 < ((L {a, c}).erase c2).card)
            have hc3L := mem_of_mem_erase hc3; have h23 : c2 ≠ c3 := (mem_erase.mp hc3).1.symm
            have hrem1 : 1 ≤ (((L {a, b}).erase c2).erase c3).card := by
              have hle1 : ((L {a, b}).erase c2).card ≥ 2 := by
                by_cases h : c2 ∈ L {a, b}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
              by_cases h : c3 ∈ (L {a, b}).erase c2; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
            obtain ⟨c1, hc1⟩ := card_pos.mp hrem1
            exact ⟨c1, mem_of_mem_erase (mem_of_mem_erase hc1), c2, hc2, c3, hc3L,
              (mem_erase.mp (mem_of_mem_erase hc1)).1, (mem_erase.mp hc1).1, h23⟩
          · have h2eq : (L {a, b}).card = 2 := by omega
            have hne_or : L {b, c} ≠ L {a, b} ∨ L {a, c} ≠ L {a, b} := by tauto
            rcases hne_or with hne | hne
            · have hex : ∃ c2 ∈ L {b, c}, c2 ∉ L {a, b} := by
                by_contra hall; push Not at hall
                exact hne (eq_of_subset_of_card_le hall (by omega))
              obtain ⟨c2, hc2, hc2n⟩ := hex
              have hrem3 : 1 ≤ ((L {a, c}).erase c2).card := by
                by_cases h : c2 ∈ L {a, c}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
              obtain ⟨c3, hc3⟩ := card_pos.mp hrem3
              have hrem1 : 1 ≤ ((L {a, b}).erase c3).card := by
                by_cases h : c3 ∈ L {a, b}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
              obtain ⟨c1, hc1⟩ := card_pos.mp hrem1
              exact ⟨c1, mem_of_mem_erase hc1, c2, hc2, c3, mem_of_mem_erase hc3,
                fun h => hc2n (h ▸ mem_of_mem_erase hc1), (mem_erase.mp hc1).1, (mem_erase.mp hc3).1.symm⟩
            · have hex : ∃ c3 ∈ L {a, c}, c3 ∉ L {a, b} := by
                by_contra hall; push Not at hall
                exact hne (eq_of_subset_of_card_le hall (by omega))
              obtain ⟨c3, hc3, hc3n⟩ := hex
              have hrem2 : 1 ≤ ((L {b, c}).erase c3).card := by
                by_cases h : c3 ∈ L {b, c}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
              obtain ⟨c2, hc2⟩ := card_pos.mp hrem2
              have hrem1 : 1 ≤ ((L {a, b}).erase c2).card := by
                by_cases h : c2 ∈ L {a, b}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
              obtain ⟨c1, hc1⟩ := card_pos.mp hrem1
              exact ⟨c1, mem_of_mem_erase hc1, c2, mem_of_mem_erase hc2, c3, hc3,
                (mem_erase.mp hc1).1, fun h => hc3n (h ▸ mem_of_mem_erase hc1), (mem_erase.mp hc2).1⟩
        obtain ⟨c1, hc1, c2, hc2, c3, hc3, h12, h13, h23⟩ := h3col
        refine ⟨fun e => if e = {a, b} then c1 else if e = {b, c} then c2 else c3, fun e he w hw => ?_, fun e1 h1 e2 h2 hne _ => ?_⟩
        · dsimp only
          have hor : e = {a, b} ∨ e = {b, c} ∨ e = {a, c} := by simpa [hE_eq] using he
          rcases hor with rfl | rfl | rfl
          · rw [if_pos rfl]; exact (mem_filter.mp hc1).2 w hw
          · have hba : ({b, c} : Block13) ≠ {a, b} := fun h => by
              have : c ∈ ({a, b} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases (by simpa using this : c = a ∨ c = b) with h' | h'
              · exact hac h'.symm
              · exact hbc h'.symm
            rw [if_neg hba, if_pos rfl]; exact (mem_filter.mp hc2).2 w hw
          · have hca1 : ({a, c} : Block13) ≠ {a, b} := fun h => by
              have : c ∈ ({a, b} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases (by simpa using this : c = a ∨ c = b) with h' | h'
              · exact hac h'.symm
              · exact hbc h'.symm
            have hca2 : ({a, c} : Block13) ≠ {b, c} := fun h => by
              have : a ∈ ({b, c} : Block13) := h ▸ mem_insert_self _ _
              rcases (by simpa using this : a = b ∨ a = c) with h' | h'
              · exact hab h'
              · exact hac h'
            rw [if_neg hca1, if_neg hca2]; exact (mem_filter.mp hc3).2 w hw
        · dsimp only
          have h1' : e1 = {a, b} ∨ e1 = {b, c} ∨ e1 = {a, c} := by simpa [hE_eq] using h1
          have h2' : e2 = {a, b} ∨ e2 = {b, c} ∨ e2 = {a, c} := by simpa [hE_eq] using h2
          have hba : ({b, c} : Block13) ≠ {a, b} := fun h => by
            have : c ∈ ({a, b} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : c = a ∨ c = b) with h' | h' <;> [exact hac h'.symm; exact hbc h'.symm]
          have hca1 : ({a, c} : Block13) ≠ {a, b} := fun h => by
            have : c ∈ ({a, b} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : c = a ∨ c = b) with h' | h' <;> [exact hac h'.symm; exact hbc h'.symm]
          have hca2 : ({a, c} : Block13) ≠ {b, c} := fun h => by
            have : a ∈ ({b, c} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : a = b ∨ a = c) with h' | h' <;> [exact hab h'; exact hac h']
          rcases h1' with rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl
          · exact absurd rfl hne
          · rw [if_pos rfl, if_neg hba, if_pos rfl]; exact h12
          · rw [if_pos rfl, if_neg hca1, if_neg hca2]; exact h13
          · rw [if_neg hba, if_pos rfl, if_pos rfl]; exact h12.symm
          · exact absurd rfl hne
          · rw [if_neg hba, if_pos rfl, if_neg hca1, if_neg hca2]; exact h23
          · rw [if_neg hca1, if_neg hca2, if_pos rfl]; exact h13.symm
          · rw [if_neg hca1, if_neg hca2, if_neg hba, if_pos rfl]; exact h23.symm
          · exact absurd rfl hne
      · -- Whi.card = 4 -> E is a 2-regular graph on 4 vertices = C_4!
        have hW4' : Whi.card = 4 := by omega
        have hWhi_eq_W : Whi = W := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        -- Pick any vertex v0 ∈ W, its 2 neighbors v1, v3, and the 4th vertex v2 -> E = {{v0,v1},{v1,v2},{v2,v3},{v3,v0}}!
        obtain ⟨v0, hv0⟩ := card_pos.mp (by omega : 0 < W.card)
        have hv0_deg : (E.filter fun e => v0 ∈ e).card = 2 := hWhi_eq2 v0 (hWhi_eq_W.symm ▸ hv0)
        obtain ⟨e_a, e_b, heab_ne, he0_eq⟩ := card_eq_two.mp hv0_deg
        have hea_in : e_a ∈ E.filter fun e => v0 ∈ e := he0_eq.symm ▸ mem_insert_self _ _
        have heb_in : e_b ∈ E.filter fun e => v0 ∈ e := he0_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
        have heaE : e_a ∈ E := (mem_filter.mp hea_in).1
        have hv0a : v0 ∈ e_a := (mem_filter.mp hea_in).2
        have hebE : e_b ∈ E := (mem_filter.mp heb_in).1
        have hv0b : v0 ∈ e_b := (mem_filter.mp heb_in).2
        have hex_v1 : ∃ v1 ∈ W, v1 ≠ v0 ∧ e_a = {v0, v1} := by
          obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e_a heaE)
          rcases (by simpa [hexy] using hv0a : v0 = x ∨ v0 = y) with rfl | rfl
          · exact ⟨y, hEsub e_a heaE (hexy ▸ mem_insert_of_mem (mem_singleton_self _)), hxy.symm, hexy⟩
          · exact ⟨x, hEsub e_a heaE (hexy ▸ mem_insert_self _ _), hxy, hexy.trans (pair_comm x v0)⟩
        have hex_v3 : ∃ v3 ∈ W, v3 ≠ v0 ∧ e_b = {v0, v3} := by
          obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e_b hebE)
          rcases (by simpa [hexy] using hv0b : v0 = x ∨ v0 = y) with rfl | rfl
          · exact ⟨y, hEsub e_b hebE (hexy ▸ mem_insert_of_mem (mem_singleton_self _)), hxy.symm, hexy⟩
          · exact ⟨x, hEsub e_b hebE (hexy ▸ mem_insert_self _ _), hxy, hexy.trans (pair_comm x v0)⟩
        obtain ⟨v1, hv1W, hv10, hea_eq⟩ := hex_v1
        obtain ⟨v3, hv3W, hv30, heb_eq⟩ := hex_v3
        have hv13 : v1 ≠ v3 := fun h => heab_ne (hea_eq.trans (h ▸ heb_eq.symm))
        have hrem_card : (((W.erase v0).erase v1).erase v3).card = 1 := by
          rw [card_erase_of_mem (mem_erase.mpr ⟨hv13.symm, mem_erase.mpr ⟨hv30, hv3W⟩⟩),
            card_erase_of_mem (mem_erase.mpr ⟨hv10, hv1W⟩), card_erase_of_mem hv0, hW4]
        obtain ⟨v2, hv2_eq⟩ := card_eq_one.mp hrem_card
        have hv2_mem : v2 ∈ ((W.erase v0).erase v1).erase v3 := hv2_eq.symm ▸ mem_singleton_self v2
        have hv23 : v2 ≠ v3 := (mem_erase.mp hv2_mem).1
        have hv21 : v2 ≠ v1 := (mem_erase.mp (mem_of_mem_erase hv2_mem)).1
        have hv20 : v2 ≠ v0 := (mem_erase.mp (mem_of_mem_erase (mem_of_mem_erase hv2_mem))).1
        have hv2W : v2 ∈ W := mem_of_mem_erase (mem_of_mem_erase (mem_of_mem_erase hv2_mem))
        -- v2 has deg = 2 and {v0, v2} ∉ E (since v0's only 2 edges are e_a, e_b), so v2's 2 edges are {v1, v2} and {v2, v3}!
        have hv02_notE : ({v0, v2} : Block13) ∉ E := fun h => by
          have hmem : ({v0, v2} : Block13) ∈ ({e_a, e_b} : Finset Block13) :=
            he0_eq ▸ mem_filter.mpr ⟨h, mem_insert_self _ _⟩
          rcases (by simpa [hea_eq, heb_eq] using hmem : ({v0, v2} : Block13) = {v0, v1} ∨ ({v0, v2} : Block13) = {v0, v3}) with h1 | h1
          · have : v2 ∈ ({v0, v1} : Block13) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : v2 = v0 ∨ v2 = v1) with h' | h' <;> [exact hv20 h'; exact hv21 h']
          · have : v2 ∈ ({v0, v3} : Block13) := h1 ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : v2 = v0 ∨ v2 = v3) with h' | h' <;> [exact hv20 h'; exact hv23 h']
        have hW_eq : W = {v0, v1, v2, v3} := by
          refine eq_of_subset_of_card_le (fun x hx => ?_) (by
            rw [card_insert_of_notMem (by simp [hv10.symm, hv20.symm, hv30.symm]),
              card_insert_of_notMem (by simp [hv21.symm, hv13]),
              card_pair hv23, hW4])
          by_cases h0 : x = v0
          · simp [h0]
          · by_cases h1 : x = v1
            · simp [h1]
            · by_cases h3 : x = v3
              · simp [h3]
              · have hx2 : x = v2 := mem_singleton.mp (hv2_eq ▸ mem_erase.mpr ⟨h3, mem_erase.mpr ⟨h1, mem_erase.mpr ⟨h0, hx⟩⟩⟩)
                simp [hx2]
        have hv2_edges : E.filter (fun e => v2 ∈ e) = {{v1, v2}, {v2, v3}} := by
          have hsub : E.filter (fun e => v2 ∈ e) ⊆ {{v1, v2}, {v2, v3}} := fun e he => by
            obtain ⟨heE, hv2e⟩ := mem_filter.mp he
            obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hE2 e heE)
            have hx : x = v0 ∨ x = v1 ∨ x = v2 ∨ x = v3 := by simpa [hW_eq] using hEsub e heE (hexy ▸ mem_insert_self _ _)
            have hy : y = v0 ∨ y = v1 ∨ y = v2 ∨ y = v3 := by simpa [hW_eq] using hEsub e heE (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
            rcases (by simpa [hexy] using hv2e : v2 = x ∨ v2 = y) with h2x | h2y
            · subst h2x; rw [hexy]
              rcases hy with hy0 | hy1 | hy2 | hy3
              · rw [hy0] at hexy; exact absurd ((hexy.trans (pair_comm v2 v0)) ▸ heE) hv02_notE
              · rw [hy1]; simp [pair_comm]
              · exact absurd hy2.symm hxy
              · rw [hy3]; simp
            · subst h2y; rw [hexy]
              rcases hx with hx0 | hx1 | hx2 | hx3
              · rw [hx0] at hexy; exact absurd (hexy ▸ heE) hv02_notE
              · rw [hx1]; simp
              · exact absurd hx2 hxy
              · rw [hx3]; simp [pair_comm]
          have hv2_deg : (E.filter fun e => v2 ∈ e).card = 2 := hWhi_eq2 v2 (hWhi_eq_W.symm ▸ hv2W)
          have hle2 : ({{v1, v2}, {v2, v3}} : Finset Block13).card ≤ 2 := (card_insert_le _ _).trans (by simp)
          exact eq_of_subset_of_card_le hsub (by omega)
        have he12E : ({v1, v2} : Block13) ∈ E := (mem_filter.mp (hv2_edges ▸ mem_insert_self _ _)).1
        have he23E : ({v2, v3} : Block13) ∈ E := (mem_filter.mp (hv2_edges ▸ mem_insert_of_mem (mem_singleton_self _))).1
        have he01E : ({v0, v1} : Block13) ∈ E := hea_eq ▸ heaE
        have he03E : ({v0, v3} : Block13) ∈ E := heb_eq ▸ hebE
        have hE_eq4 : E = {{v0, v1}, {v1, v2}, {v2, v3}, {v0, v3}} := by
          have hE4 : E.card = 4 := by
            have h2E : 2 * E.card = ∑ x ∈ W, (E.filter fun e => x ∈ e).card := by
              calc 2 * E.card = ∑ _e ∈ E, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ = ∑ e ∈ E, (e ∩ W).card := sum_congr rfl fun e he => by rw [inter_eq_left.mpr (hEsub e he), hE2 e he]
                _ = ∑ e ∈ E, ∑ x ∈ W, if x ∈ e then 1 else 0 := sum_congr rfl fun e _ => by rw [← card_filter, filter_mem_eq_inter, inter_comm]
                _ = ∑ x ∈ W, ∑ e ∈ E, if x ∈ e then 1 else 0 := sum_comm
                _ = ∑ x ∈ W, (E.filter fun e => x ∈ e).card := sum_congr rfl fun x _ => by rw [card_filter]
            rw [sum_congr rfl (fun x hx => hWhi_eq2 x (hWhi_eq_W.symm ▸ hx)), sum_const, hW4, smul_eq_mul] at h2E; omega
          have hsup : ({{v0, v1}, {v1, v2}, {v2, v3}, {v0, v3}} : Finset Block13) ⊆ E := by
            intro e he; rcases (by simpa using he : e = {v0, v1} ∨ e = {v1, v2} ∨ e = {v2, v3} ∨ e = {v0, v3}) with rfl | rfl | rfl | rfl <;> assumption
          have hne01_12 : ({v0, v1} : Block13) ≠ {v1, v2} := fun h => by
            have : v0 ∈ ({v1, v2} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : v0 = v1 ∨ v0 = v2) with h' | h' <;> [exact hv10 h'.symm; exact hv20 h'.symm]
          have hne01_23 : ({v0, v1} : Block13) ≠ {v2, v3} := fun h => by
            have : v0 ∈ ({v2, v3} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : v0 = v2 ∨ v0 = v3) with h' | h' <;> [exact hv20 h'.symm; exact hv30 h'.symm]
          have hne01_03 : ({v0, v1} : Block13) ≠ {v0, v3} := fun h => by
            have : v1 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : v1 = v0 ∨ v1 = v3) with h' | h' <;> [exact hv10 h'; exact hv13 h']
          have hne12_23 : ({v1, v2} : Block13) ≠ {v2, v3} := fun h => by
            have : v1 ∈ ({v2, v3} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : v1 = v2 ∨ v1 = v3) with h' | h' <;> [exact hv21 h'.symm; exact hv13 h']
          have hne12_03 : ({v1, v2} : Block13) ≠ {v0, v3} := fun h => by
            have : v1 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : v1 = v0 ∨ v1 = v3) with h' | h' <;> [exact hv10 h'; exact hv13 h']
          have hne23_03 : ({v2, v3} : Block13) ≠ {v0, v3} := fun h => by
            have : v2 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_self _ _
            rcases (by simpa using this : v2 = v0 ∨ v2 = v3) with h' | h' <;> [exact hv20 h'; exact hv23 h']
          have hcard4 : ({{v0, v1}, {v1, v2}, {v2, v3}, {v0, v3}} : Finset Block13).card = 4 := by
            rw [card_insert_of_notMem (by simp [hne01_12, hne01_23, hne01_03]),
              card_insert_of_notMem (by simp [hne12_23, hne12_03]), card_pair hne23_03]
          exact (eq_of_subset_of_card_le hsup (by omega)).symm
        -- Color C_4 with lists of size ≥ 2: either all 4 lists equal (2-color!), or ∃ adjacent e_i, e_j with c ∈ L(e_i) \ L(e_j)!
        have h4col : ∃ c01 ∈ L {v0, v1}, ∃ c12 ∈ L {v1, v2}, ∃ c23 ∈ L {v2, v3}, ∃ c03 ∈ L {v0, v3},
            c01 ≠ c12 ∧ c12 ≠ c23 ∧ c23 ≠ c03 ∧ c03 ≠ c01 := by
          have h01 := hL_ge2 {v0, v1} he01E; have h12 := hL_ge2 {v1, v2} he12E
          have h23 := hL_ge2 {v2, v3} he23E; have h03 := hL_ge2 {v0, v3} he03E
          by_cases hall_eq : L {v0, v1} = L {v1, v2} ∧ L {v1, v2} = L {v2, v3} ∧ L {v2, v3} = L {v0, v3}
          · obtain ⟨ca, hca, cb, hcb, hab'⟩ := one_lt_card.mp (by omega : 1 < (L {v0, v1}).card)
            exact ⟨ca, hca, cb, hall_eq.1 ▸ hcb, ca, hall_eq.2.1 ▸ hall_eq.1 ▸ hca,
              cb, hall_eq.2.2 ▸ hall_eq.2.1 ▸ hall_eq.1 ▸ hcb, hab', hab'.symm, hab', hab'.symm⟩
          · -- Helper: if ∃ c ∈ L_a \ L_d on a 4-cycle (a, b, c, d), we color a -> c, b -> ≠ c, c -> ≠ b, d -> ≠ c (and ≠ a automatically!)
            have hcycle_step : ∀ (A B C D : Finset (Fin 8)), 2 ≤ A.card → 2 ≤ B.card → 2 ≤ C.card → 2 ≤ D.card →
                (∃ x ∈ A, x ∉ D) → ∃ x ∈ A, ∃ y ∈ B, ∃ z ∈ C, ∃ w ∈ D, x ≠ y ∧ y ≠ z ∧ z ≠ w ∧ w ≠ x :=
              fun A B C D _ hB hC hD ⟨x, hxA, hxnD⟩ => by
                have hy_pos : 1 ≤ (B.erase x).card := by
                  by_cases h : x ∈ B; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
                obtain ⟨y, hy⟩ := card_pos.mp hy_pos
                have hz_pos : 1 ≤ (C.erase y).card := by
                  by_cases h : y ∈ C; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
                obtain ⟨z, hz⟩ := card_pos.mp hz_pos
                have hw_pos : 1 ≤ (D.erase z).card := by
                  by_cases h : z ∈ D; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
                obtain ⟨w, hw⟩ := card_pos.mp hw_pos
                exact ⟨x, hxA, y, mem_of_mem_erase hy, z, mem_of_mem_erase hz, w, mem_of_mem_erase hw,
                  (mem_erase.mp hy).1.symm, (mem_erase.mp hz).1.symm, (mem_erase.mp hw).1.symm,
                  fun h => hxnD (h ▸ mem_of_mem_erase hw)⟩
            have hdiff : ∀ (X Y : Finset (Fin 8)), X ≠ Y → (∃ x ∈ X, x ∉ Y) ∨ (∃ y ∈ Y, y ∉ X) := fun X Y hne => by
              by_contra h; push Not at h; exact hne (Subset.antisymm h.1 h.2)
            by_cases h1 : L {v0, v1} ≠ L {v1, v2}
            · rcases hdiff _ _ h1 with hex | hex
              · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                  hcycle_step (L {v0, v1}) (L {v0, v3}) (L {v2, v3}) (L {v1, v2}) h01 h03 h23 h12 hex
                exact ⟨x, hx, w, hw, z, hz, y, hy, hwx.symm, hzw.symm, hyz.symm, hxy.symm⟩
              · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                  hcycle_step (L {v1, v2}) (L {v2, v3}) (L {v0, v3}) (L {v0, v1}) h12 h23 h03 h01 hex
                exact ⟨w, hw, x, hx, y, hy, z, hz, hwx, hxy, hyz, hzw⟩
            · push Not at h1
              by_cases h2 : L {v1, v2} ≠ L {v2, v3}
              · rcases hdiff _ _ h2 with hex | hex
                · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                    hcycle_step (L {v1, v2}) (L {v0, v1}) (L {v0, v3}) (L {v2, v3}) h12 h01 h03 h23 hex
                  exact ⟨y, hy, x, hx, w, hw, z, hz, hxy.symm, hwx.symm, hzw.symm, hyz.symm⟩
                · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                    hcycle_step (L {v2, v3}) (L {v0, v3}) (L {v0, v1}) (L {v1, v2}) h23 h03 h01 h12 hex
                  exact ⟨z, hz, w, hw, x, hx, y, hy, hzw, hwx, hxy, hyz⟩
              · push Not at h2
                have h3 : L {v2, v3} ≠ L {v0, v3} := fun h => hall_eq ⟨h1, h2, h⟩
                rcases hdiff _ _ h3 with hex | hex
                · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                    hcycle_step (L {v2, v3}) (L {v1, v2}) (L {v0, v1}) (L {v0, v3}) h23 h12 h01 h03 hex
                  exact ⟨z, hz, y, hy, x, hx, w, hw, hyz.symm, hxy.symm, hwx.symm, hzw.symm⟩
                · obtain ⟨x, hx, y, hy, z, hz, w, hw, hxy, hyz, hzw, hwx⟩ :=
                    hcycle_step (L {v0, v3}) (L {v0, v1}) (L {v1, v2}) (L {v2, v3}) h03 h01 h12 h23 hex
                  exact ⟨y, hy, z, hz, w, hw, x, hx, hyz, hzw, hwx, hxy⟩
        obtain ⟨c01, hc01, c12, hc12, c23, hc23, c03, hc03, h1, h2, h3, h4⟩ := h4col
        have hne01_12 : ({v0, v1} : Block13) ≠ {v1, v2} := fun h => by
          have : v0 ∈ ({v1, v2} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : v0 = v1 ∨ v0 = v2) with h' | h' <;> [exact hv10 h'.symm; exact hv20 h'.symm]
        have hne01_23 : ({v0, v1} : Block13) ≠ {v2, v3} := fun h => by
          have : v0 ∈ ({v2, v3} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : v0 = v2 ∨ v0 = v3) with h' | h' <;> [exact hv20 h'.symm; exact hv30 h'.symm]
        have hne01_03 : ({v0, v1} : Block13) ≠ {v0, v3} := fun h => by
          have : v1 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using this : v1 = v0 ∨ v1 = v3) with h' | h' <;> [exact hv10 h'; exact hv13 h']
        have hne12_23 : ({v1, v2} : Block13) ≠ {v2, v3} := fun h => by
          have : v1 ∈ ({v2, v3} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : v1 = v2 ∨ v1 = v3) with h' | h' <;> [exact hv21 h'.symm; exact hv13 h']
        have hne12_03 : ({v1, v2} : Block13) ≠ {v0, v3} := fun h => by
          have : v1 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : v1 = v0 ∨ v1 = v3) with h' | h' <;> [exact hv10 h'; exact hv13 h']
        have hne23_03 : ({v2, v3} : Block13) ≠ {v0, v3} := fun h => by
          have : v2 ∈ ({v0, v3} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : v2 = v0 ∨ v2 = v3) with h' | h' <;> [exact hv20 h'; exact hv23 h']
        refine ⟨fun e => if e = {v0, v1} then c01 else if e = {v1, v2} then c12 else if e = {v2, v3} then c23 else c03,
          fun e he w hw => ?_, fun e1 he1 e2 he2 hne hint => ?_⟩
        · dsimp only
          have hor : e = {v0, v1} ∨ e = {v1, v2} ∨ e = {v2, v3} ∨ e = {v0, v3} := by simpa [hE_eq4] using he
          rcases hor with rfl | rfl | rfl | rfl
          · rw [if_pos rfl]; exact (mem_filter.mp hc01).2 w hw
          · rw [if_neg hne01_12.symm, if_pos rfl]; exact (mem_filter.mp hc12).2 w hw
          · rw [if_neg hne01_23.symm, if_neg hne12_23.symm, if_pos rfl]; exact (mem_filter.mp hc23).2 w hw
          · rw [if_neg hne01_03.symm, if_neg hne12_03.symm, if_neg hne23_03.symm]; exact (mem_filter.mp hc03).2 w hw
        · dsimp only
          have h1' : e1 = {v0, v1} ∨ e1 = {v1, v2} ∨ e1 = {v2, v3} ∨ e1 = {v0, v3} := by simpa [hE_eq4] using he1
          have h2' : e2 = {v0, v1} ∨ e2 = {v1, v2} ∨ e2 = {v2, v3} ∨ e2 = {v0, v3} := by simpa [hE_eq4] using he2
          have hdisj_01_23 : ¬ (({v0, v1} : Block13) ∩ {v2, v3}).Nonempty := fun ⟨x, hx⟩ => by
            rcases (by simpa using (mem_inter.mp hx).1 : x = v0 ∨ x = v1) with rfl | rfl <;>
              rcases (by simpa using (mem_inter.mp hx).2 : _ = v2 ∨ _ = v3) with h' | h'
            · exact hv20 h'.symm
            · exact hv30 h'.symm
            · exact hv21 h'.symm
            · exact hv13 h'
          have hdisj_12_03 : ¬ (({v1, v2} : Block13) ∩ {v0, v3}).Nonempty := fun ⟨x, hx⟩ => by
            rcases (by simpa using (mem_inter.mp hx).1 : x = v1 ∨ x = v2) with rfl | rfl <;>
              rcases (by simpa using (mem_inter.mp hx).2 : _ = v0 ∨ _ = v3) with h' | h'
            · exact hv10 h'
            · exact hv13 h'
            · exact hv20 h'
            · exact hv23 h'
          rcases h1' with rfl | rfl | rfl | rfl <;> rcases h2' with rfl | rfl | rfl | rfl
          · exact absurd rfl hne
          · rw [if_pos rfl, if_neg hne01_12.symm, if_pos rfl]; exact h1
          · exact absurd hint hdisj_01_23
          · rw [if_pos rfl, if_neg hne01_03.symm, if_neg hne12_03.symm, if_neg hne23_03.symm]; exact h4.symm
          · rw [if_neg hne01_12.symm, if_pos rfl, if_pos rfl]; exact h1.symm
          · exact absurd rfl hne
          · rw [if_neg hne01_12.symm, if_pos rfl, if_neg hne01_23.symm, if_neg hne12_23.symm, if_pos rfl]; exact h2
          · exact absurd hint hdisj_12_03
          · exact absurd (by rwa [inter_comm] at hint) hdisj_01_23
          · rw [if_neg hne01_23.symm, if_neg hne12_23.symm, if_pos rfl, if_neg hne01_12.symm, if_pos rfl]; exact h2.symm
          · exact absurd rfl hne
          · rw [if_neg hne01_23.symm, if_neg hne12_23.symm, if_pos rfl, if_neg hne01_03.symm, if_neg hne12_03.symm, if_neg hne23_03.symm]; exact h3
          · rw [if_neg hne01_03.symm, if_neg hne12_03.symm, if_neg hne23_03.symm, if_pos rfl]; exact h4
          · exact absurd (by rwa [inter_comm] at hint) hdisj_12_03
          · rw [if_neg hne01_03.symm, if_neg hne12_03.symm, if_neg hne23_03.symm, if_neg hne01_23.symm, if_neg hne12_23.symm, if_pos rfl]; exact h3.symm
          · exact absurd rfl hne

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

/-- In `k_4 = 2` Hall-fail (`∀ D ∈ Ext, D hits b₁ and b₂`), every `w ∈ W` has `deg_{E_W}(w) ≥ 2`,
so `|W_hi| = 4 ≥ 3` (hence Hall-fail is completely covered by Case 1!). -/
lemma k4_2_hall_fail_Whi (L : Finset Block13)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : Block13) (hb12 : b₁ ≠ b₂) (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (C : Finset Block13) (hCL : C ⊆ L.filter fun b => 3 ≤ b.card)
    (hF7 : (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3).card = 7)
    (hBF3 : ∀ B ∈ C, (B ∩ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).card = 3)
    (hb1C : b₁ ∈ C) (hb2C : b₂ ∈ C)
    (hE_hit12 : ∀ D ∈ (L.filter fun b => 3 ≤ b.card) \ C, (D ∩ b₁).Nonempty ∧ (D ∩ b₂).Nonempty) :
    let F := Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3
    let Q := Finset.univ \ F
    let W := Q \ (b₁ ∪ b₂)
    let EQQ := L.filter fun e => e.card = 2 ∧ e ⊆ Q
    let EW := EQQ.filter fun e => e ⊆ W
    3 ≤ (W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card).card := by
  intro F Q W EQQ EW
  let L3 := L.filter fun b => 3 ≤ b.card
  let Ext := L3 \ C
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  -- Unique intersection p₀ ∈ b₁ ∩ b₂ ∩ F
  have hbQ1 : ∀ B ∈ C, B.card = 4 → (B ∩ Q).card = 1 := fun B hBC hB4 => by
    have hdj : Disjoint (B ∩ Q) (B ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2
    have hun : (B ∩ Q) ∪ (B ∩ F) = B := by
      ext x; simp only [Q, mem_union, mem_inter, mem_sdiff, mem_univ, true_and]
      by_cases hx : x ∈ F <;> simp [hx]
    have hpart : (B ∩ Q).card + (B ∩ F).card = 4 := by rw [← card_union_of_disjoint hdj, hun, hB4]
    have h3 : (B ∩ F).card = 3 := hBF3 B hBC; omega
  have hb12_int_F : (b₁ ∩ b₂ ∩ F).Nonempty := by
    have hb1F3 : (b₁ ∩ F).card = 3 := hBF3 b₁ hb1C
    have hb2F3 : (b₂ ∩ F).card = 3 := hBF3 b₂ hb2C
    obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (b₁ ∩ F).card)
    have hub1 : u ∈ b₁ := (mem_inter.mp hu).1; have huF : u ∈ F := (mem_inter.mp hu).2
    by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
    have hdj12 : Disjoint (b₁ ∩ F) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
      notMem_empty x (hno ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩, (mem_inter.mp h1).2⟩)
    let Cu := (C.filter fun B => u ∈ B).erase b₁
    have hCu2 : Cu.card = 2 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hb1C, hub1⟩), (mem_filter.mp huF).2]
    have hcov2 : ∀ v ∈ b₂ ∩ F, ∃ B ∈ Cu, v ∈ B := fun v hv => by
      have hvF := (mem_inter.mp hv).2
      have hvu : v ≠ u := fun h => disjoint_left.mp hdj12 hu (h ▸ hv)
      obtain ⟨B, hBC, huB, hvB⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 u huF v hvF hvu.symm
      have hBne1 : B ≠ b₁ := fun h => disjoint_left.mp hdj12 (mem_inter.mpr ⟨h ▸ hvB, hvF⟩) hv
      exact ⟨B, mem_erase.mpr ⟨hBne1, mem_filter.mpr ⟨hBC, huB⟩⟩, hvB⟩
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
  obtain ⟨p₀, hp0⟩ := hb12_int_F
  have hp0b1 : p₀ ∈ b₁ := (mem_inter.mp (mem_inter.mp hp0).1).1
  have hp0b2 : p₀ ∈ b₂ := (mem_inter.mp (mem_inter.mp hp0).1).2
  have hp0F : p₀ ∈ F := (mem_inter.mp hp0).2
  have hb12_disj_Q : Disjoint (b₁ ∩ Q) (b₂ ∩ Q) := disjoint_left.mpr fun x h1 h2 => by
    have hpx : p₀ ≠ x := fun h => (mem_sdiff.mp (mem_inter.mp h1).2).2 (h ▸ hp0F)
    have hsub : ({p₀, x} : Block13) ⊆ b₁ ∩ b₂ :=
      insert_subset (mem_inter.mpr ⟨hp0b1, hp0b2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩))
    have hle := (card_le_card hsub).trans (hlin b₁ (mem_filter.mp (hCL hb1C)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hb12)
    rw [card_pair hpx] at hle; omega
  have hW4 : W.card = 4 := by
    have h12 : (Q ∩ (b₁ ∪ b₂)).card = 2 := by
      have heq : Q ∩ (b₁ ∪ b₂) = (b₁ ∩ Q) ∪ (b₂ ∩ Q) := by rw [inter_comm, union_inter_distrib_right]
      rw [heq, card_union_of_disjoint hb12_disj_Q, hbQ1 b₁ hb1C hb1c, hbQ1 b₂ hb2C hb2c]
    have hsd : W.card + (Q ∩ (b₁ ∪ b₂)).card = Q.card := card_sdiff_add_card_inter Q (b₁ ∪ b₂)
    omega
  -- Every block b ∈ L covering a pair {w, z} ⊆ W of size ≥ 3 must be in Ext and contain p₀!
  have hpair_W : ∀ w ∈ W, ∀ z ∈ W, w ≠ z → ({w, z} : Block13) ∉ EW →
      ∃ D ∈ Ext, w ∈ D ∧ z ∈ D ∧ p₀ ∈ D := fun w hwW z hzW hwz hnotEW => by
    obtain ⟨b, hbL, hwb, hzb⟩ := hcov w z hwz
    have hwQ : w ∈ Q := (mem_sdiff.mp hwW).1; have hzQ : z ∈ Q := (mem_sdiff.mp hzW).1
    have hwn12 : w ∉ b₁ ∪ b₂ := (mem_sdiff.mp hwW).2
    have hzn12 : z ∉ b₁ ∪ b₂ := (mem_sdiff.mp hzW).2
    have hb_ge3 : 3 ≤ b.card := by
      by_contra hlt
      have hb2 : b.card = 2 := by
        have h2 := card_le_card (show ({w, z} : Block13) ⊆ b from insert_subset hwb (singleton_subset_iff.mpr hzb))
        rw [card_pair hwz] at h2; omega
      have hbeq : b = {w, z} := (eq_of_subset_of_card_le (insert_subset hwb (singleton_subset_iff.mpr hzb)) (by rw [card_pair hwz, hb2])).symm
      apply hnotEW
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨hbeq ▸ hbL, card_pair hwz, fun x hx => ?_⟩, fun x hx => ?_⟩
      · rcases (by simpa using hx : x = w ∨ x = z) with rfl | rfl <;> assumption
      · rcases (by simpa using hx : x = w ∨ x = z) with rfl | rfl <;> assumption
    have hbnC : b ∉ C := fun hbC => by
      have h1 : b ≠ b₁ := fun h => hwn12 (mem_union_left _ (h ▸ hwb))
      have h2 : b ≠ b₂ := fun h => hwn12 (mem_union_right _ (h ▸ hwb))
      have hB3 : b.card = 3 := by have := hb3 b hbL h1 h2; omega
      have heq : b ∩ F = b := eq_of_subset_of_card_le inter_subset_left (by rw [hBF3 b hbC, hB3])
      exact (mem_sdiff.mp hwQ).2 (mem_inter.mp (heq.symm ▸ hwb)).2
    have hbE : b ∈ Ext := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hbL, hb_ge3⟩, hbnC⟩
    have hb3eq : b.card = 3 := by
      have h1 : b ≠ b₁ := fun h => hbnC (h ▸ hb1C)
      have h2 : b ≠ b₂ := fun h => hbnC (h ▸ hb2C)
      have := hb3 b hbL h1 h2; omega
    -- b hits b₁ and b₂, and w, z ∉ b₁ ∪ b₂, and b.card = 3 -> the 3rd point x of b must be in b₁ ∩ b₂ = {p₀}!
    obtain ⟨x1, hx1⟩ := (hE_hit12 b hbE).1
    obtain ⟨x2, hx2⟩ := (hE_hit12 b hbE).2
    have hx1b : x1 ∈ b := (mem_inter.mp hx1).1; have hx1b1 : x1 ∈ b₁ := (mem_inter.mp hx1).2
    have hx2b : x2 ∈ b := (mem_inter.mp hx2).1; have hx2b2 : x2 ∈ b₂ := (mem_inter.mp hx2).2
    have hx1_ne_w : x1 ≠ w := fun h => hwn12 (mem_union_left _ (h ▸ hx1b1))
    have hx1_ne_z : x1 ≠ z := fun h => hzn12 (mem_union_left _ (h ▸ hx1b1))
    have hx2_ne_w : x2 ≠ w := fun h => hwn12 (mem_union_right _ (h ▸ hx2b2))
    have hx2_ne_z : x2 ≠ z := fun h => hzn12 (mem_union_right _ (h ▸ hx2b2))
    have hbeq3 : b = {w, z, x1} := (eq_of_subset_of_card_le
      (insert_subset hwb (insert_subset hzb (singleton_subset_iff.mpr hx1b)))
      (by rw [card_insert_of_notMem (by simp [hwz, hx1_ne_w.symm]), card_pair hx1_ne_z.symm, hb3eq])).symm
    have hx2_eq1 : x2 = x1 := by
      rcases (by simpa [hbeq3] using hx2b : x2 = w ∨ x2 = z ∨ x2 = x1) with h | h | h
      · exact absurd h hx2_ne_w
      · exact absurd h hx2_ne_z
      · exact h
    have hx1b2 : x1 ∈ b₂ := hx2_eq1 ▸ hx2b2
    have hx1_eq_p0 : x1 = p₀ := by
      by_contra hne
      have hsub : ({x1, p₀} : Block13) ⊆ b₁ ∩ b₂ :=
        insert_subset (mem_inter.mpr ⟨hx1b1, hx1b2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp0b1, hp0b2⟩))
      have hle := (card_le_card hsub).trans (hlin b₁ (mem_filter.mp (hCL hb1C)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hb12)
      rw [card_pair hne] at hle; omega
    exact ⟨b, hbE, hwb, hzb, hx1_eq_p0 ▸ hx1b⟩
  -- For every w ∈ W, at most ONE z ∈ W.erase w has {w, z} ∉ EW (since any two give blocks through w and p₀ -> same block of card 3 = {p₀, w, z}!)
  have hall_ge2 : ∀ w ∈ W, 2 ≤ (EW.filter fun e => w ∈ e).card := fun w hwW => by
    have hbad_le1 : ((W.erase w).filter fun z => ({w, z} : Block13) ∉ EW).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro z₁ h1 z₂ h2
      obtain ⟨hz1er, hnot1⟩ := mem_filter.mp h1
      obtain ⟨hz2er, hnot2⟩ := mem_filter.mp h2
      obtain ⟨D1, hD1E, hwD1, hz1D1, hp0D1⟩ := hpair_W w hwW z₁ (mem_of_mem_erase hz1er) (mem_erase.mp hz1er).1.symm hnot1
      obtain ⟨D2, hD2E, hwD2, hz2D2, hp0D2⟩ := hpair_W w hwW z₂ (mem_of_mem_erase hz2er) (mem_erase.mp hz2er).1.symm hnot2
      have hwp0 : w ≠ p₀ := fun h => (mem_sdiff.mp (mem_sdiff.mp hwW).1).2 (h ▸ hp0F)
      have hD12 : D1 = D2 := by
        by_contra hne
        have hsub : ({w, p₀} : Block13) ⊆ D1 ∩ D2 :=
          insert_subset (mem_inter.mpr ⟨hwD1, hwD2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hp0D1, hp0D2⟩))
        have hle := (card_le_card hsub).trans
          (hlin D1 (mem_filter.mp (mem_sdiff.mp hD1E).1).1 D2 (mem_filter.mp (mem_sdiff.mp hD2E).1).1 hne)
        rw [card_pair hwp0] at hle; omega
      have hD1_3 : D1.card = 3 := by
        have h1' : D1 ≠ b₁ := fun h => (mem_sdiff.mp hD1E).2 (h ▸ hb1C)
        have h2' : D1 ≠ b₂ := fun h => (mem_sdiff.mp hD1E).2 (h ▸ hb2C)
        have := hb3 D1 (mem_filter.mp (mem_sdiff.mp hD1E).1).1 h1' h2'
        have := (mem_filter.mp (mem_sdiff.mp hD1E).1).2; omega
      have hz1p0 : z₁ ≠ p₀ := fun h => (mem_sdiff.mp (mem_sdiff.mp (mem_of_mem_erase hz1er)).1).2 (h ▸ hp0F)
      have hD1eq : D1 = {w, p₀, z₁} := (eq_of_subset_of_card_le
        (insert_subset hwD1 (insert_subset hp0D1 (singleton_subset_iff.mpr hz1D1)))
        (by rw [card_insert_of_notMem (by simp [hwp0, (mem_erase.mp hz1er).1.symm]), card_pair hz1p0.symm, hD1_3])).symm
      have hz2D1 : z₂ ∈ D1 := hD12 ▸ hz2D2
      rcases (by simpa [hD1eq] using hz2D1 : z₂ = w ∨ z₂ = p₀ ∨ z₂ = z₁) with h | h | h
      · exact absurd h (mem_erase.mp hz2er).1
      · exact absurd h (fun h' => (mem_sdiff.mp (mem_sdiff.mp (mem_of_mem_erase hz2er)).1).2 (h' ▸ hp0F))
      · exact h.symm
    have hsp := card_filter_add_card_filter_not (s := W.erase w) (p := fun z => ({w, z} : Block13) ∈ EW)
    have her3 : (W.erase w).card = 3 := by rw [card_erase_of_mem hwW, hW4]
    have hgood_ge2 : 2 ≤ ((W.erase w).filter fun z => ({w, z} : Block13) ∈ EW).card := by omega
    have hinj : ((W.erase w).filter fun z => ({w, z} : Block13) ∈ EW).card ≤ (EW.filter fun e => w ∈ e).card := by
      refine card_le_card_of_injOn (fun z => ({w, z} : Block13))
        (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).2, mem_insert_self _ _⟩)
        (fun z₁ h1 z₂ h2 heq => by
          dsimp only at heq
          have hmem : z₁ ∈ ({w, z₂} : Block13) := heq ▸ mem_insert_of_mem (mem_singleton_self _)
          rcases (by simpa using hmem : z₁ = w ∨ z₁ = z₂) with h | h
          · exact absurd h (mem_erase.mp (mem_filter.mp h1).1).1
          · exact h)
    omega
  have heq : W.filter (fun w => 2 ≤ (EW.filter fun e => w ∈ e).card) = W :=
    filter_true_of_mem hall_ge2
  rw [heq, hW4]; omega

set_option maxHeartbeats 3200000 in
/-- Stage 1 for `k_4 = 2` Case 1 (`3 ≤ |W_hi|`, covering all of Hall-fail plus `K_3, paw, C_4, K_4 - e, K_4` in `E_W`):
color `Eq_lo` (`≤ 3` edges inside `T = Q \ W_hi`), greedily extend to `Eq_hi` (each has `deg_{Eq} < |List8|`),
then apply `color_K4_of_ge_deg_add_3` to `E_W`. -/
lemma eqq_color_k4_2_case1 (L : Finset Block13)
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
    (hhi3 : 3 ≤ (((Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
      fun w => 2 ≤ (((L.filter fun e => e.card = 2 ∧ e ⊆ Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)).filter
        fun e => e ⊆ (Finset.univ \ (Finset.univ.filter fun v : Fin 13 => (C.filter fun b => v ∈ b).card = 3)) \ (b₁ ∪ b₂)).filter
        fun e => w ∈ e).card).card) :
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
  let EW := EQQ.filter fun e => e ⊆ W
  let Eq := EQQ \ EW
  let Whi := W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card
  have hWhi3 : 3 ≤ Whi.card := hhi3
  clear hhi3
  let S7 (c : Fin 7) : Block13 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).biUnion id
  have hQ6 : Q.card = 6 := by rw [card_sdiff_of_subset (subset_univ F), card_univ, Fintype.card_fin, hF7]
  have hExt_le6 : Ext.card ≤ 6 := by rw [card_sdiff_of_subset hCL, hC7]; omega
  -- Basic b₁, b₂ outer point setup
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
  have hb12_disj_Q : Disjoint (b₁ ∩ Q) (b₂ ∩ Q) := by
    have hb1F3 : (b₁ ∩ F).card = 3 := hBF3 b₁ hb1C
    have hb2F3 : (b₂ ∩ F).card = 3 := hBF3 b₂ hb2C
    have hb12_int_F : (b₁ ∩ b₂ ∩ F).Nonempty := by
      obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (b₁ ∩ F).card)
      have hub1 : u ∈ b₁ := (mem_inter.mp hu).1; have huF : u ∈ F := (mem_inter.mp hu).2
      by_contra hno; rw [not_nonempty_iff_eq_empty] at hno
      have hdj12 : Disjoint (b₁ ∩ F) (b₂ ∩ F) := disjoint_left.mpr fun x h1 h2 =>
        notMem_empty x (hno ▸ mem_inter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩, (mem_inter.mp h1).2⟩)
      let Cu := (C.filter fun B => u ∈ B).erase b₁
      have hCu2 : Cu.card = 2 := by rw [card_erase_of_mem (mem_filter.mpr ⟨hb1C, hub1⟩), (mem_filter.mp huF).2]
      have hcov2 : ∀ v ∈ b₂ ∩ F, ∃ B ∈ Cu, v ∈ B := fun v hv => by
        have hvF := (mem_inter.mp hv).2
        have hvu : v ≠ u := fun h => disjoint_left.mp hdj12 hu (h ▸ hv)
        obtain ⟨B, hBC, huB, hvB⟩ := (fano_pair_covered_by_C L hlin C hCL hF7 hBF3).1 u huF v hvF hvu.symm
        have hBne1 : B ≠ b₁ := fun h => disjoint_left.mp hdj12 (mem_inter.mpr ⟨h ▸ hvB, hvF⟩) hv
        exact ⟨B, mem_erase.mpr ⟨hBne1, mem_filter.mpr ⟨hBC, huB⟩⟩, hvB⟩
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
    obtain ⟨p, hp⟩ := hb12_int_F
    refine disjoint_left.mpr fun x h1 h2 => ?_
    have hpx : p ≠ x := fun h => (mem_sdiff.mp (mem_inter.mp h1).2).2 (h ▸ (mem_inter.mp hp).2)
    have hsub : ({p, x} : Block13) ⊆ b₁ ∩ b₂ :=
      insert_subset (mem_inter.mp hp).1 (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp h1).1, (mem_inter.mp h2).1⟩))
    have hle := (card_le_card hsub).trans (hlin b₁ (mem_filter.mp (hCL hb1C)).1 b₂ (mem_filter.mp (hCL hb2C)).1 hb12)
    rw [card_pair hpx] at hle; omega
  have hW4 : W.card = 4 := by
    have h12 : (Q ∩ (b₁ ∪ b₂)).card = 2 := by
      have heq : Q ∩ (b₁ ∪ b₂) = (b₁ ∩ Q) ∪ (b₂ ∩ Q) := by rw [inter_comm, union_inter_distrib_right]
      rw [heq, card_union_of_disjoint hb12_disj_Q, hbQ1 b₁ hb1C hb1c, hbQ1 b₂ hb2C hb2c]
    have hsd : W.card + (Q ∩ (b₁ ∪ b₂)).card = Q.card := card_sdiff_add_card_inter Q (b₁ ∪ b₂)
    omega
  -- Forb7 and Forb8
  let Forb7 (u : Fin 13) : Finset (Fin 7) := Finset.univ.filter fun c => u ∈ S7 c
  let Forb8 (u : Fin 13) : Finset (Fin 8) := Finset.univ.filter fun c => u ∈ S c
  have hS_cast : ∀ c : Fin 7, S (Fin.castSucc c) = S7 c := fun c => by
    ext x; simp only [S, S7, c8, mem_biUnion, mem_filter, id_eq]
    constructor
    · rintro ⟨b, ⟨hbL3, _, hcb⟩, hxb⟩
      exact ⟨b, ⟨hbL3, hbL3, Fin.castSucc_injective 7 hcb⟩, hxb⟩
    · rintro ⟨b, ⟨hbL3, _, hcb⟩, hxb⟩
      exact ⟨b, ⟨hbL3, hbL3, congrArg Fin.castSucc hcb⟩, hxb⟩
  have hS7_empty : S ⟨7, by omega⟩ = ∅ := by
    ext x; simp only [S, c8, mem_biUnion, mem_filter, notMem_empty, iff_false]
    rintro ⟨b, ⟨_, hbL3, hcb⟩, _⟩
    have hval := congrArg Fin.val hcb; simp at hval
    have := (c3 ⟨b, hbL3⟩).2; omega
  have hForb8_eq_card : ∀ u : Fin 13, (Forb8 u).card = (Forb7 u).card := fun u => by
    have hlt7 : ∀ c ∈ Forb8 u, c.1 < 7 := fun c hc => by
      by_contra hge
      have hc7 : c = ⟨7, by omega⟩ := Fin.ext (by change c.1 = 7; have := c.2; omega)
      have huS := (mem_filter.mp hc).2
      rw [hc7, hS7_empty] at huS; exact notMem_empty u huS
    refine card_bij (fun c hc => ⟨c.1, hlt7 c hc⟩)
      (fun c hc => by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        have hceq : Fin.castSucc (⟨c.1, hlt7 c hc⟩ : Fin 7) = c := Fin.ext rfl
        have huS := (mem_filter.mp hc).2
        rw [← hS_cast, hceq]; exact huS)
      (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
      (fun c hc => ⟨Fin.castSucc c, mem_filter.mpr ⟨mem_univ _, by rw [hS_cast]; exact (mem_filter.mp hc).2⟩, Fin.ext rfl⟩)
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
  have hdeg_plus_Forb : ∀ u ∈ Q,
      (EQQ.filter fun e => u ∈ e).card + (Forb8 u).card ≤ 5 + (if u ∈ b₁ ∪ b₂ then 1 else 0) := fun u huQ => by
    have hqu : (EQQ.filter fun e => u ∈ e).card +
        (Ext.filter fun b => u ∈ b).card +
        (Ext.filter fun b => u ∈ b ∧ b ⊆ Q).card +
        (Ext.filter fun b => u ∈ b ∧ b.card = 4).card = 5 := by
      convert (fano_q_deg_identities L hsize hlin hcov hb4 C hCL hF7 hBF3 hDF1 u huQ).1
    have hf := hForb7_le u huQ; have heq8 := hForb8_eq_card u
    dsimp only [EQQ, Ext, L3, Q, F] at hqu hf ⊢; omega
  let List7 (e : Block13) : Finset (Fin 7) := Finset.univ.filter fun c => Disjoint e (S7 c)
  let List8 (e : Block13) : Finset (Fin 8) := Finset.univ.filter fun c => Disjoint e (S c)
  have hList7_ge : ∀ u v : Fin 13, 7 - ((Forb7 u).card + (Forb7 v).card) ≤ (List7 {u, v}).card := fun u v => by
    have hsub : Finset.univ \ (Forb7 u ∪ Forb7 v) ⊆ List7 {u, v} := fun c hc => by
      refine mem_filter.mpr ⟨mem_univ c, disjoint_left.mpr fun x hx hxS => ?_⟩
      rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
      · exact (mem_sdiff.mp hc).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
      · exact (mem_sdiff.mp hc).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_union_le (Forb7 u) (Forb7 v); omega
  have hList8_ge : ∀ u v : Fin 13, 8 - ((Forb8 u).card + (Forb8 v).card) ≤ (List8 {u, v}).card := fun u v => by
    have hsub : Finset.univ \ (Forb8 u ∪ Forb8 v) ⊆ List8 {u, v} := fun c hc => by
      refine mem_filter.mpr ⟨mem_univ c, disjoint_left.mpr fun x hx hxS => ?_⟩
      rcases (by simpa using hx : x = u ∨ x = v) with rfl | rfl
      · exact (mem_sdiff.mp hc).2 (mem_union_left _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
      · exact (mem_sdiff.mp hc).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ c, hxS⟩))
    have h1 := card_le_card hsub
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_union_le (Forb8 u) (Forb8 v); omega
  -- Split Eq into Eq_hi (hits Whi) and Eq_lo (⊆ T = Q \ Whi, |T| ≤ 3!)
  let T := Q \ Whi
  have hT_le3 : T.card ≤ 3 := by
    have hsub : Whi ⊆ Q := (filter_subset _ _).trans sdiff_subset
    rw [card_sdiff_of_subset hsub, hQ6]; omega
  let Eq_lo := Eq.filter fun e => e ⊆ T
  let Eq_hi := Eq \ Eq_lo
  -- Step 1: Color Eq_lo (⊆ pairs of T, |T| ≤ 3 -> |Eq_lo| ≤ 3!) in Fin 8!
  have hB7_m := k4_2_B7_matching L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3
  have hcol_lo : ∃ col0 : Block13 → Fin 8,
      (∀ e ∈ Eq_lo, Disjoint e (S (col0 e))) ∧
      (∀ e₁ ∈ Eq_lo, ∀ e₂ ∈ Eq_lo, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col0 e₁ ≠ col0 e₂) := by
    have hEq_lo_le3 : Eq_lo.card ≤ 3 := by
      -- Every e ∈ Eq_lo has card 2 and e ⊆ T (|T| ≤ 3), so |Eq_lo| ≤ C(3, 2) = 3!
      have hsub : Eq_lo ⊆ T.powersetCard 2 := fun e he =>
        mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2.1⟩
      have hle := (card_le_card hsub).trans (by rw [card_powersetCard])
      have hch : T.card.choose 2 ≤ 3 := by
        interval_cases hTc : T.card <;> decide
      omega
    have h7_disj : ∀ e : Block13, Disjoint e (S ⟨7, by omega⟩) := fun e => by rw [hS7_empty]; exact disjoint_empty_right e
    by_cases hle1 : Eq_lo.card ≤ 1
    · refine ⟨fun _ => ⟨7, by omega⟩, fun e _ => h7_disj e, fun e₁ h1 e₂ h2 hne _ => ?_⟩
      have h2le : 2 ≤ Eq_lo.card := by rw [← card_pair hne]; exact card_le_card (insert_subset h1 (singleton_subset_iff.mpr h2))
      omega
    · by_cases h2c : Eq_lo.card = 2
      · obtain ⟨e₁, e₂, he12, hEq2⟩ := card_eq_two.mp h2c
        have he1 : e₁ ∈ Eq_lo := hEq2 ▸ mem_insert_self _ _
        have he2 : e₂ ∈ Eq_lo := hEq2 ▸ mem_insert_of_mem (mem_singleton_self _)
        by_cases hdj : Disjoint e₁ e₂
        · refine ⟨fun _ => ⟨7, by omega⟩, fun e _ => h7_disj e, fun a ha b hb hne hint => ?_⟩
          rcases (by simpa [hEq2] using ha : a = e₁ ∨ a = e₂) with ha1 | ha2 <;>
            rcases (by simpa [hEq2] using hb : b = e₁ ∨ b = e₂) with hb1 | hb2
          · exact absurd (ha1.trans hb1.symm) hne
          · rw [ha1, hb2] at hint; obtain ⟨x, hx⟩ := hint; exact absurd (mem_inter.mp hx).2 (disjoint_left.mp hdj (mem_inter.mp hx).1)
          · rw [ha2, hb1] at hint; obtain ⟨x, hx⟩ := hint; exact absurd (mem_inter.mp hx).1 (disjoint_left.mp hdj (mem_inter.mp hx).2)
          · exact absurd (ha2.trans hb2.symm) hne
        · -- e₁ and e₂ overlap -> by k4_2_B7_matching, at least one is NOT in B7 -> has c ∈ List7!
          have he1E : e₁ ∈ EQQ := (mem_sdiff.mp (mem_filter.mp he1).1).1
          have he2E : e₂ ∈ EQQ := (mem_sdiff.mp (mem_filter.mp he2).1).1
          have hex_c : (∃ c : Fin 7, Disjoint e₁ (S7 c)) ∨ (∃ c : Fin 7, Disjoint e₂ (S7 c)) := by
            by_contra hno; push Not at hno
            exact hdj (hB7_m.2 e₁ (mem_filter.mpr ⟨he1E, hno.1⟩) e₂ (mem_filter.mpr ⟨he2E, hno.2⟩) he12)
          rcases hex_c with ⟨c1, hc1⟩ | ⟨c2, hc2⟩
          · refine ⟨fun e => if e = e₁ then Fin.castSucc c1 else ⟨7, by omega⟩, fun e he => ?_, fun a ha b hb hne _ => ?_⟩
            · dsimp only
              rcases (by simpa [hEq2] using he : e = e₁ ∨ e = e₂) with he1' | he2'
              · rw [he1', if_pos rfl, hS_cast]; exact hc1
              · rw [he2', if_neg he12.symm]; exact h7_disj e₂
            · dsimp only
              rcases (by simpa [hEq2] using ha : a = e₁ ∨ a = e₂) with ha1 | ha2 <;>
                rcases (by simpa [hEq2] using hb : b = e₁ ∨ b = e₂) with hb1 | hb2
              · exact absurd (ha1.trans hb1.symm) hne
              · rw [ha1, hb2, if_pos rfl, if_neg he12.symm]; intro h; have := congrArg Fin.val h; simp at this; have := c1.2; omega
              · rw [ha2, hb1, if_neg he12.symm, if_pos rfl]; intro h; have := congrArg Fin.val h; simp at this; have := c1.2; omega
              · exact absurd (ha2.trans hb2.symm) hne
          · refine ⟨fun e => if e = e₂ then Fin.castSucc c2 else ⟨7, by omega⟩, fun e he => ?_, fun a ha b hb hne _ => ?_⟩
            · dsimp only
              rcases (by simpa [hEq2] using he : e = e₁ ∨ e = e₂) with he1' | he2'
              · rw [he1', if_neg he12]; exact h7_disj e₁
              · rw [he2', if_pos rfl, hS_cast]; exact hc2
            · dsimp only
              rcases (by simpa [hEq2] using ha : a = e₁ ∨ a = e₂) with ha1 | ha2 <;>
                rcases (by simpa [hEq2] using hb : b = e₁ ∨ b = e₂) with hb1 | hb2
              · exact absurd (ha1.trans hb1.symm) hne
              · rw [ha1, hb2, if_neg he12, if_pos rfl]; intro h; have := congrArg Fin.val h; simp at this; have := c2.2; omega
              · rw [ha2, hb1, if_pos rfl, if_neg he12]; intro h; have := congrArg Fin.val h; simp at this; have := c2.2; omega
              · exact absurd (ha2.trans hb2.symm) hne
      · -- Eq_lo.card = 3 -> T.card = 3 (triangle {a, b, c} in EQQ!)
        have hEq3 : Eq_lo.card = 3 := by omega
        have hT3 : T.card = 3 := by
          have hsub : Eq_lo ⊆ T.powersetCard 2 := fun e he =>
            mem_powersetCard.mpr ⟨(mem_filter.mp he).2, (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2.1⟩
          have hle := (card_le_card hsub).trans (by rw [card_powersetCard])
          by_contra hne
          have hle2 : T.card ≤ 2 := by omega
          have hch : T.card.choose 2 ≤ 1 := by interval_cases T.card <;> decide
          omega
        obtain ⟨v1, v2, v3, hv12, hv13, hv23, hTeq⟩ := card_eq_three.mp hT3
        -- Every pair in T is in Eq_lo!
        have hEq_eq_T : Eq_lo = {{v1, v2}, {v2, v3}, {v1, v3}} := by
          have hsub : Eq_lo ⊆ {{v1, v2}, {v2, v3}, {v1, v3}} := fun e he => by
            obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2.1
            have hx : x = v1 ∨ x = v2 ∨ x = v3 := by simpa [hTeq] using (mem_filter.mp he).2 (hexy ▸ mem_insert_self _ _)
            have hy : y = v1 ∨ y = v2 ∨ y = v3 := by simpa [hTeq] using (mem_filter.mp he).2 (hexy ▸ mem_insert_of_mem (mem_singleton_self _))
            rw [hexy]
            rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
            · exact absurd rfl hxy
            · simp
            · simp
            · simp [pair_comm]
            · exact absurd rfl hxy
            · simp
            · simp [pair_comm]
            · simp [pair_comm]
            · exact absurd rfl hxy
          have h3le : ({{v1, v2}, {v2, v3}, {v1, v3}} : Finset Block13).card ≤ 3 :=
            (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (by simp)) 1)
          exact eq_of_subset_of_card_le hsub (by omega)
        -- All 3 pairs of T are in EQQ, so Ext(v1), Ext(v2), Ext(v3) are pairwise disjoint -> sum of d_Ext ≤ 6 -> sum of |Forb7| ≤ 8!
        have hExt_disj : ∀ a b : Fin 13, ({a, b} : Block13) ∈ EQQ → a ≠ b →
            Disjoint (Ext.filter fun D => a ∈ D) (Ext.filter fun D => b ∈ D) := fun a b habE hab =>
          disjoint_left.mpr fun D hDa hDb => by
            have hDL := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hDa).1).1).1
            have hD3 := (mem_filter.mp (mem_sdiff.mp (mem_filter.mp hDa).1).1).2
            have heL := (mem_filter.mp habE).1
            have hne : ({a, b} : Block13) ≠ D := fun h => by rw [← h, card_pair hab] at hD3; omega
            have hsub : ({a, b} : Block13) ⊆ {a, b} ∩ D :=
              insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, (mem_filter.mp hDa).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), (mem_filter.mp hDb).2⟩))
            have hle := (card_le_card hsub).trans (hlin _ heL D hDL hne)
            rw [card_pair hab] at hle; omega
        have he12E : ({v1, v2} : Block13) ∈ EQQ := (mem_sdiff.mp (mem_filter.mp (hEq_eq_T ▸ mem_insert_self _ _)).1).1
        have he23E : ({v2, v3} : Block13) ∈ EQQ := (mem_sdiff.mp (mem_filter.mp (hEq_eq_T ▸ mem_insert_of_mem (mem_insert_self _ _))).1).1
        have he13E : ({v1, v3} : Block13) ∈ EQQ := (mem_sdiff.mp (mem_filter.mp (hEq_eq_T ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1).1
        have hsum_dExt : (Ext.filter fun D => v1 ∈ D).card + (Ext.filter fun D => v2 ∈ D).card + (Ext.filter fun D => v3 ∈ D).card ≤ 6 := by
          have hd12 := hExt_disj v1 v2 he12E hv12
          have hd13 := hExt_disj v1 v3 he13E hv13
          have hd23 := hExt_disj v2 v3 he23E hv23
          have hdj : Disjoint ((Ext.filter fun D => v1 ∈ D) ∪ (Ext.filter fun D => v2 ∈ D)) (Ext.filter fun D => v3 ∈ D) :=
            disjoint_union_left.mpr ⟨hd13, hd23⟩
          have hsub_u : ((Ext.filter fun D => v1 ∈ D) ∪ (Ext.filter fun D => v2 ∈ D)) ∪ (Ext.filter fun D => v3 ∈ D) ⊆ Ext :=
            union_subset (union_subset (filter_subset _ Ext) (filter_subset _ Ext)) (filter_subset _ Ext)
          have hle := (card_le_card hsub_u).trans hExt_le6
          rw [card_union_of_disjoint hdj, card_union_of_disjoint hd12] at hle; exact hle
        have hv1Q : v1 ∈ Q := (mem_sdiff.mp (hTeq ▸ mem_insert_self _ _)).1
        have hv2Q : v2 ∈ Q := (mem_sdiff.mp (hTeq ▸ mem_insert_of_mem (mem_insert_self _ _))).1
        have hv3Q : v3 ∈ Q := (mem_sdiff.mp (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))).1
        have hnot_all3 : ¬ (v1 ∈ b₁ ∪ b₂ ∧ v2 ∈ b₁ ∪ b₂ ∧ v3 ∈ b₁ ∪ b₂) := fun ⟨h1, h2, h3⟩ => by
          have h12 : ((b₁ ∪ b₂) ∩ Q).card = 2 := by
            have heq : (b₁ ∪ b₂) ∩ Q = (b₁ ∩ Q) ∪ (b₂ ∩ Q) := union_inter_distrib_right b₁ b₂ Q
            rw [heq, card_union_of_disjoint hb12_disj_Q, hbQ1 b₁ hb1C hb1c, hbQ1 b₂ hb2C hb2c]
          have hsub : T ⊆ (b₁ ∪ b₂) ∩ Q := fun x hx => by
            rcases (by simpa [hTeq] using hx : x = v1 ∨ x = v2 ∨ x = v3) with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨h1, hv1Q⟩
            · exact mem_inter.mpr ⟨h2, hv2Q⟩
            · exact mem_inter.mpr ⟨h3, hv3Q⟩
          have := card_le_card hsub; omega
        have hsum_F8 : (Forb7 v1).card + (Forb7 v2).card + (Forb7 v3).card ≤ 8 := by
          have hf1 := hForb7_le v1 hv1Q; have hf2 := hForb7_le v2 hv2Q; have hf3 := hForb7_le v3 hv3Q
          have hcnt2 : (if v1 ∈ b₁ ∪ b₂ then 1 else 0) + (if v2 ∈ b₁ ∪ b₂ then 1 else 0) + (if v3 ∈ b₁ ∪ b₂ then 1 else 0) ≤ 2 := by
            split_ifs with h1 h2 h3
            · exact absurd ⟨h1, h2, h3⟩ hnot_all3
            all_goals omega
          omega
        -- Every w ∈ T has deg_EQQ(w) ≥ 2 -> |Forb7 w| ≤ 4!
        have hForb_T_le4 : ∀ w ∈ T, (Forb7 w).card ≤ 4 := fun w hw => by
          have hwQ : w ∈ Q := (mem_sdiff.mp hw).1
          have hdw := hdeg_plus_Forb w hwQ; have h87 := hForb8_eq_card w
          have h2e : 2 ≤ (EQQ.filter fun e => w ∈ e).card := by
            rcases (by simpa [hTeq] using hw : w = v1 ∨ w = v2 ∨ w = v3) with hw1 | hw2 | hw3
            · rw [hw1]
              have hne : ({v1, v2} : Block13) ≠ {v1, v3} := fun h => by
                have : v2 ∈ ({v1, v3} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases (by simpa using this : v2 = v1 ∨ v2 = v3) with h' | h' <;> [exact hv12 h'.symm; exact hv23 h']
              have hsub : ({{v1, v2}, {v1, v3}} : Finset Block13) ⊆ EQQ.filter fun e => v1 ∈ e :=
                insert_subset (mem_filter.mpr ⟨he12E, mem_insert_self _ _⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨he13E, mem_insert_self _ _⟩))
              have := card_le_card hsub; rw [card_pair hne] at this; exact this
            · rw [hw2]
              have hne : ({v1, v2} : Block13) ≠ {v2, v3} := fun h => by
                have : v1 ∈ ({v2, v3} : Block13) := h ▸ mem_insert_self _ _
                rcases (by simpa using this : v1 = v2 ∨ v1 = v3) with h' | h' <;> [exact hv12 h'; exact hv13 h']
              have hsub : ({{v1, v2}, {v2, v3}} : Finset Block13) ⊆ EQQ.filter fun e => v2 ∈ e :=
                insert_subset (mem_filter.mpr ⟨he12E, mem_insert_of_mem (mem_singleton_self _)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨he23E, mem_insert_self _ _⟩))
              have := card_le_card hsub; rw [card_pair hne] at this; exact this
            · rw [hw3]
              have hne : ({v2, v3} : Block13) ≠ {v1, v3} := fun h => by
                have : v2 ∈ ({v1, v3} : Block13) := h ▸ mem_insert_self _ _
                rcases (by simpa using this : v2 = v1 ∨ v2 = v3) with h' | h' <;> [exact hv12 h'.symm; exact hv23 h']
              have hsub : ({{v2, v3}, {v1, v3}} : Finset Block13) ⊆ EQQ.filter fun e => v3 ∈ e :=
                insert_subset (mem_filter.mpr ⟨he23E, mem_insert_of_mem (mem_singleton_self _)⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨he13E, mem_insert_of_mem (mem_singleton_self _)⟩))
              have := card_le_card hsub; rw [card_pair hne] at this; exact this
          have hif : (if w ∈ b₁ ∪ b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
          omega
        have hf1_le4 : (Forb7 v1).card ≤ 4 := hForb_T_le4 v1 (hTeq ▸ mem_insert_self _ _)
        have hf2_le4 : (Forb7 v2).card ≤ 4 := hForb_T_le4 v2 (hTeq ▸ mem_insert_of_mem (mem_insert_self _ _))
        have hf3_le4 : (Forb7 v3).card ≤ 4 := hForb_T_le4 v3 (hTeq ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
        -- Pick x ∈ {v1, v2, v3} minimizing |Forb7 x| -> color opposite edge 7, other two distinct in List7!
        have htri_col : ∀ x y z : Fin 13, x ≠ y → x ≠ z → y ≠ z →
            Eq_lo = {{x, y}, {x, z}, {y, z}} →
            (Forb7 x).card ≤ (Forb7 y).card → (Forb7 x).card ≤ (Forb7 z).card →
            (Forb7 y).card ≤ 4 → (Forb7 z).card ≤ 4 →
            (Forb7 x).card + (Forb7 y).card + (Forb7 z).card ≤ 8 →
            ∃ col0 : Block13 → Fin 8,
              (∀ e ∈ Eq_lo, Disjoint e (S (col0 e))) ∧
              (∀ e₁ ∈ Eq_lo, ∀ e₂ ∈ Eq_lo, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col0 e₁ ≠ col0 e₂) :=
          fun x y z hxy hxz hyz heq_xyz hle_y hle_z hy4 hz4 hsum8 => by
            have hLxy := hList7_ge x y; have hLxz := hList7_ge x z
            have h2col : ∃ c1 ∈ List7 {x, y}, ∃ c2 ∈ List7 {x, z}, c1 ≠ c2 := by
              by_cases hbig : 2 ≤ (List7 {x, y}).card
              · obtain ⟨c2, hc2⟩ := card_pos.mp (by omega : 0 < (List7 {x, z}).card)
                have hrem : 1 ≤ ((List7 {x, y}).erase c2).card := by
                  by_cases h : c2 ∈ List7 {x, y}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
                obtain ⟨c1, hc1⟩ := card_pos.mp hrem
                exact ⟨c1, mem_of_mem_erase hc1, c2, hc2, (mem_erase.mp hc1).1⟩
              · obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (List7 {x, y}).card)
                have hrem : 1 ≤ ((List7 {x, z}).erase c1).card := by
                  by_cases h : c1 ∈ List7 {x, z}; rw [card_erase_of_mem h]; omega; rw [erase_eq_of_notMem h]; omega
                obtain ⟨c2, hc2⟩ := card_pos.mp hrem
                exact ⟨c1, hc1, c2, mem_of_mem_erase hc2, (mem_erase.mp hc2).1.symm⟩
            obtain ⟨c1, hc1, c2, hc2, hc12⟩ := h2col
            have hne_xy_xz : ({x, y} : Block13) ≠ {x, z} := fun h => by
              have : y ∈ ({x, z} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
              rcases (by simpa using this : y = x ∨ y = z) with h' | h' <;> [exact hxy h'.symm; exact hyz h']
            have hne_xy_yz : ({x, y} : Block13) ≠ {y, z} := fun h => by
              have : x ∈ ({y, z} : Block13) := h ▸ mem_insert_self _ _
              rcases (by simpa using this : x = y ∨ x = z) with h' | h' <;> [exact hxy h'; exact hxz h']
            have hne_xz_yz : ({x, z} : Block13) ≠ {y, z} := fun h => by
              have : x ∈ ({y, z} : Block13) := h ▸ mem_insert_self _ _
              rcases (by simpa using this : x = y ∨ x = z) with h' | h' <;> [exact hxy h'; exact hxz h']
            refine ⟨fun e => if e = {x, y} then Fin.castSucc c1 else if e = {x, z} then Fin.castSucc c2 else ⟨7, by omega⟩,
              fun e he => ?_, fun e1 h1 e2 h2 hne _ => ?_⟩
            · dsimp only
              rcases (by simpa [heq_xyz] using he : e = {x, y} ∨ e = {x, z} ∨ e = {y, z}) with rfl | rfl | rfl
              · rw [if_pos rfl, hS_cast]; exact (mem_filter.mp hc1).2
              · rw [if_neg hne_xy_xz.symm, if_pos rfl, hS_cast]; exact (mem_filter.mp hc2).2
              · rw [if_neg hne_xy_yz.symm, if_neg hne_xz_yz.symm]; exact h7_disj {y, z}
            · dsimp only
              have hne17 : Fin.castSucc c1 ≠ (⟨7, by omega⟩ : Fin 8) := fun h => by have := congrArg Fin.val h; simp at this; have := c1.2; omega
              have hne27 : Fin.castSucc c2 ≠ (⟨7, by omega⟩ : Fin 8) := fun h => by have := congrArg Fin.val h; simp at this; have := c2.2; omega
              have hne12' : Fin.castSucc c1 ≠ Fin.castSucc c2 := fun h => hc12 (Fin.castSucc_injective 7 h)
              rcases (by simpa [heq_xyz] using h1 : e1 = {x, y} ∨ e1 = {x, z} ∨ e1 = {y, z}) with rfl | rfl | rfl <;>
                rcases (by simpa [heq_xyz] using h2 : e2 = {x, y} ∨ e2 = {x, z} ∨ e2 = {y, z}) with rfl | rfl | rfl
              · exact absurd rfl hne
              · rw [if_pos rfl, if_neg hne_xy_xz.symm, if_pos rfl]; exact hne12'
              · rw [if_pos rfl, if_neg hne_xy_yz.symm, if_neg hne_xz_yz.symm]; exact hne17
              · rw [if_neg hne_xy_xz.symm, if_pos rfl, if_pos rfl]; exact hne12'.symm
              · exact absurd rfl hne
              · rw [if_neg hne_xy_xz.symm, if_pos rfl, if_neg hne_xy_yz.symm, if_neg hne_xz_yz.symm]; exact hne27
              · rw [if_neg hne_xy_yz.symm, if_neg hne_xz_yz.symm, if_pos rfl]; exact hne17.symm
              · rw [if_neg hne_xy_yz.symm, if_neg hne_xz_yz.symm, if_neg hne_xy_xz.symm, if_pos rfl]; exact hne27.symm
              · exact absurd rfl hne
        rcases le_total (Forb7 v1).card (Forb7 v2).card with h12 | h21
        · rcases le_total (Forb7 v1).card (Forb7 v3).card with h13 | h31
          · refine htri_col v1 v2 v3 hv12 hv13 hv23 ?_ h12 h13 hf2_le4 hf3_le4 hsum_F8
            rw [hEq_eq_T]; ext e; simp only [mem_insert, mem_singleton]
            exact ⟨by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h),
              by rintro (h | h | h); exact Or.inl h; exact Or.inr (Or.inr h); exact Or.inr (Or.inl h)⟩
          · refine htri_col v3 v1 v2 hv13.symm hv23.symm hv12 ?_ h31 (h31.trans h12) hf1_le4 hf2_le4 (by omega)
            rw [hEq_eq_T, pair_comm v3 v1, pair_comm v3 v2]; ext e; simp only [mem_insert, mem_singleton]
            exact ⟨by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
              by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩
        · rcases le_total (Forb7 v2).card (Forb7 v3).card with h23 | h32
          · refine htri_col v2 v1 v3 hv12.symm hv23 hv13 ?_ h21 h23 hf1_le4 hf3_le4 (by omega)
            rw [hEq_eq_T, pair_comm v2 v1]
          · refine htri_col v3 v1 v2 hv13.symm hv23.symm hv12 ?_ (h32.trans h21) h32 hf1_le4 hf2_le4 (by omega)
            rw [hEq_eq_T, pair_comm v3 v1, pair_comm v3 v2]; ext e; simp only [mem_insert, mem_singleton]
            exact ⟨by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h,
              by rintro (h | h | h); exact Or.inr (Or.inr h); exact Or.inr (Or.inl h); exact Or.inl h⟩
  obtain ⟨col_lo, hcol_lo_d, hcol_lo_p⟩ := hcol_lo
  -- Step 2: Every edge e ∈ Eq_hi hits Whi (and is in Eq, so hits b₁ ∪ b₂ too!) -> deg_{Eq}(e) < |List8 e|!
  have hhi_lt : ∀ e ∈ Eq_hi, ((Eq.erase e).filter fun e' => (e ∩ e').Nonempty).card < (List8 e).card := fun e he => by
    have heEq : e ∈ Eq := (mem_sdiff.mp he).1
    have heNotT : ¬ e ⊆ T := fun hsub => (mem_sdiff.mp he).2 (mem_filter.mpr ⟨heEq, hsub⟩)
    have heEQQ : e ∈ EQQ := (mem_sdiff.mp heEq).1
    have heNotW : ¬ e ⊆ W := fun hsub => (mem_sdiff.mp heEq).2 (mem_filter.mpr ⟨heEQQ, hsub⟩)
    obtain ⟨u, v, huv, heuv⟩ := card_eq_two.mp (mem_filter.mp heEQQ).2.1
    have heQ := (mem_filter.mp heEQQ).2.2
    have huQ : u ∈ Q := heQ (heuv ▸ mem_insert_self _ _)
    have hvQ : v ∈ Q := heQ (heuv ▸ mem_insert_of_mem (mem_singleton_self _))
    -- One endpoint is in Whi (⊆ W), the other is in Q \ W = Q ∩ (b₁ ∪ b₂)!
    have hex_w : ∃ w ∈ e, w ∈ Whi := by
      by_contra hall; push Not at hall
      apply heNotT; intro x hx; exact mem_sdiff.mpr ⟨heQ hx, hall x hx⟩
    have hex_q : ∃ q ∈ e, q ∉ W := by
      by_contra hall; push Not at hall; exact heNotW hall
    obtain ⟨w, hwe, hwWhi⟩ := hex_w; obtain ⟨q, hqe, hqnW⟩ := hex_q
    have hwW : w ∈ W := (mem_filter.mp hwWhi).1
    have hwq : w ≠ q := fun h => hqnW (h ▸ hwW)
    have hewq : e = {q, w} := (eq_of_subset_of_card_le (insert_subset hqe (singleton_subset_iff.mpr hwe))
      (by rw [card_pair hwq.symm, (mem_filter.mp heEQQ).2.1])).symm
    have hqQ : q ∈ Q := heQ hqe; have hwQ : w ∈ Q := heQ hwe
    have hsp := edge_nbr_card_split EQQ (fun x hx => (mem_filter.mp hx).2.1) Eq sdiff_subset e heEq q w hewq hwq.symm
    rw [hsp, hewq]
    have hL := hList8_ge q w
    have hdq := hdeg_plus_Forb q hqQ
    have hdw := hdeg_plus_Forb w hwQ
    have hwn12 : w ∉ b₁ ∪ b₂ := (mem_sdiff.mp hwW).2
    rw [if_neg hwn12, add_zero] at hdw
    -- Split EQQ.filter (w ∈ ·) into Eq.filter and EW.filter!
    have hdw_split : (Eq.filter fun e' => w ∈ e').card + (EW.filter fun e' => w ∈ e').card = (EQQ.filter fun e' => w ∈ e').card := by
      have hdj : Disjoint (Eq.filter fun e' => w ∈ e') (EW.filter fun e' => w ∈ e') :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hun : (Eq.filter fun e' => w ∈ e') ∪ (EW.filter fun e' => w ∈ e') = EQQ.filter fun e' => w ∈ e' := by
        ext x; simp only [Eq, EW, mem_union, mem_filter, mem_sdiff]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    have hdw_EW : 2 ≤ (EW.filter fun e' => w ∈ e').card := (mem_filter.mp hwWhi).2
    have hdq_le : ((Eq.erase ({q, w} : Block13)).filter fun e' => q ∈ e').card + 1 ≤ (EQQ.filter fun e' => q ∈ e').card := by
      have hsub : (Eq.erase ({q, w} : Block13)).filter (fun e' => q ∈ e') ⊆ (EQQ.filter fun e' => q ∈ e').erase ({q, w} : Block13) := fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1,
          mem_filter.mpr ⟨sdiff_subset (mem_of_mem_erase (mem_filter.mp hx).1), (mem_filter.mp hx).2⟩⟩
      have h1 := card_le_card hsub
      have hmem : ({q, w} : Block13) ∈ EQQ.filter fun e' => q ∈ e' := mem_filter.mpr ⟨hewq ▸ heEQQ, mem_insert_self _ _⟩
      rw [card_erase_of_mem hmem] at h1
      have hpos : 1 ≤ (EQQ.filter fun e' => q ∈ e').card := card_pos.mpr ⟨{q, w}, hmem⟩
      omega
    have hdw_le : ((Eq.erase ({q, w} : Block13)).filter fun e' => w ∈ e').card + 1 ≤ (Eq.filter fun e' => w ∈ e').card := by
      have hsub : (Eq.erase ({q, w} : Block13)).filter (fun e' => w ∈ e') ⊆ (Eq.filter fun e' => w ∈ e').erase ({q, w} : Block13) := fun x hx =>
        mem_erase.mpr ⟨(mem_erase.mp (mem_filter.mp hx).1).1,
          mem_filter.mpr ⟨mem_of_mem_erase (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩⟩
      have h1 := card_le_card hsub
      have hmem : ({q, w} : Block13) ∈ Eq.filter fun e' => w ∈ e' := mem_filter.mpr ⟨hewq ▸ heEq, mem_insert_of_mem (mem_singleton_self _)⟩
      rw [card_erase_of_mem hmem] at h1
      have hpos : 1 ≤ (Eq.filter fun e' => w ∈ e').card := card_pos.mpr ⟨{q, w}, hmem⟩
      omega
    have hq_if : (if q ∈ b₁ ∪ b₂ then 1 else 0) ≤ 1 := by split_ifs <;> omega
    have hgoal_rw : ((Eq.erase ({q, w} : Block13)).filter fun e' => q ∈ e').card +
        ((Eq.erase ({q, w} : Block13)).filter fun e' => w ∈ e').card < (List8 {q, w}).card := by omega
    exact hgoal_rw
  -- Extend col_lo across Eq_hi by induction on H.card!
  have hcol_Eq : ∃ col_q : Block13 → Fin 8,
      (∀ e ∈ Eq, Disjoint e (S (col_q e))) ∧
      (∀ e₁ ∈ Eq, ∀ e₂ ∈ Eq, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col_q e₁ ≠ col_q e₂) := by
    suffices h : ∀ n : ℕ, ∀ H : Finset Block13, H ⊆ Eq_hi → H.card = n →
        ∃ col_q : Block13 → Fin 8,
          (∀ e ∈ Eq_lo ∪ H, Disjoint e (S (col_q e))) ∧
          (∀ e₁ ∈ Eq_lo ∪ H, ∀ e₂ ∈ Eq_lo ∪ H, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col_q e₁ ≠ col_q e₂) by
      obtain ⟨col_q, hd, hp⟩ := h Eq_hi.card Eq_hi (Subset.refl _) rfl
      have hun : Eq_lo ∪ Eq_hi = Eq := union_sdiff_of_subset (filter_subset _ _)
      rw [hun] at hd hp; exact ⟨col_q, hd, hp⟩
    intro n; induction n with
    | zero =>
      intro H _ hH0; rw [card_eq_zero.mp hH0, union_empty]; exact ⟨col_lo, hcol_lo_d, hcol_lo_p⟩
    | succ n ih =>
      intro H hHsub hHn
      obtain ⟨e0, he0H⟩ := card_pos.mp (by omega : 0 < H.card)
      obtain ⟨col', hcol'd, hcol'p⟩ := ih (H.erase e0) ((erase_subset _ _).trans hHsub) (by rw [card_erase_of_mem he0H, hHn]; omega)
      have hlt := hhi_lt e0 (hHsub he0H)
      let Sprev := Eq_lo ∪ H.erase e0
      have hSprev_sub : Sprev ⊆ Eq.erase e0 := fun e he => by
        rcases mem_union.mp he with h1 | h2
        · exact mem_erase.mpr ⟨fun h => (mem_sdiff.mp (hHsub he0H)).2 (h ▸ h1), (mem_filter.mp h1).1⟩
        · exact mem_erase.mpr ⟨(mem_erase.mp h2).1, (mem_sdiff.mp (hHsub (mem_of_mem_erase h2))).1⟩
      let used := (Sprev.filter fun e' => (e0 ∩ e').Nonempty).image col'
      have hused_lt : used.card < (List8 e0).card :=
        card_image_le.trans_lt ((card_le_card (filter_subset_filter _ hSprev_sub)).trans_lt hlt)
      have hex_c : ∃ c ∈ List8 e0, c ∉ used := by
        by_contra hall; push Not at hall
        have := card_le_card (show List8 e0 ⊆ used from hall); omega
      obtain ⟨c0, hc0L, hc0u⟩ := hex_c
      have hun_eq : Eq_lo ∪ H = insert e0 Sprev := by
        ext e; simp only [Sprev, mem_union, mem_insert, mem_erase]
        constructor
        · rintro (h | h); · exact Or.inr (Or.inl h)
          · by_cases he : e = e0; exact Or.inl he; exact Or.inr (Or.inr ⟨he, h⟩)
        · rintro (rfl | h | ⟨_, h⟩); exact Or.inr he0H; exact Or.inl h; exact Or.inr h
      rw [hun_eq]
      refine ⟨fun e => if e = e0 then c0 else col' e, fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
      · dsimp only
        rcases mem_insert.mp he with rfl | he'
        · rw [if_pos rfl]; exact (mem_filter.mp hc0L).2
        · by_cases heq : e = e0
          · subst heq; rw [if_pos rfl]; exact (mem_filter.mp hc0L).2
          · rw [if_neg heq]; exact hcol'd e he'
      · dsimp only
        by_cases h10 : e₁ = e0
        · rw [h10] at hne hint
          have h20 : e₂ ≠ e0 := hne.symm
          rw [if_pos h10, if_neg h20]
          have h2S : e₂ ∈ Sprev := (mem_insert.mp h2).resolve_left h20
          intro hc; exact hc0u (hc ▸ mem_image_of_mem col' (mem_filter.mpr ⟨h2S, hint⟩))
        · by_cases h20 : e₂ = e0
          · rw [h20] at hint
            rw [if_neg h10, if_pos h20]
            have h1S : e₁ ∈ Sprev := (mem_insert.mp h1).resolve_left h10
            intro hc; exact hc0u (hc.symm ▸ mem_image_of_mem col' (mem_filter.mpr ⟨h1S, by rwa [inter_comm]⟩))
          · rw [if_neg h10, if_neg h20]
            exact hcol'p e₁ ((mem_insert.mp h1).resolve_left h10) e₂ ((mem_insert.mp h2).resolve_left h20) hne hint
  obtain ⟨col_q, hcol_q_d, hcol_q_p⟩ := hcol_Eq
  -- Step 3: Apply color_K4_of_ge_deg_add_3 to EW!
  let avail (w : Fin 13) : Finset (Fin 8) :=
    (Finset.univ \ Forb8 w) \ ((Eq.filter fun e => w ∈ e).image col_q)
  have hav_ge : ∀ w ∈ W, (EW.filter fun e => w ∈ e).card + 3 ≤ (avail w).card := fun w hwW => by
    have hwQ : w ∈ Q := (mem_sdiff.mp hwW).1
    have hwn12 : w ∉ b₁ ∪ b₂ := (mem_sdiff.mp hwW).2
    have hdw := hdeg_plus_Forb w hwQ; rw [if_neg hwn12, add_zero] at hdw
    have hdw_split : (Eq.filter fun e' => w ∈ e').card + (EW.filter fun e' => w ∈ e').card = (EQQ.filter fun e' => w ∈ e').card := by
      have hdj : Disjoint (Eq.filter fun e' => w ∈ e') (EW.filter fun e' => w ∈ e') :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp (mem_filter.mp h1).1).2 (mem_filter.mp h2).1
      have hun : (Eq.filter fun e' => w ∈ e') ∪ (EW.filter fun e' => w ∈ e') = EQQ.filter fun e' => w ∈ e' := by
        ext x; simp only [Eq, EW, mem_union, mem_filter, mem_sdiff]; tauto
      rw [← card_union_of_disjoint hdj, hun]
    have h1 : ((Finset.univ \ Forb8 w) \ ((Eq.filter fun e => w ∈ e).image col_q)).card +
        ((Eq.filter fun e => w ∈ e).image col_q).card ≥ (Finset.univ \ Forb8 w).card := by
      have := card_sdiff_add_card_inter (Finset.univ \ Forb8 w) ((Eq.filter fun e => w ∈ e).image col_q)
      have := card_le_card (inter_subset_right (s₁ := Finset.univ \ Forb8 w) (s₂ := (Eq.filter fun e => w ∈ e).image col_q))
      omega
    have h2 : (Finset.univ \ Forb8 w).card = 8 - (Forb8 w).card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have h3 : ((Eq.filter fun e => w ∈ e).image col_q).card ≤ (Eq.filter fun e => w ∈ e).card := card_image_le
    dsimp only [avail]; omega
  obtain ⟨colW, hcolW_av, hcolW_p⟩ := color_K4_of_ge_deg_add_3 W hW4 EW
    (fun e he => (mem_filter.mp (mem_filter.mp he).1).2.1) (fun e he => (mem_filter.mp he).2) avail hav_ge hWhi3
  -- Combine col_q on Eq and colW on EW!
  refine ⟨fun e => if e ∈ EW then colW e else col_q e, fun e he => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
  · dsimp only
    by_cases hEW : e ∈ EW
    · rw [if_pos hEW]
      refine disjoint_left.mpr fun x hxe hxS => ?_
      have hxav := hcolW_av e hEW x hxe
      exact (mem_sdiff.mp (mem_sdiff.mp hxav).1).2 (mem_filter.mpr ⟨mem_univ _, hxS⟩)
    · rw [if_neg hEW]; exact hcol_q_d e (mem_sdiff.mpr ⟨he, hEW⟩)
  · dsimp only
    by_cases h1W : e₁ ∈ EW <;> by_cases h2W : e₂ ∈ EW
    · rw [if_pos h1W, if_pos h2W]; exact hcolW_p e₁ h1W e₂ h2W hne hint
    · rw [if_pos h1W, if_neg h2W]
      obtain ⟨x, hx⟩ := hint
      have hxav := hcolW_av e₁ h1W x (mem_inter.mp hx).1
      intro heq
      exact (mem_sdiff.mp hxav).2 (heq ▸ mem_image_of_mem col_q (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h2, h2W⟩, (mem_inter.mp hx).2⟩))
    · rw [if_neg h1W, if_pos h2W]
      obtain ⟨x, hx⟩ := hint
      have hxav := hcolW_av e₂ h2W x (mem_inter.mp hx).2
      intro heq
      exact (mem_sdiff.mp hxav).2 (heq.symm ▸ mem_image_of_mem col_q (mem_filter.mpr ⟨mem_sdiff.mpr ⟨h1, h1W⟩, (mem_inter.mp hx).1⟩))
    · rw [if_neg h1W, if_neg h2W]; exact hcol_q_p e₁ (mem_sdiff.mpr ⟨h1, h1W⟩) e₂ (mem_sdiff.mpr ⟨h2, h2W⟩) hne hint

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro L L3 hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 F Q EQQ W hF7 hBF3 hDF1 hb1C hb2C c3 hcase
  rcases hcase with hhi3 | hhit12
  · exact eqq_color_k4_2_case1 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 hhi3
  · have hhi3 := k4_2_hall_fail_Whi L hlin hcov b₁ b₂ hb12 hb1c hb2c hb3 C hCL hF7 hBF3 hb1C hb2C hhit12
    exact eqq_color_k4_2_case1 L hsize hlin hcov hb4 hL3_le13 b₁ b₂ hb12 hb1c hb2c hb3 C hCL hC7 hF7 hBF3 hDF1 hb1C hb2C c3 hhi3

end
