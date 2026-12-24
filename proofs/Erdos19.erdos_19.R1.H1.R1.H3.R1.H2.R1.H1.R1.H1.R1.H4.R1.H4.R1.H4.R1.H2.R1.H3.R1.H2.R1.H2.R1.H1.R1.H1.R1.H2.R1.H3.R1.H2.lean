import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H3.R1.H2` (`k_4 = 2` Case 2 Half 2)
-/

section

open Finset
open scoped Classical

private abbrev Block13 := Finset (Fin 13)

/-- Available `Fin 7` colors for an edge `e` under forbidden sets `Forb7`. -/
def k42List7 (Forb7 : Fin 13 → Finset (Fin 7)) (e : Block13) : Finset (Fin 7) :=
  Finset.univ.filter fun c => ∀ x ∈ e, c ∉ Forb7 x

/-- Matching score for `k_4 = 2` Case 2: prioritizes `|M ∩ B7|`, `|M|`, `|M ∩ B1|`, `|V(M) ∩ {q₁, q₂}|`. -/
def k42Score (EQQ : Finset Block13) (Forb7 : Fin 13 → Finset (Fin 7)) (q₁ q₂ : Fin 13)
    (X : Finset Block13) : ℕ :=
  1000 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card +
  100 * X.card +
  10 * (X ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 1)).card +
  ((X.biUnion id) ∩ {q₁, q₂}).card

lemma k42List7_pair (Forb7 : Fin 13 → Finset (Fin 7)) (u v : Fin 13) :
    k42List7 Forb7 {u, v} = (Finset.univ \ Forb7 u) \ Forb7 v := by
  ext c; simp only [k42List7, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
  exact ⟨fun h => ⟨h u (Or.inl rfl), h v (Or.inr rfl)⟩, fun ⟨h1, h2⟩ x hx => by rcases hx with rfl | rfl <;> assumption⟩

lemma k42_at_most_one_B01 (W : Block13) (Forb7 : Fin 13 → Finset (Fin 7))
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

lemma k42_M_card_le3 (Q : Block13) (hQ6 : Q.card = 6)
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

lemma k42_M_max_card (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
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

lemma k42_notVM_adj_VM (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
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

lemma k42_swap_M (q₁ q₂ : Fin 13)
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

set_option maxHeartbeats 2400000 in
/-- If `qa ∈ {q₁, q₂} \ VM` has `{qa, x} ∈ EQQ` with `{x, y} ∈ M` and `{x, y} ⊆ W`, then `{x, y} ∉ B1`. -/
lemma k42_no_qout_WB1
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hQ6 : Q.card = 6)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (_hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (qa : Fin 13) (hqa_q : qa ∈ ({q₁, q₂} : Block13)) (hqanVM : qa ∉ M.biUnion id)
    (x y : Fin 13) (_hxy : x ≠ y) (hqax : ({qa, x} : Block13) ∈ EQQ)
    (hmxyM : ({x, y} : Block13) ∈ M) (hmxyW : ({x, y} : Block13) ⊆ W) :
    (k42List7 Forb7 {x, y}).card ≠ 1 := by
  intro hL1
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hxW : x ∈ W := hmxyW (mem_insert_self _ _)
  have hyW : y ∈ W := hmxyW (mem_insert_of_mem (mem_singleton_self _))
  have hqaQ : qa ∈ Q := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
  have hqaW : qa ∉ W := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
  have hqa_ne_x : qa ≠ x := fun h => hqaW (h ▸ hxW)
  have hqa_ne_y : qa ≠ y := fun h => hqaW (h ▸ hyW)
  have hqax_ne_xy : ({qa, x} : Block13) ≠ {x, y} := fun h => hqaW (hmxyW (h ▸ mem_insert_self _ _))
  have hdx_ge2 : 2 ≤ (EQQ.filter fun e => x ∈ e).card := by
    have hsub : ({({qa, x} : Block13), {x, y}} : Finset Block13) ⊆ EQQ.filter fun e => x ∈ e :=
      insert_subset (mem_filter.mpr ⟨hqax, mem_insert_of_mem (mem_singleton_self _)⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMsub hmxyM, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hqax_ne_xy] at this
  have hdy_ge1 : 1 ≤ (EQQ.filter fun e => y ∈ e).card :=
    card_pos.mpr ⟨{x, y}, mem_filter.mpr ⟨hMsub hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩⟩
  have hdj_Ext : Disjoint (Ext.filter fun D => x ∈ D) (Ext.filter fun D => y ∈ D) :=
    disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ {x, y} (hMsub hmxyM) D (mem_filter.mp h1).1
      (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
  have hsum6 : 6 ≤ (Ext.filter fun D => x ∈ D).card + (Ext.filter fun D => y ∈ D).card := by
    rw [← hForbW_card x hxW, ← hForbW_card y hyW]
    have h1 : (Finset.univ \ (Forb7 x ∪ Forb7 y)).card = 1 := by
      rw [← hL1, k42List7_pair]; congr 1; ext c; simp only [mem_sdiff, mem_union]; tauto
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_union_add_card_inter (Forb7 x) (Forb7 y); omega
  have hun_Ext : (Ext.filter fun D => x ∈ D) ∪ (Ext.filter fun D => y ∈ D) = Ext :=
    eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
      (by rw [card_union_of_disjoint hdj_Ext]; omega)
  have hExt_qa_sub : Ext.filter (fun D => qa ∈ D) ⊆ Ext.filter fun D => y ∈ D := fun D hD => by
    rcases mem_union.mp (hun_Ext.symm ▸ (mem_filter.mp hD).1) with h1 | h2
    · exfalso; exact hExt_disj_EQQ {qa, x} hqax D (mem_filter.mp hD).1
        (insert_subset (mem_filter.mp hD).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2))
    · exact h2
  -- Pick wd ∈ (Q \ VM).erase qa and get D0 = {qa, y, wd} ⊆ Q FIRST!
  have hM_lt3 : M.card < 3 := by
    by_contra hge
    have hVMeq : VM = Q := eq_of_subset_of_card_le hVM_sub_Q (by omega)
    exact hqanVM (by change qa ∈ VM; rw [hVMeq]; exact hqaQ)
  have hQVM_ge2 : 2 ≤ (Q \ VM).card := by rw [card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
  have hqa_in_QVM : qa ∈ Q \ VM := mem_sdiff.mpr ⟨hqaQ, hqanVM⟩
  obtain ⟨wd, hwd_er⟩ := card_pos.mp (by rw [card_erase_of_mem hqa_in_QVM]; omega : 0 < ((Q \ VM).erase qa).card)
  have hwd_ne_qa : wd ≠ qa := (mem_erase.mp hwd_er).1
  have hwdQ : wd ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hwd_er)).1
  have hwdnVM : wd ∉ VM := (mem_sdiff.mp (mem_of_mem_erase hwd_er)).2
  have hqawd_notE : ({qa, wd} : Block13) ∉ EQQ := fun hE => by
    obtain ⟨z, hz, hzne, hzVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {qa, wd} hE qa (mem_insert_self _ _) hqanVM
    rcases (by simpa using hz : z = qa ∨ z = wd) with rfl | rfl
    · exact hzne rfl
    · exact hwdnVM hzVM
  obtain ⟨D0, hD0E, hqaD0, hwdD0⟩ := (hcovQ qa hqaQ wd hwdQ hwd_ne_qa.symm).resolve_left hqawd_notE
  have hyD0 : y ∈ D0 := (mem_filter.mp (hExt_qa_sub (mem_filter.mpr ⟨hD0E, hqaD0⟩))).2
  have hwd_ne_y : wd ≠ y := fun h => hwdnVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩)
  have hwd_ne_x : wd ≠ x := fun h => hwdnVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_self _ _⟩)
  have hD0_eq : D0 = {qa, y, wd} := (eq_of_subset_of_card_le
    (insert_subset hqaD0 (insert_subset hyD0 (singleton_subset_iff.mpr hwdD0)))
    (by rw [card_insert_of_notMem (by simp [hqa_ne_y, hwd_ne_qa.symm]), card_pair hwd_ne_y.symm, hExt3 D0 hD0E])).symm
  have hD0_subQ : D0 ⊆ Q := by
    rw [hD0_eq]; exact insert_subset hqaQ (insert_subset (hEQQsub _ (hMsub hmxyM) (mem_insert_of_mem (mem_singleton_self _)))
      (singleton_subset_iff.mpr hwdQ))
  have hy_ge1Q : 1 ≤ (Ext.filter fun D => y ∈ D ∧ D ⊆ Q).card :=
    card_pos.mpr ⟨D0, mem_filter.mpr ⟨hD0E, hyD0, hD0_subQ⟩⟩
  have hx_t := hdW_tight x hxW; have hy_t := hdW_tight y hyW
  have hx_noQ : (Ext.filter fun D => x ∈ D ∧ D ⊆ Q).card = 0 := by omega
  have hy_eq1Q : (Ext.filter fun D => y ∈ D ∧ D ⊆ Q).card = 1 := by omega
  have hD_other_le2 : ∀ D ∈ Ext, D ≠ D0 → (D ∩ Q).card ≤ 2 := fun D hDE hne => by
    have hnotQ : ¬ D ⊆ Q := fun hsubQ => by
      rcases mem_union.mp (hun_Ext.symm ▸ hDE) with h1 | h2
      · have hpos : 0 < (Ext.filter fun D' => x ∈ D' ∧ D' ⊆ Q).card :=
          card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, (mem_filter.mp h1).2, hsubQ⟩⟩
        omega
      · have hsub : ({D, D0} : Finset Block13) ⊆ Ext.filter fun D' => y ∈ D' ∧ D' ⊆ Q :=
          insert_subset (mem_filter.mpr ⟨hDE, (mem_filter.mp h2).2, hsubQ⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hD0E, hyD0, hD0_subQ⟩))
        have := card_le_card hsub; rw [card_pair hne] at this; omega
    have hss : D ∩ Q ⊂ D := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun heq => hnotQ (heq ▸ inter_subset_right)⟩
    have hlt := card_lt_card hss; have := hExt3 D hDE; omega
  have hpair_in_EQQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → u ≠ x → u ≠ y → v ≠ x → v ≠ y →
      ¬ ({u, v} : Block13) ⊆ D0 → ({u, v} : Block13) ∈ EQQ := fun u huQ v hvQ huv hux huy hvx hvy hnotD0 => by
    rcases hcovQ u huQ v hvQ huv with h | ⟨D, hDE, huD, hvD⟩
    · exact h
    · exfalso
      by_cases hD0 : D = D0
      · exact hnotD0 (hD0 ▸ insert_subset huD (singleton_subset_iff.mpr hvD))
      · have hle2 := hD_other_le2 D hDE hD0
        rcases mem_union.mp (hun_Ext.symm ▸ hDE) with h1 | h2
        · have hsub : ({u, v, x} : Block13) ⊆ D ∩ Q :=
            insert_subset (mem_inter.mpr ⟨huD, huQ⟩)
              (insert_subset (mem_inter.mpr ⟨hvD, hvQ⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h1).2, hEQQsub _ (hMsub hmxyM) (mem_insert_self _ _)⟩)))
          have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [huv, hux]), card_pair hvx] at h3; omega
        · have hsub : ({u, v, y} : Block13) ⊆ D ∩ Q :=
            insert_subset (mem_inter.mpr ⟨huD, huQ⟩)
              (insert_subset (mem_inter.mpr ⟨hvD, hvQ⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp h2).2, hEQQsub _ (hMsub hmxyM) (mem_insert_of_mem (mem_singleton_self _))⟩)))
          have h3 := card_le_card hsub; rw [card_insert_of_notMem (by simp [huv, huy]), card_pair hvy] at h3; omega
  by_cases hM1 : M.card = 1
  · have hcard4 : (Q \ VM).card = 4 := by rw [card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
    obtain ⟨z, hz⟩ := card_pos.mp (by
      rw [card_erase_of_mem hwd_er, card_erase_of_mem hqa_in_QVM, hcard4]; omega : 0 < (((Q \ VM).erase qa).erase wd).card)
    have hz_ne_wd : z ≠ wd := (mem_erase.mp hz).1
    have hz_ne_qa : z ≠ qa := (mem_erase.mp (mem_of_mem_erase hz)).1
    have hzQ : z ∈ Q := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hz))).1
    have hznVM : z ∉ VM := (mem_sdiff.mp (mem_of_mem_erase (mem_of_mem_erase hz))).2
    have hzx : z ≠ x := fun h => hznVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_self _ _⟩)
    have hzy : z ≠ y := fun h => hznVM (h ▸ mem_biUnion.mpr ⟨{x, y}, hmxyM, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hnotD0 : ¬ ({qa, z} : Block13) ⊆ D0 := fun hsub => by
      have hzD0 : z ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at hzD0
      rcases (by simpa using hzD0 : z = qa ∨ z = y ∨ z = wd) with h | h | h
      · exact hz_ne_qa h
      · exact hzy h
      · exact hz_ne_wd h
    have hqaz := hpair_in_EQQ qa hqaQ z hzQ hz_ne_qa.symm hqa_ne_x hqa_ne_y hzx hzy hnotD0
    obtain ⟨w', hw', hw'ne, hw'VM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {qa, z} hqaz qa (mem_insert_self _ _) hqanVM
    rcases (by simpa using hw' : w' = qa ∨ w' = z) with rfl | rfl
    · exact hw'ne rfl
    · exact hznVM hw'VM
  · have hM2 : M.card = 2 := by have hpos : 1 ≤ M.card := card_pos.mpr ⟨{x, y}, hmxyM⟩; omega
    obtain ⟨m2, hm2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hmxyM, hM2]; omega : 0 < (M.erase {x, y}).card)
    have hm2_ne : m2 ≠ {x, y} := (mem_erase.mp hm2_er).1
    have hm2M : m2 ∈ M := mem_of_mem_erase hm2_er
    obtain ⟨a, b, hab, hm2ab⟩ := card_eq_two.mp (hEQQ2 m2 (hMsub hm2M))
    have hdj_m2 : Disjoint m2 {x, y} := hMmatch m2 hm2M {x, y} hmxyM hm2_ne
    have haQ : a ∈ Q := hEQQsub m2 (hMsub hm2M) (hm2ab ▸ mem_insert_self _ _)
    have hbQ : b ∈ Q := hEQQsub m2 (hMsub hm2M) (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _))
    have haVM : a ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2ab ▸ mem_insert_self _ _⟩
    have hbVM : b ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hax : a ≠ x := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hay : a ≠ y := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_self _ _) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hbx : b ≠ x := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_self _ _)
    have hby : b ≠ y := fun h => disjoint_left.mp hdj_m2 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hqa_ne_a : qa ≠ a := fun h => hqanVM (h ▸ haVM)
    have hwd_ne_b : wd ≠ b := fun h => hwdnVM (h ▸ hbVM)
    have hnotD0_a : ¬ ({qa, a} : Block13) ⊆ D0 := fun hsub => by
      have haD0 : a ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at haD0
      rcases (by simpa using haD0 : a = qa ∨ a = y ∨ a = wd) with h | h | h
      · exact hqa_ne_a h.symm
      · exact hay h
      · exact hwdnVM (h ▸ haVM)
    have hnotD0_b : ¬ ({wd, b} : Block13) ⊆ D0 := fun hsub => by
      have hbD0 : b ∈ D0 := hsub (mem_insert_of_mem (mem_singleton_self _))
      rw [hD0_eq] at hbD0
      rcases (by simpa using hbD0 : b = qa ∨ b = y ∨ b = wd) with h | h | h
      · exact hqanVM (h ▸ hbVM)
      · exact hby h
      · exact hwd_ne_b h.symm
    have hqaa := hpair_in_EQQ qa hqaQ a haQ hqa_ne_a hqa_ne_x hqa_ne_y hax hay hnotD0_a
    have hwdb := hpair_in_EQQ wd hwdQ b hbQ hwd_ne_b hwd_ne_x hwd_ne_y hbx hby hnotD0_b
    have hm2_notB7 : m2 ∉ B7 := fun hm2B7 => by
      have hdj_m2_D0 : Disjoint m2 D0 := disjoint_left.mpr fun z hzm hzD0 => by
        rw [hm2ab] at hzm; rw [hD0_eq] at hzD0
        rcases (by simpa using hzm : z = a ∨ z = b) with rfl | rfl <;>
          rcases (by simpa using hzD0 : _ = qa ∨ _ = y ∨ _ = wd) with h | h | h
        · exact hqa_ne_a h.symm
        · exact hay h
        · exact hwdnVM (h ▸ haVM)
        · exact hqanVM (h ▸ hbVM)
        · exact hby h
        · exact hwd_ne_b h.symm
      have ha_nD0 : a ∉ D0 := fun h => disjoint_left.mp hdj_m2_D0 (hm2ab ▸ mem_insert_self _ _) h
      have hb_nD0 : b ∉ D0 := fun h => disjoint_left.mp hdj_m2_D0 (hm2ab ▸ mem_insert_of_mem (mem_singleton_self _)) h
      have hdj_ab : Disjoint (Ext.filter fun D => a ∈ D) (Ext.filter fun D => b ∈ D) :=
        disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ m2 (hMsub hm2M) D (mem_filter.mp h1).1
          (by rw [hm2ab]; exact insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
      have hsub_er : (Ext.filter fun D => a ∈ D) ∪ (Ext.filter fun D => b ∈ D) ⊆ Ext.erase D0 := fun D hD => by
        rcases mem_union.mp hD with h1 | h2
        · exact mem_erase.mpr ⟨fun h => ha_nD0 (h ▸ (mem_filter.mp h1).2), (mem_filter.mp h1).1⟩
        · exact mem_erase.mpr ⟨fun h => hb_nD0 (h ▸ (mem_filter.mp h2).2), (mem_filter.mp h2).1⟩
      have hsum_le5 : (Ext.filter fun D => a ∈ D).card + (Ext.filter fun D => b ∈ D).card ≤ 5 := by
        rw [← card_union_of_disjoint hdj_ab]
        exact (card_le_card hsub_er).trans (by rw [card_erase_of_mem hD0E]; omega)
      have hFa : (Forb7 a).card ≤ (Ext.filter fun D => a ∈ D).card + (if a = q₁ ∨ a = q₂ then 1 else 0) := by
        by_cases ha1 : a = q₁
        · subst ha1; rw [if_pos (Or.inl rfl), hForbq1_card]; omega
        · by_cases ha2 : a = q₂
          · subst ha2; rw [if_pos (Or.inr rfl), hForbq2_card]; omega
          · rw [if_neg (by tauto), add_zero]
            have haW : a ∈ W := by rw [hQ_eq] at haQ; simpa [ha1, ha2] using haQ
            rw [hForbW_card a haW]
      have hFb : (Forb7 b).card ≤ (Ext.filter fun D => b ∈ D).card + (if b = q₁ ∨ b = q₂ then 1 else 0) := by
        by_cases hb1 : b = q₁
        · subst hb1; rw [if_pos (Or.inl rfl), hForbq1_card]; omega
        · by_cases hb2 : b = q₂
          · subst hb2; rw [if_pos (Or.inr rfl), hForbq2_card]; omega
          · rw [if_neg (by tauto), add_zero]
            have hbW : b ∈ W := by rw [hQ_eq] at hbQ; simpa [hb1, hb2] using hbQ
            rw [hForbW_card b hbW]
      have hnot_both_q : ¬ ((a = q₁ ∨ a = q₂) ∧ (b = q₁ ∨ b = q₂)) := fun ⟨h1, h2⟩ => by
        rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl
        · rcases h1 with rfl | rfl
          · exact hqa_ne_a rfl
          · rcases h2 with rfl | rfl; exact hqanVM hbVM; exact hab rfl
        · rcases h1 with rfl | rfl
          · rcases h2 with rfl | rfl; exact hab rfl; exact hqanVM hbVM
          · exact hqa_ne_a rfl
      have hFsum_le6 : (Forb7 a).card + (Forb7 b).card ≤ 6 := by
        split_ifs at hFa hFb with h1 h2 h2
        · exact absurd ⟨h1, h2⟩ hnot_both_q
        all_goals omega
      have h0 : ((Finset.univ \ Forb7 a) \ Forb7 b).card = 0 := by
        rw [← k42List7_pair, ← hm2ab]; exact (mem_filter.mp hm2B7).2
      have h1 : (Finset.univ \ (Forb7 a ∪ Forb7 b)).card = 0 := by
        convert h0 using 2; ext c; simp only [mem_sdiff, mem_union]; tauto
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
      have h2 := card_union_add_card_inter (Forb7 a) (Forb7 b); omega
    have hmxy_notB7 : ({x, y} : Block13) ∉ B7 := fun h7 => by
      obtain ⟨z, hz⟩ := hB7_hits_q {x, y} (hMsub hmxyM) (mem_filter.mp h7).2
      have hzW : z ∈ W := hmxyW (mem_inter.mp hz).1
      rcases (by simpa using (mem_inter.mp hz).2 : z = q₁ ∨ z = q₂) with rfl | rfl <;> contradiction
    have hM_eq2 : M = {{x, y}, m2} := (eq_of_subset_of_card_le
      (insert_subset hmxyM (singleton_subset_iff.mpr hm2M)) (by rw [card_pair hm2_ne.symm, hM2])).symm
    have hMB7_0 : (M ∩ B7).card = 0 := by
      rw [card_eq_zero]; ext e; simp only [hM_eq2, mem_inter, mem_insert, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl | rfl, he7⟩; exact hmxy_notB7 he7; exact hm2_notB7 he7
    let M' : Finset Block13 := {{qa, a}, {wd, b}, {x, y}}
    have hd12 : Disjoint ({qa, a} : Block13) {wd, b} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = qa ∨ z = a) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = wd ∨ _ = b) with h | h
      · exact hwd_ne_qa h.symm
      · exact hqanVM (h ▸ hbVM)
      · exact hwdnVM (h ▸ haVM)
      · exact hab h
    have hd13 : Disjoint ({qa, a} : Block13) {x, y} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = qa ∨ z = a) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = x ∨ _ = y) with h | h
      · exact hqa_ne_x h
      · exact hqa_ne_y h
      · exact hax h
      · exact hay h
    have hd23 : Disjoint ({wd, b} : Block13) {x, y} := disjoint_left.mpr fun z h1 h2 => by
      rcases (by simpa using h1 : z = wd ∨ z = b) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = x ∨ _ = y) with h | h
      · exact hwd_ne_x h
      · exact hwd_ne_y h
      · exact hbx h
      · exact hby h
    have hne12 : ({qa, a} : Block13) ≠ {wd, b} := fun h => disjoint_left.mp hd12 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hne13 : ({qa, a} : Block13) ≠ {x, y} := fun h => disjoint_left.mp hd13 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hne23 : ({wd, b} : Block13) ≠ {x, y} := fun h => disjoint_left.mp hd23 (mem_insert_self _ _) (h ▸ mem_insert_self _ _)
    have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max M'
      (insert_subset hqaa (insert_subset hwdb (singleton_subset_iff.mpr (hMsub hmxyM))))
      (fun e₁ h1 e₂ h2 hne => by
        rcases (by simpa [M'] using h1 : e₁ = {qa, a} ∨ e₁ = {wd, b} ∨ e₁ = {x, y}) with rfl | rfl | rfl <;>
          rcases (by simpa [M'] using h2 : e₂ = {qa, a} ∨ e₂ = {wd, b} ∨ e₂ = {x, y}) with rfl | rfl | rfl
        · exact absurd rfl hne
        · exact hd12
        · exact hd13
        · exact hd12.symm
        · exact absurd rfl hne
        · exact hd23
        · exact hd13.symm
        · exact hd23.symm
        · exact absurd rfl hne)
      (by dsimp only [B7] at hMB7_0; omega)
    have hM'3 : M'.card = 3 := by
      dsimp only [M']; rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23]
    omega


/-- No `K_3` inside `EW` when `|W_hi| ≤ 2`. -/
lemma k42_no_K3_W (W : Block13) (EQQ : Finset Block13)
    (hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2)
    (a b c : Fin 13) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h1 : ({a, b} : Block13) ∈ EQQ) (h2 : ({a, c} : Block13) ∈ EQQ) (h3 : ({b, c} : Block13) ∈ EQQ) :
    False := by
  let EW := EQQ.filter fun e => e ⊆ W
  have h1W : ({a, b} : Block13) ∈ EW := mem_filter.mpr ⟨h1, insert_subset ha (singleton_subset_iff.mpr hb)⟩
  have h2W : ({a, c} : Block13) ∈ EW := mem_filter.mpr ⟨h2, insert_subset ha (singleton_subset_iff.mpr hc)⟩
  have h3W : ({b, c} : Block13) ∈ EW := mem_filter.mpr ⟨h3, insert_subset hb (singleton_subset_iff.mpr hc)⟩
  have hne12 : ({a, b} : Block13) ≠ {a, c} := fun h => by
    have : b ∈ ({a, c} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases (by simpa using this : b = a ∨ b = c) with h' | h'; exact hab h'.symm; exact hbc h'
  have hne13 : ({a, b} : Block13) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Block13) := h ▸ mem_insert_self _ _
    rcases (by simpa using this : a = b ∨ a = c) with h' | h'; exact hab h'; exact hac h'
  have hne23 : ({a, c} : Block13) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Block13) := h ▸ mem_insert_self _ _
    rcases (by simpa using this : a = b ∨ a = c) with h' | h'; exact hab h'; exact hac h'
  have ha_hi : a ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨ha, by
    have hsub : ({({a, b} : Block13), {a, c}} : Finset Block13) ⊆ EW.filter fun e => a ∈ e :=
      insert_subset (mem_filter.mpr ⟨h1W, mem_insert_self _ _⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2W, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hne12] at this⟩
  have hb_hi : b ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨hb, by
    have hsub : ({({a, b} : Block13), {b, c}} : Finset Block13) ⊆ EW.filter fun e => b ∈ e :=
      insert_subset (mem_filter.mpr ⟨h1W, mem_insert_of_mem (mem_singleton_self _)⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h3W, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hne13] at this⟩
  have hc_hi : c ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨hc, by
    have hsub : ({({a, c} : Block13), {b, c}} : Finset Block13) ⊆ EW.filter fun e => c ∈ e :=
      insert_subset (mem_filter.mpr ⟨h2W, mem_insert_of_mem (mem_singleton_self _)⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h3W, mem_insert_of_mem (mem_singleton_self _)⟩))
    have := card_le_card hsub; rwa [card_pair hne23] at this⟩
  have h3le := card_le_card (insert_subset ha_hi (insert_subset hb_hi (singleton_subset_iff.mpr hc_hi)))
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc] at h3le; dsimp only [EW] at h3le; omega

/-- No `C_4` inside `EW` when `|W_hi| ≤ 2`. -/
lemma k42_no_C4_W (W : Block13) (EQQ : Finset Block13)
    (hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2)
    (a b c d : Fin 13) (ha : a ∈ W) (hb : b ∈ W) (hc : c ∈ W) (hd : d ∈ W)
    (hab : a ≠ b) (hac : a ≠ c) (_had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (_hcd : c ≠ d)
    (h1 : ({a, b} : Block13) ∈ EQQ) (h2 : ({b, c} : Block13) ∈ EQQ)
    (h3 : ({c, d} : Block13) ∈ EQQ) (h4 : ({a, d} : Block13) ∈ EQQ) :
    False := by
  let EW := EQQ.filter fun e => e ⊆ W
  have h1W : ({a, b} : Block13) ∈ EW := mem_filter.mpr ⟨h1, insert_subset ha (singleton_subset_iff.mpr hb)⟩
  have h2W : ({b, c} : Block13) ∈ EW := mem_filter.mpr ⟨h2, insert_subset hb (singleton_subset_iff.mpr hc)⟩
  have h3W : ({c, d} : Block13) ∈ EW := mem_filter.mpr ⟨h3, insert_subset hc (singleton_subset_iff.mpr hd)⟩
  have h4W : ({a, d} : Block13) ∈ EW := mem_filter.mpr ⟨h4, insert_subset ha (singleton_subset_iff.mpr hd)⟩
  have hne14 : ({a, b} : Block13) ≠ {a, d} := fun h => by
    have : b ∈ ({a, d} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases (by simpa using this : b = a ∨ b = d) with h' | h'; exact hab h'.symm; exact hbd h'
  have hne12 : ({a, b} : Block13) ≠ {b, c} := fun h => by
    have : a ∈ ({b, c} : Block13) := h ▸ mem_insert_self _ _
    rcases (by simpa using this : a = b ∨ a = c) with h' | h'; exact hab h'; exact hac h'
  have hne23 : ({b, c} : Block13) ≠ {c, d} := fun h => by
    have : b ∈ ({c, d} : Block13) := h ▸ mem_insert_self _ _
    rcases (by simpa using this : b = c ∨ b = d) with h' | h'; exact hbc h'; exact hbd h'
  have ha_hi : a ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨ha, by
    have hsub : ({({a, b} : Block13), {a, d}} : Finset Block13) ⊆ EW.filter fun e => a ∈ e :=
      insert_subset (mem_filter.mpr ⟨h1W, mem_insert_self _ _⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h4W, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hne14] at this⟩
  have hb_hi : b ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨hb, by
    have hsub : ({({a, b} : Block13), {b, c}} : Finset Block13) ⊆ EW.filter fun e => b ∈ e :=
      insert_subset (mem_filter.mpr ⟨h1W, mem_insert_of_mem (mem_singleton_self _)⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h2W, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hne12] at this⟩
  have hc_hi : c ∈ W.filter fun w => 2 ≤ (EW.filter fun e => w ∈ e).card := mem_filter.mpr ⟨hc, by
    have hsub : ({({b, c} : Block13), {c, d}} : Finset Block13) ⊆ EW.filter fun e => c ∈ e :=
      insert_subset (mem_filter.mpr ⟨h2W, mem_insert_of_mem (mem_singleton_self _)⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨h3W, mem_insert_self _ _⟩))
    have := card_le_card hsub; rwa [card_pair hne23] at this⟩
  have h3le := card_le_card (insert_subset ha_hi (insert_subset hb_hi (singleton_subset_iff.mpr hc_hi)))
  rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc] at h3le; dsimp only [EW] at h3le; omega

set_option maxHeartbeats 2400000 in
/-- In Half 2, whenever `w1 ∈ VM, w2 ∉ VM, {w1, w2} ∈ EQQ, d_EQQ(w2) + |Ext(w2)| = 5, |Ext(w2) ∩ {D ⊆ Q}| = 0`,
no edge of `M` belongs to `B7` (`(M ∩ B7).card = 0`). -/
lemma k42_half2_M_B7_empty
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hQ6 : Q.card = 6)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (w1 w2 : Fin 13) (hw1W : w1 ∈ W) (hw2W : w2 ∈ W) (hw12 : w1 ≠ w2)
    (hw12E : ({w1, w2} : Block13) ∈ EQQ)
    (hw1VM : w1 ∈ M.biUnion id) (hw2nVM : w2 ∉ M.biUnion id)
    (hdw2_5 : (EQQ.filter fun e => w2 ∈ e).card + (Ext.filter fun D => w2 ∈ D).card = 5)
    (hdw2_noQ : (Ext.filter fun D => w2 ∈ D ∧ D ⊆ Q).card = 0) :
    (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card = 0 := by
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hw1Q : w1 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw1W)
  have hw2Q : w2 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw2W)
  have hM_lt3 : M.card < 3 := by
    by_contra hge
    have hVMeq : VM = Q := eq_of_subset_of_card_le hVM_sub_Q (by omega)
    exact hw2nVM (by change w2 ∈ VM; rw [hVMeq]; exact hw2Q)
  have hQVM_ge2 : 2 ≤ (Q \ VM).card := by rw [card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
  have hw2nVM' : w2 ∉ VM := hw2nVM
  obtain ⟨z, hz_er⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨hw2Q, hw2nVM'⟩)]; omega : 0 < ((Q \ VM).erase w2).card)
  have hz_ne_w2 : z ≠ w2 := (mem_erase.mp hz_er).1
  have hzQ : z ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hz_er)).1
  have hznVM : z ∉ VM := (mem_sdiff.mp (mem_of_mem_erase hz_er)).2
  have hw2z_notE : ({w2, z} : Block13) ∉ EQQ := fun hE => by
    obtain ⟨u, hu, hune, huVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {w2, z} hE w2 (mem_insert_self _ _) hw2nVM
    rcases (by simpa using hu : u = w2 ∨ u = z) with rfl | rfl; exact hune rfl; exact hznVM huVM
  obtain ⟨D0, hD0E, hw2D0, hzD0⟩ := (hcovQ w2 hw2Q z hzQ hz_ne_w2.symm).resolve_left hw2z_notE
  have hD0_noVM : ∀ v ∈ VM, v ∉ D0 := fun v hvVM hvD0 => by
    have hvQ : v ∈ Q := hVM_sub_Q hvVM
    have hv_ne_w2 : v ≠ w2 := fun h => hw2nVM (h ▸ hvVM)
    have hv_ne_z : v ≠ z := fun h => hznVM (h ▸ hvVM)
    have hD0_eq : D0 = {w2, z, v} := (eq_of_subset_of_card_le
      (insert_subset hw2D0 (insert_subset hzD0 (singleton_subset_iff.mpr hvD0)))
      (by rw [card_insert_of_notMem (by simp [hz_ne_w2.symm, hv_ne_w2.symm]), card_pair hv_ne_z.symm, hExt3 D0 hD0E])).symm
    have hD0_subQ : D0 ⊆ Q := by rw [hD0_eq]; exact insert_subset hw2Q (insert_subset hzQ (singleton_subset_iff.mpr hvQ))
    have hpos : 0 < (Ext.filter fun D => w2 ∈ D ∧ D ⊆ Q).card := card_pos.mpr ⟨D0, mem_filter.mpr ⟨hD0E, hw2D0, hD0_subQ⟩⟩
    omega
  rw [card_eq_zero]; ext m; simp only [mem_inter, notMem_empty, iff_false]
  rintro ⟨hmM, hm7⟩
  obtain ⟨a, b, hab, hmab⟩ := card_eq_two.mp (hEQQ2 m (hMsub hmM))
  have haQ := hEQQsub m (hMsub hmM) (hmab ▸ mem_insert_self _ _)
  have hbQ := hEQQsub m (hMsub hmM) (hmab ▸ mem_insert_of_mem (mem_singleton_self _))
  have haVM : a ∈ VM := mem_biUnion.mpr ⟨m, hmM, hmab ▸ mem_insert_self _ _⟩
  have hbVM : b ∈ VM := mem_biUnion.mpr ⟨m, hmM, hmab ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hdj_ab : Disjoint (Ext.filter fun D => a ∈ D) (Ext.filter fun D => b ∈ D) :=
    disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ m (hMsub hmM) D (mem_filter.mp h1).1
      (by rw [hmab]; exact insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
  have h7le : 7 ≤ (Forb7 a).card + (Forb7 b).card := by
    have h0 : (k42List7 Forb7 {a, b}).card = 0 := by rw [← hmab]; exact (mem_filter.mp hm7).2
    have h1 : (Finset.univ \ (Forb7 a ∪ Forb7 b)).card = 0 := by
      convert h0 using 2; ext c; simp only [k42List7_pair, mem_sdiff, mem_union]; tauto
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at h1
    have h2 := card_union_add_card_inter (Forb7 a) (Forb7 b); omega
  by_cases hm12 : m = {q₁, q₂}
  · -- m = {q₁, q₂} ∈ B7! So M = {m1, {q₁, q₂}} with m1 = {w1, w_b} ⊆ W.
    have hdj_q12 : Disjoint (Ext.filter fun D => q₁ ∈ D) (Ext.filter fun D => q₂ ∈ D) :=
      disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ m (hMsub hmM) D (mem_filter.mp h1).1
        (by rw [hm12]; exact insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
    have hq1VM : q₁ ∈ VM := mem_biUnion.mpr ⟨m, hmM, hm12 ▸ mem_insert_self _ _⟩
    have hq2VM : q₂ ∈ VM := mem_biUnion.mpr ⟨m, hmM, hm12 ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have h5le : 5 ≤ (Ext.filter fun D => q₁ ∈ D).card + (Ext.filter fun D => q₂ ∈ D).card := by
      have : (Forb7 a).card + (Forb7 b).card = (Forb7 q₁).card + (Forb7 q₂).card := by
        have h1 : a ∈ ({q₁, q₂} : Block13) := hm12 ▸ hmab ▸ mem_insert_self _ _
        have h2 : b ∈ ({q₁, q₂} : Block13) := hm12 ▸ hmab ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using h1 : a = q₁ ∨ a = q₂) with ha1 | ha2 <;>
          rcases (by simpa using h2 : b = q₁ ∨ b = q₂) with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hab
        · rw [ha1, hb2]
        · rw [ha2, hb1]; omega
        · exact absurd (ha2.trans hb2.symm) hab
      omega
    have hD0_nq12 : D0 ∉ (Ext.filter fun D => q₁ ∈ D) ∪ (Ext.filter fun D => q₂ ∈ D) := fun h => by
      rcases mem_union.mp h with h1 | h2
      · exact hD0_noVM q₁ hq1VM (mem_filter.mp h1).2
      · exact hD0_noVM q₂ hq2VM (mem_filter.mp h2).2
    have hExt_eq : insert D0 ((Ext.filter fun D => q₁ ∈ D) ∪ (Ext.filter fun D => q₂ ∈ D)) = Ext :=
      eq_of_subset_of_card_le (insert_subset hD0E (union_subset (filter_subset _ _) (filter_subset _ _)))
        (by rw [card_insert_of_notMem hD0_nq12, card_union_of_disjoint hdj_q12]; omega)
    -- Extract m1 = {w1, w_b} ∈ M (w_b ∈ W), so {w2, w_b} ∉ EQQ by k42_no_K3_W!
    obtain ⟨m1, hm1M, hw1_m1⟩ := mem_biUnion.mp hw1VM
    have hm1_ne : m1 ≠ m := fun h => by
      have : w1 ∈ ({q₁, q₂} : Block13) := hm12 ▸ h ▸ hw1_m1
      rcases (by simpa using this : w1 = q₁ ∨ w1 = q₂) with rfl | rfl <;> contradiction
    obtain ⟨u, v, huv, hm1uv⟩ := card_eq_two.mp (hEQQ2 m1 (hMsub hm1M))
    have hex_wb : ∃ wb, wb ≠ w1 ∧ m1 = {w1, wb} := by
      rcases (by simpa [hm1uv] using hw1_m1 : w1 = u ∨ w1 = v) with rfl | rfl
      · exact ⟨v, huv.symm, hm1uv⟩
      · exact ⟨u, huv, hm1uv.trans (pair_comm _ _)⟩
    obtain ⟨wb, hwb_ne1, hm1_eq⟩ := hex_wb
    have hwbQ : wb ∈ Q := hEQQsub m1 (hMsub hm1M) (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    have hwb_nq1 : wb ≠ q₁ := fun h => disjoint_left.mp (hMmatch m1 hm1M m hmM hm1_ne)
      (hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)) (hm12 ▸ mem_insert_self _ _)
    have hwb_nq2 : wb ≠ q₂ := fun h => disjoint_left.mp (hMmatch m1 hm1M m hmM hm1_ne)
      (hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)) (hm12 ▸ mem_insert_of_mem (mem_singleton_self _))
    have hwbW : wb ∈ W := by rw [hQ_eq] at hwbQ; simpa [hwb_nq1, hwb_nq2] using hwbQ
    have hwb_ne2 : wb ≠ w2 := fun h => hw2nVM (mem_biUnion.mpr ⟨m1, hm1M, hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
    have hw2wb_notE : ({w2, wb} : Block13) ∉ EQQ := fun hE =>
      k42_no_K3_W W EQQ hWhi_le2 w1 wb w2 hw1W hwbW hw2W hwb_ne1.symm hw12 hwb_ne2 (hm1_eq ▸ hMsub hm1M) hw12E (pair_comm w2 wb ▸ hE)
    -- Count deg_EQQ(w2) and |Ext(w2)| via k = |{q ∈ {q₁, q₂} | {w2, q} ∈ EQQ}|!
    let k1 : ℕ := if ({w2, q₁} : Block13) ∈ EQQ then 1 else 0
    let k2 : ℕ := if ({w2, q₂} : Block13) ∈ EQQ then 1 else 0
    have hdeg_le : (EQQ.filter fun e => w2 ∈ e).card ≤ 1 + k1 + k2 := by
      let S : Finset Block13 := insert {w1, w2} (({q₁, q₂} : Block13).filter (fun q => ({w2, q} : Block13) ∈ EQQ) |>.image fun q => ({w2, q} : Block13))
      have hsub : EQQ.filter (fun e => w2 ∈ e) ⊆ S := fun e he => by
        obtain ⟨heE, hw2e⟩ := mem_filter.mp he
        obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ t, t ≠ w2 ∧ e = {w2, t} := by
          rcases (by simpa [hexy] using hw2e : w2 = x ∨ w2 = y) with rfl | rfl
          · exact ⟨y, hxy.symm, hexy⟩
          · exact ⟨x, hxy, hexy.trans (pair_comm _ _)⟩
        obtain ⟨t, htne, het⟩ := hex
        have htQ : t ∈ Q := hEQQsub e heE (het ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases ht1 : t = q₁
        · rw [ht1] at het; exact mem_insert_of_mem (mem_image.mpr ⟨q₁, mem_filter.mpr ⟨mem_insert_self _ _, het ▸ heE⟩, het.symm⟩)
        · by_cases ht2 : t = q₂
          · rw [ht2] at het; exact mem_insert_of_mem (mem_image.mpr ⟨q₂, mem_filter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), het ▸ heE⟩, het.symm⟩)
          · by_cases htw1 : t = w1
            · rw [het, htw1, pair_comm]; exact mem_insert_self _ _
            · exfalso
              have ht_ne_wb : t ≠ wb := fun h => hw2wb_notE (h ▸ het ▸ heE)
              have ht_ne_z : t ≠ z := fun h => hw2z_notE (h ▸ het ▸ heE)
              have hM2 : M.card = 2 := by
                have := card_le_card (insert_subset hm1M (singleton_subset_iff.mpr hmM)); rw [card_pair hm1_ne] at this; omega
              have hQ_eq6 : ({q₁, q₂, w1, wb, w2, z} : Block13) = Q := by
                have hsub6 : ({q₁, q₂, w1, wb, w2, z} : Block13) ⊆ Q :=
                  insert_subset hq1Q (insert_subset hq2Q (insert_subset hw1Q (insert_subset hwbQ (insert_subset hw2Q (singleton_subset_iff.mpr hzQ)))))
                have hw1_nq1 : w1 ≠ q₁ := fun h => hq1W (h ▸ hw1W)
                have hw1_nq2 : w1 ≠ q₂ := fun h => hq2W (h ▸ hw1W)
                have hw2_nq1 : w2 ≠ q₁ := fun h => hq1W (h ▸ hw2W)
                have hw2_nq2 : w2 ≠ q₂ := fun h => hq2W (h ▸ hw2W)
                have hz_nq1 : z ≠ q₁ := fun h => hznVM (h ▸ hq1VM)
                have hz_nq2 : z ≠ q₂ := fun h => hznVM (h ▸ hq2VM)
                have hz_nw1 : z ≠ w1 := fun h => hznVM (h ▸ hw1VM)
                have hz_nwb : z ≠ wb := fun h => hznVM (h ▸ mem_biUnion.mpr ⟨m1, hm1M, hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
                refine eq_of_subset_of_card_le hsub6 ?_
                rw [card_insert_of_notMem (by simp [hq12, hw1_nq1.symm, hwb_nq1.symm, hw2_nq1.symm, hz_nq1.symm]),
                    card_insert_of_notMem (by simp [hw1_nq2.symm, hwb_nq2.symm, hw2_nq2.symm, hz_nq2.symm]),
                    card_insert_of_notMem (by simp [hwb_ne1.symm, hw12, hz_nw1.symm]),
                    card_insert_of_notMem (by simp [hwb_ne2, hz_nwb.symm]),
                    card_pair hz_ne_w2.symm, hQ6]
              rw [← hQ_eq6] at htQ
              simp only [mem_insert, mem_singleton] at htQ
              rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl <;> contradiction
      have hcardS : S.card ≤ 1 + (({q₁, q₂} : Block13).filter fun q => ({w2, q} : Block13) ∈ EQQ).card :=
        (card_insert_le _ _).trans (Nat.add_le_add_right card_image_le 1) |>.trans_eq (Nat.add_comm _ _)
      have hfilt : (({q₁, q₂} : Block13).filter fun q => ({w2, q} : Block13) ∈ EQQ).card = k1 + k2 := by
        rw [filter_insert, filter_singleton]
        by_cases h1 : ({w2, q₁} : Block13) ∈ EQQ <;> by_cases h2 : ({w2, q₂} : Block13) ∈ EQQ <;>
          simp [k1, k2, h1, h2, hq12]
      exact (card_le_card hsub).trans (by omega)
    have hExt_w2_le : (Ext.filter fun D => w2 ∈ D).card ≤ 1 + (1 - k1) + (1 - k2) := by
      have hsub : Ext.filter (fun D => w2 ∈ D) ⊆ insert D0
          (((Ext.filter fun D => q₁ ∈ D).filter fun D => w2 ∈ D) ∪ ((Ext.filter fun D => q₂ ∈ D).filter fun D => w2 ∈ D)) := fun D hD => by
        have hDE := (mem_filter.mp hD).1; have hw2D := (mem_filter.mp hD).2
        rw [← hExt_eq] at hDE
        rcases mem_insert.mp hDE with rfl | hu
        · exact mem_insert_self _ _
        · rcases mem_union.mp hu with h1 | h2
          · exact mem_insert_of_mem (mem_union_left _ (mem_filter.mpr ⟨h1, hw2D⟩))
          · exact mem_insert_of_mem (mem_union_right _ (mem_filter.mpr ⟨h2, hw2D⟩))
      have hq_le : ∀ q, q ∈ ({q₁, q₂} : Block13) →
          ((Ext.filter fun D => q ∈ D).filter fun D => w2 ∈ D).card ≤ (if ({w2, q} : Block13) ∈ EQQ then 0 else 1) := fun q hq => by
        by_cases hE : ({w2, q} : Block13) ∈ EQQ
        · rw [if_pos hE, Nat.le_zero, card_eq_zero]; ext D; simp only [mem_filter, notMem_empty, iff_false]
          rintro ⟨⟨hDE, hqD⟩, hw2D⟩
          exact hExt_disj_EQQ {w2, q} hE D hDE (insert_subset hw2D (singleton_subset_iff.mpr hqD))
        · rw [if_neg hE, Finset.card_le_one]; intro A hA B hB
          by_contra hne
          have hqne : w2 ≠ q := by
            rcases (by simpa using hq : q = q₁ ∨ q = q₂) with rfl | rfl
            · exact fun h => hq1W (h ▸ hw2W)
            · exact fun h => hq2W (h ▸ hw2W)
          have hsub2 : ({w2, q} : Block13) ⊆ A ∩ B :=
            insert_subset (mem_inter.mpr ⟨(mem_filter.mp hA).2, (mem_filter.mp hB).2⟩)
              (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_filter.mp hA).1).2, (mem_filter.mp (mem_filter.mp hB).1).2⟩))
          have hle := (card_le_card hsub2).trans (hExt_lin A (mem_filter.mp (mem_filter.mp hA).1).1 B (mem_filter.mp (mem_filter.mp hB).1).1 hne)
          rw [card_pair hqne] at hle; omega
      have h1 := hq_le q₁ (mem_insert_self _ _)
      have h2 := hq_le q₂ (mem_insert_of_mem (mem_singleton_self _))
      have htot := (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) 1))
      dsimp only [k1, k2] at h1 h2 ⊢; split_ifs at h1 h2 ⊢ <;> omega
    dsimp only [k1, k2] at hdeg_le hExt_w2_le; split_ifs at hdeg_le hExt_w2_le <;> omega
  · -- m ≠ {q₁, q₂}: one endpoint in {q₁, q₂} and one in W, so Ext = Ext(a) ∪ Ext(b)!
    obtain ⟨q0, hq0⟩ := hB7_hits_q m (hMsub hmM) (mem_filter.mp hm7).2
    have hq0m : q0 ∈ m := (mem_inter.mp hq0).1
    have hq0_q : q0 ∈ ({q₁, q₂} : Block13) := (mem_inter.mp hq0).2
    have hex_uw : ∃ u w, u ∈ ({q₁, q₂} : Block13) ∧ w ∈ W ∧ m = {u, w} := by
      have ha_or_b : q0 = a ∨ q0 = b := by simpa [hmab] using hq0m
      rcases ha_or_b with rfl | rfl
      · have hbW : b ∈ W := by
          rw [hQ_eq] at hbQ
          rcases mem_insert.mp hbQ with hb1 | hb'
          · exfalso; apply hm12; rw [hmab, hb1]
            rcases (by simpa using hq0_q : q0 = q₁ ∨ q0 = q₂) with hq01 | hq02
            · exact absurd (hq01.trans hb1.symm) hab
            · rw [hq02]; exact pair_comm _ _
          · rcases mem_insert.mp hb' with hb2 | hbW
            · exfalso; apply hm12; rw [hmab, hb2]
              rcases (by simpa using hq0_q : q0 = q₁ ∨ q0 = q₂) with hq01 | hq02
              · rw [hq01]
              · exact absurd (hq02.trans hb2.symm) hab
            · exact hbW
        exact ⟨q0, b, hq0_q, hbW, hmab⟩
      · have haW : a ∈ W := by
          rw [hQ_eq] at haQ
          rcases mem_insert.mp haQ with ha1 | ha'
          · exfalso; apply hm12; rw [hmab, ha1]
            rcases (by simpa using hq0_q : q0 = q₁ ∨ q0 = q₂) with hq01 | hq02
            · exact absurd (ha1.trans hq01.symm) hab
            · rw [hq02]
          · rcases mem_insert.mp ha' with ha2 | haW
            · exfalso; apply hm12; rw [hmab, ha2]
              rcases (by simpa using hq0_q : q0 = q₁ ∨ q0 = q₂) with hq01 | hq02
              · rw [hq01]; exact pair_comm _ _
              · exact absurd (ha2.trans hq02.symm) hab
            · exact haW
        exact ⟨q0, a, hq0_q, haW, hmab.trans (pair_comm _ _)⟩
    obtain ⟨u, w, huq, hwW, hm_uw⟩ := hex_uw
    have hdj_uw : Disjoint (Ext.filter fun D => u ∈ D) (Ext.filter fun D => w ∈ D) :=
      disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ m (hMsub hmM) D (mem_filter.mp h1).1
        (by rw [hm_uw]; exact insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
    have h6le : 6 ≤ (Ext.filter fun D => u ∈ D).card + (Ext.filter fun D => w ∈ D).card := by
      have hFu : (Forb7 u).card = 1 + (Ext.filter fun D => u ∈ D).card := by
        rcases (by simpa using huq : u = q₁ ∨ u = q₂) with rfl | rfl <;> assumption
      have hFw : (Forb7 w).card = (Ext.filter fun D => w ∈ D).card := hForbW_card w hwW
      have hsum : (Forb7 u).card + (Forb7 w).card = (Forb7 a).card + (Forb7 b).card := by
        have h1 : a ∈ ({u, w} : Block13) := hm_uw ▸ hmab ▸ mem_insert_self _ _
        have h2 : b ∈ ({u, w} : Block13) := hm_uw ▸ hmab ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using h1 : a = u ∨ a = w) with ha1 | ha2 <;>
          rcases (by simpa using h2 : b = u ∨ b = w) with hb1 | hb2
        · exact absurd (ha1.trans hb1.symm) hab
        · rw [ha1, hb2]
        · rw [ha2, hb1]; omega
        · exact absurd (ha2.trans hb2.symm) hab
      omega
    have hun_Ext : (Ext.filter fun D => u ∈ D) ∪ (Ext.filter fun D => w ∈ D) = Ext :=
      eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
        (by rw [card_union_of_disjoint hdj_uw]; omega)
    -- Contradiction: D0 ∈ Ext = Ext(u) ∪ Ext(w), so u ∈ D0 or w ∈ D0, contradicting hD0_noVM!
    have huVM : u ∈ VM := mem_biUnion.mpr ⟨m, hmM, hm_uw ▸ mem_insert_self _ _⟩
    have hwVM : w ∈ VM := mem_biUnion.mpr ⟨m, hmM, hm_uw ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    rcases mem_union.mp (hun_Ext.symm ▸ hD0E) with h1 | h2
    · exact hD0_noVM u huVM (mem_filter.mp h1).2
    · exact hD0_noVM w hwVM (mem_filter.mp h2).2

set_option maxHeartbeats 2400000 in
/-- In Half 2, any stuck edge `{w1, w2}` forces `M.card = 2`. -/
lemma k42_half2_M_card_eq2
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hQ6 : Q.card = 6)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (hMB7_0 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card = 0)
    (w1 w2 : Fin 13) (hw1W : w1 ∈ W) (hw2W : w2 ∈ W) (hw12 : w1 ≠ w2)
    (hw12E : ({w1, w2} : Block13) ∈ EQQ)
    (hw1VM : w1 ∈ M.biUnion id) (hw2nVM : w2 ∉ M.biUnion id)
    (hdw1_5 : (EQQ.filter fun e => w1 ∈ e).card + (Ext.filter fun D => w1 ∈ D).card = 5)
    (hdw1_noQ : (Ext.filter fun D => w1 ∈ D ∧ D ⊆ Q).card = 0)
    (hdw2_5 : (EQQ.filter fun e => w2 ∈ e).card + (Ext.filter fun D => w2 ∈ D).card = 5)
    (hdw2_noQ : (Ext.filter fun D => w2 ∈ D ∧ D ⊆ Q).card = 0) :
    M.card = 2 := by
  let VM := M.biUnion id
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hw1Q : w1 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw1W)
  have hw2Q : w2 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw2W)
  have hM_pos : 1 ≤ M.card := by obtain ⟨m, hm, _⟩ := mem_biUnion.mp hw1VM; exact card_pos.mpr ⟨m, hm⟩
  have hM_lt3 : M.card < 3 := by
    by_contra hge
    have hVMeq : VM = Q := eq_of_subset_of_card_le hVM_sub_Q (by omega)
    exact hw2nVM (by change w2 ∈ VM; rw [hVMeq]; exact hw2Q)
  by_contra hne2
  have hM1 : M.card = 1 := by omega
  obtain ⟨m1, hm1M, hw1m1⟩ := mem_biUnion.mp hw1VM
  have hMeq : M = {m1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hm1M) (by rw [card_singleton, hM1])).symm
  obtain ⟨a, b, hab, hm1ab⟩ := card_eq_two.mp (hEQQ2 m1 (hMsub hm1M))
  have hex_u1 : ∃ u1, u1 ≠ w1 ∧ m1 = {w1, u1} := by
    rcases (by simpa [hm1ab] using hw1m1 : w1 = a ∨ w1 = b) with rfl | rfl
    · exact ⟨b, hab.symm, hm1ab⟩
    · exact ⟨a, hab, hm1ab.trans (pair_comm _ _)⟩
  obtain ⟨u1, hu1_ne1, hm1_eq⟩ := hex_u1
  have hu1Q : u1 ∈ Q := hEQQsub m1 (hMsub hm1M) (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _))
  have hu1_ne2 : u1 ≠ w2 := fun h => hw2nVM (mem_biUnion.mpr ⟨m1, hm1M, hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)⟩)
  have hVM_eq : VM = {w1, u1} := by
    ext t; simp only [VM, hMeq, mem_biUnion, mem_singleton, id_eq]
    exact ⟨fun ⟨_, h, ht⟩ => hm1_eq ▸ h ▸ ht, fun ht => ⟨m1, rfl, hm1_eq.symm ▸ ht⟩⟩
  let I3 := (Q \ VM).erase w2
  have hI3_card : I3.card = 3 := by
    rw [card_erase_of_mem (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩), card_sdiff_of_subset hVM_sub_Q, hQ6]; omega
  -- No edge in EQQ has both endpoints in Q \ VM!
  have hnotE_out : ∀ x ∈ Q \ VM, ∀ y ∈ Q \ VM, x ≠ y → ({x, y} : Block13) ∉ EQQ := fun x hx y hy hxy hE => by
    obtain ⟨t, ht, htne, htVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {x, y} hE x (mem_insert_self _ _) (mem_sdiff.mp hx).2
    rcases (by simpa using ht : t = x ∨ t = y) with rfl | rfl; exact htne rfl; exact (mem_sdiff.mp hy).2 htVM
  -- Helper: any 2-matching beats M (since M.card = 1 and M ∩ B7 = ∅)!
  have hno_2match : ∀ e₁ ∈ EQQ, ∀ e₂ ∈ EQQ, Disjoint e₁ e₂ → False := fun e₁ h1 e₂ h2 hdj => by
    have hne : e₁ ≠ e₂ := fun h => by
      obtain ⟨t, ht⟩ := card_pos.mp (by rw [hEQQ2 e₁ h1]; omega : 0 < e₁.card)
      exact disjoint_left.mp hdj ht (h ▸ ht)
    have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {e₁, e₂} (insert_subset h1 (singleton_subset_iff.mpr h2))
      (fun x hx y hy hxy => by
        rcases (by simpa using hx : x = e₁ ∨ x = e₂) with hx1 | hx2 <;>
          rcases (by simpa using hy : y = e₁ ∨ y = e₂) with hy1 | hy2
        · exact absurd (hx1.trans hy1.symm) hxy
        · rw [hx1, hy2]; exact hdj
        · rw [hx2, hy1]; exact hdj.symm
        · exact absurd (hx2.trans hy2.symm) hxy)
      (by rw [hMB7_0]; exact Nat.zero_le _)
    rw [card_pair hne] at hle; omega
  -- No edge between u1 and I3 (else {{w1, w2}, {u1, x}} is a 2-matching!)
  have hu1_notI3 : ∀ x ∈ I3, ({u1, x} : Block13) ∉ EQQ := fun x hx hE => by
    have hxnVM := (mem_sdiff.mp (mem_of_mem_erase hx)).2
    have hdj : Disjoint ({w1, w2} : Block13) {u1, x} := disjoint_left.mpr fun t h1 h2 => by
      rcases (by simpa using h1 : t = w1 ∨ t = w2) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = u1 ∨ _ = x) with h | h
      · exact hu1_ne1 h.symm
      · exact hxnVM (h ▸ hw1VM)
      · exact hu1_ne2 h.symm
      · exact (mem_erase.mp hx).1 h.symm
    exact hno_2match {w1, w2} hw12E {u1, x} hE hdj
  have hdj_E12 : Disjoint (Ext.filter fun D => w1 ∈ D) (Ext.filter fun D => w2 ∈ D) :=
    disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ {w1, w2} hw12E D (mem_filter.mp h1).1
      (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
  -- Also no block D ∈ Ext(w1) ∪ Ext(w2) can contain 2 distinct vertices of Q \ {w1, w2} (by hdw1_noQ / hdw2_noQ)!
  have hnot_in_E12 : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → x ≠ w1 → x ≠ w2 → y ≠ w1 → y ≠ w2 →
      ∀ D ∈ Ext, x ∈ D → y ∈ D → D ∉ (Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D) := by
    intro x hxQ y hyQ hxy hxw1 hxw2 hyw1 hyw2 D hDE hxD hyD hmem
    rcases mem_union.mp hmem with h1 | h2
    · have hw1D := (mem_filter.mp h1).2
      have hDeq : D = {w1, x, y} := (eq_of_subset_of_card_le
        (insert_subset hw1D (insert_subset hxD (singleton_subset_iff.mpr hyD)))
        (by rw [card_insert_of_notMem (by simp [hxw1.symm, hyw1.symm]), card_pair hxy, hExt3 D hDE])).symm
      have hsubQ : D ⊆ Q := by rw [hDeq]; exact insert_subset hw1Q (insert_subset hxQ (singleton_subset_iff.mpr hyQ))
      have hpos : 0 < (Ext.filter fun D' => w1 ∈ D' ∧ D' ⊆ Q).card := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, hw1D, hsubQ⟩⟩
      omega
    · have hw2D := (mem_filter.mp h2).2
      have hDeq : D = {w2, x, y} := (eq_of_subset_of_card_le
        (insert_subset hw2D (insert_subset hxD (singleton_subset_iff.mpr hyD)))
        (by rw [card_insert_of_notMem (by simp [hxw2.symm, hyw2.symm]), card_pair hxy, hExt3 D hDE])).symm
      have hsubQ : D ⊆ Q := by rw [hDeq]; exact insert_subset hw2Q (insert_subset hxQ (singleton_subset_iff.mpr hyQ))
      have hpos : 0 < (Ext.filter fun D' => w2 ∈ D' ∧ D' ⊆ Q).card := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, hw2D, hsubQ⟩⟩
      omega
  -- Pick 3 distinct vertices x, y, z of I3!
  obtain ⟨x, hxI3⟩ := card_pos.mp (by omega : 0 < I3.card)
  obtain ⟨y, hyI3⟩ := card_pos.mp (by rw [card_erase_of_mem hxI3]; omega : 0 < (I3.erase x).card)
  obtain ⟨z, hzI3⟩ := card_pos.mp (by rw [card_erase_of_mem hyI3, card_erase_of_mem hxI3]; omega : 0 < ((I3.erase x).erase y).card)
  have hxy : x ≠ y := (mem_erase.mp hyI3).1.symm
  have hxz : x ≠ z := (mem_erase.mp (mem_of_mem_erase hzI3)).1.symm
  have hyz : y ≠ z := (mem_erase.mp hzI3).1.symm
  have hyI : y ∈ I3 := mem_of_mem_erase hyI3
  have hzI : z ∈ I3 := mem_of_mem_erase (mem_of_mem_erase hzI3)
  have hmemQ : ∀ t ∈ I3, t ∈ Q ∧ t ≠ w1 ∧ t ≠ u1 ∧ t ≠ w2 := fun t ht => by
    have h1 := mem_sdiff.mp (mem_of_mem_erase ht)
    refine ⟨h1.1, fun h => h1.2 (by rw [hVM_eq, h]; exact mem_insert_self _ _),
      fun h => h1.2 (by rw [hVM_eq, h]; exact mem_insert_of_mem (mem_singleton_self _)), (mem_erase.mp ht).1⟩
  obtain ⟨hxQ, hxw1, hxu1, hxw2⟩ := hmemQ x hxI3
  obtain ⟨hyQ, hyw1, hyu1, hyw2⟩ := hmemQ y hyI
  obtain ⟨hzQ, hzw1, hzu1, hzw2⟩ := hmemQ z hzI
  by_cases hu1w2 : ({u1, w2} : Block13) ∈ EQQ
  · -- {u1, w2} ∈ EQQ ⇒ no edge between w1 and I3 either (else {{w1, t}, {u1, w2}} is a 2-matching!)
    have hw1_notI3 : ∀ t ∈ I3, ({w1, t} : Block13) ∉ EQQ := fun t ht hE => by
      obtain ⟨_, htw1, htu1, htw2⟩ := hmemQ t ht
      have hdj : Disjoint ({w1, t} : Block13) {u1, w2} := disjoint_left.mpr fun s h1 h2 => by
        rcases (by simpa using h1 : s = w1 ∨ s = t) with rfl | rfl <;>
          rcases (by simpa using h2 : _ = u1 ∨ _ = w2) with h | h
        · exact hu1_ne1 h.symm
        · exact hw12 h
        · exact htu1 h
        · exact htw2 h
      exact hno_2match {w1, t} hE {u1, w2} hu1w2 hdj
    -- So deg_EQQ(w1) ≤ 2 and deg_EQQ(w2) ≤ 2 ⇒ |Ext(w1)| ≥ 3 and |Ext(w2)| ≥ 3 ⇒ Ext = Ext(w1) ∪ Ext(w2)!
    have hd1 : (EQQ.filter fun e => w1 ∈ e).card ≤ 2 := by
      have hsub : EQQ.filter (fun e => w1 ∈ e) ⊆ {{w1, u1}, {w1, w2}} := fun e he => by
        obtain ⟨heE, hw1e⟩ := mem_filter.mp he
        obtain ⟨s, t, hst, hest⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ r, r ≠ w1 ∧ e = {w1, r} := by
          rcases (by simpa [hest] using hw1e : w1 = s ∨ w1 = t) with rfl | rfl
          · exact ⟨t, hst.symm, hest⟩
          · exact ⟨s, hst, hest.trans (pair_comm _ _)⟩
        obtain ⟨r, hrne, her⟩ := hex
        have hrQ := hEQQsub e heE (her ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hru : r = u1; exact mem_insert.mpr (Or.inl (her.trans (by rw [hru])))
        by_cases hrw2 : r = w2; exact mem_insert_of_mem (mem_singleton.mpr (her.trans (by rw [hrw2])))
        exfalso; apply hw1_notI3 r (mem_erase.mpr ⟨hrw2, mem_sdiff.mpr ⟨hrQ, by simp [hVM_eq, hrne, hru]⟩⟩); exact her ▸ heE
      exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
    have hd2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
      have hsub : EQQ.filter (fun e => w2 ∈ e) ⊆ {{w1, w2}, {u1, w2}} := fun e he => by
        obtain ⟨heE, hw2e⟩ := mem_filter.mp he
        obtain ⟨s, t, hst, hest⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ r, r ≠ w2 ∧ e = {w2, r} := by
          rcases (by simpa [hest] using hw2e : w2 = s ∨ w2 = t) with rfl | rfl
          · exact ⟨t, hst.symm, hest⟩
          · exact ⟨s, hst, hest.trans (pair_comm _ _)⟩
        obtain ⟨r, hrne, her⟩ := hex
        have hrQ := hEQQsub e heE (her ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hrw1 : r = w1; exact mem_insert.mpr (Or.inl (her.trans (by rw [hrw1, pair_comm])))
        by_cases hru : r = u1; exact mem_insert_of_mem (mem_singleton.mpr (her.trans (by rw [hru, pair_comm])))
        exfalso; exact hnotE_out w2 (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) r (mem_sdiff.mpr ⟨hrQ, by simp [hVM_eq, hrw1, hru]⟩) hrne.symm (her ▸ heE)
      exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by rw [card_singleton]))
    have hun : (Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D) = Ext :=
      eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
        (by rw [card_union_of_disjoint hdj_E12]; omega)
    obtain ⟨D, hDE, hxD, hyD⟩ := (hcovQ x hxQ y hyQ hxy).resolve_left (hnotE_out x (mem_of_mem_erase hxI3) y (mem_of_mem_erase hyI) hxy)
    exact hnot_in_E12 x hxQ y hyQ hxy hxw1 hxw2 hyw1 hyw2 D hDE hxD hyD (hun.symm ▸ hDE)
  · -- {u1, w2} ∉ EQQ ⇒ deg_EQQ(w2) = 1 ⇒ |Ext(w2)| = 4 ⇒ |Ext \ (Ext(w1) ∪ Ext(w2))| ≤ 2!
    -- Wait: all 6 pairs inside the 4-set {u1, x, y, z} are non-edges, so every pair is covered by Ext_rem = Ext \ (Ext(w1) ∪ Ext(w2))!
    -- Since |Ext_rem| ≤ 2 and each D ∈ Ext_rem has |D| = 3 (covers ≤ 3 pairs of {u1, x, y, z}),
    -- wait: 2 blocks can cover 6 pairs ONLY if each covers 3 pairs (size 3 in {u1, x, y, z}) AND they are pair-disjoint!
    -- Two 3-subsets of a 4-set ALWAYS intersect in ≥ 2 vertices, contradicting hExt_lin!!
    have hd2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 1 := by
      have hsub : EQQ.filter (fun e => w2 ∈ e) ⊆ {{w1, w2}} := fun e he => by
        obtain ⟨heE, hw2e⟩ := mem_filter.mp he
        obtain ⟨s, t, hst, hest⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ r, r ≠ w2 ∧ e = {w2, r} := by
          rcases (by simpa [hest] using hw2e : w2 = s ∨ w2 = t) with rfl | rfl
          · exact ⟨t, hst.symm, hest⟩
          · exact ⟨s, hst, hest.trans (pair_comm _ _)⟩
        obtain ⟨r, hrne, her⟩ := hex
        have hrQ := hEQQsub e heE (her ▸ mem_insert_of_mem (mem_singleton_self _))
        by_cases hrw1 : r = w1; exact mem_singleton.mpr (her.trans (by rw [hrw1, pair_comm]))
        by_cases hru : r = u1; exact absurd (by rw [← hru, pair_comm, ← her]; exact heE) hu1w2
        exfalso; exact hnotE_out w2 (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) r (mem_sdiff.mpr ⟨hrQ, by simp [hVM_eq, hrw1, hru]⟩) hrne.symm (her ▸ heE)
      exact (card_le_card hsub).trans (by rw [card_singleton])
    have hEw2_4 : 4 ≤ (Ext.filter fun D => w2 ∈ D).card := by omega
    let Ext_rem := Ext \ (Ext.filter fun D => w2 ∈ D)
    have hExt_rem_le2 : Ext_rem.card ≤ 2 := by
      rw [card_sdiff_of_subset (filter_subset _ _)]; omega
    -- All 6 pairs in {u1, x, y, z} are covered by Ext_rem (none can be in Ext(w2) by hdw2_noQ)!
    let S4 : Block13 := {u1, x, y, z}
    have hS4_card : S4.card = 4 := by
      dsimp only [S4]
      rw [card_insert_of_notMem (by simp [hxu1.symm, hyu1.symm, hzu1.symm]),
          card_insert_of_notMem (by simp [hxy, hxz]), card_pair hyz]
    have hcov_S4 : ∀ a ∈ S4, ∀ b ∈ S4, a ≠ b → ∃ D ∈ Ext_rem, a ∈ D ∧ b ∈ D := fun a ha b hb hab' => by
      have ha_info : a ∈ Q ∧ a ≠ w1 ∧ a ≠ w2 := by
        rcases (by simpa [S4] using ha : a = u1 ∨ a = x ∨ a = y ∨ a = z) with rfl | rfl | rfl | rfl
        · exact ⟨hu1Q, hu1_ne1, hu1_ne2⟩
        · exact ⟨hxQ, hxw1, hxw2⟩
        · exact ⟨hyQ, hyw1, hyw2⟩
        · exact ⟨hzQ, hzw1, hzw2⟩
      have hb_info : b ∈ Q ∧ b ≠ w1 ∧ b ≠ w2 := by
        rcases (by simpa [S4] using hb : b = u1 ∨ b = x ∨ b = y ∨ b = z) with rfl | rfl | rfl | rfl
        · exact ⟨hu1Q, hu1_ne1, hu1_ne2⟩
        · exact ⟨hxQ, hxw1, hxw2⟩
        · exact ⟨hyQ, hyw1, hyw2⟩
        · exact ⟨hzQ, hzw1, hzw2⟩
      have hnotE : ({a, b} : Block13) ∉ EQQ := by
        rcases (by simpa [S4] using ha : a = u1 ∨ a = x ∨ a = y ∨ a = z) with ha1 | ha2 | ha3 | ha4 <;>
          rcases (by simpa [S4] using hb : b = u1 ∨ b = x ∨ b = y ∨ b = z) with hb1 | hb2 | hb3 | hb4
        · exact absurd (ha1.trans hb1.symm) hab'
        · rw [ha1, hb2]; exact hu1_notI3 x hxI3
        · rw [ha1, hb3]; exact hu1_notI3 y hyI
        · rw [ha1, hb4]; exact hu1_notI3 z hzI
        · rw [ha2, hb1]; exact fun h => hu1_notI3 x hxI3 (pair_comm x u1 ▸ h)
        · exact absurd (ha2.trans hb2.symm) hab'
        · rw [ha2, hb3]; exact hnotE_out x (mem_of_mem_erase hxI3) y (mem_of_mem_erase hyI) hxy
        · rw [ha2, hb4]; exact hnotE_out x (mem_of_mem_erase hxI3) z (mem_of_mem_erase hzI) hxz
        · rw [ha3, hb1]; exact fun h => hu1_notI3 y hyI (pair_comm y u1 ▸ h)
        · rw [ha3, hb2]; exact hnotE_out y (mem_of_mem_erase hyI) x (mem_of_mem_erase hxI3) hxy.symm
        · exact absurd (ha3.trans hb3.symm) hab'
        · rw [ha3, hb4]; exact hnotE_out y (mem_of_mem_erase hyI) z (mem_of_mem_erase hzI) hyz
        · rw [ha4, hb1]; exact fun h => hu1_notI3 z hzI (pair_comm z u1 ▸ h)
        · rw [ha4, hb2]; exact hnotE_out z (mem_of_mem_erase hzI) x (mem_of_mem_erase hxI3) hxz.symm
        · rw [ha4, hb3]; exact hnotE_out z (mem_of_mem_erase hzI) y (mem_of_mem_erase hyI) hyz.symm
        · exact absurd (ha4.trans hb4.symm) hab'
      obtain ⟨D, hDE, haD, hbD⟩ := (hcovQ a ha_info.1 b hb_info.1 hab').resolve_left hnotE
      refine ⟨D, mem_sdiff.mpr ⟨hDE, fun h2 => hnot_in_E12 a ha_info.1 b hb_info.1 hab' ha_info.2.1 ha_info.2.2 hb_info.2.1 hb_info.2.2 D hDE haD hbD (mem_union_right _ h2)⟩, haD, hbD⟩
    -- Count ordered pairs (a, b) in S4 with a ≠ b (12 pairs!): each D ∈ Ext_rem covers ≤ |D ∩ S4| * (|D ∩ S4| - 1) ≤ 6!
    -- Even simpler: pick D1 ∈ Ext_rem covering {u1, x}. Since |D1| = 3, D1 misses at least one of {y, z}, say y ∉ D1!
    obtain ⟨D1, hD1r, hu1D1, hxD1⟩ := hcov_S4 u1 (by simp [S4]) x (by simp [S4]) hxu1.symm
    have hD1E := (mem_sdiff.mp hD1r).1
    have hex_miss : ∃ v ∈ ({y, z} : Block13), v ∉ D1 := by
      by_contra hall; push Not at hall
      have hsub : ({u1, x, y, z} : Block13) ⊆ D1 :=
        insert_subset hu1D1 (insert_subset hxD1 (insert_subset (hall y (mem_insert_self _ _)) (singleton_subset_iff.mpr (hall z (mem_insert_of_mem (mem_singleton_self _))))))
      have := card_le_card hsub; rw [show ({u1, x, y, z} : Block13).card = 4 from hS4_card, hExt3 D1 hD1E] at this; omega
    obtain ⟨v, hv_yz, hvnD1⟩ := hex_miss
    have hvS4 : v ∈ S4 := by rcases (by simpa using hv_yz : v = y ∨ v = z) with rfl | rfl <;> simp [S4]
    have hv_ne_u1 : v ≠ u1 := fun h => hvnD1 (h ▸ hu1D1)
    have hv_ne_x : v ≠ x := fun h => hvnD1 (h ▸ hxD1)
    obtain ⟨D2, hD2r, hvD2, hu1D2⟩ := hcov_S4 v hvS4 u1 (by simp [S4]) hv_ne_u1
    obtain ⟨D3, hD3r, hvD3, hxD3⟩ := hcov_S4 v hvS4 x (by simp [S4]) hv_ne_x
    have hD2_ne1 : D2 ≠ D1 := fun h => hvnD1 (h ▸ hvD2)
    have hD3_ne1 : D3 ≠ D1 := fun h => hvnD1 (h ▸ hvD3)
    have hD2_eq3 : D2 = D3 := by
      by_contra hne
      have h3le := card_le_card (insert_subset hD1r (insert_subset hD2r (singleton_subset_iff.mpr hD3r)))
      rw [card_insert_of_notMem (by simp [hD2_ne1.symm, hD3_ne1.symm]), card_pair hne] at h3le; omega
    have hsub2 : ({u1, x} : Block13) ⊆ D1 ∩ D2 :=
      insert_subset (mem_inter.mpr ⟨hu1D1, hu1D2⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hxD1, hD2_eq3 ▸ hxD3⟩))
    have hle1 := (card_le_card hsub2).trans (hExt_lin D1 hD1E D2 (mem_sdiff.mp hD2r).1 hD2_ne1.symm)
    rw [card_pair hxu1.symm] at hle1; omega

/-- Helper for `M.card = 2`, `(M ∩ B7).card = 0`: no 3-matching exists in `EQQ`. -/
lemma k42_half2_no_3matching
    (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7)) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (hM2 : M.card = 2)
    (hMB7_0 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card = 0)
    (e₁ e₂ e₃ : Block13) (h1 : e₁ ∈ EQQ) (h2 : e₂ ∈ EQQ) (h3 : e₃ ∈ EQQ)
    (hd12 : Disjoint e₁ e₂) (hd13 : Disjoint e₁ e₃) (hd23 : Disjoint e₂ e₃) :
    False := by
  have hne : ∀ a ∈ EQQ, ∀ b ∈ EQQ, Disjoint a b → a ≠ b := fun a ha _ _ hdj heq => by
    obtain ⟨t, ht⟩ := card_pos.mp (by rw [hEQQ2 a ha]; omega : 0 < a.card)
    exact disjoint_left.mp hdj ht (heq ▸ ht)
  have hne12 := hne e₁ h1 e₂ h2 hd12
  have hne13 := hne e₁ h1 e₃ h3 hd13
  have hne23 := hne e₂ h2 e₃ h3 hd23
  have hle := k42_M_max_card Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
    {e₁, e₂, e₃} (insert_subset h1 (insert_subset h2 (singleton_subset_iff.mpr h3)))
    (fun x hx y hy hxy => by
      rcases (by simpa using hx : x = e₁ ∨ x = e₂ ∨ x = e₃) with hx1 | hx2 | hx3 <;>
        rcases (by simpa using hy : y = e₁ ∨ y = e₂ ∨ y = e₃) with hy1 | hy2 | hy3
      · exact absurd (hx1.trans hy1.symm) hxy
      · rw [hx1, hy2]; exact hd12
      · rw [hx1, hy3]; exact hd13
      · rw [hx2, hy1]; exact hd12.symm
      · exact absurd (hx2.trans hy2.symm) hxy
      · rw [hx2, hy3]; exact hd23
      · rw [hx3, hy1]; exact hd13.symm
      · rw [hx3, hy2]; exact hd23.symm
      · exact absurd (hx3.trans hy3.symm) hxy)
    (by rw [hMB7_0]; exact Nat.zero_le _)
  rw [card_insert_of_notMem (by simp [hne12, hne13]), card_pair hne23] at hle; omega

set_option maxHeartbeats 2400000 in
/-- In Half 2 (`M.card = 2`, `M ∩ B7 = ∅`, `Q \ VM = {w2, z}`), `d_EQQ(w2) + d_EQQ(z) ≤ 4`. -/
lemma k42_half2_deg_w2_z_le4
    (Q : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂) (hQ6 : Q.card = 6)
    (EQQ M : Finset Block13) (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (Forb7 : Fin 13 → Finset (Fin 7)) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (hM2 : M.card = 2)
    (hMB7_0 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card = 0)
    (w2 z : Fin 13) (hw2z : w2 ≠ z) (hw2Q : w2 ∈ Q) (hzQ : z ∈ Q)
    (hw2nVM : w2 ∉ M.biUnion id) (hznVM : z ∉ M.biUnion id) :
    (EQQ.filter fun e => w2 ∈ e).card + (EQQ.filter fun e => z ∈ e).card ≤ 4 := by
  let VM := M.biUnion id
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  have hQVM_eq : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
    (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
    (by rw [card_pair hw2z, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
  have hw2z_notE : ({w2, z} : Block13) ∉ EQQ := fun hE => by
    obtain ⟨t, ht, htne, htVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {w2, z} hE w2 (mem_insert_self _ _) hw2nVM
    rcases (by simpa using ht : t = w2 ∨ t = z) with rfl | rfl; exact htne rfl; exact hznVM htVM
  -- For every m = {a, b} ∈ M, at most 2 edges between {w2, z} and {a, b} (else replacing m gives a 3-matching!)
  have hm_le2 : ∀ m ∈ M,
      ((m.filter fun v => ({w2, v} : Block13) ∈ EQQ).card + (m.filter fun v => ({z, v} : Block13) ∈ EQQ).card) ≤ 2 := by
    intro m hmM
    obtain ⟨a, b, hab, hmab⟩ := card_eq_two.mp (hEQQ2 m (hMsub hmM))
    obtain ⟨m2, hm2M⟩ := card_pos.mp (by rw [card_erase_of_mem hmM, hM2]; omega : 0 < (M.erase m).card)
    have hm2_ne : m2 ≠ m := (mem_erase.mp hm2M).1
    have hm2_in : m2 ∈ M := mem_of_mem_erase hm2M
    have hdj_m2 : ∀ v ∈ m, Disjoint ({w2, v} : Block13) m2 ∧ Disjoint ({z, v} : Block13) m2 := fun v hvm =>
      ⟨disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = w2 ∨ t = v) with rfl | rfl
        · exact hw2nVM (mem_biUnion.mpr ⟨m2, hm2_in, h2⟩)
        · exact disjoint_left.mp (hMmatch m hmM m2 hm2_in hm2_ne.symm) hvm h2,
       disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = z ∨ t = v) with rfl | rfl
        · exact hznVM (mem_biUnion.mpr ⟨m2, hm2_in, h2⟩)
        · exact disjoint_left.mp (hMmatch m hmM m2 hm2_in hm2_ne.symm) hvm h2⟩
    have haVM : a ∈ VM := mem_biUnion.mpr ⟨m, hmM, hmab ▸ mem_insert_self _ _⟩
    have hbVM : b ∈ VM := mem_biUnion.mpr ⟨m, hmM, hmab ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hno_cross : ∀ x y, ({x, y} : Block13) = {a, b} → x ≠ y →
        ({w2, x} : Block13) ∈ EQQ → ({z, y} : Block13) ∈ EQQ → False := fun x y hxyeq hxy h1 h2 => by
      have hxVM : x ∈ VM := by rcases (by simpa [hxyeq] using mem_insert_self x {y} : x = a ∨ x = b) with rfl | rfl <;> assumption
      have hyVM : y ∈ VM := by
        have h : y ∈ ({x, y} : Block13) := mem_insert_of_mem (mem_singleton_self y)
        rw [hxyeq] at h; rcases (by simpa using h : y = a ∨ y = b) with rfl | rfl <;> assumption
      have hxm : x ∈ m := by rw [hmab, ← hxyeq]; exact mem_insert_self _ _
      have hym : y ∈ m := by rw [hmab, ← hxyeq]; exact mem_insert_of_mem (mem_singleton_self _)
      have hdj12 : Disjoint ({w2, x} : Block13) {z, y} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = w2 ∨ t = x) with rfl | rfl <;>
          rcases (by simpa using ht2 : _ = z ∨ _ = y) with h | h
        · exact hw2z h
        · exact hw2nVM (h ▸ hyVM)
        · exact hznVM (h ▸ hxVM)
        · exact hxy h
      exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
        {w2, x} {z, y} m2 h1 h2 (hMsub hm2_in) hdj12 (hdj_m2 x hxm).1 (hdj_m2 y hym).2
    rw [hmab, filter_insert, filter_singleton, filter_insert, filter_singleton]
    by_cases hwa : ({w2, a} : Block13) ∈ EQQ <;> by_cases hwb : ({w2, b} : Block13) ∈ EQQ <;>
      by_cases hza : ({z, a} : Block13) ∈ EQQ <;> by_cases hzb : ({z, b} : Block13) ∈ EQQ
    · exact absurd (hno_cross a b rfl hab hwa hzb) id
    · exact absurd (hno_cross b a (pair_comm _ _) hab.symm hwb hza) id
    · exact absurd (hno_cross a b rfl hab hwa hzb) id
    · simp only [if_pos hwa, if_pos hwb, if_neg hza, if_neg hzb, card_pair hab, card_empty]; omega
    · exact absurd (hno_cross a b rfl hab hwa hzb) id
    · simp only [if_pos hwa, if_neg hwb, if_pos hza, if_neg hzb, insert_empty_eq, card_singleton]; omega
    · exact absurd (hno_cross a b rfl hab hwa hzb) id
    · simp only [if_pos hwa, if_neg hwb, if_neg hza, if_neg hzb, insert_empty_eq, card_singleton, card_empty]; omega
    · exact absurd (hno_cross b a (pair_comm _ _) hab.symm hwb hza) id
    · exact absurd (hno_cross b a (pair_comm _ _) hab.symm hwb hza) id
    · simp only [if_neg hwa, if_pos hwb, if_neg hza, if_pos hzb, card_singleton]; omega
    · simp only [if_neg hwa, if_pos hwb, if_neg hza, if_neg hzb, card_singleton, card_empty]; omega
    · simp only [if_neg hwa, if_neg hwb, if_pos hza, if_pos hzb, card_pair hab, card_empty]; omega
    · simp only [if_neg hwa, if_neg hwb, if_pos hza, if_neg hzb, insert_empty_eq, card_singleton, card_empty]; omega
    · simp only [if_neg hwa, if_neg hwb, if_neg hza, if_pos hzb, card_singleton, card_empty]; omega
    · simp only [if_neg hwa, if_neg hwb, if_neg hza, if_neg hzb, card_empty]; omega
  -- Now deg_EQQ(w2) = |VM.filter (w2-nbr)| and deg_EQQ(z) = |VM.filter (z-nbr)|!
  have hdeg_eq : ∀ u ∈ ({w2, z} : Block13), u ∉ VM →
      (EQQ.filter fun e => u ∈ e).card ≤ (VM.filter fun v => ({u, v} : Block13) ∈ EQQ).card := fun u hu hunVM => by
    have hsub : EQQ.filter (fun e => u ∈ e) ⊆ (VM.filter fun v => ({u, v} : Block13) ∈ EQQ).image fun v => ({u, v} : Block13) := fun e he => by
      obtain ⟨heE, hue⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hEQQ2 e heE)
      have hex : ∃ v, v ≠ u ∧ e = {u, v} := by
        rcases (by simpa [hexy] using hue : u = x ∨ u = y) with rfl | rfl
        · exact ⟨y, hxy.symm, hexy⟩
        · exact ⟨x, hxy, hexy.trans (pair_comm _ _)⟩
      obtain ⟨v, hvne, hev⟩ := hex
      have hvVM : v ∈ VM := by
        obtain ⟨t, ht, htne, htVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
          e heE u hue hunVM
        rw [hev] at ht; rcases (by simpa using ht : t = u ∨ t = v) with rfl | rfl; exact absurd rfl htne; exact htVM
      exact mem_image.mpr ⟨v, mem_filter.mpr ⟨hvVM, hev ▸ heE⟩, hev.symm⟩
    exact (card_le_card hsub).trans card_image_le
  have hpw : (M : Set Block13).PairwiseDisjoint id := fun a ha b hb hne => hMmatch a ha b hb hne
  have hsum_f : ∀ P : Fin 13 → Prop, (VM.filter P).card = ∑ m ∈ M, (m.filter P).card := fun P => by
    have heq : VM.filter P = M.biUnion fun m => m.filter P := by
      ext v; simp only [VM, mem_filter, mem_biUnion, id_eq]; tauto
    rw [heq, card_biUnion]
    intro a ha b hb hne
    exact (hMmatch a ha b hb hne).mono (filter_subset _ _) (filter_subset _ _)
  have h1 := hdeg_eq w2 (mem_insert_self _ _) hw2nVM
  have h2 := hdeg_eq z (mem_insert_of_mem (mem_singleton_self _)) hznVM
  have h1' : (EQQ.filter fun e => w2 ∈ e).card ≤ ∑ m ∈ M, (m.filter fun v => ({w2, v} : Block13) ∈ EQQ).card :=
    h1.trans_eq (by convert hsum_f (fun v => ({w2, v} : Block13) ∈ EQQ))
  have h2' : (EQQ.filter fun e => z ∈ e).card ≤ ∑ m ∈ M, (m.filter fun v => ({z, v} : Block13) ∈ EQQ).card :=
    h2.trans_eq (by convert hsum_f (fun v => ({z, v} : Block13) ∈ EQQ))
  have htot : (∑ m ∈ M, (m.filter fun v => ({w2, v} : Block13) ∈ EQQ).card) +
      (∑ m ∈ M, (m.filter fun v => ({z, v} : Block13) ∈ EQQ).card) ≤ 4 := by
    rw [← sum_add_distrib]
    exact (sum_le_sum hm_le2).trans (by rw [sum_const, smul_eq_mul, hM2])
  omega

/-- Bundled state for a 1-step-recolor-stuck edge `{w1, w2}` in Half 2 (`M.card = 2`, `M ∩ B7 = ∅`). -/
private structure K42H2 where
  Q : Block13
  W : Block13
  q₁ : Fin 13
  q₂ : Fin 13
  hq12 : q₁ ≠ q₂
  hq1Q : q₁ ∈ Q
  hq2Q : q₂ ∈ Q
  hq1W : q₁ ∉ W
  hq2W : q₂ ∉ W
  hQ_eq : Q = insert q₁ (insert q₂ W)
  hW4 : W.card = 4
  EQQ : Finset Block13
  Ext : Finset Block13
  hEQQ2 : ∀ e ∈ EQQ, e.card = 2
  hEQQsub : ∀ e ∈ EQQ, e ⊆ Q
  hExt_le6 : Ext.card ≤ 6
  hExt3 : ∀ D ∈ Ext, D.card = 3
  hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1
  hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D
  hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D
  hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2
  Forb7 : Fin 13 → Finset (Fin 7)
  hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card
  hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card
  hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card
  hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
    (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5
  hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6
  hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6
  hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1
  hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1
  hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2
  M : Finset Block13
  hMsub : M ⊆ EQQ
  hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂
  hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty
  hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
    k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M
  P : Finset Block13
  hPsub : P ⊆ EQQ \ M
  col : Block13 → Fin 7
  hcol_d : ∀ e ∈ P, ∀ x ∈ e, col e ∉ Forb7 x
  hcol_p : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂
  w1 : Fin 13
  w2 : Fin 13
  hw1W : w1 ∈ W
  hw2W : w2 ∈ W
  hw12 : w1 ≠ w2
  he0_rem : ({w1, w2} : Block13) ∈ (EQQ \ M) \ P
  hw1VM : w1 ∈ M.biUnion id
  hw2nVM : w2 ∉ M.biUnion id
  hQ6 : Q.card = 6
  hw1Q : w1 ∈ Q
  hw2Q : w2 ∈ Q
  hw12E : ({w1, w2} : Block13) ∈ EQQ
  hw12nM : ({w1, w2} : Block13) ∉ M
  hw12nP : ({w1, w2} : Block13) ∉ P
  hused_card : ∀ v, ((P.filter fun e => v ∈ e).image col).card = (P.filter fun e => v ∈ e).card
  hfree_card : ∀ v, ((Finset.univ \ Forb7 v) \ ((P.filter fun e => v ∈ e).image col)).card + (Forb7 v).card + (P.filter fun e => v ∈ e).card = 7
  hdegP_VM : ∀ v ∈ M.biUnion id, (P.filter fun e => v ∈ e).card + 1 ≤ (EQQ.filter fun e => v ∈ e).card
  hdegP_le : ∀ v, (P.filter fun e => v ∈ e).card ≤ (EQQ.filter fun e => v ∈ e).card
  m1 : Block13
  hm1M : m1 ∈ M
  hw1m1 : w1 ∈ m1
  hdj_f12 : Disjoint ((Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col))
    ((Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col))
  hfw1_eq4 : ((Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col)).card = 4
  hfw2_eq3 : ((Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col)).card = 3
  hfun_univ : ((Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col)) ∪
    ((Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col)) = Finset.univ
  hdw1_5 : (EQQ.filter fun e => w1 ∈ e).card + (Ext.filter fun D => w1 ∈ D).card = 5
  hdw1_noQ : (Ext.filter fun D => w1 ∈ D ∧ D ⊆ Q).card = 0
  hdw2_5 : (EQQ.filter fun e => w2 ∈ e).card + (Ext.filter fun D => w2 ∈ D).card = 5
  hdw2_noQ : (Ext.filter fun D => w2 ∈ D ∧ D ⊆ Q).card = 0
  hdegP_w1_eq : (P.filter fun e => w1 ∈ e).card + 2 = (EQQ.filter fun e => w1 ∈ e).card
  hdegP_w2_eq : (P.filter fun e => w2 ∈ e).card + 1 = (EQQ.filter fun e => w2 ∈ e).card
  hallP_w1 : ∀ e ∈ EQQ, w1 ∈ e → e ≠ m1 → e ≠ {w1, w2} → e ∈ P
  hallP_w2 : ∀ e ∈ EQQ, w2 ∈ e → e ≠ {w1, w2} → e ∈ P
  hcomp_w1 : ∀ c : Fin 7, c ∈ Forb7 w1 ∨ c ∈ (P.filter fun e => w1 ∈ e).image col →
    c ∈ (Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col)
  hcomp_w2 : ∀ c : Fin 7, c ∈ Forb7 w2 ∨ c ∈ (P.filter fun e => w2 ∈ e).image col →
    c ∈ (Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col)
  hnx_free : ∀ x, ({w1, x} : Block13) ∈ P →
    Disjoint ((Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col))
      ((Finset.univ \ Forb7 x) \ ((P.filter fun e => x ∈ e).image col)) ∧
    ((Finset.univ \ Forb7 x) \ ((P.filter fun e => x ∈ e).image col)).card ≤ 2 ∧
    (Forb7 w2 \ Forb7 x).card + 1 ≤ (P.filter fun e => x ∈ e).card
  hny_free : ∀ y, ({w2, y} : Block13) ∈ P →
    Disjoint ((Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col))
      ((Finset.univ \ Forb7 y) \ ((P.filter fun e => y ∈ e).image col)) ∧
    ((Finset.univ \ Forb7 y) \ ((P.filter fun e => y ∈ e).image col)).card ≤ 3 ∧
    (Forb7 w1 \ Forb7 y).card + 1 ≤ (P.filter fun e => y ∈ e).card
  hMB7_0 : (M ∩ (EQQ.filter fun e => (k42List7 Forb7 e).card = 0)).card = 0
  hM2 : M.card = 2
  h2M : 2 * M.card = (M.biUnion id).card
  hVM_sub_Q : M.biUnion id ⊆ Q
  m2 : Block13
  hm2_ne1 : m2 ≠ m1
  hm2M : m2 ∈ M
  hMeq : M = {m1, m2}
  u1 : Fin 13
  hu1_ne1 : u1 ≠ w1
  hm1_eq : m1 = {w1, u1}
  a2 : Fin 13
  b2 : Fin 13
  ha2b2 : a2 ≠ b2
  hm2_eq : m2 = {a2, b2}
  hu1VM : u1 ∈ M.biUnion id
  ha2VM : a2 ∈ M.biUnion id
  hb2VM : b2 ∈ M.biUnion id
  hu1Q : u1 ∈ Q
  ha2Q : a2 ∈ Q
  hb2Q : b2 ∈ Q
  z : Fin 13
  hz_ne_w2 : z ≠ w2
  hzQ : z ∈ Q
  hznVM : z ∉ M.biUnion id
  hVM_eq4 : M.biUnion id = {w1, u1, a2, b2}
  hQ_eq6 : Q = {w1, u1, a2, b2, w2, z}
  hdj12_m : Disjoint m1 m2
  hw1_na2 : w1 ≠ a2
  hw1_nb2 : w1 ≠ b2
  hu1_na2 : u1 ≠ a2
  hu1_nb2 : u1 ≠ b2
  hw2_nu1 : w2 ≠ u1
  hw2_na2 : w2 ≠ a2
  hw2_nb2 : w2 ≠ b2
  hz_nw1 : z ≠ w1
  hz_nu1 : z ≠ u1
  hz_na2 : z ≠ a2
  hz_nb2 : z ≠ b2
  hw2z_notE : ({w2, z} : Block13) ∉ EQQ
  hu1z_notE : ({u1, z} : Block13) ∉ EQQ
  hd_w2z_le4 : (EQQ.filter fun e => w2 ∈ e).card + (EQQ.filter fun e => z ∈ e).card ≤ 4
  hdj_E12 : Disjoint (Ext.filter fun D => w1 ∈ D) (Ext.filter fun D => w2 ∈ D)
  hcov_out12 : ∀ r ∈ Q, ∀ s ∈ Q, r ≠ s → r ≠ w1 → r ≠ w2 → s ≠ w1 → s ≠ w2 →
    ({r, s} : Block13) ∉ EQQ →
    ∃ D ∈ Ext \ ((Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D)), r ∈ D ∧ s ∈ D
  hdeg_of_miss : ∀ v ∈ Q, ∀ S : Block13, S ⊆ Q.erase v → (∀ t ∈ S, ({v, t} : Block13) ∉ EQQ) →
    (EQQ.filter fun e => v ∈ e).card + S.card ≤ 5
  hnx_sub_q : ∀ x, ({w1, x} : Block13) ∈ P → x ∈ ({q₁, q₂} : Block13)

set_option maxHeartbeats 2400000 in
private lemma k42_half2_stepB (ctx : K42H2) : ∃ x ∈ ({ctx.q₁, ctx.q₂} : Block13), ({ctx.w1, x} : Block13) ∈ ctx.P := by
  rcases ctx with ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  by_contra hno; push Not at hno
  have hP1_0 : (P.filter fun e => w1 ∈ e).card = 0 := by
    rw [card_eq_zero]; ext e; simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨heP, hw1e⟩
    have heE := (mem_sdiff.mp (hPsub heP)).1
    obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
    have hex : ∃ x, e = {w1, x} := by
      rcases (by simpa [hers] using hw1e : w1 = r ∨ w1 = s) with rfl | rfl
      · exact ⟨s, hers⟩
      · exact ⟨r, hers.trans (pair_comm _ _)⟩
    obtain ⟨x, rfl⟩ := hex
    exact hno x (hnx_sub_q x heP) heP
  have hdw1_2 : (EQQ.filter fun e => w1 ∈ e).card = 2 := by omega
  have hEw1_3 : (Ext.filter fun D => w1 ∈ D).card = 3 := by omega
  have hFw1_3 : (Forb7 w1).card = 3 := by rw [hForbW_card w1 hw1W, hEw1_3]
  have hw1_only : ∀ t ∈ Q, t ≠ w1 → t ≠ u1 → t ≠ w2 → ({w1, t} : Block13) ∉ EQQ := fun t _ ht1 htu ht2 hE => by
    have hne1 : ({w1, t} : Block13) ≠ m1 := fun h => by
      have : t ∈ ({w1, u1} : Block13) := hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (by simpa using this : t = w1 ∨ t = u1) with h' | h'; exact ht1 h'; exact htu h'
    have hne2 : ({w1, t} : Block13) ≠ {w1, w2} := fun h => by
      have : t ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (by simpa using this : t = w1 ∨ t = w2) with h' | h'; exact ht1 h'; exact ht2 h'
    have hP := hallP_w1 {w1, t} hE (mem_insert_self _ _) hne1 hne2
    exact hno t (hnx_sub_q t hP) hP
  obtain ⟨D_uz, hDuz_out, hu1Duz, hzDuz⟩ := hcov_out12 u1 hu1Q z hzQ hz_nu1.symm hu1_ne1 hw2_nu1.symm hz_nw1 hz_ne_w2 hu1z_notE
  have hEw2_le2 : (Ext.filter fun D => w2 ∈ D).card ≤ 2 := by
    have hsub := insert_subset (mem_sdiff.mp hDuz_out).1 (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext))
    have hc := (card_le_card hsub).trans hExt_le6
    rw [card_insert_of_notMem (mem_sdiff.mp hDuz_out).2, card_union_of_disjoint hdj_E12] at hc; omega
  have hdw2_ge3 : 3 ≤ (EQQ.filter fun e => w2 ∈ e).card := by omega
  by_cases hdw2_4 : (EQQ.filter fun e => w2 ∈ e).card = 4
  · -- Case B1: d(w2) = 4, d(z) = 0, w2 hits ALL of VM!
    have hdz0 : (EQQ.filter fun e => z ∈ e).card = 0 := by omega
    have hw2_allVM : ∀ v ∈ VM, v ≠ w1 → ({w2, v} : Block13) ∈ EQQ := fun v hv hvne => by
      by_contra hnot
      have hle := hdeg_of_miss w2 hw2Q {z, v} (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨fun h => hw2nVM (h ▸ hv), hVM_sub_Q hv⟩)))
        (fun t ht => by rcases (by simpa using ht : t = z ∨ t = v) with rfl | rfl; exact hw2z_notE; exact hnot)
      have hz_ne_v : z ≠ v := fun h => hznVM (h ▸ hv)
      rw [card_pair hz_ne_v] at hle; omega
    by_cases hu1W : u1 ∈ W
    · exact k42_no_K3_W W EQQ hWhi_le2 w1 u1 w2 hw1W hu1W hw2W hu1_ne1.symm hw12 hw2_nu1.symm
        (hm1_eq ▸ hMsub hm1M) hw12E (pair_comm w2 u1 ▸ hw2_allVM u1 hu1VM hu1_ne1)
    · have hex_w' : ∃ w' ∈ ({a2, b2} : Block13), w' ∈ W := by
        by_contra hall; push Not at hall
        have hsub : ({u1, a2, b2} : Block13) ⊆ {q₁, q₂} := by
          intro t ht
          rcases (by simpa using ht : t = u1 ∨ t = a2 ∨ t = b2) with ht1 | ht2 | ht3
          · rw [ht1]; rw [hQ_eq] at hu1Q; simpa [hu1W] using hu1Q
          · have ha2nW := hall a2 (mem_insert_self _ _); rw [ht2]; rw [hQ_eq] at ha2Q; simpa [ha2nW] using ha2Q
          · have hb2nW := hall b2 (mem_insert_of_mem (mem_singleton_self _)); rw [ht3]; rw [hQ_eq] at hb2Q; simpa [hb2nW] using hb2Q
        have hc := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hu1_na2, hu1_nb2]), card_pair ha2b2, card_pair hq12] at hc; omega
      obtain ⟨w', hw'2, hw'W⟩ := hex_w'
      have hw'VM : w' ∈ VM := by rcases (by simpa using hw'2 : w' = a2 ∨ w' = b2) with rfl | rfl <;> assumption
      have hw'Q : w' ∈ Q := hVM_sub_Q hw'VM
      have hw'ne1 : w' ≠ w1 := by rcases (by simpa using hw'2 : w' = a2 ∨ w' = b2) with rfl | rfl; exact hw1_na2.symm; exact hw1_nb2.symm
      have hw'neu1 : w' ≠ u1 := by rcases (by simpa using hw'2 : w' = a2 ∨ w' = b2) with rfl | rfl; exact hu1_na2.symm; exact hu1_nb2.symm
      have hw'ne2 : w' ≠ w2 := fun h => hw2nVM (h ▸ hw'VM)
      have hw'nez : w' ≠ z := fun h => hznVM (h ▸ hw'VM)
      have hw2w'_P : ({w2, w'} : Block13) ∈ P := hallP_w2 {w2, w'} (hw2_allVM w' hw'VM hw'ne1) (mem_insert_self _ _) (fun h => by
        have : w' ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using this : w' = w1 ∨ w' = w2) with h' | h'; exact hw'ne1 h'; exact hw'ne2 h')
      obtain ⟨_, _, hF1w'⟩ := hny_free w' hw2w'_P
      have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 w')
      have h2 := hinterW w1 hw1W w' hw'W hw'ne1.symm
      have h3 := hdegP_VM w' hw'VM
      have hnot1 : ({w', w1} : Block13) ∉ EQQ := fun h => hw1_only w' hw'Q hw'ne1 hw'neu1 hw'ne2 (pair_comm w' w1 ▸ h)
      have hnotz : ({w', z} : Block13) ∉ EQQ := fun h => by
        have hpos : 0 < (EQQ.filter fun e => z ∈ e).card := card_pos.mpr ⟨{w', z}, mem_filter.mpr ⟨h, mem_insert_of_mem (mem_singleton_self _)⟩⟩
        omega
      have hle3 := hdeg_of_miss w' hw'Q {w1, z} (insert_subset (mem_erase.mpr ⟨hw'ne1.symm, hw1Q⟩)
        (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw'nez.symm, hzQ⟩)))
        (fun t ht => by rcases (by simpa using ht : t = w1 ∨ t = z) with rfl | rfl; exact hnot1; exact hnotz)
      rw [card_pair hz_nw1.symm] at hle3; omega
  · -- Case B2: d(w2) = 3, |Ext(w2)| = 2, Ext = insert D_uz (Ext(w1) ∪ Ext(w2))!
    have hdw2_3 : (EQQ.filter fun e => w2 ∈ e).card = 3 := by omega
    have hEw2_2 : (Ext.filter fun D => w2 ∈ D).card = 2 := by omega
    have hExt_eq : insert D_uz ((Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D)) = Ext :=
      eq_of_subset_of_card_le (insert_subset (mem_sdiff.mp hDuz_out).1 (union_subset (filter_subset _ _) (filter_subset _ _)))
        (by rw [card_insert_of_notMem (mem_sdiff.mp hDuz_out).2, card_union_of_disjoint hdj_E12, hEw1_3, hEw2_2]; exact hExt_le6)
    -- w2 misses exactly 1 vertex of {u1, a2, b2}!
    by_cases hw2u1 : ({w2, u1} : Block13) ∈ EQQ
    · -- Subcase B2b: {w2, u1} ∈ EQQ ⇒ u1 ∉ W (no K_3 {w1, u1, w2}), and w2 hits one of {a2, b2} and misses the other!
      have hu1nW : u1 ∉ W := fun hW =>
        k42_no_K3_W W EQQ hWhi_le2 w1 u1 w2 hw1W hW hw2W hu1_ne1.symm hw12 hw2_nu1.symm
          (hm1_eq ▸ hMsub hm1M) hw12E (pair_comm w2 u1 ▸ hw2u1)
      have hu1_q : u1 ∈ ({q₁, q₂} : Block13) := by rw [hQ_eq] at hu1Q; simpa [hu1nW] using hu1Q
      have hex_ab : ∃ a' b', ({a', b'} : Block13) = {a2, b2} ∧ a' ≠ b' ∧ ({w2, a'} : Block13) ∈ EQQ ∧ ({w2, b'} : Block13) ∉ EQQ := by
        by_cases ha : ({w2, a2} : Block13) ∈ EQQ
        · by_cases hb : ({w2, b2} : Block13) ∈ EQQ
          · exfalso
            have h4le : 4 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
              have hsub : ({({w1, w2} : Block13), {w2, u1}, {w2, a2}, {w2, b2}} : Finset Block13) ⊆ EQQ.filter fun e => w2 ∈ e :=
                insert_subset (mem_filter.mpr ⟨hw12E, mem_insert_of_mem (mem_singleton_self _)⟩)
                  (insert_subset (mem_filter.mpr ⟨hw2u1, mem_insert_self _ _⟩)
                    (insert_subset (mem_filter.mpr ⟨ha, mem_insert_self _ _⟩)
                      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb, mem_insert_self _ _⟩))))
              have hne_p : ∀ r s : Fin 13, r ≠ w2 → s ≠ w2 → r ≠ s → ({w2, r} : Block13) ≠ {w2, s} := fun r s hr _ hrs h => by
                have : r ∈ ({w2, s} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                rcases (by simpa using this : r = w2 ∨ r = s) with h' | h'; exact hr h'; exact hrs h'
              have hc := card_le_card hsub
              rw [pair_comm w1 w2] at hc
              rw [card_insert_of_notMem (by simp [hne_p w1 u1 hw12 hw2_nu1.symm hu1_ne1.symm,
                    hne_p w1 a2 hw12 hw2_na2.symm hw1_na2, hne_p w1 b2 hw12 hw2_nb2.symm hw1_nb2]),
                  card_insert_of_notMem (by simp [hne_p u1 a2 hw2_nu1.symm hw2_na2.symm hu1_na2, hne_p u1 b2 hw2_nu1.symm hw2_nb2.symm hu1_nb2]),
                  card_pair (hne_p a2 b2 hw2_na2.symm hw2_nb2.symm ha2b2)] at hc; omega
            omega
          · exact ⟨a2, b2, rfl, ha2b2, ha, hb⟩
        · by_cases hb : ({w2, b2} : Block13) ∈ EQQ
          · exact ⟨b2, a2, pair_comm _ _, ha2b2.symm, hb, ha⟩
          · exfalso
            have hle2 := hdeg_of_miss w2 hw2Q {z, a2, b2}
              (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
                (insert_subset (mem_erase.mpr ⟨hw2_na2.symm, ha2Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw2_nb2.symm, hb2Q⟩))))
              (fun t ht => by rcases (by simpa using ht : t = z ∨ t = a2 ∨ t = b2) with rfl | rfl | rfl; exact hw2z_notE; exact ha; exact hb)
            rw [card_insert_of_notMem (by simp [hz_na2, hz_nb2]), card_pair ha2b2] at hle2; omega
      obtain ⟨a', b', hab_eq, hab', hw2a', hw2b'⟩ := hex_ab
      have hb'_in : b' = a2 ∨ b' = b2 := by have h : b' ∈ ({a', b'} : Block13) := mem_insert_of_mem (mem_singleton_self _); rw [hab_eq] at h; simpa using h
      have ha'_in : a' = a2 ∨ a' = b2 := by have h : a' ∈ ({a', b'} : Block13) := mem_insert_self _ _; rw [hab_eq] at h; simpa using h
      have hb'Q : b' ∈ Q := by rcases hb'_in with rfl | rfl <;> assumption
      have hb'ne1 : b' ≠ w1 := by rcases hb'_in with rfl | rfl; exact hw1_na2.symm; exact hw1_nb2.symm
      have hb'ne2 : b' ≠ w2 := by rcases hb'_in with rfl | rfl; exact hw2_na2.symm; exact hw2_nb2.symm
      have hb'neu1 : b' ≠ u1 := by rcases hb'_in with rfl | rfl; exact hu1_na2.symm; exact hu1_nb2.symm
      have hb'nez : b' ≠ z := by rcases hb'_in with rfl | rfl; exact hz_na2.symm; exact hz_nb2.symm
      have ha'ne1 : a' ≠ w1 := by rcases ha'_in with rfl | rfl; exact hw1_na2.symm; exact hw1_nb2.symm
      have ha'neu1 : a' ≠ u1 := by rcases ha'_in with rfl | rfl; exact hu1_na2.symm; exact hu1_nb2.symm
      have ha'ne2 : a' ≠ w2 := by rcases ha'_in with rfl | rfl; exact hw2_na2.symm; exact hw2_nb2.symm
      have ha'nez : a' ≠ z := by rcases ha'_in with rfl | rfl; exact hz_na2.symm; exact hz_nb2.symm
      -- {b', z} ∉ EQQ (else {{w1, u1}, {w2, a'}, {b', z}} is a 3-matching!)
      have hb'z_notE : ({b', z} : Block13) ∉ EQQ := fun hE => by
        have hd1 : Disjoint m1 {w2, a'} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = w2 ∨ _ = a') with h | h
          · exact hw12 h
          · exact ha'ne1 h.symm
          · exact hw2_nu1 h.symm
          · exact ha'neu1 h.symm
        have hd2 : Disjoint m1 {b', z} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = b' ∨ _ = z) with h | h
          · exact hb'ne1 h.symm
          · exact hz_nw1 h.symm
          · exact hb'neu1 h.symm
          · exact hz_nu1 h.symm
        have hd3 : Disjoint ({w2, a'} : Block13) {b', z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w2 ∨ t = a') with rfl | rfl <;>
            rcases (by simpa using h2 : _ = b' ∨ _ = z) with h | h
          · exact hb'ne2 h.symm
          · exact hz_ne_w2 h.symm
          · exact hab' h
          · exact ha'nez h
        exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
          m1 {w2, a'} {b', z} (hMsub hm1M) hw2a' hE hd1 hd2 hd3
      obtain ⟨Db, hDb_out, hb'Db, hzDb⟩ := hcov_out12 b' hb'Q z hzQ hb'nez hb'ne1 hb'ne2 hz_nw1 hz_ne_w2 hb'z_notE
      have hDb_eq : Db = D_uz := by
        have hmem : Db ∈ insert D_uz ((Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D)) := hExt_eq.symm ▸ (mem_sdiff.mp hDb_out).1
        exact (mem_insert.mp hmem).resolve_right (mem_sdiff.mp hDb_out).2
      have hu1b'_notE : ({u1, b'} : Block13) ∉ EQQ := fun hE =>
        hExt_disj_EQQ {u1, b'} hE D_uz (mem_sdiff.mp hDuz_out).1 (insert_subset hu1Duz (singleton_subset_iff.mpr (hDb_eq ▸ hb'Db)))
      have hdu1_le3 : (EQQ.filter fun e => u1 ∈ e).card ≤ 3 := by
        have hle := hdeg_of_miss u1 hu1Q {b', z}
          (insert_subset (mem_erase.mpr ⟨hb'neu1, hb'Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_nu1, hzQ⟩)))
          (fun t ht => by rcases (by simpa using ht : t = b' ∨ t = z) with rfl | rfl; exact hu1b'_notE; exact hu1z_notE)
        rw [card_pair hb'nez] at hle; omega
      have hw2u1_P : ({w2, u1} : Block13) ∈ P := hallP_w2 {w2, u1} hw2u1 (mem_insert_self _ _) (fun h => by
        have : u1 ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using this : u1 = w1 ∨ u1 = w2) with h' | h'; exact hu1_ne1 h'; exact hw2_nu1 h'.symm)
      obtain ⟨_, _, hF1u1⟩ := hny_free u1 hw2u1_P
      have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 u1)
      have h2 := hinter_qw1 u1 hu1_q w1 hw1W (pair_comm w1 u1 ▸ hm1_eq ▸ hMsub hm1M)
      rw [inter_comm] at h2
      have h3 := hdegP_VM u1 hu1VM; omega
    · -- Subcase B2a: {w2, u1} ∉ EQQ ⇒ {w2, a2}, {w2, b2} ∈ EQQ ⇒ d(z) = 0!
      have hw2a2 : ({w2, a2} : Block13) ∈ EQQ := by
        by_contra hnot
        have hle := hdeg_of_miss w2 hw2Q {z, u1, a2}
          (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
            (insert_subset (mem_erase.mpr ⟨hw2_nu1.symm, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw2_na2.symm, ha2Q⟩))))
          (fun t ht => by rcases (by simpa using ht : t = z ∨ t = u1 ∨ t = a2) with rfl | rfl | rfl; exact hw2z_notE; exact hw2u1; exact hnot)
        rw [card_insert_of_notMem (by simp [hz_nu1, hz_na2]), card_pair hu1_na2] at hle; omega
      have hw2b2 : ({w2, b2} : Block13) ∈ EQQ := by
        by_contra hnot
        have hle := hdeg_of_miss w2 hw2Q {z, u1, b2}
          (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
            (insert_subset (mem_erase.mpr ⟨hw2_nu1.symm, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw2_nb2.symm, hb2Q⟩))))
          (fun t ht => by rcases (by simpa using ht : t = z ∨ t = u1 ∨ t = b2) with rfl | rfl | rfl; exact hw2z_notE; exact hw2u1; exact hnot)
        rw [card_insert_of_notMem (by simp [hz_nu1, hz_nb2]), card_pair hu1_nb2] at hle; omega
      -- z cannot hit a2 or b2 (else 3-matching with m1 and {w2, other}!)
      have hza2_notE : ({a2, z} : Block13) ∉ EQQ := fun hE => by
        have hd1 : Disjoint m1 {w2, b2} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = w2 ∨ _ = b2) with h | h
          · exact hw12 h
          · exact hw1_nb2 h
          · exact hw2_nu1 h.symm
          · exact hu1_nb2 h
        have hd2 : Disjoint m1 {a2, z} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = a2 ∨ _ = z) with h | h
          · exact hw1_na2 h
          · exact hz_nw1 h.symm
          · exact hu1_na2 h
          · exact hz_nu1 h.symm
        have hd3 : Disjoint ({w2, b2} : Block13) {a2, z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w2 ∨ t = b2) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = a2 ∨ _ = z) with h | h
          · exact hw2_na2 h
          · exact hz_ne_w2 h.symm
          · exact ha2b2 h.symm
          · exact hz_nb2 h.symm
        exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
          m1 {w2, b2} {a2, z} (hMsub hm1M) hw2b2 hE hd1 hd2 hd3
      have hzb2_notE : ({b2, z} : Block13) ∉ EQQ := fun hE => by
        have hd1 : Disjoint m1 {w2, a2} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = w2 ∨ _ = a2) with h | h
          · exact hw12 h
          · exact hw1_na2 h
          · exact hw2_nu1 h.symm
          · exact hu1_na2 h
        have hd2 : Disjoint m1 {b2, z} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = b2 ∨ _ = z) with h | h
          · exact hw1_nb2 h
          · exact hz_nw1 h.symm
          · exact hu1_nb2 h
          · exact hz_nu1 h.symm
        have hd3 : Disjoint ({w2, a2} : Block13) {b2, z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w2 ∨ t = a2) with rfl | rfl <;>
            rcases (by simpa using h2 : _ = b2 ∨ _ = z) with h | h
          · exact hw2_nb2 h
          · exact hz_ne_w2 h.symm
          · exact ha2b2 h
          · exact hz_na2 h.symm
        exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
          m1 {w2, a2} {b2, z} (hMsub hm1M) hw2a2 hE hd1 hd2 hd3
      -- Now {a2, z} ∉ EQQ is covered by D_uz! So a2 ∈ D_uz, hence {a2, u1} ∉ EQQ!
      -- Wait: also {b2, z} ∉ EQQ is covered by D_uz ⇒ b2 ∈ D_uz ⇒ {a2, b2} ⊆ D_uz, contradicting m2 = {a2, b2} ∈ EQQ!!
      obtain ⟨Da, hDa_out, ha2Da, hzDa⟩ := hcov_out12 a2 ha2Q z hzQ hz_na2.symm hw1_na2.symm hw2_na2.symm hz_nw1 hz_ne_w2 hza2_notE
      obtain ⟨Db, hDb_out, hb2Db, hzDb⟩ := hcov_out12 b2 hb2Q z hzQ hz_nb2.symm hw1_nb2.symm hw2_nb2.symm hz_nw1 hz_ne_w2 hzb2_notE
      have hDa_eq : Da = D_uz := (mem_insert.mp (hExt_eq.symm ▸ (mem_sdiff.mp hDa_out).1)).resolve_right (mem_sdiff.mp hDa_out).2
      have hDb_eq : Db = D_uz := (mem_insert.mp (hExt_eq.symm ▸ (mem_sdiff.mp hDb_out).1)).resolve_right (mem_sdiff.mp hDb_out).2
      exact hExt_disj_EQQ m2 (hMsub hm2M) D_uz (mem_sdiff.mp hDuz_out).1
        (by rw [hm2_eq]; exact insert_subset (hDa_eq ▸ ha2Da) (singleton_subset_iff.mpr (hDb_eq ▸ hb2Db)))

set_option maxHeartbeats 2400000 in
private lemma k42_half2_stepC (ctx : K42H2) : ∃ y, ({ctx.w2, y} : Block13) ∈ ctx.P := by
  rcases ctx with ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  by_contra hno; push Not at hno
  have hP2_0 : (P.filter fun e => w2 ∈ e).card = 0 := by
    rw [card_eq_zero]; ext e; simp only [mem_filter, notMem_empty, iff_false]
    rintro ⟨heP, hw2e⟩
    have heE := (mem_sdiff.mp (hPsub heP)).1
    obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
    have hex : ∃ y, e = {w2, y} := by
      rcases (by simpa [hers] using hw2e : w2 = r ∨ w2 = s) with rfl | rfl
      · exact ⟨s, hers⟩
      · exact ⟨r, hers.trans (pair_comm _ _)⟩
    obtain ⟨y, rfl⟩ := hex; exact hno y heP
  have hdw2_1 : (EQQ.filter fun e => w2 ∈ e).card = 1 := by omega
  have hEw2_4 : (Ext.filter fun D => w2 ∈ D).card = 4 := by omega
  have hFw2_4 : (Forb7 w2).card = 4 := by rw [hForbW_card w2 hw2W, hEw2_4]
  obtain ⟨D_uz, hDuz_out, _, _⟩ := hcov_out12 u1 hu1Q z hzQ hz_nu1.symm hu1_ne1 hw2_nu1.symm hz_nw1 hz_ne_w2 hu1z_notE
  have hEw1_le1 : (Ext.filter fun D => w1 ∈ D).card ≤ 1 := by
    have hsub := insert_subset (mem_sdiff.mp hDuz_out).1 (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext))
    have hc := (card_le_card hsub).trans hExt_le6
    rw [card_insert_of_notMem (mem_sdiff.mp hDuz_out).2, card_union_of_disjoint hdj_E12] at hc; omega
  have hP1_ge2 : 2 ≤ (P.filter fun e => w1 ∈ e).card := by omega
  -- Since every P-edge at w1 goes to {q₁, q₂}, BOTH {w1, q₁} and {w1, q₂} are in P!
  have hbothP : ({w1, q₁} : Block13) ∈ P ∧ ({w1, q₂} : Block13) ∈ P := by
    have hsub : P.filter (fun e => w1 ∈ e) ⊆ {{w1, q₁}, {w1, q₂}} := fun e he => by
      obtain ⟨heP, hw1e⟩ := mem_filter.mp he
      have heE := (mem_sdiff.mp (hPsub heP)).1
      obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
      have hex : ∃ x, e = {w1, x} := by
        rcases (by simpa [hers] using hw1e : w1 = r ∨ w1 = s) with rfl | rfl; exact ⟨s, hers⟩; exact ⟨r, hers.trans (pair_comm _ _)⟩
      obtain ⟨x, rfl⟩ := hex
      rcases (by simpa using hnx_sub_q x heP : x = q₁ ∨ x = q₂) with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_singleton_self _)
    have hne12 : ({w1, q₁} : Block13) ≠ {w1, q₂} := fun h => by
      have : q₁ ∈ ({w1, q₂} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (by simpa using this : q₁ = w1 ∨ q₁ = q₂) with h' | h'; exact hq1W (h' ▸ hw1W); exact hq12 h'
    have heq : P.filter (fun e => w1 ∈ e) = {{w1, q₁}, {w1, q₂}} :=
      eq_of_subset_of_card_le hsub (by rw [card_pair hne12]; omega)
    exact ⟨(mem_filter.mp (heq.symm ▸ mem_insert_self _ _)).1,
      (mem_filter.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1⟩
  -- Neither q₁ nor q₂ is u1 (since {w1, q_i} ∈ P and m1 = {w1, u1} ∉ P)!
  have hu1_nq1 : u1 ≠ q₁ := fun h => (mem_sdiff.mp (hPsub hbothP.1)).2 (by rw [← h, ← hm1_eq]; exact hm1M)
  have hu1_nq2 : u1 ≠ q₂ := fun h => (mem_sdiff.mp (hPsub hbothP.2)).2 (by rw [← h, ← hm1_eq]; exact hm1M)
  -- Every q ∈ {q₁, q₂} has deg_P(q) ≥ 3 and misses w2!
  have hdegP_q_ge3 : ∀ q ∈ ({q₁, q₂} : Block13), 3 ≤ (P.filter fun e => q ∈ e).card ∧ ({w2, q} : Block13) ∉ EQQ := fun q hq => by
    have hqP : ({w1, q} : Block13) ∈ P := by rcases (by simpa using hq : q = q₁ ∨ q = q₂) with rfl | rfl; exact hbothP.1; exact hbothP.2
    obtain ⟨_, _, hFq⟩ := hnx_free q hqP
    have h1 := card_sdiff_add_card_inter (Forb7 w2) (Forb7 q)
    have h2 := hinter_qw2 q hq w2 hw2W; rw [inter_comm] at h2
    have hnotw2 : ({w2, q} : Block13) ∉ EQQ := fun hE => by
      have hqne1 : q ≠ w1 := by rcases (by simpa using hq : q = q₁ ∨ q = q₂) with rfl | rfl; exact fun h => hq1W (h ▸ hw1W); exact fun h => hq2W (h ▸ hw1W)
      have hne : ({w2, q} : Block13) ≠ {w1, w2} := fun h => by
        have : q ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using this : q = w1 ∨ q = w2) with h' | h'; exact hqne1 h'; exact (by rcases (by simpa using hq : q = q₁ ∨ q = q₂) with rfl | rfl; exact fun h => hq1W (h ▸ hw2W); exact fun h => hq2W (h ▸ hw2W) : q ≠ w2) h'
      exact hno q (hallP_w2 {w2, q} hE (mem_insert_self _ _) hne)
    exact ⟨by omega, hnotw2⟩
  -- So q ∈ VM ⇒ d_EQQ(q) = 4 (hits EVERY vertex of Q \ {q, w2})!
  have hqVM_all : ∀ q ∈ ({q₁, q₂} : Block13), q ∈ VM → ∀ t ∈ Q, t ≠ q → t ≠ w2 → ({q, t} : Block13) ∈ EQQ := by
    intro q hq hqVM t htQ htq htw2
    by_contra hnot
    have hqQ : q ∈ Q := hVM_sub_Q hqVM
    have h1 := (hdegP_q_ge3 q hq).1; have h2 := (hdegP_q_ge3 q hq).2
    have h3 := hdegP_VM q hqVM
    have hq_nw2 : q ≠ w2 := fun h => hw2nVM (h ▸ hqVM)
    have hle := hdeg_of_miss q hqQ {w2, t}
      (insert_subset (mem_erase.mpr ⟨hq_nw2.symm, hw2Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨htq, htQ⟩)))
      (fun s hs => by rcases (by simpa using hs : s = w2 ∨ s = t) with hs1 | hs2; rw [hs1, pair_comm]; exact h2; rw [hs2]; exact hnot)
    rw [card_pair htw2.symm] at hle; omega
  by_cases hq1VM : q₁ ∈ VM
  · by_cases hq2VM : q₂ ∈ VM
    · -- Both q₁, q₂ ∈ VM ⇒ {q₁, z}, {q₂, u1} ∈ EQQ ⇒ 3-matching {{w1, w2}, {q₁, z}, {q₂, u1}}!
      have h1 : ({q₁, z} : Block13) ∈ EQQ := hqVM_all q₁ (mem_insert_self _ _) hq1VM z hzQ (fun h => hznVM (h ▸ hq1VM)) hz_ne_w2
      have h2 : ({q₂, u1} : Block13) ∈ EQQ := hqVM_all q₂ (mem_insert_of_mem (mem_singleton_self _)) hq2VM u1 hu1Q hu1_nq2 hw2_nu1.symm
      have hd1 : Disjoint ({w1, w2} : Block13) {q₁, z} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₁ ∨ _ = z) with h | h
        · exact hq1W (h ▸ hw1W)
        · exact hz_nw1 h.symm
        · exact hq1W (h ▸ hw2W)
        · exact hz_ne_w2 h.symm
      have hd2 : Disjoint ({w1, w2} : Block13) {q₂, u1} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₂ ∨ _ = u1) with h | h
        · exact hq2W (h ▸ hw1W)
        · exact hu1_ne1 h.symm
        · exact hq2W (h ▸ hw2W)
        · exact hw2_nu1 h
      have hd3 : Disjoint ({q₁, z} : Block13) {q₂, u1} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = q₁ ∨ t = z) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₂ ∨ _ = u1) with h | h
        · exact hq12 h
        · exact hu1_nq1 h.symm
        · exact hznVM (h ▸ hq2VM)
        · exact hz_nu1 h
      exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
        {w1, w2} {q₁, z} {q₂, u1} hw12E h1 h2 hd1 hd2 hd3
    · -- q₁ ∈ VM, q₂ = z! So m2 = {q₁, wb} and q₂ hits wb (since d(q₂) ≥ 3 and misses w2, u1)!
      have hq2z : q₂ = z := by
        have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
          (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
          (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
        have hmem : q₂ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq2Q, hq2VM⟩
        have hne : q₂ ≠ w2 := fun h => hq2W (h ▸ hw2W)
        exact (by simpa [hne] using hmem)
      have hq1_m2 : q₁ ∈ m2 := by
        change q₁ ∈ M.biUnion id at hq1VM; rw [hVM_eq4] at hq1VM
        rcases (by simpa using hq1VM : q₁ = w1 ∨ q₁ = u1 ∨ q₁ = a2 ∨ q₁ = b2) with h | h | rfl | rfl
        · exact absurd (h ▸ hw1W) hq1W
        · exact absurd h.symm hu1_nq1
        · exact hm2_eq ▸ mem_insert_self _ _
        · exact hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
      have hex_wb : ∃ wb ∈ m2, wb ≠ q₁ := by
        rw [hm2_eq] at hq1_m2 ⊢
        rcases (by simpa using hq1_m2 : q₁ = a2 ∨ q₁ = b2) with rfl | rfl
        · exact ⟨b2, mem_insert_of_mem (mem_singleton_self _), ha2b2.symm⟩
        · exact ⟨a2, mem_insert_self _ _, ha2b2⟩
      obtain ⟨wb, hwb_m2, hwb_nq1⟩ := hex_wb
      have hwbVM : wb ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hwb_m2⟩
      have hwbQ : wb ∈ Q := hVM_sub_Q hwbVM
      have hwb_nw1 : wb ≠ w1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (h ▸ hwb_m2)
      have hwb_nu1 : wb ≠ u1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ hwb_m2)
      have hwb_nw2 : wb ≠ w2 := fun h => hw2nVM (h ▸ hwbVM)
      have hwb_nq2 : wb ≠ q₂ := fun h => hq2VM (h ▸ hwbVM)
      have h1 : ({q₁, u1} : Block13) ∈ EQQ := hqVM_all q₁ (mem_insert_self _ _) hq1VM u1 hu1Q hu1_nq1 hw2_nu1.symm
      have h2 : ({q₂, wb} : Block13) ∈ EQQ := by
        by_contra hnot
        have hle := hdeg_of_miss q₂ hq2Q {w2, u1, wb}
          (insert_subset (mem_erase.mpr ⟨fun h => hq2W (h ▸ hw2W), hw2Q⟩)
            (insert_subset (mem_erase.mpr ⟨hu1_nq2, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwb_nq2, hwbQ⟩))))
          (fun t ht => by
            rcases (by simpa using ht : t = w2 ∨ t = u1 ∨ t = wb) with ht1 | ht2 | ht3
            · rw [ht1, pair_comm]; exact (hdegP_q_ge3 q₂ (mem_insert_of_mem (mem_singleton_self _))).2
            · rw [ht2, pair_comm, hq2z]; exact hu1z_notE
            · rw [ht3]; exact hnot)
        rw [card_insert_of_notMem (by simp [hw2_nu1, hwb_nw2.symm]), card_pair hwb_nu1.symm] at hle
        have := (hdegP_q_ge3 q₂ (mem_insert_of_mem (mem_singleton_self _))).1; have := hdegP_le q₂; omega
      have hd1 : Disjoint ({w1, w2} : Block13) {q₁, u1} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₁ ∨ _ = u1) with h | h
        · exact hq1W (h ▸ hw1W)
        · exact hu1_ne1 h.symm
        · exact hq1W (h ▸ hw2W)
        · exact hw2_nu1 h
      have hd2 : Disjoint ({w1, w2} : Block13) {q₂, wb} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₂ ∨ _ = wb) with h | h
        · exact hq2W (h ▸ hw1W)
        · exact hwb_nw1 h.symm
        · exact hq2W (h ▸ hw2W)
        · exact hwb_nw2 h.symm
      have hd3 : Disjoint ({q₁, u1} : Block13) {q₂, wb} := disjoint_left.mpr fun t ht1 ht2 => by
        rcases (by simpa using ht1 : t = q₁ ∨ t = u1) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₂ ∨ _ = wb) with h | h
        · exact hq12 h
        · exact hwb_nq1 h.symm
        · exact hu1_nq2 h
        · exact hwb_nu1 h.symm
      exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
        {w1, w2} {q₁, u1} {q₂, wb} hw12E h1 h2 hd1 hd2 hd3
  · -- q₁ = z, q₂ ∈ VM (symmetric!)
    have hq1z : q₁ = z := by
      have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
        (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
      have hmem : q₁ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq1Q, hq1VM⟩
      have hne : q₁ ≠ w2 := fun h => hq1W (h ▸ hw2W)
      exact (by simpa [hne] using hmem)
    have hq2VM : q₂ ∈ VM := by
      by_contra hnot
      have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
        (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
      have : q₂ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq2Q, hnot⟩
      rcases (by simpa using this : q₂ = w2 ∨ q₂ = z) with h | h; exact hq2W (h ▸ hw2W); exact hq12 (hq1z.trans h.symm)
    have hq2_m2 : q₂ ∈ m2 := by
      change q₂ ∈ M.biUnion id at hq2VM; rw [hVM_eq4] at hq2VM
      rcases (by simpa using hq2VM : q₂ = w1 ∨ q₂ = u1 ∨ q₂ = a2 ∨ q₂ = b2) with h | h | rfl | rfl
      · exact absurd (h ▸ hw1W) hq2W
      · exact absurd h.symm hu1_nq2
      · exact hm2_eq ▸ mem_insert_self _ _
      · exact hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hex_wb : ∃ wb ∈ m2, wb ≠ q₂ := by
      rw [hm2_eq] at hq2_m2 ⊢
      rcases (by simpa using hq2_m2 : q₂ = a2 ∨ q₂ = b2) with rfl | rfl
      · exact ⟨b2, mem_insert_of_mem (mem_singleton_self _), ha2b2.symm⟩
      · exact ⟨a2, mem_insert_self _ _, ha2b2⟩
    obtain ⟨wb, hwb_m2, hwb_nq2⟩ := hex_wb
    have hwbVM : wb ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hwb_m2⟩
    have hwbQ : wb ∈ Q := hVM_sub_Q hwbVM
    have hwb_nw1 : wb ≠ w1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (h ▸ hwb_m2)
    have hwb_nu1 : wb ≠ u1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (h ▸ hwb_m2)
    have hwb_nw2 : wb ≠ w2 := fun h => hw2nVM (h ▸ hwbVM)
    have hwb_nq1 : wb ≠ q₁ := fun h => hq1VM (h ▸ hwbVM)
    have h1 : ({q₂, u1} : Block13) ∈ EQQ := hqVM_all q₂ (mem_insert_of_mem (mem_singleton_self _)) hq2VM u1 hu1Q hu1_nq2 hw2_nu1.symm
    have h2 : ({q₁, wb} : Block13) ∈ EQQ := by
      by_contra hnot
      have hle := hdeg_of_miss q₁ hq1Q {w2, u1, wb}
        (insert_subset (mem_erase.mpr ⟨fun h => hq1W (h ▸ hw2W), hw2Q⟩)
          (insert_subset (mem_erase.mpr ⟨hu1_nq1, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwb_nq1, hwbQ⟩))))
        (fun t ht => by
          rcases (by simpa using ht : t = w2 ∨ t = u1 ∨ t = wb) with ht1 | ht2 | ht3
          · rw [ht1, pair_comm]; exact (hdegP_q_ge3 q₁ (mem_insert_self _ _)).2
          · rw [ht2, pair_comm, hq1z]; exact hu1z_notE
          · rw [ht3]; exact hnot)
      rw [card_insert_of_notMem (by simp [hw2_nu1, hwb_nw2.symm]), card_pair hwb_nu1.symm] at hle
      have := (hdegP_q_ge3 q₁ (mem_insert_self _ _)).1; have := hdegP_le q₁; omega
    have hd1 : Disjoint ({w1, w2} : Block13) {q₂, u1} := disjoint_left.mpr fun t ht1 ht2 => by
      rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₂ ∨ _ = u1) with h | h
      · exact hq2W (h ▸ hw1W)
      · exact hu1_ne1 h.symm
      · exact hq2W (h ▸ hw2W)
      · exact hw2_nu1 h
    have hd2 : Disjoint ({w1, w2} : Block13) {q₁, wb} := disjoint_left.mpr fun t ht1 ht2 => by
      rcases (by simpa using ht1 : t = w1 ∨ t = w2) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₁ ∨ _ = wb) with h | h
      · exact hq1W (h ▸ hw1W)
      · exact hwb_nw1 h.symm
      · exact hq1W (h ▸ hw2W)
      · exact hwb_nw2 h.symm
    have hd3 : Disjoint ({q₂, u1} : Block13) {q₁, wb} := disjoint_left.mpr fun t ht1 ht2 => by
      rcases (by simpa using ht1 : t = q₂ ∨ t = u1) with rfl | rfl <;> rcases (by simpa using ht2 : _ = q₁ ∨ _ = wb) with h | h
      · exact hq12 h.symm
      · exact hwb_nq2 h.symm
      · exact hu1_nq1 h
      · exact hwb_nu1 h.symm
    exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
      {w1, w2} {q₂, u1} {q₁, wb} hw12E h1 h2 hd1 hd2 hd3

private lemma k42_half2_q_nx_ny_disj (ctx : K42H2) :
    ∀ q ∈ ({ctx.q₁, ctx.q₂} : Block13), q ∈ ctx.M.biUnion id → ({ctx.w1, q} : Block13) ∈ ctx.P → ({ctx.w2, q} : Block13) ∈ ctx.P → False := by
  rcases ctx with ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  intro q hq hqVM h1P h2P
  have hdj1 := (hnx_free q h1P).1; have hdj2 := (hny_free q h2P).1
  have hfq0 : (free q).card = 0 := by
    rw [card_eq_zero]; ext c; simp only [notMem_empty, iff_false]; intro hc
    rcases mem_union.mp (hfun_univ.symm ▸ mem_univ c) with h1 | h2
    · exact disjoint_left.mp hdj1 h1 hc
    · exact disjoint_left.mp hdj2 h2 hc
  have h1 := hfree_card q; have h2 := hdegP_VM q hqVM
  have h3 : (EQQ.filter fun e => q ∈ e).card + (Forb7 q).card ≤ 6 := by
    rcases (by simpa using hq : q = q₁ ∨ q = q₂) with rfl | rfl; exact hdq1; exact hdq2
  dsimp only [free, used] at hfq0; omega

set_option maxHeartbeats 3200000 in
private lemma k42_half2_stepD (ctx : K42H2)
    (hnx_ne : ∃ x ∈ ({ctx.q₁, ctx.q₂} : Block13), ({ctx.w1, x} : Block13) ∈ ctx.P)
    (hny_ne : ∃ y, ({ctx.w2, y} : Block13) ∈ ctx.P) :
    ctx.q₁ ∈ ctx.M.biUnion id ∧ ctx.q₂ ∈ ctx.M.biUnion id := by
  have hq_nx_ny_disj := k42_half2_q_nx_ny_disj ctx
  rcases ctx with ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  by_contra hnot
  have hex_ab : ∃ qa qb : Fin 13, qa ≠ qb ∧ ({qa, qb} : Block13) = {q₁, q₂} ∧ qa = z ∧ qb ∈ VM := by
    by_cases h1 : q₁ ∈ VM
    · have h2 : q₂ ∉ VM := fun h => hnot ⟨h1, h⟩
      have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
        (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
      have hmem : q₂ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq2Q, h2⟩
      have hne : q₂ ≠ w2 := fun h => hq2W (h ▸ hw2W)
      have hq2z : q₂ = z := by simpa [hne] using hmem
      exact ⟨q₂, q₁, hq12.symm, pair_comm _ _, hq2z, h1⟩
    · have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
        (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
      have hmem : q₁ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq1Q, h1⟩
      have hne : q₁ ≠ w2 := fun h => hq1W (h ▸ hw2W)
      have hq1z : q₁ = z := by simpa [hne] using hmem
      have h2 : q₂ ∈ VM := by
        by_contra h2n
        have hmem2 : q₂ ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hq2Q, h2n⟩
        have hne2 : q₂ ≠ w2 := fun h => hq2W (h ▸ hw2W)
        have hq2z : q₂ = z := by simpa [hne2] using hmem2
        exact hq12 (hq1z.trans hq2z.symm)
      exact ⟨q₁, q₂, hq12, rfl, hq1z, h2⟩
  obtain ⟨qa, qb, hqab, hqeq, hqaz, hqbVM⟩ := hex_ab
  have hqa_q : qa ∈ ({q₁, q₂} : Block13) := hqeq ▸ mem_insert_self _ _
  have hqb_q : qb ∈ ({q₁, q₂} : Block13) := hqeq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hqanVM : qa ∉ VM := hqaz ▸ hznVM
  have hqaW : qa ∉ W := by rcases (by simpa using hqa_q : qa = q₁ ∨ qa = q₂) with rfl | rfl <;> assumption
  have hqbW : qb ∉ W := by rcases (by simpa using hqb_q : qb = q₁ ∨ qb = q₂) with rfl | rfl <;> assumption
  -- Extract mb ∈ M containing qb and the other matching edge mW ⊆ W!
  obtain ⟨mb, hmbM, hqb_mb⟩ := mem_biUnion.mp hqbVM
  have hqa_only_mb : ∀ t ∈ Q, ({qa, t} : Block13) ∈ EQQ → t ∈ mb := by
    intro t htQ hE
    by_contra htnmb
    have htVM : t ∈ VM := by
      obtain ⟨s, hs, hsne, hsVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
        {qa, t} hE qa (mem_insert_self _ _) hqanVM
      rcases (by simpa using hs : s = qa ∨ s = t) with rfl | rfl; exact absurd rfl hsne; exact hsVM
    obtain ⟨mt, hmtM, ht_mt⟩ := mem_biUnion.mp htVM
    have hmt_ne : mt ≠ mb := fun h => htnmb (h ▸ ht_mt)
    have hmtW : mt ⊆ W := fun s hsm => by
      have hsQ := hEQQsub mt (hMsub hmtM) hsm
      have hsVM : s ∈ VM := mem_biUnion.mpr ⟨mt, hmtM, hsm⟩
      have hsqa : s ≠ qa := fun h => hqanVM (h ▸ hsVM)
      have hsqb : s ≠ qb := fun h => disjoint_left.mp (hMmatch mb hmbM mt hmtM hmt_ne.symm) hqb_mb (h ▸ hsm)
      rw [hQ_eq] at hsQ
      have : s ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hqeq] at h; rcases (by simpa using h : s = qa ∨ s = qb) with rfl | rfl; exact hsqa rfl; exact hsqb rfl
      have ⟨hn1, hn2⟩ : s ≠ q₁ ∧ s ≠ q₂ := by simpa using this
      simpa [hn1, hn2] using hsQ
    obtain ⟨r, s, hrs, hmtrs⟩ := card_eq_two.mp (hEQQ2 mt (hMsub hmtM))
    have hex_y : ∃ y, t ≠ y ∧ mt = {t, y} := by
      rcases (by simpa [hmtrs] using ht_mt : t = r ∨ t = s) with rfl | rfl; exact ⟨s, hrs, hmtrs⟩; exact ⟨r, hrs.symm, hmtrs.trans (pair_comm _ _)⟩
    obtain ⟨y, hty, hmt_eq⟩ := hex_y
    have hmt_nB1 : mt ∉ B1 := fun h1 =>
      k42_no_qout_WB1 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hQ6 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3
        hExt_lin hExt_disj_EQQ hcovQ Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight
        M hMsub hMmatch hB7_hits_q hM_max qa hqa_q hqanVM t y hty hE (hmt_eq ▸ hmtM) (hmt_eq ▸ hmtW)
        (hmt_eq ▸ (mem_filter.mp h1).2)
    have hmt_nB7 : mt ∉ B7 := fun h7 => by
      have hpos : 0 < (M ∩ B7).card := card_pos.mpr ⟨mt, mem_inter.mpr ⟨hmtM, h7⟩⟩
      dsimp only [B7] at hpos; omega
    have henM : ({qa, t} : Block13) ∉ M := fun h => hqanVM (mem_biUnion.mpr ⟨{qa, t}, h, mem_insert_self _ _⟩)
    have hdj_er : ∀ m' ∈ M.erase mt, Disjoint ({qa, t} : Block13) m' := fun m' hm' => disjoint_left.mpr fun s hs1 hsm' => by
      rcases (by simpa using hs1 : s = qa ∨ s = t) with rfl | rfl
      · exact hqanVM (mem_biUnion.mpr ⟨m', mem_of_mem_erase hm', hsm'⟩)
      · exact disjoint_left.mp (hMmatch mt hmtM m' (mem_of_mem_erase hm') (mem_erase.mp hm').1.symm) ht_mt hsm'
    have hsw := k42_swap_M q₁ q₂ EQQ M Forb7 hMsub hMmatch hM_max mt hmtM {qa, t} hE henM hdj_er
    have hVMq1 : (VM ∩ {q₁, q₂}).card = 1 := by
      have heq : VM ∩ {q₁, q₂} = {qb} := by
        ext s; simp only [mem_inter, mem_singleton, ← hqeq, mem_insert]
        exact ⟨by rintro ⟨hsV, rfl | rfl⟩; exact absurd hsV hqanVM; rfl, by rintro rfl; exact ⟨hqbVM, Or.inr rfl⟩⟩
      rw [heq, card_singleton]
    have hM'q2 : (((insert ({qa, t} : Block13) (M.erase mt)).biUnion id) ∩ {q₁, q₂}).card = 2 := by
      have hsub : ({qa, qb} : Block13) ⊆ ((insert ({qa, t} : Block13) (M.erase mt)).biUnion id) ∩ {q₁, q₂} :=
        insert_subset (mem_inter.mpr ⟨mem_biUnion.mpr ⟨{qa, t}, mem_insert_self _ _, mem_insert_self _ _⟩, hqa_q⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_biUnion.mpr ⟨mb, mem_insert_of_mem (mem_erase.mpr ⟨hmt_ne.symm, hmbM⟩), hqb_mb⟩, hqb_q⟩))
      have hle : (((insert ({qa, t} : Block13) (M.erase mt)).biUnion id) ∩ {q₁, q₂}).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (by rw [card_pair hq12])
      have hge := card_le_card hsub; rw [card_pair hqab] at hge; omega
    dsimp only [VM, B7, B1] at hsw hmt_nB7 hmt_nB1 hVMq1
    rw [if_neg hmt_nB7, if_neg hmt_nB1, hVMq1, hM'q2] at hsw; omega
  by_cases hmb1 : mb = m1
  · -- Subcase D1: m1 = {qb, w1}, m2 = {a2, b2} ⊆ W!
    have hu1_eq_qb : u1 = qb := by
      have : qb ∈ ({w1, u1} : Block13) := hm1_eq ▸ hmb1 ▸ hqb_mb
      rcases (by simpa using this : qb = w1 ∨ qb = u1) with h | h; exact absurd (h ▸ hw1W) hqbW; exact h.symm
    have ha2W : a2 ∈ W := by
      rw [hQ_eq] at ha2Q
      have hnot : a2 ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hqeq] at h; rcases (by simpa using h : a2 = qa ∨ a2 = qb) with rfl | rfl
        · exact hqanVM ha2VM
        · exact hu1_na2 hu1_eq_qb
      have ⟨hn1, hn2⟩ : a2 ≠ q₁ ∧ a2 ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using ha2Q
    have hb2W : b2 ∈ W := by
      rw [hQ_eq] at hb2Q
      have hnot : b2 ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hqeq] at h; rcases (by simpa using h : b2 = qa ∨ b2 = qb) with rfl | rfl
        · exact hqanVM hb2VM
        · exact hu1_nb2 hu1_eq_qb
      have ⟨hn1, hn2⟩ : b2 ≠ q₁ ∧ b2 ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using hb2Q
    -- nx = {qa} (since qb = u1 ∉ nx), so d(w1) = 3, |Ext(w1)| = 2!
    have hP1_eq1 : (P.filter fun e => w1 ∈ e).card = 1 := by
      have hsub : P.filter (fun e => w1 ∈ e) ⊆ {{w1, qa}} := fun e he => by
        obtain ⟨heP, hw1e⟩ := mem_filter.mp he
        have heE := (mem_sdiff.mp (hPsub heP)).1
        obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ x, e = {w1, x} := by
          rcases (by simpa [hers] using hw1e : w1 = r ∨ w1 = s) with rfl | rfl; exact ⟨s, hers⟩; exact ⟨r, hers.trans (pair_comm _ _)⟩
        obtain ⟨x, rfl⟩ := hex
        have hxq := hnx_sub_q x heP; rw [← hqeq] at hxq
        rcases (by simpa using hxq : x = qa ∨ x = qb) with rfl | rfl
        · exact mem_singleton_self _
        · exact absurd (by rw [← hu1_eq_qb, ← hm1_eq]; exact hm1M) (mem_sdiff.mp (hPsub heP)).2
      obtain ⟨x, _, hxP⟩ := hnx_ne
      have hpos : 1 ≤ (P.filter fun e => w1 ∈ e).card := card_pos.mpr ⟨{w1, x}, mem_filter.mpr ⟨hxP, mem_insert_self _ _⟩⟩
      have hle := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hEw1_2 : (Ext.filter fun D => w1 ∈ D).card = 2 := by omega
    -- ny: qb ∉ ny (3-matching {{w1, qa}, {w2, qb}, m2}!), qa ∉ ny, not both a2, b2 ∈ ny (K_3!), so |ny| = 1 ⇒ |Ext(w2)| = 3!
    have hw1qa_E : ({w1, qa} : Block13) ∈ EQQ := by
      obtain ⟨x, hxq, hxP⟩ := hnx_ne; rw [← hqeq] at hxq
      rcases (by simpa using hxq : x = qa ∨ x = qb) with rfl | rfl
      · exact (mem_sdiff.mp (hPsub hxP)).1
      · exact absurd (by rw [← hu1_eq_qb, ← hm1_eq]; exact hm1M) (mem_sdiff.mp (hPsub hxP)).2
    have hw2qb_notE : ({w2, qb} : Block13) ∉ EQQ := fun hE => by
      have hd1 : Disjoint ({w1, qa} : Block13) {w2, qb} := disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = w1 ∨ t = qa) with rfl | rfl <;> rcases (by simpa using h2 : _ = w2 ∨ _ = qb) with h | h
        · exact hw12 h
        · exact hqbW (h ▸ hw1W)
        · exact hqaW (h ▸ hw2W)
        · exact hqab h
      have hd2 : Disjoint ({w1, qa} : Block13) m2 := disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = w1 ∨ t = qa) with rfl | rfl
        · exact disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) h2
        · exact hqanVM (mem_biUnion.mpr ⟨m2, hm2M, h2⟩)
      have hd3 : Disjoint ({w2, qb} : Block13) m2 := disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = w2 ∨ t = qb) with rfl | rfl
        · exact hw2nVM (mem_biUnion.mpr ⟨m2, hm2M, h2⟩)
        · exact disjoint_left.mp hdj12_m (hm1_eq ▸ hu1_eq_qb ▸ mem_insert_of_mem (mem_singleton_self _)) h2
      exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
        {w1, qa} {w2, qb} m2 hw1qa_E hE (hMsub hm2M) hd1 hd2 hd3
    have hnot_both_ab : ¬ (({w2, a2} : Block13) ∈ EQQ ∧ ({w2, b2} : Block13) ∈ EQQ) := fun ⟨h1, h2⟩ =>
      k42_no_K3_W W EQQ hWhi_le2 w2 a2 b2 hw2W ha2W hb2W hw2_na2 hw2_nb2 ha2b2 h1 h2 (hm2_eq ▸ hMsub hm2M)
    have hdw2_le2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
      by_cases ha : ({w2, a2} : Block13) ∈ EQQ
      · have hb : ({w2, b2} : Block13) ∉ EQQ := fun h => hnot_both_ab ⟨ha, h⟩
        have hle := hdeg_of_miss w2 hw2Q {z, qb, b2}
          (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
            (insert_subset (mem_erase.mpr ⟨hu1_eq_qb ▸ hw2_nu1.symm, hu1_eq_qb ▸ hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw2_nb2.symm, hb2Q⟩))))
          (fun t ht => by rcases (by simpa using ht : t = z ∨ t = qb ∨ t = b2) with rfl | rfl | rfl; exact hw2z_notE; exact hw2qb_notE; exact hb)
        rw [card_insert_of_notMem (by simp [hu1_eq_qb ▸ hz_nu1, hz_nb2]), card_pair (hu1_eq_qb ▸ hu1_nb2)] at hle; omega
      · have hle := hdeg_of_miss w2 hw2Q {z, qb, a2}
          (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
            (insert_subset (mem_erase.mpr ⟨hu1_eq_qb ▸ hw2_nu1.symm, hu1_eq_qb ▸ hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hw2_na2.symm, ha2Q⟩))))
          (fun t ht => by rcases (by simpa using ht : t = z ∨ t = qb ∨ t = a2) with rfl | rfl | rfl; exact hw2z_notE; exact hw2qb_notE; exact ha)
        rw [card_insert_of_notMem (by simp [hu1_eq_qb ▸ hz_nu1, hz_na2]), card_pair (hu1_eq_qb ▸ hu1_na2)] at hle; omega
    have hEw2_ge3 : 3 ≤ (Ext.filter fun D => w2 ∈ D).card := by omega
    -- {a2, qa} and {b2, qa} are both non-edges, covered by the ≤ 1 block outside Ext(w1) ∪ Ext(w2)!
    have ha2qa_notE : ({a2, qa} : Block13) ∉ EQQ := fun hE =>
      disjoint_left.mp hdj12_m (hmb1 ▸ hqa_only_mb a2 ha2Q (pair_comm a2 qa ▸ hE)) (hm2_eq ▸ mem_insert_self _ _)
    have hb2qa_notE : ({b2, qa} : Block13) ∉ EQQ := fun hE =>
      disjoint_left.mp hdj12_m (hmb1 ▸ hqa_only_mb b2 hb2Q (pair_comm b2 qa ▸ hE)) (hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _))
    obtain ⟨Da, hDa_out, ha2Da, hqaDa⟩ := hcov_out12 a2 ha2Q qa (hqaz ▸ hzQ) (hqaz ▸ hz_na2.symm) hw1_na2.symm hw2_na2.symm (hqaz ▸ hz_nw1) (hqaz ▸ hz_ne_w2) ha2qa_notE
    obtain ⟨Db, hDb_out, hb2Db, hqaDb⟩ := hcov_out12 b2 hb2Q qa (hqaz ▸ hzQ) (hqaz ▸ hz_nb2.symm) hw1_nb2.symm hw2_nb2.symm (hqaz ▸ hz_nw1) (hqaz ▸ hz_ne_w2) hb2qa_notE
    have hDa_eq_Db : Da = Db := by
      by_contra hne
      have hsub := insert_subset (mem_sdiff.mp hDa_out).1 (insert_subset (mem_sdiff.mp hDb_out).1
        (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext)))
      have hc := (card_le_card hsub).trans hExt_le6
      rw [card_insert_of_notMem (by simp [hne, (mem_sdiff.mp hDa_out).2]),
          card_insert_of_notMem (mem_sdiff.mp hDb_out).2, card_union_of_disjoint hdj_E12] at hc; omega
    exact hExt_disj_EQQ m2 (hMsub hm2M) Da (mem_sdiff.mp hDa_out).1
      (by rw [hm2_eq]; exact insert_subset ha2Da (singleton_subset_iff.mpr (hDa_eq_Db ▸ hb2Db)))
  · -- Subcase D2: mb = m2 = {qb, x0}, m1 = {w1, u1} ⊆ W!
    have hmb2 : mb = m2 := (by simpa [hMeq, hmb1] using hmbM)
    have hu1W : u1 ∈ W := by
      rw [hQ_eq] at hu1Q
      have hnot : u1 ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hqeq] at h; rcases (by simpa using h : u1 = qa ∨ u1 = qb) with rfl | rfl
        · exact hqanVM hu1VM
        · exact disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hmb2 ▸ hqb_mb)
      have ⟨hn1, hn2⟩ : u1 ≠ q₁ ∧ u1 ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using hu1Q
    have hex_x0 : ∃ x0, x0 ≠ qb ∧ m2 = {qb, x0} := by
      rw [hmb2, hm2_eq] at hqb_mb
      rcases (by simpa using hqb_mb : qb = a2 ∨ qb = b2) with rfl | rfl
      · exact ⟨b2, ha2b2.symm, hm2_eq⟩
      · exact ⟨a2, ha2b2, hm2_eq.trans (pair_comm _ _)⟩
    obtain ⟨x0, hx0_nqb, hm2_eq'⟩ := hex_x0
    have hx0VM : x0 ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2_eq' ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hx0Q : x0 ∈ Q := hVM_sub_Q hx0VM
    have hx0W : x0 ∈ W := by
      rw [hQ_eq] at hx0Q
      have hnot : x0 ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hqeq] at h; rcases (by simpa using h : x0 = qa ∨ x0 = qb) with rfl | rfl; exact hqanVM hx0VM; exact hx0_nqb rfl
      have ⟨hn1, hn2⟩ : x0 ≠ q₁ ∧ x0 ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using hx0Q
    have hx0_nw1 : x0 ≠ w1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (hm2_eq' ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hx0_nu1 : x0 ≠ u1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hm2_eq' ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hx0_nw2 : x0 ≠ w2 := fun h => hw2nVM (h ▸ hx0VM)
    have hx0_nqa : x0 ≠ qa := fun h => hqanVM (h ▸ hx0VM)
    have hqb_nw1 : qb ≠ w1 := fun h => hqbW (h ▸ hw1W)
    have hqb_nu1 : qb ≠ u1 := fun h => hqbW (h ▸ hu1W)
    have hqb_nw2 : qb ≠ w2 := fun h => hqbW (h ▸ hw2W)
    -- qa does not hit w1 or u1 (since w1, u1 ∉ m2 = mb)!
    have hw1qa_notE : ({w1, qa} : Block13) ∉ EQQ := fun hE =>
      disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (hmb2 ▸ hqa_only_mb w1 hw1Q (pair_comm w1 qa ▸ hE))
    have hu1qa_notE : ({u1, qa} : Block13) ∉ EQQ := fun hE =>
      disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hmb2 ▸ hqa_only_mb u1 hu1Q (pair_comm u1 qa ▸ hE))
    -- So nx = {qb} ⇒ {w1, qb} ∈ P, d(w1) = 3, |Ext(w1)| = 2, |Forb7 w1| = 2!
    have hw1qb_P : ({w1, qb} : Block13) ∈ P := by
      obtain ⟨x, hxq, hxP⟩ := hnx_ne; rw [← hqeq] at hxq
      rcases (by simpa using hxq : x = qa ∨ x = qb) with rfl | rfl
      · exact absurd (mem_sdiff.mp (hPsub hxP)).1 hw1qa_notE
      · exact hxP
    have hP1_eq1 : (P.filter fun e => w1 ∈ e).card = 1 := by
      have hsub : P.filter (fun e => w1 ∈ e) ⊆ {{w1, qb}} := fun e he => by
        obtain ⟨heP, hw1e⟩ := mem_filter.mp he
        have heE := (mem_sdiff.mp (hPsub heP)).1
        obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ x, e = {w1, x} := by
          rcases (by simpa [hers] using hw1e : w1 = r ∨ w1 = s) with rfl | rfl; exact ⟨s, hers⟩; exact ⟨r, hers.trans (pair_comm _ _)⟩
        obtain ⟨x, rfl⟩ := hex
        have hxq := hnx_sub_q x heP; rw [← hqeq] at hxq
        rcases (by simpa using hxq : x = qa ∨ x = qb) with rfl | rfl
        · exact absurd heE hw1qa_notE
        · exact mem_singleton_self _
      have hpos : 1 ≤ (P.filter fun e => w1 ∈ e).card := card_pos.mpr ⟨{w1, qb}, mem_filter.mpr ⟨hw1qb_P, mem_insert_self _ _⟩⟩
      have hle := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hEw1_2 : (Ext.filter fun D => w1 ∈ D).card = 2 := by omega
    have hFw1_2 : (Forb7 w1).card = 2 := by rw [hForbW_card w1 hw1W, hEw1_2]
    -- ny = {x0}: u1 ∉ ny (K_3 {w1, u1, w2}), qb ∉ ny (nx ∩ ny = ∅), qa ∉ ny ({w2, z} ∉ EQQ)!
    have hw2u1_notE : ({w2, u1} : Block13) ∉ EQQ := fun hE =>
      k42_no_K3_W W EQQ hWhi_le2 w1 u1 w2 hw1W hu1W hw2W hu1_ne1.symm hw12 hw2_nu1.symm
        (hm1_eq ▸ hMsub hm1M) hw12E (pair_comm w2 u1 ▸ hE)
    have hw2qb_notE : ({w2, qb} : Block13) ∉ EQQ := fun hE =>
      hq_nx_ny_disj qb hqb_q hqbVM hw1qb_P (hallP_w2 {w2, qb} hE (mem_insert_self _ _) (fun h => by
        have : qb ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases (by simpa using this : qb = w1 ∨ qb = w2) with h' | h'; exact hqb_nw1 h'; exact hqb_nw2 h'))
    have hw2x0_P : ({w2, x0} : Block13) ∈ P := by
      obtain ⟨y, hyP⟩ := hny_ne
      have hyE := (mem_sdiff.mp (hPsub hyP)).1
      have hyQ := hEQQsub _ hyE (mem_insert_of_mem (mem_singleton_self _))
      have hy_nw2 : y ≠ w2 := fun h => by have := hEQQ2 _ hyE; rw [h, pair_eq_singleton, card_singleton] at this; omega
      have hy_nw1 : y ≠ w1 := fun h => hw12nP (by rw [← h, pair_comm]; exact hyP)
      have hy_nu1 : y ≠ u1 := fun h => hw2u1_notE (h ▸ hyE)
      have hy_nqb : y ≠ qb := fun h => hw2qb_notE (h ▸ hyE)
      have hy_nqa : y ≠ qa := fun h => hw2z_notE (hqaz ▸ h ▸ hyE)
      have hy_eq : y = x0 := by
        have hQ' : Q = {w1, u1, qb, x0, w2, qa} := by
          ext t; simp only [hQ_eq6, mem_insert, mem_singleton, hqaz]
          have h2eq : t = a2 ∨ t = b2 ↔ t = qb ∨ t = x0 := by
            have := congrArg (fun S : Block13 => t ∈ S) (hm2_eq.symm.trans hm2_eq'); simpa using this
          exact or_congr_right (or_congr_right (by rw [← or_assoc, h2eq, or_assoc]))
        rw [hQ'] at hyQ; simp only [mem_insert, mem_singleton] at hyQ
        rcases hyQ with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
      exact hy_eq ▸ hyP
    have hdw2_le2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
      have hle := hdeg_of_miss w2 hw2Q {z, u1, qb}
        (insert_subset (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)
          (insert_subset (mem_erase.mpr ⟨hw2_nu1.symm, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hqb_nw2, hVM_sub_Q hqbVM⟩))))
        (fun t ht => by rcases (by simpa using ht : t = z ∨ t = u1 ∨ t = qb) with rfl | rfl | rfl; exact hw2z_notE; exact hw2u1_notE; exact hw2qb_notE)
      rw [card_insert_of_notMem (by simp [hz_nu1, hqaz ▸ hqab]), card_pair hqb_nu1.symm] at hle; omega
    have hdw2_ge2 : 2 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
      have hpos : 1 ≤ (P.filter fun e => w2 ∈ e).card := card_pos.mpr ⟨{w2, x0}, mem_filter.mpr ⟨hw2x0_P, mem_insert_self _ _⟩⟩
      omega
    have hEw2_3 : (Ext.filter fun D => w2 ∈ D).card = 3 := by omega
    -- {u1, x0} ∉ EQQ (else C_4 {w1, u1, x0, w2} in W!), and {u1, qa} ∉ EQQ ⇒ both covered by unique 6th block ⇒ {qa, x0} ∉ EQQ!
    have hu1x0_notE : ({u1, x0} : Block13) ∉ EQQ := fun hE =>
      k42_no_C4_W W EQQ hWhi_le2 w1 u1 x0 w2 hw1W hu1W hx0W hw2W hu1_ne1.symm hx0_nw1.symm hw12
        hx0_nu1.symm hw2_nu1.symm hx0_nw2 (hm1_eq ▸ hMsub hm1M) hE (pair_comm w2 x0 ▸ (mem_sdiff.mp (hPsub hw2x0_P)).1) hw12E
    obtain ⟨D6, hD6_out, hu1D6, hqaD6⟩ := hcov_out12 u1 hu1Q qa (hqaz ▸ hzQ) (hqaz ▸ hz_nu1.symm) hu1_ne1 hw2_nu1.symm (hqaz ▸ hz_nw1) (hqaz ▸ hz_ne_w2) hu1qa_notE
    obtain ⟨Dx, hDx_out, hu1Dx, hx0Dx⟩ := hcov_out12 u1 hu1Q x0 hx0Q hx0_nu1.symm hu1_ne1 hw2_nu1.symm hx0_nw1 hx0_nw2 hu1x0_notE
    have hDx_eq : Dx = D6 := by
      by_contra hne
      have hne' : D6 ≠ Dx := Ne.symm hne
      have hsub := insert_subset (mem_sdiff.mp hD6_out).1 (insert_subset (mem_sdiff.mp hDx_out).1
        (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext)))
      have hc := (card_le_card hsub).trans hExt_le6
      rw [card_insert_of_notMem (by simp [hne', (mem_sdiff.mp hD6_out).2]),
          card_insert_of_notMem (mem_sdiff.mp hDx_out).2, card_union_of_disjoint hdj_E12] at hc; omega
    have hqax0_notE : ({x0, qa} : Block13) ∉ EQQ := fun hE =>
      hExt_disj_EQQ {x0, qa} hE D6 (mem_sdiff.mp hD6_out).1 (insert_subset (hDx_eq ▸ hx0Dx) (singleton_subset_iff.mpr hqaD6))
    -- Also {x0, w1} ∉ EQQ (since x0 ∈ W, nx = {qb}, x0 ≠ u1, w2)!
    have hx0w1_notE : ({x0, w1} : Block13) ∉ EQQ := fun hE => by
      have hP := hallP_w1 {w1, x0} (pair_comm x0 w1 ▸ hE) (mem_insert_self _ _)
        (fun h => by have : x0 ∈ ({w1, u1} : Block13) := hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : x0 = w1 ∨ x0 = u1) with h' | h'; exact hx0_nw1 h'; exact hx0_nu1 h')
        (fun h => by have : x0 ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : x0 = w1 ∨ x0 = w2) with h' | h'; exact hx0_nw1 h'; exact hx0_nw2 h')
      have := hnx_sub_q x0 hP
      rcases (by simpa using this : x0 = q₁ ∨ x0 = q₂) with rfl | rfl <;> contradiction
    -- So x0 misses w1, u1, qa ⇒ d_EQQ(x0) ≤ 2 ⇒ deg_P(x0) ≤ 1!
    have hdx0_le2 : (EQQ.filter fun e => x0 ∈ e).card ≤ 2 := by
      have hle := hdeg_of_miss x0 hx0Q {w1, u1, qa}
        (insert_subset (mem_erase.mpr ⟨hx0_nw1.symm, hw1Q⟩)
          (insert_subset (mem_erase.mpr ⟨hx0_nu1.symm, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx0_nqa.symm, hqaz ▸ hzQ⟩))))
        (fun t ht => by rcases (by simpa using ht : t = w1 ∨ t = u1 ∨ t = qa) with ht1 | ht2 | ht3; rw [ht1]; exact hx0w1_notE; rw [ht2, pair_comm]; exact hu1x0_notE; rw [ht3]; exact hqax0_notE)
      rw [card_insert_of_notMem (by simp [hu1_ne1.symm, hqaz ▸ hz_nw1.symm]), card_pair (hqaz ▸ hz_nu1.symm)] at hle; omega
    obtain ⟨_, _, hF1x0⟩ := hny_free x0 hw2x0_P
    have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 x0)
    have h2 := hinterW w1 hw1W x0 hx0W hx0_nw1.symm
    have h3 := hdegP_VM x0 hx0VM; omega

set_option maxHeartbeats 4800000 in
private lemma k42_half2_stepE (ctx : K42H2)
    (hnx_ne : ∃ x ∈ ({ctx.q₁, ctx.q₂} : Block13), ({ctx.w1, x} : Block13) ∈ ctx.P)
    (hny_ne : ∃ y, ({ctx.w2, y} : Block13) ∈ ctx.P)
    (hq12_VM : ctx.q₁ ∈ ctx.M.biUnion id ∧ ctx.q₂ ∈ ctx.M.biUnion id) : False := by
  have hq_nx_ny_disj := k42_half2_q_nx_ny_disj ctx
  rcases ctx with ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  obtain ⟨hq1VM, hq2VM⟩ := hq12_VM
  have hzW : z ∈ W := by
    rw [hQ_eq] at hzQ
    have h1 : z ≠ q₁ := fun h => hznVM (h ▸ hq1VM)
    have h2 : z ≠ q₂ := fun h => hznVM (h ▸ hq2VM)
    simpa [h1, h2] using hzQ
  obtain ⟨x, hxq, hw1xP⟩ := hnx_ne
  have hex_y : ∃ y, x ≠ y ∧ ({x, y} : Block13) = {q₁, q₂} := by
    rcases (by simpa using hxq : x = q₁ ∨ x = q₂) with rfl | rfl
    · exact ⟨q₂, hq12, rfl⟩
    · exact ⟨q₁, hq12.symm, pair_comm _ _⟩
  obtain ⟨y, hxy, hxy_eq⟩ := hex_y
  have hyq : y ∈ ({q₁, q₂} : Block13) := hxy_eq ▸ mem_insert_of_mem (mem_singleton_self _)
  have hxVM : x ∈ VM := by rcases (by simpa using hxq : x = q₁ ∨ x = q₂) with rfl | rfl <;> assumption
  have hyVM : y ∈ VM := by rcases (by simpa using hyq : y = q₁ ∨ y = q₂) with rfl | rfl <;> assumption
  have hxQ : x ∈ Q := hVM_sub_Q hxVM
  have hyQ : y ∈ Q := hVM_sub_Q hyVM
  have hxW : x ∉ W := by rcases (by simpa using hxq : x = q₁ ∨ x = q₂) with rfl | rfl <;> assumption
  have hyW : y ∉ W := by rcases (by simpa using hyq : y = q₁ ∨ y = q₂) with rfl | rfl <;> assumption
  have hx_nw1 : x ≠ w1 := fun h => hxW (h ▸ hw1W)
  have hy_nw1 : y ≠ w1 := fun h => hyW (h ▸ hw1W)
  have hx_nw2 : x ≠ w2 := fun h => hxW (h ▸ hw2W)
  have hy_nw2 : y ≠ w2 := fun h => hyW (h ▸ hw2W)
  have hx_nz : x ≠ z := fun h => hxW (h ▸ hzW)
  have hy_nz : y ≠ z := fun h => hyW (h ▸ hzW)
  have hdx_bound : (EQQ.filter fun e => x ∈ e).card + (Forb7 x).card ≤ 6 := by
    rcases (by simpa using hxq : x = q₁ ∨ x = q₂) with rfl | rfl; exact hdq1; exact hdq2
  have hFx_card : (Forb7 x).card = 1 + (Ext.filter fun D => x ∈ D).card := by
    rcases (by simpa using hxq : x = q₁ ∨ x = q₂) with rfl | rfl; exact hForbq1_card; exact hForbq2_card
  have hw2x_notE : ({w2, x} : Block13) ∉ EQQ := fun hE =>
    hq_nx_ny_disj x hxq hxVM hw1xP (hallP_w2 {w2, x} hE (mem_insert_self _ _) (fun h => by
      have : x ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
      rcases (by simpa using this : x = w1 ∨ x = w2) with h' | h'; exact hx_nw1 h'; exact hx_nw2 h'))
  have hx_nu1 : x ≠ u1 := fun h => (mem_sdiff.mp (hPsub hw1xP)).2 (by rw [h, ← hm1_eq]; exact hm1M)
  by_cases hm2_xy : m2 = {x, y}
  · -- Subcase E1: M = {{w1, u1}, {x, y}} with u1 ∈ W!
    have hu1W : u1 ∈ W := by
      rw [hQ_eq] at hu1Q
      have hnot : u1 ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hxy_eq] at h; rcases (by simpa using h : u1 = x ∨ u1 = y) with rfl | rfl
        · exact hx_nu1 rfl
        · exact disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hm2_xy ▸ mem_insert_of_mem (mem_singleton_self _))
      have ⟨hn1, hn2⟩ : u1 ≠ q₁ ∧ u1 ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using hu1Q
    have hy_nu1 : y ≠ u1 := fun h => hyW (h ▸ hu1W)
    have hw2u1_notE : ({w2, u1} : Block13) ∉ EQQ := fun hE =>
      k42_no_K3_W W EQQ hWhi_le2 w1 u1 w2 hw1W hu1W hw2W hu1_ne1.symm hw12 hw2_nu1.symm
        (hm1_eq ▸ hMsub hm1M) hw12E (pair_comm w2 u1 ▸ hE)
    -- ny = {y} (only vertex left for w2!)
    have hw2y_P : ({w2, y} : Block13) ∈ P := by
      obtain ⟨v, hvP⟩ := hny_ne
      have hvE := (mem_sdiff.mp (hPsub hvP)).1
      have hvQ := hEQQsub _ hvE (mem_insert_of_mem (mem_singleton_self _))
      have hv_nw2 : v ≠ w2 := fun h => by have := hEQQ2 _ hvE; rw [h, pair_eq_singleton, card_singleton] at this; omega
      have hv_nw1 : v ≠ w1 := fun h => hw12nP (by rw [← h, pair_comm]; exact hvP)
      have hv_nu1 : v ≠ u1 := fun h => hw2u1_notE (h ▸ hvE)
      have hv_nx : v ≠ x := fun h => hw2x_notE (h ▸ hvE)
      have hv_nz : v ≠ z := fun h => hw2z_notE (h ▸ hvE)
      have hv_eq : v = y := by
        have hQ' : Q = {w1, u1, x, y, w2, z} := by
          ext t; simp only [hQ_eq6, mem_insert, mem_singleton]
          have h2eq : t = a2 ∨ t = b2 ↔ t = x ∨ t = y := by
            have := congrArg (fun S : Block13 => t ∈ S) (hm2_eq.symm.trans hm2_xy); simpa using this
          exact or_congr_right (or_congr_right (by rw [← or_assoc, h2eq, or_assoc]))
        rw [hQ'] at hvQ; simp only [mem_insert, mem_singleton] at hvQ
        rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
      exact hv_eq ▸ hvP
    have hw1y_notE : ({w1, y} : Block13) ∉ EQQ := fun hE =>
      hq_nx_ny_disj y hyq hyVM (hallP_w1 {w1, y} hE (mem_insert_self _ _)
        (fun h => by have : y ∈ ({w1, u1} : Block13) := hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : y = w1 ∨ y = u1) with h' | h'; exact hy_nw1 h'; exact hy_nu1 h')
        (fun h => by have : y ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : y = w1 ∨ y = w2) with h' | h'; exact hy_nw1 h'; exact hy_nw2 h')) hw2y_P
    -- |Ext(w1)| = 2, |Ext(w2)| = 3!
    have hdw1_le3 : (EQQ.filter fun e => w1 ∈ e).card ≤ 3 := by
      have hle := hdeg_of_miss w1 hw1Q {y, z}
        (insert_subset (mem_erase.mpr ⟨hy_nw1, hyQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_nw1, hzQ⟩)))
        (fun t ht => by
          rcases (by simpa using ht : t = y ∨ t = z) with hty | htz
          · rw [hty]; exact hw1y_notE
          · rw [htz]; intro hE
            have hP := hallP_w1 {w1, z} hE (mem_insert_self _ _)
              (fun h => by have : z ∈ ({w1, u1} : Block13) := hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)
                           rcases (by simpa using this : z = w1 ∨ z = u1) with h' | h'; exact hz_nw1 h'; exact hz_nu1 h')
              (fun h => by have : z ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                           rcases (by simpa using this : z = w1 ∨ z = w2) with h' | h'; exact hz_nw1 h'; exact hz_ne_w2 h')
            have hzq := hnx_sub_q z hP; rcases (by simpa using hzq : z = q₁ ∨ z = q₂) with h1 | h2
            · exact hq1W (h1 ▸ hzW)
            · exact hq2W (h2 ▸ hzW))
      rw [card_pair hy_nz] at hle; omega
    have hdw2_le2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
      have hle := hdeg_of_miss w2 hw2Q {u1, x, z}
        (insert_subset (mem_erase.mpr ⟨hw2_nu1.symm, hu1Q⟩)
          (insert_subset (mem_erase.mpr ⟨hx_nw2, hxQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩))))
        (fun t ht => by rcases (by simpa using ht : t = u1 ∨ t = x ∨ t = z) with rfl | rfl | rfl; exact hw2u1_notE; exact hw2x_notE; exact hw2z_notE)
      rw [card_insert_of_notMem (by simp [hx_nu1.symm, hz_nu1.symm]), card_pair hx_nz] at hle; omega
    have hdw2_ge2 : 2 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
      have hpos : 1 ≤ (P.filter fun e => w2 ∈ e).card := card_pos.mpr ⟨{w2, y}, mem_filter.mpr ⟨hw2y_P, mem_insert_self _ _⟩⟩
      omega
    have hEw1_ge2 : 2 ≤ (Ext.filter fun D => w1 ∈ D).card := by omega
    have hEw2_3 : (Ext.filter fun D => w2 ∈ D).card = 3 := by omega
    have hFw2_3 : (Forb7 w2).card = 3 := by rw [hForbW_card w2 hw2W, hEw2_3]
    -- {x, z} ∉ EQQ (else 3-matching {m1, {w2, y}, {x, z}}!)
    have hxz_notE : ({x, z} : Block13) ∉ EQQ := fun hE => by
      have hd1 : Disjoint m1 {w2, y} := disjoint_left.mpr fun t h1 h2 => by
        rw [hm1_eq] at h1
        rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;> rcases (by simpa using h2 : _ = w2 ∨ _ = y) with h | h
        · exact hw12 h
        · exact hy_nw1 h.symm
        · exact hw2_nu1 h.symm
        · exact hy_nu1 h.symm
      have hd2 : Disjoint m1 {x, z} := disjoint_left.mpr fun t h1 h2 => by
        rw [hm1_eq] at h1
        rcases (by simpa using h1 : t = w1 ∨ t = u1) with rfl | rfl <;> rcases (by simpa using h2 : _ = x ∨ _ = z) with h | h
        · exact hx_nw1 h.symm
        · exact hz_nw1 h.symm
        · exact hx_nu1 h.symm
        · exact hz_nu1 h.symm
      have hd3 : Disjoint ({w2, y} : Block13) {x, z} := disjoint_left.mpr fun t h1 h2 => by
        rcases (by simpa using h1 : t = w2 ∨ t = y) with rfl | rfl <;> rcases (by simpa using h2 : _ = x ∨ _ = z) with h | h
        · exact hx_nw2 h.symm
        · exact hz_ne_w2 h.symm
        · exact hxy h.symm
        · exact hy_nz h
      exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
        m1 {w2, y} {x, z} (hMsub hm1M) (mem_sdiff.mp (hPsub hw2y_P)).1 hE hd1 hd2 hd3
    -- Unique 6th block covers {u1, z} and {x, z} ⇒ {x, u1} ∉ EQQ!
    obtain ⟨D1, hD1_out, hu1D1, hzD1⟩ := hcov_out12 u1 hu1Q z hzQ hz_nu1.symm hu1_ne1 hw2_nu1.symm hz_nw1 hz_ne_w2 hu1z_notE
    obtain ⟨D2, hD2_out, hxD2, hzD2⟩ := hcov_out12 x hxQ z hzQ hx_nz hx_nw1 hx_nw2 hz_nw1 hz_ne_w2 hxz_notE
    have hD12_eq : D1 = D2 := by
      by_contra hne
      have hsub := insert_subset (mem_sdiff.mp hD1_out).1 (insert_subset (mem_sdiff.mp hD2_out).1
        (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext)))
      have hc := (card_le_card hsub).trans hExt_le6
      rw [card_insert_of_notMem (by simp [hne, (mem_sdiff.mp hD1_out).2]),
          card_insert_of_notMem (mem_sdiff.mp hD2_out).2, card_union_of_disjoint hdj_E12] at hc; omega
    have hxu1_notE : ({x, u1} : Block13) ∉ EQQ := fun hE =>
      hExt_disj_EQQ {x, u1} hE D1 (mem_sdiff.mp hD1_out).1 (insert_subset (hD12_eq ▸ hxD2) (singleton_subset_iff.mpr hu1D1))
    have hdx_le2 : (EQQ.filter fun e => x ∈ e).card ≤ 2 := by
      have hle := hdeg_of_miss x hxQ {w2, u1, z}
        (insert_subset (mem_erase.mpr ⟨hx_nw2.symm, hw2Q⟩)
          (insert_subset (mem_erase.mpr ⟨hx_nu1.symm, hu1Q⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx_nz.symm, hzQ⟩))))
        (fun t ht => by rcases (by simpa using ht : t = w2 ∨ t = u1 ∨ t = z) with ht1 | ht2 | ht3; rw [ht1, pair_comm]; exact hw2x_notE; rw [ht2]; exact hxu1_notE; rw [ht3]; exact hxz_notE)
      rw [card_insert_of_notMem (by simp [hw2_nu1, hz_ne_w2.symm]), card_pair hz_nu1.symm] at hle; omega
    obtain ⟨_, _, hF2x⟩ := hnx_free x hw1xP
    have h1 := card_sdiff_add_card_inter (Forb7 w2) (Forb7 x)
    have h2 := hinter_qw2 x hxq w2 hw2W; rw [inter_comm] at h2
    have h3 := hdegP_VM x hxVM; omega
  · -- Subcase E2: m2 ≠ {x, y}, so u1 = y (m1 = {w1, y}) and m2 = {x, wb} with wb ∈ W!
    have hx_m2 : x ∈ m2 := by
      change x ∈ M.biUnion id at hxVM; rw [hVM_eq4] at hxVM
      rcases (by simpa using hxVM : x = w1 ∨ x = u1 ∨ x = a2 ∨ x = b2) with h | h | rfl | rfl
      · exact absurd h hx_nw1
      · exact absurd h hx_nu1
      · exact hm2_eq ▸ mem_insert_self _ _
      · exact hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _)
    have hu1_eq_y : u1 = y := by
      change y ∈ M.biUnion id at hyVM; rw [hVM_eq4] at hyVM
      rcases (by simpa using hyVM : y = w1 ∨ y = u1 ∨ y = a2 ∨ y = b2) with h | h | h | h
      · exact absurd h hy_nw1
      · exact h.symm
      · exfalso; apply hm2_xy; exact (eq_of_subset_of_card_le (insert_subset hx_m2 (singleton_subset_iff.mpr (hm2_eq ▸ h ▸ mem_insert_self _ _)))
          (by rw [card_pair hxy, hEQQ2 m2 (hMsub hm2M)])).symm
      · exfalso; apply hm2_xy; exact (eq_of_subset_of_card_le (insert_subset hx_m2 (singleton_subset_iff.mpr (hm2_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))))
          (by rw [card_pair hxy, hEQQ2 m2 (hMsub hm2M)])).symm
    have hex_wb : ∃ wb, wb ≠ x ∧ m2 = {x, wb} := by
      rw [hm2_eq] at hx_m2
      rcases (by simpa using hx_m2 : x = a2 ∨ x = b2) with rfl | rfl
      · exact ⟨b2, ha2b2.symm, hm2_eq⟩
      · exact ⟨a2, ha2b2, hm2_eq.trans (pair_comm _ _)⟩
    obtain ⟨wb, hwb_nx, hm2_eq'⟩ := hex_wb
    have hwbVM : wb ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2_eq' ▸ mem_insert_of_mem (mem_singleton_self _)⟩
    have hwbQ : wb ∈ Q := hVM_sub_Q hwbVM
    have hwb_nw1 : wb ≠ w1 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (hm2_eq' ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
    have hwb_ny : wb ≠ y := fun h => disjoint_left.mp hdj12_m (by rw [hm1_eq, hu1_eq_y]; exact mem_insert_of_mem (mem_singleton_self y))
      (by rw [hm2_eq', h]; exact mem_insert_of_mem (mem_singleton_self y))
    have hwb_nw2 : wb ≠ w2 := fun h => hw2nVM (h ▸ hwbVM)
    have hwb_nz : wb ≠ z := fun h => hznVM (h ▸ hwbVM)
    have hwbW : wb ∈ W := by
      rw [hQ_eq] at hwbQ
      have hnot : wb ∉ ({q₁, q₂} : Block13) := fun h => by
        rw [← hxy_eq] at h; rcases (by simpa using h : wb = x ∨ wb = y) with rfl | rfl; exact hwb_nx rfl; exact hwb_ny rfl
      have ⟨hn1, hn2⟩ : wb ≠ q₁ ∧ wb ≠ q₂ := by simpa using hnot
      simpa [hn1, hn2] using hwbQ
    -- nx = {x} (since u1 = y ∉ nx), so d(w1) = 3, |Ext(w1)| = 2, |Forb7 w1| = 2!
    have hP1_eq1 : (P.filter fun e => w1 ∈ e).card = 1 := by
      have hsub : P.filter (fun e => w1 ∈ e) ⊆ {{w1, x}} := fun e he => by
        obtain ⟨heP, hw1e⟩ := mem_filter.mp he
        have heE := (mem_sdiff.mp (hPsub heP)).1
        obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ t, e = {w1, t} := by
          rcases (by simpa [hers] using hw1e : w1 = r ∨ w1 = s) with rfl | rfl; exact ⟨s, hers⟩; exact ⟨r, hers.trans (pair_comm _ _)⟩
        obtain ⟨t, rfl⟩ := hex
        have htq := hnx_sub_q t heP; rw [← hxy_eq] at htq
        rcases (by simpa using htq : t = x ∨ t = y) with rfl | rfl
        · exact mem_singleton_self _
        · exact absurd (by rw [← hu1_eq_y, ← hm1_eq]; exact hm1M) (mem_sdiff.mp (hPsub heP)).2
      have hpos : 1 ≤ (P.filter fun e => w1 ∈ e).card := card_pos.mpr ⟨{w1, x}, mem_filter.mpr ⟨hw1xP, mem_insert_self _ _⟩⟩
      have hle := (card_le_card hsub).trans (by rw [card_singleton]); omega
    have hEw1_2 : (Ext.filter fun D => w1 ∈ D).card = 2 := by omega
    have hFw1_2 : (Forb7 w1).card = 2 := by rw [hForbW_card w1 hw1W, hEw1_2]
    have hw1wb_notE : ({w1, wb} : Block13) ∉ EQQ := fun hE => by
      have hP := hallP_w1 {w1, wb} hE (mem_insert_self _ _)
        (fun h => by have : wb ∈ ({w1, y} : Block13) := hu1_eq_y ▸ hm1_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : wb = w1 ∨ wb = y) with h' | h'; exact hwb_nw1 h'; exact hwb_ny h')
        (fun h => by have : wb ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
                     rcases (by simpa using this : wb = w1 ∨ wb = w2) with h' | h'; exact hwb_nw1 h'; exact hwb_nw2 h')
      have := hnx_sub_q wb hP; rcases (by simpa using this : wb = q₁ ∨ wb = q₂) with rfl | rfl <;> contradiction
    have hyz_notE : ({y, z} : Block13) ∉ EQQ := hu1_eq_y ▸ hu1z_notE
    -- Check ny ⊆ {y, wb}: 3 subcases!
    by_cases hw2wb : ({w2, wb} : Block13) ∈ EQQ
    · have hxz_notE : ({x, z} : Block13) ∉ EQQ := fun hE => by
        have hd1 : Disjoint m1 {w2, wb} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq, hu1_eq_y] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = y) with rfl | rfl <;> rcases (by simpa using h2 : _ = w2 ∨ _ = wb) with h | h
          · exact hw12 h
          · exact hwb_nw1 h.symm
          · exact hy_nw2 h
          · exact hwb_ny h.symm
        have hd2 : Disjoint m1 {x, z} := disjoint_left.mpr fun t h1 h2 => by
          rw [hm1_eq, hu1_eq_y] at h1
          rcases (by simpa using h1 : t = w1 ∨ t = y) with rfl | rfl <;> rcases (by simpa using h2 : _ = x ∨ _ = z) with h | h
          · exact hx_nw1 h.symm
          · exact hz_nw1 h.symm
          · exact hxy h.symm
          · exact hy_nz h
        have hd3 : Disjoint ({w2, wb} : Block13) {x, z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w2 ∨ t = wb) with rfl | rfl <;> rcases (by simpa using h2 : _ = x ∨ _ = z) with h | h
          · exact hx_nw2 h.symm
          · exact hz_ne_w2 h.symm
          · exact hwb_nx h
          · exact hwb_nz h
        exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
          m1 {w2, wb} {x, z} (hMsub hm1M) hw2wb hE hd1 hd2 hd3
      by_cases hw2y : ({w2, y} : Block13) ∈ EQQ
      · -- E2b: ny = {y, wb} ⇒ d(w2) = 3, |Ext(w2)| = 2, {wb, z} ∉ EQQ!
        have hwbz_notE : ({wb, z} : Block13) ∉ EQQ := fun hE => by
          have hd1 : Disjoint ({w1, x} : Block13) {w2, y} := disjoint_left.mpr fun t h1 h2 => by
            rcases (by simpa using h1 : t = w1 ∨ t = x) with rfl | rfl <;> rcases (by simpa using h2 : _ = w2 ∨ _ = y) with h | h
            · exact hw12 h
            · exact hy_nw1 h.symm
            · exact hx_nw2 h
            · exact hxy h
          have hd2 : Disjoint ({w1, x} : Block13) {wb, z} := disjoint_left.mpr fun t h1 h2 => by
            rcases (by simpa using h1 : t = w1 ∨ t = x) with rfl | rfl <;> rcases (by simpa using h2 : _ = wb ∨ _ = z) with h | h
            · exact hwb_nw1 h.symm
            · exact hz_nw1 h.symm
            · exact hwb_nx h.symm
            · exact hx_nz h
          have hd3 : Disjoint ({w2, y} : Block13) {wb, z} := disjoint_left.mpr fun t h1 h2 => by
            rcases (by simpa using h1 : t = w2 ∨ t = y) with rfl | rfl <;> rcases (by simpa using h2 : _ = wb ∨ _ = z) with h | h
            · exact hwb_nw2 h.symm
            · exact hz_ne_w2 h.symm
            · exact hwb_ny h.symm
            · exact hy_nz h
          exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
            {w1, x} {w2, y} {wb, z} (mem_sdiff.mp (hPsub hw1xP)).1 hw2y hE hd1 hd2 hd3
        have hdw2_le3 : (EQQ.filter fun e => w2 ∈ e).card ≤ 3 := by
          have hle := hdeg_of_miss w2 hw2Q {x, z}
            (insert_subset (mem_erase.mpr ⟨hx_nw2, hxQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩)))
            (fun t ht => by rcases (by simpa using ht : t = x ∨ t = z) with rfl | rfl; exact hw2x_notE; exact hw2z_notE)
          rw [card_pair hx_nz] at hle; omega
        have hEw2_ge2 : 2 ≤ (Ext.filter fun D => w2 ∈ D).card := by omega
        let Ext_rem := Ext \ ((Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D))
        have hExt_rem_le2 : Ext_rem.card ≤ 2 := by
          rw [card_sdiff_of_subset (union_subset (filter_subset _ _) (filter_subset _ _)), card_union_of_disjoint hdj_E12]; omega
        obtain ⟨Dx, hDx_r, hxDx, hzDx⟩ := hcov_out12 x hxQ z hzQ hx_nz hx_nw1 hx_nw2 hz_nw1 hz_ne_w2 hxz_notE
        obtain ⟨Dy, hDy_r, hyDy, hzDy⟩ := hcov_out12 y hyQ z hzQ hy_nz hy_nw1 hy_nw2 hz_nw1 hz_ne_w2 hyz_notE
        obtain ⟨Dw, hDw_r, hwbDw, hzDw⟩ := hcov_out12 wb hwbQ z hzQ hwb_nz hwb_nw1 hwb_nw2 hz_nw1 hz_ne_w2 hwbz_notE
        have hnot3 : Dx = Dy ∨ Dx = Dw ∨ Dy = Dw := by
          by_contra h; push Not at h
          have hc := (card_le_card (insert_subset hDx_r (insert_subset hDy_r (singleton_subset_iff.mpr hDw_r)))).trans hExt_rem_le2
          rw [card_insert_of_notMem (by simp [h.1, h.2.1]), card_pair h.2.2] at hc; omega
        rcases hnot3 with hxyD | hxwbD | hywbD
        · -- Dx = Dy ⇒ {x, y} ∉ EQQ ⇒ d(x) ≤ 2, deg_P(x) ≤ 1 ⇒ |Forb7 x| ≥ 4 ⇒ |Ext(x)| ≥ 3 ⇒ Ext_rem ⊆ Ext(x)!
          have hxy_notE : ({x, y} : Block13) ∉ EQQ := fun hE =>
            hExt_disj_EQQ {x, y} hE Dx (mem_sdiff.mp hDx_r).1 (insert_subset hxDx (singleton_subset_iff.mpr (hxyD ▸ hyDy)))
          have hdx_le2 : (EQQ.filter fun e => x ∈ e).card ≤ 2 := by
            have hle := hdeg_of_miss x hxQ {w2, y, z}
              (insert_subset (mem_erase.mpr ⟨hx_nw2.symm, hw2Q⟩)
                (insert_subset (mem_erase.mpr ⟨hxy.symm, hyQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx_nz.symm, hzQ⟩))))
              (fun t ht => by rcases (by simpa using ht : t = w2 ∨ t = y ∨ t = z) with ht1 | ht2 | ht3; rw [ht1, pair_comm]; exact hw2x_notE; rw [ht2]; exact hxy_notE; rw [ht3]; exact hxz_notE)
            rw [card_insert_of_notMem (by simp [hy_nw2.symm, hz_ne_w2.symm]), card_pair hy_nz] at hle; omega
          have hdegPx_le1 : (P.filter fun e => x ∈ e).card ≤ 1 := by have := hdegP_VM x hxVM; omega
          have hfx_le2 := (hnx_free x hw1xP).2.1
          have hFx_ge4 : 4 ≤ (Forb7 x).card := by have := hfree_card x; omega
          have hEx_ge3 : 3 ≤ (Ext.filter fun D => x ∈ D).card := by omega
          -- Ext(x) ∩ Ext(w1) = ∅ ({w1, x} ∈ EQQ), |Ext(x) ∩ Ext(w2)| ≤ 1 (linearity with {x, w2})!
          have hEx_w1_0 : Disjoint (Ext.filter fun D => x ∈ D) (Ext.filter fun D => w1 ∈ D) :=
            disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ {w1, x} (mem_sdiff.mp (hPsub hw1xP)).1 D (mem_filter.mp h1).1
              (insert_subset (mem_filter.mp h2).2 (singleton_subset_iff.mpr (mem_filter.mp h1).2))
          have hEx_w2_le1 : ((Ext.filter fun D => x ∈ D) ∩ (Ext.filter fun D => w2 ∈ D)).card ≤ 1 := by
            rw [Finset.card_le_one]; intro A hA B hB
            by_contra hne
            have hsub2 : ({x, w2} : Block13) ⊆ A ∩ B :=
              insert_subset (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).1).2, (mem_filter.mp (mem_inter.mp hB).1).2⟩)
                (singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_filter.mp (mem_inter.mp hA).2).2, (mem_filter.mp (mem_inter.mp hB).2).2⟩))
            have hle := (card_le_card hsub2).trans (hExt_lin A (mem_filter.mp (mem_inter.mp hA).1).1 B (mem_filter.mp (mem_inter.mp hB).1).1 hne)
            rw [card_pair hx_nw2] at hle; omega
          have hEx_rem_ge2 : 2 ≤ ((Ext.filter fun D => x ∈ D) ∩ Ext_rem).card := by
            have hsub : Ext.filter (fun D => x ∈ D) ⊆ ((Ext.filter fun D => x ∈ D) ∩ Ext_rem) ∪ ((Ext.filter fun D => x ∈ D) ∩ (Ext.filter fun D => w2 ∈ D)) := fun D hD => by
              have hDE := (mem_filter.mp hD).1
              by_cases h2 : D ∈ Ext.filter fun D => w2 ∈ D
              · exact mem_union_right _ (mem_inter.mpr ⟨hD, h2⟩)
              · refine mem_union_left _ (mem_inter.mpr ⟨hD, mem_sdiff.mpr ⟨hDE, fun hu => ?_⟩⟩)
                rcases mem_union.mp hu with h1 | h2'
                · exact disjoint_left.mp hEx_w1_0 hD h1
                · exact h2 h2'
            have hc := (card_le_card hsub).trans (card_union_le _ _); omega
          have hExt_rem_sub : Ext_rem ⊆ Ext.filter fun D => x ∈ D := by
            have heq : (Ext.filter fun D => x ∈ D) ∩ Ext_rem = Ext_rem := eq_of_subset_of_card_le inter_subset_right (by omega)
            intro D hD; exact (mem_inter.mp (heq.symm ▸ hD)).1
          have hxDw : x ∈ Dw := (mem_filter.mp (hExt_rem_sub hDw_r)).2
          exact hExt_disj_EQQ m2 (hMsub hm2M) Dw (mem_sdiff.mp hDw_r).1
            (by rw [hm2_eq']; exact insert_subset hxDw (singleton_subset_iff.mpr hwbDw))
        · exact hExt_disj_EQQ m2 (hMsub hm2M) Dx (mem_sdiff.mp hDx_r).1
            (by rw [hm2_eq']; exact insert_subset hxDx (singleton_subset_iff.mpr (hxwbD ▸ hwbDw)))
        · -- Dy = Dw ⇒ {y, wb} ∉ EQQ ⇒ wb misses w1, y, z ⇒ d(wb) ≤ 2, deg_P(wb) ≤ 1 ⇒ Forb7 w1 ⊆ Forb7 wb!
          have hywb_notE : ({wb, y} : Block13) ∉ EQQ := fun hE =>
            hExt_disj_EQQ {wb, y} hE Dy (mem_sdiff.mp hDy_r).1 (insert_subset (hywbD ▸ hwbDw) (singleton_subset_iff.mpr hyDy))
          have hdwb_le2 : (EQQ.filter fun e => wb ∈ e).card ≤ 2 := by
            have hle := hdeg_of_miss wb hwbQ {w1, y, z}
              (insert_subset (mem_erase.mpr ⟨hwb_nw1.symm, hw1Q⟩)
                (insert_subset (mem_erase.mpr ⟨hwb_ny.symm, hyQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hwb_nz.symm, hzQ⟩))))
              (fun t ht => by rcases (by simpa using ht : t = w1 ∨ t = y ∨ t = z) with ht1 | ht2 | ht3; rw [ht1, pair_comm]; exact hw1wb_notE; rw [ht2]; exact hywb_notE; rw [ht3]; exact hwbz_notE)
            rw [card_insert_of_notMem (by simp [hy_nw1.symm, hz_nw1.symm]), card_pair hy_nz] at hle; omega
          have hw2wb_P : ({w2, wb} : Block13) ∈ P := hallP_w2 {w2, wb} hw2wb (mem_insert_self _ _) (fun h => by
            have : wb ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : wb = w1 ∨ wb = w2) with h' | h'; exact hwb_nw1 h'; exact hwb_nw2 h')
          obtain ⟨_, _, hF1wb⟩ := hny_free wb hw2wb_P
          have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 wb)
          have h2 := hinterW w1 hw1W wb hwbW hwb_nw1.symm
          have h3 := hdegP_VM wb hwbVM; omega
      · -- E2a: ny = {wb}, {w2, y} ∉ EQQ ⇒ d(w2) = 2, |Ext(w2)| = 3, |Forb7 w2| = 3!
        have hdw2_le2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
          have hle := hdeg_of_miss w2 hw2Q {x, y, z}
            (insert_subset (mem_erase.mpr ⟨hx_nw2, hxQ⟩)
              (insert_subset (mem_erase.mpr ⟨hy_nw2, hyQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩))))
            (fun t ht => by rcases (by simpa using ht : t = x ∨ t = y ∨ t = z) with rfl | rfl | rfl; exact hw2x_notE; exact hw2y; exact hw2z_notE)
          rw [card_insert_of_notMem (by simp [hxy, hx_nz]), card_pair hy_nz] at hle; omega
        have hdw2_ge2 : 2 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
          have hw2wb_P : ({w2, wb} : Block13) ∈ P := hallP_w2 {w2, wb} hw2wb (mem_insert_self _ _) (fun h => by
            have : wb ∈ ({w1, w2} : Block13) := h ▸ mem_insert_of_mem (mem_singleton_self _)
            rcases (by simpa using this : wb = w1 ∨ wb = w2) with h' | h'; exact hwb_nw1 h'; exact hwb_nw2 h')
          have hpos : 1 ≤ (P.filter fun e => w2 ∈ e).card := card_pos.mpr ⟨{w2, wb}, mem_filter.mpr ⟨hw2wb_P, mem_insert_self _ _⟩⟩
          omega
        have hEw2_3 : (Ext.filter fun D => w2 ∈ D).card = 3 := by omega
        have hFw2_3 : (Forb7 w2).card = 3 := by rw [hForbW_card w2 hw2W, hEw2_3]
        obtain ⟨Dx, hDx_out, hxDx, hzDx⟩ := hcov_out12 x hxQ z hzQ hx_nz hx_nw1 hx_nw2 hz_nw1 hz_ne_w2 hxz_notE
        obtain ⟨Dy, hDy_out, hyDy, hzDy⟩ := hcov_out12 y hyQ z hzQ hy_nz hy_nw1 hy_nw2 hz_nw1 hz_ne_w2 hyz_notE
        have hDxy : Dx = Dy := by
          by_contra hne
          have hsub := insert_subset (mem_sdiff.mp hDx_out).1 (insert_subset (mem_sdiff.mp hDy_out).1
            (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext)))
          have hc := (card_le_card hsub).trans hExt_le6
          rw [card_insert_of_notMem (by simp [hne, (mem_sdiff.mp hDx_out).2]),
              card_insert_of_notMem (mem_sdiff.mp hDy_out).2, card_union_of_disjoint hdj_E12] at hc; omega
        have hxy_notE : ({x, y} : Block13) ∉ EQQ := fun hE =>
          hExt_disj_EQQ {x, y} hE Dx (mem_sdiff.mp hDx_out).1 (insert_subset hxDx (singleton_subset_iff.mpr (hDxy ▸ hyDy)))
        have hdx_le2 : (EQQ.filter fun e => x ∈ e).card ≤ 2 := by
          have hle := hdeg_of_miss x hxQ {w2, y, z}
            (insert_subset (mem_erase.mpr ⟨hx_nw2.symm, hw2Q⟩)
              (insert_subset (mem_erase.mpr ⟨hxy.symm, hyQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hx_nz.symm, hzQ⟩))))
            (fun t ht => by rcases (by simpa using ht : t = w2 ∨ t = y ∨ t = z) with ht1 | ht2 | ht3; rw [ht1, pair_comm]; exact hw2x_notE; rw [ht2]; exact hxy_notE; rw [ht3]; exact hxz_notE)
          rw [card_insert_of_notMem (by simp [hy_nw2.symm, hz_ne_w2.symm]), card_pair hy_nz] at hle; omega
        obtain ⟨_, _, hF2x⟩ := hnx_free x hw1xP
        have h1 := card_sdiff_add_card_inter (Forb7 w2) (Forb7 x)
        have h2 := hinter_qw2 x hxq w2 hw2W; rw [inter_comm] at h2
        have h3 := hdegP_VM x hxVM; omega
    · -- E2c: {w2, wb} ∉ EQQ ⇒ ny = {y} ⇒ d(w2) = 2, |Ext(w2)| = 3!
      have hw2y_P : ({w2, y} : Block13) ∈ P := by
        obtain ⟨v, hvP⟩ := hny_ne
        have hvE := (mem_sdiff.mp (hPsub hvP)).1
        have hvQ := hEQQsub _ hvE (mem_insert_of_mem (mem_singleton_self _))
        have hv_nw2 : v ≠ w2 := fun h => by have := hEQQ2 _ hvE; rw [h, pair_eq_singleton, card_singleton] at this; omega
        have hv_nw1 : v ≠ w1 := fun h => hw12nP (by rw [← h, pair_comm]; exact hvP)
        have hv_nx : v ≠ x := fun h => hw2x_notE (h ▸ hvE)
        have hv_nwb : v ≠ wb := fun h => hw2wb (h ▸ hvE)
        have hv_nz : v ≠ z := fun h => hw2z_notE (h ▸ hvE)
        have hv_eq : v = y := by
          have hQ' : Q = {w1, y, x, wb, w2, z} := by
            ext t; simp only [hQ_eq6, mem_insert, mem_singleton, hu1_eq_y]
            have h2eq : t = a2 ∨ t = b2 ↔ t = x ∨ t = wb := by
              have := congrArg (fun S : Block13 => t ∈ S) (hm2_eq.symm.trans hm2_eq'); simpa using this
            exact or_congr_right (or_congr_right (by rw [← or_assoc, h2eq, or_assoc]))
          rw [hQ'] at hvQ; simp only [mem_insert, mem_singleton] at hvQ
          rcases hvQ with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | contradiction
        exact hv_eq ▸ hvP
      have hdw2_le2 : (EQQ.filter fun e => w2 ∈ e).card ≤ 2 := by
        have hle := hdeg_of_miss w2 hw2Q {x, wb, z}
          (insert_subset (mem_erase.mpr ⟨hx_nw2, hxQ⟩)
            (insert_subset (mem_erase.mpr ⟨hwb_nw2, hwbQ⟩) (singleton_subset_iff.mpr (mem_erase.mpr ⟨hz_ne_w2, hzQ⟩))))
          (fun t ht => by rcases (by simpa using ht : t = x ∨ t = wb ∨ t = z) with rfl | rfl | rfl; exact hw2x_notE; exact hw2wb; exact hw2z_notE)
        rw [card_insert_of_notMem (by simp [hwb_nx.symm, hx_nz]), card_pair hwb_nz] at hle; omega
      have hdw2_ge2 : 2 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
        have hpos : 1 ≤ (P.filter fun e => w2 ∈ e).card := card_pos.mpr ⟨{w2, y}, mem_filter.mpr ⟨hw2y_P, mem_insert_self _ _⟩⟩
        omega
      have hEw2_3 : (Ext.filter fun D => w2 ∈ D).card = 3 := by omega
      -- {wb, z} ∉ EQQ (else 3-matching {{w1, x}, {w2, y}, {wb, z}}!) ⇒ unique 6th block {y, wb, z} ⇒ {y, wb} ∉ EQQ!
      have hwbz_notE : ({wb, z} : Block13) ∉ EQQ := fun hE => by
        have hd1 : Disjoint ({w1, x} : Block13) {w2, y} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w1 ∨ t = x) with rfl | rfl <;> rcases (by simpa using h2 : _ = w2 ∨ _ = y) with h | h
          · exact hw12 h
          · exact hy_nw1 h.symm
          · exact hx_nw2 h
          · exact hxy h
        have hd2 : Disjoint ({w1, x} : Block13) {wb, z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w1 ∨ t = x) with rfl | rfl <;> rcases (by simpa using h2 : _ = wb ∨ _ = z) with h | h
          · exact hwb_nw1 h.symm
          · exact hz_nw1 h.symm
          · exact hwb_nx h.symm
          · exact hx_nz h
        have hd3 : Disjoint ({w2, y} : Block13) {wb, z} := disjoint_left.mpr fun t h1 h2 => by
          rcases (by simpa using h1 : t = w2 ∨ t = y) with rfl | rfl <;> rcases (by simpa using h2 : _ = wb ∨ _ = z) with h | h
          · exact hwb_nw2 h.symm
          · exact hz_ne_w2 h.symm
          · exact hwb_ny h.symm
          · exact hy_nz h
        exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
          {w1, x} {w2, y} {wb, z} (mem_sdiff.mp (hPsub hw1xP)).1 (mem_sdiff.mp (hPsub hw2y_P)).1 hE hd1 hd2 hd3
      obtain ⟨Dy, hDy_out, hyDy, hzDy⟩ := hcov_out12 y hyQ z hzQ hy_nz hy_nw1 hy_nw2 hz_nw1 hz_ne_w2 hyz_notE
      obtain ⟨Dw, hDw_out, hwbDw, hzDw⟩ := hcov_out12 wb hwbQ z hzQ hwb_nz hwb_nw1 hwb_nw2 hz_nw1 hz_ne_w2 hwbz_notE
      have hDyw : Dy = Dw := by
        by_contra hne
        have hsub := insert_subset (mem_sdiff.mp hDy_out).1 (insert_subset (mem_sdiff.mp hDw_out).1
          (union_subset (filter_subset (fun D => w1 ∈ D) Ext) (filter_subset (fun D => w2 ∈ D) Ext)))
        have hc := (card_le_card hsub).trans hExt_le6
        rw [card_insert_of_notMem (by simp [hne, (mem_sdiff.mp hDy_out).2]),
            card_insert_of_notMem (mem_sdiff.mp hDw_out).2, card_union_of_disjoint hdj_E12] at hc; omega
      have hywb_notE : ({y, wb} : Block13) ∉ EQQ := fun hE =>
        hExt_disj_EQQ {y, wb} hE Dy (mem_sdiff.mp hDy_out).1 (insert_subset hyDy (singleton_subset_iff.mpr (hDyw ▸ hwbDw)))
      -- Every P-edge at y is either {w2, y} or {x, y}!
      have hPy_sub : P.filter (fun e => y ∈ e) ⊆ {{w2, y}, {x, y}} := fun e he => by
        obtain ⟨heP, hye⟩ := mem_filter.mp he
        have heE := (mem_sdiff.mp (hPsub heP)).1
        obtain ⟨r, s, hrs, hers⟩ := card_eq_two.mp (hEQQ2 e heE)
        have hex : ∃ t, t ≠ y ∧ e = {t, y} := by
          rcases (by simpa [hers] using hye : y = r ∨ y = s) with rfl | rfl
          · exact ⟨s, hrs.symm, hers.trans (pair_comm _ _)⟩
          · exact ⟨r, hrs, hers⟩
        obtain ⟨t, htne, het⟩ := hex
        have htQ := hEQQsub e heE (het ▸ mem_insert_self _ _)
        have hQ' : Q = {w1, y, x, wb, w2, z} := by
          ext s; simp only [hQ_eq6, mem_insert, mem_singleton, hu1_eq_y]
          have h2eq : s = a2 ∨ s = b2 ↔ s = x ∨ s = wb := by
            have := congrArg (fun S : Block13 => s ∈ S) (hm2_eq.symm.trans hm2_eq'); simpa using this
          exact or_congr_right (or_congr_right (by rw [← or_assoc, h2eq, or_assoc]))
        rw [hQ'] at htQ; simp only [mem_insert, mem_singleton] at htQ
        rcases htQ with rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd (by rw [het, ← hu1_eq_y, ← hm1_eq]; exact hm1M) (mem_sdiff.mp (hPsub heP)).2
        · exact absurd rfl htne
        · exact mem_insert_of_mem (mem_singleton.mpr het)
        · exact absurd (pair_comm t y ▸ het ▸ heE) hywb_notE
        · exact mem_insert.mpr (Or.inl het)
        · exact absurd (pair_comm t y ▸ het ▸ heE) hyz_notE
      by_cases hxyP : ({x, y} : Block13) ∈ P
      · -- Both {w1, x} and {x, y} are in P! First show col {x, y} ∈ Forb7 w1 ⊆ free w2!
        have hF1_sub : Forb7 w1 \ Forb7 y ⊆ {col {x, y}} := fun c hc => by
          obtain ⟨hcF1, hcnFy⟩ := mem_sdiff.mp hc
          have hcf2 : c ∈ free w2 := hcomp_w1 c (Or.inl hcF1)
          have hcnfy : c ∉ free y := disjoint_left.mp (hny_free y hw2y_P).1 hcf2
          have hcuy : c ∈ used y := by
            by_contra hnot; exact hcnfy (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnFy⟩, hnot⟩)
          obtain ⟨e, he, rfl⟩ := mem_image.mp hcuy
          rcases (by simpa using hPy_sub he : e = {w2, y} ∨ e = {x, y}) with rfl | rfl
          · exact absurd (hcomp_w2 _ (Or.inr (mem_image_of_mem col (mem_filter.mpr ⟨hw2y_P, mem_insert_self _ _⟩))))
              (disjoint_right.mp hdj_f12 hcf2)
          · exact mem_singleton_self _
        have hF1_diff_pos : 1 ≤ (Forb7 w1 \ Forb7 y).card := by
          have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 y)
          have h2 := hinter_qw1 y hyq w1 hw1W (pair_comm w1 y ▸ hu1_eq_y ▸ hm1_eq ▸ hMsub hm1M)
          rw [inter_comm] at h2; omega
        obtain ⟨cxy, hcxy⟩ := card_pos.mp (by omega : 0 < (Forb7 w1 \ Forb7 y).card)
        have hcxy_eq : col {x, y} = cxy := (mem_singleton.mp (hF1_sub hcxy)).symm
        have hcxy_f2 : col {x, y} ∈ free w2 := hcomp_w1 _ (Or.inl (hcxy_eq.symm ▸ (mem_sdiff.mp hcxy).1))
        have hcx_f2 : col {w1, x} ∈ free w2 := hcomp_w1 _ (Or.inr (mem_image_of_mem col (mem_filter.mpr ⟨hw1xP, mem_insert_self _ _⟩)))
        -- Now free w1 (size 4) ⊆ Forb7 x ∪ ((used x) \ {col {w1, x}, col {x, y}})!
        have hsub_f1 : free w1 ⊆ Forb7 x ∪ ((used x) \ {col {w1, x}, col {x, y}}) := fun c hc => by
          have hcnfx : c ∉ free x := disjoint_left.mp (hnx_free x hw1xP).1 hc
          by_cases hcFx : c ∈ Forb7 x
          · exact mem_union_left _ hcFx
          · have hcux : c ∈ used x := by
              by_contra hnot; exact hcnfx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcFx⟩, hnot⟩)
            refine mem_union_right _ (mem_sdiff.mpr ⟨hcux, fun h2 => ?_⟩)
            rcases (by simpa using h2 : c = col {w1, x} ∨ c = col {x, y}) with rfl | rfl
            · exact disjoint_left.mp hdj_f12 hc hcx_f2
            · exact disjoint_left.mp hdj_f12 hc hcxy_f2
        have hne_e : ({w1, x} : Block13) ≠ {x, y} := fun h => by
          have : w1 ∈ ({x, y} : Block13) := h ▸ mem_insert_self _ _
          rcases (by simpa using this : w1 = x ∨ w1 = y) with h' | h'; exact hx_nw1 h'.symm; exact hy_nw1 h'.symm
        have hne_c : col {w1, x} ≠ col {x, y} :=
          hcol_p {w1, x} hw1xP {x, y} hxyP hne_e ⟨x, mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), mem_insert_self _ _⟩⟩
        have hsub2 : ({col {w1, x}, col {x, y}} : Finset (Fin 7)) ⊆ used x :=
          insert_subset (mem_image_of_mem col (mem_filter.mpr ⟨hw1xP, mem_insert_of_mem (mem_singleton_self _)⟩))
            (singleton_subset_iff.mpr (mem_image_of_mem col (mem_filter.mpr ⟨hxyP, mem_insert_self _ _⟩)))
        have hc_sdiff : ((used x) \ {col {w1, x}, col {x, y}}).card = (P.filter fun e => x ∈ e).card - 2 := by
          rw [card_sdiff_of_subset hsub2, hused_card x, card_pair hne_c]
        have h4le := (card_le_card hsub_f1).trans (card_union_le _ _)
        rw [hc_sdiff] at h4le; dsimp only [free, used] at h4le
        have h2le : 2 ≤ (P.filter fun e => x ∈ e).card := by
          have := card_le_card hsub2; rw [hused_card x, card_pair hne_c] at this; exact this
        have hVMx := hdegP_VM x hxVM; omega
      · -- {x, y} ∉ P ⇒ deg_P(y) ≤ 1 ⇒ Forb7 w1 ⊆ Forb7 y, contradicting |Forb7 w1| = 2 > 1 ≥ |Forb7 y ∩ Forb7 w1|!
        have hPy_le1 : (P.filter fun e => y ∈ e).card ≤ 1 := by
          have hsub : P.filter (fun e => y ∈ e) ⊆ {{w2, y}} := fun e he => by
            rcases (by simpa using hPy_sub he : e = {w2, y} ∨ e = {x, y}) with rfl | rfl
            · exact mem_singleton_self _
            · exact absurd (mem_filter.mp he).1 hxyP
          exact (card_le_card hsub).trans (by rw [card_singleton])
        obtain ⟨_, _, hF1y⟩ := hny_free y hw2y_P
        have h1 := card_sdiff_add_card_inter (Forb7 w1) (Forb7 y)
        have h2 := hinter_qw1 y hyq w1 hw1W (pair_comm w1 y ▸ hu1_eq_y ▸ hm1_eq ▸ hMsub hm1M)
        rw [inter_comm] at h2; omega


set_option maxHeartbeats 2400000 in
lemma k42_half2_stuck_false
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hW4 : W.card = 4)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6)
    (hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6)
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1)
    (hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (P : Finset Block13) (hPsub : P ⊆ EQQ \ M)
    (col : Block13 → Fin 7)
    (hcol_d : ∀ e ∈ P, ∀ x ∈ e, col e ∉ Forb7 x)
    (hcol_p : ∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)
    (w1 w2 : Fin 13) (hw1W : w1 ∈ W) (hw2W : w2 ∈ W) (hw12 : w1 ≠ w2)
    (he0_rem : ({w1, w2} : Block13) ∈ (EQQ \ M) \ P)
    (hw1VM : w1 ∈ M.biUnion id) (hw2nVM : w2 ∉ M.biUnion id)
    (h_no_dir : (((Finset.univ \ Forb7 w1) \ ((P.filter fun e => w1 ∈ e).image col)) ∩
      ((Finset.univ \ Forb7 w2) \ ((P.filter fun e => w2 ∈ e).image col))) = ∅)
    (h_no_recol1 : ∀ e ∈ P, ∀ x, e = {w1, x} →
      col e ∈ (Finset.univ \ Forb7 w2) \ ((P.filter fun e' => w2 ∈ e').image col) →
      Disjoint ((Finset.univ \ Forb7 w1) \ ((P.filter fun e' => w1 ∈ e').image col))
        ((Finset.univ \ Forb7 x) \ ((P.filter fun e' => x ∈ e').image col)))
    (h_no_recol2 : ∀ e ∈ P, ∀ y, e = {w2, y} →
      col e ∈ (Finset.univ \ Forb7 w1) \ ((P.filter fun e' => w1 ∈ e').image col) →
      Disjoint ((Finset.univ \ Forb7 w2) \ ((P.filter fun e' => w2 ∈ e').image col))
        ((Finset.univ \ Forb7 y) \ ((P.filter fun e' => y ∈ e').image col))) :
    False := by
  let VM := M.biUnion id
  let B7 := EQQ.filter fun e => (k42List7 Forb7 e).card = 0
  let B1 := EQQ.filter fun e => (k42List7 Forb7 e).card = 1
  let used (v : Fin 13) : Finset (Fin 7) := (P.filter fun e => v ∈ e).image col
  let free (v : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 v) \ used v
  have hQ6 : Q.card = 6 := by
    rw [hQ_eq, card_insert_of_notMem (by simp [hq12, hq1W]), card_insert_of_notMem hq2W, hW4]
  have hw1Q : w1 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw1W)
  have hw2Q : w2 ∈ Q := by rw [hQ_eq]; exact mem_insert_of_mem (mem_insert_of_mem hw2W)
  have hw12E : ({w1, w2} : Block13) ∈ EQQ := (mem_sdiff.mp (mem_sdiff.mp he0_rem).1).1
  have hw12nM : ({w1, w2} : Block13) ∉ M := (mem_sdiff.mp (mem_sdiff.mp he0_rem).1).2
  have hw12nP : ({w1, w2} : Block13) ∉ P := (mem_sdiff.mp he0_rem).2
  -- Basic identities for used(v) and free(v)
  have hused_disj_Forb : ∀ v, Disjoint (used v) (Forb7 v) := fun v =>
    disjoint_left.mpr fun c hc hcF => by
      obtain ⟨e, he, rfl⟩ := mem_image.mp hc
      exact hcol_d e (mem_filter.mp he).1 v (mem_filter.mp he).2 hcF
  have hused_card : ∀ v, (used v).card = (P.filter fun e => v ∈ e).card := fun v =>
    card_image_of_injOn fun e₁ h1 e₂ h2 heq => by
      by_contra hne
      exact hcol_p e₁ (mem_filter.mp h1).1 e₂ (mem_filter.mp h2).1 hne ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq
  have hfree_card : ∀ v, (free v).card + (Forb7 v).card + (P.filter fun e => v ∈ e).card = 7 := fun v => by
    have h1 : (free v).card + (used v).card = (Finset.univ \ Forb7 v).card := by
      have hsub : used v ⊆ Finset.univ \ Forb7 v := fun c hc => mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (hused_disj_Forb v) hc⟩
      dsimp only [free]; rw [card_sdiff_add_card_eq_card hsub]
    have h2 : (Finset.univ \ Forb7 v).card + (Forb7 v).card = 7 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      have hle : (Forb7 v).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin]); omega
    rw [hused_card v] at h1; omega
  -- Degree bounds in P vs EQQ for w1, w2, and general v ∈ VM!
  have hdegP_VM : ∀ v ∈ VM, (P.filter fun e => v ∈ e).card + 1 ≤ (EQQ.filter fun e => v ∈ e).card := fun v hv => by
    obtain ⟨mv, hmvM, hvmv⟩ := mem_biUnion.mp hv
    have hsub : insert mv (P.filter fun e => v ∈ e) ⊆ EQQ.filter fun e => v ∈ e :=
      insert_subset (mem_filter.mpr ⟨hMsub hmvM, hvmv⟩)
        (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩)
    have hnot : mv ∉ P.filter fun e => v ∈ e := fun h => (mem_sdiff.mp (hPsub (mem_filter.mp h).1)).2 hmvM
    have := card_le_card hsub; rwa [card_insert_of_notMem hnot] at this
  have hdegP_le : ∀ v, (P.filter fun e => v ∈ e).card ≤ (EQQ.filter fun e => v ∈ e).card := fun v =>
    card_le_card fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩
  obtain ⟨m1, hm1M, hw1m1⟩ := mem_biUnion.mp hw1VM
  have hdegP_w1 : (P.filter fun e => w1 ∈ e).card + 2 ≤ (EQQ.filter fun e => w1 ∈ e).card := by
    have hsub : insert m1 (insert {w1, w2} (P.filter fun e => w1 ∈ e)) ⊆ EQQ.filter fun e => w1 ∈ e :=
      insert_subset (mem_filter.mpr ⟨hMsub hm1M, hw1m1⟩)
        (insert_subset (mem_filter.mpr ⟨hw12E, mem_insert_self _ _⟩)
          (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩))
    have h1 : ({w1, w2} : Block13) ∉ P.filter fun e => w1 ∈ e := fun h => hw12nP (mem_filter.mp h).1
    have h2 : m1 ∉ insert ({w1, w2} : Block13) (P.filter fun e => w1 ∈ e) := fun h => by
      rcases mem_insert.mp h with rfl | h'; exact hw12nM hm1M; exact (mem_sdiff.mp (hPsub (mem_filter.mp h').1)).2 hm1M
    have := card_le_card hsub; rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at this; omega
  have hdegP_w2 : (P.filter fun e => w2 ∈ e).card + 1 ≤ (EQQ.filter fun e => w2 ∈ e).card := by
    have hsub : insert {w1, w2} (P.filter fun e => w2 ∈ e) ⊆ EQQ.filter fun e => w2 ∈ e :=
      insert_subset (mem_filter.mpr ⟨hw12E, mem_insert_of_mem (mem_singleton_self _)⟩)
        (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩)
    have h1 : ({w1, w2} : Block13) ∉ P.filter fun e => w2 ∈ e := fun h => hw12nP (mem_filter.mp h).1
    have := card_le_card hsub; rw [card_insert_of_notMem h1] at this; omega
  -- Tight equalities at w1 and w2!
  have hdj_f12 : Disjoint (free w1) (free w2) := disjoint_iff_inter_eq_empty.mpr h_no_dir
  have hfw1_ge4 : 4 ≤ (free w1).card := by
    have := hfree_card w1; have := hdW_tight w1 hw1W; have := hForbW_card w1 hw1W; omega
  have hfw2_ge3 : 3 ≤ (free w2).card := by
    have := hfree_card w2; have := hdW_tight w2 hw2W; have := hForbW_card w2 hw2W; omega
  have hfun_le7 : (free w1).card + (free w2).card ≤ 7 := by
    rw [← card_union_of_disjoint hdj_f12]
    exact (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
  have hfw1_eq4 : (free w1).card = 4 := by omega
  have hfw2_eq3 : (free w2).card = 3 := by omega
  have hfun_univ : free w1 ∪ free w2 = Finset.univ :=
    eq_of_subset_of_card_le (subset_univ _) (by rw [card_union_of_disjoint hdj_f12, hfw1_eq4, hfw2_eq3, card_univ, Fintype.card_fin])
  have hdw1_5 : (EQQ.filter fun e => w1 ∈ e).card + (Ext.filter fun D => w1 ∈ D).card = 5 := by
    have := hfree_card w1; have := hdW_tight w1 hw1W; have := hForbW_card w1 hw1W; omega
  have hdw1_noQ : (Ext.filter fun D => w1 ∈ D ∧ D ⊆ Q).card = 0 := by
    have := hfree_card w1; have := hdW_tight w1 hw1W; have := hForbW_card w1 hw1W; omega
  have hdw2_5 : (EQQ.filter fun e => w2 ∈ e).card + (Ext.filter fun D => w2 ∈ D).card = 5 := by
    have := hfree_card w2; have := hdW_tight w2 hw2W; have := hForbW_card w2 hw2W; omega
  have hdw2_noQ : (Ext.filter fun D => w2 ∈ D ∧ D ⊆ Q).card = 0 := by
    have := hfree_card w2; have := hdW_tight w2 hw2W; have := hForbW_card w2 hw2W; omega
  have hdegP_w1_eq : (P.filter fun e => w1 ∈ e).card + 2 = (EQQ.filter fun e => w1 ∈ e).card := by
    have := hfree_card w1; have := hdW_tight w1 hw1W; have := hForbW_card w1 hw1W; omega
  have hdegP_w2_eq : (P.filter fun e => w2 ∈ e).card + 1 = (EQQ.filter fun e => w2 ∈ e).card := by
    have := hfree_card w2; have := hdW_tight w2 hw2W; have := hForbW_card w2 hw2W; omega
  -- Every EQQ \ M edge at w1 or w2 (other than e0) IS in P!
  have hallP_w1 : ∀ e ∈ EQQ, w1 ∈ e → e ≠ m1 → e ≠ {w1, w2} → e ∈ P := by
    have hsub : insert m1 (insert {w1, w2} (P.filter fun e => w1 ∈ e)) ⊆ EQQ.filter fun e => w1 ∈ e :=
      insert_subset (mem_filter.mpr ⟨hMsub hm1M, hw1m1⟩)
        (insert_subset (mem_filter.mpr ⟨hw12E, mem_insert_self _ _⟩)
          (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩))
    have h1 : ({w1, w2} : Block13) ∉ P.filter fun e => w1 ∈ e := fun h => hw12nP (mem_filter.mp h).1
    have h2 : m1 ∉ insert ({w1, w2} : Block13) (P.filter fun e => w1 ∈ e) := fun h => by
      rcases mem_insert.mp h with rfl | h'; exact hw12nM hm1M; exact (mem_sdiff.mp (hPsub (mem_filter.mp h').1)).2 hm1M
    have heq : insert m1 (insert {w1, w2} (P.filter fun e => w1 ∈ e)) = EQQ.filter fun e => w1 ∈ e :=
      eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem h2, card_insert_of_notMem h1]; omega)
    intro e heE hw1e hne1 hne2
    have hmem : e ∈ insert m1 (insert {w1, w2} (P.filter fun e => w1 ∈ e)) := heq.symm ▸ mem_filter.mpr ⟨heE, hw1e⟩
    exact (mem_filter.mp ((mem_insert.mp ((mem_insert.mp hmem).resolve_left hne1)).resolve_left hne2)).1
  have hallP_w2 : ∀ e ∈ EQQ, w2 ∈ e → e ≠ {w1, w2} → e ∈ P := by
    have hsub : insert {w1, w2} (P.filter fun e => w2 ∈ e) ⊆ EQQ.filter fun e => w2 ∈ e :=
      insert_subset (mem_filter.mpr ⟨hw12E, mem_insert_of_mem (mem_singleton_self _)⟩)
        (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩)
    have h1 : ({w1, w2} : Block13) ∉ P.filter fun e => w2 ∈ e := fun h => hw12nP (mem_filter.mp h).1
    have heq : insert {w1, w2} (P.filter fun e => w2 ∈ e) = EQQ.filter fun e => w2 ∈ e :=
      eq_of_subset_of_card_le hsub (by rw [card_insert_of_notMem h1]; omega)
    intro e heE hw2e hne2
    have hmem : e ∈ insert {w1, w2} (P.filter fun e => w2 ∈ e) := heq.symm ▸ mem_filter.mpr ⟨heE, hw2e⟩
    exact (mem_filter.mp ((mem_insert.mp hmem).resolve_left hne2)).1
  -- Key inclusion consequences of free w1 ∪ free w2 = univ:
  have hcomp_w1 : ∀ c : Fin 7, c ∈ Forb7 w1 ∨ c ∈ used w1 → c ∈ free w2 := fun c hc => by
    have hnot1 : c ∉ free w1 := fun h => by
      rcases hc with hF | hU
      · exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hF
      · exact (mem_sdiff.mp h).2 hU
    exact (mem_union.mp (hfun_univ.symm ▸ mem_univ c)).resolve_left hnot1
  have hcomp_w2 : ∀ c : Fin 7, c ∈ Forb7 w2 ∨ c ∈ used w2 → c ∈ free w1 := fun c hc => by
    have hnot2 : c ∉ free w2 := fun h => by
      rcases hc with hF | hU
      · exact (mem_sdiff.mp (mem_sdiff.mp h).1).2 hF
      · exact (mem_sdiff.mp h).2 hU
    exact (mem_union.mp (hfun_univ.symm ▸ mem_univ c)).resolve_right hnot2
  -- Consequences of h_no_recol1 / h_no_recol2!
  have hnx_free : ∀ x, ({w1, x} : Block13) ∈ P →
      Disjoint (free w1) (free x) ∧ (free x).card ≤ 2 ∧
      (Forb7 w2 \ Forb7 x).card + 1 ≤ (P.filter fun e => x ∈ e).card := fun x hxP => by
    have hc_u1 : col {w1, x} ∈ used w1 := mem_image_of_mem col (mem_filter.mpr ⟨hxP, mem_insert_self _ _⟩)
    have hc_f2 : col {w1, x} ∈ free w2 := hcomp_w1 _ (Or.inr hc_u1)
    have hdj : Disjoint (free w1) (free x) := h_no_recol1 {w1, x} hxP x rfl hc_f2
    have hsub_f : free x ⊆ (free w2).erase (col {w1, x}) := fun c hc => by
      have hc2 : c ∈ free w2 := (mem_union.mp (hfun_univ.symm ▸ mem_univ c)).resolve_left (disjoint_right.mp hdj hc)
      have hne : c ≠ col {w1, x} := fun h => (mem_sdiff.mp hc).2 (h ▸ mem_image_of_mem col (mem_filter.mpr ⟨hxP, mem_insert_of_mem (mem_singleton_self _)⟩))
      exact mem_erase.mpr ⟨hne, hc2⟩
    have hf_le2 : (free x).card ≤ 2 := (card_le_card hsub_f).trans (by rw [card_erase_of_mem hc_f2, hfw2_eq3])
    have hsub_F : Forb7 w2 \ Forb7 x ⊆ (used x).erase (col {w1, x}) := fun c hc => by
      obtain ⟨hcF2, hcnFx⟩ := mem_sdiff.mp hc
      have hcf1 : c ∈ free w1 := hcomp_w2 c (Or.inl hcF2)
      have hcnfx : c ∉ free x := disjoint_left.mp hdj hcf1
      have hcux : c ∈ used x := by
        by_contra hnot; exact hcnfx (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnFx⟩, hnot⟩)
      have hne : c ≠ col {w1, x} := fun h => disjoint_left.mp hdj_f12 hcf1 (h ▸ hc_f2)
      exact mem_erase.mpr ⟨hne, hcux⟩
    have hcu_in : col {w1, x} ∈ used x := mem_image_of_mem col (mem_filter.mpr ⟨hxP, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hF_le := card_le_card hsub_F
    rw [card_erase_of_mem hcu_in, hused_card x] at hF_le
    have hpos : 1 ≤ (P.filter fun e => x ∈ e).card := card_pos.mpr ⟨{w1, x}, mem_filter.mpr ⟨hxP, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact ⟨hdj, hf_le2, by omega⟩
  have hny_free : ∀ y, ({w2, y} : Block13) ∈ P →
      Disjoint (free w2) (free y) ∧ (free y).card ≤ 3 ∧
      (Forb7 w1 \ Forb7 y).card + 1 ≤ (P.filter fun e => y ∈ e).card := fun y hyP => by
    have hc_u2 : col {w2, y} ∈ used w2 := mem_image_of_mem col (mem_filter.mpr ⟨hyP, mem_insert_self _ _⟩)
    have hc_f1 : col {w2, y} ∈ free w1 := hcomp_w2 _ (Or.inr hc_u2)
    have hdj : Disjoint (free w2) (free y) := h_no_recol2 {w2, y} hyP y rfl hc_f1
    have hsub_f : free y ⊆ (free w1).erase (col {w2, y}) := fun c hc => by
      have hc1 : c ∈ free w1 := (mem_union.mp (hfun_univ.symm ▸ mem_univ c)).resolve_right (disjoint_right.mp hdj hc)
      have hne : c ≠ col {w2, y} := fun h => (mem_sdiff.mp hc).2 (h ▸ mem_image_of_mem col (mem_filter.mpr ⟨hyP, mem_insert_of_mem (mem_singleton_self _)⟩))
      exact mem_erase.mpr ⟨hne, hc1⟩
    have hf_le3 : (free y).card ≤ 3 := (card_le_card hsub_f).trans (by rw [card_erase_of_mem hc_f1, hfw1_eq4])
    have hsub_F : Forb7 w1 \ Forb7 y ⊆ (used y).erase (col {w2, y}) := fun c hc => by
      obtain ⟨hcF1, hcnFy⟩ := mem_sdiff.mp hc
      have hcf2 : c ∈ free w2 := hcomp_w1 c (Or.inl hcF1)
      have hcnfy : c ∉ free y := disjoint_left.mp hdj hcf2
      have hcuy : c ∈ used y := by
        by_contra hnot; exact hcnfy (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hcnFy⟩, hnot⟩)
      have hne : c ≠ col {w2, y} := fun h => disjoint_left.mp hdj_f12 (h ▸ hc_f1) hcf2
      exact mem_erase.mpr ⟨hne, hcuy⟩
    have hcu_in : col {w2, y} ∈ used y := mem_image_of_mem col (mem_filter.mpr ⟨hyP, mem_insert_of_mem (mem_singleton_self _)⟩)
    have hF_le := card_le_card hsub_F
    rw [card_erase_of_mem hcu_in, hused_card y] at hF_le
    have hpos : 1 ≤ (P.filter fun e => y ∈ e).card := card_pos.mpr ⟨{w2, y}, mem_filter.mpr ⟨hyP, mem_insert_of_mem (mem_singleton_self _)⟩⟩
    exact ⟨hdj, hf_le3, by omega⟩
  -- M ∩ B7 = ∅ and M.card = 2!
  have hMB7_0 : (M ∩ B7).card = 0 :=
    k42_half2_M_B7_empty Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hQ6 EQQ Ext hEQQ2 hEQQsub
      hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card
      M hMsub hMmatch hB7_hits_q hM_max w1 w2 hw1W hw2W hw12 hw12E hw1VM hw2nVM hdw2_5 hdw2_noQ
  have hM2 : M.card = 2 :=
    k42_half2_M_card_eq2 Q W q₁ q₂ hq12 hq1W hq2W hQ_eq hQ6 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3
      hExt_lin hExt_disj_EQQ hcovQ Forb7 M hMsub hMmatch hM_max hMB7_0 w1 w2 hw1W hw2W hw12 hw12E
      hw1VM hw2nVM hdw1_5 hdw1_noQ hdw2_5 hdw2_noQ
  -- Unpack M = {m1, m2}, m1 = {w1, u1}, m2 = {a2, b2}, Q \ VM = {w2, z}!
  have h2M : 2 * M.card = VM.card := (k42_M_card_le3 Q hQ6 EQQ M hEQQ2 hEQQsub hMsub hMmatch).1
  have hVM_sub_Q : VM ⊆ Q := biUnion_subset.mpr fun m hm => hEQQsub m (hMsub hm)
  obtain ⟨m2, hm2_er⟩ := card_pos.mp (by rw [card_erase_of_mem hm1M, hM2]; omega : 0 < (M.erase m1).card)
  have hm2_ne1 : m2 ≠ m1 := (mem_erase.mp hm2_er).1
  have hm2M : m2 ∈ M := mem_of_mem_erase hm2_er
  have hMeq : M = {m1, m2} := (eq_of_subset_of_card_le (insert_subset hm1M (singleton_subset_iff.mpr hm2M))
    (by rw [card_pair hm2_ne1.symm, hM2])).symm
  obtain ⟨s1, t1, hst1, hm1st⟩ := card_eq_two.mp (hEQQ2 m1 (hMsub hm1M))
  have hex_u1 : ∃ u1, u1 ≠ w1 ∧ m1 = {w1, u1} := by
    rcases (by simpa [hm1st] using hw1m1 : w1 = s1 ∨ w1 = t1) with rfl | rfl
    · exact ⟨t1, hst1.symm, hm1st⟩
    · exact ⟨s1, hst1, hm1st.trans (pair_comm _ _)⟩
  obtain ⟨u1, hu1_ne1, hm1_eq⟩ := hex_u1
  obtain ⟨a2, b2, ha2b2, hm2_eq⟩ := card_eq_two.mp (hEQQ2 m2 (hMsub hm2M))
  have hu1VM : u1 ∈ VM := mem_biUnion.mpr ⟨m1, hm1M, hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have ha2VM : a2 ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2_eq ▸ mem_insert_self _ _⟩
  have hb2VM : b2 ∈ VM := mem_biUnion.mpr ⟨m2, hm2M, hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hu1Q : u1 ∈ Q := hVM_sub_Q hu1VM
  have ha2Q : a2 ∈ Q := hVM_sub_Q ha2VM
  have hb2Q : b2 ∈ Q := hVM_sub_Q hb2VM
  obtain ⟨z, hz_er⟩ := card_pos.mp (by rw [card_erase_of_mem (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩), card_sdiff_of_subset hVM_sub_Q, hQ6]; omega : 0 < ((Q \ VM).erase w2).card)
  have hz_ne_w2 : z ≠ w2 := (mem_erase.mp hz_er).1
  have hzQ : z ∈ Q := (mem_sdiff.mp (mem_of_mem_erase hz_er)).1
  have hznVM : z ∉ VM := (mem_sdiff.mp (mem_of_mem_erase hz_er)).2
  have hVM_eq4 : VM = {w1, u1, a2, b2} := by
    ext t; simp only [VM, hMeq, mem_biUnion, mem_insert, mem_singleton, id_eq]
    constructor
    · rintro ⟨m, rfl | rfl, htm⟩
      · rw [hm1_eq] at htm; rcases (by simpa using htm : t = w1 ∨ t = u1) with rfl | rfl; exact Or.inl rfl; exact Or.inr (Or.inl rfl)
      · rw [hm2_eq] at htm; rcases (by simpa using htm : t = a2 ∨ t = b2) with rfl | rfl; exact Or.inr (Or.inr (Or.inl rfl)); exact Or.inr (Or.inr (Or.inr rfl))
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨m1, Or.inl rfl, hm1_eq ▸ mem_insert_self _ _⟩
      · exact ⟨m1, Or.inl rfl, hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
      · exact ⟨m2, Or.inr rfl, hm2_eq ▸ mem_insert_self _ _⟩
      · exact ⟨m2, Or.inr rfl, hm2_eq ▸ mem_insert_of_mem (mem_singleton_self _)⟩
  have hQ_eq6 : Q = {w1, u1, a2, b2, w2, z} := by
    ext t
    by_cases htV : t ∈ VM
    · have h1 := hVM_sub_Q htV; rw [hVM_eq4] at htV
      simp only [mem_insert, mem_singleton] at htV ⊢; tauto
    · have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
        (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
        (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
      constructor
      · intro htQ; have : t ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨htQ, htV⟩
        simp only [mem_insert, mem_singleton] at this ⊢; tauto
      · intro ht; simp only [mem_insert, mem_singleton] at ht
        rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hw1Q
        · exact hu1Q
        · exact ha2Q
        · exact hb2Q
        · exact hw2Q
        · exact hzQ
  -- Pairwise distinctness among the 6 vertices {w1, u1, a2, b2, w2, z}
  have hdj12_m : Disjoint m1 m2 := hMmatch m1 hm1M m2 hm2M hm2_ne1.symm
  have hw1_na2 : w1 ≠ a2 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (hm2_eq ▸ h ▸ mem_insert_self _ _)
  have hw1_nb2 : w1 ≠ b2 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) (hm2_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hu1_na2 : u1 ≠ a2 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hm2_eq ▸ h ▸ mem_insert_self _ _)
  have hu1_nb2 : u1 ≠ b2 := fun h => disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) (hm2_eq ▸ h ▸ mem_insert_of_mem (mem_singleton_self _))
  have hw2_nu1 : w2 ≠ u1 := fun h => hw2nVM (h ▸ hu1VM)
  have hw2_na2 : w2 ≠ a2 := fun h => hw2nVM (h ▸ ha2VM)
  have hw2_nb2 : w2 ≠ b2 := fun h => hw2nVM (h ▸ hb2VM)
  have hz_nw1 : z ≠ w1 := fun h => hznVM (h ▸ hw1VM)
  have hz_nu1 : z ≠ u1 := fun h => hznVM (h ▸ hu1VM)
  have hz_na2 : z ≠ a2 := fun h => hznVM (h ▸ ha2VM)
  have hz_nb2 : z ≠ b2 := fun h => hznVM (h ▸ hb2VM)
  -- {w2, z} ∉ EQQ, {u1, z} ∉ EQQ, d(w2) + d(z) ≤ 4!
  have hw2z_notE : ({w2, z} : Block13) ∉ EQQ := fun hE => by
    obtain ⟨t, ht, htne, htVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
      {w2, z} hE w2 (mem_insert_self _ _) hw2nVM
    rcases (by simpa using ht : t = w2 ∨ t = z) with rfl | rfl; exact htne rfl; exact hznVM htVM
  have hu1z_notE : ({u1, z} : Block13) ∉ EQQ := fun hE => by
    have hd1 : Disjoint ({w1, w2} : Block13) {u1, z} := disjoint_left.mpr fun t h1 h2 => by
      rcases (by simpa using h1 : t = w1 ∨ t = w2) with rfl | rfl <;>
        rcases (by simpa using h2 : _ = u1 ∨ _ = z) with h | h
      · exact hu1_ne1 h.symm
      · exact hz_nw1 h.symm
      · exact hw2_nu1 h
      · exact hz_ne_w2 h.symm
    have hd2 : Disjoint ({w1, w2} : Block13) m2 := disjoint_left.mpr fun t h1 h2 => by
      rcases (by simpa using h1 : t = w1 ∨ t = w2) with rfl | rfl
      · exact disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_self _ _) h2
      · exact hw2nVM (mem_biUnion.mpr ⟨m2, hm2M, h2⟩)
    have hd3 : Disjoint ({u1, z} : Block13) m2 := disjoint_left.mpr fun t h1 h2 => by
      rcases (by simpa using h1 : t = u1 ∨ t = z) with rfl | rfl
      · exact disjoint_left.mp hdj12_m (hm1_eq ▸ mem_insert_of_mem (mem_singleton_self _)) h2
      · exact hznVM (mem_biUnion.mpr ⟨m2, hm2M, h2⟩)
    exact k42_half2_no_3matching Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
      {w1, w2} {u1, z} m2 hw12E hE (hMsub hm2M) hd1 hd2 hd3
  have hd_w2z_le4 : (EQQ.filter fun e => w2 ∈ e).card + (EQQ.filter fun e => z ∈ e).card ≤ 4 :=
    k42_half2_deg_w2_z_le4 Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max hM2 hMB7_0
      w2 z hz_ne_w2.symm hw2Q hzQ hw2nVM hznVM
  -- Helper: any non-edge {r, s} inside {u1, a2, b2, z} is covered by Ext \ (Ext(w1) ∪ Ext(w2))!
  have hdj_E12 : Disjoint (Ext.filter fun D => w1 ∈ D) (Ext.filter fun D => w2 ∈ D) :=
    disjoint_left.mpr fun D h1 h2 => hExt_disj_EQQ {w1, w2} hw12E D (mem_filter.mp h1).1
      (insert_subset (mem_filter.mp h1).2 (singleton_subset_iff.mpr (mem_filter.mp h2).2))
  have hcov_out12 : ∀ r ∈ Q, ∀ s ∈ Q, r ≠ s → r ≠ w1 → r ≠ w2 → s ≠ w1 → s ≠ w2 →
      ({r, s} : Block13) ∉ EQQ →
      ∃ D ∈ Ext \ ((Ext.filter fun D => w1 ∈ D) ∪ (Ext.filter fun D => w2 ∈ D)), r ∈ D ∧ s ∈ D := by
    intro r hrQ s hsQ hrs hr1 hr2 hs1 hs2 hnotE
    obtain ⟨D, hDE, hrD, hsD⟩ := (hcovQ r hrQ s hsQ hrs).resolve_left hnotE
    refine ⟨D, mem_sdiff.mpr ⟨hDE, fun hu => ?_⟩, hrD, hsD⟩
    rcases mem_union.mp hu with h1 | h2
    · have hw1D := (mem_filter.mp h1).2
      have hDeq : D = {w1, r, s} := (eq_of_subset_of_card_le
        (insert_subset hw1D (insert_subset hrD (singleton_subset_iff.mpr hsD)))
        (by rw [card_insert_of_notMem (by simp [hr1.symm, hs1.symm]), card_pair hrs, hExt3 D hDE])).symm
      have hsubQ : D ⊆ Q := by rw [hDeq]; exact insert_subset hw1Q (insert_subset hrQ (singleton_subset_iff.mpr hsQ))
      have hpos : 0 < (Ext.filter fun D' => w1 ∈ D' ∧ D' ⊆ Q).card := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, hw1D, hsubQ⟩⟩
      omega
    · have hw2D := (mem_filter.mp h2).2
      have hDeq : D = {w2, r, s} := (eq_of_subset_of_card_le
        (insert_subset hw2D (insert_subset hrD (singleton_subset_iff.mpr hsD)))
        (by rw [card_insert_of_notMem (by simp [hr2.symm, hs2.symm]), card_pair hrs, hExt3 D hDE])).symm
      have hsubQ : D ⊆ Q := by rw [hDeq]; exact insert_subset hw2Q (insert_subset hrQ (singleton_subset_iff.mpr hsQ))
      have hpos : 0 < (Ext.filter fun D' => w2 ∈ D' ∧ D' ⊆ Q).card := card_pos.mpr ⟨D, mem_filter.mpr ⟨hDE, hw2D, hsubQ⟩⟩
      omega
  -- Helper: degree of v ∈ Q in EQQ is bounded by number of vertices in Q.erase v adjacent to v!
  have hdeg_of_miss : ∀ v ∈ Q, ∀ S : Block13, S ⊆ Q.erase v → (∀ t ∈ S, ({v, t} : Block13) ∉ EQQ) →
      (EQQ.filter fun e => v ∈ e).card + S.card ≤ 5 := fun v hvQ S hSsub hSnot => by
    have hsub : EQQ.filter (fun e => v ∈ e) ⊆ ((Q.erase v) \ S).image fun t => ({v, t} : Block13) := fun e he => by
      obtain ⟨heE, hve⟩ := mem_filter.mp he
      obtain ⟨x, y, hxy, hexy⟩ := card_eq_two.mp (hEQQ2 e heE)
      have hex : ∃ t, t ≠ v ∧ e = {v, t} := by
        rcases (by simpa [hexy] using hve : v = x ∨ v = y) with rfl | rfl
        · exact ⟨y, hxy.symm, hexy⟩
        · exact ⟨x, hxy, hexy.trans (pair_comm _ _)⟩
      obtain ⟨t, htne, het⟩ := hex
      have htQ := hEQQsub e heE (het ▸ mem_insert_of_mem (mem_singleton_self _))
      exact mem_image.mpr ⟨t, mem_sdiff.mpr ⟨mem_erase.mpr ⟨htne, htQ⟩, fun htS => hSnot t htS (het ▸ heE)⟩, het.symm⟩
    have h1 := (card_le_card hsub).trans card_image_le
    rw [card_sdiff_of_subset hSsub, card_erase_of_mem hvQ, hQ6] at h1
    have hle5 : S.card ≤ 5 := (card_le_card hSsub).trans (by rw [card_erase_of_mem hvQ, hQ6])
    omega
  -- STEP A: nx ∩ W = ∅ (every P-neighbor of w1 is in {q₁, q₂})!
  have hnx_sub_q : ∀ x, ({w1, x} : Block13) ∈ P → x ∈ ({q₁, q₂} : Block13) := by
    intro x hxP
    have hxE : ({w1, x} : Block13) ∈ EQQ := (mem_sdiff.mp (hPsub hxP)).1
    have hxQ : x ∈ Q := hEQQsub _ hxE (mem_insert_of_mem (mem_singleton_self _))
    by_contra hnotq
    have hxW : x ∈ W := by
      rw [hQ_eq] at hxQ
      have ⟨hn1, hn2⟩ : x ≠ q₁ ∧ x ≠ q₂ := by simpa using hnotq
      simpa [hn1, hn2] using hxQ
    obtain ⟨_, hfx_le2, hF2x⟩ := hnx_free x hxP
    by_cases hxVM : x ∈ VM
    · have := hfree_card x; have := hdegP_VM x hxVM; have := hdW_tight x hxW; have := hForbW_card x hxW; omega
    · have hxz : x = z := by
        have hx_ne2 : x ≠ w2 := fun h => hw12nP (h ▸ hxP)
        have hQVM : Q \ VM = {w2, z} := (eq_of_subset_of_card_le
          (insert_subset (mem_sdiff.mpr ⟨hw2Q, hw2nVM⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨hzQ, hznVM⟩)))
          (by rw [card_pair hz_ne_w2.symm, card_sdiff_of_subset hVM_sub_Q, hQ6]; omega)).symm
        have : x ∈ ({w2, z} : Block13) := hQVM ▸ mem_sdiff.mpr ⟨hxQ, hxVM⟩
        exact (by simpa [hx_ne2] using this)
      subst hxz
      have h1 := card_sdiff_add_card_inter (Forb7 w2) (Forb7 x)
      have h2 := hinterW w2 hw2W x hxW hz_ne_w2.symm
      have h3 := hdegP_le x
      have h4 := hForbW_card w2 hw2W
      omega
  let ctx : K42H2 := ⟨Q, W, q₁, q₂, hq12, hq1Q, hq2Q, hq1W, hq2W, hQ_eq, hW4, EQQ, Ext, hEQQ2, hEQQsub, hExt_le6, hExt3, hExt_lin, hExt_disj_EQQ, hcovQ, hWhi_le2, Forb7, hForbW_card, hForbq1_card, hForbq2_card, hdW_tight, hdq1, hdq2, hinterW, hinter_qw1, hinter_qw2, M, hMsub, hMmatch, hB7_hits_q, hM_max, P, hPsub, col, hcol_d, hcol_p, w1, w2, hw1W, hw2W, hw12, he0_rem, hw1VM, hw2nVM, hQ6, hw1Q, hw2Q, hw12E, hw12nM, hw12nP, hused_card, hfree_card, hdegP_VM, hdegP_le, m1, hm1M, hw1m1, hdj_f12, hfw1_eq4, hfw2_eq3, hfun_univ, hdw1_5, hdw1_noQ, hdw2_5, hdw2_noQ, hdegP_w1_eq, hdegP_w2_eq, hallP_w1, hallP_w2, hcomp_w1, hcomp_w2, hnx_free, hny_free, hMB7_0, hM2, h2M, hVM_sub_Q, m2, hm2_ne1, hm2M, hMeq, u1, hu1_ne1, hm1_eq, a2, b2, ha2b2, hm2_eq, hu1VM, ha2VM, hb2VM, hu1Q, ha2Q, hb2Q, z, hz_ne_w2, hzQ, hznVM, hVM_eq4, hQ_eq6, hdj12_m, hw1_na2, hw1_nb2, hu1_na2, hu1_nb2, hw2_nu1, hw2_na2, hw2_nb2, hz_nw1, hz_nu1, hz_na2, hz_nb2, hw2z_notE, hu1z_notE, hd_w2z_le4, hdj_E12, hcov_out12, hdeg_of_miss, hnx_sub_q⟩
  have hnx_ne := k42_half2_stepB ctx
  have hny_ne := k42_half2_stepC ctx
  have hq12_VM := k42_half2_stepD ctx hnx_ne hny_ne
  exact k42_half2_stepE ctx hnx_ne hny_ne hq12_VM

set_option maxHeartbeats 2400000 in
/-- Half 2 of `k_4 = 2` Case 2: extend a proper `Fin 7`-coloring of `Eq \ M` to all of `EQQ \ M`. -/
lemma eqq_color_k4_2_case2_half2
    (Q W : Block13) (q₁ q₂ : Fin 13) (hq12 : q₁ ≠ q₂)
    (hq1Q : q₁ ∈ Q) (hq2Q : q₂ ∈ Q) (hq1W : q₁ ∉ W) (hq2W : q₂ ∉ W)
    (hQ_eq : Q = insert q₁ (insert q₂ W)) (hW4 : W.card = 4)
    (EQQ Ext : Finset Block13)
    (hEQQ2 : ∀ e ∈ EQQ, e.card = 2) (hEQQsub : ∀ e ∈ EQQ, e ⊆ Q)
    (hExt_le6 : Ext.card ≤ 6) (hExt3 : ∀ D ∈ Ext, D.card = 3)
    (hExt_lin : ∀ A ∈ Ext, ∀ B ∈ Ext, A ≠ B → (A ∩ B).card ≤ 1)
    (hExt_disj_EQQ : ∀ e ∈ EQQ, ∀ D ∈ Ext, ¬ e ⊆ D)
    (hcovQ : ∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → ({u, v} : Block13) ∈ EQQ ∨ ∃ D ∈ Ext, u ∈ D ∧ v ∈ D)
    (hWhi_le2 : (W.filter fun w => 2 ≤ ((EQQ.filter fun e => e ⊆ W).filter fun e => w ∈ e).card).card ≤ 2)
    (Forb7 : Fin 13 → Finset (Fin 7))
    (hForbW_card : ∀ w ∈ W, (Forb7 w).card = (Ext.filter fun D => w ∈ D).card)
    (hForbq1_card : (Forb7 q₁).card = 1 + (Ext.filter fun D => q₁ ∈ D).card)
    (hForbq2_card : (Forb7 q₂).card = 1 + (Ext.filter fun D => q₂ ∈ D).card)
    (hdW_tight : ∀ w ∈ W, (EQQ.filter fun e => w ∈ e).card +
      (Ext.filter fun D => w ∈ D).card + (Ext.filter fun D => w ∈ D ∧ D ⊆ Q).card ≤ 5)
    (hdq1 : (EQQ.filter fun e => q₁ ∈ e).card + (Forb7 q₁).card ≤ 6)
    (hdq2 : (EQQ.filter fun e => q₂ ∈ e).card + (Forb7 q₂).card ≤ 6)
    (hinterW : ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ ≠ w₂ → (Forb7 w₁ ∩ Forb7 w₂).card ≤ 1)
    (hinter_qw1 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, ({q, w} : Block13) ∈ EQQ → (Forb7 q ∩ Forb7 w).card ≤ 1)
    (hinter_qw2 : ∀ q ∈ ({q₁, q₂} : Block13), ∀ w ∈ W, (Forb7 q ∩ Forb7 w).card ≤ 2)
    (M : Finset Block13) (hMsub : M ⊆ EQQ)
    (hMmatch : ∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁ ≠ e₂ → Disjoint e₁ e₂)
    (hB7_hits_q : ∀ e ∈ EQQ, (k42List7 Forb7 e).card = 0 → (e ∩ {q₁, q₂}).Nonempty)
    (hM_max : ∀ M' ⊆ EQQ, (∀ e₁ ∈ M', ∀ e₂ ∈ M', e₁ ≠ e₂ → Disjoint e₁ e₂) →
      k42Score EQQ Forb7 q₁ q₂ M' ≤ k42Score EQQ Forb7 q₁ q₂ M)
    (col_Eq : Block13 → Fin 7)
    (hcol_Eq_d : ∀ e ∈ (EQQ.filter fun e => ¬ e ⊆ W) \ M, ∀ x ∈ e, col_Eq e ∉ Forb7 x)
    (hcol_Eq_p : ∀ e₁ ∈ (EQQ.filter fun e => ¬ e ⊆ W) \ M, ∀ e₂ ∈ (EQQ.filter fun e => ¬ e ⊆ W) \ M,
      e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col_Eq e₁ ≠ col_Eq e₂) :
    ∃ col : Block13 → Fin 7,
      (∀ e ∈ EQQ \ M, ∀ x ∈ e, col e ∉ Forb7 x) ∧
      (∀ e₁ ∈ EQQ \ M, ∀ e₂ ∈ EQQ \ M, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) := by
  let Eq_rem := (EQQ.filter fun e => ¬ e ⊆ W) \ M
  let Rem := EQQ \ M
  have hQ6 : Q.card = 6 := by
    rw [hQ_eq, card_insert_of_notMem (by simp [hq12, hq1W]), card_insert_of_notMem hq2W, hW4]
  suffices h : ∀ n : ℕ, ∀ P : Finset Block13,
      Eq_rem ⊆ P → P ⊆ Rem → (Rem \ P).card = n →
      (∃ col : Block13 → Fin 7,
        (∀ e ∈ P, ∀ x ∈ e, col e ∉ Forb7 x) ∧
        (∀ e₁ ∈ P, ∀ e₂ ∈ P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂)) →
      ∃ col : Block13 → Fin 7,
        (∀ e ∈ Rem, ∀ x ∈ e, col e ∉ Forb7 x) ∧
        (∀ e₁ ∈ Rem, ∀ e₂ ∈ Rem, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col e₁ ≠ col e₂) from
    h (Rem \ Eq_rem).card Eq_rem (Subset.refl _) (sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)) rfl
      ⟨col_Eq, hcol_Eq_d, hcol_Eq_p⟩
  intro n
  induction n with
  | zero =>
    intro P _ hPsub h0 ⟨col, hcd, hcp⟩
    have hPe : P = Rem := eq_of_subset_of_card_le hPsub (by rw [card_sdiff_of_subset hPsub] at h0; omega)
    rw [hPe] at hcd hcp; exact ⟨col, hcd, hcp⟩
  | succ n ih =>
    intro P hEqP hPsub hcard ⟨col, hcd, hcp⟩
    obtain ⟨e0, he0⟩ := card_pos.mp (by omega : 0 < (Rem \ P).card)
    have he0_rem : e0 ∈ Rem := (mem_sdiff.mp he0).1
    have he0_nP : e0 ∉ P := (mem_sdiff.mp he0).2
    have he0_E : e0 ∈ EQQ := (mem_sdiff.mp he0_rem).1
    have he0_W : e0 ⊆ W := by
      by_contra hnotW
      exact he0_nP (hEqP (mem_sdiff.mpr ⟨mem_filter.mpr ⟨he0_E, hnotW⟩, (mem_sdiff.mp he0_rem).2⟩))
    obtain ⟨u, v, huv, he0_uv⟩ := card_eq_two.mp (hEQQ2 e0 he0_E)
    have huW : u ∈ W := he0_W (he0_uv ▸ mem_insert_self _ _)
    have hvW : v ∈ W := he0_W (he0_uv ▸ mem_insert_of_mem (mem_singleton_self _))
    let used (z : Fin 13) : Finset (Fin 7) := (P.filter fun e => z ∈ e).image col
    let free (z : Fin 13) : Finset (Fin 7) := (Finset.univ \ Forb7 z) \ used z
    have hcard_ins : (Rem \ insert e0 P).card = n := by
      have hsub : insert e0 P ⊆ Rem := insert_subset he0_rem hPsub
      rw [card_sdiff_of_subset hsub, card_insert_of_notMem he0_nP]
      rw [card_sdiff_of_subset hPsub] at hcard; omega
    -- Try direct color for e0
    by_cases hdir : (free u ∩ free v).Nonempty
    · obtain ⟨c0, hc0⟩ := hdir
      have hc0u := (mem_inter.mp hc0).1; have hc0v := (mem_inter.mp hc0).2
      apply ih (insert e0 P) (hEqP.trans (subset_insert _ _)) (insert_subset he0_rem hPsub) hcard_ins
      refine ⟨fun e => if e = e0 then c0 else col e, fun e he z hze => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
      · dsimp only; by_cases heq : e = e0
        · rw [if_pos heq]; rw [heq, he0_uv] at hze
          rcases (by simpa using hze : z = u ∨ z = v) with rfl | rfl
          · exact (mem_sdiff.mp (mem_sdiff.mp hc0u).1).2
          · exact (mem_sdiff.mp (mem_sdiff.mp hc0v).1).2
        · rw [if_neg heq]; exact hcd e ((mem_insert.mp he).resolve_left heq) z hze
      · dsimp only
        have hne_c0 : ∀ e ∈ P, (e0 ∩ e).Nonempty → col e ≠ c0 := fun e heP ⟨z, hz⟩ heq => by
          have hz0 := (mem_inter.mp hz).1; rw [he0_uv] at hz0
          rcases (by simpa using hz0 : z = u ∨ z = v) with rfl | rfl
          · exact (mem_sdiff.mp hc0u).2 (heq ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hz).2⟩))
          · exact (mem_sdiff.mp hc0v).2 (heq ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hz).2⟩))
        by_cases h10 : e₁ = e0
        · have h20 : e₂ ≠ e0 := h10 ▸ hne.symm
          rw [if_pos h10, if_neg h20]; exact (hne_c0 e₂ ((mem_insert.mp h2).resolve_left h20) (h10 ▸ hint)).symm
        · by_cases h20 : e₂ = e0
          · rw [if_neg h10, if_pos h20]; exact hne_c0 e₁ ((mem_insert.mp h1).resolve_left h10) (by rw [inter_comm]; exact h20 ▸ hint)
          · rw [if_neg h10, if_neg h20]; exact hcp e₁ ((mem_insert.mp h1).resolve_left h10) e₂ ((mem_insert.mp h2).resolve_left h20) hne hint
    · -- Helper for 1-step recoloring at either endpoint a of e0 = {a, b}!
      have hrecol : ∀ a b : Fin 13, a ≠ b → e0 = {a, b} →
          (∃ e1 ∈ P, ∃ x, e1 = {a, x} ∧ col e1 ∈ free b ∧ (free a ∩ free x).Nonempty) →
          ∃ col' : Block13 → Fin 7,
            (∀ e ∈ insert e0 P, ∀ z ∈ e, col' e ∉ Forb7 z) ∧
            (∀ e₁ ∈ insert e0 P, ∀ e₂ ∈ insert e0 P, e₁ ≠ e₂ → (e₁ ∩ e₂).Nonempty → col' e₁ ≠ col' e₂) := by
        intro a b hab he0_ab ⟨e1, he1P, x, he1_eq, hce1_fb, c', hc'⟩
        have hc'a := (mem_inter.mp hc').1; have hc'x := (mem_inter.mp hc').2
        have hce1_ne : col e1 ≠ c' := fun h =>
          (mem_sdiff.mp hc'a).2 (h ▸ mem_image_of_mem col (mem_filter.mpr ⟨he1P, he1_eq ▸ mem_insert_self _ _⟩))
        have he1_ne0 : e1 ≠ e0 := fun h => he0_nP (h ▸ he1P)
        refine ⟨fun e => if e = e0 then col e1 else if e = e1 then c' else col e, fun e he z hze => ?_, fun e₁ h1 e₂ h2 hne hint => ?_⟩
        · dsimp only; split_ifs with h0 h1'
          · rw [h0, he0_ab] at hze
            rcases (by simpa using hze : z = a ∨ z = b) with rfl | rfl
            · exact hcd e1 he1P z (he1_eq ▸ mem_insert_self _ _)
            · exact (mem_sdiff.mp (mem_sdiff.mp hce1_fb).1).2
          · rw [h1', he1_eq] at hze
            rcases (by simpa using hze : z = a ∨ z = x) with rfl | rfl
            · exact (mem_sdiff.mp (mem_sdiff.mp hc'a).1).2
            · exact (mem_sdiff.mp (mem_sdiff.mp hc'x).1).2
          · exact hcd e ((mem_insert.mp he).resolve_left h0) z hze
        · dsimp only
          have hne_ce1 : ∀ e ∈ P, e ≠ e1 → (e0 ∩ e).Nonempty → col e ≠ col e1 := fun e heP hne1 ⟨z, hz⟩ heq => by
            have hz0 := (mem_inter.mp hz).1; rw [he0_ab] at hz0
            rcases (by simpa using hz0 : z = a ∨ z = b) with rfl | rfl
            · exact hcp e heP e1 he1P hne1 ⟨z, mem_inter.mpr ⟨(mem_inter.mp hz).2, he1_eq ▸ mem_insert_self _ _⟩⟩ heq
            · exact (mem_sdiff.mp hce1_fb).2 (heq ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hz).2⟩))
          have hne_c' : ∀ e ∈ P, (e1 ∩ e).Nonempty → col e ≠ c' := fun e heP ⟨z, hz⟩ heq => by
            have hz1 := (mem_inter.mp hz).1; rw [he1_eq] at hz1
            rcases (by simpa using hz1 : z = a ∨ z = x) with rfl | rfl
            · exact (mem_sdiff.mp hc'a).2 (heq ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hz).2⟩))
            · exact (mem_sdiff.mp hc'x).2 (heq ▸ mem_image_of_mem col (mem_filter.mpr ⟨heP, (mem_inter.mp hz).2⟩))
          by_cases h10 : e₁ = e0
          · have h20 : e₂ ≠ e0 := h10 ▸ hne.symm
            rw [if_pos h10, if_neg h20]
            by_cases h21 : e₂ = e1
            · rw [if_pos h21]; exact hce1_ne
            · rw [if_neg h21]; exact (hne_ce1 e₂ ((mem_insert.mp h2).resolve_left h20) h21 (h10 ▸ hint)).symm
          · by_cases h20 : e₂ = e0
            · rw [if_neg h10, if_pos h20]
              by_cases h11 : e₁ = e1
              · rw [if_pos h11]; exact hce1_ne.symm
              · rw [if_neg h11]; exact hne_ce1 e₁ ((mem_insert.mp h1).resolve_left h10) h11 (by rw [inter_comm]; exact h20 ▸ hint)
            · rw [if_neg h10, if_neg h20]
              by_cases h11 : e₁ = e1
              · have h21 : e₂ ≠ e1 := h11 ▸ hne.symm
                rw [if_pos h11, if_neg h21]; exact (hne_c' e₂ ((mem_insert.mp h2).resolve_left h20) (h11 ▸ hint)).symm
              · by_cases h21 : e₂ = e1
                · rw [if_neg h11, if_pos h21]; exact hne_c' e₁ ((mem_insert.mp h1).resolve_left h10) (by rw [inter_comm]; exact h21 ▸ hint)
                · rw [if_neg h11, if_neg h21]; exact hcp e₁ ((mem_insert.mp h1).resolve_left h10) e₂ ((mem_insert.mp h2).resolve_left h20) hne hint
      by_cases hr1 : ∃ e1 ∈ P, ∃ x, e1 = {u, x} ∧ col e1 ∈ free v ∧ (free u ∩ free x).Nonempty
      · exact ih (insert e0 P) (hEqP.trans (subset_insert _ _)) (insert_subset he0_rem hPsub) hcard_ins (hrecol u v huv he0_uv hr1)
      · by_cases hr2 : ∃ e1 ∈ P, ∃ y, e1 = {v, y} ∧ col e1 ∈ free u ∧ (free v ∩ free y).Nonempty
        · exact ih (insert e0 P) (hEqP.trans (subset_insert _ _)) (insert_subset he0_rem hPsub) hcard_ins (hrecol v u huv.symm (he0_uv.trans (pair_comm _ _)) hr2)
        · exfalso
          rw [not_nonempty_iff_eq_empty] at hdir
          push Not at hr1 hr2
          have hno1 : ∀ e ∈ P, ∀ x, e = {u, x} → col e ∈ free v → Disjoint (free u) (free x) := fun e he x h1 h2 =>
            disjoint_iff_inter_eq_empty.mpr (hr1 e he x h1 h2)
          have hno2 : ∀ e ∈ P, ∀ y, e = {v, y} → col e ∈ free u → Disjoint (free v) (free y) := fun e he y h1 h2 =>
            disjoint_iff_inter_eq_empty.mpr (hr2 e he y h1 h2)
          -- Determine which of u, v is in VM!
          by_cases huVM : u ∈ M.biUnion id
          · by_cases hvVM : v ∈ M.biUnion id
            · -- Both u, v ∈ VM ⇒ |free u| ≥ 4 and |free v| ≥ 4, impossible since free u ∩ free v = ∅!
              have hfree_ge4 : ∀ w ∈ W, w ∈ M.biUnion id → w ∈ e0 → 4 ≤ (free w).card := fun w hwW hwVM hwe0 => by
                obtain ⟨mw, hmwM, hwmw⟩ := mem_biUnion.mp hwVM
                have hsub : insert mw (insert e0 (P.filter fun e => w ∈ e)) ⊆ EQQ.filter fun e => w ∈ e :=
                  insert_subset (mem_filter.mpr ⟨hMsub hmwM, hwmw⟩)
                    (insert_subset (mem_filter.mpr ⟨he0_E, hwe0⟩)
                      (fun e he => mem_filter.mpr ⟨(mem_sdiff.mp (hPsub (mem_filter.mp he).1)).1, (mem_filter.mp he).2⟩))
                have h1 : e0 ∉ P.filter fun e => w ∈ e := fun h => he0_nP (mem_filter.mp h).1
                have h2 : mw ∉ insert e0 (P.filter fun e => w ∈ e) := fun h => by
                  rcases mem_insert.mp h with rfl | h'; exact (mem_sdiff.mp he0_rem).2 hmwM
                  exact (mem_sdiff.mp (hPsub (mem_filter.mp h').1)).2 hmwM
                have hdeg := card_le_card hsub; rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at hdeg
                have hu_le : (used w).card ≤ (P.filter fun e => w ∈ e).card := card_image_le
                have hcs := card_sdiff_add_card_inter (Finset.univ \ Forb7 w) (used w)
                have hci := card_le_card (inter_subset_right (s₁ := Finset.univ \ Forb7 w) (s₂ := used w))
                have hcu : (Finset.univ \ Forb7 w).card = 7 - (Forb7 w).card := by
                  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
                have hFw := hForbW_card w hwW; have hdw := hdW_tight w hwW
                dsimp only [free]; omega
              have hfu := hfree_ge4 u huW huVM (he0_uv ▸ mem_insert_self _ _)
              have hfv := hfree_ge4 v hvW hvVM (he0_uv ▸ mem_insert_of_mem (mem_singleton_self _))
              have hun := card_union_of_disjoint (disjoint_iff_inter_eq_empty.mpr hdir)
              have hle7 : (free u ∪ free v).card ≤ 7 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
              omega
            · exact k42_half2_stuck_false Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub
                hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card
                hdW_tight hdq1 hdq2 hinterW hinter_qw1 hinter_qw2 M hMsub hMmatch hB7_hits_q hM_max
                P hPsub col hcd hcp u v huW hvW huv (he0_uv ▸ he0) huVM hvVM hdir hno1 hno2
          · by_cases hvVM : v ∈ M.biUnion id
            · exact k42_half2_stuck_false Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub
                hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card
                hdW_tight hdq1 hdq2 hinterW hinter_qw1 hinter_qw2 M hMsub hMmatch hB7_hits_q hM_max
                P hPsub col hcd hcp v u hvW huW huv.symm ((he0_uv.trans (pair_comm _ _)) ▸ he0) hvVM huVM
                (by rw [inter_comm]; exact hdir) hno2 hno1
            · obtain ⟨t, ht, htne, htVM⟩ := k42_notVM_adj_VM Q q₁ q₂ hq12 hQ6 EQQ M hEQQ2 hEQQsub Forb7 hMsub hMmatch hM_max
                e0 he0_E u (he0_uv ▸ mem_insert_self _ _) huVM
              rw [he0_uv] at ht
              rcases (by simpa using ht : t = u ∨ t = v) with rfl | rfl
              · exact htne rfl
              · exact hvVM htVM

set_option maxHeartbeats 2400000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight hdq1 hdq2 hinterW q12 hinter_qw1 hinter_qw2 L7 sc M hMsub hMmatch hB7_hits_q hM_max R col_Eq hcol_Eq_d hcol_Eq_p
  exact eqq_color_k4_2_case2_half2 Q W q₁ q₂ hq12 hq1Q hq2Q hq1W hq2W hQ_eq hW4 EQQ Ext hEQQ2 hEQQsub hExt_le6 hExt3 hExt_lin hExt_disj_EQQ hcovQ hWhi_le2 Forb7 hForbW_card hForbq1_card hForbq2_card hdW_tight hdq1 hdq2 hinterW hinter_qw1 hinter_qw2 M hMsub hMmatch hB7_hits_q hM_max col_Eq hcol_Eq_d hcol_Eq_p

end
