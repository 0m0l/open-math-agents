import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1

namespace E19Univ

open Finset
open scoped Classical


def colorSupp {L3 : Finset (Finset (Fin 13))} {k : ℕ} (c3 : ↑L3 → Fin k) (c : Fin k) : (Finset (Fin 13)) :=
  (L3.attach.filter fun A => c3 A = c).biUnion fun A => A.1

lemma mem_colorSupp {L3 : Finset (Finset (Fin 13))} {k : ℕ} {c3 : ↑L3 → Fin k} {c : Fin k} {u : Fin 13} :
    u ∈ colorSupp c3 c ↔ ∃ A : ↑L3, c3 A = c ∧ u ∈ A.1 := by
  simp only [colorSupp, mem_biUnion, mem_filter, mem_attach, true_and]

end E19Univ

namespace E19NoK7

open Finset E19Univ
open scoped Classical

/-- `Ind3Free` hit lower bound: if `H ⊆ L_3` has no 3 pairwise disjoint blocks, `A, B ∈ H` are
disjoint, and `v ∉ A ∪ B`, then every block in `H` through `v` hits `A ∪ B` in a distinct point,
so `avail(v, A ∪ B) ≥ d_2(v) + d_{3,H}(v) - (A ∪ B).card`. -/
lemma ind3free_avail_lb (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (H : Finset (Finset (Fin 13))) (hHL : H ⊆ L.filter fun b => 3 ≤ b.card)
    (hInd3Free : ¬ ∃ A ∈ H, ∃ B ∈ H, ∃ C ∈ H, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (A B : (Finset (Fin 13))) (hAH : A ∈ H) (hBH : B ∈ H) (hAB : Disjoint A B)
    (v : Fin 13) (hvnot : v ∉ A ∪ B) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card + (H.filter fun b => v ∈ b).card - (A ∪ B).card ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (A ∪ B)).card := by
  let S := A ∪ B
  let L2v := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Hit2 := L2v.filter fun e => ¬ Disjoint e S
  have hpart := card_filter_add_card_filter_not (s := L2v) (p := fun e => Disjoint e S)
  -- Each e ∈ Hit2 corresponds injectively to a vertex u ∈ S with {v, u} = e
  let S2 : (Finset (Fin 13)) := S.filter fun u => {v, u} ∈ L2v
  have hHit2_le : Hit2.card ≤ S2.card := by
    have hex : ∀ e ∈ Hit2, ∃ u ∈ S2, e = {v, u} := fun e he => by
      have heL2 := (mem_filter.mp he).1
      have hnd := (mem_filter.mp he).2
      obtain ⟨u, hu⟩ := Finset.not_disjoint_iff.mp hnd
      have hv_e := (mem_filter.mp heL2).2.2
      have he2 := (mem_filter.mp heL2).2.1
      have hne : v ≠ u := fun h => hvnot (h ▸ hu.2)
      have heq : e = {v, u} := (eq_of_subset_of_card_le
        (insert_subset hv_e (singleton_subset_iff.mpr hu.1)) (by rw [card_pair hne, he2])).symm
      exact ⟨u, mem_filter.mpr ⟨hu.2, heq ▸ heL2⟩, heq⟩
    refine card_le_card_of_injOn (fun e => if h : e ∈ Hit2 then (hex e h).choose else v)
      (fun e he => by
        have he' : e ∈ Hit2 := mem_coe.mp he
        simp only [dif_pos he']; exact mem_coe.mpr (hex e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Hit2 := mem_coe.mp h1; have h2' : e2 ∈ Hit2 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        rw [(hex e1 h1').choose_spec.2, (hex e2 h2').choose_spec.2, heq])
  -- Each block C ∈ H with v ∈ C hits S in ≥ 1 point u ∈ S \ S2, and distinct blocks hit distinct points!
  let Hv := H.filter fun C => v ∈ C
  have hHv_hit : ∀ C ∈ Hv, ∃ u ∈ S \ S2, u ∈ C := fun C hC => by
    have hCH := (mem_filter.mp hC).1; have hvC := (mem_filter.mp hC).2
    have hnd : ¬ Disjoint C S := fun hd => by
      have hdA : Disjoint A C := (disjoint_union_right.mp hd).1.symm
      have hdB : Disjoint B C := (disjoint_union_right.mp hd).2.symm
      exact hInd3Free ⟨A, hAH, B, hBH, C, hCH, hAB, hdA, hdB⟩
    obtain ⟨u, huC, huS⟩ := Finset.not_disjoint_iff.mp hnd
    have hu_notS2 : u ∉ S2 := fun hu2 => by
      have hvuL2 := (mem_filter.mp hu2).2
      have hvuL := (mem_filter.mp hvuL2).1
      have hCL := (mem_filter.mp (hHL hCH)).1
      have hC3 := (mem_filter.mp (hHL hCH)).2
      have hne : v ≠ u := fun h => hvnot (h ▸ huS)
      have hneB : ({v, u} : (Finset (Fin 13))) ≠ C := fun h => by
        have hc := congrArg Finset.card h; rw [card_pair hne] at hc; omega
      have hsub : ({v, u} : (Finset (Fin 13))) ⊆ ({v, u} : (Finset (Fin 13))) ∩ C :=
        insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hvC⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_insert_of_mem (mem_singleton_self _), huC⟩))
      have hle := (card_le_card hsub).trans (hlin _ hvuL _ hCL hneB)
      rw [card_pair hne] at hle; omega
    exact ⟨u, mem_sdiff.mpr ⟨huS, hu_notS2⟩, huC⟩
  have hHv_le : Hv.card ≤ (S \ S2).card := by
    refine card_le_card_of_injOn (fun C => if h : C ∈ Hv then (hHv_hit C h).choose else v)
      (fun C hC => by
        have hC' : C ∈ Hv := mem_coe.mp hC
        simp only [dif_pos hC']; exact mem_coe.mpr (hHv_hit C hC').choose_spec.1)
      (fun C1 h1 C2 h2 heq => by
        have h1' : C1 ∈ Hv := mem_coe.mp h1; have h2' : C2 ∈ Hv := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        by_contra hne
        let u := (hHv_hit C1 h1').choose
        have hu1 : u ∈ C1 := (hHv_hit C1 h1').choose_spec.2
        have hu2 : u ∈ C2 := by
          have : u = (hHv_hit C2 h2').choose := heq
          rw [this]; exact (hHv_hit C2 h2').choose_spec.2
        have huS : u ∈ S := (mem_sdiff.mp (hHv_hit C1 h1').choose_spec.1).1
        have hvu : v ≠ u := fun h => hvnot (h ▸ huS)
        have hsub : ({v, u} : (Finset (Fin 13))) ⊆ C1 ∩ C2 :=
          insert_subset (mem_inter.mpr ⟨(mem_filter.mp h1').2, (mem_filter.mp h2').2⟩)
            (singleton_subset_iff.mpr (mem_inter.mpr ⟨hu1, hu2⟩))
        have hle := (card_le_card hsub).trans
          (hlin C1 (mem_filter.mp (hHL (mem_filter.mp h1').1)).1 C2 (mem_filter.mp (hHL (mem_filter.mp h2').1)).1 hne)
        rw [card_pair hvu] at hle; omega)
  have hS_split := card_sdiff_add_card_inter S S2
  have hS2_sub : S ∩ S2 = S2 := inter_eq_right.mpr (filter_subset _ _)
  rw [hS2_sub] at hS_split
  dsimp only [L2v, Hit2, Hv, S] at hpart hHit2_le hHv_le hS_split
  omega

/-- Generic no-hit `avail` lower bound: for any `S : (Finset (Fin 13))` with `v ∉ S`,
`avail(v, S) ≥ d_2(v) - S.card`. -/
lemma avail_lb_nohit (L : Finset (Finset (Fin 13))) (S : (Finset (Fin 13))) (v : Fin 13) (hvnot : v ∉ S) :
    (L.filter fun e => e.card = 2 ∧ v ∈ e).card - S.card ≤
    ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e S).card := by
  let L2v := L.filter fun e => e.card = 2 ∧ v ∈ e
  let Hit2 := L2v.filter fun e => ¬ Disjoint e S
  have hpart := card_filter_add_card_filter_not (s := L2v) (p := fun e => Disjoint e S)
  have hex : ∀ e ∈ Hit2, ∃ u ∈ S, e = {v, u} := fun e he => by
    have heL2 := (mem_filter.mp he).1
    obtain ⟨u, hu⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp he).2
    have hne : v ≠ u := fun h => hvnot (h ▸ hu.2)
    exact ⟨u, hu.2, (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp heL2).2.2 (singleton_subset_iff.mpr hu.1))
      (by rw [card_pair hne, (mem_filter.mp heL2).2.1])).symm⟩
  have hHit_le : Hit2.card ≤ S.card :=
    card_le_card_of_injOn (fun e => if h : e ∈ Hit2 then (hex e h).choose else v)
      (fun e he => by
        have he' : e ∈ Hit2 := mem_coe.mp he
        simp only [dif_pos he']; exact mem_coe.mpr (hex e he').choose_spec.1)
      (fun e1 h1 e2 h2 heq => by
        have h1' : e1 ∈ Hit2 := mem_coe.mp h1; have h2' : e2 ∈ Hit2 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        rw [(hex e1 h1').choose_spec.2, (hex e2 h2').choose_spec.2, heq])
  dsimp only [L2v, Hit2] at hpart hHit_le
  omega

/-- Rebalance any proper `k`-coloring of `L_3` with all color classes of size `≤ 2` (when `k ≤ |L_3|`)
so that every color class has size `1` or `2` (no empty color classes). -/
lemma rebalance_no_empty {k : ℕ} (L3 : Finset (Finset (Fin 13))) (hk_le : k ≤ L3.card)
    (c0 : ↑L3 → Fin k)
    (hprop0 : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c0 A ≠ c0 B)
    (hle2 : ∀ c : Fin k, (L3.filter fun b => ∃ hb : b ∈ L3, c0 ⟨b, hb⟩ = c).card ≤ 2) :
    ∃ c3 : ↑L3 → Fin k,
      (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ c : Fin k, 1 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card) ∧
      (∀ c : Fin k, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2) := by
  let cnt (c : ↑L3 → Fin k) (col : Fin k) : ℕ := (L3.filter fun b => ∃ hb : b ∈ L3, c ⟨b, hb⟩ = col).card
  let Valid (c : ↑L3 → Fin k) : Prop :=
    (∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) ∧ (∀ col : Fin k, cnt c col ≤ 2)
  let empties (c : ↑L3 → Fin k) : ℕ := (Finset.univ.filter fun col : Fin k => cnt c col = 0).card
  have hex : ∃ m, ∃ c, Valid c ∧ empties c = m := ⟨empties c0, c0, ⟨hprop0, hle2⟩, rfl⟩
  obtain ⟨c3, ⟨hprop, hc_le2⟩, hemp_min⟩ := Nat.find_spec hex
  have hemp0 : empties c3 = 0 := by
    by_contra hpos
    have hne : (Finset.univ.filter fun col : Fin k => cnt c3 col = 0).Nonempty :=
      card_pos.mp (by dsimp only [empties] at hpos; omega)
    obtain ⟨c_emp, hc_emp⟩ := hne
    have h0 : cnt c3 c_emp = 0 := (mem_filter.mp hc_emp).2
    have hsum : ∑ col : Fin k, cnt c3 col = L3.card := by
      rw [← card_biUnion]
      · congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, hb⟩, hb, hb, rfl⟩⟩
      · intro a _ b _ hne'; exact disjoint_left.mpr fun x h1 h2 => by
          obtain ⟨h1L, _, h1c⟩ := mem_filter.mp h1; obtain ⟨_, _, h2c⟩ := mem_filter.mp h2
          exact hne' (h1c.symm.trans h2c)
    have hex2 : ∃ c_big : Fin k, cnt c3 c_big = 2 := by
      by_contra hno2; push Not at hno2
      have hle1 : ∀ col : Fin k, col ≠ c_emp → cnt c3 col ≤ 1 := fun col _ => by
        have := hc_le2 col; have := hno2 col; omega
      have hsum_le : ∑ col : Fin k, cnt c3 col ≤ k - 1 := by
        rw [← add_sum_erase Finset.univ (cnt c3) (mem_univ c_emp), h0, zero_add]
        calc ∑ col ∈ Finset.univ.erase c_emp, cnt c3 col
            ≤ ∑ _col ∈ Finset.univ.erase c_emp, 1 := sum_le_sum fun col hcol => hle1 col (mem_erase.mp hcol).1
          _ = (Finset.univ.erase c_emp).card := by simp
          _ = k - 1 := by rw [card_erase_of_mem (mem_univ c_emp), card_univ, Fintype.card_fin]
      have hk1 : 1 ≤ k := by
        have := card_pos.mpr ⟨c_emp, mem_univ c_emp⟩; simp at this; exact this
      omega
    obtain ⟨c_big, hc_big2⟩ := hex2
    have hne_be : c_big ≠ c_emp := fun h => by rw [h, h0] at hc_big2; omega
    obtain ⟨b0, hb0⟩ := card_pos.mp (show 0 < cnt c3 c_big by omega)
    have hb0L : b0 ∈ L3 := (mem_filter.mp hb0).1
    have hb0c : c3 ⟨b0, hb0L⟩ = c_big := (mem_filter.mp hb0).2.choose_spec
    let c3' : ↑L3 → Fin k := fun A => if A.1 = b0 then c_emp else c3 A
    have hprop' : ∀ A B : ↑L3, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := fun A B hAB hint => by
      dsimp only [c3']; split_ifs with hA hB hB'
      · exact absurd (Subtype.ext (hA.trans hB.symm)) hAB
      · intro heq
        have hB_emp : B.1 ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c_emp) :=
          mem_filter.mpr ⟨B.2, B.2, heq.symm⟩
        have := card_pos.mpr ⟨B.1, hB_emp⟩; dsimp only [cnt] at h0; omega
      · intro heq
        have hA_emp : A.1 ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c_emp) :=
          mem_filter.mpr ⟨A.2, A.2, heq⟩
        have := card_pos.mpr ⟨A.1, hA_emp⟩; dsimp only [cnt] at h0; omega
      · exact hprop A B hAB hint
    have hcnt_emp : cnt c3' c_emp = 1 := by
      have heq : (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c_emp) = {b0} := by
        ext b; simp only [mem_filter, mem_singleton, c3']
        constructor
        · rintro ⟨hbL, _, hbc⟩; split_ifs at hbc with hbb0
          · exact hbb0
          · have : b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c_emp) := mem_filter.mpr ⟨hbL, hbL, hbc⟩
            have := card_pos.mpr ⟨b, this⟩; dsimp only [cnt] at h0; omega
        · rintro rfl; exact ⟨hb0L, hb0L, by rw [if_pos rfl]⟩
      dsimp only [cnt]; rw [heq, card_singleton]
    have hcnt_big : cnt c3' c_big = 1 := by
      have heq : (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c_big) =
          (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c_big).erase b0 := by
        ext b; simp only [mem_filter, mem_erase, c3']
        constructor
        · rintro ⟨hbL, _, hbc⟩; split_ifs at hbc with hbb0
          · exact absurd hbc.symm hne_be
          · exact ⟨hbb0, hbL, hbL, hbc⟩
        · rintro ⟨hbb0, hbL, _, hbc⟩; exact ⟨hbL, hbL, by rw [if_neg hbb0]; exact hbc⟩
      dsimp only [cnt]; rw [heq, card_erase_of_mem hb0]; dsimp only [cnt] at hc_big2; omega
    have hcnt_oth : ∀ col : Fin k, col ≠ c_emp → col ≠ c_big → cnt c3' col = cnt c3 col := fun col h1 h2 => by
      dsimp only [cnt]; congr 1; ext b; simp only [mem_filter, c3']
      constructor
      · rintro ⟨hbL, _, hbc⟩; split_ifs at hbc with hbb0
        · exact absurd hbc.symm h1
        · exact ⟨hbL, hbL, hbc⟩
      · rintro ⟨hbL, _, hbc⟩
        have hbb0 : b ≠ b0 := fun h => by subst h; exact h2 (hbc.symm.trans hb0c)
        exact ⟨hbL, hbL, by rw [if_neg hbb0]; exact hbc⟩
    have hc'_le2 : ∀ col : Fin k, cnt c3' col ≤ 2 := fun col => by
      by_cases h1 : col = c_emp
      · subst h1; omega
      · by_cases h2 : col = c_big
        · subst h2; omega
        · rw [hcnt_oth col h1 h2]; exact hc_le2 col
    have hemp_lt : empties c3' < empties c3 := by
      have hsub : (Finset.univ.filter fun col : Fin k => cnt c3' col = 0) =
          (Finset.univ.filter fun col : Fin k => cnt c3 col = 0).erase c_emp := by
        ext col; simp only [mem_filter, mem_univ, true_and, mem_erase]
        by_cases h1 : col = c_emp
        · subst h1; simp [hcnt_emp]
        · by_cases h2 : col = c_big
          · subst h2; simp [hcnt_big, hc_big2]
          · simp [h1, hcnt_oth col h1 h2]
      dsimp only [empties]; rw [hsub, card_erase_of_mem hc_emp]
      have := card_pos.mpr ⟨c_emp, hc_emp⟩; omega
    have hle := Nat.find_min' hex ⟨c3', ⟨hprop', hc'_le2⟩, rfl⟩
    omega
  refine ⟨c3, hprop, fun col => ?_, hc_le2⟩
  by_contra hlt
  have h0 : cnt c3 col = 0 := by dsimp only [cnt]; omega
  have : 0 < empties c3 := card_pos.mpr ⟨col, mem_filter.mpr ⟨mem_univ col, h0⟩⟩
  omega

end E19NoK7

namespace E19K6Dec

/-- Fast zero-allocation `Nat` universal quantifier for kernel `rfl` verification. -/
def allN : ℕ → (ℕ → Bool) → Bool
  | 0, _ => true
  | n + 1, f => f n && allN n f

lemma allN_true_iff (n : ℕ) (f : ℕ → Bool) :
    allN n f = true ↔ ∀ i : ℕ, i < n → f i = true := by
  induction n with
  | zero => simp [allN]
  | succ k ih =>
    simp only [allN, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hlt⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      · exact hlt i h
      · exact hk
    · intro h; exact ⟨h k (Nat.lt_succ_self k), fun i hi => h i (Nat.lt_succ_of_lt hi)⟩

def all6 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5
def all8 (f : ℕ → Bool) : Bool := f 0 && f 1 && f 2 && f 3 && f 4 && f 5 && f 6 && f 7

lemma all6_true_iff (f : ℕ → Bool) : all6 f = true ↔ ∀ i : ℕ, i < 6 → f i = true := by
  simp only [all6, Bool.and_eq_true]; constructor
  · rintro ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ i hi; interval_cases i <;> assumption
  · intro h; exact ⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩, h 5 (by omega)⟩

lemma all8_true_iff (f : ℕ → Bool) : all8 f = true ↔ ∀ i : ℕ, i < 8 → f i = true := by
  simp only [all8, Bool.and_eq_true]; constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ i hi; interval_cases i <;> assumption
  · intro h; exact ⟨⟨⟨⟨⟨⟨⟨h 0 (by omega), h 1 (by omega)⟩, h 2 (by omega)⟩, h 3 (by omega)⟩, h 4 (by omega)⟩, h 5 (by omega)⟩, h 6 (by omega)⟩, h 7 (by omega)⟩

def k6ProfL3 (p : ℕ) : ℕ :=
  if Nat.blt p 2 then 12 else if Nat.blt p 6 then 11 else if Nat.blt p 11 then 10 else 9

def k6ProfW (p c : ℕ) : ℕ := (if Nat.blt p 8 then (if Nat.blt p 4 then (if Nat.blt p 2 then (if Nat.blt p 1 then (if Nat.blt c 3 then (if Nat.beq c 0 then 8 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 6)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 7 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 6))) else (if Nat.blt p 3 then (if Nat.blt c 3 then (if Nat.beq c 0 then 8 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 7 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 3)))) else (if Nat.blt p 6 then (if Nat.blt p 5 then (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 6 else 4))) else (if Nat.blt p 7 then (if Nat.blt c 3 then (if Nat.beq c 0 then 8 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 7 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 3 else 3))))) else (if Nat.blt p 12 then (if Nat.blt p 10 then (if Nat.blt p 9 then (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 4 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 4 else 3))) else (if Nat.blt p 11 then (if Nat.blt c 3 then (if Nat.beq c 0 then 6 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 8 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)))) else (if Nat.blt p 14 then (if Nat.blt p 13 then (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 7 else 6) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 3 else 3))) else (if Nat.blt p 15 then (if Nat.blt c 3 then (if Nat.beq c 0 then 7 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 6 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4))))))
def k6ProfCB1 (p : ℕ) : ℕ := (if Nat.blt p 8 then (if Nat.blt p 4 then (if Nat.blt p 2 then (if Nat.blt p 1 then 0 else 0) else (if Nat.blt p 3 then 0 else 0)) else (if Nat.blt p 6 then (if Nat.blt p 5 then 0 else 5) else (if Nat.blt p 7 then 0 else 0))) else (if Nat.blt p 12 then (if Nat.blt p 10 then (if Nat.blt p 9 then 0 else 4) else (if Nat.blt p 11 then 4 else 0)) else (if Nat.blt p 14 then (if Nat.blt p 13 then 0 else 0) else (if Nat.blt p 15 then 3 else 4))))
def k6ProfCB2 (p : ℕ) : ℕ := (if Nat.blt p 8 then (if Nat.blt p 4 then (if Nat.blt p 2 then (if Nat.blt p 1 then 0 else 1) else (if Nat.blt p 3 then 0 else 1)) else (if Nat.blt p 6 then (if Nat.blt p 5 then 5 else 0) else (if Nat.blt p 7 then 0 else 1))) else (if Nat.blt p 12 then (if Nat.blt p 10 then (if Nat.blt p 9 then 4 else 0) else (if Nat.blt p 11 then 5 else 0)) else (if Nat.blt p 14 then (if Nat.blt p 13 then 1 else 3) else (if Nat.blt p 15 then 0 else 5))))

def k6VTypeD2 (t : ℕ) : ℕ := if Nat.beq t 0 then 12 else if Nat.blt t 3 then 10 else if Nat.blt t 6 then 9 else 8
def k6VTypeD3 (t : ℕ) : ℕ := if Nat.beq t 0 then 0 else if Nat.blt t 6 then 1 else 2
def k6VTypeD4 (t : ℕ) : ℕ := if Nat.ble 3 t && Nat.blt t 6 then 1 else 0
def k6VTypeNd (t : ℕ) : ℕ := if Nat.beq t 0 then 5 else if Nat.beq t 1 then 4 else if Nat.blt t 4 then 3 else if Nat.blt t 7 then 2 else 1
def k6K3 (w : ℕ) : ℕ := if Nat.beq w 6 then 2 else if Nat.beq w 3 || Nat.beq w 7 then 1 else 0
def k6OutCap (p : ℕ) : ℕ := if Nat.beq (k6ProfW p 0) 8 then 5 else 6

def k6ScVal (d2 d3 nd wc rb : ℕ) : ℕ :=
  (if Nat.ble 6 wc then d2 + d3 - wc else d2 - wc) - (if Nat.ble (nd - 1) rb then nd - 1 else rb)

def k6ScP0 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 2)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 2))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 2)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))))
def k6ScP1 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 2)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 2))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 2)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else 3) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))))
def k6ScP2 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 5)))))
def k6ScP3 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 5)))))
def k6ScP4 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 3))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 2) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 3)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4))) else (if Nat.beq t 6 then 3 else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))))
def k6ScP5 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 2 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 3))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 2 else 3)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4))) else (if Nat.beq t 6 then 3 else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))))
def k6ScP6 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP7 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP8 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 3 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 2) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 3 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 5)))))
def k6ScP9 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 3 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 3 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 5)))))
def k6ScP10 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 6 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 2) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 3 else 3)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 3 else 3)) else 4)))
def k6ScP11 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 2 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP12 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 2 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP13 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 2) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP14 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 3 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 5 else 5)))))
def k6ScP15 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 6 else if Nat.beq c 1 then 5 else 4) else (if Nat.beq c 3 then 6 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 3 else 3))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 4 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 2) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 3 else 3)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 4 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 4 else 4))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 3 else 3) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 3 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 4 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 4 else 4)))))
def k6ScLo (p : ℕ) : ℕ → ℕ → ℕ := (if Nat.blt p 8 then (if Nat.blt p 4 then (if Nat.blt p 2 then (if Nat.blt p 1 then k6ScP0 else k6ScP1) else (if Nat.blt p 3 then k6ScP2 else k6ScP3)) else (if Nat.blt p 6 then (if Nat.blt p 5 then k6ScP4 else k6ScP5) else (if Nat.blt p 7 then k6ScP6 else k6ScP7))) else (if Nat.blt p 12 then (if Nat.blt p 10 then (if Nat.blt p 9 then k6ScP8 else k6ScP9) else (if Nat.blt p 11 then k6ScP10 else k6ScP11)) else (if Nat.blt p 14 then (if Nat.blt p 13 then k6ScP12 else k6ScP13) else (if Nat.blt p 15 then k6ScP14 else k6ScP15))))

def k6ScLoFormula (p t c : ℕ) : ℕ :=
  let wc := k6ProfW p c
  let ok := fun j => if Nat.blt c j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0
  let afterOk := ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5
  let rbMax :=
    if Nat.beq t 3 || Nat.beq t 4 then (if Nat.blt (k6ProfCB2 p) c then c - 1 else c)
    else if Nat.beq t 5 then (if Nat.blt (k6ProfCB1 p) c then c - 1 else c)
    else if Nat.beq t 1 || Nat.beq t 2 then c - (1 - afterOk)
    else if Nat.beq t 6 || Nat.beq t 7 then c - (2 - afterOk)
    else c
  k6ScVal (k6VTypeD2 t) (k6VTypeD3 t) (k6VTypeNd t) wc rbMax

lemma k6ScLo_eq_formula : allN 16 (fun p => all8 fun t => all6 fun c => Nat.beq (k6ScLo p t c) (k6ScLoFormula p t c)) = true := rfl

def k6TblId (p sid n1 : ℕ) : ℕ := (if Nat.blt p 8 then (if Nat.blt p 4 then (if Nat.blt p 2 then (if Nat.blt p 1 then 0 else 1) else (if Nat.blt p 3 then 2 else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 3 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 4 else (if Nat.blt n1 2 then 5 else 6)) else (if Nat.blt n1 4 then 7 else (if Nat.blt n1 5 then 0 else 0)))) else (if Nat.blt sid 3 then 8 else 9)))) else (if Nat.blt p 6 then (if Nat.blt p 5 then (if Nat.blt sid 2 then (if Nat.blt sid 1 then 10 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 11 else (if Nat.blt n1 2 then 12 else 13)) else (if Nat.blt n1 4 then 14 else (if Nat.blt n1 5 then 0 else 0)))) else (if Nat.blt sid 3 then 15 else 16)) else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 17 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 18 else (if Nat.blt n1 2 then 19 else 20)) else (if Nat.blt n1 4 then 21 else (if Nat.blt n1 5 then 0 else 0)))) else (if Nat.blt sid 3 then 22 else 23))) else (if Nat.blt p 7 then 24 else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 25 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 26 else (if Nat.blt n1 2 then 27 else 28)) else (if Nat.blt n1 4 then 29 else (if Nat.blt n1 5 then 0 else 0)))) else (if Nat.blt sid 3 then 30 else 31))))) else (if Nat.blt p 12 then (if Nat.blt p 10 then (if Nat.blt p 9 then (if Nat.blt sid 2 then (if Nat.blt sid 1 then 32 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 33 else (if Nat.blt n1 2 then 34 else 35)) else (if Nat.blt n1 4 then 36 else (if Nat.blt n1 5 then 37 else 0)))) else (if Nat.blt sid 3 then 38 else 39)) else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 40 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 41 else (if Nat.blt n1 2 then 42 else 43)) else (if Nat.blt n1 4 then 44 else (if Nat.blt n1 5 then 45 else 0)))) else (if Nat.blt sid 3 then 46 else 47))) else (if Nat.blt p 11 then (if Nat.blt sid 2 then (if Nat.blt sid 1 then 48 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 49 else (if Nat.blt n1 2 then 50 else 51)) else (if Nat.blt n1 4 then 52 else (if Nat.blt n1 5 then 53 else 0)))) else (if Nat.blt sid 3 then 54 else 55)) else 56)) else (if Nat.blt p 14 then (if Nat.blt p 13 then (if Nat.blt sid 2 then (if Nat.blt sid 1 then 57 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 58 else (if Nat.blt n1 2 then 59 else 60)) else (if Nat.blt n1 4 then 61 else (if Nat.blt n1 5 then 62 else 0)))) else (if Nat.blt sid 3 then 63 else 64)) else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 65 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 66 else (if Nat.blt n1 2 then 67 else 68)) else (if Nat.blt n1 4 then 69 else (if Nat.blt n1 5 then 70 else 0)))) else (if Nat.blt sid 3 then 71 else 72))) else (if Nat.blt p 15 then (if Nat.blt sid 2 then (if Nat.blt sid 1 then 73 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 74 else (if Nat.blt n1 2 then 75 else 76)) else (if Nat.blt n1 4 then 77 else (if Nat.blt n1 5 then 78 else 0)))) else (if Nat.blt sid 3 then 79 else 80)) else (if Nat.blt sid 2 then (if Nat.blt sid 1 then 81 else (if Nat.blt n1 3 then (if Nat.blt n1 1 then 82 else (if Nat.blt n1 2 then 83 else 84)) else (if Nat.blt n1 4 then 85 else (if Nat.blt n1 5 then 86 else 0)))) else (if Nat.blt sid 3 then 87 else 88))))))
def k6TblProf (tid : ℕ) : ℕ := (if Nat.blt tid 44 then (if Nat.blt tid 22 then (if Nat.blt tid 11 then (if Nat.blt tid 5 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then 0 else 1) else (if Nat.blt tid 3 then 2 else (if Nat.blt tid 4 then 3 else 3))) else (if Nat.blt tid 8 then (if Nat.blt tid 6 then 3 else (if Nat.blt tid 7 then 3 else 3)) else (if Nat.blt tid 9 then 3 else (if Nat.blt tid 10 then 3 else 4)))) else (if Nat.blt tid 16 then (if Nat.blt tid 13 then (if Nat.blt tid 12 then 4 else 4) else (if Nat.blt tid 14 then 4 else (if Nat.blt tid 15 then 4 else 4))) else (if Nat.blt tid 19 then (if Nat.blt tid 17 then 4 else (if Nat.blt tid 18 then 5 else 5)) else (if Nat.blt tid 20 then 5 else (if Nat.blt tid 21 then 5 else 5))))) else (if Nat.blt tid 33 then (if Nat.blt tid 27 then (if Nat.blt tid 24 then (if Nat.blt tid 23 then 5 else 5) else (if Nat.blt tid 25 then 6 else (if Nat.blt tid 26 then 7 else 7))) else (if Nat.blt tid 30 then (if Nat.blt tid 28 then 7 else (if Nat.blt tid 29 then 7 else 7)) else (if Nat.blt tid 31 then 7 else (if Nat.blt tid 32 then 7 else 8)))) else (if Nat.blt tid 38 then (if Nat.blt tid 35 then (if Nat.blt tid 34 then 8 else 8) else (if Nat.blt tid 36 then 8 else (if Nat.blt tid 37 then 8 else 8))) else (if Nat.blt tid 41 then (if Nat.blt tid 39 then 8 else (if Nat.blt tid 40 then 8 else 9)) else (if Nat.blt tid 42 then 9 else (if Nat.blt tid 43 then 9 else 9)))))) else (if Nat.blt tid 66 then (if Nat.blt tid 55 then (if Nat.blt tid 49 then (if Nat.blt tid 46 then (if Nat.blt tid 45 then 9 else 9) else (if Nat.blt tid 47 then 9 else (if Nat.blt tid 48 then 9 else 10))) else (if Nat.blt tid 52 then (if Nat.blt tid 50 then 10 else (if Nat.blt tid 51 then 10 else 10)) else (if Nat.blt tid 53 then 10 else (if Nat.blt tid 54 then 10 else 10)))) else (if Nat.blt tid 60 then (if Nat.blt tid 57 then (if Nat.blt tid 56 then 10 else 11) else (if Nat.blt tid 58 then 12 else (if Nat.blt tid 59 then 12 else 12))) else (if Nat.blt tid 63 then (if Nat.blt tid 61 then 12 else (if Nat.blt tid 62 then 12 else 12)) else (if Nat.blt tid 64 then 12 else (if Nat.blt tid 65 then 12 else 13))))) else (if Nat.blt tid 77 then (if Nat.blt tid 71 then (if Nat.blt tid 68 then (if Nat.blt tid 67 then 13 else 13) else (if Nat.blt tid 69 then 13 else (if Nat.blt tid 70 then 13 else 13))) else (if Nat.blt tid 74 then (if Nat.blt tid 72 then 13 else (if Nat.blt tid 73 then 13 else 14)) else (if Nat.blt tid 75 then 14 else (if Nat.blt tid 76 then 14 else 14)))) else (if Nat.blt tid 83 then (if Nat.blt tid 80 then (if Nat.blt tid 78 then 14 else (if Nat.blt tid 79 then 14 else 14)) else (if Nat.blt tid 81 then 14 else (if Nat.blt tid 82 then 15 else 15))) else (if Nat.blt tid 86 then (if Nat.blt tid 84 then 15 else (if Nat.blt tid 85 then 15 else 15)) else (if Nat.blt tid 87 then 15 else (if Nat.blt tid 88 then 15 else 15)))))))

def k6T0 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 40 else 20)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 40))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 60) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 0 else 50)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 30) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 30 else 0))) else (if Nat.beq t 6 then 30 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)))))
def k6T1 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 20 else 40)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 40))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 0 else 45) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 36 else 36)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 15) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 0 else 14)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 54 else 45) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 8 else 8))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 24 else 30) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 36 else 36)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)))))
def k6T2 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 60 else 54) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 37 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 45 else 45)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 33 else 18) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 37 else 55)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 13) else (if Nat.beq c 3 then 47 else if Nat.beq c 4 then 0 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 33 else 9) else (if Nat.beq c 3 then 9 else if Nat.beq c 4 then 9 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 14 else if Nat.beq c 1 then 36 else 36) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 35 else 35)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))))
def k6T3 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 51) else (if Nat.beq c 3 then 35 else if Nat.beq c 4 then 35 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 22 else 38) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 21 else 32) else (if Nat.beq c 3 then 35 else if Nat.beq c 4 then 35 else 35)) else 0)))
def k6T4 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 45 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 37)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 37 else if Nat.beq c 1 then 0 else 29) else (if Nat.beq c 3 then 18 else if Nat.beq c 4 then 37 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 34 else 8) else (if Nat.beq c 3 then 18 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 22 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)) else 0)))
def k6T5 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 48) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 55 else if Nat.beq c 1 then 54 else 54) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 0 else 55)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 18 else if Nat.beq c 4 then 42 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 28 else 0) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 13 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 35 else if Nat.beq c 1 then 14 else 36) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 36 else 35)) else 0)))
def k6T6 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 35 else 51) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 54 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 32 else 32) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 28 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 32) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 32 else 0) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 32 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T7 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 55 else 45) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 45) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 35 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 15 else 0) else (if Nat.beq c 3 then 20 else if Nat.beq c 4 then 25 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 15 else 45) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)) else 0)))
def k6T8 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 6 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 38 else if Nat.beq c 4 then 16 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 41 else 19) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 11 else 49))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 22 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)) else 0)))
def k6T9 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 38 else 7) else (if Nat.beq c 3 then 7 else if Nat.beq c 4 then 8 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 34 else if Nat.beq c 1 then 18 else 34) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 34 else 34)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))))
def k6T10 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 30) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 30 else 0))) else (if Nat.beq t 6 then 30 else 0)))
def k6T11 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 30) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 14 else 16)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 31) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 37 else 14) else (if Nat.beq c 3 then 14 else if Nat.beq c 4 then 0 else 55))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 31)) else 0)))
def k6T12 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 34 else 34) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 34 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 15 else if Nat.beq c 4 then 0 else 45))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 33 else 33) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 23)) else 0)))
def k6T13 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 51 else if Nat.beq c 1 then 51 else 51) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 38 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 53 else if Nat.beq c 1 then 53 else 14) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 53 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 8 else 49) else (if Nat.beq c 3 then 35 else if Nat.beq c 4 then 28 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 35 else 14) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 0 else 22))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 35 else if Nat.beq c 1 then 35 else 35) else (if Nat.beq c 3 then 35 else if Nat.beq c 4 then 35 else 15)) else 0)))
def k6T14 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 50 else if Nat.beq c 1 then 50 else 50) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 60 else 30) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)) else 0)))
def k6T15 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 12 else if Nat.beq c 1 then 0 else 42) else (if Nat.beq c 3 then 24 else if Nat.beq c 4 then 42 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 51 else 0) else (if Nat.beq c 3 then 9 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 31 else 28)) else 0)))
def k6T16 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 16) else (if Nat.beq c 3 then 16 else if Nat.beq c 4 then 16 else 12))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 28 else 28) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 28 else 36)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))))
def k6T17 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 0))) else (if Nat.beq t 6 then 30 else 0)))
def k6T18 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 33 else 29) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 29 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 25) else (if Nat.beq c 3 then 25 else if Nat.beq c 4 then 37 else 33)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 21 else if Nat.beq c 1 then 36 else 25) else (if Nat.beq c 3 then 25 else if Nat.beq c 4 then 13 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 29 else if Nat.beq c 1 then 29 else 29) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 29 else 33)) else 0)))
def k6T19 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 59 else if Nat.beq c 1 then 31 else 30) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 31 else 27)) else 0)))
def k6T20 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 52 else 52) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 46 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 33 else 21) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 36 else 36) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 9 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 41 else if Nat.beq c 1 then 47 else 0) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 0 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 36 else if Nat.beq c 1 then 36 else 36) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 36 else 13)) else 0)))
def k6T21 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 53 else if Nat.beq c 1 then 53 else 53) else (if Nat.beq c 3 then 38 else if Nat.beq c 4 then 38 else 58))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 40 else 13) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 47 else if Nat.beq c 1 then 33 else 0) else (if Nat.beq c 3 then 20 else if Nat.beq c 4 then 20 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 47 else if Nat.beq c 1 then 60 else 13) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)) else 0)))
def k6T22 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 29 else if Nat.beq c 1 then 23 else 23) else (if Nat.beq c 3 then 23 else if Nat.beq c 4 then 23 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 29 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 31 else 29)) else 0)))
def k6T23 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 24 else 24) else (if Nat.beq c 3 then 24 else if Nat.beq c 4 then 24 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 29 else if Nat.beq c 1 then 29 else 29) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 29 else 33)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)))))
def k6T24 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 60 else 46) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 60 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 37 else 38) else (if Nat.beq c 3 then 53 else if Nat.beq c 4 then 53 else 52)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 24 else 13) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 60 else 53)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 13) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 27 else 20)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 34 else 18) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 31 else 38))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 34 else 34) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 34)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 40 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))))
def k6T25 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 0 else 14) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 26) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 16 else 52))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 24 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T26 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 32) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 28)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 12 else if Nat.beq c 1 then 0 else 44) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 23 else 0) else (if Nat.beq c 3 then 7 else if Nat.beq c 4 then 52 else 38))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 23 else 32) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)) else 0)))
def k6T27 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 51 else if Nat.beq c 1 then 51 else 51) else (if Nat.beq c 3 then 51 else if Nat.beq c 4 then 44 else 44))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 23 else 40) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 39 else 39)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 43 else if Nat.beq c 1 then 0 else 13) else (if Nat.beq c 3 then 4 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 10 else if Nat.beq c 4 then 55 else 55))) else (if Nat.beq t 6 then 30 else 0)))
def k6T28 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 48) else (if Nat.beq t 2 then 36 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 35 else if Nat.beq c 1 then 17 else 35) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 34 else 35)) else 0)))
def k6T29 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 53 else if Nat.beq c 1 then 52 else 45) else (if Nat.beq c 3 then 38 else if Nat.beq c 4 then 52 else 53))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 42 else if Nat.beq c 1 then 8 else 38) else (if Nat.beq c 3 then 46 else if Nat.beq c 4 then 46 else 46)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 14 else if Nat.beq c 4 then 53 else 53))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 35 else if Nat.beq c 1 then 9 else 38) else (if Nat.beq c 3 then 38 else if Nat.beq c 4 then 38 else 38)) else 0)))
def k6T30 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 0 else 19) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 45 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 5 else if Nat.beq c 1 then 0 else 19) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 60 else 17)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 35 else 9) else (if Nat.beq c 3 then 9 else if Nat.beq c 4 then 27 else 40))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 22 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)) else 0)))
def k6T31 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 38 else 4) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 44 else 29))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 34 else if Nat.beq c 1 then 18 else 34) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 34 else 34)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 13 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 47)))))
def k6T32 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then 30 else 0)))
def k6T33 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 59) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 0 else 33)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 28)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 15 else 15) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 30 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 29 else 29) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 35 else 29)) else 0)))
def k6T34 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 60 else 45))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 46 else if Nat.beq c 1 then 46 else 32) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 25 else 46)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 39 else 25) else (if Nat.beq c 3 then 25 else if Nat.beq c 4 then 0 else 53)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 31 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 35 else 54))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 32 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 26 else 31)) else 0)))
def k6T35 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 50 else if Nat.beq c 1 then 31 else 50) else (if Nat.beq c 3 then 50 else if Nat.beq c 4 then 60 else 50))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 37 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 23 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 38 else 38) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 8 else 37)) else 0)))
def k6T36 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 51 else 43) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 57 else 52))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 43 else 43) else (if Nat.beq c 3 then 43 else if Nat.beq c 4 then 13 else 43)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 47 else 56))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 43 else 43) else (if Nat.beq c 3 then 43 else if Nat.beq c 4 then 0 else 39)) else 0)))
def k6T37 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else 0) else (if Nat.beq t 6 then 0 else 0)))
def k6T38 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 27 else 22) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 18 else 23) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 39 else 11) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 48 else 22))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 28 else 31)) else 0)))
def k6T39 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 26 else 8) else (if Nat.beq c 3 then 8 else if Nat.beq c 4 then 30 else 48))) else (if Nat.beq t 6 then 30 else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 36 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))))
def k6T40 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then 30 else 0)))
def k6T41 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 29) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 60 else 2)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 6) else (if Nat.beq c 3 then 54 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 12 else 24) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 56))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 29 else 29) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 34 else 29)) else 0)))
def k6T42 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 54 else if Nat.beq c 1 then 54 else 54) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 59 else 42))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 60 else 31)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 19) else (if Nat.beq c 3 then 41 else if Nat.beq c 4 then 0 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 41 else if Nat.beq c 1 then 19 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 27 else 31)) else 0)))
def k6T43 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 54 else if Nat.beq c 1 then 54 else 54) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 39 else 54))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then 30 else 0)))
def k6T44 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 49 else if Nat.beq c 1 then 54 else 43) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 57 else 54))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 26 else if Nat.beq c 1 then 32 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 60 else 32)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 17 else if Nat.beq c 1 then 26 else 0) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 43 else if Nat.beq c 1 then 43 else 43) else (if Nat.beq c 3 then 43 else if Nat.beq c 4 then 0 else 34)) else 0)))
def k6T45 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 45 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else 0) else (if Nat.beq t 6 then 0 else 0)))
def k6T46 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 52 else 18) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 60 else 33)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 24 else 18) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 60 else 1)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 17 else 8) else (if Nat.beq c 3 then 8 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 33 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 27 else 33)) else 0)))
def k6T47 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 14 else 14) else (if Nat.beq c 3 then 14 else if Nat.beq c 4 then 0 else 54))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 29 else 30) else (if Nat.beq c 3 then 29 else if Nat.beq c 4 then 32 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))))
def k6T48 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 48 else 0) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 51 else if Nat.beq c 1 then 0 else 24) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 45))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 33 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 24 else 30)) else 0)))
def k6T49 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 35) else (if Nat.beq c 3 then 25 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 11) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 0 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 9 else 28) else (if Nat.beq c 3 then 14 else if Nat.beq c 4 then 0 else 30))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 25 else if Nat.beq c 1 then 25 else 25) else (if Nat.beq c 3 then 25 else if Nat.beq c 4 then 35 else 35)) else 0)))
def k6T50 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 52 else 26) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 60 else 17)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 17) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 11 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 47 else if Nat.beq c 1 then 9 else 18) else (if Nat.beq c 3 then 3 else if Nat.beq c 4 then 0 else 43))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 26 else if Nat.beq c 1 then 26 else 26) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 25 else 43)) else 0)))
def k6T51 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 47 else if Nat.beq c 1 then 47 else 47) else (if Nat.beq c 3 then 47 else if Nat.beq c 4 then 39 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 13 else 24) else (if Nat.beq c 3 then 24 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 40 else 10) else (if Nat.beq c 3 then 10 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 41 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 19))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 40 else 40) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 30 else 10)) else 0)))
def k6T52 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 43) else (if Nat.beq c 3 then 43 else if Nat.beq c 4 then 58 else 36))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 43) else (if Nat.beq c 3 then 43 else if Nat.beq c 4 then 60 else 34)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 43) else (if Nat.beq c 3 then 44 else if Nat.beq c 4 then 0 else 33)) else 0)))
def k6T53 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else 0) else (if Nat.beq t 6 then 0 else 0)))
def k6T54 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 51 else if Nat.beq c 1 then 46 else 18) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 7 else 18) else (if Nat.beq c 3 then 5 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 3 else 18) else (if Nat.beq c 3 then 24 else if Nat.beq c 4 then 0 else 45))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 29 else 29)) else 0)))
def k6T55 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 18 else 17) else (if Nat.beq c 3 then 17 else if Nat.beq c 4 then 0 else 30))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 28 else 28) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 33 else 32)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)))))
def k6T56 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 53 else 48) else (if Nat.beq c 3 then 54 else if Nat.beq c 4 then 54 else 53))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 37 else if Nat.beq c 1 then 20 else 41) else (if Nat.beq c 3 then 41 else if Nat.beq c 4 then 41 else 41)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 22) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 0 else 26)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 40 else 40))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 21 else if Nat.beq c 1 then 33 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 33 else 33)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 21 else if Nat.beq c 1 then 13 else 60) else (if Nat.beq c 3 then 13 else if Nat.beq c 4 then 13 else 13)))))
def k6T57 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 39 else 45) else (if Nat.beq c 3 then 52 else if Nat.beq c 4 then 52 else 52))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 0 else 26) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 14 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 56 else if Nat.beq c 4 then 60 else 4))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 24 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T58 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 42 else 38) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 37 else 37)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 48 else if Nat.beq c 1 then 0 else 9) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 37 else 37)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 28 else 4) else (if Nat.beq c 3 then 26 else if Nat.beq c 4 then 31 else 31))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 22 else 37) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 37 else 37)) else 0)))
def k6T59 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 54 else if Nat.beq c 1 then 24 else 54) else (if Nat.beq c 3 then 54 else if Nat.beq c 4 then 54 else 54))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 24 else 39) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 39 else 39)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 43 else if Nat.beq c 1 then 0 else 3) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 14)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 27 else 5) else (if Nat.beq c 3 then 22 else if Nat.beq c 4 then 22 else 44))) else (if Nat.beq t 6 then 30 else 0)))
def k6T60 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 48) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 25 else 32) else (if Nat.beq c 3 then 46 else if Nat.beq c 4 then 46 else 46)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 42 else if Nat.beq c 1 then 0 else 13) else (if Nat.beq c 3 then 42 else if Nat.beq c 4 then 42 else 42)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 3 else 0) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 39 else 39))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 25 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T61 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 49 else if Nat.beq c 1 then 49 else 44) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 49 else 49))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 11 else 33) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 49 else 49)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 44 else if Nat.beq c 4 then 44 else 55)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 44 else if Nat.beq c 4 then 44 else 33))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 6 else 38) else (if Nat.beq c 3 then 38 else if Nat.beq c 4 then 38 else 38)) else 0)))
def k6T62 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 39 else 45) else (if Nat.beq c 3 then 52 else if Nat.beq c 4 then 52 else 52))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 24 else 42) else (if Nat.beq c 3 then 42 else if Nat.beq c 4 then 41 else 42)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 19 else if Nat.beq c 4 then 51 else 50))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 24 else 32) else (if Nat.beq c 3 then 32 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T63 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 11 else if Nat.beq c 1 then 0 else 14) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 35)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 11 else if Nat.beq c 1 then 0 else 14) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 35)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 35 else 15) else (if Nat.beq c 3 then 35 else if Nat.beq c 4 then 5 else 30))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 33 else if Nat.beq c 1 then 23 else 33) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T64 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 29 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 30 else 31))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 34 else if Nat.beq c 1 then 15 else 34) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 37 else 37)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 20 else 60) else (if Nat.beq c 3 then 20 else if Nat.beq c 4 then 20 else 20)))))
def k6T65 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 53 else if Nat.beq c 1 then 53 else 45) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 53 else 53))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 20 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 13 else 17) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 60 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 28 else 28) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 28 else 28)) else 0)))
def k6T66 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 32 else 23) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 53 else 12)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 47 else if Nat.beq c 1 then 32 else 23) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 32 else 47)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 32 else 11) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 35 else 42))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 23 else if Nat.beq c 1 then 32 else 32) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 32 else 32)) else 0)))
def k6T67 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 55 else if Nat.beq c 1 then 55 else 55) else (if Nat.beq c 3 then 22 else if Nat.beq c 4 then 55 else 55))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 30 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 58 else if Nat.beq c 1 then 30 else 10) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 22 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 10) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 50 else 31))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 28 else 28) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 28 else 28)) else 0)))
def k6T68 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 30 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 44 else if Nat.beq c 1 then 40 else 18) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 39 else 39)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 19 else 0) else (if Nat.beq c 3 then 2 else if Nat.beq c 4 then 50 else 50))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 35 else if Nat.beq c 1 then 35 else 35) else (if Nat.beq c 3 then 16 else if Nat.beq c 4 then 35 else 35)) else 0)))
def k6T69 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 4 else if Nat.beq c 1 then 40 else 40) else (if Nat.beq c 3 then 59 else if Nat.beq c 4 then 37 else 40)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 4) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 28 else 28)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 4 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 56))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 40 else 40) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 40 else 40)) else 0)))
def k6T70 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 55 else if Nat.beq c 1 then 55 else 45) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 55 else 55))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 60 else 45) else (if Nat.beq c 3 then 55 else if Nat.beq c 4 then 60 else 0)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 20 else if Nat.beq c 1 then 60 else 20) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 20 else 20)) else 0)))
def k6T71 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 30 else 0) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 15 else 45))) else (if Nat.beq t 6 then 30 else 0)))
def k6T72 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 33 else 3) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 42 else 42))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 27 else if Nat.beq c 4 then 31 else 31)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 0 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))))
def k6T73 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 53 else if Nat.beq c 1 then 53 else 45) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 53 else 53))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 10) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 50)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 32 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 28))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 28 else if Nat.beq c 1 then 28 else 28) else (if Nat.beq c 3 then 36 else if Nat.beq c 4 then 28 else 28)) else 0)))
def k6T74 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 20) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 5 else 35)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 26 else 20) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 51 else 35)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 8 else 10) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 37 else 38))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 35 else 35) else (if Nat.beq c 3 then 23 else if Nat.beq c 4 then 35 else 35)) else 0)))
def k6T75 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 50) else (if Nat.beq c 3 then 10 else if Nat.beq c 4 then 60 else 60))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 27) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 33)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 22 else 38) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 18 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 44 else 27))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 27 else 27) else (if Nat.beq c 3 then 40 else if Nat.beq c 4 then 27 else 27)) else 0)))
def k6T76 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 57 else if Nat.beq c 1 then 57 else 57) else (if Nat.beq c 3 then 12 else if Nat.beq c 4 then 57 else 57))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 30 else 30)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 0) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 30 else 30)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 6 then 30 else 0)))
def k6T77 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 45) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 45 else 45))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 40 else 40) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 36 else 4)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 56 else 4) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 60)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 8 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 28 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 40 else 40) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 40 else 40)) else 0)))
def k6T78 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 54 else if Nat.beq c 1 then 54 else 45) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 54 else 54))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 32 else 32) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 32 else 32)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 16 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 52 else 52))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 24 else 24) else (if Nat.beq c 3 then 48 else if Nat.beq c 4 then 24 else 24)) else 0)))
def k6T79 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 57 else 14) else (if Nat.beq c 3 then 27 else if Nat.beq c 4 then 38 else 44)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 31 else 14) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 15 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 11 else if Nat.beq c 1 then 14 else 14) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 38 else 44))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 27 else if Nat.beq c 4 then 31 else 31)) else 0)))
def k6T80 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 16 else if Nat.beq c 1 then 6 else 6) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 46 else 46))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 28 else if Nat.beq c 4 then 31 else 31)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 0)))))
def k6T81 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 44) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 39 else 37))) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 29 else 7) else (if Nat.beq c 3 then 44 else if Nat.beq c 4 then 60 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 24 else if Nat.beq c 1 then 0 else 7) else (if Nat.beq c 3 then 44 else if Nat.beq c 4 then 0 else 45))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 37 else if Nat.beq c 1 then 37 else 37) else (if Nat.beq c 3 then 37 else if Nat.beq c 4 then 19 else 27)) else 0)))
def k6T82 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 18) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 42)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 34 else if Nat.beq c 1 then 30 else 24) else (if Nat.beq c 3 then 54 else if Nat.beq c 4 then 40 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 11 else 18) else (if Nat.beq c 3 then 48 else if Nat.beq c 4 then 0 else 6))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 30 else if Nat.beq c 1 then 30 else 30) else (if Nat.beq c 3 then 30 else if Nat.beq c 4 then 26 else 34)) else 0)))
def k6T83 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 60 else 0))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 21 else if Nat.beq c 1 then 21 else 19) else (if Nat.beq c 3 then 20 else if Nat.beq c 4 then 60 else 60)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 40 else if Nat.beq c 1 then 30 else 32) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 19 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 52 else if Nat.beq c 1 then 32 else 2) else (if Nat.beq c 3 then 34 else if Nat.beq c 4 then 0 else 0))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 27 else if Nat.beq c 1 then 27 else 27) else (if Nat.beq c 3 then 27 else if Nat.beq c 4 then 23 else 43)) else 0)))
def k6T84 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 42 else if Nat.beq c 1 then 42 else 42) else (if Nat.beq c 3 then 42 else if Nat.beq c 4 then 60 else 54))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 39 else 39) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 60 else 3)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 46 else 16) else (if Nat.beq c 3 then 58 else if Nat.beq c 4 then 0 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 15 else 0) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 0 else 28))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 39 else if Nat.beq c 1 then 39 else 39) else (if Nat.beq c 3 then 39 else if Nat.beq c 4 then 19 else 23)) else 0)))
def k6T85 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 49 else if Nat.beq c 1 then 49 else 44) else (if Nat.beq c 3 then 49 else if Nat.beq c 4 then 48 else 50))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 44 else if Nat.beq c 1 then 44 else 44) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 32)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 45 else 0) else (if Nat.beq c 3 then 58 else if Nat.beq c 4 then 17 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 47 else if Nat.beq c 4 then 0 else 29))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 45 else if Nat.beq c 1 then 45 else 44) else (if Nat.beq c 3 then 45 else if Nat.beq c 4 then 17 else 14)) else 0)))
def k6T86 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 58 else 42) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 42 else 38))) else (if Nat.beq t 2 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 42) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 18)) else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 0 else 0) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 0 else 60))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 60 else 42) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 0 else 18)) else 0)))
def k6T87 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 60 else if Nat.beq c 1 then 15 else 16) else (if Nat.beq c 3 then 60 else if Nat.beq c 4 then 29 else 0)))) else (if Nat.blt t 6 then (if Nat.beq t 4 then (if Nat.blt c 3 then (if Nat.beq c 0 then 21 else if Nat.beq c 1 then 15 else 15) else (if Nat.beq c 3 then 9 else if Nat.beq c 4 then 60 else 0)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 26 else if Nat.beq c 1 then 16 else 15) else (if Nat.beq c 3 then 33 else if Nat.beq c 4 then 0 else 30))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 29 else 29)) else 0)))
def k6T88 (t c : ℕ) : ℕ := (if Nat.blt t 4 then (if Nat.blt t 2 then (if Nat.beq t 0 then 0 else 0) else (if Nat.beq t 2 then 0 else 0)) else (if Nat.blt t 6 then (if Nat.beq t 4 then 0 else (if Nat.blt c 3 then (if Nat.beq c 0 then 38 else if Nat.beq c 1 then 8 else 7) else (if Nat.beq c 3 then 47 else if Nat.beq c 4 then 0 else 20))) else (if Nat.beq t 6 then (if Nat.blt c 3 then (if Nat.beq c 0 then 31 else if Nat.beq c 1 then 31 else 31) else (if Nat.beq c 3 then 31 else if Nat.beq c 4 then 29 else 29)) else (if Nat.blt c 3 then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 60 else 60) else (if Nat.beq c 3 then 0 else if Nat.beq c 4 then 60 else 0)))))

def k6XTbl (tid : ℕ) : ℕ → ℕ → ℕ := (if Nat.blt tid 44 then (if Nat.blt tid 22 then (if Nat.blt tid 11 then (if Nat.blt tid 5 then (if Nat.blt tid 2 then (if Nat.blt tid 1 then k6T0 else k6T1) else (if Nat.blt tid 3 then k6T2 else (if Nat.blt tid 4 then k6T3 else k6T4))) else (if Nat.blt tid 8 then (if Nat.blt tid 6 then k6T5 else (if Nat.blt tid 7 then k6T6 else k6T7)) else (if Nat.blt tid 9 then k6T8 else (if Nat.blt tid 10 then k6T9 else k6T10)))) else (if Nat.blt tid 16 then (if Nat.blt tid 13 then (if Nat.blt tid 12 then k6T11 else k6T12) else (if Nat.blt tid 14 then k6T13 else (if Nat.blt tid 15 then k6T14 else k6T15))) else (if Nat.blt tid 19 then (if Nat.blt tid 17 then k6T16 else (if Nat.blt tid 18 then k6T17 else k6T18)) else (if Nat.blt tid 20 then k6T19 else (if Nat.blt tid 21 then k6T20 else k6T21))))) else (if Nat.blt tid 33 then (if Nat.blt tid 27 then (if Nat.blt tid 24 then (if Nat.blt tid 23 then k6T22 else k6T23) else (if Nat.blt tid 25 then k6T24 else (if Nat.blt tid 26 then k6T25 else k6T26))) else (if Nat.blt tid 30 then (if Nat.blt tid 28 then k6T27 else (if Nat.blt tid 29 then k6T28 else k6T29)) else (if Nat.blt tid 31 then k6T30 else (if Nat.blt tid 32 then k6T31 else k6T32)))) else (if Nat.blt tid 38 then (if Nat.blt tid 35 then (if Nat.blt tid 34 then k6T33 else k6T34) else (if Nat.blt tid 36 then k6T35 else (if Nat.blt tid 37 then k6T36 else k6T37))) else (if Nat.blt tid 41 then (if Nat.blt tid 39 then k6T38 else (if Nat.blt tid 40 then k6T39 else k6T40)) else (if Nat.blt tid 42 then k6T41 else (if Nat.blt tid 43 then k6T42 else k6T43)))))) else (if Nat.blt tid 66 then (if Nat.blt tid 55 then (if Nat.blt tid 49 then (if Nat.blt tid 46 then (if Nat.blt tid 45 then k6T44 else k6T45) else (if Nat.blt tid 47 then k6T46 else (if Nat.blt tid 48 then k6T47 else k6T48))) else (if Nat.blt tid 52 then (if Nat.blt tid 50 then k6T49 else (if Nat.blt tid 51 then k6T50 else k6T51)) else (if Nat.blt tid 53 then k6T52 else (if Nat.blt tid 54 then k6T53 else k6T54)))) else (if Nat.blt tid 60 then (if Nat.blt tid 57 then (if Nat.blt tid 56 then k6T55 else k6T56) else (if Nat.blt tid 58 then k6T57 else (if Nat.blt tid 59 then k6T58 else k6T59))) else (if Nat.blt tid 63 then (if Nat.blt tid 61 then k6T60 else (if Nat.blt tid 62 then k6T61 else k6T62)) else (if Nat.blt tid 64 then k6T63 else (if Nat.blt tid 65 then k6T64 else k6T65))))) else (if Nat.blt tid 77 then (if Nat.blt tid 71 then (if Nat.blt tid 68 then (if Nat.blt tid 67 then k6T66 else k6T67) else (if Nat.blt tid 69 then k6T68 else (if Nat.blt tid 70 then k6T69 else k6T70))) else (if Nat.blt tid 74 then (if Nat.blt tid 72 then k6T71 else (if Nat.blt tid 73 then k6T72 else k6T73)) else (if Nat.blt tid 75 then k6T74 else (if Nat.blt tid 76 then k6T75 else k6T76)))) else (if Nat.blt tid 83 then (if Nat.blt tid 80 then (if Nat.blt tid 78 then k6T77 else (if Nat.blt tid 79 then k6T78 else k6T79)) else (if Nat.blt tid 81 then k6T80 else (if Nat.blt tid 82 then k6T81 else k6T82))) else (if Nat.blt tid 86 then (if Nat.blt tid 84 then k6T83 else (if Nat.blt tid 85 then k6T84 else k6T85)) else (if Nat.blt tid 87 then k6T86 else (if Nat.blt tid 88 then k6T87 else k6T88)))))))

def k6IsSpecial (p n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) : Bool :=
  (Nat.beq p 1 && Nat.beq n0 1 && Nat.beq n1 3 && Nat.beq n2 0 && Nat.beq n3 0 && Nat.beq n4 0 && Nat.beq n5 0 && Nat.beq n6 0 && Nat.beq n7 0) ||
  (Nat.beq p 7 && Nat.beq n0 0 && Nat.beq n1 4 && Nat.beq n2 1 && Nat.beq n3 0 && Nat.beq n4 0 && Nat.beq n5 0 && Nat.beq n6 0 && Nat.beq n7 0) ||
  (Nat.beq p 12 && Nat.beq n0 0 && Nat.beq n1 3 && Nat.beq n2 1 && Nat.beq n3 1 && Nat.beq n4 0 && Nat.beq n5 1 && Nat.beq n6 1 && Nat.beq n7 0) ||
  (Nat.ble 12 p && Nat.beq n0 0 && Nat.beq n1 5 && Nat.beq n2 1 && Nat.beq n3 0 && Nat.beq n4 0 && Nat.beq n5 0 && Nat.beq n6 0 && Nat.beq n7 0)

def k6TupleValid (p n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) : Bool :=
  let L3 := k6ProfL3 p
  let T := n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7
  if Nat.beq T 0 || Nat.blt 13 T then false else
  let req1 := L3 - 1 - (if Nat.beq (k6ProfW p (k6ProfCB1 p)) 4 then 5 else 6)
  let max1 := 4 - (req1 + 3) / 4
  let req2 := L3 - 1 - (if Nat.beq (k6ProfW p (k6ProfCB2 p)) 4 then 5 else 6)
  let max2 := 4 - (req2 + 3) / 4
  if Nat.blt max1 n5 || Nat.blt max2 (n3 + n4) || Nat.blt n5 (n3 + n4) then false else
  let H := 13 - T
  let d3T := n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)
  let d4T := n3 + n4 + n5
  let pen4 := n5 * (n5 - 1) + (n3 + n4) * (n3 + n4 - 1)
  if Nat.blt 8 d4T then false
  else if Nat.blt (H * (H - 1) + 2 * (2 * d3T + d4T)) (6 * L3 + 12 + pen4) then false
  else if Nat.blt (3 * L3 + 2) d3T then false
  else
  let d3H := 3 * L3 + 2 - d3T
  let d4H := 8 - d4T
  Nat.ble d3H (5 * H) && Nat.ble (2 * d3H) (2 * L3 + H * (H - 1)) && Nat.ble d4H (H + 1) && Nat.ble (5 * H) (2 * d3H + d4H)

def k6TypeActive (tbl : ℕ → ℕ → ℕ) (t : ℕ) : Bool :=
  !Nat.beq (tbl t 0 + tbl t 1 + tbl t 2 + tbl t 3 + tbl t 4 + tbl t 5) 0

def k6CheckLe60 : Bool := allN 89 fun tid => let tbl := k6XTbl tid; all8 fun t => all6 fun c => Nat.ble (tbl t c) 60
lemma k6CheckLe60_true : k6CheckLe60 = true := rfl

lemma k6XTbl_le_60 (tid t c : ℕ) (htid : tid < 89) (ht : t < 8) (hc : c < 6) : k6XTbl tid t c ≤ 60 := by
  have h := (allN_true_iff _ _).mp k6CheckLe60_true tid htid
  have h2 := (all8_true_iff _).mp h t ht
  have h3 := (all6_true_iff _).mp h2 c hc
  exact Nat.le_of_ble_eq_true h3

def k6CheckDemTid (tid : ℕ) : Bool :=
  let p := k6TblProf tid
  let tbl := k6XTbl tid
  all8 fun t =>
    let tot := tbl t 0 + tbl t 1 + tbl t 2 + tbl t 3 + tbl t 4 + tbl t 5
    if Nat.beq tot 0 then true else
    let req := 60 * k6VTypeNd t
    if Nat.beq t 0 then Nat.ble req tot
    else if Nat.beq t 3 || Nat.beq t 4 then Nat.ble (req + tbl t (k6ProfCB2 p)) tot
    else if Nat.beq t 5 then Nat.ble (req + tbl t (k6ProfCB1 p)) tot
    else if Nat.beq t 1 || Nat.beq t 2 then
      all6 fun c => if Nat.beq (k6ProfW p c) 4 || Nat.beq (k6ProfW p c) 8 then true else Nat.ble (req + tbl t c) tot
    else
      all6 fun c1 => if Nat.beq (k6ProfW p c1) 4 || Nat.beq (k6ProfW p c1) 8 then true else
        all6 fun c2 => if Nat.ble c2 c1 || Nat.beq (k6ProfW p c2) 4 || Nat.beq (k6ProfW p c2) 8 then true
          else Nat.ble (req + tbl t c1 + tbl t c2) tot

lemma k6CheckDem_true : allN 89 k6CheckDemTid = true := rfl

def k6DualTryLo (capTot capOut b60 w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 lt lo : ℕ) : Bool :=
  Nat.ble (lt * capTot + lo * capOut +
    n0 * (w0 - lt - lo) + n1 * (w1 - lt - lo) + n2 * (w2 - lt - lo) +
    n3 * (w3 - lt) + n4 * (w4 - lt) + n5 * (w5 - lt) +
    n6 * (w6 - lt - lo) + n7 * (w7 - lt - lo)) b60

def k6DualTryLt (capTot capOut b60 w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 lt : ℕ) : Bool :=
  let f := k6DualTryLo capTot capOut b60 w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 lt
  f 0 ||
  (!Nat.beq n0 0 && Nat.blt lt w0 && f (w0 - lt)) ||
  (!Nat.beq n1 0 && Nat.blt lt w1 && f (w1 - lt)) ||
  (!Nat.beq n2 0 && Nat.blt lt w2 && f (w2 - lt)) ||
  (!Nat.beq n6 0 && Nat.blt lt w6 && f (w6 - lt)) ||
  (!Nat.beq n7 0 && Nat.blt lt w7 && f (w7 - lt))

def k6DualOkFast (capTot capOut b w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) : Bool :=
  let b60 := 60 * b
  if Nat.ble (n0 * w0 + n1 * w1 + n2 * w2 + n3 * w3 + n4 * w4 + n5 * w5 + n6 * w6 + n7 * w7) b60 then true else
  let g := k6DualTryLt capTot capOut b60 w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7
  g 0 ||
  (!Nat.beq n0 0 && !Nat.beq w0 0 && g w0) ||
  (!Nat.beq n1 0 && !Nat.beq w1 0 && g w1) ||
  (!Nat.beq n2 0 && !Nat.beq w2 0 && g w2) ||
  (!Nat.beq n3 0 && !Nat.beq w3 0 && g w3) ||
  (!Nat.beq n4 0 && !Nat.beq w4 0 && g w4) ||
  (!Nat.beq n5 0 && !Nat.beq w5 0 && g w5) ||
  (!Nat.beq n6 0 && !Nat.beq w6 0 && g w6) ||
  (!Nat.beq n7 0 && !Nat.beq w7 0 && g w7)

def k6CheckCapProf (p : ℕ) : Bool :=
  let outCap := k6OutCap p
  let cb1 := k6ProfCB1 p
  let cb2 := k6ProfCB2 p
  let sc := k6ScLo p
  allN 4 fun sid =>
    let n0 := if Nat.beq sid 0 then 1 else 0
    let n2 := if Nat.beq sid 1 then 1 else 0
    let n4 := if Nat.beq sid 2 then 1 else 0
    let n7 := if Nat.beq sid 3 then 1 else 0
    let remOut := outCap - (n0 + n2 + n7)
    allN 5 fun n5 =>
      allN (n5 + 1) fun n3 =>
        if Nat.blt n5 (n3 + n4) then true
        else if Nat.blt 0 n3 && Nat.beq (n0 + n2 + n4) 0 then true
        else
        allN (remOut + 1) fun n1 =>
          if Nat.blt 0 n1 && Nat.beq (n0 + n2) 0 then true
          else
            let tid := k6TblId p sid n1
            let tbl := k6XTbl tid
            allN (remOut - n1 + 1) fun n6 =>
              if k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 then true
              else if !k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7 then true
              else
                (Nat.beq n0 0 || k6TypeActive tbl 0) &&
                (Nat.beq n1 0 || k6TypeActive tbl 1) &&
                (Nat.beq n2 0 || k6TypeActive tbl 2) &&
                (Nat.beq n3 0 || k6TypeActive tbl 3) &&
                (Nat.beq n4 0 || k6TypeActive tbl 4) &&
                (Nat.beq n5 0 || k6TypeActive tbl 5) &&
                (Nat.beq n6 0 || k6TypeActive tbl 6) &&
                (Nat.beq n7 0 || k6TypeActive tbl 7) &&
                all6 fun c =>
                  let wc := k6ProfW p c
                  let capTot := 13 - wc
                  let capOut := outCap - k6K3 wc
                  let x0 := tbl 0 c; let x1 := tbl 1 c; let x2 := tbl 2 c
                  let x3 := if Nat.beq c cb2 then 0 else tbl 3 c
                  let x4 := if Nat.beq c cb2 then 0 else tbl 4 c
                  let x5 := if Nat.beq c cb1 then 0 else tbl 5 c
                  let x6 := tbl 6 c; let x7 := tbl 7 c
                  let totX := n0 * x0 + n1 * x1 + n2 * x2 + n3 * x3 + n4 * x4 + n5 * x5 + n6 * x6 + n7 * x7
                  if Nat.ble totX 60 then true else
                  let s0 := sc 0 c; let s1 := sc 1 c; let s2 := sc 2 c; let s3 := sc 3 c
                  let s4 := sc 4 c; let s5 := sc 5 c; let s6 := sc 6 c; let s7 := sc 7 c
                  allN (capTot - 1) fun b0 =>
                    let b := b0 + 1
                    if Nat.ble totX (60 * b) then true else
                    k6DualOkFast capTot capOut b
                      (if Nat.ble s0 b then x0 else 0) (if Nat.ble s1 b then x1 else 0)
                      (if Nat.ble s2 b then x2 else 0) (if Nat.ble s3 b then x3 else 0)
                      (if Nat.ble s4 b then x4 else 0) (if Nat.ble s5 b then x5 else 0)
                      (if Nat.ble s6 b then x6 else 0) (if Nat.ble s7 b then x7 else 0)
                      n0 n1 n2 n3 n4 n5 n6 n7

lemma k6CheckCap_p0 : k6CheckCapProf 0 = true := rfl
lemma k6CheckCap_p1 : k6CheckCapProf 1 = true := rfl
lemma k6CheckCap_p2 : k6CheckCapProf 2 = true := rfl
lemma k6CheckCap_p3 : k6CheckCapProf 3 = true := rfl
lemma k6CheckCap_p4 : k6CheckCapProf 4 = true := rfl
lemma k6CheckCap_p5 : k6CheckCapProf 5 = true := rfl
lemma k6CheckCap_p6 : k6CheckCapProf 6 = true := rfl
lemma k6CheckCap_p7 : k6CheckCapProf 7 = true := rfl
lemma k6CheckCap_p8 : k6CheckCapProf 8 = true := rfl
lemma k6CheckCap_p9 : k6CheckCapProf 9 = true := rfl
lemma k6CheckCap_p10 : k6CheckCapProf 10 = true := rfl
lemma k6CheckCap_p11 : k6CheckCapProf 11 = true := rfl
lemma k6CheckCap_p12 : k6CheckCapProf 12 = true := rfl
lemma k6CheckCap_p13 : k6CheckCapProf 13 = true := rfl
lemma k6CheckCap_p14 : k6CheckCapProf 14 = true := rfl
lemma k6CheckCap_p15 : k6CheckCapProf 15 = true := rfl

lemma k6CheckCap_all (p : ℕ) (hp : p < 16) : k6CheckCapProf p = true := by
  interval_cases p
  · exact k6CheckCap_p0
  · exact k6CheckCap_p1
  · exact k6CheckCap_p2
  · exact k6CheckCap_p3
  · exact k6CheckCap_p4
  · exact k6CheckCap_p5
  · exact k6CheckCap_p6
  · exact k6CheckCap_p7
  · exact k6CheckCap_p8
  · exact k6CheckCap_p9
  · exact k6CheckCap_p10
  · exact k6CheckCap_p11
  · exact k6CheckCap_p12
  · exact k6CheckCap_p13
  · exact k6CheckCap_p14
  · exact k6CheckCap_p15

def memNatList : List ℕ → ℕ → Bool
  | [], _ => false
  | a :: t, x => Nat.beq a x || memNatList t x

def count6 (f : ℕ → Bool) : ℕ :=
  (if f 0 then 1 else 0) + (if f 1 then 1 else 0) + (if f 2 then 1 else 0) +
  (if f 3 then 1 else 0) + (if f 4 then 1 else 0) + (if f 5 then 1 else 0)

def countVs (p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) → Bool) : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) → ℕ
  | [] => 0
  | v :: vs => (if p v then 1 else 0) + countVs p vs

def allVs (p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) → Bool) : List (ℕ × ℕ × ℕ × List ℕ × List ℕ) → Bool
  | [] => true
  | v :: vs => p v && allVs p vs

def k6StaticSchOk (w : ℕ → ℕ) (vs : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)) : Bool :=
  let okVerts := allVs (fun (_, _, nd, fbL, schL) =>
    Nat.beq (count6 fun c => memNatList schL c) nd &&
    all6 fun c => !(memNatList schL c && memNatList fbL c)) vs
  let okCols := all6 fun c =>
    allN vs.length fun b =>
      Nat.ble (countVs (fun (d2, d3, nd, fbL, schL) =>
        if memNatList schL c then
          let bef := count6 fun c2 => Nat.blt c2 c && !memNatList fbL c2
          Nat.ble (k6ScVal d2 d3 nd (w c) bef) b
        else false) vs) b
  okVerts && okCols

def k6Spec1Sch (f1 f2 f3 : ℕ) : List (List ℕ) :=
  match f1, f2, f3 with
  | 0, 1, 5 => [[0, 1, 2, 3, 4], [1, 2, 4, 5], [0, 2, 3, 5], [0, 1, 2, 3]]
  | 0, 4, 5 => [[0, 2, 3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]
  | 0, 5, 5 => [[0, 2, 3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]
  | 1, 4, 5 => [[0, 1, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]
  | 1, 5, 5 => [[0, 1, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]
  | 3, 4, 5 => [[0, 1, 2, 3, 4], [0, 1, 2, 5], [0, 1, 2, 3], [0, 1, 3, 4]]
  | 4, 5, 5 => [[0, 1, 2, 3, 4], [1, 2, 3, 5], [0, 1, 2, 3], [0, 1, 2, 4]]
  | 5, 5, 5 => [[0, 1, 2, 3, 4], [0, 1, 2, 3], [0, 1, 2, 3], [0, 1, 2, 4]]
  | _, _, _ => [[], [], [], []]

def k6Spec1Check : Bool :=
  all6 fun f1 => all6 fun f2 => if Nat.blt f2 f1 then true else
  all6 fun f3 => if Nat.blt f3 f2 then true else
    let u := fun c => (if Nat.beq f1 c then 1 else 0) + (if Nat.beq f2 c then 1 else 0) + (if Nat.beq f3 c then 1 else 0)
    if Nat.blt 1 (u 0) || Nat.blt 1 (u 1) then true
    else if !(Nat.ble (u 2) (u 3) && Nat.ble (u 3) (u 4) && Nat.ble (u 4) (u 5)) then true
    else
      let ms := k6Spec1Sch f1 f2 f3
      k6StaticSchOk (k6ProfW 1) [(12, 0, 5, [], ms.getD 0 []), (10, 1, 4, [f1], ms.getD 1 []), (10, 1, 4, [f2], ms.getD 2 []), (10, 1, 4, [f3], ms.getD 3 [])]
lemma k6Spec1Check_true : k6Spec1Check = true := rfl

def k6Spec2W (swap : Bool) (c : ℕ) : ℕ :=
  if swap then (if Nat.blt c 2 then 7 else if Nat.blt c 4 then 3 else 6)
  else (if Nat.blt c 2 then 7 else if Nat.blt c 4 then 6 else 3)
def k6Spec2Map (swap : Bool) (c : ℕ) : ℕ :=
  if swap then (if Nat.beq c 0 then 0 else if Nat.beq c 1 then 1 else if Nat.beq c 2 then 4 else if Nat.beq c 3 then 5 else if Nat.beq c 4 then 2 else 3)
  else c
def k6Spec2Sch (f0 f1 f2 f3 f4 : ℕ) : Bool × ℕ × List (List ℕ) :=
  let key := (((f0 * 6 + f1) * 6 + f2) * 6 + f3) * 6 + f4
  (if Nat.blt key 777 then (if Nat.blt key 143 then (if Nat.blt key 47 then (if Nat.blt key 23 then (if Nat.blt key 11 then (if Nat.blt key 9 then (if Nat.beq key 7 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [1, 3, 4, 5], [0, 2, 3, 4], [0, 2, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 9 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 15 then (if Nat.beq key 11 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [1, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 21 then (if Nat.beq key 15 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 21 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [2, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 35 then (if Nat.blt key 29 then (if Nat.beq key 23 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [1, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 29 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 43 then (if Nat.beq key 35 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 45 then (if Nat.beq key 43 then (false, 0, [[1, 4, 5], [1, 2, 4, 5], [0, 3, 4, 5], [0, 2, 3, 4], [0, 2, 3, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 45 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 2, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])))))) else (if Nat.blt key 71 then (if Nat.blt key 57 then (if Nat.blt key 51 then (if Nat.beq key 47 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 51 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 59 then (if Nat.beq key 57 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 65 then (if Nat.beq key 59 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 65 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 129 then (if Nat.blt key 93 then (if Nat.beq key 71 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 95 then (if Nat.beq key 93 then (false, 0, [[2, 3, 4], [1, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 95 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])))) else (if Nat.blt key 131 then (if Nat.beq key 129 then (false, 0, [[2, 3, 4], [1, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 137 then (if Nat.beq key 131 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 137 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []]))))))) else (if Nat.blt key 311 then (if Nat.blt key 273 then (if Nat.blt key 261 then (if Nat.blt key 179 then (if Nat.beq key 143 then (false, 0, [[3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 179 then (true, 0, [[3, 4, 5], [1, 2, 3, 5], [0, 1, 3, 5], [0, 1, 2, 4], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 263 then (if Nat.beq key 261 then (false, 0, [[1, 4, 5], [0, 3, 4, 5], [0, 2, 4, 5], [0, 2, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 267 then (if Nat.beq key 263 then (false, 0, [[1, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 267 then (false, 0, [[1, 4, 5], [0, 3, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 281 then (if Nat.blt key 275 then (if Nat.beq key 273 then (false, 0, [[1, 3, 4], [0, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 275 then (false, 0, [[1, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 287 then (if Nat.beq key 281 then (false, 0, [[1, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 309 then (if Nat.beq key 287 then (false, 0, [[1, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 309 then (false, 0, [[1, 2, 3], [0, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])))))) else (if Nat.blt key 395 then (if Nat.blt key 347 then (if Nat.blt key 345 then (if Nat.beq key 311 then (false, 0, [[1, 3, 4], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 345 then (false, 0, [[1, 2, 3], [0, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [1, 2, 4, 5]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 353 then (if Nat.beq key 347 then (false, 0, [[1, 3, 4], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 359 then (if Nat.beq key 353 then (false, 0, [[1, 3, 4], [0, 2, 4, 5], [0, 1, 2, 4], [1, 2, 3, 5], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 359 then (false, 0, [[1, 3, 4], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 563 then (if Nat.blt key 525 then (if Nat.beq key 395 then (true, 0, [[1, 4, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 1, 2, 4], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 561 then (if Nat.beq key 525 then (false, 0, [[1, 2, 3], [0, 1, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5], [0, 2, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 561 then (false, 0, [[1, 2, 3], [1, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 2, 4, 5]]) else (false, 0, [[], [], [], [], []])))) else (if Nat.blt key 569 then (if Nat.beq key 563 then (false, 0, [[1, 2, 3], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 575 then (if Nat.beq key 569 then (false, 0, [[1, 2, 3], [0, 1, 4, 5], [0, 1, 2, 4], [0, 2, 3, 5], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 575 then (false, 0, [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])))))))) else (if Nat.blt key 1865 then (if Nat.blt key 1583 then (if Nat.blt key 1043 then (if Nat.blt key 785 then (if Nat.blt key 779 then (if Nat.beq key 777 then (false, 0, [[1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 4, 5], [0, 2, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 779 then (false, 0, [[1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 4, 5], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 791 then (if Nat.beq key 785 then (false, 0, [[1, 2, 3], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 3, 5], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 827 then (if Nat.beq key 791 then (false, 0, [[1, 2, 3], [1, 2, 4, 5], [0, 1, 2, 5], [0, 1, 3, 4], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 827 then (true, 0, [[1, 2, 4], [0, 1, 2, 3], [0, 1, 3, 5], [0, 2, 4, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 1569 then (if Nat.blt key 1563 then (if Nat.beq key 1043 then (true, 1, [[1, 2, 3, 4], [3, 4, 5], [0, 1, 3, 5], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1563 then (false, 0, [[3, 4, 5], [0, 3, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 1571 then (if Nat.beq key 1569 then (false, 0, [[3, 4, 5], [0, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 1577 then (if Nat.beq key 1571 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1577 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])))))) else (if Nat.blt key 1649 then (if Nat.blt key 1607 then (if Nat.blt key 1605 then (if Nat.beq key 1583 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1605 then (false, 0, [[2, 3, 4], [0, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 1641 then (if Nat.beq key 1607 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 1643 then (if Nat.beq key 1641 then (false, 0, [[2, 3, 4], [0, 3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1643 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 1821 then (if Nat.blt key 1655 then (if Nat.beq key 1649 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 1691 then (if Nat.beq key 1655 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1691 then (true, 0, [[3, 4, 5], [0, 2, 3, 5], [0, 1, 3, 5], [0, 1, 2, 4], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])))) else (if Nat.blt key 1857 then (if Nat.beq key 1821 then (false, 0, [[2, 3, 4], [0, 1, 4, 5], [1, 3, 4, 5], [0, 1, 2, 4], [0, 2, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 1859 then (if Nat.beq key 1857 then (false, 0, [[2, 3, 4], [0, 3, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1859 then (false, 0, [[2, 3, 4], [0, 1, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []]))))))) else (if Nat.blt key 3369 then (if Nat.blt key 2087 then (if Nat.blt key 2073 then (if Nat.blt key 1871 then (if Nat.beq key 1865 then (false, 0, [[2, 3, 4], [0, 1, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 1871 then (false, 0, [[2, 3, 4], [0, 1, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 2075 then (if Nat.beq key 2073 then (false, 0, [[2, 3, 4], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5], [0, 1, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 2081 then (if Nat.beq key 2075 then (false, 0, [[2, 3, 4], [1, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 5], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 2081 then (false, 0, [[2, 3, 4], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 3, 5], [0, 2, 3, 4]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 2339 then (if Nat.blt key 2123 then (if Nat.beq key 2087 then (false, 0, [[2, 3, 4], [1, 2, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 2123 then (true, 0, [[2, 4, 5], [0, 1, 2, 3], [0, 3, 4, 5], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 3153 then (if Nat.beq key 2339 then (true, 1, [[0, 2, 3, 4], [3, 4, 5], [0, 1, 3, 5], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 3155 then (if Nat.beq key 3153 then (false, 0, [[3, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 3155 then (false, 0, [[3, 4, 5], [0, 1, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 2, 3]]) else (false, 0, [[], [], [], [], []])))))) else (if Nat.blt key 4665 then (if Nat.blt key 3377 then (if Nat.blt key 3371 then (if Nat.beq key 3369 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 3371 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 4], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []]))) else (if Nat.blt key 3383 then (if Nat.beq key 3377 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 3419 then (if Nat.beq key 3383 then (false, 0, [[3, 4, 5], [0, 2, 4, 5], [1, 2, 4, 5], [0, 1, 2, 3], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 3419 then (true, 0, [[2, 3, 5], [0, 1, 2, 3], [0, 3, 4, 5], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []]))))) else (if Nat.blt key 4679 then (if Nat.blt key 4667 then (if Nat.beq key 4665 then (false, 0, [[2, 4, 5], [0, 1, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 4, 5]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 4673 then (if Nat.beq key 4667 then (false, 0, [[2, 4, 5], [0, 1, 4, 5], [0, 2, 4, 5], [0, 1, 2, 4], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 4673 then (false, 0, [[2, 4, 5], [0, 1, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])))) else (if Nat.blt key 4715 then (if Nat.beq key 4679 then (false, 0, [[2, 4, 5], [0, 1, 4, 5], [0, 2, 4, 5], [0, 1, 2, 3], [0, 1, 3, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.blt key 4931 then (if Nat.beq key 4715 then (true, 0, [[2, 3, 4], [0, 1, 2, 3], [0, 3, 4, 5], [0, 1, 2, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])) else (if Nat.beq key 4931 then (true, 1, [[0, 1, 2, 3], [3, 4, 5], [0, 1, 3, 5], [0, 2, 4, 5], [0, 1, 2, 4]]) else (false, 0, [[], [], [], [], []])))))))))

def k6Spec2Check : Bool :=
  all6 fun f0 => all6 fun f1 => if Nat.blt f1 f0 then true else
  all6 fun f2 => if Nat.blt f2 f1 then true else
  all6 fun f3 => if Nat.blt f3 f2 then true else
  all6 fun f4 => if Nat.blt f4 f3 then true else
    let u := fun c => (if Nat.beq f0 c then 1 else 0) + (if Nat.beq f1 c then 1 else 0) + (if Nat.beq f2 c then 1 else 0) + (if Nat.beq f3 c then 1 else 0) + (if Nat.beq f4 c then 1 else 0)
    if Nat.blt 3 (u 0) || Nat.blt 3 (u 1) || Nat.blt 2 (u 4) || Nat.blt 2 (u 5) then true
    else if !(Nat.ble (u 2) (u 3) && Nat.ble (u 4) (u 5)) then true
    else
      let (sw, si, ms) := k6Spec2Sch f0 f1 f2 f3 f4
      k6StaticSchOk (k6Spec2W sw)
        [(10, 1, if Nat.beq si 0 then 3 else 4, [k6Spec2Map sw f0], ms.getD 0 []),
         (10, 1, if Nat.beq si 1 then 3 else 4, [k6Spec2Map sw f1], ms.getD 1 []),
         (10, 1, if Nat.beq si 2 then 3 else 4, [k6Spec2Map sw f2], ms.getD 2 []),
         (10, 1, if Nat.beq si 3 then 3 else 4, [k6Spec2Map sw f3], ms.getD 3 []),
         (10, 1, if Nat.beq si 4 then 3 else 4, [k6Spec2Map sw f4], ms.getD 4 [])]
lemma k6Spec2Check_true : k6Spec2Check = true := rfl

def k6Spec3Sch (p f0 f1 f2 f3 f4 f5 : ℕ) : List (List ℕ) :=
  match p, f0, f1, f2, f3, f4, f5 with
  | 12, 0, 1, 2, 2, 3, 4 => [[1, 4, 5], [2, 3, 4, 5], [0, 1, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5], [0, 2, 3, 5]]
  | 12, 0, 1, 2, 2, 3, 5 => [[1, 4, 5], [2, 3, 4, 5], [0, 1, 4, 5], [0, 1, 3, 4], [0, 1, 2, 5], [0, 2, 3, 4]]
  | 12, 0, 1, 2, 2, 4, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 3, 4], [1, 2, 3, 5], [0, 2, 3, 4]]
  | 12, 0, 1, 2, 3, 4, 5 => [[1, 3, 4], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [1, 2, 3, 5], [0, 2, 3, 4]]
  | 12, 0, 2, 2, 3, 4, 5 => [[1, 2, 4], [1, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 2, 3, 5], [0, 2, 3, 4]]
  | 12, 1, 2, 2, 3, 4, 5 => [[2, 4, 5], [1, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 4], [0, 2, 3, 5], [0, 2, 3, 4]]
  | 13, 0, 1, 1, 2, 2, 4 => [[1, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 3, 5], [1, 2, 3, 5]]
  | 13, 0, 1, 1, 2, 2, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 3, 5], [1, 2, 3, 4]]
  | 13, 0, 1, 1, 2, 4, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]
  | 13, 0, 1, 2, 2, 4, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 3, 4], [1, 2, 3, 5], [0, 1, 2, 3]]
  | 13, 1, 1, 2, 2, 4, 5 => [[3, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]
  | 14, 0, 1, 1, 2, 2, 4 => [[1, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 3, 5], [1, 2, 3, 5]]
  | 14, 0, 1, 1, 2, 2, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 3, 5], [1, 2, 3, 4]]
  | 14, 0, 1, 1, 2, 4, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 3, 4, 5], [0, 1, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]
  | 14, 0, 1, 2, 2, 4, 5 => [[1, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 3, 4], [1, 2, 3, 5], [0, 1, 2, 3]]
  | 14, 1, 1, 2, 2, 4, 5 => [[3, 4, 5], [0, 2, 4, 5], [0, 1, 4, 5], [0, 1, 4, 5], [0, 1, 2, 3], [1, 2, 3, 4]]
  | 15, 0, 0, 1, 1, 2, 2 => [[1, 4, 5], [1, 2, 3, 5], [0, 2, 4, 5], [0, 2, 3, 4], [0, 1, 3, 5], [0, 1, 3, 4]]
  | 15, 0, 0, 1, 1, 2, 3 => [[3, 4, 5], [1, 2, 3, 5], [0, 2, 4, 5], [0, 2, 3, 4], [0, 1, 3, 5], [0, 1, 2, 4]]
  | 15, 0, 0, 1, 2, 2, 3 => [[3, 4, 5], [1, 2, 3, 5], [0, 2, 4, 5], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 2, 4]]
  | 15, 0, 1, 1, 2, 2, 3 => [[1, 4, 5], [2, 3, 4, 5], [0, 2, 3, 5], [0, 1, 3, 4], [0, 1, 3, 5], [0, 1, 2, 4]]
  | _, _, _, _, _, _, _ => [[], [], [], [], [], []]

def k6Spec3CheckProf (p : ℕ) : Bool :=
  all6 fun f0 => all6 fun f1 => if Nat.blt f1 f0 then true else
  all6 fun f2 => if Nat.blt f2 f1 then true else
  all6 fun f3 => if Nat.blt f3 f2 then true else
  all6 fun f4 => if Nat.blt f4 f3 then true else
  all6 fun f5 => if Nat.blt f5 f4 then true else
    let u := fun c => (if Nat.beq f0 c then 1 else 0) + (if Nat.beq f1 c then 1 else 0) + (if Nat.beq f2 c then 1 else 0) + (if Nat.beq f3 c then 1 else 0) + (if Nat.beq f4 c then 1 else 0) + (if Nat.beq f5 c then 1 else 0)
    if !(all6 fun c => Nat.ble (u c) (k6K3 (k6ProfW p c))) then true else
    let ms := k6Spec3Sch p f0 f1 f2 f3 f4 f5
    k6StaticSchOk (k6ProfW p)
      [(10, 1, 3, [f0], ms.getD 0 []), (10, 1, 4, [f1], ms.getD 1 []),
       (10, 1, 4, [f2], ms.getD 2 []), (10, 1, 4, [f3], ms.getD 3 []),
       (10, 1, 4, [f4], ms.getD 4 []), (10, 1, 4, [f5], ms.getD 5 [])]
lemma k6Spec3Check_12 : k6Spec3CheckProf 12 = true := rfl
lemma k6Spec3Check_13 : k6Spec3CheckProf 13 = true := rfl
lemma k6Spec3Check_14 : k6Spec3CheckProf 14 = true := rfl
lemma k6Spec3Check_15 : k6Spec3CheckProf 15 = true := rfl

def k6Spec4Sch (f0 f1 f2 f3 a b : ℕ) : List (List ℕ) :=
  let key := ((((f0 * 6 + f1) * 6 + f2) * 6 + f3) * 6 + a) * 6 + b
  (if Nat.blt key 3651 then (if Nat.blt key 3143 then (if Nat.blt key 1895 then (if Nat.blt key 1853 then (if Nat.blt key 1829 then (if Nat.blt key 1823 then (if Nat.beq key 1822 then [[1, 2, 3], [0, 2, 4, 5], [1, 3, 4, 5], [0, 1, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1823 then [[1, 2, 3], [0, 2, 4, 5], [1, 3, 4, 5], [0, 1, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 1852 then (if Nat.beq key 1829 then [[1, 2, 3], [0, 2, 4, 5], [1, 3, 4, 5], [0, 1, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1852 then [[1, 2, 3], [0, 3, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 1887 then (if Nat.blt key 1865 then (if Nat.beq key 1853 then [[1, 2, 3], [0, 3, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1865 then [[1, 2, 3], [0, 3, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 1889 then (if Nat.beq key 1887 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1889 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])))) else (if Nat.blt key 2105 then (if Nat.blt key 1924 then (if Nat.blt key 1923 then (if Nat.beq key 1895 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1923 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 1930 then (if Nat.beq key 1924 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 1930 then [[1, 2, 3], [0, 2, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 2355 then (if Nat.blt key 2140 then (if Nat.beq key 2105 then [[1, 2, 3], [0, 3, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 2140 then [[1, 2, 3], [0, 3, 4, 5], [1, 2, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 3142 then (if Nat.beq key 2355 then [[1, 2, 3], [0, 3, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3142 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]))))) else (if Nat.blt key 3392 then (if Nat.blt key 3191 then (if Nat.blt key 3177 then (if Nat.blt key 3161 then (if Nat.beq key 3143 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3161 then [[1, 2, 3], [0, 1, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 3179 then (if Nat.beq key 3177 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 2]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3179 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 2]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 3214 then (if Nat.blt key 3213 then (if Nat.beq key 3191 then [[1, 2, 3], [1, 3, 4, 5], [0, 1, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3213 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 2]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 3226 then (if Nat.beq key 3214 then [[1, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 2]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3226 then [[1, 2, 3], [1, 3, 4, 5], [0, 1, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])))) else (if Nat.blt key 3430 then (if Nat.blt key 3401 then (if Nat.blt key 3395 then (if Nat.beq key 3392 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3395 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 3428 then (if Nat.beq key 3401 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3428 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 3644 then (if Nat.blt key 3436 then (if Nat.beq key 3430 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3436 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 3645 then (if Nat.beq key 3644 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 4]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 3645 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [0, 4]] else [[], [], [], [], [], [], []])))))) else (if Nat.blt key 11212 then (if Nat.blt key 10983 then (if Nat.blt key 10937 then (if Nat.blt key 10912 then (if Nat.blt key 4940 then (if Nat.beq key 3651 then [[1, 2, 3], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 4940 then [[1, 2, 3], [0, 1, 2, 4], [1, 2, 3, 5], [1, 2, 3, 4], [0, 3, 5], [4, 5], [0, 4]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 10913 then (if Nat.beq key 10912 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 10913 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 10949 then (if Nat.blt key 10947 then (if Nat.beq key 10937 then [[0, 2, 3], [1, 3, 4, 5], [1, 3, 4, 5], [0, 2, 4, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 10947 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [2, 4]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 10967 then (if Nat.beq key 10949 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 10967 then [[2, 3, 4], [0, 1, 4, 5], [1, 3, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])))) else (if Nat.blt key 11165 then (if Nat.blt key 11002 then (if Nat.blt key 10984 then (if Nat.beq key 10983 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [2, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 10984 then [[0, 2, 3], [0, 1, 4, 5], [0, 1, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 11162 then (if Nat.beq key 11002 then [[2, 3, 5], [0, 1, 4, 5], [1, 3, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 11162 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [3, 4]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 11198 then (if Nat.blt key 11177 then (if Nat.beq key 11165 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3], [4, 5], [3, 4]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 11177 then [[2, 3, 4], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 11200 then (if Nat.beq key 11198 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [3, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 11200 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 4, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [3, 5]] else [[], [], [], [], [], [], []]))))) else (if Nat.blt key 18973 then (if Nat.blt key 12710 then (if Nat.blt key 11415 then (if Nat.blt key 11414 then (if Nat.beq key 11212 then [[2, 3, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 11414 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [4, 5]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 11427 then (if Nat.beq key 11415 then [[0, 2, 3], [0, 1, 4, 5], [1, 2, 3, 5], [1, 2, 3, 4], [0, 2, 3], [4, 5], [4, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 11427 then [[2, 3, 4], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 1]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 18941 then (if Nat.blt key 18937 then (if Nat.beq key 12710 then [[0, 2, 3], [1, 2, 4, 5], [1, 2, 3, 5], [0, 1, 3, 4], [0, 2, 3], [4, 5], [4, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 18937 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 18947 then (if Nat.beq key 18941 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [3, 4]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 18947 then [[1, 3, 4], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 5], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []])))) else (if Nat.blt key 19191 then (if Nat.blt key 18982 then (if Nat.blt key 18976 then (if Nat.beq key 18973 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [2, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 18976 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [3, 5]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 19189 then (if Nat.beq key 18982 then [[1, 3, 5], [0, 1, 4, 5], [1, 2, 4, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 3]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 19189 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [2, 4]] else [[], [], [], [], [], [], []]))) else (if Nat.blt key 20485 then (if Nat.blt key 19197 then (if Nat.beq key 19191 then [[0, 1, 3], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [4, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 19197 then [[1, 3, 5], [0, 1, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 2, 3], [4, 5], [0, 4]] else [[], [], [], [], [], [], []])) else (if Nat.blt key 20486 then (if Nat.beq key 20485 then [[0, 1, 3], [1, 2, 4, 5], [0, 2, 3, 5], [1, 2, 3, 4], [0, 3, 4], [4, 5], [2, 5]] else [[], [], [], [], [], [], []]) else (if Nat.blt key 20492 then (if Nat.beq key 20486 then [[0, 1, 3], [1, 2, 4, 5], [0, 2, 3, 5], [1, 2, 3, 4], [0, 3, 4], [4, 5], [3, 5]] else [[], [], [], [], [], [], []]) else (if Nat.beq key 20492 then [[0, 1, 3], [1, 2, 4, 5], [1, 2, 3, 5], [0, 2, 3, 4], [0, 3, 4], [4, 5], [0, 5]] else [[], [], [], [], [], [], []]))))))))

def k6Spec4Check : Bool :=
  all6 fun f0 => all6 fun f1 => if Nat.blt f1 f0 then true else
  all6 fun f2 => if Nat.blt f2 f1 then true else
  all6 fun f3 => if Nat.blt f3 f2 then true else
  all6 fun a => all6 fun b => if Nat.ble b a then true else
    let u := fun c => (if Nat.beq f0 c then 1 else 0) + (if Nat.beq f1 c then 1 else 0) + (if Nat.beq f2 c then 1 else 0) + (if Nat.beq f3 c then 1 else 0) + (if Nat.beq a c then 1 else 0) + (if Nat.beq b c then 1 else 0)
    if !(all6 fun c => Nat.ble (u c) (k6K3 (k6ProfW 12 c))) then true else
    let ms := k6Spec4Sch f0 f1 f2 f3 a b
    k6StaticSchOk (k6ProfW 12)
      [(10, 1, 3, [f0], ms.getD 0 []), (10, 1, 4, [f1], ms.getD 1 []),
       (10, 1, 4, [f2], ms.getD 2 []), (10, 1, 4, [f3], ms.getD 3 []),
       (9, 1, 3, [1], ms.getD 4 []), (9, 1, 2, [0], ms.getD 5 []),
       (8, 2, 2, [a, b], ms.getD 6 [])]
lemma k6Spec4Check_true : k6Spec4Check = true := rfl

end E19K6Dec

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

/-- Universal strengthened pair-counting identity for `n_4 = 2` linear spaces on `Fin 13`:
for any subset `T ⊆ Fin 13` with complement `H = univ \ T`,
`6 * |L_3| + 12 + ∑_{b ∈ L_3} |b ∩ T|(|b ∩ T| - 1) ≤ |H|(|H| - 1) + 2 * ∑_{v ∈ T} (2 d_3(v) + d_4(v))`. -/
lemma strengthened_pair_count (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (T : (Finset (Fin 13))) :
    let L3 := L.filter fun b => 3 ≤ b.card
    let H := Finset.univ \ T
    let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
    let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
    6 * L3.card + 12 + ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) ≤
      H.card * (H.card - 1) + 2 * ∑ v ∈ T, (2 * d3 v + d4 v) := by
  intro L3 H d3 d4
  have hb4 : ∀ b ∈ L3, b.card = 3 ∨ b.card = 4 := fun b hb => by
    have hbL := (mem_filter.mp hb).1; have h3 := (mem_filter.mp hb).2
    by_cases h1 : b = b₁; · exact Or.inr (h1 ▸ hb1c)
    · by_cases h2 : b = b₂; · exact Or.inr (h2 ▸ hb2c)
      · have := hb3 b hbL h1 h2; omega
  have hL4_eq : (L.filter fun b => b.card = 4) = {b₁, b₂} := by
    ext b; simp only [mem_filter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hbL, hc4⟩; by_contra hne; push Not at hne
      have := hb3 b hbL hne.1 hne.2; omega
    · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  -- 1. Pointwise identity: b*(b-1) + a*(a-1) = c*(c-1) + 2*a*(b-1) where a = |b∩T|, c = |b∩H|
  have hpt : ∀ b ∈ L3, b.card * (b.card - 1) + (b ∩ T).card * ((b ∩ T).card - 1) =
      (b ∩ H).card * ((b ∩ H).card - 1) + 2 * (b ∩ T).card * (b.card - 1) := fun b hb => by
    have hsplit : (b ∩ T).card + (b ∩ H).card = b.card := by
      have hd : Disjoint (b ∩ T) (b ∩ H) := disjoint_left.mpr fun x h1 h2 =>
        (mem_sdiff.mp (mem_inter.mp h2).2).2 (mem_inter.mp h1).2
      rw [← card_union_of_disjoint hd]
      congr 1; ext x; simp only [mem_union, mem_inter, mem_sdiff, mem_univ, true_and, H]
      tauto
    rcases hb4 b hb with h3 | h4
    · rw [h3] at hsplit ⊢
      have hH : (b ∩ H).card = 3 - (b ∩ T).card := by omega
      rw [hH]
      have : (b ∩ T).card ≤ 3 := by omega
      interval_cases h : (b ∩ T).card <;> omega
    · rw [h4] at hsplit ⊢
      have hH : (b ∩ H).card = 4 - (b ∩ T).card := by omega
      rw [hH]
      have : (b ∩ T).card ≤ 4 := by omega
      interval_cases h : (b ∩ T).card <;> omega
  -- 2. Sum of b*(b-1) over L3 equals 6 * L3.card + 12
  have hsum_bb : ∑ b ∈ L3, b.card * (b.card - 1) = 6 * L3.card + 12 := by
    have h1 : ∀ b ∈ L3, b.card * (b.card - 1) = 6 + (if b = b₁ then 6 else 0) + (if b = b₂ then 6 else 0) :=
      fun b hb => by
        by_cases h1 : b = b₁
        · subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
        · by_cases h2 : b = b₂
          · subst h2; rw [hb2c, if_neg h1, if_pos rfl]
          · have h3 : b.card = 3 := by have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2; omega
            rw [h3, if_neg h1, if_neg h2]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul]
    simp [hb1L3, hb2L3]; omega
  -- 3. Ordered pairs inside H: ∑ b ∈ L3, |b ∩ H|*(|b ∩ H|-1) ≤ |H|*(|H|-1)
  have hsum_H : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
    let P (S : (Finset (Fin 13))) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hPcard : ∀ S : (Finset (Fin 13)), (P S).card = S.card * (S.card - 1) := fun S => by
      have h1 : (S ×ˢ S).card = (P S).card + ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card :=
        (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
      have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
        refine card_bij (fun p _ => p.1)
          (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
          (fun p1 h1 p2 h2 heq => by
            have e1 : p1.1 = p1.2 := not_ne_iff.mp (mem_filter.mp h1).2
            have e2 : p2.1 = p2.2 := not_ne_iff.mp (mem_filter.mp h2).2
            exact Prod.ext heq (e1.symm.trans (heq.trans e2)))
          (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
      rw [card_product, hdiag] at h1
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0] at h1 ⊢; omega
      · have : S.card * (S.card - 1) + S.card = S.card * S.card := by
          cases h : S.card with | zero => omega | succ k => simp [Nat.mul_succ]
        omega
    have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => P (b ∩ H)) := by
      intro a ha b hb hab
      rw [Function.onFun, disjoint_left]
      intro p hp1 hp2
      have hne := (mem_filter.mp hp1).2
      have h1a := (mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1
      have h2a := (mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1
      have h1b := (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1
      have h2b := (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1
      have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨h1a, h1b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2a, h2b⟩))
      have hle := (card_le_card hsub).trans (hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab)
      rw [card_pair hne] at hle; omega
    have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
           (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
    calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
        = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
      _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisj).symm
      _ ≤ (P H).card := card_le_card hsubH
      _ = H.card * (H.card - 1) := hPcard H
  -- 4. Double counting: ∑ b ∈ L3, |b ∩ T| * (|b| - 1) = ∑ v ∈ T, (2 * d3 v + d4 v)
  have hsum_T : ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) = ∑ v ∈ T, (2 * d3 v + d4 v) := by
    calc ∑ b ∈ L3, (b ∩ T).card * (b.card - 1)
        = ∑ b ∈ L3, ∑ v ∈ T, (if v ∈ b then b.card - 1 else 0) := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul]
            congr 2; ext x; simp only [mem_inter, mem_filter]; tauto
      _ = ∑ v ∈ T, ∑ b ∈ L3, (if v ∈ b then b.card - 1 else 0) := Finset.sum_comm
      _ = ∑ v ∈ T, (2 * d3 v + d4 v) := sum_congr rfl fun v _ => by
            have h1 : ∀ b ∈ L3, (if v ∈ b then b.card - 1 else 0) =
                (if v ∈ b then 2 else 0) + (if v ∈ b ∧ b.card = 4 then 1 else 0) := fun b hb => by
              rcases hb4 b hb with h3 | h4
              · by_cases hvb : v ∈ b <;> simp [h3, hvb]
              · by_cases hvb : v ∈ b <;> simp [h4, hvb]
            rw [sum_congr rfl h1, sum_add_distrib, ← sum_filter, ← sum_filter]
            simp only [sum_const, smul_eq_mul, mul_one]
            have heq4 : (L3.filter fun b => v ∈ b ∧ b.card = 4) =
                (L.filter fun b => b.card = 4).filter fun b => v ∈ b := by
              ext b; simp only [L3, mem_filter]; constructor
              · rintro ⟨⟨hbL, _⟩, hvb, h4⟩; exact ⟨⟨hbL, h4⟩, hvb⟩
              · rintro ⟨⟨hbL, h4⟩, hvb⟩; exact ⟨⟨hbL, by omega⟩, hvb, h4⟩
            rw [heq4]; dsimp only [d3, d4]; omega
  have htot : (∑ b ∈ L3, b.card * (b.card - 1)) + (∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1)) =
      (∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)) + 2 * ∑ b ∈ L3, (b ∩ T).card * (b.card - 1) := by
    rw [← sum_add_distrib, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    have := hpt b hb; rw [Nat.mul_assoc] at this; exact this
  rw [hsum_bb, hsum_T] at htot
  omega

/-- Generalized `ind3free_block_deg_ge` for any number of colors `k`. -/
lemma ind3free_block_deg_ge_any {k : ℕ} (L3 : Finset (Finset (Fin 13)))
    (hInd3Free : ¬ ∃ A ∈ L3, ∃ B ∈ L3, ∃ C ∈ L3, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (c3 : ↑L3 → Fin k)
    (hc3_prop : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (B0 : (Finset (Fin 13))) (hB0 : B0 ∈ L3) :
    (Finset.univ.filter fun c : Fin k => c ≠ c3 ⟨B0, hB0⟩ ∧
      2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card).card ≤
    ∑ v ∈ B0, ((L3.filter fun b => v ∈ b).card - 1) := by
  let C2 := Finset.univ.filter fun c : Fin k => c ≠ c3 ⟨B0, hB0⟩ ∧
    2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card
  let Hit := (L3.erase B0).filter fun B => (B0 ∩ B).Nonempty
  have hC2_le : C2.card ≤ Hit.card := by
    have hex : ∀ c ∈ C2, ∃ B ∈ Hit, ∃ hb : B ∈ L3, c3 ⟨B, hb⟩ = c := fun c hc => by
      have hne := (mem_filter.mp hc).2.1
      have h2 := (mem_filter.mp hc).2.2
      obtain ⟨A1, hA1, A2, hA2, hA12⟩ := one_lt_card.mp (by omega : 1 < (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card)
      have hA1L := (mem_filter.mp hA1).1; have hA1c := (mem_filter.mp hA1).2.choose_spec
      have hA2L := (mem_filter.mp hA2).1; have hA2c := (mem_filter.mp hA2).2.choose_spec
      have hA1_ne : A1 ≠ B0 := fun h => hne (by subst h; exact hA1c.symm)
      have hA2_ne : A2 ≠ B0 := fun h => hne (by subst h; exact hA2c.symm)
      have hd12 : Disjoint A1 A2 := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne_int
        exact hc3_prop ⟨A1, hA1L⟩ ⟨A2, hA2L⟩ (fun h => hA12 (Subtype.mk.inj h))
          (Finset.nonempty_iff_ne_empty.mpr hne_int) (hA1c.trans hA2c.symm)
      by_cases h1 : (B0 ∩ A1).Nonempty
      · exact ⟨A1, mem_filter.mpr ⟨mem_erase.mpr ⟨hA1_ne, hA1L⟩, h1⟩, hA1L, hA1c⟩
      · by_cases h2' : (B0 ∩ A2).Nonempty
        · exact ⟨A2, mem_filter.mpr ⟨mem_erase.mpr ⟨hA2_ne, hA2L⟩, h2'⟩, hA2L, hA2c⟩
        · exfalso
          rw [Finset.not_nonempty_iff_eq_empty] at h1 h2'
          exact hInd3Free ⟨B0, hB0, A1, hA1L, A2, hA2L,
            Finset.disjoint_iff_inter_eq_empty.mpr h1, Finset.disjoint_iff_inter_eq_empty.mpr h2', hd12⟩
    refine card_le_card_of_injOn (fun c => if h : c ∈ C2 then (hex c h).choose else B0)
      (fun c hc => by
        have hc' : c ∈ C2 := mem_coe.mp hc
        simp only [dif_pos hc']; exact mem_coe.mpr (hex c hc').choose_spec.1)
      (fun c1 h1 c2 h2 heq => by
        have h1' : c1 ∈ C2 := mem_coe.mp h1; have h2' : c2 ∈ C2 := mem_coe.mp h2
        simp only [dif_pos h1', dif_pos h2'] at heq
        obtain ⟨_, hb1, hc1⟩ := (hex c1 h1').choose_spec
        obtain ⟨_, hb2, hc2⟩ := (hex c2 h2').choose_spec
        have hsub : (⟨(hex c1 h1').choose, hb1⟩ : ↑L3) = ⟨(hex c2 h2').choose, hb2⟩ := Subtype.ext heq
        rw [← hc1, ← hc2, hsub])
  have hHit_le : Hit.card ≤ ∑ v ∈ B0, ((L3.filter fun b => v ∈ b).card - 1) := by
    have hsub : Hit ⊆ B0.biUnion fun v => (L3.erase B0).filter fun b => v ∈ b := fun B hB => by
      obtain ⟨v, hv⟩ := (mem_filter.mp hB).2
      exact mem_biUnion.mpr ⟨v, (mem_inter.mp hv).1, mem_filter.mpr ⟨(mem_filter.mp hB).1, (mem_inter.mp hv).2⟩⟩
    calc Hit.card ≤ (B0.biUnion fun v => (L3.erase B0).filter fun b => v ∈ b).card := card_le_card hsub
      _ ≤ ∑ v ∈ B0, ((L3.erase B0).filter fun b => v ∈ b).card := card_biUnion_le
      _ = ∑ v ∈ B0, ((L3.filter fun b => v ∈ b).card - 1) := sum_congr rfl fun v hv => by
        have heq : (L3.erase B0).filter (fun b => v ∈ b) = (L3.filter fun b => v ∈ b).erase B0 := by
          ext b; simp only [mem_filter, mem_erase]; tauto
        rw [heq, card_erase_of_mem (mem_filter.mpr ⟨hB0, hv⟩)]
  exact hC2_le.trans hHit_le

set_option maxHeartbeats 600000 in
/-- Master static-schedule closer for `k = 6` `Ind3Free`: converts any `Sch : Fin 13 → Finset (Fin 6)`
satisfying the staircase condition under `k6ScVal` into `False` via `build_precover_dynamic_future`
and `close_of_k6_block4_star`. -/
lemma close_of_k6_static_schedule (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, ((L.filter fun b => 3 ≤ b.card).filter fun b =>
      ∃ hb : b ∈ L.filter fun b => 3 ≤ b.card, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (s : Fin 13) (B4 : (Finset (Fin 13))) (hB4L : B4 ∈ L) (hB4c : B4.card = 4)
    (need : Fin 13 → ℕ)
    (hnd_sQ : ∀ v ∈ insert s B4, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 7)
    (hnd_oth : ∀ v : Fin 13, v ∉ insert s B4 →
      7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (Sch : Fin 13 → Finset (Fin 6))
    (hSch_card : ∀ v : Fin 13, (Sch v).card = need v)
    (hSch_disj : ∀ v : Fin 13, ∀ c ∈ Sch v, v ∉ colorSupp c3 c)
    (hSch_stair : ∀ c : Fin 6, ∀ b : ℕ,
      ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v =>
        k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
          (need v) (colorSupp c3 c).card
          (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card ≤ b).card ≤ b) :
    False := by
  let L3 := L.filter fun b => 3 ≤ b.card
  let Scm (c : Fin 6) : (Finset (Fin 13)) := colorSupp c3 c
  let A (c : Fin 6) : (Finset (Fin 13)) := Finset.univ.filter fun v : Fin 13 => c ∈ Sch v
  have hneed_cov : ∀ v : Fin 13, need v ≤ (Finset.univ.filter fun c : Fin 6 => v ∈ A c).card := fun v => by
    have heq : (Finset.univ.filter fun c : Fin 6 => v ∈ A c) = Sch v := by
      ext c; simp [A]
    rw [heq, hSch_card v]
  have hAv_lb : ∀ (v : Fin 13) (c : Fin 6), v ∉ Scm c →
      (if 6 ≤ (Scm c).card then
        (L.filter fun e => e.card = 2 ∧ v ∈ e).card + (L3.filter fun b => v ∈ b).card - (Scm c).card
      else (L.filter fun e => e.card = 2 ∧ v ∈ e).card - (Scm c).card) ≤
      ((L.filter fun e => e.card = 2 ∧ v ∈ e).filter fun e => Disjoint e (Scm c)).card := fun v c hvnot => by
    split_ifs with h6
    · -- Since (Scm c).card ≥ 6 and each block has size ≤ 4, color class c has size ≥ 2 (hence = 2)!
      let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
      have hCc2 : 1 < Cc.card := by
        by_contra hle1; push Not at hle1
        have hcard_le4 : (Scm c).card ≤ 4 := by
          rcases Nat.eq_zero_or_pos Cc.card with h0 | h1
          · have hE : Cc = ∅ := card_eq_zero.mp h0
            have hS0 : Scm c = ∅ := by
              ext x; simp only [Scm, mem_colorSupp, notMem_empty, iff_false]; rintro ⟨B, hBc, hxB⟩
              have : B.1 ∈ Cc := mem_filter.mpr ⟨B.2, B.2, hBc⟩
              rw [hE] at this; exact notMem_empty _ this
            rw [hS0]; simp
          · obtain ⟨B, hB⟩ := card_eq_one.mp (by omega : Cc.card = 1)
            have hBL3 : B ∈ L3 := (mem_filter.mp (hB ▸ mem_singleton_self B)).1
            have hS_sub : Scm c ⊆ B := fun x hx => by
              obtain ⟨B', hB'c, hxB'⟩ := mem_colorSupp.mp hx
              have : B'.1 ∈ Cc := mem_filter.mpr ⟨B'.2, B'.2, hB'c⟩
              rw [hB, mem_singleton] at this; exact this ▸ hxB'
            exact (card_le_card hS_sub).trans (hb4 B (mem_filter.mp hBL3).1)
        omega
      obtain ⟨B1, hB1, B2, hB2, hB12⟩ := one_lt_card.mp hCc2
      have hB1L3 := (mem_filter.mp hB1).1; have hB1c := (mem_filter.mp hB1).2.choose_spec
      have hB2L3 := (mem_filter.mp hB2).1; have hB2c := (mem_filter.mp hB2).2.choose_spec
      have hCc_eq : Cc = {B1, B2} := by
        have hsub : ({B1, B2} : Finset (Finset (Fin 13))) ⊆ Cc := insert_subset hB1 (singleton_subset_iff.mpr hB2)
        have hle := hc3_le2 c
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hB12]; exact hle)).symm
      have hScm_eq : Scm c = B1 ∪ B2 := by
        ext x; simp only [Scm, mem_colorSupp, mem_union]
        constructor
        · rintro ⟨B, hBc, hxB⟩
          have hmem : B.1 ∈ Cc := mem_filter.mpr ⟨B.2, B.2, hBc⟩
          rw [hCc_eq, mem_insert, mem_singleton] at hmem
          rcases hmem with h1 | h2; exact Or.inl (h1 ▸ hxB); exact Or.inr (h2 ▸ hxB)
        · rintro (hx | hx)
          · exact ⟨⟨B1, hB1L3⟩, hB1c, hx⟩
          · exact ⟨⟨B2, hB2L3⟩, hB2c, hx⟩
      have hd12 : Disjoint B1 B2 := by
        rw [Finset.disjoint_iff_inter_eq_empty]
        by_contra hne
        exact hc3 ⟨B1, hB1L3⟩ ⟨B2, hB2L3⟩ (fun h => hB12 (Subtype.mk.inj h))
          (Finset.nonempty_iff_ne_empty.mpr hne) (hB1c.trans hB2c.symm)
      rw [hScm_eq] at hvnot ⊢
      exact ind3free_avail_lb L hlin L3 Subset.rfl hInd3Free B1 B2 hB1L3 hB2L3 hd12 v hvnot
    · exact avail_lb_nohit L (Scm c) v hvnot
  have hstair : ∀ t : Fin 6, ∃ (r : ℕ) (f : Fin r → Fin 13),
      Function.Injective f ∧ A t = Finset.univ.image f ∧
      ∀ i : Fin r,
        (i.1 + 1) + min
          (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card
          (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
          ((L.filter fun e => e.card = 2 ∧ f i ∈ e).filter fun e => Disjoint e (Scm t)).card := fun t => by
    let score (v : Fin 13) : ℕ :=
      k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card (L3.filter fun b => v ∈ b).card
        (need v) (Scm t).card
        (Finset.univ.filter fun c2 : Fin 6 => c2.1 < t.1 ∧ v ∉ Scm c2).card
    obtain ⟨r, f, hfinj, hfimg, hfi⟩ := exists_staircase_enum (A t) score (hSch_stair t)
    refine ⟨r, f, hfinj, hfimg, fun i => ?_⟩
    have hfiA : f i ∈ A t := hfimg ▸ mem_image_of_mem f (mem_univ i)
    have hfiS : t ∈ Sch (f i) := (mem_filter.mp hfiA).2
    have hvnot : f i ∉ Scm t := hSch_disj (f i) t hfiS
    have h1 := hfi i
    have hav := hAv_lb (f i) t hvnot
    have hmin : min (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card
        (need (f i) - 1 - (Finset.univ.filter fun t' : Fin 6 => t.1 < t'.1 ∧ f i ∈ A t').card) ≤
        min (need (f i) - 1) (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card := by
      omega
    have hsc_le : score (f i) + min (need (f i) - 1)
        (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card ≤
        (if 6 ≤ (Scm t).card then
          (L.filter fun e => e.card = 2 ∧ f i ∈ e).card + (L3.filter fun b => f i ∈ b).card - (Scm t).card
        else (L.filter fun e => e.card = 2 ∧ f i ∈ e).card - (Scm t).card) := by
      dsimp only [score, k6ScVal]
      have hpos : 1 ≤ score (f i) := by have := hfi i; omega
      dsimp only [score, k6ScVal] at hpos
      -- Convert Nat.ble to ≤
      let rb := (Finset.univ.filter fun t' : Fin 6 => t'.1 < t.1 ∧ f i ∉ Scm t').card
      have hble1 : Nat.ble 6 (Scm t).card = true ↔ 6 ≤ (Scm t).card := Iff.of_eq Nat.ble_eq
      have hble2 : Nat.ble (need (f i) - 1) rb = true ↔ need (f i) - 1 ≤ rb := Iff.of_eq Nat.ble_eq
      change (if Nat.ble 6 (Scm t).card = true then
          (L.filter fun e => e.card = 2 ∧ f i ∈ e).card + (L3.filter fun b => f i ∈ b).card - (Scm t).card
        else (L.filter fun e => e.card = 2 ∧ f i ∈ e).card - (Scm t).card) -
          (if Nat.ble (need (f i) - 1) rb = true then need (f i) - 1 else rb) + min (need (f i) - 1) rb ≤ _
      change 1 ≤ (if Nat.ble 6 (Scm t).card = true then
          (L.filter fun e => e.card = 2 ∧ f i ∈ e).card + (L3.filter fun b => f i ∈ b).card - (Scm t).card
        else (L.filter fun e => e.card = 2 ∧ f i ∈ e).card - (Scm t).card) -
          (if Nat.ble (need (f i) - 1) rb = true then need (f i) - 1 else rb) at hpos
      by_cases h6 : 6 ≤ (Scm t).card
      · have hb1 : Nat.ble 6 (Scm t).card = true := hble1.mpr h6
        rw [if_pos h6]; rw [hb1] at hpos ⊢; simp only [ite_true] at hpos ⊢
        by_cases hm : need (f i) - 1 ≤ rb
        · have hb2 : Nat.ble (need (f i) - 1) rb = true := hble2.mpr hm
          rw [hb2] at hpos ⊢; simp only [ite_true] at hpos ⊢; omega
        · have hb2 : Nat.ble (need (f i) - 1) rb = false := by
            cases h : Nat.ble (need (f i) - 1) rb; rfl; exact absurd (hble2.mp h) hm
          rw [hb2] at hpos ⊢; simp only [Bool.false_eq_true, ite_false] at hpos ⊢; omega
      · have hb1 : Nat.ble 6 (Scm t).card = false := by
          cases h : Nat.ble 6 (Scm t).card; rfl; exact absurd (hble1.mp h) h6
        rw [if_neg h6]; rw [hb1] at hpos ⊢; simp only [Bool.false_eq_true, ite_false] at hpos ⊢
        by_cases hm : need (f i) - 1 ≤ rb
        · have hb2 : Nat.ble (need (f i) - 1) rb = true := hble2.mpr hm
          rw [hb2] at hpos ⊢; simp only [ite_true] at hpos ⊢; omega
        · have hb2 : Nat.ble (need (f i) - 1) rb = false := by
            cases h : Nat.ble (need (f i) - 1) rb; rfl; exact absurd (hble2.mp h) hm
          rw [hb2] at hpos ⊢; simp only [Bool.false_eq_true, ite_false] at hpos ⊢; omega
    exact (Nat.add_le_add h1 hmin).trans (hsc_le.trans hav)
  obtain ⟨M0, hM0_sub, hM0_match, hM0_disjS, hM0_pdisj, hM0_cov⟩ :=
    build_precover_dynamic_future L Scm (Equiv.refl (Fin 6)) (Equiv.refl (Fin 6)).injective need A hneed_cov hstair
  have hM0_disjB : ∀ A : ↑L3, ∀ e ∈ M0 (c3 A), Disjoint A.1 e := fun A e he =>
    disjoint_left.mpr fun x hxA hxe =>
      disjoint_right.mp (hM0_disjS (c3 A) e he) (mem_colorSupp.mpr ⟨A, rfl, hxA⟩) hxe
  have hrem_le : ∀ v : Fin 13,
      ((L.filter fun e => e.card = 2 ∧ v ∈ e) \ Finset.univ.biUnion M0).card ≤
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v := fun v => by
    have hsd := card_sdiff_add_card_inter (L.filter fun e => e.card = 2 ∧ v ∈ e) (Finset.univ.biUnion M0)
    have hcov_v := hM0_cov v
    omega
  exact close_of_k6_block4_star L hsize hlin hcov hb4 hMcore c3 hc3 M0
    hM0_sub hM0_match hM0_disjB hM0_pdisj s B4 hB4L hB4c
    (fun v hv => (hrem_le v).trans (hnd_sQ v hv))
    (fun v hv hgt => (hrem_le v).trans (hnd_oth v hv hgt))

/-- Dual soundness for `k6DualOkFast`: any subset `S ⊆ Fin 13` bounded by `capTot`, `capOut` (on
types `{0,1,2,6,7}`), and per-type counts `n0..n7` has total weight `≤ 60 * b`. -/
lemma k6DualOkFast_sound (capTot capOut b w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hok : k6DualOkFast capTot capOut b w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 = true)
    (S : (Finset (Fin 13))) (vType : Fin 13 → Fin 8)
    (hScard : S.card ≤ capTot)
    (hSout : (S.filter fun v => (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)).card ≤ capOut)
    (hcnt : ∀ t : Fin 8, (S.filter fun v => vType v = t).card ≤
      match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7) :
    ∑ v ∈ S, (match (vType v).1 with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7) ≤
      60 * b := by
  let wf (t : Fin 8) : ℕ := match t.1 with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7
  let nf (t : Fin 8) : ℕ := match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7
  have hsum_by_type : ∀ (g : Fin 8 → ℕ),
      ∑ v ∈ S, g (vType v) ≤ ∑ t : Fin 8, nf t * g t := fun g => by
    have hpart : ∑ v ∈ S, g (vType v) = ∑ t : Fin 8, ∑ v ∈ S.filter (fun v => vType v = t), g (vType v) := by
      rw [← sum_biUnion]
      · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 =>
          hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [hpart]
    refine sum_le_sum fun t _ => ?_
    calc ∑ v ∈ S.filter (fun v => vType v = t), g (vType v)
        = ∑ _v ∈ S.filter (fun v => vType v = t), g t := sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2]
      _ = (S.filter fun v => vType v = t).card * g t := by rw [sum_const, smul_eq_mul]
      _ ≤ nf t * g t := Nat.mul_le_mul_right _ (hcnt t)
  have hdual : ∀ lt lo : ℕ,
      k6DualTryLo capTot capOut (60 * b) w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 lt lo = true →
      ∑ v ∈ S, wf (vType v) ≤ 60 * b := fun lt lo hlo => by
    have hle := Nat.le_of_ble_eq_true hlo
    let isOut (v : Fin 13) : Prop := (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)
    let rem (t : Fin 8) : ℕ :=
      if t.1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ) then wf t - lt - lo else wf t - lt
    have hpt : ∀ v ∈ S, wf (vType v) ≤ lt + (if isOut v then lo else 0) + rem (vType v) := fun v _ => by
      dsimp only [isOut, rem]; split_ifs <;> omega
    have h1 : ∑ v ∈ S, wf (vType v) ≤ lt * S.card + lo * (S.filter isOut).card + ∑ v ∈ S, rem (vType v) := by
      calc ∑ v ∈ S, wf (vType v)
          ≤ ∑ v ∈ S, (lt + (if isOut v then lo else 0) + rem (vType v)) := sum_le_sum hpt
        _ = (∑ _v ∈ S, lt) + (∑ v ∈ S, if isOut v then lo else 0) + ∑ v ∈ S, rem (vType v) := by
            rw [sum_add_distrib, sum_add_distrib]
        _ = lt * S.card + lo * (S.filter isOut).card + ∑ v ∈ S, rem (vType v) := by
            rw [sum_const, smul_eq_mul, ← sum_filter, sum_const, smul_eq_mul]; ring
    have h2 : ∑ v ∈ S, rem (vType v) ≤ ∑ t : Fin 8, nf t * rem t := hsum_by_type rem
    have h3 : ∑ t : Fin 8, nf t * rem t =
        n0 * (w0 - lt - lo) + n1 * (w1 - lt - lo) + n2 * (w2 - lt - lo) +
        n3 * (w3 - lt) + n4 * (w4 - lt) + n5 * (w5 - lt) +
        n6 * (w6 - lt - lo) + n7 * (w7 - lt - lo) := by
      rw [Fin.sum_univ_eight]; simp [nf, rem, wf]
    have h4 : lt * S.card ≤ lt * capTot := Nat.mul_le_mul_left _ hScard
    have h5 : lo * (S.filter isOut).card ≤ lo * capOut := Nat.mul_le_mul_left _ hSout
    omega
  have htryLt : ∀ lt : ℕ,
      k6DualTryLt capTot capOut (60 * b) w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 lt = true →
      ∑ v ∈ S, wf (vType v) ≤ 60 * b := fun lt hlt => by
    dsimp only [k6DualTryLt] at hlt
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hlt
    rcases hlt with (((((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> exact hdual lt _ h
  dsimp only [k6DualOkFast] at hok
  by_cases h0 : Nat.ble (n0 * w0 + n1 * w1 + n2 * w2 + n3 * w3 + n4 * w4 + n5 * w5 + n6 * w6 + n7 * w7) (60 * b) = true
  · have hle := Nat.le_of_ble_eq_true h0
    have h1 := hsum_by_type wf
    have h2 : ∑ t : Fin 8, nf t * wf t =
        n0 * w0 + n1 * w1 + n2 * w2 + n3 * w3 + n4 * w4 + n5 * w5 + n6 * w6 + n7 * w7 := by
      rw [Fin.sum_univ_eight]; simp [nf, wf]
    exact h1.trans (h2 ▸ hle)
  · rw [if_neg (by simp [h0])] at hok
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hok
    rcases hok with ((((((((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;>
      exact htryLt _ h

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

lemma k6ScLo_ge_two : allN 16 (fun p => all8 fun t => all6 fun c => Nat.ble 2 (k6ScLo p t c)) = true := rfl

lemma k6ScLo_ge_two_val (p t c : ℕ) (hp : p < 16) (ht : t < 8) (hc : c < 6) : 2 ≤ k6ScLo p t c := by
  have h1 := (allN_true_iff _ _).mp k6ScLo_ge_two p hp
  have h2 := (all8_true_iff _).mp h1 t ht
  exact Nat.le_of_ble_eq_true ((all6_true_iff _).mp h2 c hc)

lemma k6ScLo_eq_formula_val (p t c : ℕ) (hp : p < 16) (ht : t < 8) (hc : c < 6) :
    k6ScLo p t c = k6ScLoFormula p t c := by
  have h1 := (allN_true_iff _ _).mp k6ScLo_eq_formula p hp
  have h2 := (all8_true_iff _).mp h1 t ht
  exact Nat.eq_of_beq_eq_true ((all6_true_iff _).mp h2 c hc)

lemma colorSupp_card_eq_sum {L3 : Finset (Finset (Fin 13))} {k : ℕ} (c3 : ↑L3 → Fin k)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) (c : Fin k) :
    (colorSupp c3 c).card =
      ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c), b.card := by
  let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
  have heq : colorSupp c3 c = Cc.biUnion id := by
    ext x; simp only [mem_colorSupp, mem_biUnion, mem_filter, id, Cc]
    constructor
    · rintro ⟨A, hAc, hxA⟩; exact ⟨A.1, ⟨A.2, A.2, hAc⟩, hxA⟩
    · rintro ⟨b, ⟨hbL3, _, hbc⟩, hxb⟩; exact ⟨⟨b, hbL3⟩, hbc, hxb⟩
  rw [heq, card_biUnion]
  · rfl
  · intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have haL3 := (mem_filter.mp ha).1; have hac := (mem_filter.mp ha).2.choose_spec
    have hbL3 := (mem_filter.mp hb).1; have hbc := (mem_filter.mp hb).2.choose_spec
    exact hc3 ⟨a, haL3⟩ ⟨b, hbL3⟩ (fun h => hab (Subtype.mk.inj h))
      (Finset.nonempty_iff_ne_empty.mpr hne) (hac.trans hbc.symm)

lemma colorSupp_comp_perm {L3 : Finset (Finset (Fin 13))} {k : ℕ} (c3 : ↑L3 → Fin k)
    (σ : Equiv.Perm (Fin k)) (c : Fin k) :
    colorSupp (σ ∘ c3) c = colorSupp c3 (σ.symm c) := by
  ext x; simp only [mem_colorSupp, Function.comp_apply]
  constructor
  · rintro ⟨A, hA, hx⟩; exact ⟨A, by rw [← hA, σ.symm_apply_apply], hx⟩
  · rintro ⟨A, hA, hx⟩; exact ⟨A, by rw [hA, σ.apply_symm_apply], hx⟩

lemma colorClass_card_comp_perm {L3 : Finset (Finset (Fin 13))} {k : ℕ} (c3 : ↑L3 → Fin k)
    (σ : Equiv.Perm (Fin k)) (c : Fin k) :
    (L3.filter fun b => ∃ hb : b ∈ L3, (σ ∘ c3) ⟨b, hb⟩ = c).card =
    (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = σ.symm c).card := by
  congr 1; ext b; simp only [mem_filter, Function.comp_apply]
  constructor
  · rintro ⟨hb, _, h⟩; exact ⟨hb, hb, by rw [← h, σ.symm_apply_apply]⟩
  · rintro ⟨hb, _, h⟩; exact ⟨hb, hb, by rw [h, σ.apply_symm_apply]⟩

private lemma eq_k6ProfW (p : ℕ) (a0 a1 a2 a3 a4 a5 : ℕ)
    (h : k6ProfW p 0 = a0 ∧ k6ProfW p 1 = a1 ∧ k6ProfW p 2 = a2 ∧ k6ProfW p 3 = a3 ∧ k6ProfW p 4 = a4 ∧ k6ProfW p 5 = a5)
    (f : Fin 6 → ℕ) (hf : f 0 = a0 ∧ f 1 = a1 ∧ f 2 = a2 ∧ f 3 = a3 ∧ f 4 = a4 ∧ f 5 = a5)
    (i : Fin 6) : f i = k6ProfW p i.1 := by
  fin_cases i
  · exact hf.1.trans h.1.symm
  · exact hf.2.1.trans h.2.1.symm
  · exact hf.2.2.1.trans h.2.2.1.symm
  · exact hf.2.2.2.1.trans h.2.2.2.1.symm
  · exact hf.2.2.2.2.1.trans h.2.2.2.2.1.symm
  · exact hf.2.2.2.2.2.trans h.2.2.2.2.2.symm

set_option maxHeartbeats 600000 in
/-- Pure arithmetic canonicalization of a descending weight tuple `w0 : Fin 6 → ℕ`. -/
private lemma k6_canon_profile_arith (L3c : ℕ) (hL3_lo : 9 ≤ L3c) (hL3_hi : L3c ≤ 12)
    (sz w0 : Fin 6 → ℕ) (j1 j2 : Fin 6)
    (hsz_b : ∀ i : Fin 6, sz i = 1 ∨ sz i = 2)
    (h12_sz : j1 = j2 → sz j1 = 2)
    (hsz_sum : sz 0 + sz 1 + sz 2 + sz 3 + sz 4 + sz 5 = L3c)
    (hw0_at : ∀ i : Fin 6, w0 i = 3 * sz i + (if i = j1 then 1 else 0) + (if i = j2 then 1 else 0))
    (hw0_desc : ∀ i j : Fin 6, i ≤ j → w0 j ≤ w0 i) :
    ∃ (p : ℕ) (ρ : Equiv.Perm (Fin 6)),
      p < 16 ∧ k6ProfL3 p = L3c ∧
      (∀ i : Fin 6, w0 (ρ.symm i) = k6ProfW p i.1) ∧
      (ρ j1).1 = k6ProfCB1 p ∧ (ρ j2).1 = k6ProfCB2 p := by
  have hfin6 : ∀ i : Fin 6, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 := by decide
  have hw0_ge6 : ∀ i : Fin 6, 6 ≤ w0 i ↔ sz i = 2 := fun i => by
    have h1 := hw0_at i; have h2 := hsz_b i; split_ifs at h1 <;> omega
  have hw0_lt6 : ∀ i : Fin 6, ¬ 6 ≤ w0 i → sz i = 1 := fun i h => by
    have h2 := hsz_b i; by_contra h1; exact h ((hw0_ge6 i).mpr (by omega))
  have hd01 := hw0_desc 0 1 (by decide)
  have hd12 := hw0_desc 1 2 (by decide)
  have hd23 := hw0_desc 2 3 (by decide)
  have hd34 := hw0_desc 3 4 (by decide)
  have hd45 := hw0_desc 4 5 (by decide)
  have hL_cases : L3c = 9 ∨ L3c = 10 ∨ L3c = 11 ∨ L3c = 12 := by omega
  have hsum6 : w0 0 + w0 1 + w0 2 + w0 3 + w0 4 + w0 5 = 3 * L3c + 2 := by
    have hsum : ∑ i : Fin 6, w0 i = 3 * (∑ i : Fin 6, sz i) + 2 := by
      rw [sum_congr rfl fun i _ => hw0_at i, sum_add_distrib, sum_add_distrib, ← mul_sum]
      simp
    rw [Fin.sum_univ_six, Fin.sum_univ_six, hsz_sum] at hsum; exact hsum
  by_cases h8 : w0 0 = 8
  · have hj10 : j1 = 0 := by
      by_contra hne
      have ha0 := hw0_at 0; have hs0 := hsz_b 0
      split_ifs at ha0 with e1 e2 <;> first | exact hne e1.symm | omega
    have hj20 : j2 = 0 := by
      by_contra hne
      have ha0 := hw0_at 0; have hs0 := hsz_b 0
      split_ifs at ha0 with e1 e2 <;> first | exact hne e2.symm | omega
    have hnot4 : ∀ i : Fin 6, i ≠ 0 → w0 i = 6 ∨ w0 i = 3 := fun i hi => by
      have hai := hw0_at i; have hsi := hsz_b i
      rw [hj10, hj20] at hai; simp [hi] at hai; omega
    have h1' := hnot4 1 (by decide); have h2' := hnot4 2 (by decide); have h3' := hnot4 3 (by decide)
    have h4' := hnot4 4 (by decide); have h5' := hnot4 5 (by decide)
    rcases hL_cases with hL | hL | hL | hL
    · exact ⟨11, Equiv.refl _, by decide, by rw [hL]; rfl,
        eq_k6ProfW 11 8 6 6 3 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by rw [hj10]; rfl, by rw [hj20]; rfl⟩
    · exact ⟨6, Equiv.refl _, by decide, by rw [hL]; rfl,
        eq_k6ProfW 6 8 6 6 6 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by rw [hj10]; rfl, by rw [hj20]; rfl⟩
    · exact ⟨2, Equiv.refl _, by decide, by rw [hL]; rfl,
        eq_k6ProfW 2 8 6 6 6 6 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by rw [hj10]; rfl, by rw [hj20]; rfl⟩
    · exact ⟨0, Equiv.refl _, by decide, by rw [hL]; rfl,
        eq_k6ProfW 0 8 6 6 6 6 6 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
        by rw [hj10]; rfl, by rw [hj20]; rfl⟩
  · by_cases h77 : w0 0 = 7 ∧ w0 1 = 7
    · have hj01 : (j1 = 0 ∧ j2 = 1) ∨ (j1 = 1 ∧ j2 = 0) := by
        have ha0 := hw0_at 0; have ha1 := hw0_at 1; have hs0 := hsz_b 0; have hs1 := hsz_b 1
        by_cases e01 : (0 : Fin 6) = j1
        · have e02 : (0 : Fin 6) ≠ j2 := fun h => by rw [if_pos e01, if_pos h] at ha0; omega
          have e11 : (1 : Fin 6) ≠ j1 := fun h => by have := e01.trans h.symm; exact absurd this (by decide)
          have e12 : (1 : Fin 6) = j2 := by
            by_contra h; rw [if_neg e11, if_neg h] at ha1; omega
          exact Or.inl ⟨e01.symm, e12.symm⟩
        · have e02 : (0 : Fin 6) = j2 := by by_contra h; rw [if_neg e01, if_neg h] at ha0; omega
          have e12 : (1 : Fin 6) ≠ j2 := fun h => by have := e02.trans h.symm; exact absurd this (by decide)
          have e11 : (1 : Fin 6) = j1 := by by_contra h; rw [if_neg h, if_neg e12] at ha1; omega
          exact Or.inr ⟨e11.symm, e02.symm⟩
      have hnot4 : ∀ i : Fin 6, i ≠ 0 → i ≠ 1 → w0 i = 6 ∨ w0 i = 3 := fun i hi0 hi1 => by
        have hai := hw0_at i; have hsi := hsz_b i
        rcases hj01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hi0, hi1] at hai <;> omega
      have h2' := hnot4 2 (by decide) (by decide); have h3' := hnot4 3 (by decide) (by decide)
      have h4' := hnot4 4 (by decide) (by decide); have h5' := hnot4 5 (by decide) (by decide)
      let ρ : Equiv.Perm (Fin 6) := if j1 = 0 then Equiv.refl _ else Equiv.swap (0 : Fin 6) 1
      have hρj1 : ρ j1 = 0 := by rcases hj01 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> simp [ρ, h1]
      have hρj2 : ρ j2 = 1 := by rcases hj01 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [ρ, h1, h2]
      have hρw : ∀ i : Fin 6, w0 (ρ.symm i) = w0 i := fun i => by
        dsimp only [ρ]; split_ifs
        · rfl
        · fin_cases i <;> simp [Equiv.swap_apply_def, h77.1, h77.2]
      rcases hL_cases with hL | hL | hL | hL
      · exact ⟨12, ρ, by decide, by rw [hL]; rfl,
          fun i => by rw [hρw i]; exact eq_k6ProfW 12 7 7 6 3 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ i,
          by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
      · exact ⟨7, ρ, by decide, by rw [hL]; rfl,
          fun i => by rw [hρw i]; exact eq_k6ProfW 7 7 7 6 6 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ i,
          by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
      · exact ⟨3, ρ, by decide, by rw [hL]; rfl,
          fun i => by rw [hρw i]; exact eq_k6ProfW 3 7 7 6 6 6 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ i,
          by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
      · exact ⟨1, ρ, by decide, by rw [hL]; rfl,
          fun i => by rw [hρw i]; exact eq_k6ProfW 1 7 7 6 6 6 6 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩ i,
          by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
    · by_cases h7 : w0 0 = 7
      · have h1ne7 : w0 1 ≠ 7 := fun h => h77 ⟨h7, h⟩
        have hj0_or : (j1 = 0 ∧ w0 j2 = 4) ∨ (j2 = 0 ∧ w0 j1 = 4) := by
          have ha0 := hw0_at 0; have hs0 := hsz_b 0
          by_cases e01 : (0 : Fin 6) = j1
          · have e02 : (0 : Fin 6) ≠ j2 := fun h => by rw [if_pos e01, if_pos h] at ha0; omega
            have ha2 := hw0_at j2; have hs2 := hsz_b j2; have hj2_ne : j2 ≠ 0 := e02.symm
            have h1le : (1 : Fin 6) ≤ j2 := Fin.le_def.mpr (by have : j2.1 ≠ 0 := fun h => hj2_ne (Fin.ext h); omega)
            have hle1 : w0 j2 ≤ w0 1 := hw0_desc 1 j2 h1le
            have hj21 : j2 ≠ j1 := fun h => hj2_ne (h.trans e01.symm)
            rw [if_neg hj21, if_pos rfl] at ha2
            exact Or.inl ⟨e01.symm, by omega⟩
          · have e02 : (0 : Fin 6) = j2 := by by_contra h; rw [if_neg e01, if_neg h] at ha0; omega
            have ha1 := hw0_at j1; have hs1 := hsz_b j1; have hj1_ne : j1 ≠ 0 := fun h => e01 h.symm
            have h1le : (1 : Fin 6) ≤ j1 := Fin.le_def.mpr (by have : j1.1 ≠ 0 := fun h => hj1_ne (Fin.ext h); omega)
            have hle1 : w0 j1 ≤ w0 1 := hw0_desc 1 j1 h1le
            have hj12 : j1 ≠ j2 := fun h => hj1_ne (h.trans e02.symm)
            rw [if_pos rfl, if_neg hj12] at ha1
            exact Or.inr ⟨e02.symm, by omega⟩
        have hL_ne12 : L3c ≠ 12 := by
          intro h12
          have hall2 : ∀ i : Fin 6, sz i = 2 := fun i => by
            have := hsz_b 0; have := hsz_b 1; have := hsz_b 2; have := hsz_b 3; have := hsz_b 4; have := hsz_b 5
            fin_cases i <;> omega
          rcases hj0_or with ⟨_, h4⟩ | ⟨_, h4⟩
          · have := (hw0_ge6 j2).mpr (hall2 j2); omega
          · have := (hw0_ge6 j1).mpr (hall2 j1); omega
        have hge3 : ∀ i : Fin 6, 3 ≤ w0 i := fun i => by have := hw0_at i; have := hsz_b i; omega
        have h3_0 := hge3 0; have h3_1 := hge3 1; have h3_2 := hge3 2
        have h3_3 := hge3 3; have h3_4 := hge3 4; have h3_5 := hge3 5
        have hs0 := hsz_b 0; have hs1 := hsz_b 1; have hs2 := hsz_b 2
        have hs3 := hsz_b 3; have hs4 := hsz_b 4; have hs5 := hsz_b 5
        have g0 := hw0_ge6 0; have g1 := hw0_ge6 1; have g2 := hw0_ge6 2
        have g3 := hw0_ge6 3; have g4 := hw0_ge6 4; have g5 := hw0_ge6 5
        rcases hL_cases with hL | hL | hL | hL
        · have h3_le : w0 3 ≤ 4 := by
            by_contra hgt; have := g0.mp (by omega); have := g1.mp (by omega)
            have := g2.mp (by omega); have := g3.mp (by omega); omega
          have h2_ge : 6 ≤ w0 2 := by
            by_contra hlt; have := hw0_lt6 2 hlt; have := hw0_lt6 3 (by omega)
            have := hw0_lt6 4 (by omega); have := hw0_lt6 5 (by omega); omega
          have hvals : w0 1 = 6 ∧ w0 2 = 6 ∧ w0 3 = 4 ∧ w0 4 = 3 ∧ w0 5 = 3 := by omega
          have h4idx : ∀ i : Fin 6, w0 i = 4 → i = 3 := fun i hi => by
            rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          rcases hj0_or with ⟨rfl, hj2_4⟩ | ⟨rfl, hj1_4⟩
          · have h23 : j2 = 3 := h4idx j2 hj2_4
            exact ⟨13, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 13 7 6 6 4 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              rfl, by rw [h23]; rfl⟩
          · have h13 : j1 = 3 := h4idx j1 hj1_4
            exact ⟨14, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 14 7 6 6 4 3 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              by rw [h13]; rfl, rfl⟩
        · have h4_le : w0 4 ≤ 4 := by
            by_contra hgt; have := g0.mp (by omega); have := g1.mp (by omega)
            have := g2.mp (by omega); have := g3.mp (by omega); have := g4.mp (by omega); omega
          have h3_ge : 6 ≤ w0 3 := by
            by_contra hlt; have := hw0_lt6 3 hlt; have := hw0_lt6 4 (by omega); have := hw0_lt6 5 (by omega); omega
          have hvals : w0 1 = 6 ∧ w0 2 = 6 ∧ w0 3 = 6 ∧ w0 4 = 4 ∧ w0 5 = 3 := by omega
          have h4idx : ∀ i : Fin 6, w0 i = 4 → i = 4 := fun i hi => by
            rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          rcases hj0_or with ⟨rfl, hj2_4⟩ | ⟨rfl, hj1_4⟩
          · have h24 : j2 = 4 := h4idx j2 hj2_4
            exact ⟨8, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 8 7 6 6 6 4 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              rfl, by rw [h24]; rfl⟩
          · have h14 : j1 = 4 := h4idx j1 hj1_4
            exact ⟨9, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 9 7 6 6 6 4 3 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              by rw [h14]; rfl, rfl⟩
        · have h4_ge : 6 ≤ w0 4 := by
            by_contra hlt; have := hw0_lt6 4 hlt; have := hw0_lt6 5 (by omega); omega
          have hvals : w0 1 = 6 ∧ w0 2 = 6 ∧ w0 3 = 6 ∧ w0 4 = 6 ∧ w0 5 = 4 := by omega
          have h4idx : ∀ i : Fin 6, w0 i = 4 → i = 5 := fun i hi => by
            rcases hfin6 i with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
          rcases hj0_or with ⟨rfl, hj2_4⟩ | ⟨rfl, hj1_4⟩
          · have h25 : j2 = 5 := h4idx j2 hj2_4
            exact ⟨4, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 4 7 6 6 6 6 4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              rfl, by rw [h25]; rfl⟩
          · have h15 : j1 = 5 := h4idx j1 hj1_4
            exact ⟨5, Equiv.refl _, by decide, by rw [hL]; rfl,
              eq_k6ProfW 5 7 6 6 6 6 4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ w0 ⟨h7, hvals.1, hvals.2.1, hvals.2.2.1, hvals.2.2.2.1, hvals.2.2.2.2⟩,
              by rw [h15]; rfl, rfl⟩
        · exact absurd hL hL_ne12
      · have hw0_le6 : w0 0 ≤ 6 := by
          have a0 := hw0_at 0; have s0 := hsz_b 0; split_ifs at a0 <;> omega
        have hle6 : ∀ i : Fin 6, w0 i ≤ 6 := fun i => (hw0_desc 0 i (Fin.zero_le i)).trans hw0_le6
        have hj12 : j1 ≠ j2 := fun h => by
          have ha := hw0_at j1; have hs := h12_sz h; rw [if_pos rfl, if_pos h] at ha; have := hle6 j1; omega
        have hj1_4 : w0 j1 = 4 := by
          have ha := hw0_at j1; have hs := hsz_b j1; have hl := hle6 j1; rw [if_pos rfl, if_neg hj12] at ha; omega
        have hj2_4 : w0 j2 = 4 := by
          have ha := hw0_at j2; have hs := hsz_b j2; have hl := hle6 j2; rw [if_neg hj12.symm, if_pos rfl] at ha; omega
        have hnot5 : ∀ i : Fin 6, w0 i ≠ 5 := fun i => by
          have ha := hw0_at i; have hs := hsz_b i
          by_cases e1 : i = j1 <;> by_cases e2 : i = j2
          · exact absurd (e1.symm.trans e2) hj12
          · rw [if_pos e1, if_neg e2] at ha; omega
          · rw [if_neg e1, if_pos e2] at ha; omega
          · rw [if_neg e1, if_neg e2] at ha; omega
        have h5_3 := hnot5 3; have h5_4 := hnot5 4
        have hsj1 : sz j1 = 1 := hw0_lt6 j1 (by omega)
        have hsj2 : sz j2 = 1 := hw0_lt6 j2 (by omega)
        have hL_le10 : L3c ≤ 10 := by
          have h1 : ∑ i : Fin 6, sz i ≤ 10 := by
            have hle_i : ∀ i : Fin 6, sz i + (if i = j1 then 1 else 0) + (if i = j2 then 1 else 0) ≤ 2 := fun i => by
              by_cases e1 : i = j1
              · subst e1; simp [hj12, hsj1]
              · by_cases e2 : i = j2
                · subst e2; simp [hj12.symm, hsj2]
                · have := hsz_b i; simp [e1, e2]; omega
            have hs := sum_le_sum fun i (_ : i ∈ Finset.univ) => hle_i i
            rw [sum_add_distrib, sum_add_distrib] at hs; simp at hs; omega
          rw [Fin.sum_univ_six, hsz_sum] at h1; exact h1
        have hge3 : ∀ i : Fin 6, 3 ≤ w0 i := fun i => by have := hw0_at i; have := hsz_b i; omega
        have h3_0 := hge3 0; have h3_1 := hge3 1; have h3_2 := hge3 2
        have h3_3 := hge3 3; have h3_4 := hge3 4; have h3_5 := hge3 5
        have l0 := hle6 0; have l1 := hle6 1; have l2 := hle6 2; have l3 := hle6 3; have l4 := hle6 4; have l5 := hle6 5
        have hs0 := hsz_b 0; have hs1 := hsz_b 1; have hs2 := hsz_b 2
        have hs3 := hsz_b 3; have hs4 := hsz_b 4; have hs5 := hsz_b 5
        have g0 := hw0_ge6 0; have g1 := hw0_ge6 1; have g2 := hw0_ge6 2
        have g3 := hw0_ge6 3; have g4 := hw0_ge6 4; have g5 := hw0_ge6 5
        rcases hL_cases with hL | hL | hL | hL
        · have h2_ge : 6 ≤ w0 2 := by
            by_contra hlt; have := hw0_lt6 2 hlt; have := hw0_lt6 3 (by omega)
            have := hw0_lt6 4 (by omega); have := hw0_lt6 5 (by omega); omega
          have h3_le : w0 3 ≤ 4 := by
            by_contra hgt; have := g0.mp (by omega); have := g1.mp (by omega)
            have := g2.mp (by omega); have := g3.mp (by omega); omega
          have h4_eq : w0 4 = 4 := by
            by_contra hne
            have h4_3 : w0 4 = 3 := by omega
            have h5_3 : w0 5 = 3 := by omega
            have hj1_3 : j1 = 3 := by rcases hfin6 j1 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            have hj2_3 : j2 = 3 := by rcases hfin6 j2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | rfl | omega
            exact hj12 (hj1_3.trans hj2_3.symm)
          have hw_vals : w0 0 = 6 ∧ w0 1 = 6 ∧ w0 2 = 6 ∧ w0 3 = 4 ∧ w0 4 = 4 ∧ w0 5 = 3 := by omega
          have hj34 : (j1 = 3 ∧ j2 = 4) ∨ (j1 = 4 ∧ j2 = 3) := by
            have h1 : j1 = 3 ∨ j1 = 4 := by rcases hfin6 j1 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
            have h2 : j2 = 3 ∨ j2 = 4 := by rcases hfin6 j2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hj12
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hj12
          let ρ_base : Equiv.Perm (Fin 6) := (Equiv.swap (4 : Fin 6) 5).trans (Equiv.swap (3 : Fin 6) 4)
          let ρ : Equiv.Perm (Fin 6) := if j1 = 3 then ρ_base else ρ_base.trans (Equiv.swap (4 : Fin 6) 5)
          have hρj1 : ρ j1 = 4 := by rcases hj34 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only [ρ, ρ_base]; rw [h1]; decide)
          have hρj2 : ρ j2 = 5 := by rcases hj34 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp only [ρ, ρ_base]; rw [h1, h2]; decide)
          exact ⟨15, ρ, by decide, by rw [hL]; rfl,
            eq_k6ProfW 15 6 6 6 3 4 4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun i => w0 (ρ.symm i))
              (by rcases hj34 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only [ρ, ρ_base]; rw [h1]; simp [Equiv.swap_apply_def, hw_vals])),
            by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
        · have h3_ge : 6 ≤ w0 3 := by
            by_contra hlt; have := hw0_lt6 3 hlt; have := hw0_lt6 4 (by omega); have := hw0_lt6 5 (by omega); omega
          have h4_le : w0 4 ≤ 4 := by
            by_contra hgt; have := g0.mp (by omega); have := g1.mp (by omega)
            have := g2.mp (by omega); have := g3.mp (by omega); have := g4.mp (by omega); omega
          have hw_vals : w0 0 = 6 ∧ w0 1 = 6 ∧ w0 2 = 6 ∧ w0 3 = 6 ∧ w0 4 = 4 ∧ w0 5 = 4 := by omega
          have hj45 : (j1 = 4 ∧ j2 = 5) ∨ (j1 = 5 ∧ j2 = 4) := by
            have h1 : j1 = 4 ∨ j1 = 5 := by rcases hfin6 j1 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
            have h2 : j2 = 4 ∨ j2 = 5 := by rcases hfin6 j2 with rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | omega
            rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
            · exact absurd rfl hj12
            · exact Or.inl ⟨rfl, rfl⟩
            · exact Or.inr ⟨rfl, rfl⟩
            · exact absurd rfl hj12
          let ρ : Equiv.Perm (Fin 6) := if j1 = 4 then Equiv.refl _ else Equiv.swap (4 : Fin 6) 5
          have hρj1 : ρ j1 = 4 := by rcases hj45 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only [ρ]; rw [h1]; decide)
          have hρj2 : ρ j2 = 5 := by rcases hj45 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> (dsimp only [ρ]; rw [h1, h2]; decide)
          exact ⟨10, ρ, by decide, by rw [hL]; rfl,
            eq_k6ProfW 10 6 6 6 6 4 4 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ (fun i => w0 (ρ.symm i))
              (by rcases hj45 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> (dsimp only [ρ]; rw [h1]; simp [Equiv.swap_apply_def, hw_vals])),
            by rw [hρj1]; rfl, by rw [hρj2]; rfl⟩
        · omega
        · omega

/-- Canonicalize any rebalanced `6`-coloring of `L3` (`n_4 = 2`, `9 ≤ |L3| ≤ 12`, every color class
of size `1` or `2`) into one of the `16` canonical profiles `p < 16` via a color permutation `σ`. -/
lemma k6_canon_profile (L3 : Finset (Finset (Fin 13)))
    (b₁ b₂ : (Finset (Fin 13))) (hb1L3 : b₁ ∈ L3) (hb2L3 : b₂ ∈ L3) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L3, b ≠ b₁ → b ≠ b₂ → b.card = 3)
    (hL3_lo : 9 ≤ L3.card) (hL3_hi : L3.card ≤ 12)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hge1 : ∀ c : Fin 6, 1 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card)
    (hle2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2) :
    ∃ (p : ℕ) (σ : Equiv.Perm (Fin 6)),
      p < 16 ∧
      k6ProfL3 p = L3.card ∧
      (∀ c : Fin 6, (colorSupp (σ ∘ c3) c).card = k6ProfW p c.1) ∧
      (σ (c3 ⟨b₁, hb1L3⟩)).1 = k6ProfCB1 p ∧
      (σ (c3 ⟨b₂, hb2L3⟩)).1 = k6ProfCB2 p := by
  let w (c : Fin 6) : ℕ := (colorSupp c3 c).card
  let sz (c : Fin 6) : ℕ := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card
  let c1 : Fin 6 := c3 ⟨b₁, hb1L3⟩
  let c2 : Fin 6 := c3 ⟨b₂, hb2L3⟩
  have hw_eq : ∀ c : Fin 6, w c = 3 * sz c + (if c1 = c then 1 else 0) + (if c2 = c then 1 else 0) := fun c => by
    dsimp only [w, sz]; rw [colorSupp_card_eq_sum c3 hc3 c]
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
    have h1 : ∀ b ∈ Cc, b.card = 3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0) := fun b hb => by
      have hbL3 := (mem_filter.mp hb).1
      by_cases h1 : b = b₁
      · subst h1; rw [hb1c, if_pos rfl, if_neg hb12]
      · by_cases h2 : b = b₂
        · subst h2; rw [hb2c, if_neg h1, if_pos rfl]
        · rw [hb3 b hbL3 h1 h2, if_neg h1, if_neg h2]
    rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    have hm1 : b₁ ∈ Cc ↔ c1 = c := by simp [Cc, hb1L3, c1]
    have hm2 : b₂ ∈ Cc ↔ c2 = c := by simp [Cc, hb2L3, c2]
    by_cases h1 : c1 = c <;> by_cases h2 : c2 = c <;> simp [hm1, hm2, h1, h2, Cc]
  obtain ⟨τ, hτ⟩ := exists_monotone_perm 6 (fun c => 10 - w c)
  let σ0 : Equiv.Perm (Fin 6) := τ.symm
  have hsum_sz : ∑ i : Fin 6, sz (τ i) = L3.card := by
    rw [Equiv.sum_comp τ sz]
    dsimp only [sz]
    rw [← card_biUnion]
    · congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
      exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, hb⟩, hb, hb, rfl⟩⟩
    · intro a _ b _ hab; exact disjoint_left.mpr fun x h1 h2 =>
        hab ((mem_filter.mp h1).2.choose_spec.symm.trans (mem_filter.mp h2).2.choose_spec)
  have hsz_sum : sz (τ 0) + sz (τ 1) + sz (τ 2) + sz (τ 3) + sz (τ 4) + sz (τ 5) = L3.card := by
    rw [← hsum_sz, Fin.sum_univ_six]
  have hw0_at : ∀ i : Fin 6, w (τ i) = 3 * sz (τ i) + (if i = σ0 c1 then 1 else 0) + (if i = σ0 c2 then 1 else 0) := fun i => by
    rw [hw_eq (τ i)]
    have e1 : c1 = τ i ↔ i = σ0 c1 := ⟨fun h => by rw [← τ.apply_symm_apply c1] at h; exact (τ.injective h).symm, fun h => by rw [h, τ.apply_symm_apply]⟩
    have e2 : c2 = τ i ↔ i = σ0 c2 := ⟨fun h => by rw [← τ.apply_symm_apply c2] at h; exact (τ.injective h).symm, fun h => by rw [h, τ.apply_symm_apply]⟩
    simp [e1, e2]
  have hw0_desc : ∀ i j : Fin 6, i ≤ j → w (τ j) ≤ w (τ i) := fun i j hij => by
    have h := hτ i j hij; have h1 := hw_eq (τ i); have h2 := hw_eq (τ j)
    have s1 : sz (τ i) ≤ 2 := hle2 (τ i); have s2 : sz (τ j) ≤ 2 := hle2 (τ j)
    split_ifs at h1 h2 <;> omega
  have h12_sz : σ0 c1 = σ0 c2 → sz (τ (σ0 c1)) = 2 := fun h => by
    have hc12 : c1 = c2 := σ0.injective h
    rw [τ.apply_symm_apply]
    have hsub : ({b₁, b₂} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c1 :=
      insert_subset (mem_filter.mpr ⟨hb1L3, hb1L3, rfl⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb2L3, hb2L3, hc12.symm⟩))
    have hge2 : 2 ≤ sz c1 := by have := card_le_card hsub; rw [card_pair hb12] at this; exact this
    have hle := hle2 c1; dsimp only [sz] at hge2 ⊢; omega
  obtain ⟨p, ρ, hp, hL, hw', h1, h2⟩ := k6_canon_profile_arith L3.card hL3_lo hL3_hi
    (fun i => sz (τ i)) (fun i => w (τ i)) (σ0 c1) (σ0 c2)
    (fun i => by have s1 : 1 ≤ sz (τ i) := hge1 (τ i); have s2 : sz (τ i) ≤ 2 := hle2 (τ i); omega)
    h12_sz hsz_sum hw0_at hw0_desc
  refine ⟨p, σ0.trans ρ, hp, hL, ?_, ?_, ?_⟩
  · intro c; rw [colorSupp_comp_perm]
    have : (σ0.trans ρ).symm c = τ (ρ.symm c) := by simp [σ0]
    rw [this]; exact hw' c
  · simpa [c1] using h1
  · simpa [c2] using h2

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

/-- Check that every valid non-special `(p, sid, n1)` maps to a table `tid < 89` with `k6TblProf tid = p`. -/
def k6CheckProfMatch (p : ℕ) : Bool :=
  let outCap := k6OutCap p
  allN 4 fun sid =>
    let n0 := if Nat.beq sid 0 then 1 else 0
    let n2 := if Nat.beq sid 1 then 1 else 0
    let n4 := if Nat.beq sid 2 then 1 else 0
    let n7 := if Nat.beq sid 3 then 1 else 0
    let remOut := outCap - (n0 + n2 + n7)
    allN (remOut + 1) fun n1 =>
      if Nat.blt 0 n1 && Nat.beq (n0 + n2) 0 then true
      else
      let tid := k6TblId p sid n1
      if Nat.blt tid 89 && Nat.beq (k6TblProf tid) p then true
      else
        allN 5 fun n5 =>
          allN (n5 + 1) fun n3 =>
            if Nat.blt n5 (n3 + n4) then true
            else if Nat.blt 0 n3 && Nat.beq (n0 + n2 + n4) 0 then true
            else
            allN (remOut - n1 + 1) fun n6 =>
              if k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 then true
              else !k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7

lemma k6CheckProfMatch_all : allN 16 k6CheckProfMatch = true := rfl

/-- Helper: convert `count6 f` to `(Finset.univ.filter fun c : Fin 6 => f c.1 = true).card`. -/
lemma count6_eq_card (f : ℕ → Bool) :
    count6 f = (Finset.univ.filter fun c : Fin 6 => f c.1 = true).card := by
  have h : (Finset.univ.filter fun c : Fin 6 => f c.1 = true).card =
      ∑ c : Fin 6, if f c.1 = true then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  rw [h, Fin.sum_univ_six]
  dsimp only [count6]; simp

set_option maxHeartbeats 600000 in
/-- Helper: `k6StaticSchOk` on a list of distinct active vertices `vs` yields `False` via `close_of_k6_static_schedule`. -/
lemma close_of_k6StaticSchOk (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hb4 : ∀ b ∈ L, b.card ≤ 4)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (w : ℕ → ℕ) (hw : ∀ c : Fin 6, (colorSupp c3 c).card = w c.1)
    (s : Fin 13) (B4 : (Finset (Fin 13))) (hB4L : B4 ∈ L) (hB4c : B4.card = 4)
    (need : Fin 13 → ℕ)
    (hnd_sQ : ∀ v ∈ insert s B4, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 7)
    (hnd_oth : ∀ v : Fin 13, v ∉ insert s B4 →
      7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (vs : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ)))
    (hvs_nodup : (vs.map Prod.fst).Nodup)
    (hvs_zero : ∀ v : Fin 13, v ∉ vs.map Prod.fst → need v = 0)
    (hvs_match : ∀ e ∈ vs,
      e.2.1 = (L.filter fun e' => e'.card = 2 ∧ e.1 ∈ e').card ∧
      e.2.2.1 = ((L.filter fun b => 3 ≤ b.card).filter fun b => e.1 ∈ b).card ∧
      e.2.2.2.1 = need e.1 ∧
      ∀ c : Fin 6, memNatList e.2.2.2.2.1 c.1 = true ↔ e.1 ∈ colorSupp c3 c)
    (hok : k6StaticSchOk w (vs.map Prod.snd) = true) :
    False := by
  subst hL3_def
  dsimp only [k6StaticSchOk] at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨hokV, hokC⟩ := hok
  have hallVs_iff : ∀ (p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) → Bool) (l : List (ℕ × ℕ × ℕ × List ℕ × List ℕ)),
      allVs p l = true ↔ ∀ x ∈ l, p x = true := by
    intro p l; induction l with
    | nil => simp [allVs]
    | cons a t ih => simp [allVs, Bool.and_eq_true, ih]
  have hcountVs_eq : ∀ (p : (ℕ × ℕ × ℕ × List ℕ × List ℕ) → Bool)
      (l : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ))),
      (l.map Prod.fst).Nodup →
      countVs p (l.map Prod.snd) =
        (Finset.univ.filter fun v : Fin 13 => ∃ x ∈ l, x.1 = v ∧ p x.2 = true).card := by
    intro p l
    induction l with
    | nil => intro _; simp [countVs]
    | cons a t ih =>
      intro hnd
      have hnot : a.1 ∉ t.map Prod.fst := (List.nodup_cons.mp hnd).1
      have hnd' : (t.map Prod.fst).Nodup := (List.nodup_cons.mp hnd).2
      simp only [List.map_cons, countVs, ih hnd']
      have hnot_in : a.1 ∉ Finset.univ.filter (fun v : Fin 13 => ∃ x ∈ t, x.1 = v ∧ p x.2 = true) := by
        simp only [mem_filter, mem_univ, true_and, not_exists]
        rintro x ⟨hxt, hx1, _⟩; exact hnot (hx1.symm ▸ List.mem_map_of_mem hxt)
      by_cases hpa : p a.2 = true
      · rw [if_pos hpa]
        have heq : (Finset.univ.filter fun v : Fin 13 => ∃ x ∈ a :: t, x.1 = v ∧ p x.2 = true) =
            insert a.1 (Finset.univ.filter fun v : Fin 13 => ∃ x ∈ t, x.1 = v ∧ p x.2 = true) := by
          ext v; simp only [mem_filter, mem_univ, true_and, mem_insert, List.mem_cons]
          constructor
          · rintro ⟨x, rfl | hxt, rfl, hpx⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨x, hxt, rfl, hpx⟩
          · rintro (rfl | ⟨x, hxt, rfl, hpx⟩)
            · exact ⟨a, Or.inl rfl, rfl, hpa⟩
            · exact ⟨x, Or.inr hxt, rfl, hpx⟩
        rw [heq, card_insert_of_notMem hnot_in]; omega
      · rw [if_neg hpa, zero_add]
        congr 1; ext v; simp only [mem_filter, mem_univ, true_and, List.mem_cons]
        constructor
        · rintro ⟨x, hxt, rfl, hpx⟩; exact ⟨x, Or.inr hxt, rfl, hpx⟩
        · rintro ⟨x, rfl | hxt, rfl, hpx⟩
          · exact absurd hpx hpa
          · exact ⟨x, hxt, rfl, hpx⟩
  have huniq : ∀ x ∈ vs, ∀ y ∈ vs, x.1 = y.1 → x = y := by
    clear hokV hokC hvs_zero hvs_match
    induction vs with
    | nil => intro x hx; cases hx
    | cons a t ih =>
      intro x hx y hy hxy
      have hnot := (List.nodup_cons.mp hvs_nodup).1
      have hnd' := (List.nodup_cons.mp hvs_nodup).2
      rcases List.mem_cons.mp hx with rfl | hxt <;> rcases List.mem_cons.mp hy with rfl | hyt
      · rfl
      · exact absurd (hxy ▸ List.mem_map_of_mem hyt) hnot
      · exact absurd (hxy.symm ▸ List.mem_map_of_mem hxt) hnot
      · exact ih hnd' x hxt y hyt hxy
  let Sch (v : Fin 13) : Finset (Fin 6) :=
    if h : ∃ x ∈ vs, x.1 = v then Finset.univ.filter fun c : Fin 6 => memNatList h.choose.2.2.2.2.2 c.1 = true
    else ∅
  have hSch_at : ∀ x ∈ vs, Sch x.1 = Finset.univ.filter fun c : Fin 6 => memNatList x.2.2.2.2.2 c.1 = true := fun x hx => by
    have hex : ∃ y ∈ vs, y.1 = x.1 := ⟨x, hx, rfl⟩
    dsimp only [Sch]; rw [dif_pos hex]
    rw [huniq hex.choose hex.choose_spec.1 x hx hex.choose_spec.2]
  have hSch_card : ∀ v : Fin 13, (Sch v).card = need v := fun v => by
    by_cases hex : ∃ x ∈ vs, x.1 = v
    · obtain ⟨x, hx, rfl⟩ := hex
      rw [hSch_at x hx]
      have hV := (hallVs_iff _ _).mp hokV x.2 (List.mem_map_of_mem hx)
      rw [Bool.and_eq_true] at hV
      have hcnt := Nat.eq_of_beq_eq_true hV.1
      rw [count6_eq_card] at hcnt
      rw [hcnt, (hvs_match x hx).2.2.1]
    · have hnv : v ∉ vs.map Prod.fst := fun hm => by
        obtain ⟨x, hx, hxv⟩ := List.mem_map.mp hm; exact hex ⟨x, hx, hxv⟩
      dsimp only [Sch]; rw [dif_neg hex, card_empty, hvs_zero v hnv]
  have hSch_disj : ∀ v : Fin 13, ∀ c ∈ Sch v, v ∉ colorSupp c3 c := fun v c hc => by
    by_cases hex : ∃ x ∈ vs, x.1 = v
    · obtain ⟨x, hx, rfl⟩ := hex
      rw [hSch_at x hx, mem_filter] at hc
      have hV := (hallVs_iff _ _).mp hokV x.2 (List.mem_map_of_mem hx)
      rw [Bool.and_eq_true] at hV
      have hno := (all6_true_iff _).mp hV.2 c.1 c.2
      intro hmem
      have hfb := ((hvs_match x hx).2.2.2 c).mpr hmem
      simp [hc.2, hfb] at hno
    · dsimp only [Sch] at hc; rw [dif_neg hex] at hc; exact absurd hc (notMem_empty _)
  have hSch_stair : ∀ c : Fin 6, ∀ b : ℕ,
      ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v =>
        k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card
          ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
          (need v) (colorSupp c3 c).card
          (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card ≤ b).card ≤ b := fun c b => by
    by_cases hbl : b < vs.length
    · have hC1 := (all6_true_iff _).mp hokC c.1 c.2
      have hC2 := Nat.le_of_ble_eq_true ((allN_true_iff _ _).mp hC1 b (by simpa using hbl))
      rw [hcountVs_eq _ vs hvs_nodup] at hC2
      refine (card_le_card ?_).trans hC2
      intro v hv
      have hvc := (mem_filter.mp (mem_filter.mp hv).1).2
      have hsc := (mem_filter.mp hv).2
      have hex : ∃ x ∈ vs, x.1 = v := by
        by_contra hno; dsimp only [Sch] at hvc; rw [dif_neg hno] at hvc; exact notMem_empty _ hvc
      obtain ⟨x, hx, rfl⟩ := hex
      rw [hSch_at x hx, mem_filter] at hvc
      refine mem_filter.mpr ⟨mem_univ _, x, hx, rfl, ?_⟩
      rw [if_pos hvc.2]
      obtain ⟨hd2, hd3, hnd, hfb⟩ := hvs_match x hx
      have hbef : count6 (fun c2 => Nat.blt c2 c.1 && !memNatList x.2.2.2.2.1 c2) =
          (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ x.1 ∉ colorSupp c3 c2).card := by
        rw [count6_eq_card]
        congr 1; ext c2; simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true']
        have hlt : Nat.blt c2.1 c.1 = true ↔ c2.1 < c.1 := Iff.of_eq Nat.blt_eq
        rw [hlt, ← hfb c2]
        cases memNatList x.2.2.2.2.1 c2.1 <;> simp
      rw [hbef, hd2, hd3, hnd, ← hw c]
      exact (Iff.of_eq Nat.ble_eq).mpr hsc
    · -- b ≥ vs.length: at most vs.length vertices have Sch v nonempty!
      have hsub : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter (fun v =>
          k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card
            ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
            (need v) (colorSupp c3 c).card
            (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card ≤ b) ⊆
          (vs.map Prod.fst).toFinset := fun v hv => by
        have hvc := (mem_filter.mp (mem_filter.mp hv).1).2
        have hex : ∃ x ∈ vs, x.1 = v := by
          by_contra hno; dsimp only [Sch] at hvc; rw [dif_neg hno] at hvc; exact notMem_empty _ hvc
        obtain ⟨x, hx, rfl⟩ := hex
        exact List.mem_toFinset.mpr (List.mem_map_of_mem hx)
      have hle : ((vs.map Prod.fst).toFinset).card ≤ vs.length := by
        calc ((vs.map Prod.fst).toFinset).card ≤ (vs.map Prod.fst).length := List.toFinset_card_le _
          _ = vs.length := List.length_map _
      exact ((card_le_card hsub).trans hle).trans (by omega)
  exact close_of_k6_static_schedule L hsize hlin hcov hb4 hMcore hInd3Free c3 hc3 hc3_le2
    s B4 hB4L hB4c need hnd_sQ hnd_oth Sch hSch_card hSch_disj hSch_stair

set_option maxHeartbeats 600000 in
/-- Trivial closer when EVERY vertex outside `b₁` has `d_2(v) ≤ 7` (all active vertices lie on `b₁`!). -/
lemma k6_close_all_on_b1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hall_le7 : ∀ v : Fin 13, v ∉ b₁ → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  let cb1 : Fin 6 := c3 ⟨b₁, hb1L3⟩
  let T : (Finset (Fin 13)) := b₁.filter fun v => 7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  -- Every v ∈ T has d3 v = 1, d4 v = 1, d2 v = 9, and only forbidden color cb1!
  have hT_prop : ∀ v ∈ T, (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 9 ∧
      (L3.filter fun b => v ∈ b).card = 1 ∧ ∀ c : Fin 6, c ≠ cb1 → v ∉ colorSupp c3 c := fun v hv => by
    have hvb1 := (mem_filter.mp hv).1; have hgt := (mem_filter.mp hv).2
    have h12 := deg_eq_12_le4 L hsize hlin hcov hb4 v
    have hd4 : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
      card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, hvb1⟩⟩
    have hd4_le : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card ≤
        ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
      card_le_card fun b hb => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,
        by have := (mem_filter.mp (mem_filter.mp hb).1).2; omega⟩, (mem_filter.mp hb).2⟩
    have hd3 : 1 ≤ ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card :=
      card_pos.mpr ⟨b₁, mem_filter.mpr ⟨hb1L3, hvb1⟩⟩
    have hd3_eq : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1 := by omega
    refine ⟨by omega, hd3_eq, fun c hc hmem => ?_⟩
    obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp hmem
    have hsub : ({b₁, A.1} : Finset (Finset (Fin 13))) ⊆ L3.filter fun b => v ∈ b :=
      insert_subset (mem_filter.mpr ⟨hb1L3, hvb1⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨A.2, hvA⟩))
    have hne : b₁ ≠ A.1 := fun h => hc (by have : (⟨b₁, hb1L3⟩ : ↑L3) = A := Subtype.ext h; rw [← this])
    have h2le : 2 ≤ (L3.filter fun b => v ∈ b).card := by rw [← card_pair hne]; exact card_le_card hsub
    dsimp only [L3] at h2le; omega
  -- Every color c ≠ cb1 has (colorSupp c3 c).card ≤ 7 (at most one 4-block b₂ + one 3-block)!
  have hw_le7 : ∀ c : Fin 6, c ≠ cb1 → (colorSupp c3 c).card ≤ 7 := fun c hc => by
    rw [colorSupp_card_eq_sum c3 hc3 c]
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
    have hnb1 : b₁ ∉ Cc := fun h => hc ((mem_filter.mp h).2.choose_spec.symm)
    have hle : ∑ b ∈ Cc, b.card ≤ ∑ b ∈ Cc, (3 + if b = b₂ then 1 else 0) :=
      sum_le_sum fun b hb => by
        have hbL3 := (mem_filter.mp hb).1
        have h1 : b ≠ b₁ := fun heq => hnb1 (heq ▸ hb)
        by_cases h2 : b = b₂
        · subst h2; rw [if_pos rfl, hb2c]
        · rw [if_neg h2]; exact hb3 b (mem_filter.mp hbL3).1 h1 h2
    have hsum2 : ∑ b ∈ Cc, (3 + if b = b₂ then 1 else 0) ≤ 3 * Cc.card + 1 := by
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
      by_cases h2 : b₂ ∈ Cc <;> simp [h2]
    have hc2 := hc3_le2 c
    change (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2 at hc2
    change ∑ b ∈ Cc, b.card ≤ 7
    have hcc : Cc.card ≤ 2 := hc2
    omega
  -- Enumerate T as f : Fin T.card → Fin 13 (T.card ≤ 4) and the 5 colors ≠ cb1 as g : Fin 5 → Fin 6!
  have hT_le4 : T.card ≤ 4 := (card_le_card (filter_subset _ _)).trans hb1c.le
  obtain ⟨f, hf_bij⟩ := Finset.equivFin T
  -- Actually simpler: use Finset.equivFin directly!
  let eT : T ≃ Fin T.card := T.equivFin
  let eC : (Finset.univ.erase cb1 : Finset (Fin 6)) ≃ Fin 5 :=
    (Finset.univ.erase cb1).equivFinOfCardEq (by simp)
  let cOf (k : Fin 5) : Fin 6 := (eC.symm k).1
  have hcOf_ne : ∀ k : Fin 5, cOf k ≠ cb1 := fun k => (mem_erase.mp (eC.symm k).2).1
  have hcOf_inj : Function.Injective cOf := fun a b h => eC.symm.injective (Subtype.ext h)
  let need (v : Fin 13) : ℕ := if v ∈ T then 2 else 0
  let Sch (v : Fin 13) : Finset (Fin 6) :=
    if hv : v ∈ T then
      let idx := (eT ⟨v, hv⟩).1
      {cOf ⟨idx, by omega⟩, cOf ⟨idx + 1, by omega⟩}
    else ∅
  refine close_of_k6_static_schedule L hsize hlin hcov hb4 hMcore hInd3Free c3 hc3 hc3_le2
    0 b₁ hb1L hb1c need ?_ ?_ Sch ?_ ?_ ?_
  · intro v hv
    by_cases hvT : v ∈ T
    · have h9 := (hT_prop v hvT).1; simp [need, hvT, h9]
    · by_cases hvb1 : v ∈ b₁
      · have hle7 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7 := by
          by_contra hgt; exact hvT (mem_filter.mpr ⟨hvb1, by omega⟩)
        simp [need, hvT]; omega
      · have hle7 := hall_le7 v hvb1; simp [need, hvT]; omega
  · intro v hv hgt
    have hnb1 : v ∉ b₁ := fun h => hv (mem_insert_of_mem h)
    exact absurd hgt (Nat.not_lt.mpr (hall_le7 v hnb1))
  · intro v; dsimp only [Sch, need]; split_ifs with hv
    · refine card_pair fun h => ?_
      have := congrArg Fin.val (hcOf_inj h); simp at this
    · simp
  · intro v c hc; dsimp only [Sch] at hc; split_ifs at hc with hv
    · rcases mem_insert.mp hc with rfl | hc'
      · exact (hT_prop v hv).2.2 _ (hcOf_ne _)
      · rw [mem_singleton.mp hc']; exact (hT_prop v hv).2.2 _ (hcOf_ne _)
    · exact absurd hc (notMem_empty _)
  · intro c b
    -- Every vertex in A c has sc ≥ 2, and |A c| ≤ 2!
    have hAc_le2 : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).card ≤ 2 := by
      by_cases hex : ∃ k : Fin 5, cOf k = c
      · obtain ⟨k, rfl⟩ := hex
        have hsub : (Finset.univ.filter fun v : Fin 13 => cOf k ∈ Sch v) ⊆
            (Finset.univ.filter fun i : Fin T.card => i.1 = k.1 ∨ i.1 + 1 = k.1).image (fun i => (eT.symm i).1) := by
          intro v hv
          have hvc := (mem_filter.mp hv).2
          dsimp only [Sch] at hvc; split_ifs at hvc with hvT
          · refine mem_image.mpr ⟨eT ⟨v, hvT⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, by simp⟩
            rcases mem_insert.mp hvc with h1 | h2
            · exact Or.inl (congrArg Fin.val (hcOf_inj h1)).symm
            · exact Or.inr (congrArg Fin.val (hcOf_inj (mem_singleton.mp h2))).symm
          · exact absurd hvc (notMem_empty _)
        have hle : (Finset.univ.filter fun i : Fin T.card => i.1 = k.1 ∨ i.1 + 1 = k.1).card ≤ 2 := by
          have hsub2 : (Finset.univ.filter fun i : Fin T.card => i.1 = k.1 ∨ i.1 + 1 = k.1).image Fin.val ⊆
              ({k.1, k.1 - 1} : Finset ℕ) := by
            intro n hn; obtain ⟨i, hi, rfl⟩ := mem_image.mp hn
            rcases (mem_filter.mp hi).2 with h1 | h2
            · rw [h1]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (mem_singleton.mpr (by omega))
          calc (Finset.univ.filter fun i : Fin T.card => i.1 = k.1 ∨ i.1 + 1 = k.1).card
              = ((Finset.univ.filter fun i : Fin T.card => i.1 = k.1 ∨ i.1 + 1 = k.1).image Fin.val).card :=
                (card_image_of_injective _ Fin.val_injective).symm
            _ ≤ ({k.1, k.1 - 1} : Finset ℕ).card := card_le_card hsub2
            _ ≤ 2 := card_le_two
        exact ((card_le_card hsub).trans card_image_le).trans hle
      · have hE : (Finset.univ.filter fun v : Fin 13 => c ∈ Sch v) = ∅ := by
          ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
          intro hvc; dsimp only [Sch] at hvc; split_ifs at hvc with hvT
          · rcases mem_insert.mp hvc with h1 | h2
            · exact hex ⟨_, h1.symm⟩
            · exact hex ⟨_, (mem_singleton.mp h2).symm⟩
          · exact notMem_empty _ hvc
        rw [hE, card_empty]; omega
    by_cases hb2 : 2 ≤ b
    · exact ((card_le_card (filter_subset _ _)).trans hAc_le2).trans hb2
    · -- b ≤ 1: show every v ∈ A c has k6ScVal ≥ 2!
      have hE : ((Finset.univ.filter fun v : Fin 13 => c ∈ Sch v).filter fun v =>
          k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card
            ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
            (need v) (colorSupp c3 c).card
            (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card ≤ b) = ∅ := by
        ext v; simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        rintro ⟨hvc, hsc⟩
        have hvT : v ∈ T := by
          by_contra hno; dsimp only [Sch] at hvc; rw [dif_neg hno] at hvc; exact notMem_empty _ hvc
        have hcne : c ≠ cb1 := by
          dsimp only [Sch] at hvc; rw [dif_pos hvT] at hvc
          rcases mem_insert.mp hvc with rfl | h2
          · exact hcOf_ne _
          · rw [mem_singleton.mp h2]; exact hcOf_ne _
        have h9 := (hT_prop v hvT).1; have h1 := (hT_prop v hvT).2.1; have hw7 := hw_le7 c hcne
        have hnd2 : need v = 2 := if_pos hvT
        rw [h9, h1, hnd2] at hsc
        dsimp only [k6ScVal] at hsc
        have hble1 : Nat.ble 6 (colorSupp c3 c).card = true ↔ 6 ≤ (colorSupp c3 c).card := Iff.of_eq Nat.ble_eq
        by_cases h6 : 6 ≤ (colorSupp c3 c).card
        · have hb1 : Nat.ble 6 (colorSupp c3 c).card = true := hble1.mpr h6
          rw [hb1] at hsc; simp only [ite_true] at hsc
          by_cases hm : Nat.ble 1 (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card = true
          · rw [hm] at hsc; simp only [ite_true] at hsc; omega
          · have hlt : (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card < 1 := by
              by_contra hge; exact hm ((Iff.of_eq Nat.ble_eq).mpr (by omega))
            rw [if_neg hm] at hsc; omega
        · have hb1 : Nat.ble 6 (colorSupp c3 c).card = false := by
            cases h : Nat.ble 6 (colorSupp c3 c).card; rfl; exact absurd (hble1.mp h) h6
          rw [hb1] at hsc; simp only [Bool.false_eq_true, ite_false] at hsc
          by_cases hm : Nat.ble 1 (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card = true
          · rw [hm] at hsc; simp only [ite_true] at hsc; omega
          · have hlt : (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card < 1 := by
              by_contra hge; exact hm ((Iff.of_eq Nat.ble_eq).mpr (by omega))
            rw [if_neg hm] at hsc; omega
      rw [hE, card_empty]; omega

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

/-- `k6ScVal` is antitone in `rb`. -/
lemma k6ScVal_anti_rb (d2 d3 nd wc rb1 rb2 : ℕ) (h : rb1 ≤ rb2) :
    k6ScVal d2 d3 nd wc rb2 ≤ k6ScVal d2 d3 nd wc rb1 := by
  dsimp only [k6ScVal]
  have h1 : (if Nat.ble (nd - 1) rb1 = true then nd - 1 else rb1) ≤
      (if Nat.ble (nd - 1) rb2 = true then nd - 1 else rb2) := by
    by_cases a : nd - 1 ≤ rb1
    · have b : nd - 1 ≤ rb2 := a.trans h
      rw [if_pos ((Iff.of_eq Nat.ble_eq).mpr a), if_pos ((Iff.of_eq Nat.ble_eq).mpr b)]
    · rw [if_neg (fun hm => a ((Iff.of_eq Nat.ble_eq).mp hm))]
      by_cases b : nd - 1 ≤ rb2
      · rw [if_pos ((Iff.of_eq Nat.ble_eq).mpr b)]; omega
      · rw [if_neg (fun hm => b ((Iff.of_eq Nat.ble_eq).mp hm))]; exact h
  omega

/-- Key monotonicity: for any active vertex `v ∈ T` of type `t < 8` and color `c` with `v ∉ colorSupp c3 c`,
`k6ScLo p t c.1 ≤ k6ScVal (d2 v) (d3 v) (need v) (k6ProfW p c.1) (bef v c)`. -/
lemma k6ScLo_le_actual (L : Finset (Finset (Fin 13))) (p : ℕ) (hp : p < 16)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW p c.1)
    (hb1L3 : b₁ ∈ L3) (hb2L3 : b₂ ∈ L3)
    (hcb1 : (c3 ⟨b₁, hb1L3⟩).1 = k6ProfCB1 p)
    (hcb2 : (c3 ⟨b₂, hb2L3⟩).1 = k6ProfCB2 p)
    (v : Fin 13) (t : Fin 8) (nd : ℕ)
    (hd2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = k6VTypeD2 t.1)
    (hd3 : ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = k6VTypeD3 t.1)
    (hd4 : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = k6VTypeD4 t.1)
    (hnd : nd = k6VTypeNd t.1)
    (hb1_if : t.1 = 5 → v ∈ b₁)
    (hb2_if : (t.1 = 3 ∨ t.1 = 4) → v ∈ b₂)
    (c : Fin 6) (hvnot : v ∉ colorSupp c3 c) :
    k6ScLo p t.1 c.1 ≤
      k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card
        ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card
        nd (colorSupp c3 c).card
        (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  rw [k6ScLo_eq_formula_val p t.1 c.1 hp t.2 c.2, hd2, hd3, hnd, hw c]
  dsimp only [k6ScLoFormula]
  refine k6ScVal_anti_rb _ _ _ _ _ _ ?_
  let Fv : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 => v ∈ colorSupp c3 j
  let Bef : Finset (Fin 6) := Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2
  let LtC : Finset (Fin 6) := Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1
  have hLtC_card : LtC.card = c.1 := by
    rw [← card_image_of_injective _ Fin.val_injective]
    have heq : LtC.image Fin.val = Finset.range c.1 := by
      ext n; simp only [mem_image, LtC, mem_filter, mem_univ, true_and, mem_range]
      exact ⟨fun ⟨j, hj, hjn⟩ => hjn ▸ hj, fun hn => ⟨⟨n, by omega⟩, hn, rfl⟩⟩
    rw [heq, card_range]
  have hBef_eq : Bef.card + (Fv ∩ LtC).card = c.1 := by
    have hd : Disjoint Bef (Fv ∩ LtC) := disjoint_left.mpr fun j h1 h2 =>
      (mem_filter.mp h1).2.2 (mem_filter.mp (mem_inter.mp h2).1).2
    have hu : Bef ∪ (Fv ∩ LtC) = LtC := by
      ext j; simp only [mem_union, mem_inter, Bef, Fv, LtC, mem_filter, mem_univ, true_and]; tauto
    rw [← card_union_of_disjoint hd, hu, hLtC_card]
  have hFv_card : Fv.card = k6VTypeD3 t.1 := by
    rw [← hd3]
    symm
    refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
      (fun b1 h1 b2 h2 heq => by
        by_contra hne
        exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩ (fun h => hne (Subtype.mk.inj h))
          ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
      (fun j hj => by
        obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hj).2
        exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
  -- When d4 v = 0, every color j ∈ Fv contains a 3-block through v, so w j ≠ 4 ∧ w j ≠ 8!
  have hFv_non4 : k6VTypeD4 t.1 = 0 → ∀ j ∈ Fv, k6ProfW p j.1 ≠ 4 ∧ k6ProfW p j.1 ≠ 8 := fun hd40 j hj => by
    obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hj).2
    have hA_ne1 : A.1 ≠ b₁ := fun h => by
      have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
        card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h ▸ hvA⟩⟩
      omega
    have hA_ne2 : A.1 ≠ b₂ := fun h => by
      have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
        card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h ▸ hvA⟩⟩
      omega
    have hA3 : A.1.card = 3 := by
      have h1 := (mem_filter.mp A.2).2; have h2 := hb3 A.1 (mem_filter.mp A.2).1 hA_ne1 hA_ne2; omega
    have hwc := hw (c3 A)
    rw [colorSupp_card_eq_sum c3 hc3 (c3 A)] at hwc
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c3 A
    have hACc : A.1 ∈ Cc := mem_filter.mpr ⟨A.2, A.2, rfl⟩
    have hsum_A : ∑ b ∈ Cc, b.card = 3 + ∑ b ∈ Cc.erase A.1, b.card := by
      rw [← add_sum_erase Cc Finset.card hACc, hA3]
    -- Since A.1 is a 3-block in Cc, Cc cannot have sum 4 or 8 (every other block has card 3 or 4, and |Cc| ≤ 2? Wait:
    -- even simpler, if sum = 4 then erase has sum 1 impossible since every block has card ≥ 3!
    -- if sum = 8 then erase has sum 5 impossible since every block has card ∈ {3, 4} -> sum is 0, 3, 4, 6, 7, ...!)
    have hall34 : ∀ b ∈ Cc.erase A.1, b.card = 3 ∨ b.card = 4 := fun b hb => by
      have hbL3 := (mem_filter.mp (mem_erase.mp hb).2).1
      have h3 := (mem_filter.mp hbL3).2
      by_cases e1 : b = b₁; · exact Or.inr (e1 ▸ hb1c)
      · by_cases e2 : b = b₂; · exact Or.inr (e2 ▸ hb2c)
        · have := hb3 b (mem_filter.mp hbL3).1 e1 e2; omega
    have hno15 : ∑ b ∈ Cc.erase A.1, b.card ≠ 1 ∧ ∑ b ∈ Cc.erase A.1, b.card ≠ 5 := by
      rcases Nat.eq_zero_or_pos (Cc.erase A.1).card with h0 | hpos
      · rw [card_eq_zero.mp h0, sum_empty]; omega
      · by_cases h1 : (Cc.erase A.1).card = 1
        · obtain ⟨B, hB⟩ := card_eq_one.mp h1
          have hB34 := hall34 B (hB ▸ mem_singleton_self B)
          rw [hB, sum_singleton]; omega
        · have hge2 : 2 ≤ (Cc.erase A.1).card := by omega
          have hge6 : 6 ≤ ∑ b ∈ Cc.erase A.1, b.card := by
            calc 6 = 3 * 2 := by decide
              _ ≤ 3 * (Cc.erase A.1).card := Nat.mul_le_mul_left 3 hge2
              _ = ∑ _b ∈ Cc.erase A.1, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ b ∈ Cc.erase A.1, b.card := sum_le_sum fun b hb => by rcases hall34 b hb with h | h <;> omega
          omega
    have hwc_eq : ∑ b ∈ Cc, b.card = k6ProfW p (c3 A).1 := hwc
    omega
  -- Compute afterOk as Finset cardinality!
  let AfterOk : Finset (Fin 6) := Finset.univ.filter fun j : Fin 6 =>
    c.1 < j.1 ∧ k6ProfW p j.1 ≠ 4 ∧ k6ProfW p j.1 ≠ 8
  have hafter_eq :
      (let ok := fun j => if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0
       ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5) = AfterOk.card := by
    have h1 : AfterOk.card = ∑ j : Fin 6, if c.1 < j.1 ∧ k6ProfW p j.1 ≠ 4 ∧ k6ProfW p j.1 ≠ 8 then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [h1, Fin.sum_univ_six]
    have hpt : ∀ j : ℕ, (if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0) =
        (if c.1 < j ∧ k6ProfW p j ≠ 4 ∧ k6ProfW p j ≠ 8 then 1 else 0) := fun j => by
      have hiff : (Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8) = true ↔
          (c.1 < j ∧ k6ProfW p j ≠ 4 ∧ k6ProfW p j ≠ 8) := by
        simp only [Bool.and_eq_true, Bool.not_eq_true', Iff.of_eq Nat.blt_eq]
        constructor
        · rintro ⟨⟨h1, h4⟩, h8⟩
          exact ⟨h1, fun e => by rw [e] at h4; exact Bool.noConfusion h4,
            fun e => by rw [e] at h8; exact Bool.noConfusion h8⟩
        · rintro ⟨h1, h4, h8⟩
          refine ⟨⟨h1, ?_⟩, ?_⟩
          · cases hb : Nat.beq (k6ProfW p j) 4; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h4
          · cases hb : Nat.beq (k6ProfW p j) 8; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) h8
      by_cases h : c.1 < j ∧ k6ProfW p j ≠ 4 ∧ k6ProfW p j ≠ 8
      · rw [if_pos h, if_pos (hiff.mpr h)]
      · rw [if_neg h, if_neg (fun hm => h (hiff.mp hm))]
    dsimp only; rw [hpt 0, hpt 1, hpt 2, hpt 3, hpt 4, hpt 5]; rfl
  -- Now split on t.1 ∈ 0..7!
  have hcnotF : c ∉ Fv := fun h => hvnot (mem_filter.mp h).2
  fin_cases t
  · -- t = 0: rbMax = c.1
    change Bef.card ≤ c.1; omega
  · -- t = 1: Fv.card = 1, Fv ⊆ {j | w j ≠ 4, 8}
    change Bef.card ≤ c.1 - (1 - (let ok := fun j => if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0; ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5))
    rw [hafter_eq]
    have hsub : Fv \ LtC ⊆ AfterOk := fun j hj => by
      have hjF := (mem_sdiff.mp hj).1; have hjNotLt := (mem_sdiff.mp hj).2
      have hne : j ≠ c := fun h => hcnotF (h ▸ hjF)
      have hgt : c.1 < j.1 := by
        have hnotlt : ¬ j.1 < c.1 := fun h => hjNotLt (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hne_val : j.1 ≠ c.1 := fun h => hne (Fin.ext h)
        omega
      have hn4 := hFv_non4 rfl j hjF
      exact mem_filter.mpr ⟨mem_univ _, hgt, hn4.1, hn4.2⟩
    have hpart := card_sdiff_add_card_inter Fv LtC
    have hle := card_le_card hsub
    have hF1 : Fv.card = 1 := hFv_card
    omega
  · -- t = 2: identical to t = 1!
    change Bef.card ≤ c.1 - (1 - (let ok := fun j => if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0; ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5))
    rw [hafter_eq]
    have hsub : Fv \ LtC ⊆ AfterOk := fun j hj => by
      have hjF := (mem_sdiff.mp hj).1; have hjNotLt := (mem_sdiff.mp hj).2
      have hne : j ≠ c := fun h => hcnotF (h ▸ hjF)
      have hgt : c.1 < j.1 := by
        have hnotlt : ¬ j.1 < c.1 := fun h => hjNotLt (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hne_val : j.1 ≠ c.1 := fun h => hne (Fin.ext h)
        omega
      have hn4 := hFv_non4 rfl j hjF
      exact mem_filter.mpr ⟨mem_univ _, hgt, hn4.1, hn4.2⟩
    have hpart := card_sdiff_add_card_inter Fv LtC
    have hle := card_le_card hsub
    have hF1 : Fv.card = 1 := hFv_card
    omega
  · -- t = 3: v ∈ b₂, so cb2 ∈ Fv!
    change Bef.card ≤ if Nat.blt (k6ProfCB2 p) c.1 = true then c.1 - 1 else c.1
    by_cases hlt : k6ProfCB2 p < c.1
    · rw [if_pos ((Iff.of_eq Nat.blt_eq).mpr hlt)]
      have hmem : c3 ⟨b₂, mem_filter.mpr ⟨hb2L, by omega⟩⟩ ∈ Fv ∩ LtC :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hb2_if (Or.inl rfl)⟩⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [hcb2]; exact hlt⟩⟩
      have hpos : 1 ≤ (Fv ∩ LtC).card := card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [if_neg (fun hm => hlt ((Iff.of_eq Nat.blt_eq).mp hm))]; omega
  · -- t = 4: v ∈ b₂, identical to t = 3!
    change Bef.card ≤ if Nat.blt (k6ProfCB2 p) c.1 = true then c.1 - 1 else c.1
    by_cases hlt : k6ProfCB2 p < c.1
    · rw [if_pos ((Iff.of_eq Nat.blt_eq).mpr hlt)]
      have hmem : c3 ⟨b₂, mem_filter.mpr ⟨hb2L, by omega⟩⟩ ∈ Fv ∩ LtC :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hb2_if (Or.inr rfl)⟩⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [hcb2]; exact hlt⟩⟩
      have hpos : 1 ≤ (Fv ∩ LtC).card := card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [if_neg (fun hm => hlt ((Iff.of_eq Nat.blt_eq).mp hm))]; omega
  · -- t = 5: v ∈ b₁, so cb1 ∈ Fv!
    change Bef.card ≤ if Nat.blt (k6ProfCB1 p) c.1 = true then c.1 - 1 else c.1
    by_cases hlt : k6ProfCB1 p < c.1
    · rw [if_pos ((Iff.of_eq Nat.blt_eq).mpr hlt)]
      have hmem : c3 ⟨b₁, mem_filter.mpr ⟨hb1L, by omega⟩⟩ ∈ Fv ∩ LtC :=
        mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hb1_if rfl⟩⟩,
          mem_filter.mpr ⟨mem_univ _, by rw [hcb1]; exact hlt⟩⟩
      have hpos : 1 ≤ (Fv ∩ LtC).card := card_pos.mpr ⟨_, hmem⟩
      omega
    · rw [if_neg (fun hm => hlt ((Iff.of_eq Nat.blt_eq).mp hm))]; omega
  · -- t = 6: Fv.card = 2, Fv ⊆ {j | w j ≠ 4, 8}
    change Bef.card ≤ c.1 - (2 - (let ok := fun j => if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0; ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5))
    rw [hafter_eq]
    have hsub : Fv \ LtC ⊆ AfterOk := fun j hj => by
      have hjF := (mem_sdiff.mp hj).1; have hjNotLt := (mem_sdiff.mp hj).2
      have hne : j ≠ c := fun h => hcnotF (h ▸ hjF)
      have hgt : c.1 < j.1 := by
        have hnotlt : ¬ j.1 < c.1 := fun h => hjNotLt (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hne_val : j.1 ≠ c.1 := fun h => hne (Fin.ext h)
        omega
      have hn4 := hFv_non4 rfl j hjF
      exact mem_filter.mpr ⟨mem_univ _, hgt, hn4.1, hn4.2⟩
    have hpart := card_sdiff_add_card_inter Fv LtC
    have hle := card_le_card hsub
    have hF2 : Fv.card = 2 := hFv_card
    omega
  · -- t = 7: identical to t = 6!
    change Bef.card ≤ c.1 - (2 - (let ok := fun j => if Nat.blt c.1 j && !Nat.beq (k6ProfW p j) 4 && !Nat.beq (k6ProfW p j) 8 then 1 else 0; ok 0 + ok 1 + ok 2 + ok 3 + ok 4 + ok 5))
    rw [hafter_eq]
    have hsub : Fv \ LtC ⊆ AfterOk := fun j hj => by
      have hjF := (mem_sdiff.mp hj).1; have hjNotLt := (mem_sdiff.mp hj).2
      have hne : j ≠ c := fun h => hcnotF (h ▸ hjF)
      have hgt : c.1 < j.1 := by
        have hnotlt : ¬ j.1 < c.1 := fun h => hjNotLt (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hne_val : j.1 ≠ c.1 := fun h => hne (Fin.ext h)
        omega
      have hn4 := hFv_non4 rfl j hjF
      exact mem_filter.mpr ⟨mem_univ _, hgt, hn4.1, hn4.2⟩
    have hpart := card_sdiff_add_card_inter Fv LtC
    have hle := card_le_card hsub
    have hF2 : Fv.card = 2 := hFv_card
    omega

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

set_option maxHeartbeats 600000 in
/-- Unpack `k6CheckCapProf p = true` and `k6CheckProfMatch p = true` for a concrete valid non-special tuple. -/
lemma k6CheckCap_extract (p sid n0 n1 n2 n3 n4 n5 n6 n7 : ℕ)
    (hp : p < 16) (hsid : sid < 4)
    (hn0 : n0 = if Nat.beq sid 0 then 1 else 0)
    (hn2 : n2 = if Nat.beq sid 1 then 1 else 0)
    (hn4 : n4 = if Nat.beq sid 2 then 1 else 0)
    (hn7 : n7 = if Nat.beq sid 3 then 1 else 0)
    (hn5 : n5 < 5) (hn3 : n3 ≤ n5) (hn34 : n3 + n4 ≤ n5)
    (hn3_ok : 0 < n3 → 0 < n0 + n2 + n4)
    (hn1_le : n1 ≤ k6OutCap p - (n0 + n2 + n7))
    (hn1_ok : 0 < n1 → 0 < n0 + n2)
    (hn6_le : n6 ≤ k6OutCap p - (n0 + n2 + n7) - n1)
    (hnotSpec : k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 = false)
    (hvalid : k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7 = true) :
    let tid := k6TblId p sid n1
    let tbl := k6XTbl tid
    tid < 89 ∧ k6TblProf tid = p ∧
    (0 < n0 → k6TypeActive tbl 0 = true) ∧
    (0 < n1 → k6TypeActive tbl 1 = true) ∧
    (0 < n2 → k6TypeActive tbl 2 = true) ∧
    (0 < n3 → k6TypeActive tbl 3 = true) ∧
    (0 < n4 → k6TypeActive tbl 4 = true) ∧
    (0 < n5 → k6TypeActive tbl 5 = true) ∧
    (0 < n6 → k6TypeActive tbl 6 = true) ∧
    (0 < n7 → k6TypeActive tbl 7 = true) ∧
    ∀ (c : ℕ), c < 6 →
      let wc := k6ProfW p c
      let capTot := 13 - wc
      let capOut := k6OutCap p - k6K3 wc
      let cb1 := k6ProfCB1 p; let cb2 := k6ProfCB2 p
      let x0 := tbl 0 c; let x1 := tbl 1 c; let x2 := tbl 2 c
      let x3 := if Nat.beq c cb2 then 0 else tbl 3 c
      let x4 := if Nat.beq c cb2 then 0 else tbl 4 c
      let x5 := if Nat.beq c cb1 then 0 else tbl 5 c
      let x6 := tbl 6 c; let x7 := tbl 7 c
      let totX := n0 * x0 + n1 * x1 + n2 * x2 + n3 * x3 + n4 * x4 + n5 * x5 + n6 * x6 + n7 * x7
      ∀ (b : ℕ), 1 ≤ b → b < capTot →
        totX ≤ 60 * b ∨
        k6DualOkFast capTot capOut b
          (if Nat.ble (k6ScLo p 0 c) b then x0 else 0) (if Nat.ble (k6ScLo p 1 c) b then x1 else 0)
          (if Nat.ble (k6ScLo p 2 c) b then x2 else 0) (if Nat.ble (k6ScLo p 3 c) b then x3 else 0)
          (if Nat.ble (k6ScLo p 4 c) b then x4 else 0) (if Nat.ble (k6ScLo p 5 c) b then x5 else 0)
          (if Nat.ble (k6ScLo p 6 c) b then x6 else 0) (if Nat.ble (k6ScLo p 7 c) b then x7 else 0)
          n0 n1 n2 n3 n4 n5 n6 n7 = true := by
  have hcap := k6CheckCap_all p hp
  have hpm := (allN_true_iff _ _).mp k6CheckProfMatch_all p hp
  dsimp only [k6CheckCapProf] at hcap
  dsimp only [k6CheckProfMatch] at hpm
  have hcap1 := (allN_true_iff _ _).mp hcap sid hsid
  have hpm1 := (allN_true_iff _ _).mp hpm sid hsid
  rw [← hn0, ← hn2, ← hn4, ← hn7] at hcap1 hpm1
  have hb3 : (Nat.blt 0 n1 && Nat.beq (n0 + n2) 0) = false := by
    cases h1 : Nat.blt 0 n1
    · rfl
    · cases h2 : Nat.beq (n0 + n2) 0
      · rfl
      · have hpos := (Iff.of_eq Nat.blt_eq).mp h1
        have hzero := Nat.eq_of_beq_eq_true h2
        have := hn1_ok hpos; omega
  have hb1 : Nat.blt n5 (n3 + n4) = false := by
    cases h : Nat.blt n5 (n3 + n4); rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  have hb2 : (Nat.blt 0 n3 && Nat.beq (n0 + n2 + n4) 0) = false := by
    cases h1 : Nat.blt 0 n3
    · rfl
    · cases h2 : Nat.beq (n0 + n2 + n4) 0
      · rfl
      · have hpos := (Iff.of_eq Nat.blt_eq).mp h1
        have hzero := Nat.eq_of_beq_eq_true h2
        have := hn3_ok hpos; omega
  have hpm_ok : (Nat.blt (k6TblId p sid n1) 89 && Nat.beq (k6TblProf (k6TblId p sid n1)) p) = true := by
    have hpm2 := (allN_true_iff _ _).mp hpm1 n1 (by omega)
    rw [if_neg (by rw [hb3]; exact Bool.false_ne_true)] at hpm2
    by_contra hnot
    have hf : (Nat.blt (k6TblId p sid n1) 89 && Nat.beq (k6TblProf (k6TblId p sid n1)) p) = false := by
      cases h : (Nat.blt (k6TblId p sid n1) 89 && Nat.beq (k6TblProf (k6TblId p sid n1)) p)
      · rfl
      · exact absurd h hnot
    rw [if_neg (by rw [hf]; exact Bool.false_ne_true)] at hpm2
    have hpm3 := (allN_true_iff _ _).mp hpm2 n5 hn5
    have hpm4 := (allN_true_iff _ _).mp hpm3 n3 (by omega)
    rw [if_neg (by rw [hb1]; exact Bool.false_ne_true), if_neg (by rw [hb2]; exact Bool.false_ne_true)] at hpm4
    have hpm5 := (allN_true_iff _ _).mp hpm4 n6 (by omega)
    rw [if_neg (by rw [hnotSpec]; exact Bool.false_ne_true), hvalid] at hpm5
    exact Bool.false_ne_true hpm5
  rw [Bool.and_eq_true] at hpm_ok
  have htid_lt : k6TblId p sid n1 < 89 := (Iff.of_eq Nat.blt_eq).mp hpm_ok.1
  have hprof_eq : k6TblProf (k6TblId p sid n1) = p := Nat.eq_of_beq_eq_true hpm_ok.2
  have hcap2 := (allN_true_iff _ _).mp hcap1 n5 hn5
  have hcap3 := (allN_true_iff _ _).mp hcap2 n3 (by omega)
  rw [if_neg (by rw [hb1]; exact Bool.false_ne_true), if_neg (by rw [hb2]; exact Bool.false_ne_true)] at hcap3
  have hcap4 := (allN_true_iff _ _).mp hcap3 n1 (by omega)
  rw [if_neg (by rw [hb3]; exact Bool.false_ne_true)] at hcap4
  have hcap5 := (allN_true_iff _ _).mp hcap4 n6 (by omega)
  rw [if_neg (by rw [hnotSpec]; exact Bool.false_ne_true), if_neg (by rw [hvalid]; decide)] at hcap5
  simp only [Bool.and_eq_true] at hcap5
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha0, ha1⟩, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, hcols⟩ := hcap5
  have hact : ∀ (k : ℕ) (b : Bool), (Nat.beq k 0 || b) = true → 0 < k → b = true := fun k b hor hpos => by
    rw [Bool.or_eq_true] at hor; rcases hor with h | h
    · have := Nat.eq_of_beq_eq_true h; omega
    · exact h
  refine ⟨htid_lt, hprof_eq, hact _ _ ha0, hact _ _ ha1, hact _ _ ha2, hact _ _ ha3,
    hact _ _ ha4, hact _ _ ha5, hact _ _ ha6, hact _ _ ha7, fun c hc => ?_⟩
  have hcol := (all6_true_iff _).mp hcols c hc
  dsimp only
  intro b hb1' hb_lt
  by_cases htot1 : Nat.ble (n0 * k6XTbl (k6TblId p sid n1) 0 c + n1 * k6XTbl (k6TblId p sid n1) 1 c +
      n2 * k6XTbl (k6TblId p sid n1) 2 c +
      n3 * (if Nat.beq c (k6ProfCB2 p) then 0 else k6XTbl (k6TblId p sid n1) 3 c) +
      n4 * (if Nat.beq c (k6ProfCB2 p) then 0 else k6XTbl (k6TblId p sid n1) 4 c) +
      n5 * (if Nat.beq c (k6ProfCB1 p) then 0 else k6XTbl (k6TblId p sid n1) 5 c) +
      n6 * k6XTbl (k6TblId p sid n1) 6 c + n7 * k6XTbl (k6TblId p sid n1) 7 c) 60 = true
  · left; have := Nat.le_of_ble_eq_true htot1; omega
  · rw [if_neg htot1] at hcol
    have hb_res := (allN_true_iff _ _).mp hcol (b - 1) (by omega)
    have hbeq : b - 1 + 1 = b := by omega
    rw [hbeq] at hb_res
    by_cases htotb : Nat.ble (n0 * k6XTbl (k6TblId p sid n1) 0 c + n1 * k6XTbl (k6TblId p sid n1) 1 c +
        n2 * k6XTbl (k6TblId p sid n1) 2 c +
        n3 * (if Nat.beq c (k6ProfCB2 p) then 0 else k6XTbl (k6TblId p sid n1) 3 c) +
        n4 * (if Nat.beq c (k6ProfCB2 p) then 0 else k6XTbl (k6TblId p sid n1) 4 c) +
        n5 * (if Nat.beq c (k6ProfCB1 p) then 0 else k6XTbl (k6TblId p sid n1) 5 c) +
        n6 * k6XTbl (k6TblId p sid n1) 6 c + n7 * k6XTbl (k6TblId p sid n1) 7 c) (60 * b) = true
    · left; exact Nat.le_of_ble_eq_true htotb
    · right; rw [if_neg htotb] at hb_res; exact hb_res

set_option maxHeartbeats 600000 in
/-- Master LP closer for all non-special `Ind3Free_k6` configurations:
rounds `k6XTbl tid` (denominator `60`) via `exists_static_staircase_of_int_frac` into an exact
static schedule and closes via `close_of_k6_static_schedule`. -/
lemma k6_close_via_lp (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (p : ℕ) (hp : p < 16)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW p c.1)
    (hb1L3 : b₁ ∈ L3) (hb2L3 : b₂ ∈ L3)
    (hcb1 : (c3 ⟨b₁, hb1L3⟩).1 = k6ProfCB1 p)
    (hcb2 : (c3 ⟨b₂, hb2L3⟩).1 = k6ProfCB2 p)
    (s : Fin 13) (T : (Finset (Fin 13))) (need : Fin 13 → ℕ) (vType : Fin 13 → Fin 8)
    (hnd_sQ : ∀ v ∈ insert s b₁, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 7)
    (hnd_oth : ∀ v : Fin 13, v ∉ insert s b₁ →
      7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hT_zero : ∀ v : Fin 13, v ∉ T → need v = 0)
    (hT_prop : ∀ v ∈ T,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = k6VTypeD2 (vType v).1 ∧
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = k6VTypeD3 (vType v).1 ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = k6VTypeD4 (vType v).1 ∧
      need v = k6VTypeNd (vType v).1 ∧
      ((vType v).1 = 5 → v ∈ b₁) ∧
      (((vType v).1 = 3 ∨ (vType v).1 = 4) → v ∈ b₂))
    (sid n0 n1 n2 n3 n4 n5 n6 n7 : ℕ) (hsid : sid < 4)
    (hn0 : n0 = if Nat.beq sid 0 then 1 else 0)
    (hn2 : n2 = if Nat.beq sid 1 then 1 else 0)
    (hn4 : n4 = if Nat.beq sid 2 then 1 else 0)
    (hn7 : n7 = if Nat.beq sid 3 then 1 else 0)
    (hcnt : ∀ t : Fin 8, (T.filter fun v => vType v = t).card =
      match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7)
    (hn5 : n5 < 5) (hn3 : n3 ≤ n5) (hn34 : n3 + n4 ≤ n5)
    (hn3_ok : 0 < n3 → 0 < n0 + n2 + n4)
    (hn1_le : n1 ≤ k6OutCap p - (n0 + n2 + n7))
    (hn1_ok : 0 < n1 → 0 < n0 + n2)
    (hn6_le : n6 ≤ k6OutCap p - (n0 + n2 + n7) - n1)
    (hnotSpec : k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 = false)
    (hvalid : k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7 = true) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  obtain ⟨htid_lt, hprof_eq, ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, hcols⟩ :=
    k6CheckCap_extract p sid n0 n1 n2 n3 n4 n5 n6 n7 hp hsid hn0 hn2 hn4 hn7 hn5 hn3 hn34
      hn3_ok hn1_le hn1_ok hn6_le hnotSpec hvalid
  let tid := k6TblId p sid n1
  let tbl := k6XTbl tid
  let forb (v : Fin 13) : Finset (Fin 6) := Finset.univ.filter fun c : Fin 6 => v ∈ colorSupp c3 c
  let sc (v : Fin 13) (c : Fin 6) : ℕ :=
    k6ScVal (L.filter fun e => e.card = 2 ∧ v ∈ e).card (L3.filter fun b => v ∈ b).card
      (need v) (colorSupp c3 c).card
      (Finset.univ.filter fun c2 : Fin 6 => c2.1 < c.1 ∧ v ∉ colorSupp c3 c2).card
  let X (v : Fin 13) (c : Fin 6) : ℕ :=
    if v ∈ T ∧ c ∉ forb v then tbl (vType v).1 c.1 else 0
  -- 1. X v c ≤ 60
  have hX_le : ∀ v c, X v c ≤ 60 := fun v c => by
    dsimp only [X]; split_ifs
    · exact k6XTbl_le_60 tid (vType v).1 c.1 htid_lt (vType v).2 c.2
    · omega
  -- 2. c ∈ forb v → X v c = 0
  have hX_forb : ∀ v c, c ∈ forb v → X v c = 0 := fun v c hc => by
    dsimp only [X]; rw [if_neg (fun h => h.2 hc)]
  -- 3. Demand: 60 * need v ≤ ∑ c : Fin 6, X v c
  have hX_dem : ∀ v : Fin 13, 60 * need v ≤ ∑ c : Fin 6, X v c := fun v => by
    by_cases hvT : v ∈ T
    · obtain ⟨hd2, hd3, hd4, hnd, hb1_if, hb2_if⟩ := hT_prop v hvT
      have hact_t : k6TypeActive tbl (vType v).1 = true := by
        have hpos : 0 < (T.filter fun u => vType u = vType v).card :=
          card_pos.mpr ⟨v, mem_filter.mpr ⟨hvT, rfl⟩⟩
        have hc := hcnt (vType v)
        match ht : vType v with
        | ⟨0, _⟩ => exact ha0 (by rw [ht] at hc hpos; change _ = n0 at hc; omega)
        | ⟨1, _⟩ => exact ha1 (by rw [ht] at hc hpos; change _ = n1 at hc; omega)
        | ⟨2, _⟩ => exact ha2 (by rw [ht] at hc hpos; change _ = n2 at hc; omega)
        | ⟨3, _⟩ => exact ha3 (by rw [ht] at hc hpos; change _ = n3 at hc; omega)
        | ⟨4, _⟩ => exact ha4 (by rw [ht] at hc hpos; change _ = n4 at hc; omega)
        | ⟨5, _⟩ => exact ha5 (by rw [ht] at hc hpos; change _ = n5 at hc; omega)
        | ⟨6, _⟩ => exact ha6 (by rw [ht] at hc hpos; change _ = n6 at hc; omega)
        | ⟨7, _⟩ => exact ha7 (by rw [ht] at hc hpos; change _ = n7 at hc; omega)
      have hdemTid := (allN_true_iff _ _).mp k6CheckDem_true tid htid_lt
      dsimp only [k6CheckDemTid] at hdemTid
      rw [hprof_eq] at hdemTid
      have hdem_t := (all8_true_iff _).mp hdemTid (vType v).1 (vType v).2
      have htot_nz : Nat.beq (tbl (vType v).1 0 + tbl (vType v).1 1 + tbl (vType v).1 2 +
          tbl (vType v).1 3 + tbl (vType v).1 4 + tbl (vType v).1 5) 0 = false := by
        dsimp only [k6TypeActive] at hact_t; cases h : Nat.beq _ 0 <;> simp_all
      have htot_nz' : Nat.beq (k6XTbl tid (vType v).1 0 + k6XTbl tid (vType v).1 1 + k6XTbl tid (vType v).1 2 +
          k6XTbl tid (vType v).1 3 + k6XTbl tid (vType v).1 4 + k6XTbl tid (vType v).1 5) 0 = false := htot_nz
      rw [if_neg (by rw [htot_nz']; exact Bool.false_ne_true)] at hdem_t
      have htot_eq : ∑ c : Fin 6, tbl (vType v).1 c.1 =
          tbl (vType v).1 0 + tbl (vType v).1 1 + tbl (vType v).1 2 +
          tbl (vType v).1 3 + tbl (vType v).1 4 + tbl (vType v).1 5 := by
        rw [Fin.sum_univ_six]; rfl
      have hX_sum : (∑ c : Fin 6, X v c) + (∑ c ∈ forb v, tbl (vType v).1 c.1) =
          ∑ c : Fin 6, tbl (vType v).1 c.1 := by
        have hsplit := sum_filter_add_sum_filter_not Finset.univ (fun c : Fin 6 => c ∉ forb v) (fun c => tbl (vType v).1 c.1)
        have h1 : ∑ c : Fin 6, X v c = ∑ c ∈ Finset.univ.filter (fun c : Fin 6 => c ∉ forb v), tbl (vType v).1 c.1 := by
          rw [sum_filter]; exact sum_congr rfl fun c _ => by dsimp only [X]; by_cases hc : c ∉ forb v <;> simp [hvT, hc]
        have h2 : Finset.univ.filter (fun c : Fin 6 => ¬ c ∉ forb v) = forb v := by ext c; simp
        rw [h2] at hsplit; rw [h1]; exact hsplit
      have hFv_card : (forb v).card = k6VTypeD3 (vType v).1 := by
        rw [← hd3]; symm
        refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
          (fun b hb => mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
          (fun b1 h1 b2 h2 heq => by
            by_contra hne
            exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩ (fun h => hne (Subtype.mk.inj h))
              ⟨v, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
          (fun j hj => by
            obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hj).2
            exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
      have hFv_non4 : k6VTypeD4 (vType v).1 = 0 → ∀ j ∈ forb v, k6ProfW p j.1 ≠ 4 ∧ k6ProfW p j.1 ≠ 8 := fun hd40 j hj => by
        obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hj).2
        have hA_ne1 : A.1 ≠ b₁ := fun h => by
          have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
            card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h ▸ hvA⟩⟩
          omega
        have hA_ne2 : A.1 ≠ b₂ := fun h => by
          have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
            card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h ▸ hvA⟩⟩
          omega
        have hA3 : A.1.card = 3 := by
          have h1 := (mem_filter.mp A.2).2; have h2 := hb3 A.1 (mem_filter.mp A.2).1 hA_ne1 hA_ne2; omega
        have hwc := hw (c3 A); rw [colorSupp_card_eq_sum c3 hc3 (c3 A)] at hwc
        let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c3 A
        have hACc : A.1 ∈ Cc := mem_filter.mpr ⟨A.2, A.2, rfl⟩
        have hsum_A : ∑ b ∈ Cc, b.card = 3 + ∑ b ∈ Cc.erase A.1, b.card := by
          rw [← add_sum_erase Cc Finset.card hACc, hA3]
        have hCc_le2 : Cc.card ≤ 2 := hc3_le2 (c3 A)
        have hwc_eq : ∑ b ∈ Cc, b.card = k6ProfW p (c3 A).1 := hwc
        have her_le1 : (Cc.erase A.1).card ≤ 1 := by rw [card_erase_of_mem hACc]; omega
        rcases Nat.eq_zero_or_pos (Cc.erase A.1).card with h0 | h1
        · rw [card_eq_zero.mp h0, sum_empty] at hsum_A; omega
        · obtain ⟨B, hB⟩ := card_eq_one.mp (by omega : (Cc.erase A.1).card = 1)
          have hBL3 := (mem_filter.mp (mem_erase.mp (hB ▸ mem_singleton_self B)).2).1
          have hB3 := (mem_filter.mp hBL3).2; have hB4 := hb4 B (mem_filter.mp hBL3).1
          rw [hB, sum_singleton] at hsum_A; omega
      rw [hnd]
      match ht : vType v with
      | ⟨0, _⟩ =>
        rw [ht] at hdem_t hFv_card hX_sum htot_eq
        change Nat.ble (60 * k6VTypeNd 0) (tbl 0 0 + tbl 0 1 + tbl 0 2 + tbl 0 3 + tbl 0 4 + tbl 0 5) = true at hdem_t
        have hE : forb v = ∅ := card_eq_zero.mp hFv_card
        rw [hE, sum_empty, add_zero] at hX_sum
        have hle := Nat.le_of_ble_eq_true hdem_t
        rw [hX_sum, htot_eq]; exact hle
      | ⟨1, _⟩ =>
        rw [ht] at hdem_t hFv_card hX_sum htot_eq hFv_non4
        change (all6 fun c => if Nat.beq (k6ProfW p c) 4 || Nat.beq (k6ProfW p c) 8 then true else
          Nat.ble (60 * k6VTypeNd 1 + tbl 1 c) (tbl 1 0 + tbl 1 1 + tbl 1 2 + tbl 1 3 + tbl 1 4 + tbl 1 5)) = true at hdem_t
        obtain ⟨f, hf⟩ := card_eq_one.mp hFv_card
        have hf_non4 := hFv_non4 rfl f (hf ▸ mem_singleton_self f)
        have h1 := (all6_true_iff _).mp hdem_t f.1 f.2
        have hnot48 : (Nat.beq (k6ProfW p f.1) 4 || Nat.beq (k6ProfW p f.1) 8) = false := by
          cases h4 : Nat.beq (k6ProfW p f.1) 4
          · cases h8 : Nat.beq (k6ProfW p f.1) 8
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h8) hf_non4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) hf_non4.1
        rw [if_neg (by rw [hnot48]; exact Bool.false_ne_true)] at h1
        have hle := Nat.le_of_ble_eq_true h1
        rw [hf, sum_singleton, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨2, _⟩ =>
        rw [ht] at hdem_t hFv_card hX_sum htot_eq hFv_non4
        change (all6 fun c => if Nat.beq (k6ProfW p c) 4 || Nat.beq (k6ProfW p c) 8 then true else
          Nat.ble (60 * k6VTypeNd 2 + tbl 2 c) (tbl 2 0 + tbl 2 1 + tbl 2 2 + tbl 2 3 + tbl 2 4 + tbl 2 5)) = true at hdem_t
        obtain ⟨f, hf⟩ := card_eq_one.mp hFv_card
        have hf_non4 := hFv_non4 rfl f (hf ▸ mem_singleton_self f)
        have h1 := (all6_true_iff _).mp hdem_t f.1 f.2
        have hnot48 : (Nat.beq (k6ProfW p f.1) 4 || Nat.beq (k6ProfW p f.1) 8) = false := by
          cases h4 : Nat.beq (k6ProfW p f.1) 4
          · cases h8 : Nat.beq (k6ProfW p f.1) 8
            · rfl
            · exact absurd (Nat.eq_of_beq_eq_true h8) hf_non4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) hf_non4.1
        rw [if_neg (by rw [hnot48]; exact Bool.false_ne_true)] at h1
        have hle := Nat.le_of_ble_eq_true h1
        rw [hf, sum_singleton, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨3, _⟩ =>
        have hv2 : v ∈ b₂ := hb2_if (Or.inl (by rw [ht]))
        rw [ht] at hdem_t hFv_card hX_sum htot_eq
        change Nat.ble (60 * k6VTypeNd 3 + tbl 3 (k6ProfCB2 p)) (tbl 3 0 + tbl 3 1 + tbl 3 2 + tbl 3 3 + tbl 3 4 + tbl 3 5) = true at hdem_t
        have hmem : c3 ⟨b₂, hb2L3⟩ ∈ forb v := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hv2⟩⟩
        have hF_eq : forb v = {c3 ⟨b₂, hb2L3⟩} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hFv_card]; rfl)).symm
        have hle := Nat.le_of_ble_eq_true hdem_t
        rw [hF_eq, sum_singleton, hcb2, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨4, _⟩ =>
        have hv2 : v ∈ b₂ := hb2_if (Or.inr (by rw [ht]))
        rw [ht] at hdem_t hFv_card hX_sum htot_eq
        change Nat.ble (60 * k6VTypeNd 4 + tbl 4 (k6ProfCB2 p)) (tbl 4 0 + tbl 4 1 + tbl 4 2 + tbl 4 3 + tbl 4 4 + tbl 4 5) = true at hdem_t
        have hmem : c3 ⟨b₂, hb2L3⟩ ∈ forb v := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hv2⟩⟩
        have hF_eq : forb v = {c3 ⟨b₂, hb2L3⟩} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hFv_card]; rfl)).symm
        have hle := Nat.le_of_ble_eq_true hdem_t
        rw [hF_eq, sum_singleton, hcb2, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨5, _⟩ =>
        have hv1 : v ∈ b₁ := hb1_if (by rw [ht])
        rw [ht] at hdem_t hFv_card hX_sum htot_eq
        change Nat.ble (60 * k6VTypeNd 5 + tbl 5 (k6ProfCB1 p)) (tbl 5 0 + tbl 5 1 + tbl 5 2 + tbl 5 3 + tbl 5 4 + tbl 5 5) = true at hdem_t
        have hmem : c3 ⟨b₁, hb1L3⟩ ∈ forb v := mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨_, rfl, hv1⟩⟩
        have hF_eq : forb v = {c3 ⟨b₁, hb1L3⟩} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hmem) (by rw [hFv_card]; rfl)).symm
        have hle := Nat.le_of_ble_eq_true hdem_t
        rw [hF_eq, sum_singleton, hcb1, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨6, _⟩ =>
        rw [ht] at hdem_t hFv_card hX_sum htot_eq hFv_non4
        change (all6 fun c1 => if Nat.beq (k6ProfW p c1) 4 || Nat.beq (k6ProfW p c1) 8 then true else
          all6 fun c2 => if Nat.ble c2 c1 || Nat.beq (k6ProfW p c2) 4 || Nat.beq (k6ProfW p c2) 8 then true else
          Nat.ble (60 * k6VTypeNd 6 + tbl 6 c1 + tbl 6 c2) (tbl 6 0 + tbl 6 1 + tbl 6 2 + tbl 6 3 + tbl 6 4 + tbl 6 5)) = true at hdem_t
        obtain ⟨a, b, hab, hFab⟩ := card_eq_two.mp hFv_card
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm (by rw [pair_comm]; exact hFab) (by have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega)
        have ha_n4 := hFv_non4 rfl a (hFab ▸ mem_insert_self _ _)
        have hb_n4 := hFv_non4 rfl b (hFab ▸ mem_insert_of_mem (mem_singleton_self _))
        have h1 := (all6_true_iff _).mp hdem_t a.1 a.2
        have hna : (Nat.beq (k6ProfW p a.1) 4 || Nat.beq (k6ProfW p a.1) 8) = false := by
          cases h4 : Nat.beq (k6ProfW p a.1) 4
          · cases h8 : Nat.beq (k6ProfW p a.1) 8; rfl; exact absurd (Nat.eq_of_beq_eq_true h8) ha_n4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) ha_n4.1
        rw [if_neg (by rw [hna]; exact Bool.false_ne_true)] at h1
        have h2 := (all6_true_iff _).mp h1 b.1 b.2
        have hnb : (Nat.ble b.1 a.1 || Nat.beq (k6ProfW p b.1) 4 || Nat.beq (k6ProfW p b.1) 8) = false := by
          have hble_f : Nat.ble b.1 a.1 = false := by cases h : Nat.ble b.1 a.1; rfl; have := Nat.le_of_ble_eq_true h; omega
          cases h4 : Nat.beq (k6ProfW p b.1) 4
          · cases h8 : Nat.beq (k6ProfW p b.1) 8; simp [hble_f]; exact absurd (Nat.eq_of_beq_eq_true h8) hb_n4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) hb_n4.1
        rw [if_neg (by rw [hnb]; exact Bool.false_ne_true)] at h2
        have hle := Nat.le_of_ble_eq_true h2
        rw [hFab, sum_pair hab, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
      | ⟨7, _⟩ =>
        rw [ht] at hdem_t hFv_card hX_sum htot_eq hFv_non4
        change (all6 fun c1 => if Nat.beq (k6ProfW p c1) 4 || Nat.beq (k6ProfW p c1) 8 then true else
          all6 fun c2 => if Nat.ble c2 c1 || Nat.beq (k6ProfW p c2) 4 || Nat.beq (k6ProfW p c2) 8 then true else
          Nat.ble (60 * k6VTypeNd 7 + tbl 7 c1 + tbl 7 c2) (tbl 7 0 + tbl 7 1 + tbl 7 2 + tbl 7 3 + tbl 7 4 + tbl 7 5)) = true at hdem_t
        obtain ⟨a, b, hab, hFab⟩ := card_eq_two.mp hFv_card
        wlog hlt : a.1 < b.1 generalizing a b
        · exact this b a hab.symm (by rw [pair_comm]; exact hFab) (by have : a.1 ≠ b.1 := fun h => hab (Fin.ext h); omega)
        have ha_n4 := hFv_non4 rfl a (hFab ▸ mem_insert_self _ _)
        have hb_n4 := hFv_non4 rfl b (hFab ▸ mem_insert_of_mem (mem_singleton_self _))
        have h1 := (all6_true_iff _).mp hdem_t a.1 a.2
        have hna : (Nat.beq (k6ProfW p a.1) 4 || Nat.beq (k6ProfW p a.1) 8) = false := by
          cases h4 : Nat.beq (k6ProfW p a.1) 4
          · cases h8 : Nat.beq (k6ProfW p a.1) 8; rfl; exact absurd (Nat.eq_of_beq_eq_true h8) ha_n4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) ha_n4.1
        rw [if_neg (by rw [hna]; exact Bool.false_ne_true)] at h1
        have h2 := (all6_true_iff _).mp h1 b.1 b.2
        have hnb : (Nat.ble b.1 a.1 || Nat.beq (k6ProfW p b.1) 4 || Nat.beq (k6ProfW p b.1) 8) = false := by
          have hble_f : Nat.ble b.1 a.1 = false := by cases h : Nat.ble b.1 a.1; rfl; have := Nat.le_of_ble_eq_true h; omega
          cases h4 : Nat.beq (k6ProfW p b.1) 4
          · cases h8 : Nat.beq (k6ProfW p b.1) 8; simp [hble_f]; exact absurd (Nat.eq_of_beq_eq_true h8) hb_n4.2
          · exact absurd (Nat.eq_of_beq_eq_true h4) hb_n4.1
        rw [if_neg (by rw [hnb]; exact Bool.false_ne_true)] at h2
        have hle := Nat.le_of_ble_eq_true h2
        rw [hFab, sum_pair hab, htot_eq] at hX_sum; dsimp only at hX_sum ⊢; omega
    · rw [hT_zero v hvT]; simp
  -- 4. Capacity: ∑_{min 13 (sc v c) ≤ b} X v c ≤ 60 * b
  have hX_cap : ∀ c : Fin 6, ∀ b : ℕ, b ≤ 13 →
      ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v c) ≤ b), X v c ≤ 60 * b := fun c b _ => by
    let S : (Finset (Fin 13)) := (T.filter fun v => c ∉ forb v).filter fun v => min 13 (sc v c) ≤ b
    have hsum_eq : ∑ v ∈ Finset.univ.filter (fun v : Fin 13 => min 13 (sc v c) ≤ b), X v c = ∑ v ∈ S, X v c := by
      symm; refine sum_subset (fun v hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩) fun v hv hvS => ?_
      dsimp only [X]; rw [if_neg]; rintro ⟨hvT, hvnf⟩
      exact hvS (mem_filter.mpr ⟨mem_filter.mpr ⟨hvT, hvnf⟩, (mem_filter.mp hv).2⟩)
    rw [hsum_eq]
    have hScard : S.card ≤ 13 - k6ProfW p c.1 := by
      have hsub : S ⊆ Finset.univ \ colorSupp c3 c := fun v hv =>
        mem_sdiff.mpr ⟨mem_univ _, fun hmem => (mem_filter.mp (mem_filter.mp hv).1).2 (mem_filter.mpr ⟨mem_univ _, hmem⟩)⟩
      calc S.card ≤ (Finset.univ \ colorSupp c3 c).card := card_le_card hsub
        _ = 13 - (colorSupp c3 c).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
        _ = 13 - k6ProfW p c.1 := by rw [hw c]
    by_cases hb0 : b = 0
    · subst hb0
      have hS0 : S = ∅ := by
        ext v; simp only [S, mem_filter, notMem_empty, iff_false]; rintro ⟨⟨hvT, hvnf⟩, hle⟩
        obtain ⟨hd2, hd3, hd4, hnd, hb1_if, hb2_if⟩ := hT_prop v hvT
        have hvn : v ∉ colorSupp c3 c := fun h => hvnf (mem_filter.mpr ⟨mem_univ _, h⟩)
        have hlo := k6ScLo_le_actual L p hp b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 L3 rfl c3 hc3 hw hb1L3 hb2L3 hcb1 hcb2
          v (vType v) (need v) hd2 hd3 hd4 hnd hb1_if hb2_if c hvn
        have hge2 := k6ScLo_ge_two_val p (vType v).1 c.1 hp (vType v).2 c.2
        have hle' : min 13 (sc v c) ≤ 0 := hle
        dsimp only [sc, L3] at hle'; omega
      rw [hS0, sum_empty]; omega
    · by_cases hblt : b < 13 - k6ProfW p c.1
      · -- Use hcols c c.2 b (by omega) hblt!
        have hcap_c := hcols c.1 c.2 b (by omega) hblt
        -- Bound (S.filter isOut).card ≤ k6OutCap p - k6K3 (k6ProfW p c.1)!
        have hSout : (S.filter fun v => (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)).card ≤
            k6OutCap p - k6K3 (k6ProfW p c.1) := by
          -- Every v ∈ S with vType ∈ {0,1,2,6,7} has d4 v = 0 (so v ∉ b₁ ∪ b₂) AND v ∉ colorSupp c3 c!
          let U4 : (Finset (Fin 13)) := b₁ ∪ b₂
          have hsub_out : S.filter (fun v => (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)) ⊆
              (Finset.univ \ U4) \ (colorSupp c3 c \ U4) := fun v hv => by
            have hvS := (mem_filter.mp hv).1; have hvOut := (mem_filter.mp hv).2
            have hvT := (mem_filter.mp (mem_filter.mp hvS).1).1
            have hvnf := (mem_filter.mp (mem_filter.mp hvS).1).2
            have hd4_0 : ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0 := by
              rw [(hT_prop v hvT).2.2.1]
              match h : vType v with
              | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
              | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rw [h] at hvOut; simp at hvOut
            have hnvU4 : v ∉ U4 := fun h => by
              rcases mem_union.mp h with h1 | h2
              · have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
                  card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h1⟩⟩
                omega
              · have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
                  card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h2⟩⟩
                omega
            have hnvC : v ∉ colorSupp c3 c := fun h => hvnf (mem_filter.mpr ⟨mem_univ _, h⟩)
            exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, hnvU4⟩, fun h => hnvC (mem_sdiff.mp h).1⟩
          -- Bound (univ \ U4).card ≤ k6OutCap p!
          have hU4_lb : 13 - k6OutCap p ≤ U4.card := by
            have hcu := card_union_add_card_inter b₁ b₂
            rw [hb1c, hb2c] at hcu
            have hint1 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
            dsimp only [k6OutCap]
            by_cases h8 : Nat.beq (k6ProfW p 0) 8 = true
            · rw [if_pos h8]
              have h8eq : k6ProfW p 0 = 8 := Nat.eq_of_beq_eq_true h8
              have hcb0 : k6ProfCB1 p = 0 ∧ k6ProfCB2 p = 0 := by
                have hp' : p < 16 := hp; interval_cases p <;> simp [k6ProfW, k6ProfCB1, k6ProfCB2] at h8eq ⊢
              have hc12 : c3 ⟨b₁, hb1L3⟩ = c3 ⟨b₂, hb2L3⟩ := Fin.ext (by rw [hcb1, hcb2, hcb0.1, hcb0.2])
              have hdj : (b₁ ∩ b₂).card = 0 := by
                by_contra hne
                exact hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (Subtype.mk.inj h))
                  (card_pos.mp (Nat.pos_of_ne_zero hne)) hc12
              dsimp only [U4]; omega
            · rw [if_neg h8]; dsimp only [U4]; omega
          -- Bound (colorSupp c3 c \ U4).card ≥ k6K3 (k6ProfW p c.1)!
          -- Wait: each 3-block in color c hits b₁ in ≤ 1 point and b₂ in ≤ 1 point -> ≥ 3 - 2 = 1 point outside U4!
          -- And distinct blocks in color c are disjoint -> ≥ (# of 3-blocks in color c) = k6K3 (k6ProfW p c.1) points!
          have hC_out_ge : k6K3 (k6ProfW p c.1) ≤ (colorSupp c3 c \ U4).card := by
            let Cc3 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).filter fun b => b ≠ b₁ ∧ b ≠ b₂
            have hCc3_card : Cc3.card = k6K3 (k6ProfW p c.1) := by
              have hwc := hw c; rw [colorSupp_card_eq_sum c3 hc3 c] at hwc
              let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
              have hle2 : Cc.card ≤ 2 := hc3_le2 c
              have hpart : Cc.card = Cc3.card + (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card :=
                (card_filter_add_card_filter_not (s := Cc) (p := fun b => b ≠ b₁ ∧ b ≠ b₂)).symm
              have hsum_eq : ∑ b ∈ Cc, b.card = 3 * Cc3.card + 4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
                rw [← sum_filter_add_sum_filter_not Cc (fun b => b ≠ b₁ ∧ b ≠ b₂) Finset.card]
                have h3 : ∑ b ∈ Cc3, b.card = 3 * Cc3.card := by
                  calc ∑ b ∈ Cc3, b.card = ∑ _b ∈ Cc3, 3 := sum_congr rfl fun b hb => by
                        have hbL3 := (mem_filter.mp (mem_filter.mp hb).1).1
                        have hne := (mem_filter.mp hb).2
                        have := (mem_filter.mp hbL3).2; have := hb3 b (mem_filter.mp hbL3).1 hne.1 hne.2; omega
                    _ = 3 * Cc3.card := by rw [sum_const, smul_eq_mul, mul_comm]
                have h4 : ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card =
                    4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
                  calc ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card
                      = ∑ _b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), 4 := sum_congr rfl fun b hb => by
                          have hnot := (mem_filter.mp hb).2; push Not at hnot
                          by_cases e1 : b = b₁; exact e1 ▸ hb1c; exact (hnot e1) ▸ hb2c
                    _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
                rw [h3, h4]
              have hwc_eq : ∑ b ∈ Cc, b.card = k6ProfW p c.1 := hwc
              rw [hsum_eq] at hwc_eq
              have hcases : k6ProfW p c.1 = 3 ∨ k6ProfW p c.1 = 4 ∨ k6ProfW p c.1 = 6 ∨
                  k6ProfW p c.1 = 7 ∨ k6ProfW p c.1 = 8 := by
                have hchkW : (allN 16 fun p' => all6 fun c' =>
                    let w := k6ProfW p' c'
                    Nat.beq w 3 || Nat.beq w 4 || Nat.beq w 6 || Nat.beq w 7 || Nat.beq w 8) = true := rfl
                have h1 := (all6_true_iff _).mp ((allN_true_iff _ _).mp hchkW p hp) c.1 c.2
                simp only [Bool.or_eq_true] at h1
                rcases h1 with (((h | h) | h) | h) | h
                · exact Or.inl (Nat.eq_of_beq_eq_true h)
                · exact Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))
                · exact Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h)))
                · exact Or.inr (Or.inr (Or.inr (Or.inl (Nat.eq_of_beq_eq_true h))))
                · exact Or.inr (Or.inr (Or.inr (Or.inr (Nat.eq_of_beq_eq_true h))))
              rcases hcases with h | h | h | h | h
              · rw [h] at hwc_eq ⊢; change Cc3.card = 1; omega
              · rw [h] at hwc_eq ⊢; change Cc3.card = 0; omega
              · rw [h] at hwc_eq ⊢; change Cc3.card = 2; omega
              · rw [h] at hwc_eq ⊢; change Cc3.card = 1; omega
              · rw [h] at hwc_eq ⊢; change Cc3.card = 0; omega
            have hex_pt : ∀ b ∈ Cc3, ∃ x ∈ colorSupp c3 c \ U4, x ∈ b := fun b hb => by
              have hbCc := (mem_filter.mp hb).1; have hne := (mem_filter.mp hb).2
              have hbL3 := (mem_filter.mp hbCc).1; have hbc := (mem_filter.mp hbCc).2.choose_spec
              have hbL := (mem_filter.mp hbL3).1
              have hb3c : b.card = 3 := by have := (mem_filter.mp hbL3).2; have := hb3 b hbL hne.1 hne.2; omega
              have h1 : (b ∩ b₁).card ≤ 1 := hlin b hbL b₁ hb1L hne.1
              have h2 : (b ∩ b₂).card ≤ 1 := hlin b hbL b₂ hb2L hne.2
              have hU : (b ∩ U4).card ≤ 2 := by
                dsimp only [U4]; rw [inter_union_distrib_left]
                exact (card_union_le _ _).trans (by omega)
              have hsd := card_sdiff_add_card_inter b U4
              have hpos : 0 < (b \ U4).card := by omega
              obtain ⟨x, hx⟩ := card_pos.mp hpos
              exact ⟨x, mem_sdiff.mpr ⟨mem_colorSupp.mpr ⟨⟨b, hbL3⟩, hbc, (mem_sdiff.mp hx).1⟩, (mem_sdiff.mp hx).2⟩,
                (mem_sdiff.mp hx).1⟩
            rw [← hCc3_card]
            refine card_le_card_of_injOn (fun b => if h : b ∈ Cc3 then (hex_pt b h).choose else 0)
              (fun b hb => by
                have hb' : b ∈ Cc3 := mem_coe.mp hb; simp only [dif_pos hb']; exact mem_coe.mpr (hex_pt b hb').choose_spec.1)
              (fun b1 h1 b2 h2 heq => by
                have h1' : b1 ∈ Cc3 := mem_coe.mp h1; have h2' : b2 ∈ Cc3 := mem_coe.mp h2
                simp only [dif_pos h1', dif_pos h2'] at heq
                by_contra hne
                have hb1L3 := (mem_filter.mp (mem_filter.mp h1').1).1; have hb1c' := (mem_filter.mp (mem_filter.mp h1').1).2.choose_spec
                have hb2L3 := (mem_filter.mp (mem_filter.mp h2').1).1; have hb2c' := (mem_filter.mp (mem_filter.mp h2').1).2.choose_spec
                have hx1 := (hex_pt b1 h1').choose_spec.2
                have hx2 := (hex_pt b2 h2').choose_spec.2
                rw [← heq] at hx2
                exact hc3 ⟨b1, hb1L3⟩ ⟨b2, hb2L3⟩ (fun h => hne (Subtype.mk.inj h))
                  ⟨_, mem_inter.mpr ⟨hx1, hx2⟩⟩ (hb1c'.trans hb2c'.symm))
          have hsub2 : colorSupp c3 c \ U4 ⊆ Finset.univ \ U4 := fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
          calc (S.filter fun v => (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)).card
              ≤ ((Finset.univ \ U4) \ (colorSupp c3 c \ U4)).card := card_le_card hsub_out
            _ = (Finset.univ \ U4).card - (colorSupp c3 c \ U4).card := card_sdiff_of_subset hsub2
            _ = (13 - U4.card) - (colorSupp c3 c \ U4).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            _ ≤ k6OutCap p - k6K3 (k6ProfW p c.1) := by omega
        -- Bound X v c by effective weight w_t!
        let x0 := tbl 0 c.1; let x1 := tbl 1 c.1; let x2 := tbl 2 c.1
        let x3 := if Nat.beq c.1 (k6ProfCB2 p) then 0 else tbl 3 c.1
        let x4 := if Nat.beq c.1 (k6ProfCB2 p) then 0 else tbl 4 c.1
        let x5 := if Nat.beq c.1 (k6ProfCB1 p) then 0 else tbl 5 c.1
        let x6 := tbl 6 c.1; let x7 := tbl 7 c.1
        let w0 := if Nat.ble (k6ScLo p 0 c.1) b then x0 else 0
        let w1 := if Nat.ble (k6ScLo p 1 c.1) b then x1 else 0
        let w2 := if Nat.ble (k6ScLo p 2 c.1) b then x2 else 0
        let w3 := if Nat.ble (k6ScLo p 3 c.1) b then x3 else 0
        let w4 := if Nat.ble (k6ScLo p 4 c.1) b then x4 else 0
        let w5 := if Nat.ble (k6ScLo p 5 c.1) b then x5 else 0
        let w6 := if Nat.ble (k6ScLo p 6 c.1) b then x6 else 0
        let w7 := if Nat.ble (k6ScLo p 7 c.1) b then x7 else 0
        let wOf (t : Fin 8) : ℕ := match t.1 with | 0 => w0 | 1 => w1 | 2 => w2 | 3 => w3 | 4 => w4 | 5 => w5 | 6 => w6 | _ => w7
        have hX_le_w : ∀ v ∈ S, X v c ≤ wOf (vType v) := fun v hv => by
          have hvT := (mem_filter.mp (mem_filter.mp hv).1).1
          have hvnf := (mem_filter.mp (mem_filter.mp hv).1).2
          have hmin_le := (mem_filter.mp hv).2
          have hvn : v ∉ colorSupp c3 c := fun h => hvnf (mem_filter.mpr ⟨mem_univ _, h⟩)
          obtain ⟨hd2, hd3, hd4, hnd, hb1_if, hb2_if⟩ := hT_prop v hvT
          have hlo := k6ScLo_le_actual L p hp b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 L3 rfl c3 hc3 hw hb1L3 hb2L3 hcb1 hcb2
            v (vType v) (need v) hd2 hd3 hd4 hnd hb1_if hb2_if c hvn
          have hsclo_le : k6ScLo p (vType v).1 c.1 ≤ b := by
            have hbl13 : b < 13 := by omega
            have hmin' : min 13 (sc v c) ≤ b := hmin_le
            dsimp only [sc, L3] at hmin'; omega
          have hble : Nat.ble (k6ScLo p (vType v).1 c.1) b = true := (Iff.of_eq Nat.ble_eq).mpr hsclo_le
          dsimp only [X]; rw [if_pos ⟨hvT, hvnf⟩]
          match ht : vType v with
          | ⟨0, _⟩ => rw [ht] at hble; change tbl 0 c.1 ≤ if Nat.ble (k6ScLo p 0 c.1) b = true then tbl 0 c.1 else 0; rw [if_pos hble]
          | ⟨1, _⟩ => rw [ht] at hble; change tbl 1 c.1 ≤ if Nat.ble (k6ScLo p 1 c.1) b = true then tbl 1 c.1 else 0; rw [if_pos hble]
          | ⟨2, _⟩ => rw [ht] at hble; change tbl 2 c.1 ≤ if Nat.ble (k6ScLo p 2 c.1) b = true then tbl 2 c.1 else 0; rw [if_pos hble]
          | ⟨3, _⟩ =>
            have hcne : c.1 ≠ k6ProfCB2 p := fun h => hvn (by
              have hc_eq : c = c3 ⟨b₂, hb2L3⟩ := Fin.ext (h.trans hcb2.symm)
              rw [hc_eq]; exact mem_colorSupp.mpr ⟨_, rfl, hb2_if (Or.inl (by rw [ht]))⟩)
            have hbeq_f : Nat.beq c.1 (k6ProfCB2 p) = false := by cases h : Nat.beq c.1 (k6ProfCB2 p); rfl; exact absurd (Nat.eq_of_beq_eq_true h) hcne
            rw [ht] at hble
            change tbl 3 c.1 ≤ if Nat.ble (k6ScLo p 3 c.1) b = true then (if Nat.beq c.1 (k6ProfCB2 p) = true then 0 else tbl 3 c.1) else 0
            rw [if_pos hble, if_neg (by rw [hbeq_f]; exact Bool.false_ne_true)]
          | ⟨4, _⟩ =>
            have hcne : c.1 ≠ k6ProfCB2 p := fun h => hvn (by
              have hc_eq : c = c3 ⟨b₂, hb2L3⟩ := Fin.ext (h.trans hcb2.symm)
              rw [hc_eq]; exact mem_colorSupp.mpr ⟨_, rfl, hb2_if (Or.inr (by rw [ht]))⟩)
            have hbeq_f : Nat.beq c.1 (k6ProfCB2 p) = false := by cases h : Nat.beq c.1 (k6ProfCB2 p); rfl; exact absurd (Nat.eq_of_beq_eq_true h) hcne
            rw [ht] at hble
            change tbl 4 c.1 ≤ if Nat.ble (k6ScLo p 4 c.1) b = true then (if Nat.beq c.1 (k6ProfCB2 p) = true then 0 else tbl 4 c.1) else 0
            rw [if_pos hble, if_neg (by rw [hbeq_f]; exact Bool.false_ne_true)]
          | ⟨5, _⟩ =>
            have hcne : c.1 ≠ k6ProfCB1 p := fun h => hvn (by
              have hc_eq : c = c3 ⟨b₁, hb1L3⟩ := Fin.ext (h.trans hcb1.symm)
              rw [hc_eq]; exact mem_colorSupp.mpr ⟨_, rfl, hb1_if (by rw [ht])⟩)
            have hbeq_f : Nat.beq c.1 (k6ProfCB1 p) = false := by cases h : Nat.beq c.1 (k6ProfCB1 p); rfl; exact absurd (Nat.eq_of_beq_eq_true h) hcne
            rw [ht] at hble
            change tbl 5 c.1 ≤ if Nat.ble (k6ScLo p 5 c.1) b = true then (if Nat.beq c.1 (k6ProfCB1 p) = true then 0 else tbl 5 c.1) else 0
            rw [if_pos hble, if_neg (by rw [hbeq_f]; exact Bool.false_ne_true)]
          | ⟨6, _⟩ => rw [ht] at hble; change tbl 6 c.1 ≤ if Nat.ble (k6ScLo p 6 c.1) b = true then tbl 6 c.1 else 0; rw [if_pos hble]
          | ⟨7, _⟩ => rw [ht] at hble; change tbl 7 c.1 ≤ if Nat.ble (k6ScLo p 7 c.1) b = true then tbl 7 c.1 else 0; rw [if_pos hble]
        have hScnt : ∀ t : Fin 8, (S.filter fun v => vType v = t).card ≤
            match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7 := fun t => by
          rw [← hcnt t]
          exact card_le_card (filter_subset_filter _ fun v hv => (mem_filter.mp (mem_filter.mp hv).1).1)
        rcases hcap_c with htot_le | hdual_ok
        · -- Even simpler: total weight ≤ 60 * b!
          have h1 : ∑ v ∈ S, X v c ≤ ∑ v ∈ S, wOf (vType v) := sum_le_sum hX_le_w
          have h2 : ∑ v ∈ S, wOf (vType v) ≤ ∑ t : Fin 8, (match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7) * wOf t := by
            have hpart : ∑ v ∈ S, wOf (vType v) = ∑ t : Fin 8, ∑ v ∈ S.filter (fun v => vType v = t), wOf (vType v) := by
              rw [← sum_biUnion]
              · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
                exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
              · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
            rw [hpart]; refine sum_le_sum fun t _ => ?_
            calc ∑ v ∈ S.filter (fun v => vType v = t), wOf (vType v)
                = (S.filter fun v => vType v = t).card * wOf t := by
                  rw [sum_congr rfl fun v hv => by rw [(mem_filter.mp hv).2], sum_const, smul_eq_mul]
              _ ≤ _ := Nat.mul_le_mul_right _ (hScnt t)
          have h3 : ∑ t : Fin 8, (match t.1 with | 0 => n0 | 1 => n1 | 2 => n2 | 3 => n3 | 4 => n4 | 5 => n5 | 6 => n6 | _ => n7) * wOf t ≤
              n0 * x0 + n1 * x1 + n2 * x2 + n3 * x3 + n4 * x4 + n5 * x5 + n6 * x6 + n7 * x7 := by
            rw [Fin.sum_univ_eight]
            change n0 * w0 + n1 * w1 + n2 * w2 + n3 * w3 + n4 * w4 + n5 * w5 + n6 * w6 + n7 * w7 ≤ _
            dsimp only [w0, w1, w2, w3, w4, w5, w6, w7]
            have hwle : ∀ (a c' : ℕ) (p' : Bool), a * (if p' = true then c' else 0) ≤ a * c' := fun a c' p' => by
              cases p' <;> simp
            have h0 := hwle n0 x0 (Nat.ble (k6ScLo p 0 c.1) b); have h1' := hwle n1 x1 (Nat.ble (k6ScLo p 1 c.1) b)
            have h2' := hwle n2 x2 (Nat.ble (k6ScLo p 2 c.1) b); have h3' := hwle n3 x3 (Nat.ble (k6ScLo p 3 c.1) b)
            have h4' := hwle n4 x4 (Nat.ble (k6ScLo p 4 c.1) b); have h5' := hwle n5 x5 (Nat.ble (k6ScLo p 5 c.1) b)
            have h6' := hwle n6 x6 (Nat.ble (k6ScLo p 6 c.1) b); have h7' := hwle n7 x7 (Nat.ble (k6ScLo p 7 c.1) b)
            omega
          exact (h1.trans h2).trans (h3.trans htot_le)
        · exact (sum_le_sum hX_le_w).trans
            (k6DualOkFast_sound (13 - k6ProfW p c.1) (k6OutCap p - k6K3 (k6ProfW p c.1)) b
              w0 w1 w2 w3 w4 w5 w6 w7 n0 n1 n2 n3 n4 n5 n6 n7 hdual_ok S vType hScard hSout hScnt)
      · -- b ≥ 13 - k6ProfW p c.1: trivial since |S| ≤ 13 - w_c ≤ b and X v c ≤ 60!
        calc ∑ v ∈ S, X v c ≤ ∑ _v ∈ S, 60 := sum_le_sum fun v _ => hX_le v c
          _ = 60 * S.card := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 60 * b := Nat.mul_le_mul_left 60 (hScard.trans (by omega))
  -- 5. Round via exists_static_staircase_of_int_frac and close!
  obtain ⟨Sch, hSch_card, hSch_disj, hSch_stair⟩ :=
    exists_static_staircase_of_int_frac need forb sc 60 (by decide) X hX_le hX_forb hX_dem hX_cap
  exact close_of_k6_static_schedule L hsize hlin hcov hb4 hMcore hInd3Free c3 hc3 hc3_le2
    s b₁ hb1L hb1c need hnd_sQ hnd_oth Sch hSch_card
    (fun v c hc hmem => disjoint_left.mp (hSch_disj v) hc (mem_filter.mpr ⟨mem_univ _, hmem⟩))
    hSch_stair

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

/-- Helper: enumerate a `Finset (Fin 13)` of size `r` sorted ascending by `key : Fin 13 → ℕ`. -/
lemma exists_sorted_enum (A : (Finset (Fin 13))) (r : ℕ) (hcard : A.card = r) (key : Fin 13 → ℕ) :
    ∃ f : Fin r → Fin 13,
      Function.Injective f ∧
      (∀ i : Fin r, f i ∈ A) ∧
      (∀ x ∈ A, ∃ i : Fin r, f i = x) ∧
      (∀ i j : Fin r, i ≤ j → key (f i) ≤ key (f j)) := by
  let e : A ≃ Fin r := A.equivFinOfCardEq hcard
  obtain ⟨τ, hτ⟩ := exists_monotone_perm r (fun i => key (e.symm i).1)
  refine ⟨fun i => (e.symm (τ i)).1, ?_, fun i => (e.symm (τ i)).2, ?_, hτ⟩
  · intro a b h; exact τ.injective (e.symm.injective (Subtype.ext h))
  · intro x hx; refine ⟨τ.symm (e ⟨x, hx⟩), ?_⟩
    simp

/-- Helper: when strengthened pair-counting holds with equality, every block `b ∈ L3` has `|b ∩ T| ≤ 1`,
and therefore for every color `c : Fin 6`, the number of incidences of `d4 = 0` vertices of `T` in color `c`
is at most `k6K3 (k6ProfW p c.1)`. -/
lemma incid_le_k3_of_pair_eq (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (p : ℕ) (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW p c.1)
    (T : (Finset (Fin 13)))
    (heq : let H := Finset.univ \ T
      let d3 (v : Fin 13) := (L3.filter fun b => v ∈ b).card
      let d4 (v : Fin 13) := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
      6 * L3.card + 12 = H.card * (H.card - 1) + 2 * ∑ v ∈ T, (2 * d3 v + d4 v))
    (S : (Finset (Fin 13))) (hST : S ⊆ T)
    (hSd4 : ∀ v ∈ S, ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0)
    (c : Fin 6) :
    (S.filter fun v => v ∈ colorSupp c3 c).card ≤ k6K3 (k6ProfW p c.1) := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hpc := strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 T
  dsimp only [L3] at hpc heq
  have hsum0 : ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) = 0 := by dsimp only [L3]; omega
  have hbT_le1 : ∀ b ∈ L3, (b ∩ T).card ≤ 1 := fun b hb => by
    have h0 : (b ∩ T).card * ((b ∩ T).card - 1) = 0 := by
      have := single_le_sum (f := fun b' => (b' ∩ T).card * ((b' ∩ T).card - 1))
        (fun _ _ => Nat.zero_le _) hb
      omega
    rcases Nat.mul_eq_zero.mp h0 with h | h <;> omega
  let Cc3 := (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).filter fun b => b ≠ b₁ ∧ b ≠ b₂
  have hCc3_card : Cc3.card = k6K3 (k6ProfW p c.1) := by
    have hwc := hw c; rw [colorSupp_card_eq_sum c3 hc3 c] at hwc
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c
    have hle2 : Cc.card ≤ 2 := hc3_le2 c
    have hpart : Cc.card = Cc3.card + (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card :=
      (card_filter_add_card_filter_not (s := Cc) (p := fun b => b ≠ b₁ ∧ b ≠ b₂)).symm
    have hsum_eq : ∑ b ∈ Cc, b.card = 3 * Cc3.card + 4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
      rw [← sum_filter_add_sum_filter_not Cc (fun b => b ≠ b₁ ∧ b ≠ b₂) Finset.card]
      have h3 : ∑ b ∈ Cc3, b.card = 3 * Cc3.card := by
        calc ∑ b ∈ Cc3, b.card = ∑ _b ∈ Cc3, 3 := sum_congr rfl fun b hb => by
              have hbL3 := (mem_filter.mp (mem_filter.mp hb).1).1; have hne := (mem_filter.mp hb).2
              have := (mem_filter.mp hbL3).2; have := hb3 b (mem_filter.mp hbL3).1 hne.1 hne.2; omega
          _ = 3 * Cc3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h4 : ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card =
          4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
        calc ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card
            = ∑ _b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), 4 := sum_congr rfl fun b hb => by
                have hnot := (mem_filter.mp hb).2; push Not at hnot
                by_cases e1 : b = b₁; exact e1 ▸ hb1c; exact (hnot e1) ▸ hb2c
          _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [h3, h4]
    have hwc_eq : ∑ b ∈ Cc, b.card = k6ProfW p c.1 := hwc
    rw [hsum_eq] at hwc_eq
    have hcases : k6ProfW p c.1 = 3 ∨ k6ProfW p c.1 = 4 ∨ k6ProfW p c.1 = 6 ∨
        k6ProfW p c.1 = 7 ∨ k6ProfW p c.1 = 8 ∨ k6ProfW p c.1 = 0 := by
      have ha : Cc3.card ≤ 2 := by omega
      have hb' : (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card ≤ 2 := by omega
      interval_cases h1 : Cc3.card <;> interval_cases h2 : (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card <;> omega
    rcases hcases with h | h | h | h | h | h
    · rw [h] at hwc_eq ⊢; change Cc3.card = 1; omega
    · rw [h] at hwc_eq ⊢; change Cc3.card = 0; omega
    · rw [h] at hwc_eq ⊢; change Cc3.card = 2; omega
    · rw [h] at hwc_eq ⊢; change Cc3.card = 1; omega
    · rw [h] at hwc_eq ⊢; change Cc3.card = 0; omega
    · rw [h] at hwc_eq ⊢; change Cc3.card = 0; omega
  rw [← hCc3_card]
  have hex_b : ∀ v ∈ S.filter (fun v => v ∈ colorSupp c3 c), ∃ b ∈ Cc3, v ∈ b := fun v hv => by
    have hvS := (mem_filter.mp hv).1; have hvC := (mem_filter.mp hv).2
    obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hvC
    have hd40 := hSd4 v hvS
    have hne1 : A.1 ≠ b₁ := fun h => by
      have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
        card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h ▸ hvA⟩⟩
      omega
    have hne2 : A.1 ≠ b₂ := fun h => by
      have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
        card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h ▸ hvA⟩⟩
      omega
    exact ⟨A.1, mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, A.2, hAc⟩, hne1, hne2⟩, hvA⟩
  refine card_le_card_of_injOn (fun v => if h : v ∈ S.filter (fun v => v ∈ colorSupp c3 c) then (hex_b v h).choose else ∅)
    (fun v hv => by
      have hv' : v ∈ S.filter (fun v => v ∈ colorSupp c3 c) := mem_coe.mp hv
      simp only [dif_pos hv']; exact mem_coe.mpr (hex_b v hv').choose_spec.1)
    (fun v1 h1 v2 h2 heq => by
      have h1' : v1 ∈ S.filter (fun v => v ∈ colorSupp c3 c) := mem_coe.mp h1
      have h2' : v2 ∈ S.filter (fun v => v ∈ colorSupp c3 c) := mem_coe.mp h2
      simp only [dif_pos h1', dif_pos h2'] at heq
      let b := (hex_b v1 h1').choose
      have hbL3 : b ∈ L3 := (mem_filter.mp (mem_filter.mp (hex_b v1 h1').choose_spec.1).1).1
      have hv1b : v1 ∈ b := (hex_b v1 h1').choose_spec.2
      have hv2b : v2 ∈ b := by dsimp only [b]; rw [heq]; exact (hex_b v2 h2').choose_spec.2
      have hle1 := hbT_le1 b hbL3
      by_contra hne
      have hsub : ({v1, v2} : (Finset (Fin 13))) ⊆ b ∩ T :=
        insert_subset (mem_inter.mpr ⟨hv1b, hST (mem_filter.mp h1').1⟩)
          (singleton_subset_iff.mpr (mem_inter.mpr ⟨hv2b, hST (mem_filter.mp h2').1⟩))
      have := card_le_card hsub; rw [card_pair hne] at this; omega)

/-- Helper: unique forbidden color for a vertex `v` with `d3 v = 1`. -/
lemma exists_uniq_forb_of_d3_eq_1 {L3 : Finset (Finset (Fin 13))}
    (c3 : ↑L3 → Fin 6) (v : Fin 13) (hd3 : (L3.filter fun b => v ∈ b).card = 1) :
    ∃ f : Fin 6, ∀ c : Fin 6, v ∈ colorSupp c3 c ↔ c = f := by
  obtain ⟨B, hB⟩ := card_eq_one.mp hd3
  have hBm : B ∈ L3.filter fun b => v ∈ b := hB ▸ mem_singleton_self B
  have hBL3 : B ∈ L3 := (mem_filter.mp hBm).1
  have hvB : v ∈ B := (mem_filter.mp hBm).2
  refine ⟨c3 ⟨B, hBL3⟩, fun c => ⟨fun hmem => ?_, fun h => h ▸ mem_colorSupp.mpr ⟨⟨B, hBL3⟩, rfl, hvB⟩⟩⟩
  obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp hmem
  have hmemA : A.1 ∈ L3.filter fun b => v ∈ b := mem_filter.mpr ⟨A.2, hvA⟩
  rw [hB, mem_singleton] at hmemA
  exact congrArg c3 (Subtype.ext hmemA)

/-- Helper: `memNatList [a] c = true ↔ c = a`. -/
lemma memNatList_single (a c : ℕ) : memNatList [a] c = true ↔ c = a := by
  simp only [memNatList, Bool.or_false]
  exact ⟨fun h => (Nat.eq_of_beq_eq_true h).symm, fun h => h ▸ Nat.beq_refl a⟩

lemma memNatList_pair (a b c : ℕ) : memNatList [a, b] c = true ↔ c = a ∨ c = b := by
  simp only [memNatList, Bool.or_false, Bool.or_eq_true]
  constructor
  · rintro (h | h); exact Or.inl (Nat.eq_of_beq_eq_true h).symm; exact Or.inr (Nat.eq_of_beq_eq_true h).symm
  · rintro (rfl | rfl); exact Or.inl (Nat.beq_refl _); exact Or.inr (Nat.beq_refl _)

set_option maxHeartbeats 600000 in
/-- Special Case 1: `p = 1`, `n0 = 1, n1 = 3` (`w = [7,7,6,6,6,6]`, `L3 = 12`). -/
lemma k6_close_spec1 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3 : L3.card = 12)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW 1 c.1)
    (s : Fin 13) (T : (Finset (Fin 13))) (need : Fin 13 → ℕ) (vType : Fin 13 → Fin 8)
    (hnd_sQ : ∀ v ∈ insert s b₁, (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 7)
    (hnd_oth : ∀ v : Fin 13, v ∉ insert s b₁ →
      7 < (L.filter fun e => e.card = 2 ∧ v ∈ e).card →
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card - need v ≤ 6)
    (hT_zero : ∀ v : Fin 13, v ∉ T → need v = 0)
    (hT_prop : ∀ v ∈ T,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = k6VTypeD2 (vType v).1 ∧
      ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = k6VTypeD3 (vType v).1 ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = k6VTypeD4 (vType v).1 ∧
      need v = k6VTypeNd (vType v).1)
    (hn0 : (T.filter fun v => vType v = 0).card = 1)
    (hn1 : (T.filter fun v => vType v = 1).card = 3)
    (hTcard : T.card = 4) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  let T0 := T.filter fun v => vType v = 0
  let T1 := T.filter fun v => vType v = 1
  have hT_eq : T = T0 ∪ T1 := by
    have hdj : Disjoint T0 T1 := disjoint_left.mpr fun v h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; exact absurd e2 (by decide)
    have hsub : T0 ∪ T1 ⊆ T := union_subset (filter_subset _ _) (filter_subset _ _)
    exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdj, hn0, hn1, hTcard])).symm
  obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp hn0
  have hv0m : v0 ∈ T.filter fun v => vType v = 0 := hv0_eq ▸ mem_singleton_self v0
  have hv0T : v0 ∈ T := (mem_filter.mp hv0m).1
  have hv0_t0 : vType v0 = 0 := (mem_filter.mp hv0m).2
  -- Pair counting equality: 6*12 + 12 = 84 = 9*8 + 2*(2*3 + 0)
  have hpc_eq : 6 * L3.card + 12 = (Finset.univ \ T).card * ((Finset.univ \ T).card - 1) +
      2 * ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) := by
    have hH : (Finset.univ \ T).card = 9 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hTcard]
    have hdj : Disjoint T0 T1 := disjoint_left.mpr fun v h1 h2 => by
      have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; exact absurd e2 (by decide)
    have hsum : ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 6 := by
      rw [hT_eq, sum_union hdj]
      have s0 : ∑ v ∈ T0, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 0 := by
        dsimp only [T0]; rw [hv0_eq, sum_singleton]; have hp := hT_prop v0 hv0T; rw [hv0_t0] at hp; rw [hp.2.1, hp.2.2.1]; rfl
      have s1 : ∑ v ∈ T1, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 6 := by
        calc _ = ∑ _v ∈ T1, 2 := sum_congr rfl fun v hv => by
              have hp := hT_prop v (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2] at hp
              rw [hp.2.1, hp.2.2.1]; rfl
          _ = 6 := by rw [sum_const, smul_eq_mul, hn1]
      omega
    rw [hH, hsum, hL3]
  -- Permute colors {2, 3, 4, 5} so u(2) ≤ u(3) ≤ u(4) ≤ u(5) while preserving weights [7,7,6,6,6,6]!
  let u0 (c : Fin 6) : ℕ := (T1.filter fun v => v ∈ colorSupp c3 c).card
  obtain ⟨τ4, hτ4⟩ := exists_monotone_perm 4 (fun i : Fin 4 => u0 ⟨i.1 + 2, by omega⟩)
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := fun c => if h : c.1 < 2 then c else ⟨(τ4.symm ⟨c.1 - 2, by omega⟩).1 + 2, by omega⟩
      invFun := fun c => if h : c.1 < 2 then c else ⟨(τ4 ⟨c.1 - 2, by omega⟩).1 + 2, by omega⟩
      left_inv := fun c => by
        by_cases h : c.1 < 2
        · simp [h]
        · simp only [dif_neg h]
          have h2 : ¬ ((τ4.symm ⟨c.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp only [dif_neg h2]; apply Fin.ext; simp; omega
      right_inv := fun c => by
        by_cases h : c.1 < 2
        · simp [h]
        · simp only [dif_neg h]
          have h2 : ¬ ((τ4 ⟨c.1 - 2, by omega⟩).1 + 2 < 2) := by omega
          simp only [dif_neg h2]; apply Fin.ext; simp; omega }
  let c3' : ↑L3 → Fin 6 := σ ∘ c3
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := fun A B hAB hint h =>
    hc3 A B hAB hint (σ.injective h)
  have hc3'_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).card ≤ 2 := fun c => by
    rw [colorClass_card_comp_perm]; exact hc3_le2 _
  have hw' : ∀ c : Fin 6, (colorSupp c3' c).card = k6ProfW 1 c.1 := fun c => by
    rw [colorSupp_comp_perm, hw]
    by_cases h : c.1 < 2
    · have : σ.symm c = c := by change (if h' : c.1 < 2 then c else _) = c; exact dif_pos h
      rw [this]
    · have hge2 : 2 ≤ (σ.symm c).1 := by
        change 2 ≤ (if h' : c.1 < 2 then c else ⟨(τ4 ⟨c.1 - 2, by omega⟩).1 + 2, by omega⟩).1
        rw [dif_neg h]; simp only [Fin.val_mk]; omega
      have hc2 : 2 ≤ c.1 := by omega
      have h1 : k6ProfW 1 (σ.symm c).1 = 6 := by
        have hlt := (σ.symm c).2; interval_cases h' : (σ.symm c).1 <;> first | omega | rfl
      have h2 : k6ProfW 1 c.1 = 6 := by
        have hlt := c.2; interval_cases h' : c.1 <;> first | omega | rfl
      rw [h1, h2]
  have hT1_fb : ∀ v ∈ T1, ∃ f : Fin 6, ∀ c : Fin 6, v ∈ colorSupp c3' c ↔ c = f := fun v hv => by
    have hp := hT_prop v (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2] at hp
    exact exists_uniq_forb_of_d3_eq_1 c3' v hp.2.1
  let fOf (v : Fin 13) : Fin 6 := if h : v ∈ T1 then (hT1_fb v h).choose else 0
  have hfOf_spec : ∀ v ∈ T1, ∀ c : Fin 6, v ∈ colorSupp c3' c ↔ c = fOf v := fun v hv => by
    dsimp only [fOf]; rw [dif_pos hv]; exact (hT1_fb v hv).choose_spec
  obtain ⟨vOf, hvOf_inj, hvOf_mem, hvOf_surj, hvOf_mono⟩ := exists_sorted_enum T1 3 hn1 (fun v => (fOf v).1)
  let v1 := vOf 0; let v2 := vOf 1; let v3 := vOf 2
  let f1 := fOf v1; let f2 := fOf v2; let f3 := fOf v3
  have hf12 : f1.1 ≤ f2.1 := hvOf_mono 0 1 (by decide)
  have hf23 : f2.1 ≤ f3.1 := hvOf_mono 1 2 (by decide)
  have hu_eq : ∀ c : Fin 6, ((if Nat.beq f1.1 c.1 then 1 else 0) + (if Nat.beq f2.1 c.1 then 1 else 0) +
      (if Nat.beq f3.1 c.1 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' c).card := fun c => by
    have hT1_img : T1 = {v1, v2, v3} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; obtain ⟨i, rfl⟩ := hvOf_surj x hx; fin_cases i <;> simp [v1, v2, v3]
      · rintro (rfl | rfl | rfl); exact hvOf_mem 0; exact hvOf_mem 1; exact hvOf_mem 2
    have h12 : v1 ≠ v2 := fun h => absurd (hvOf_inj h) (by decide)
    have h13 : v1 ≠ v3 := fun h => absurd (hvOf_inj h) (by decide)
    have h23 : v2 ≠ v3 := fun h => absurd (hvOf_inj h) (by decide)
    have hsum : (T1.filter fun v => v ∈ colorSupp c3' c).card =
        ∑ v ∈ T1, if v ∈ colorSupp c3' c then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, hT1_img, sum_insert (by simp [h12, h13]), sum_insert (by simp [h23]), sum_singleton]
    have e : ∀ (i : Fin 3), (if vOf i ∈ colorSupp c3' c then 1 else 0) = if Nat.beq (fOf (vOf i)).1 c.1 then 1 else 0 := fun i => by
      by_cases h : c = fOf (vOf i)
      · rw [if_pos ((hfOf_spec (vOf i) (hvOf_mem i) c).mpr h), h, if_pos (Nat.beq_refl _)]
      · have hne : (fOf (vOf i)).1 ≠ c.1 := fun h' => h (Fin.ext h'.symm)
        have hbf : Nat.beq (fOf (vOf i)).1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne
        rw [if_neg (fun hm => h ((hfOf_spec (vOf i) (hvOf_mem i) c).mp hm)), if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    dsimp only [v1, v2, v3, f1, f2, f3]; rw [e 0, e 1, e 2]; omega
  have hu_bd : ∀ c : Fin 6, (T1.filter fun v => v ∈ colorSupp c3' c).card ≤ k6K3 (k6ProfW 1 c.1) := fun c =>
    incid_le_k3_of_pair_eq L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 1 L3 rfl c3' hc3' hc3'_le2 hw' T hpc_eq T1 (filter_subset _ _)
      (fun v hv => by have hp := hT_prop v (mem_filter.mp hv).1; rw [(mem_filter.mp hv).2] at hp; exact hp.2.2.1) c
  have hu0_le1 : (T1.filter fun v => v ∈ colorSupp c3' 0).card ≤ 1 := hu_bd 0
  have hu1_le1 : (T1.filter fun v => v ∈ colorSupp c3' 1).card ≤ 1 := hu_bd 1
  have hu_mono : ∀ i j : Fin 4, i ≤ j →
      (T1.filter fun v => v ∈ colorSupp c3' ⟨i.1 + 2, by omega⟩).card ≤
      (T1.filter fun v => v ∈ colorSupp c3' ⟨j.1 + 2, by omega⟩).card := fun i j hij => by
    have h1 : ∀ k : Fin 4, (T1.filter fun v => v ∈ colorSupp c3' ⟨k.1 + 2, by omega⟩).card = u0 ⟨(τ4 k).1 + 2, by omega⟩ := fun k => by
      dsimp only [u0]; congr 1; ext v; simp only [mem_filter]
      rw [colorSupp_comp_perm]
      have : σ.symm ⟨k.1 + 2, by omega⟩ = ⟨(τ4 k).1 + 2, by omega⟩ := by
        apply Fin.ext
        have hlt : ¬ (k.1 + 2 < 2) := by omega
        change (if h' : k.1 + 2 < 2 then (⟨k.1 + 2, by omega⟩ : Fin 6) else ⟨(τ4 ⟨k.1 + 2 - 2, by omega⟩).1 + 2, by omega⟩).1 = _
        rw [dif_neg hlt]; simp
      rw [this]
    rw [h1 i, h1 j]; exact hτ4 i j hij
  -- Unpack k6Spec1Check_true at (f1, f2, f3)!
  have hchk := k6Spec1Check_true
  dsimp only [k6Spec1Check] at hchk
  have h1 := (all6_true_iff _).mp hchk f1.1 f1.2
  have h2 := (all6_true_iff _).mp h1 f2.1 f2.2
  have hbl12 : Nat.blt f2.1 f1.1 = false := by cases h : Nat.blt f2.1 f1.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl12])] at h2
  have h3 := (all6_true_iff _).mp h2 f3.1 f3.2
  have hbl23 : Nat.blt f3.1 f2.1 = false := by cases h : Nat.blt f3.1 f2.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl23])] at h3
  have hu0_eq : ((if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 0).card := hu_eq 0
  have hu1_eq : ((if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 1).card := hu_eq 1
  have hu2_eq : ((if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 2).card := hu_eq 2
  have hu3_eq : ((if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 3).card := hu_eq 3
  have hu4_eq : ((if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 4).card := hu_eq 4
  have hu5_eq : ((if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0)) = (T1.filter fun v => v ∈ colorSupp c3' 5).card := hu_eq 5
  have hm23 : (T1.filter fun v => v ∈ colorSupp c3' 2).card ≤ (T1.filter fun v => v ∈ colorSupp c3' 3).card := hu_mono 0 1 (by decide)
  have hm34 : (T1.filter fun v => v ∈ colorSupp c3' 3).card ≤ (T1.filter fun v => v ∈ colorSupp c3' 4).card := hu_mono 1 2 (by decide)
  have hm45 : (T1.filter fun v => v ∈ colorSupp c3' 4).card ≤ (T1.filter fun v => v ∈ colorSupp c3' 5).card := hu_mono 2 3 (by decide)
  have hcond1 : (Nat.blt 1 ((if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0)) ||
      Nat.blt 1 ((if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0))) = false := by
    have a0 : Nat.blt 1 ((if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0)) = false := by
      cases h : Nat.blt 1 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have a1 : Nat.blt 1 ((if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0)) = false := by
      cases h : Nat.blt 1 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    rw [a0, a1]; rfl
  have hcond2 : (!(Nat.ble ((if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0))
        ((if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0)) &&
      Nat.ble ((if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0))
        ((if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0)) &&
      Nat.ble ((if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0))
        ((if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0)))) = false := by
    have b1 : Nat.ble ((if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0))
        ((if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0)) = true :=
      (Iff.of_eq Nat.ble_eq).mpr (by omega)
    have b2 : Nat.ble ((if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0))
        ((if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0)) = true :=
      (Iff.of_eq Nat.ble_eq).mpr (by omega)
    have b3 : Nat.ble ((if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0))
        ((if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0)) = true :=
      (Iff.of_eq Nat.ble_eq).mpr (by omega)
    rw [b1, b2, b3]; rfl
  rw [if_neg (by rw [hcond1]; exact Bool.false_ne_true), if_neg (by rw [hcond2]; exact Bool.false_ne_true)] at h3
  let ms := k6Spec1Sch f1.1 f2.1 f3.1
  let vs : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) :=
    [(v0, (12, 0, 5, [], ms.getD 0 [])),
     (v1, (10, 1, 4, [f1.1], ms.getD 1 [])),
     (v2, (10, 1, 4, [f2.1], ms.getD 2 [])),
     (v3, (10, 1, 4, [f3.1], ms.getD 3 []))]
  have hv0_not1 : ∀ i : Fin 3, v0 ≠ vOf i := fun i h => by
    have h1 := (mem_filter.mp (hvOf_mem i)).2; rw [← h, hv0_t0] at h1; exact absurd h1 (by decide)
  have hv12 : v1 ≠ v2 := fun h => absurd (hvOf_inj h) (by decide)
  have hv13 : v1 ≠ v3 := fun h => absurd (hvOf_inj h) (by decide)
  have hv23 : v2 ≠ v3 := fun h => absurd (hvOf_inj h) (by decide)
  refine close_of_k6StaticSchOk L hsize hlin hcov hb4 hMcore hInd3Free L3 rfl c3' hc3' hc3'_le2
    (k6ProfW 1) hw' s b₁ hb1L hb1c need hnd_sQ hnd_oth vs ?_ ?_ ?_ h3
  · simp only [vs, List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true]
    exact ⟨⟨hv0_not1 0, hv0_not1 1, hv0_not1 2⟩, ⟨hv12, hv13⟩, hv23, not_false⟩
  · intro v hnv; refine hT_zero v fun hvT => hnv ?_
    rw [hT_eq, mem_union] at hvT
    rcases hvT with h0 | h1'
    · dsimp only [T0] at h0; rw [hv0_eq, mem_singleton] at h0; subst h0; simp [vs]
    · obtain ⟨i, rfl⟩ := hvOf_surj v h1'; fin_cases i <;> simp [vs, v1, v2, v3]
  · intro e he
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl
    · have hp := hT_prop v0 hv0T; rw [hv0_t0] at hp
      refine ⟨hp.1.symm, hp.2.1.symm, hp.2.2.2.symm, fun c => ?_⟩
      simp only [memNatList, Bool.false_eq_true, false_iff]
      intro hmem; obtain ⟨A, _, hvA⟩ := mem_colorSupp.mp hmem
      have : 1 ≤ (L3.filter fun b => v0 ∈ b).card := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩⟩
      have := hp.2.1; change (L3.filter fun b => v0 ∈ b).card = 0 at this; omega
    · have hp := hT_prop v1 (mem_filter.mp (hvOf_mem 0)).1; rw [(mem_filter.mp (hvOf_mem 0)).2] at hp
      exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.2.symm, fun c => by rw [memNatList_single, hfOf_spec v1 (hvOf_mem 0) c, Fin.ext_iff]⟩
    · have hp := hT_prop v2 (mem_filter.mp (hvOf_mem 1)).1; rw [(mem_filter.mp (hvOf_mem 1)).2] at hp
      exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.2.symm, fun c => by rw [memNatList_single, hfOf_spec v2 (hvOf_mem 1) c, Fin.ext_iff]⟩
    · have hp := hT_prop v3 (mem_filter.mp (hvOf_mem 2)).1; rw [(mem_filter.mp (hvOf_mem 2)).2] at hp
      exact ⟨hp.1.symm, hp.2.1.symm, hp.2.2.2.symm, fun c => by rw [memNatList_single, hfOf_spec v3 (hvOf_mem 2) c, Fin.ext_iff]⟩

end E19K6

namespace E19K6

open Finset E19Univ E19NoK7 E19K6Dec
open scoped Classical

set_option maxHeartbeats 600000 in
/-- Special Case 2: `p = 7`, `n1 = 4, n2 = 1` (`w = [7,7,6,6,3,3]`, `L3 = 10`). -/
lemma k6_close_spec2 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (_hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW 7 c.1)
    (T : (Finset (Fin 13))) (hTcard : T.card = 5)
    (hT_out_le7 : ∀ v : Fin 13, v ∉ T → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hT_prop : ∀ v ∈ T,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧
      (L3.filter fun b => v ∈ b).card = 1 ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  let u0 (c : Fin 6) : ℕ := (T.filter fun v => v ∈ colorSupp c3 c).card
  let sw23 : Bool := decide (u0 3 < u0 2)
  let sw45 : Bool := decide (u0 5 < u0 4)
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := fun c =>
        if c = 2 then (if sw23 then 3 else 2)
        else if c = 3 then (if sw23 then 2 else 3)
        else if c = 4 then (if sw45 then 5 else 4)
        else if c = 5 then (if sw45 then 4 else 5)
        else c
      invFun := fun c =>
        if c = 2 then (if sw23 then 3 else 2)
        else if c = 3 then (if sw23 then 2 else 3)
        else if c = 4 then (if sw45 then 5 else 4)
        else if c = 5 then (if sw45 then 4 else 5)
        else c
      left_inv := fun c => by cases sw23 <;> cases sw45 <;> fin_cases c <;> decide
      right_inv := fun c => by cases sw23 <;> cases sw45 <;> fin_cases c <;> decide }
  let c3' : ↑L3 → Fin 6 := σ ∘ c3
  have hc3' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3' A ≠ c3' B := fun A B hAB hint h =>
    hc3 A B hAB hint (σ.injective h)
  have hc3'_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).card ≤ 2 := fun c => by
    rw [colorClass_card_comp_perm]; exact hc3_le2 _
  have hw' : ∀ c : Fin 6, (colorSupp c3' c).card = k6ProfW 7 c.1 := fun c => by
    rw [colorSupp_comp_perm, hw]
    dsimp only [σ]; cases sw23 <;> cases sw45 <;> fin_cases c <;> rfl
  -- Bound u(0), u(1) ≤ 3 (only the 3-block in color c has d4=0 vertices) and u(4), u(5) ≤ 2 (via ind3free_block_deg_ge_any)!
  have hu_le3_of_w7 : ∀ c : Fin 6, k6ProfW 7 c.1 = 7 → (T.filter fun v => v ∈ colorSupp c3' c).card ≤ 3 := fun c h7 => by
    have hwc := hw' c; rw [h7, colorSupp_card_eq_sum c3' hc3' c] at hwc
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c
    let Cc3 := Cc.filter fun b => b ≠ b₁ ∧ b ≠ b₂
    have hle2 : Cc.card ≤ 2 := hc3'_le2 c
    have hpart : Cc.card = Cc3.card + (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card :=
      (card_filter_add_card_filter_not (s := Cc) (p := fun b => b ≠ b₁ ∧ b ≠ b₂)).symm
    have hsum_eq : ∑ b ∈ Cc, b.card = 3 * Cc3.card + 4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
      rw [← sum_filter_add_sum_filter_not Cc (fun b => b ≠ b₁ ∧ b ≠ b₂) Finset.card]
      have h3 : ∑ b ∈ Cc3, b.card = 3 * Cc3.card := by
        calc ∑ b ∈ Cc3, b.card = ∑ _b ∈ Cc3, 3 := sum_congr rfl fun b hb => by
              have hbL3 := (mem_filter.mp (mem_filter.mp hb).1).1; have hne := (mem_filter.mp hb).2
              have := (mem_filter.mp hbL3).2; have := hb3 b (mem_filter.mp hbL3).1 hne.1 hne.2; omega
          _ = 3 * Cc3.card := by rw [sum_const, smul_eq_mul, mul_comm]
      have h4 : ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card =
          4 * (Cc.filter fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)).card := by
        calc ∑ b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), b.card
            = ∑ _b ∈ Cc.filter (fun b => ¬ (b ≠ b₁ ∧ b ≠ b₂)), 4 := sum_congr rfl fun b hb => by
                have hnot := (mem_filter.mp hb).2; push Not at hnot
                by_cases e1 : b = b₁; exact e1 ▸ hb1c; exact (hnot e1) ▸ hb2c
          _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
      rw [h3, h4]
    have hwc_eq : ∑ b ∈ Cc, b.card = 7 := hwc
    have hCc3_1 : Cc3.card = 1 := by omega
    obtain ⟨B, hB⟩ := card_eq_one.mp hCc3_1
    have hBL3 : B ∈ L3 := (mem_filter.mp (mem_filter.mp (hB ▸ mem_singleton_self B)).1).1
    have hBne := (mem_filter.mp (hB ▸ mem_singleton_self B)).2
    have hB3 : B.card = 3 := by have := (mem_filter.mp hBL3).2; have := hb3 B (mem_filter.mp hBL3).1 hBne.1 hBne.2; omega
    have hsub : T.filter (fun v => v ∈ colorSupp c3' c) ⊆ B := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have hvC := (mem_filter.mp hv).2
      obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp hvC
      have hd40 := (hT_prop v hvT).2.2
      have hne1 : A.1 ≠ b₁ := fun h => by
        have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
          card_pos.mpr ⟨b₁, mem_filter.mpr ⟨mem_filter.mpr ⟨hb1L, hb1c⟩, h ▸ hvA⟩⟩
        omega
      have hne2 : A.1 ≠ b₂ := fun h => by
        have : 1 ≤ ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card :=
          card_pos.mpr ⟨b₂, mem_filter.mpr ⟨mem_filter.mpr ⟨hb2L, hb2c⟩, h ▸ hvA⟩⟩
        omega
      have hmem : A.1 ∈ Cc3 := mem_filter.mpr ⟨mem_filter.mpr ⟨A.2, A.2, hAc⟩, hne1, hne2⟩
      rw [hB, mem_singleton] at hmem; exact hmem ▸ hvA
    exact (card_le_card hsub).trans hB3.le
  have hu_le2_of_w3 : ∀ c : Fin 6, k6ProfW 7 c.1 = 3 → (T.filter fun v => v ∈ colorSupp c3' c).card ≤ 2 := fun c h3 => by
    have hwc := hw' c; rw [h3, colorSupp_card_eq_sum c3' hc3' c] at hwc
    let Cc := L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c
    have hwc_eq : ∑ b ∈ Cc, b.card = 3 := hwc
    have hCc_1 : Cc.card = 1 := by
      rcases Nat.eq_zero_or_pos Cc.card with h0 | hpos
      · rw [card_eq_zero.mp h0, sum_empty] at hwc_eq; omega
      · by_contra hne1
        have hge2 : 2 ≤ Cc.card := by omega
        have hge6 : 6 ≤ ∑ b ∈ Cc, b.card := by
          calc 6 = 3 * 2 := by decide
            _ ≤ 3 * Cc.card := Nat.mul_le_mul_left 3 hge2
            _ = ∑ _b ∈ Cc, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
            _ ≤ ∑ b ∈ Cc, b.card := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
        omega
    obtain ⟨B, hB⟩ := card_eq_one.mp hCc_1
    have hBCc : B ∈ Cc := hB ▸ mem_singleton_self B
    have hBL3 : B ∈ L3 := (mem_filter.mp hBCc).1
    have hBc : c3' ⟨B, hBL3⟩ = c := (mem_filter.mp hBCc).2.choose_spec
    have hBcard : B.card = 3 := by rw [hB, sum_singleton] at hwc_eq; exact hwc_eq
    have hdeg := ind3free_block_deg_ge_any L3 hInd3Free c3' hc3' B hBL3
    -- Colors 0, 1, 2, 3 all have weight ≥ 6 hence class size ≥ 2, and c ≠ 0 (since w 0 = 7 ≠ 3)!
    have hc_ne0 : (0 : Fin 6) ≠ c3' ⟨B, hBL3⟩ := fun h => by rw [hBc] at h; rw [← h] at h3; exact absurd h3 (by decide)
    have h0_ge2 : 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = 0).card := by
      have hw0 := hw' 0; rw [colorSupp_card_eq_sum c3' hc3' 0] at hw0
      by_contra hlt
      have hle4 : ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = 0), b.card ≤ 4 := by
        calc _ ≤ ∑ _b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = 0), 4 :=
              sum_le_sum fun b hb => hb4 b (mem_filter.mp (mem_filter.mp hb).1).1
          _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ 4 := by omega
      change ∑ _ ∈ _, _ = 7 at hw0; omega
    have hpos_c : 0 < (Finset.univ.filter fun c : Fin 6 => c ≠ c3' ⟨B, hBL3⟩ ∧
        2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3' ⟨b, hb⟩ = c).card).card :=
      card_pos.mpr ⟨(0 : Fin 6), mem_filter.mpr ⟨mem_univ _, hc_ne0, h0_ge2⟩⟩
    have hpos_sum : 1 ≤ ∑ v ∈ B, ((L3.filter fun b => v ∈ b).card - 1) := by omega
    have hsub : T.filter (fun v => v ∈ colorSupp c3' c) ⊆ B := fun v hv => by
      obtain ⟨A, hAc, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hv).2
      have hmem : A.1 ∈ Cc := mem_filter.mpr ⟨A.2, A.2, hAc⟩
      rw [hB, mem_singleton] at hmem; exact hmem ▸ hvA
    by_contra hgt
    have heqB : T.filter (fun v => v ∈ colorSupp c3' c) = B :=
      eq_of_subset_of_card_le hsub (by omega)
    have hsum0 : ∑ v ∈ B, ((L3.filter fun b => v ∈ b).card - 1) = 0 := by
      refine sum_eq_zero fun v hv => ?_
      rw [← heqB, mem_filter] at hv
      have h1 : (L3.filter fun b => v ∈ b).card = 1 := (hT_prop v hv.1).2.1
      omega
    omega
  have hu0_le3 : (T.filter fun v => v ∈ colorSupp c3' 0).card ≤ 3 := hu_le3_of_w7 0 rfl
  have hu1_le3 : (T.filter fun v => v ∈ colorSupp c3' 1).card ≤ 3 := hu_le3_of_w7 1 rfl
  have hu4_le2 : (T.filter fun v => v ∈ colorSupp c3' 4).card ≤ 2 := hu_le2_of_w3 4 rfl
  have hu5_le2 : (T.filter fun v => v ∈ colorSupp c3' 5).card ≤ 2 := hu_le2_of_w3 5 rfl
  have hu23 : (T.filter fun v => v ∈ colorSupp c3' 2).card ≤ (T.filter fun v => v ∈ colorSupp c3' 3).card := by
    have h2 : (T.filter fun v => v ∈ colorSupp c3' 2).card = u0 (σ.symm 2) := by
      dsimp only [u0]; congr 1; ext v; simp only [mem_filter]; rw [colorSupp_comp_perm]
    have h3 : (T.filter fun v => v ∈ colorSupp c3' 3).card = u0 (σ.symm 3) := by
      dsimp only [u0]; congr 1; ext v; simp only [mem_filter]; rw [colorSupp_comp_perm]
    rw [h2, h3]
    by_cases h : u0 3 < u0 2
    · have hsw : sw23 = true := decide_eq_true h
      have e2 : σ.symm 2 = 3 := by dsimp only [σ]; simp [hsw]
      have e3 : σ.symm 3 = 2 := by dsimp only [σ]; simp [hsw]
      rw [e2, e3]; omega
    · have hsw : sw23 = false := decide_eq_false h
      have e2 : σ.symm 2 = 2 := by dsimp only [σ]; simp [hsw]
      have e3 : σ.symm 3 = 3 := by dsimp only [σ]; simp [hsw]
      rw [e2, e3]; omega
  have hu45 : (T.filter fun v => v ∈ colorSupp c3' 4).card ≤ (T.filter fun v => v ∈ colorSupp c3' 5).card := by
    have h4 : (T.filter fun v => v ∈ colorSupp c3' 4).card = u0 (σ.symm 4) := by
      dsimp only [u0]; congr 1; ext v; simp only [mem_filter]; rw [colorSupp_comp_perm]
    have h5 : (T.filter fun v => v ∈ colorSupp c3' 5).card = u0 (σ.symm 5) := by
      dsimp only [u0]; congr 1; ext v; simp only [mem_filter]; rw [colorSupp_comp_perm]
    rw [h4, h5]
    by_cases h : u0 5 < u0 4
    · have hsw : sw45 = true := decide_eq_true h
      have e4 : σ.symm 4 = 5 := by dsimp only [σ]; simp [hsw]
      have e5 : σ.symm 5 = 4 := by dsimp only [σ]; simp [hsw]
      rw [e4, e5]; omega
    · have hsw : sw45 = false := decide_eq_false h
      have e4 : σ.symm 4 = 4 := by dsimp only [σ]; simp [hsw]
      have e5 : σ.symm 5 = 5 := by dsimp only [σ]; simp [hsw]
      rw [e4, e5]; omega
  -- Enumerate T sorted by unique forbidden color fOf
  have hT_fb : ∀ v ∈ T, ∃ f : Fin 6, ∀ c : Fin 6, v ∈ colorSupp c3' c ↔ c = f := fun v hv =>
    exists_uniq_forb_of_d3_eq_1 c3' v (hT_prop v hv).2.1
  let fOf (v : Fin 13) : Fin 6 := if h : v ∈ T then (hT_fb v h).choose else 0
  have hfOf_spec : ∀ v ∈ T, ∀ c : Fin 6, v ∈ colorSupp c3' c ↔ c = fOf v := fun v hv => by
    dsimp only [fOf]; rw [dif_pos hv]; exact (hT_fb v hv).choose_spec
  obtain ⟨vOf, hvOf_inj, hvOf_mem, hvOf_surj, hvOf_mono⟩ := exists_sorted_enum T 5 hTcard (fun v => (fOf v).1)
  let v0 := vOf 0; let v1 := vOf 1; let v2 := vOf 2; let v3 := vOf 3; let v4 := vOf 4
  let f0 := fOf v0; let f1 := fOf v1; let f2 := fOf v2; let f3 := fOf v3; let f4 := fOf v4
  have hf01 : f0.1 ≤ f1.1 := hvOf_mono 0 1 (by decide)
  have hf12 : f1.1 ≤ f2.1 := hvOf_mono 1 2 (by decide)
  have hf23 : f2.1 ≤ f3.1 := hvOf_mono 2 3 (by decide)
  have hf34 : f3.1 ≤ f4.1 := hvOf_mono 3 4 (by decide)
  have hu_eq : ∀ c : Fin 6, ((if Nat.beq f0.1 c.1 then 1 else 0) + (if Nat.beq f1.1 c.1 then 1 else 0) +
      (if Nat.beq f2.1 c.1 then 1 else 0) + (if Nat.beq f3.1 c.1 then 1 else 0) +
      (if Nat.beq f4.1 c.1 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' c).card := fun c => by
    have hT_img : T = {v0, v1, v2, v3, v4} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; obtain ⟨i, rfl⟩ := hvOf_surj x hx; fin_cases i <;> simp [v0, v1, v2, v3, v4]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact hvOf_mem 0
        · exact hvOf_mem 1
        · exact hvOf_mem 2
        · exact hvOf_mem 3
        · exact hvOf_mem 4
    have hne : ∀ i j : Fin 5, i ≠ j → vOf i ≠ vOf j := fun i j hij h => hij (hvOf_inj h)
    have hsum : (T.filter fun v => v ∈ colorSupp c3' c).card =
        ∑ v ∈ T, if v ∈ colorSupp c3' c then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, hT_img,
      sum_insert (by simp [v0, v1, v2, v3, v4, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide)]),
      sum_insert (by simp [v1, v2, v3, v4, hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide)]),
      sum_insert (by simp [v2, v3, v4, hne 2 3 (by decide), hne 2 4 (by decide)]),
      sum_insert (by simp [v3, v4, hne 3 4 (by decide)]), sum_singleton]
    have e : ∀ (i : Fin 5), (if vOf i ∈ colorSupp c3' c then 1 else 0) = if Nat.beq (fOf (vOf i)).1 c.1 then 1 else 0 := fun i => by
      by_cases h : c = fOf (vOf i)
      · rw [if_pos ((hfOf_spec (vOf i) (hvOf_mem i) c).mpr h), h, if_pos (Nat.beq_refl _)]
      · have hne' : (fOf (vOf i)).1 ≠ c.1 := fun h' => h (Fin.ext h'.symm)
        have hbf : Nat.beq (fOf (vOf i)).1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne'
        rw [if_neg (fun hm => h ((hfOf_spec (vOf i) (hvOf_mem i) c).mp hm)), if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    dsimp only [v0, v1, v2, v3, v4, f0, f1, f2, f3, f4]; rw [e 0, e 1, e 2, e 3, e 4]; omega
  -- Unpack k6Spec2Check_true
  have hchk := k6Spec2Check_true
  dsimp only [k6Spec2Check] at hchk
  have h0 := (all6_true_iff _).mp hchk f0.1 f0.2
  have h1 := (all6_true_iff _).mp h0 f1.1 f1.2
  have hbl01 : Nat.blt f1.1 f0.1 = false := by cases h : Nat.blt f1.1 f0.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl01])] at h1
  have h2 := (all6_true_iff _).mp h1 f2.1 f2.2
  have hbl12 : Nat.blt f2.1 f1.1 = false := by cases h : Nat.blt f2.1 f1.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl12])] at h2
  have h3 := (all6_true_iff _).mp h2 f3.1 f3.2
  have hbl23 : Nat.blt f3.1 f2.1 = false := by cases h : Nat.blt f3.1 f2.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl23])] at h3
  have h4 := (all6_true_iff _).mp h3 f4.1 f4.2
  have hbl34 : Nat.blt f4.1 f3.1 = false := by cases h : Nat.blt f4.1 f3.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl34])] at h4
  have hu0_eq : ((if Nat.beq f0.1 0 then 1 else 0) + (if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0) + (if Nat.beq f4.1 0 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 0).card := hu_eq 0
  have hu1_eq : ((if Nat.beq f0.1 1 then 1 else 0) + (if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0) + (if Nat.beq f4.1 1 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 1).card := hu_eq 1
  have hu2_eq : ((if Nat.beq f0.1 2 then 1 else 0) + (if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0) + (if Nat.beq f4.1 2 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 2).card := hu_eq 2
  have hu3_eq : ((if Nat.beq f0.1 3 then 1 else 0) + (if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0) + (if Nat.beq f4.1 3 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 3).card := hu_eq 3
  have hu4_eq : ((if Nat.beq f0.1 4 then 1 else 0) + (if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0) + (if Nat.beq f4.1 4 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 4).card := hu_eq 4
  have hu5_eq : ((if Nat.beq f0.1 5 then 1 else 0) + (if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0) + (if Nat.beq f4.1 5 then 1 else 0)) = (T.filter fun v => v ∈ colorSupp c3' 5).card := hu_eq 5
  have hcond1 : (Nat.blt 3 ((if Nat.beq f0.1 0 then 1 else 0) + (if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0) + (if Nat.beq f4.1 0 then 1 else 0)) ||
      Nat.blt 3 ((if Nat.beq f0.1 1 then 1 else 0) + (if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0) + (if Nat.beq f4.1 1 then 1 else 0)) ||
      Nat.blt 2 ((if Nat.beq f0.1 4 then 1 else 0) + (if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0) + (if Nat.beq f4.1 4 then 1 else 0)) ||
      Nat.blt 2 ((if Nat.beq f0.1 5 then 1 else 0) + (if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0) + (if Nat.beq f4.1 5 then 1 else 0))) = false := by
    have a0 : Nat.blt 3 ((if Nat.beq f0.1 0 then 1 else 0) + (if Nat.beq f1.1 0 then 1 else 0) + (if Nat.beq f2.1 0 then 1 else 0) + (if Nat.beq f3.1 0 then 1 else 0) + (if Nat.beq f4.1 0 then 1 else 0)) = false := by cases h : Nat.blt 3 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have a1 : Nat.blt 3 ((if Nat.beq f0.1 1 then 1 else 0) + (if Nat.beq f1.1 1 then 1 else 0) + (if Nat.beq f2.1 1 then 1 else 0) + (if Nat.beq f3.1 1 then 1 else 0) + (if Nat.beq f4.1 1 then 1 else 0)) = false := by cases h : Nat.blt 3 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have a4 : Nat.blt 2 ((if Nat.beq f0.1 4 then 1 else 0) + (if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0) + (if Nat.beq f4.1 4 then 1 else 0)) = false := by cases h : Nat.blt 2 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have a5 : Nat.blt 2 ((if Nat.beq f0.1 5 then 1 else 0) + (if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0) + (if Nat.beq f4.1 5 then 1 else 0)) = false := by cases h : Nat.blt 2 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    rw [a0, a1, a4, a5]; rfl
  have hcond2 : (!(Nat.ble ((if Nat.beq f0.1 2 then 1 else 0) + (if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0) + (if Nat.beq f4.1 2 then 1 else 0))
      ((if Nat.beq f0.1 3 then 1 else 0) + (if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0) + (if Nat.beq f4.1 3 then 1 else 0)) &&
      Nat.ble ((if Nat.beq f0.1 4 then 1 else 0) + (if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0) + (if Nat.beq f4.1 4 then 1 else 0))
      ((if Nat.beq f0.1 5 then 1 else 0) + (if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0) + (if Nat.beq f4.1 5 then 1 else 0)))) = false := by
    have b1 : Nat.ble _ _ = true := (Iff.of_eq Nat.ble_eq).mpr (by omega : ((if Nat.beq f0.1 2 then 1 else 0) + (if Nat.beq f1.1 2 then 1 else 0) + (if Nat.beq f2.1 2 then 1 else 0) + (if Nat.beq f3.1 2 then 1 else 0) + (if Nat.beq f4.1 2 then 1 else 0)) ≤ ((if Nat.beq f0.1 3 then 1 else 0) + (if Nat.beq f1.1 3 then 1 else 0) + (if Nat.beq f2.1 3 then 1 else 0) + (if Nat.beq f3.1 3 then 1 else 0) + (if Nat.beq f4.1 3 then 1 else 0)))
    have b2 : Nat.ble _ _ = true := (Iff.of_eq Nat.ble_eq).mpr (by omega : ((if Nat.beq f0.1 4 then 1 else 0) + (if Nat.beq f1.1 4 then 1 else 0) + (if Nat.beq f2.1 4 then 1 else 0) + (if Nat.beq f3.1 4 then 1 else 0) + (if Nat.beq f4.1 4 then 1 else 0)) ≤ ((if Nat.beq f0.1 5 then 1 else 0) + (if Nat.beq f1.1 5 then 1 else 0) + (if Nat.beq f2.1 5 then 1 else 0) + (if Nat.beq f3.1 5 then 1 else 0) + (if Nat.beq f4.1 5 then 1 else 0)))
    rw [b1, b2]; rfl
  rw [if_neg (by rw [hcond1]; exact Bool.false_ne_true), if_neg (by rw [hcond2]; exact Bool.false_ne_true)] at h4
  -- Apply optional swap τsw from k6Spec2Sch!
  let sw := (k6Spec2Sch f0.1 f1.1 f2.1 f3.1 f4.1).1
  let si := (k6Spec2Sch f0.1 f1.1 f2.1 f3.1 f4.1).2.1
  let ms := (k6Spec2Sch f0.1 f1.1 f2.1 f3.1 f4.1).2.2
  let τsw : Equiv.Perm (Fin 6) :=
    { toFun := fun c => if sw then (if c = 2 then 4 else if c = 3 then 5 else if c = 4 then 2 else if c = 5 then 3 else c) else c
      invFun := fun c => if sw then (if c = 2 then 4 else if c = 3 then 5 else if c = 4 then 2 else if c = 5 then 3 else c) else c
      left_inv := fun c => by cases sw <;> fin_cases c <;> decide
      right_inv := fun c => by cases sw <;> fin_cases c <;> decide }
  let c3'' : ↑L3 → Fin 6 := τsw ∘ c3'
  have hc3'' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3'' A ≠ c3'' B := fun A B hAB hint h =>
    hc3' A B hAB hint (τsw.injective h)
  have hc3''_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3'' ⟨b, hb⟩ = c).card ≤ 2 := fun c => by
    rw [colorClass_card_comp_perm]; exact hc3'_le2 _
  have hw'' : ∀ c : Fin 6, (colorSupp c3'' c).card = k6Spec2W sw c.1 := fun c => by
    rw [colorSupp_comp_perm, hw']
    dsimp only [τsw, k6Spec2W]; cases sw <;> fin_cases c <;> rfl
  have hτsw_val : ∀ c : Fin 6, (τsw c).1 = k6Spec2Map sw c.1 := fun c => by
    dsimp only [τsw, k6Spec2Map]; cases sw <;> fin_cases c <;> rfl
  let s' : Fin 13 := if h : si < 5 then vOf ⟨si, h⟩ else v0
  let need' (v : Fin 13) : ℕ :=
    if v ∈ T then (if h : si < 5 then (if v = vOf ⟨si, h⟩ then 3 else 4) else 4) else 0
  have hne : ∀ i j : Fin 5, i ≠ j → vOf i ≠ vOf j := fun i j hij h => hij (hvOf_inj h)
  have hneed_at : ∀ i : Fin 5, need' (vOf i) = if Nat.beq si i.1 then 3 else 4 := fun i => by
    dsimp only [need']; rw [if_pos (hvOf_mem i)]
    by_cases hlt : si < 5
    · rw [dif_pos hlt]
      by_cases heq : si = i.1
      · have hvi : vOf i = vOf ⟨si, hlt⟩ := congrArg vOf (Fin.ext heq.symm)
        rw [if_pos hvi, heq, if_pos (Nat.beq_refl _)]
      · have hvi : vOf i ≠ vOf ⟨si, hlt⟩ := fun h => heq (congrArg Fin.val (hvOf_inj h)).symm
        have hbf : Nat.beq si i.1 = false := by cases hb : Nat.beq si i.1; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) heq
        rw [if_neg hvi, hbf]; rfl
    · rw [dif_neg hlt]
      have hbf : Nat.beq si i.1 = false := by cases hb : Nat.beq si i.1; rfl; have := Nat.eq_of_beq_eq_true hb; omega
      rw [hbf]; rfl
  let vs : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) :=
    [(v0, (10, 1, if Nat.beq si 0 then 3 else 4, [k6Spec2Map sw f0.1], ms.getD 0 [])),
     (v1, (10, 1, if Nat.beq si 1 then 3 else 4, [k6Spec2Map sw f1.1], ms.getD 1 [])),
     (v2, (10, 1, if Nat.beq si 2 then 3 else 4, [k6Spec2Map sw f2.1], ms.getD 2 [])),
     (v3, (10, 1, if Nat.beq si 3 then 3 else 4, [k6Spec2Map sw f3.1], ms.getD 3 [])),
     (v4, (10, 1, if Nat.beq si 4 then 3 else 4, [k6Spec2Map sw f4.1], ms.getD 4 []))]
  refine close_of_k6StaticSchOk L hsize hlin hcov hb4 hMcore hInd3Free L3 rfl c3'' hc3'' hc3''_le2
    (k6Spec2W sw) hw'' s' b₁ hb1L hb1c need' ?_ ?_ vs ?_ ?_ ?_ h4
  · intro v _
    by_cases hvT : v ∈ T
    · have hd2 := (hT_prop v hvT).1; dsimp only [need']; rw [if_pos hvT]; split_ifs <;> omega
    · have hle7 := hT_out_le7 v hvT; dsimp only [need']; rw [if_neg hvT]; omega
  · intro v hnv hgt
    have hvT : v ∈ T := by by_contra hno; have := hT_out_le7 v hno; omega
    have hd2 := (hT_prop v hvT).1
    have hns' : v ≠ s' := fun h => hnv (h ▸ mem_insert_self _ _)
    dsimp only [need']; rw [if_pos hvT]
    by_cases hlt : si < 5
    · rw [dif_pos hlt]; dsimp only [s'] at hns'; rw [dif_pos hlt] at hns'; rw [if_neg hns']; omega
    · rw [dif_neg hlt]; omega
  · simp [vs, v0, v1, v2, v3, v4, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 2 3 (by decide), hne 2 4 (by decide), hne 3 4 (by decide)]
  · intro v hnv; dsimp only [need']; rw [if_neg]; intro hvT; apply hnv
    obtain ⟨i, rfl⟩ := hvOf_surj v hvT; fin_cases i <;> simp [vs, v0, v1, v2, v3, v4]
  · intro e he
    have hfb_i : ∀ (i : Fin 5) (c : Fin 6), memNatList [k6Spec2Map sw (fOf (vOf i)).1] c.1 = true ↔ vOf i ∈ colorSupp c3'' c := fun i c => by
      rw [memNatList_single, colorSupp_comp_perm, hfOf_spec (vOf i) (hvOf_mem i) (τsw.symm c), ← hτsw_val]
      constructor
      · intro h; have hc_eq : c = τsw (fOf (vOf i)) := Fin.ext h; rw [hc_eq]; simp
      · intro h; rw [← h, τsw.apply_symm_apply]
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hT_prop v0 (hvOf_mem 0)).1.symm, (hT_prop v0 (hvOf_mem 0)).2.1.symm, (hneed_at 0).symm, hfb_i 0⟩
    · exact ⟨(hT_prop v1 (hvOf_mem 1)).1.symm, (hT_prop v1 (hvOf_mem 1)).2.1.symm, (hneed_at 1).symm, hfb_i 1⟩
    · exact ⟨(hT_prop v2 (hvOf_mem 2)).1.symm, (hT_prop v2 (hvOf_mem 2)).2.1.symm, (hneed_at 2).symm, hfb_i 2⟩
    · exact ⟨(hT_prop v3 (hvOf_mem 3)).1.symm, (hT_prop v3 (hvOf_mem 3)).2.1.symm, (hneed_at 3).symm, hfb_i 3⟩
    · exact ⟨(hT_prop v4 (hvOf_mem 4)).1.symm, (hT_prop v4 (hvOf_mem 4)).2.1.symm, (hneed_at 4).symm, hfb_i 4⟩

set_option maxHeartbeats 600000 in
/-- Special Case 3: `p ∈ {12, 13, 14, 15}`, `n1 = 5, n2 = 1` (`L3 = 9`). -/
lemma k6_close_spec3 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (p : ℕ) (hp_lo : 12 ≤ p) (hp_hi : p < 16)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3 : L3.card = 9)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW p c.1)
    (T : (Finset (Fin 13))) (hTcard : T.card = 6)
    (hT_out_le7 : ∀ v : Fin 13, v ∉ T → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hT_prop : ∀ v ∈ T,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 ∧
      (L3.filter fun b => v ∈ b).card = 1 ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = 0) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  have hpc_eq : 6 * L3.card + 12 = (Finset.univ \ T).card * ((Finset.univ \ T).card - 1) +
      2 * ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) := by
    have hH : (Finset.univ \ T).card = 7 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hTcard]
    have hsum : ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 12 := by
      calc _ = ∑ _v ∈ T, 2 := sum_congr rfl fun v hv => by rw [(hT_prop v hv).2.1, (hT_prop v hv).2.2]
        _ = 12 := by rw [sum_const, smul_eq_mul, hTcard]
    rw [hH, hsum, hL3]
  have hT_fb : ∀ v ∈ T, ∃ f : Fin 6, ∀ c : Fin 6, v ∈ colorSupp c3 c ↔ c = f := fun v hv =>
    exists_uniq_forb_of_d3_eq_1 c3 v (hT_prop v hv).2.1
  let fOf (v : Fin 13) : Fin 6 := if h : v ∈ T then (hT_fb v h).choose else 0
  have hfOf_spec : ∀ v ∈ T, ∀ c : Fin 6, v ∈ colorSupp c3 c ↔ c = fOf v := fun v hv => by
    dsimp only [fOf]; rw [dif_pos hv]; exact (hT_fb v hv).choose_spec
  obtain ⟨vOf, hvOf_inj, hvOf_mem, hvOf_surj, hvOf_mono⟩ := exists_sorted_enum T 6 hTcard (fun v => (fOf v).1)
  let v0 := vOf 0; let v1 := vOf 1; let v2 := vOf 2; let v3 := vOf 3; let v4 := vOf 4; let v5 := vOf 5
  let f0 := fOf v0; let f1 := fOf v1; let f2 := fOf v2; let f3 := fOf v3; let f4 := fOf v4; let f5 := fOf v5
  have hf01 : f0.1 ≤ f1.1 := hvOf_mono 0 1 (by decide)
  have hf12 : f1.1 ≤ f2.1 := hvOf_mono 1 2 (by decide)
  have hf23 : f2.1 ≤ f3.1 := hvOf_mono 2 3 (by decide)
  have hf34 : f3.1 ≤ f4.1 := hvOf_mono 3 4 (by decide)
  have hf45 : f4.1 ≤ f5.1 := hvOf_mono 4 5 (by decide)
  have hne : ∀ i j : Fin 6, i ≠ j → vOf i ≠ vOf j := fun i j hij h => hij (hvOf_inj h)
  have hu_eq : ∀ c : Fin 6, ((if Nat.beq f0.1 c.1 then 1 else 0) + (if Nat.beq f1.1 c.1 then 1 else 0) +
      (if Nat.beq f2.1 c.1 then 1 else 0) + (if Nat.beq f3.1 c.1 then 1 else 0) +
      (if Nat.beq f4.1 c.1 then 1 else 0) + (if Nat.beq f5.1 c.1 then 1 else 0)) =
      (T.filter fun v => v ∈ colorSupp c3 c).card := fun c => by
    have hT_img : T = {v0, v1, v2, v3, v4, v5} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · intro hx; obtain ⟨i, rfl⟩ := hvOf_surj x hx; fin_cases i <;> simp [v0, v1, v2, v3, v4, v5]
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact hvOf_mem 0
        · exact hvOf_mem 1
        · exact hvOf_mem 2
        · exact hvOf_mem 3
        · exact hvOf_mem 4
        · exact hvOf_mem 5
    have hsum : (T.filter fun v => v ∈ colorSupp c3 c).card =
        ∑ v ∈ T, if v ∈ colorSupp c3 c then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, hT_img,
      sum_insert (by simp [v0, v1, v2, v3, v4, v5, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide)]),
      sum_insert (by simp [v1, v2, v3, v4, v5, hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide)]),
      sum_insert (by simp [v2, v3, v4, v5, hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide)]),
      sum_insert (by simp [v3, v4, v5, hne 3 4 (by decide), hne 3 5 (by decide)]),
      sum_insert (by simp [v4, v5, hne 4 5 (by decide)]), sum_singleton]
    have e : ∀ (i : Fin 6), (if vOf i ∈ colorSupp c3 c then 1 else 0) = if Nat.beq (fOf (vOf i)).1 c.1 then 1 else 0 := fun i => by
      by_cases h : c = fOf (vOf i)
      · rw [if_pos ((hfOf_spec (vOf i) (hvOf_mem i) c).mpr h), h, if_pos (Nat.beq_refl _)]
      · have hne' : (fOf (vOf i)).1 ≠ c.1 := fun h' => h (Fin.ext h'.symm)
        have hbf : Nat.beq (fOf (vOf i)).1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne'
        rw [if_neg (fun hm => h ((hfOf_spec (vOf i) (hvOf_mem i) c).mp hm)), if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    dsimp only [v0, v1, v2, v3, v4, v5, f0, f1, f2, f3, f4, f5]; rw [e 0, e 1, e 2, e 3, e 4, e 5]; omega
  have hchk : k6Spec3CheckProf p = true := by
    have : p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact k6Spec3Check_12
    · exact k6Spec3Check_13
    · exact k6Spec3Check_14
    · exact k6Spec3Check_15
  dsimp only [k6Spec3CheckProf] at hchk
  have h0 := (all6_true_iff _).mp hchk f0.1 f0.2
  have h1 := (all6_true_iff _).mp h0 f1.1 f1.2
  have hbl01 : Nat.blt f1.1 f0.1 = false := by cases h : Nat.blt f1.1 f0.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl01])] at h1
  have h2 := (all6_true_iff _).mp h1 f2.1 f2.2
  have hbl12 : Nat.blt f2.1 f1.1 = false := by cases h : Nat.blt f2.1 f1.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl12])] at h2
  have h3 := (all6_true_iff _).mp h2 f3.1 f3.2
  have hbl23 : Nat.blt f3.1 f2.1 = false := by cases h : Nat.blt f3.1 f2.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl23])] at h3
  have h4 := (all6_true_iff _).mp h3 f4.1 f4.2
  have hbl34 : Nat.blt f4.1 f3.1 = false := by cases h : Nat.blt f4.1 f3.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl34])] at h4
  have h5 := (all6_true_iff _).mp h4 f5.1 f5.2
  have hbl45 : Nat.blt f5.1 f4.1 = false := by cases h : Nat.blt f5.1 f4.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl45])] at h5
  have hall_bd : (all6 fun c => Nat.ble ((if Nat.beq f0.1 c then 1 else 0) + (if Nat.beq f1.1 c then 1 else 0) +
      (if Nat.beq f2.1 c then 1 else 0) + (if Nat.beq f3.1 c then 1 else 0) +
      (if Nat.beq f4.1 c then 1 else 0) + (if Nat.beq f5.1 c then 1 else 0)) (k6K3 (k6ProfW p c))) = true := by
    rw [all6_true_iff]; intro c hc
    have hbd := incid_le_k3_of_pair_eq L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 p L3 rfl c3 hc3 hc3_le2 hw T hpc_eq T
      (Subset.refl _) (fun v hv => (hT_prop v hv).2.2) ⟨c, hc⟩
    rw [← hu_eq ⟨c, hc⟩] at hbd
    exact (Iff.of_eq Nat.ble_eq).mpr hbd
  rw [if_neg (by rw [hall_bd]; decide)] at h5
  let ms := k6Spec3Sch p f0.1 f1.1 f2.1 f3.1 f4.1 f5.1
  let need' (v : Fin 13) : ℕ := if v = v0 then 3 else if v ∈ T then 4 else 0
  let vs : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) :=
    [(v0, (10, 1, 3, [f0.1], ms.getD 0 [])),
     (v1, (10, 1, 4, [f1.1], ms.getD 1 [])),
     (v2, (10, 1, 4, [f2.1], ms.getD 2 [])),
     (v3, (10, 1, 4, [f3.1], ms.getD 3 [])),
     (v4, (10, 1, 4, [f4.1], ms.getD 4 [])),
     (v5, (10, 1, 4, [f5.1], ms.getD 5 []))]
  refine close_of_k6StaticSchOk L hsize hlin hcov hb4 hMcore hInd3Free L3 rfl c3 hc3 hc3_le2
    (k6ProfW p) hw v0 b₁ hb1L hb1c need' ?_ ?_ vs ?_ ?_ ?_ h5
  · intro v _
    by_cases hvT : v ∈ T
    · have hd2 := (hT_prop v hvT).1; dsimp only [need']; split_ifs <;> omega
    · have hle7 := hT_out_le7 v hvT; dsimp only [need']; split_ifs with h0'
      · exact absurd (h0' ▸ hvOf_mem 0) hvT
      · omega
  · intro v hnv hgt
    have hvT : v ∈ T := by by_contra hno; have := hT_out_le7 v hno; omega
    have hd2 := (hT_prop v hvT).1
    have hnv0 : v ≠ v0 := fun h => hnv (h ▸ mem_insert_self _ _)
    dsimp only [need']; rw [if_neg hnv0, if_pos hvT]; omega
  · simp [vs, v0, v1, v2, v3, v4, v5,
      hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide), hne 0 4 (by decide), hne 0 5 (by decide),
      hne 1 2 (by decide), hne 1 3 (by decide), hne 1 4 (by decide), hne 1 5 (by decide),
      hne 2 3 (by decide), hne 2 4 (by decide), hne 2 5 (by decide),
      hne 3 4 (by decide), hne 3 5 (by decide), hne 4 5 (by decide)]
  · intro v hnv; dsimp only [need']
    have hnvT : v ∉ T := fun hvT => hnv (by obtain ⟨i, rfl⟩ := hvOf_surj v hvT; fin_cases i <;> simp [vs, v0, v1, v2, v3, v4, v5])
    rw [if_neg (fun h => hnvT (by rw [h]; exact hvOf_mem 0)), if_neg hnvT]
  · intro e he
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hT_prop v0 (hvOf_mem 0)).1.symm, (hT_prop v0 (hvOf_mem 0)).2.1.symm, by simp [need'],
        fun c => by rw [memNatList_single, hfOf_spec v0 (hvOf_mem 0) c, Fin.ext_iff]⟩
    · exact ⟨(hT_prop v1 (hvOf_mem 1)).1.symm, (hT_prop v1 (hvOf_mem 1)).2.1.symm,
        by dsimp only [need', v0, v1]; rw [if_neg (hne 0 1 (by decide)).symm, if_pos (hvOf_mem 1)],
        fun c => by rw [memNatList_single, hfOf_spec v1 (hvOf_mem 1) c, Fin.ext_iff]⟩
    · exact ⟨(hT_prop v2 (hvOf_mem 2)).1.symm, (hT_prop v2 (hvOf_mem 2)).2.1.symm,
        by dsimp only [need', v0, v2]; rw [if_neg (hne 0 2 (by decide)).symm, if_pos (hvOf_mem 2)],
        fun c => by rw [memNatList_single, hfOf_spec v2 (hvOf_mem 2) c, Fin.ext_iff]⟩
    · exact ⟨(hT_prop v3 (hvOf_mem 3)).1.symm, (hT_prop v3 (hvOf_mem 3)).2.1.symm,
        by dsimp only [need', v0, v3]; rw [if_neg (hne 0 3 (by decide)).symm, if_pos (hvOf_mem 3)],
        fun c => by rw [memNatList_single, hfOf_spec v3 (hvOf_mem 3) c, Fin.ext_iff]⟩
    · exact ⟨(hT_prop v4 (hvOf_mem 4)).1.symm, (hT_prop v4 (hvOf_mem 4)).2.1.symm,
        by dsimp only [need', v0, v4]; rw [if_neg (hne 0 4 (by decide)).symm, if_pos (hvOf_mem 4)],
        fun c => by rw [memNatList_single, hfOf_spec v4 (hvOf_mem 4) c, Fin.ext_iff]⟩
    · exact ⟨(hT_prop v5 (hvOf_mem 5)).1.symm, (hT_prop v5 (hvOf_mem 5)).2.1.symm,
        by dsimp only [need', v0, v5]; rw [if_neg (hne 0 5 (by decide)).symm, if_pos (hvOf_mem 5)],
        fun c => by rw [memNatList_single, hfOf_spec v5 (hvOf_mem 5) c, Fin.ext_iff]⟩

set_option maxHeartbeats 600000 in
/-- Special Case 4: `p = 12`, `(0, 3, 1, 1, 0, 1, 1, 0)` (`w = [7,7,6,3,3,3]`, `L3 = 9`). -/
lemma k6_close_spec4 (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (L3 : Finset (Finset (Fin 13))) (hL3_def : L3 = L.filter fun b => 3 ≤ b.card)
    (hL3 : L3.card = 9)
    (c3 : ↑L3 → Fin 6)
    (hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B)
    (hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2)
    (hw : ∀ c : Fin 6, (colorSupp c3 c).card = k6ProfW 12 c.1)
    (hb1L3 : b₁ ∈ L3) (hb2L3 : b₂ ∈ L3)
    (hcb1 : (c3 ⟨b₁, hb1L3⟩).1 = 0)
    (hcb2 : (c3 ⟨b₂, hb2L3⟩).1 = 1)
    (T : (Finset (Fin 13))) (vType : Fin 13 → Fin 8)
    (hT_out_le7 : ∀ v : Fin 13, v ∉ T → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7)
    (hT_prop : ∀ v ∈ T,
      (L.filter fun e => e.card = 2 ∧ v ∈ e).card = k6VTypeD2 (vType v).1 ∧
      (L3.filter fun b => v ∈ b).card = k6VTypeD3 (vType v).1 ∧
      ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card = k6VTypeD4 (vType v).1 ∧
      ((vType v).1 = 5 → v ∈ b₁) ∧
      (((vType v).1 = 3 ∨ (vType v).1 = 4) → v ∈ b₂))
    (hn1 : (T.filter fun v => vType v = 1).card = 3)
    (hn2 : (T.filter fun v => vType v = 2).card = 1)
    (hn3 : (T.filter fun v => vType v = 3).card = 1)
    (hn5 : (T.filter fun v => vType v = 5).card = 1)
    (hn6 : (T.filter fun v => vType v = 6).card = 1)
    (hTcard : T.card = 7) :
    False := by
  subst hL3_def
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  let T12 := T.filter fun v => vType v = 1 ∨ vType v = 2
  let T3 := T.filter fun v => vType v = 3
  let T5 := T.filter fun v => vType v = 5
  let T6 := T.filter fun v => vType v = 6
  have hT12_card : T12.card = 4 := by
    have heq : T12 = (T.filter fun v => vType v = 1) ∪ (T.filter fun v => vType v = 2) := by
      ext v; simp only [T12, mem_filter, mem_union]; tauto
    have hdj : Disjoint (T.filter fun v => vType v = 1) (T.filter fun v => vType v = 2) :=
      disjoint_left.mpr fun v h1 h2 => by have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; exact absurd e2 (by decide)
    rw [heq, card_union_of_disjoint hdj, hn1, hn2]
  obtain ⟨v3, hv3_eq⟩ := card_eq_one.mp hn3
  obtain ⟨v5, hv5_eq⟩ := card_eq_one.mp hn5
  obtain ⟨v6, hv6_eq⟩ := card_eq_one.mp hn6
  have hv3m : v3 ∈ T.filter fun v => vType v = 3 := hv3_eq ▸ mem_singleton_self v3
  have hv5m : v5 ∈ T.filter fun v => vType v = 5 := hv5_eq ▸ mem_singleton_self v5
  have hv6m : v6 ∈ T.filter fun v => vType v = 6 := hv6_eq ▸ mem_singleton_self v6
  have hv3T : v3 ∈ T := (mem_filter.mp hv3m).1
  have hv3_t : vType v3 = 3 := (mem_filter.mp hv3m).2
  have hv5T : v5 ∈ T := (mem_filter.mp hv5m).1
  have hv5_t : vType v5 = 5 := (mem_filter.mp hv5m).2
  have hv6T : v6 ∈ T := (mem_filter.mp hv6m).1
  have hv6_t : vType v6 = 6 := (mem_filter.mp hv6m).2
  have hT_eq : T = T12 ∪ ({v3, v5, v6} : (Finset (Fin 13))) := by
    have h35 : v3 ≠ v5 := fun h => by rw [h, hv5_t] at hv3_t; exact absurd hv3_t (by decide)
    have h36 : v3 ≠ v6 := fun h => by rw [h, hv6_t] at hv3_t; exact absurd hv3_t (by decide)
    have h56 : v5 ≠ v6 := fun h => by rw [h, hv6_t] at hv5_t; exact absurd hv5_t (by decide)
    have hdj : Disjoint T12 {v3, v5, v6} := disjoint_left.mpr fun v h1 h2 => by
      have ht := (mem_filter.mp h1).2
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · rcases ht with ht | ht <;> rw [hv3_t] at ht <;> exact absurd ht (by decide)
      · rcases ht with ht | ht <;> rw [hv5_t] at ht <;> exact absurd ht (by decide)
      · rcases ht with ht | ht <;> rw [hv6_t] at ht <;> exact absurd ht (by decide)
    have hsub : T12 ∪ {v3, v5, v6} ⊆ T := union_subset (filter_subset _ _) (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> assumption)
    have hc3 : ({v3, v5, v6} : (Finset (Fin 13))).card = 3 := by
      rw [card_insert_of_notMem (by simp [h35, h36]), card_pair h56]
    exact (eq_of_subset_of_card_le hsub (by rw [card_union_of_disjoint hdj, hT12_card, hc3, hTcard])).symm
  -- Pair counting equality: 6*9 + 12 = 66 = 6*5 + 2*(4*2 + 3 + 3 + 4)
  have hpc_eq : 6 * L3.card + 12 = (Finset.univ \ T).card * ((Finset.univ \ T).card - 1) +
      2 * ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) := by
    have hH : (Finset.univ \ T).card = 6 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hTcard]
    have h35 : v3 ≠ v5 := fun h => by rw [h, hv5_t] at hv3_t; exact absurd hv3_t (by decide)
    have h36 : v3 ≠ v6 := fun h => by rw [h, hv6_t] at hv3_t; exact absurd hv3_t (by decide)
    have h56 : v5 ≠ v6 := fun h => by rw [h, hv6_t] at hv5_t; exact absurd hv5_t (by decide)
    have hdj : Disjoint T12 {v3, v5, v6} := disjoint_left.mpr fun v h1 h2 => by
      have ht := (mem_filter.mp h1).2
      simp only [mem_insert, mem_singleton] at h2
      rcases h2 with rfl | rfl | rfl
      · rcases ht with ht | ht <;> rw [hv3_t] at ht <;> exact absurd ht (by decide)
      · rcases ht with ht | ht <;> rw [hv5_t] at ht <;> exact absurd ht (by decide)
      · rcases ht with ht | ht <;> rw [hv6_t] at ht <;> exact absurd ht (by decide)
    have hsum : ∑ v ∈ T, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 18 := by
      rw [hT_eq, sum_union hdj]
      have s12 : ∑ v ∈ T12, (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 8 := by
        calc _ = ∑ _v ∈ T12, 2 := sum_congr rfl fun v hv => by
              have hp := hT_prop v (mem_filter.mp hv).1
              rcases (mem_filter.mp hv).2 with h | h <;> (rw [h] at hp; rw [hp.2.1, hp.2.2.1]; rfl)
          _ = 8 := by rw [sum_const, smul_eq_mul, hT12_card]
      have s356 : ∑ v ∈ ({v3, v5, v6} : (Finset (Fin 13))), (2 * (L3.filter fun b => v ∈ b).card + ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card) = 10 := by
        rw [sum_insert (by simp [h35, h36]), sum_insert (by simp [h56]), sum_singleton]
        have p3 := hT_prop v3 hv3T; rw [hv3_t] at p3
        have p5 := hT_prop v5 hv5T; rw [hv5_t] at p5
        have p6 := hT_prop v6 hv6T; rw [hv6_t] at p6
        rw [p3.2.1, p3.2.2.1, p5.2.1, p5.2.2.1, p6.2.1, p6.2.2.1]; rfl
      omega
    rw [hH, hsum, hL3]
  -- Forbidden colors of T12 and v6
  have hT12_fb : ∀ v ∈ T12, ∃ f : Fin 6, ∀ c : Fin 6, v ∈ colorSupp c3 c ↔ c = f := fun v hv => by
    have hp := hT_prop v (mem_filter.mp hv).1
    have hd3 : (L3.filter fun b => v ∈ b).card = 1 := by rcases (mem_filter.mp hv).2 with h | h <;> (rw [h] at hp; exact hp.2.1)
    exact exists_uniq_forb_of_d3_eq_1 c3 v hd3
  let fOf (v : Fin 13) : Fin 6 := if h : v ∈ T12 then (hT12_fb v h).choose else 0
  have hfOf_spec : ∀ v ∈ T12, ∀ c : Fin 6, v ∈ colorSupp c3 c ↔ c = fOf v := fun v hv => by
    dsimp only [fOf]; rw [dif_pos hv]; exact (hT12_fb v hv).choose_spec
  obtain ⟨uOf, huOf_inj, huOf_mem, huOf_surj, huOf_mono⟩ := exists_sorted_enum T12 4 hT12_card (fun v => (fOf v).1)
  let u0 := uOf 0; let u1 := uOf 1; let u2 := uOf 2; let u3 := uOf 3
  let f0 := fOf u0; let f1 := fOf u1; let f2 := fOf u2; let f3 := fOf u3
  have hf01 : f0.1 ≤ f1.1 := huOf_mono 0 1 (by decide)
  have hf12 : f1.1 ≤ f2.1 := huOf_mono 1 2 (by decide)
  have hf23 : f2.1 ≤ f3.1 := huOf_mono 2 3 (by decide)
  -- Two forbidden colors of v6
  have hv6_forb_card : (Finset.univ.filter fun c : Fin 6 => v6 ∈ colorSupp c3 c).card = 2 := by
    have p6 := hT_prop v6 hv6T; rw [hv6_t] at p6
    have hd3_2 : (L3.filter fun b => v6 ∈ b).card = 2 := p6.2.1
    rw [← hd3_2]; symm
    refine card_bij (fun b hb => c3 ⟨b, (mem_filter.mp hb).1⟩)
      (fun b hb => mem_filter.mpr ⟨mem_univ _, mem_colorSupp.mpr ⟨⟨b, (mem_filter.mp hb).1⟩, rfl, (mem_filter.mp hb).2⟩⟩)
      (fun b1 h1 b2 h2 heq => by
        by_contra hne
        exact hc3 ⟨b1, (mem_filter.mp h1).1⟩ ⟨b2, (mem_filter.mp h2).1⟩ (fun h => hne (Subtype.mk.inj h))
          ⟨v6, mem_inter.mpr ⟨(mem_filter.mp h1).2, (mem_filter.mp h2).2⟩⟩ heq)
      (fun c hc => by obtain ⟨A, rfl, hvA⟩ := mem_colorSupp.mp (mem_filter.mp hc).2; exact ⟨A.1, mem_filter.mpr ⟨A.2, hvA⟩, rfl⟩)
  obtain ⟨a0, b0, hab0, hF6_0⟩ := card_eq_two.mp hv6_forb_card
  let a : Fin 6 := if a0.1 < b0.1 then a0 else b0
  let b : Fin 6 := if a0.1 < b0.1 then b0 else a0
  have hab_lt : a.1 < b.1 := by
    have hne : a0.1 ≠ b0.1 := fun h => hab0 (Fin.ext h)
    dsimp only [a, b]; split_ifs <;> omega
  have hF6_eq : (Finset.univ.filter fun c : Fin 6 => v6 ∈ colorSupp c3 c) = {a, b} := by
    dsimp only [a, b]; split_ifs
    · exact hF6_0
    · rw [pair_comm]; exact hF6_0
  have hv6_fb : ∀ c : Fin 6, v6 ∈ colorSupp c3 c ↔ c = a ∨ c = b := fun c => by
    have h : c ∈ Finset.univ.filter (fun c : Fin 6 => v6 ∈ colorSupp c3 c) ↔ c = a ∨ c = b := by
      rw [hF6_eq, mem_insert, mem_singleton]
    simpa using h
  -- Bound u(c) ≤ k6K3 (k6ProfW 12 c) via incid_le_k3_of_pair_eq on S := insert v6 T12!
  have hneU : ∀ i j : Fin 4, i ≠ j → uOf i ≠ uOf j := fun i j hij h => hij (huOf_inj h)
  have hv6_not12 : v6 ∉ T12 := fun h => by rcases (mem_filter.mp h).2 with ht | ht <;> (rw [hv6_t] at ht; exact absurd ht (by decide))
  have hu_eq : ∀ c : Fin 6, ((if Nat.beq f0.1 c.1 then 1 else 0) + (if Nat.beq f1.1 c.1 then 1 else 0) +
      (if Nat.beq f2.1 c.1 then 1 else 0) + (if Nat.beq f3.1 c.1 then 1 else 0) +
      (if Nat.beq a.1 c.1 then 1 else 0) + (if Nat.beq b.1 c.1 then 1 else 0)) =
      ((insert v6 T12).filter fun v => v ∈ colorSupp c3 c).card := fun c => by
    have hS_img : insert v6 T12 = {v6, u0, u1, u2, u3} := by
      ext x; simp only [mem_insert, mem_singleton]
      constructor
      · rintro (rfl | hx); exact Or.inl rfl
        obtain ⟨i, rfl⟩ := huOf_surj x hx; fin_cases i <;> simp [u0, u1, u2, u3]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (huOf_mem 0)
        · exact Or.inr (huOf_mem 1)
        · exact Or.inr (huOf_mem 2)
        · exact Or.inr (huOf_mem 3)
    have hv6_ne : ∀ i : Fin 4, v6 ≠ uOf i := fun i h => hv6_not12 (h ▸ huOf_mem i)
    have hsum : ((insert v6 T12).filter fun v => v ∈ colorSupp c3 c).card =
        ∑ v ∈ insert v6 T12, if v ∈ colorSupp c3 c then 1 else 0 := by
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    rw [hsum, hS_img,
      sum_insert (by simp [u0, u1, u2, u3, hv6_ne 0, hv6_ne 1, hv6_ne 2, hv6_ne 3]),
      sum_insert (by simp [u0, u1, u2, u3, hneU 0 1 (by decide), hneU 0 2 (by decide), hneU 0 3 (by decide)]),
      sum_insert (by simp [u1, u2, u3, hneU 1 2 (by decide), hneU 1 3 (by decide)]),
      sum_insert (by simp [u2, u3, hneU 2 3 (by decide)]), sum_singleton]
    have e : ∀ (i : Fin 4), (if uOf i ∈ colorSupp c3 c then 1 else 0) = if Nat.beq (fOf (uOf i)).1 c.1 then 1 else 0 := fun i => by
      by_cases h : c = fOf (uOf i)
      · rw [if_pos ((hfOf_spec (uOf i) (huOf_mem i) c).mpr h), h, if_pos (Nat.beq_refl _)]
      · have hne' : (fOf (uOf i)).1 ≠ c.1 := fun h' => h (Fin.ext h'.symm)
        have hbf : Nat.beq (fOf (uOf i)).1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Nat.eq_of_beq_eq_true hb) hne'
        rw [if_neg (fun hm => h ((hfOf_spec (uOf i) (huOf_mem i) c).mp hm)), if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    have e6 : (if v6 ∈ colorSupp c3 c then 1 else 0) = (if Nat.beq a.1 c.1 then 1 else 0) + (if Nat.beq b.1 c.1 then 1 else 0) := by
      by_cases ha : c = a
      · rw [if_pos ((hv6_fb c).mpr (Or.inl ha)), ha, if_pos (Nat.beq_refl _)]
        have hbf : Nat.beq b.1 a.1 = false := by cases hb : Nat.beq _ _; rfl; have := Nat.eq_of_beq_eq_true hb; omega
        rw [if_neg (by rw [hbf]; exact Bool.false_ne_true)]
      · by_cases hb' : c = b
        · rw [if_pos ((hv6_fb c).mpr (Or.inr hb')), hb', if_pos (Nat.beq_refl _)]
          have haf : Nat.beq a.1 b.1 = false := by cases hb : Nat.beq _ _; rfl; have := Nat.eq_of_beq_eq_true hb; omega
          rw [if_neg (by rw [haf]; exact Bool.false_ne_true)]
        · have haf : Nat.beq a.1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb).symm) ha
          have hbf : Nat.beq b.1 c.1 = false := by cases hb : Nat.beq _ _; rfl; exact absurd (Fin.ext (Nat.eq_of_beq_eq_true hb).symm) hb'
          rw [if_neg (fun hm => by rcases (hv6_fb c).mp hm with h1 | h2; exact ha h1; exact hb' h2),
              if_neg (by rw [haf]; exact Bool.false_ne_true), if_neg (by rw [hbf]; exact Bool.false_ne_true)]
    dsimp only [u0, u1, u2, u3, f0, f1, f2, f3]; rw [e6, e 0, e 1, e 2, e 3]; omega
  -- Unpack k6Spec4Check_true!
  have hchk := k6Spec4Check_true
  dsimp only [k6Spec4Check] at hchk
  have h0 := (all6_true_iff _).mp hchk f0.1 f0.2
  have h1 := (all6_true_iff _).mp h0 f1.1 f1.2
  have hbl01 : Nat.blt f1.1 f0.1 = false := by cases h : Nat.blt f1.1 f0.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl01])] at h1
  have h2 := (all6_true_iff _).mp h1 f2.1 f2.2
  have hbl12 : Nat.blt f2.1 f1.1 = false := by cases h : Nat.blt f2.1 f1.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl12])] at h2
  have h3 := (all6_true_iff _).mp h2 f3.1 f3.2
  have hbl23 : Nat.blt f3.1 f2.1 = false := by cases h : Nat.blt f3.1 f2.1; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
  rw [if_neg (by simp [hbl23])] at h3
  have ha := (all6_true_iff _).mp h3 a.1 a.2
  have hb := (all6_true_iff _).mp ha b.1 b.2
  have hble_ba : Nat.ble b.1 a.1 = false := by cases h : Nat.ble b.1 a.1; rfl; have := Nat.le_of_ble_eq_true h; omega
  rw [if_neg (by simp [hble_ba])] at hb
  have hall_bd : (all6 fun c => Nat.ble ((if Nat.beq f0.1 c then 1 else 0) + (if Nat.beq f1.1 c then 1 else 0) +
      (if Nat.beq f2.1 c then 1 else 0) + (if Nat.beq f3.1 c then 1 else 0) +
      (if Nat.beq a.1 c then 1 else 0) + (if Nat.beq b.1 c then 1 else 0)) (k6K3 (k6ProfW 12 c))) = true := by
    rw [all6_true_iff]; intro c hc
    have hbd := incid_le_k3_of_pair_eq L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 12 L3 rfl c3 hc3 hc3_le2 hw T hpc_eq
      (insert v6 T12) (insert_subset hv6T (filter_subset _ _))
      (fun v hv => by
        rcases mem_insert.mp hv with rfl | hv12
        · have p6 := hT_prop v hv6T; rw [hv6_t] at p6; exact p6.2.2.1
        · have hp := hT_prop v (mem_filter.mp hv12).1
          rcases (mem_filter.mp hv12).2 with h | h <;> (rw [h] at hp; exact hp.2.2.1)) ⟨c, hc⟩
    rw [← hu_eq ⟨c, hc⟩] at hbd
    exact (Iff.of_eq Nat.ble_eq).mpr hbd
  rw [if_neg (by rw [hall_bd]; decide)] at hb
  -- Check forbidden colors of v3 (= {1}) and v5 (= {0})!
  have hv3_fb : ∀ c : Fin 6, v3 ∈ colorSupp c3 c ↔ c.1 = 1 := fun c => by
    have p3 := hT_prop v3 hv3T; rw [hv3_t] at p3
    have hv3b2 : v3 ∈ b₂ := p3.2.2.2.2 (Or.inl rfl)
    obtain ⟨f, hf⟩ := exists_uniq_forb_of_d3_eq_1 c3 v3 p3.2.1
    have hcb2_in : v3 ∈ colorSupp c3 (c3 ⟨b₂, hb2L3⟩) := mem_colorSupp.mpr ⟨_, rfl, hv3b2⟩
    have hf_eq : c3 ⟨b₂, hb2L3⟩ = f := (hf _).mp hcb2_in
    rw [hf c, ← hf_eq, Fin.ext_iff, hcb2]
  have hv5_fb : ∀ c : Fin 6, v5 ∈ colorSupp c3 c ↔ c.1 = 0 := fun c => by
    have p5 := hT_prop v5 hv5T; rw [hv5_t] at p5
    have hv5b1 : v5 ∈ b₁ := p5.2.2.2.1 rfl
    obtain ⟨f, hf⟩ := exists_uniq_forb_of_d3_eq_1 c3 v5 p5.2.1
    have hcb1_in : v5 ∈ colorSupp c3 (c3 ⟨b₁, hb1L3⟩) := mem_colorSupp.mpr ⟨_, rfl, hv5b1⟩
    have hf_eq : c3 ⟨b₁, hb1L3⟩ = f := (hf _).mp hcb1_in
    rw [hf c, ← hf_eq, Fin.ext_iff, hcb1]
  let ms := k6Spec4Sch f0.1 f1.1 f2.1 f3.1 a.1 b.1
  let need' (v : Fin 13) : ℕ :=
    if v = u0 then 3
    else if v ∈ T12 then 4
    else if v = v3 then 3
    else if v = v5 then 2
    else if v = v6 then 2
    else 0
  let vs : List (Fin 13 × (ℕ × ℕ × ℕ × List ℕ × List ℕ)) :=
    [(u0, (10, 1, 3, [f0.1], ms.getD 0 [])),
     (u1, (10, 1, 4, [f1.1], ms.getD 1 [])),
     (u2, (10, 1, 4, [f2.1], ms.getD 2 [])),
     (u3, (10, 1, 4, [f3.1], ms.getD 3 [])),
     (v3, (9, 1, 3, [1], ms.getD 4 [])),
     (v5, (9, 1, 2, [0], ms.getD 5 [])),
     (v6, (8, 2, 2, [a.1, b.1], ms.getD 6 []))]
  have h35 : v3 ≠ v5 := fun h => by rw [h, hv5_t] at hv3_t; exact absurd hv3_t (by decide)
  have h36 : v3 ≠ v6 := fun h => by rw [h, hv6_t] at hv3_t; exact absurd hv3_t (by decide)
  have h56 : v5 ≠ v6 := fun h => by rw [h, hv6_t] at hv5_t; exact absurd hv5_t (by decide)
  have hu_ne3 : ∀ i : Fin 4, uOf i ≠ v3 := fun i h => by
    rcases (mem_filter.mp (huOf_mem i)).2 with ht | ht <;> (rw [h, hv3_t] at ht; exact absurd ht (by decide))
  have hu_ne5 : ∀ i : Fin 4, uOf i ≠ v5 := fun i h => by
    rcases (mem_filter.mp (huOf_mem i)).2 with ht | ht <;> (rw [h, hv5_t] at ht; exact absurd ht (by decide))
  have hu_ne6 : ∀ i : Fin 4, uOf i ≠ v6 := fun i h => hv6_not12 (h ▸ huOf_mem i)
  have hv3_not12 : v3 ∉ T12 := fun h => by rcases (mem_filter.mp h).2 with ht | ht <;> (rw [hv3_t] at ht; exact absurd ht (by decide))
  have hv5_not12 : v5 ∉ T12 := fun h => by rcases (mem_filter.mp h).2 with ht | ht <;> (rw [hv5_t] at ht; exact absurd ht (by decide))
  refine close_of_k6StaticSchOk L hsize hlin hcov hb4 hMcore hInd3Free L3 rfl c3 hc3 hc3_le2
    (k6ProfW 12) hw u0 b₁ hb1L hb1c need' ?_ ?_ vs ?_ ?_ ?_ hb
  · intro v _
    by_cases hvT : v ∈ T
    · rw [hT_eq, mem_union] at hvT
      rcases hvT with h12 | h356
      · have hp := hT_prop v (mem_filter.mp h12).1
        have hd2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 := by
          rcases (mem_filter.mp h12).2 with ht | ht <;> (rw [ht] at hp; exact hp.1)
        dsimp only [need']; split_ifs <;> omega
      · simp only [mem_insert, mem_singleton] at h356
        rcases h356 with h | h | h
        · rw [h]; have p3 := hT_prop v3 hv3T; rw [hv3_t] at p3
          dsimp only [need', u0]; rw [if_neg (hu_ne3 0).symm, if_neg hv3_not12, if_pos rfl]; have := p3.1; change _ = 9 at this; omega
        · rw [h]; have p5 := hT_prop v5 hv5T; rw [hv5_t] at p5
          dsimp only [need', u0]; rw [if_neg (hu_ne5 0).symm, if_neg hv5_not12, if_neg h35.symm, if_pos rfl]; have := p5.1; change _ = 9 at this; omega
        · rw [h]; have p6 := hT_prop v6 hv6T; rw [hv6_t] at p6
          dsimp only [need', u0]; rw [if_neg (hu_ne6 0).symm, if_neg hv6_not12, if_neg h36.symm, if_neg h56.symm, if_pos rfl]; have := p6.1; change _ = 8 at this; omega
    · have hle7 := hT_out_le7 v hvT; omega
  · intro v hnv hgt
    have hvT : v ∈ T := by by_contra hno; have := hT_out_le7 v hno; omega
    have hnu0 : v ≠ u0 := fun h => hnv (h ▸ mem_insert_self _ _)
    have hnv5 : v ≠ v5 := fun h => hnv (mem_insert_of_mem (by rw [h]; exact (hT_prop v5 hv5T).2.2.2.1 (by rw [hv5_t]; rfl)))
    rw [hT_eq, mem_union] at hvT
    rcases hvT with h12 | h356
    · have hp := hT_prop v (mem_filter.mp h12).1
      have hd2 : (L.filter fun e => e.card = 2 ∧ v ∈ e).card = 10 := by
        rcases (mem_filter.mp h12).2 with ht | ht <;> (rw [ht] at hp; exact hp.1)
      dsimp only [need']; rw [if_neg hnu0, if_pos h12]; omega
    · simp only [mem_insert, mem_singleton] at h356
      rcases h356 with h | h | h
      · rw [h]; have p3 := hT_prop v3 hv3T; rw [hv3_t] at p3
        dsimp only [need']; rw [if_neg (h ▸ hnu0), if_neg hv3_not12, if_pos rfl]; have := p3.1; change _ = 9 at this; omega
      · exact absurd h hnv5
      · rw [h]; have p6 := hT_prop v6 hv6T; rw [hv6_t] at p6
        dsimp only [need']; rw [if_neg (h ▸ hnu0), if_neg hv6_not12, if_neg h36.symm, if_neg h56.symm, if_pos rfl]; have := p6.1; change _ = 8 at this; omega
  · simp [vs, u0, u1, u2, u3,
      hneU 0 1 (by decide), hneU 0 2 (by decide), hneU 0 3 (by decide),
      hneU 1 2 (by decide), hneU 1 3 (by decide), hneU 2 3 (by decide),
      hu_ne3 0, hu_ne3 1, hu_ne3 2, hu_ne3 3, hu_ne5 0, hu_ne5 1, hu_ne5 2, hu_ne5 3,
      hu_ne6 0, hu_ne6 1, hu_ne6 2, hu_ne6 3, h35, h36, h56]
  · intro v hnv
    have hnvT : v ∉ T := fun hvT => hnv (by
      rw [hT_eq, mem_union] at hvT; rcases hvT with h12 | h356
      · obtain ⟨i, rfl⟩ := huOf_surj v h12; fin_cases i <;> simp [vs, u0, u1, u2, u3]
      · simp only [mem_insert, mem_singleton] at h356; rcases h356 with rfl | rfl | rfl <;> simp [vs])
    dsimp only [need']
    rw [if_neg (fun h => hnvT (by rw [h]; exact (mem_filter.mp (huOf_mem 0)).1)),
        if_neg (fun h => hnvT (mem_filter.mp h).1),
        if_neg (fun h => hnvT (by rw [h]; exact hv3T)),
        if_neg (fun h => hnvT (by rw [h]; exact hv5T)),
        if_neg (fun h => hnvT (by rw [h]; exact hv6T))]
  · intro e he
    have hu_prop : ∀ i : Fin 4, (L.filter fun e' => e'.card = 2 ∧ uOf i ∈ e').card = 10 ∧ (L3.filter fun b => uOf i ∈ b).card = 1 := fun i => by
      have hp := hT_prop (uOf i) (mem_filter.mp (huOf_mem i)).1
      rcases (mem_filter.mp (huOf_mem i)).2 with ht | ht <;> (rw [ht] at hp; exact ⟨hp.1, hp.2.1⟩)
    simp only [vs, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(hu_prop 0).1.symm, (hu_prop 0).2.symm, by simp [need'],
        fun c => by rw [memNatList_single, hfOf_spec u0 (huOf_mem 0) c, Fin.ext_iff]⟩
    · exact ⟨(hu_prop 1).1.symm, (hu_prop 1).2.symm, by dsimp only [need', u0, u1]; rw [if_neg (hneU 0 1 (by decide)).symm, if_pos (huOf_mem 1)],
        fun c => by rw [memNatList_single, hfOf_spec u1 (huOf_mem 1) c, Fin.ext_iff]⟩
    · exact ⟨(hu_prop 2).1.symm, (hu_prop 2).2.symm, by dsimp only [need', u0, u2]; rw [if_neg (hneU 0 2 (by decide)).symm, if_pos (huOf_mem 2)],
        fun c => by rw [memNatList_single, hfOf_spec u2 (huOf_mem 2) c, Fin.ext_iff]⟩
    · exact ⟨(hu_prop 3).1.symm, (hu_prop 3).2.symm, by dsimp only [need', u0, u3]; rw [if_neg (hneU 0 3 (by decide)).symm, if_pos (huOf_mem 3)],
        fun c => by rw [memNatList_single, hfOf_spec u3 (huOf_mem 3) c, Fin.ext_iff]⟩
    · have p3 := hT_prop v3 hv3T; rw [hv3_t] at p3
      exact ⟨p3.1.symm, p3.2.1.symm, by dsimp only [need', u0]; rw [if_neg (hu_ne3 0).symm, if_neg hv3_not12, if_pos rfl],
        fun c => by rw [memNatList_single, hv3_fb c]⟩
    · have p5 := hT_prop v5 hv5T; rw [hv5_t] at p5
      exact ⟨p5.1.symm, p5.2.1.symm, by dsimp only [need', u0]; rw [if_neg (hu_ne5 0).symm, if_neg hv5_not12, if_neg h35.symm, if_pos rfl],
        fun c => by rw [memNatList_single, hv5_fb c]⟩
    · have p6 := hT_prop v6 hv6T; rw [hv6_t] at p6
      exact ⟨p6.1.symm, p6.2.1.symm, by dsimp only [need', u0]; rw [if_neg (hu_ne6 0).symm, if_neg hv6_not12, if_neg h36.symm, if_neg h56.symm, if_pos rfl],
        fun c => by rw [memNatList_pair, hv6_fb c, Fin.ext_iff, Fin.ext_iff]⟩

/-- Helper: `2 * ∑_{v ∈ H} d3(v) ≤ 2 * |L3| + |H| * (|H| - 1)`. -/
private lemma two_mul_sum_d3_le (L : Finset (Finset (Fin 13)))
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (L3 : Finset (Finset (Fin 13))) (hL3_sub : L3 ⊆ L) (H : (Finset (Fin 13))) :
    2 * ∑ v ∈ H, (L3.filter fun b => v ∈ b).card ≤ 2 * L3.card + H.card * (H.card - 1) := by
  have hdbl : ∑ v ∈ H, (L3.filter fun b => v ∈ b).card = ∑ b ∈ L3, (b ∩ H).card := by
    calc ∑ v ∈ H, (L3.filter fun b => v ∈ b).card
        = ∑ v ∈ H, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      _ = ∑ b ∈ L3, ∑ v ∈ H, if v ∈ b then 1 else 0 := Finset.sum_comm
      _ = ∑ b ∈ L3, (b ∩ H).card := sum_congr rfl fun b _ => by
            rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp [and_comm]
  have hpt : ∀ x : ℕ, 2 * x ≤ 2 + x * (x - 1) := fun x => by
    cases x with | zero => omega | succ k => cases k with | zero => omega | succ m => simp [Nat.mul_succ]; nlinarith
  have hsum_H : ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) ≤ H.card * (H.card - 1) := by
    let P (S : (Finset (Fin 13))) : Finset (Fin 13 × Fin 13) := (S ×ˢ S).filter fun p => p.1 ≠ p.2
    have hPcard : ∀ S : (Finset (Fin 13)), (P S).card = S.card * (S.card - 1) := fun S => by
      have h1 : (S ×ˢ S).card = (P S).card + ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card :=
        (card_filter_add_card_filter_not (s := S ×ˢ S) (p := fun p => p.1 ≠ p.2)).symm
      have hdiag : ((S ×ˢ S).filter fun p => ¬ p.1 ≠ p.2).card = S.card := by
        refine card_bij (fun p _ => p.1)
          (fun p hp => (mem_product.mp (mem_filter.mp hp).1).1)
          (fun p1 h1 p2 h2 heq => by
            have e1 : p1.1 = p1.2 := not_ne_iff.mp (mem_filter.mp h1).2
            have e2 : p2.1 = p2.2 := not_ne_iff.mp (mem_filter.mp h2).2
            exact Prod.ext heq (e1.symm.trans (heq.trans e2)))
          (fun x hx => ⟨(x, x), mem_filter.mpr ⟨mem_product.mpr ⟨hx, hx⟩, not_not.mpr rfl⟩, rfl⟩)
      rw [card_product, hdiag] at h1
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0] at h1 ⊢; omega
      · have : S.card * (S.card - 1) + S.card = S.card * S.card := by
          cases h : S.card with | zero => omega | succ k => simp [Nat.mul_succ]
        omega
    have hdisj : (L3 : Set (Finset (Fin 13))).PairwiseDisjoint (fun b => P (b ∩ H)) := fun a ha b hb hab => by
      rw [Function.onFun, disjoint_left]; intro p hp1 hp2
      have hne := (mem_filter.mp hp1).2
      have h1a := (mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).1).1
      have h2a := (mem_inter.mp (mem_product.mp (mem_filter.mp hp1).1).2).1
      have h1b := (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).1).1
      have h2b := (mem_inter.mp (mem_product.mp (mem_filter.mp hp2).1).2).1
      have hsub : ({p.1, p.2} : (Finset (Fin 13))) ⊆ a ∩ b :=
        insert_subset (mem_inter.mpr ⟨h1a, h1b⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨h2a, h2b⟩))
      have hle := (card_le_card hsub).trans (hlin a (hL3_sub ha) b (hL3_sub hb) hab)
      rw [card_pair hne] at hle; omega
    have hsubH : L3.biUnion (fun b => P (b ∩ H)) ⊆ P H :=
      biUnion_subset.mpr fun b _ p hp =>
        mem_filter.mpr ⟨mem_product.mpr
          ⟨(mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).1).2,
           (mem_inter.mp (mem_product.mp (mem_filter.mp hp).1).2).2⟩, (mem_filter.mp hp).2⟩
    calc ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1)
        = ∑ b ∈ L3, (P (b ∩ H)).card := sum_congr rfl fun b _ => (hPcard _).symm
      _ = (L3.biUnion fun b => P (b ∩ H)).card := (card_biUnion hdisj).symm
      _ ≤ (P H).card := card_le_card hsubH
      _ = H.card * (H.card - 1) := hPcard H
  calc 2 * ∑ v ∈ H, (L3.filter fun b => v ∈ b).card
      = ∑ b ∈ L3, 2 * (b ∩ H).card := by rw [hdbl, mul_sum]
    _ ≤ ∑ b ∈ L3, (2 + (b ∩ H).card * ((b ∩ H).card - 1)) := sum_le_sum fun b _ => hpt _
    _ = 2 * L3.card + ∑ b ∈ L3, (b ∩ H).card * ((b ∩ H).card - 1) := by rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm]
    _ ≤ 2 * L3.card + H.card * (H.card - 1) := by omega

set_option maxHeartbeats 800000 in
/-- Top-level closer for ALL `6`-colorable `Ind3Free` configurations with `n_4 = 2`, `9 ≤ |L_3|`,
`12 ≤ |W|`, and `Δ_{L_3} ≤ 5` (closes BOTH `Δ = 5` and `Δ = 4` `6`-colorable `Ind3Free` cases!). -/
theorem close_k6_ind3free (L : Finset (Finset (Fin 13)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (b₁ b₂ : (Finset (Fin 13))) (hb1L : b₁ ∈ L) (hb2L : b₂ ∈ L) (hb12 : b₁ ≠ b₂)
    (hb1c : b₁.card = 4) (hb2c : b₂.card = 4)
    (hb3 : ∀ b ∈ L, b ≠ b₁ → b ≠ b₂ → b.card ≤ 3)
    (hL3_lo : 9 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hW : 12 ≤ ((L.filter fun b => 3 ≤ b.card).biUnion id).card)
    (hd3_le5 : ∀ v : Fin 13, ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card ≤ 5)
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
    (hInd3Free : ¬ ∃ A ∈ L.filter fun b => 3 ≤ b.card, ∃ B ∈ L.filter fun b => 3 ≤ b.card,
      ∃ C ∈ L.filter fun b => 3 ≤ b.card, Disjoint A B ∧ Disjoint A C ∧ Disjoint B C)
    (c3_0 : ↑(L.filter fun b => 3 ≤ b.card) → Fin 6)
    (hc3_0 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3_0 A ≠ c3_0 B) :
    False := by
  -- Step 0: WLOG swap b₁, b₂ so #{v ∈ b₂ : d3 v = 1} ≤ #{v ∈ b₁ : d3 v = 1}!
  wlog hswap : (b₂.filter fun v => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1).card ≤
      (b₁.filter fun v => ((L.filter fun b => 3 ≤ b.card).filter fun b => v ∈ b).card = 1).card generalizing b₁ b₂
  · exact this b₂ b₁ hb2L hb1L hb12.symm hb2c hb1c (fun b hb h2 h1 => hb3 b hb h1 h2) (by omega)
  let L3 := L.filter fun b => 3 ≤ b.card
  have hb4 : ∀ b ∈ L, b.card ≤ 4 := fun b hb => by
    by_cases h1 : b = b₁; · exact h1 ▸ hb1c.le
    · by_cases h2 : b = b₂; · exact h2 ▸ hb2c.le
      · exact (hb3 b hb h1 h2).trans (by omega)
  have hb1L3 : b₁ ∈ L3 := mem_filter.mpr ⟨hb1L, by omega⟩
  have hb2L3 : b₂ ∈ L3 := mem_filter.mpr ⟨hb2L, by omega⟩
  -- Step 1: Every color class of c3_0 has size ≤ 2 (by Ind3Free), hence |L3| ≤ 12, and rebalance!
  have hle2_0 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3_0 ⟨b, hb⟩ = c).card ≤ 2 := fun c => by
    by_contra hgt
    obtain ⟨A, hA, B, hB, C, hC, hAB, hAC, hBC⟩ := two_lt_card.mp (by omega : 2 < (L3.filter fun b => ∃ hb : b ∈ L3, c3_0 ⟨b, hb⟩ = c).card)
    have hAL := (mem_filter.mp hA).1; have hAc := (mem_filter.mp hA).2.choose_spec
    have hBL := (mem_filter.mp hB).1; have hBc := (mem_filter.mp hB).2.choose_spec
    have hCL := (mem_filter.mp hC).1; have hCc := (mem_filter.mp hC).2.choose_spec
    have hdj : ∀ X (hX : X ∈ L3) Y (hY : Y ∈ L3), X ≠ Y → c3_0 ⟨X, hX⟩ = c → c3_0 ⟨Y, hY⟩ = c → Disjoint X Y :=
      fun X hX Y hY hXY hcX hcY => Finset.disjoint_iff_inter_eq_empty.mpr (by
        by_contra hne
        exact hc3_0 ⟨X, hX⟩ ⟨Y, hY⟩ (fun h => hXY (Subtype.mk.inj h)) (Finset.nonempty_iff_ne_empty.mpr hne) (hcX.trans hcY.symm))
    exact hInd3Free ⟨A, hAL, B, hBL, C, hCL, hdj A hAL B hBL hAB hAc hBc, hdj A hAL C hCL hAC hAc hCc, hdj B hBL C hCL hBC hBc hCc⟩
  have hL3_hi : L3.card ≤ 12 := by
    have hpart : L3.card = ∑ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3_0 ⟨b, hb⟩ = c).card := by
      rw [← card_biUnion]
      · congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hb => ⟨c3_0 ⟨b, hb⟩, hb, hb, rfl⟩, fun ⟨_, hb, _⟩ => hb⟩
      · intro a _ b _ hab; exact disjoint_left.mpr fun x h1 h2 =>
          hab ((mem_filter.mp h1).2.choose_spec.symm.trans (mem_filter.mp h2).2.choose_spec)
    calc L3.card = ∑ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3_0 ⟨b, hb⟩ = c).card := hpart
      _ ≤ ∑ _c : Fin 6, 2 := sum_le_sum fun c _ => hle2_0 c
      _ = 12 := by simp
  obtain ⟨c3_1, hc3_1, hge1_1, hle2_1⟩ := rebalance_no_empty L3 (by change 6 ≤ L3.card; dsimp only [L3]; omega) c3_0 hc3_0 hle2_0
  -- Step 2: Canonicalize to profile p < 16!
  obtain ⟨p, σ, hp, hprofL3, hw, hcb1, hcb2⟩ :=
    k6_canon_profile L3 b₁ b₂ hb1L3 hb2L3 hb12 hb1c hb2c
      (fun b hb h1 h2 => by have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 h1 h2; omega)
      hL3_lo hL3_hi c3_1 hc3_1 hge1_1 hle2_1
  let c3 : ↑L3 → Fin 6 := σ ∘ c3_1
  have hc3 : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B := fun A B hAB hint h =>
    hc3_1 A B hAB hint (σ.injective h)
  have hc3_le2 : ∀ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card ≤ 2 := fun c => by
    rw [colorClass_card_comp_perm]; exact hle2_1 _
  have hc3_ge1 : ∀ c : Fin 6, 1 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card := fun c => by
    rw [colorClass_card_comp_perm]; exact hge1_1 _
  -- Step 3: If ∀ v ∉ b₁, d2 v ≤ 7, close trivially via k6_close_all_on_b1!
  by_cases hall_le7 : ∀ v : Fin 13, v ∉ b₁ → (L.filter fun e => e.card = 2 ∧ v ∈ e).card ≤ 7
  · exact k6_close_all_on_b1 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
      L3 rfl c3 hc3 hc3_le2 hall_le7
  push Not at hall_le7
  -- Step 4: Pick s ∉ b₁ maximizing d2 s!
  let OutB1 := Finset.univ.filter fun v : Fin 13 => v ∉ b₁
  have hOutB1_ne : OutB1.Nonempty := by obtain ⟨v, hv1, _⟩ := hall_le7; exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv1⟩⟩
  have hmax_ex := Finset.exists_max_image OutB1 (fun v => (L.filter fun e => e.card = 2 ∧ v ∈ e).card) hOutB1_ne
  obtain ⟨s, hs_mem, hs_max⟩ := hmax_ex
  have hs_nb1 : s ∉ b₁ := (mem_filter.mp hs_mem).2
  have hs_gt7 : 7 < (L.filter fun e => e.card = 2 ∧ s ∈ e).card := by
    obtain ⟨v, hv1, hv7⟩ := hall_le7
    exact hv7.trans_le (hs_max v (mem_filter.mpr ⟨mem_univ _, hv1⟩))
  -- Define T = {v | 7 < d2 v}, d2, d3, d4, vType, need!
  let d2 (v : Fin 13) : ℕ := (L.filter fun e => e.card = 2 ∧ v ∈ e).card
  let d3 (v : Fin 13) : ℕ := (L3.filter fun b => v ∈ b).card
  let d4 (v : Fin 13) : ℕ := ((L.filter fun b => b.card = 4).filter fun b => v ∈ b).card
  have hd4_eq : ∀ v : Fin 13, d4 v = (if v ∈ b₁ then 1 else 0) + (if v ∈ b₂ then 1 else 0) := fun v => by
    have h4set : (L.filter fun b => b.card = 4) = {b₁, b₂} := by
      ext b; simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hbL, h4⟩; by_contra hno; push Not at hno; have := hb3 b hbL hno.1 hno.2; omega
      · rintro (rfl | rfl); exact ⟨hb1L, hb1c⟩; exact ⟨hb2L, hb2c⟩
    dsimp only [d4]; rw [h4set]
    by_cases h1 : v ∈ b₁ <;> by_cases h2 : v ∈ b₂
    · have : ({b₁, b₂} : Finset (Finset (Fin 13))).filter (fun b => v ∈ b) = {b₁, b₂} := by ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor; exact And.left; rintro (rfl | rfl) <;> simp [h1, h2]
      rw [this, card_pair hb12]; simp [h1, h2]
    · have : ({b₁, b₂} : Finset (Finset (Fin 13))).filter (fun b => v ∈ b) = {b₁} := by ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hv⟩; rfl; exact absurd hv h2; rintro rfl; exact ⟨Or.inl rfl, h1⟩
      rw [this, card_singleton]; simp [h1, h2]
    · have : ({b₁, b₂} : Finset (Finset (Fin 13))).filter (fun b => v ∈ b) = {b₂} := by ext b; simp only [mem_filter, mem_insert, mem_singleton]; constructor; rintro ⟨rfl | rfl, hv⟩; exact absurd hv h1; rfl; rintro rfl; exact ⟨Or.inr rfl, h2⟩
      rw [this, card_singleton]; simp [h1, h2]
    · have : ({b₁, b₂} : Finset (Finset (Fin 13))).filter (fun b => v ∈ b) = ∅ := by ext b; simp only [mem_filter, mem_insert, mem_singleton, notMem_empty, iff_false]; rintro ⟨rfl | rfl, hv⟩; exact h1 hv; exact h2 hv
      rw [this, card_empty]; simp [h1, h2]
  have hd_eq12 : ∀ v : Fin 13, d2 v + 2 * d3 v + d4 v = 12 := fun v => deg_eq_12_le4 L hsize hlin hcov hb4 v
  have hd4_le_d3 : ∀ v : Fin 13, d4 v ≤ d3 v := fun v =>
    card_le_card fun b hb => mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_filter.mp hb).1).1,
      by have := (mem_filter.mp (mem_filter.mp hb).1).2; omega⟩, (mem_filter.mp hb).2⟩
  -- At most one vertex has d3 v = 0 (from 12 ≤ |W|)!
  have hd3_zero_uniq : ∀ u v : Fin 13, d3 u = 0 → d3 v = 0 → u = v := fun u v hu hv => by
    by_contra hne
    have hsub : L3.biUnion id ⊆ (Finset.univ.erase u).erase v := fun x hx => by
      obtain ⟨b, hbL3, hxb⟩ := mem_biUnion.mp hx
      refine mem_erase.mpr ⟨fun hxv => ?_, mem_erase.mpr ⟨fun hxu => ?_, mem_univ _⟩⟩
      · have : 1 ≤ d3 v := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hxv ▸ hxb⟩⟩; omega
      · have : 1 ≤ d3 u := card_pos.mpr ⟨b, mem_filter.mpr ⟨hbL3, hxu ▸ hxb⟩⟩; omega
    have hle := card_le_card hsub
    have hne' : v ≠ u := fun h => hne h.symm
    rw [card_erase_of_mem (mem_erase.mpr ⟨hne', mem_univ _⟩), card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at hle
    dsimp only [L3] at hle; omega
  let T : (Finset (Fin 13)) := Finset.univ.filter fun v : Fin 13 => 7 < d2 v
  let vType (v : Fin 13) : Fin 8 :=
    if v = s then
      if d2 v = 12 then 0 else if d2 v = 10 then 2 else if d2 v = 9 then 4 else 7
    else if v ∈ b₁ then 5
    else if d2 v = 10 then 1 else if d2 v = 9 then 3 else 6
  let need (v : Fin 13) : ℕ := if v ∈ T then k6VTypeNd (vType v).1 else 0
  have hT_prop : ∀ v ∈ T,
      d2 v = k6VTypeD2 (vType v).1 ∧
      d3 v = k6VTypeD3 (vType v).1 ∧
      d4 v = k6VTypeD4 (vType v).1 ∧
      need v = k6VTypeNd (vType v).1 ∧
      ((vType v).1 = 5 → v ∈ b₁) ∧
      (((vType v).1 = 3 ∨ (vType v).1 = 4) → v ∈ b₂) := fun v hv => by
    have hgt : 7 < d2 v := (mem_filter.mp hv).2
    have h12 := hd_eq12 v; have h43 := hd4_le_d3 v; have h4e := hd4_eq v
    have hnd_v : need v = k6VTypeNd (vType v).1 := if_pos hv
    by_cases hvs : v = s
    · subst hvs
      have h4_le1 : d4 v ≤ 1 := by rw [h4e, if_neg hs_nb1]; split_ifs <;> omega
      have hcases : (d2 v = 12 ∧ d3 v = 0 ∧ d4 v = 0) ∨ (d2 v = 10 ∧ d3 v = 1 ∧ d4 v = 0) ∨
          (d2 v = 9 ∧ d3 v = 1 ∧ d4 v = 1) ∨ (d2 v = 8 ∧ d3 v = 2 ∧ d4 v = 0) := by omega
      rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · have ht : vType v = 0 := by dsimp only [vType]; simp [a]
        rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have ht : vType v = 2 := by dsimp only [vType]; simp [a]
        rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
      · have ht : vType v = 4 := by dsimp only [vType]; simp [a]
        have hvb2 : v ∈ b₂ := by by_contra hno; rw [if_neg hs_nb1, if_neg hno] at h4e; omega
        rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun _ => hvb2⟩
      · have ht : vType v = 7 := by dsimp only [vType]; simp [a]
        rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
    · by_cases hvb1 : v ∈ b₁
      · have ht : vType v = 5 := by dsimp only [vType]; simp [hvs, hvb1]
        have h4_ge1 : 1 ≤ d4 v := by rw [h4e, if_pos hvb1]; omega
        rw [ht] at hnd_v ⊢
        refine ⟨by change d2 v = 9; omega, by change d3 v = 1; omega, by change d4 v = 1; omega,
          hnd_v, fun _ => hvb1, fun h => absurd h (by decide)⟩
      · have hle_s : d2 v ≤ d2 s := hs_max v (mem_filter.mpr ⟨mem_univ _, hvb1⟩)
        have h4_le1 : d4 v ≤ 1 := by rw [h4e, if_neg hvb1]; split_ifs <;> omega
        have hne12 : d2 v ≠ 12 := fun h12v => by
          have h12s : d2 s = 12 := by have := hd_eq12 s; omega
          have hd3v : d3 v = 0 := by omega
          have hd3s : d3 s = 0 := by have := hd_eq12 s; omega
          exact hvs (hd3_zero_uniq v s hd3v hd3s)
        have hcases : (d2 v = 10 ∧ d3 v = 1 ∧ d4 v = 0) ∨ (d2 v = 9 ∧ d3 v = 1 ∧ d4 v = 1) ∨
            (d2 v = 8 ∧ d3 v = 2 ∧ d4 v = 0) := by omega
        rcases hcases with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
        · have ht : vType v = 1 := by dsimp only [vType]; simp [hvs, hvb1, a]
          rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
        · have ht : vType v = 3 := by dsimp only [vType]; simp [hvs, hvb1, a]
          have hvb2 : v ∈ b₂ := by by_contra hno; rw [if_neg hvb1, if_neg hno] at h4e; omega
          rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun _ => hvb2⟩
        · have ht : vType v = 6 := by dsimp only [vType]; simp [hvs, hvb1, a]
          rw [ht] at hnd_v ⊢; refine ⟨a, b, c, hnd_v, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  -- Define sid and n0..n7!
  have hsT : s ∈ T := mem_filter.mpr ⟨mem_univ _, hs_gt7⟩
  let sid : ℕ := if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3
  have hsid_lt : sid < 4 := by dsimp only [sid]; split_ifs <;> omega
  let n0 := (T.filter fun v => vType v = 0).card
  let n1 := (T.filter fun v => vType v = 1).card
  let n2 := (T.filter fun v => vType v = 2).card
  let n3 := (T.filter fun v => vType v = 3).card
  let n4 := (T.filter fun v => vType v = 4).card
  let n5 := (T.filter fun v => vType v = 5).card
  let n6 := (T.filter fun v => vType v = 6).card
  let n7 := (T.filter fun v => vType v = 7).card
  have hT_s_types : ∀ v ∈ T, (vType v = 0 ∨ vType v = 2 ∨ vType v = 4 ∨ vType v = 7) ↔ v = s := fun v _ => by
    constructor
    · intro h; by_contra hne; dsimp only [vType] at h; rw [if_neg hne] at h; split_ifs at h <;> rcases h with h | h | h | h <;> exact absurd h (by decide)
    · rintro rfl; dsimp only [vType]; rw [if_pos rfl]; split_ifs <;> simp
  have hn0_eq : n0 = if Nat.beq sid 0 then 1 else 0 := by
    dsimp only [n0, sid]
    by_cases h12 : d2 s = 12
    · have hbt : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 0 = true := by
        rw [if_pos h12]; rfl
      rw [hbt]; simp only [ite_true]
      have heq : (T.filter fun v => vType v = 0) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hvT, h0⟩; exact (hT_s_types v hvT).mp (Or.inl h0)
        · rintro rfl; exact ⟨hsT, by dsimp only [vType]; simp [h12]⟩
      rw [heq, card_singleton]
    · have hbf : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 0 = false := by
        rw [if_neg h12]; split_ifs <;> rfl
      rw [hbf]; simp only [Bool.false_eq_true, ite_false]
      have heq : (T.filter fun v => vType v = 0) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hvT, h0⟩
        have hvs := (hT_s_types v hvT).mp (Or.inl h0); subst hvs
        have := (hT_prop v hvT).1; rw [h0] at this; exact h12 this
      rw [heq, card_empty]
  have hn2_eq : n2 = if Nat.beq sid 1 then 1 else 0 := by
    dsimp only [n2, sid]
    by_cases h10 : d2 s = 10
    · have h12 : d2 s ≠ 12 := by omega
      have hbt : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 1 = true := by
        rw [if_neg h12, if_pos h10]; rfl
      rw [hbt]; simp only [ite_true]
      have heq : (T.filter fun v => vType v = 2) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hvT, h2⟩; exact (hT_s_types v hvT).mp (Or.inr (Or.inl h2))
        · rintro rfl; exact ⟨hsT, by dsimp only [vType]; simp [h10]⟩
      rw [heq, card_singleton]
    · have hbf : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 1 = false := by
        by_cases h12 : d2 s = 12
        · rw [if_pos h12]; rfl
        · rw [if_neg h12, if_neg h10]; split_ifs <;> rfl
      rw [hbf]; simp only [Bool.false_eq_true, ite_false]
      have heq : (T.filter fun v => vType v = 2) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hvT, h2⟩
        have hvs := (hT_s_types v hvT).mp (Or.inr (Or.inl h2)); subst hvs
        have := (hT_prop v hvT).1; rw [h2] at this; exact h10 this
      rw [heq, card_empty]
  have hn4_eq : n4 = if Nat.beq sid 2 then 1 else 0 := by
    dsimp only [n4, sid]
    by_cases h9 : d2 s = 9
    · have h12 : d2 s ≠ 12 := by omega
      have h10 : d2 s ≠ 10 := by omega
      have hbt : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 2 = true := by
        rw [if_neg h12, if_neg h10, if_pos h9]; rfl
      rw [hbt]; simp only [ite_true]
      have heq : (T.filter fun v => vType v = 4) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hvT, h4⟩; exact (hT_s_types v hvT).mp (Or.inr (Or.inr (Or.inl h4)))
        · rintro rfl; exact ⟨hsT, by dsimp only [vType]; simp [h9]⟩
      rw [heq, card_singleton]
    · have hbf : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 2 = false := by
        by_cases h12 : d2 s = 12
        · rw [if_pos h12]; rfl
        · by_cases h10 : d2 s = 10
          · rw [if_neg h12, if_pos h10]; rfl
          · rw [if_neg h12, if_neg h10, if_neg h9]; rfl
      rw [hbf]; simp only [Bool.false_eq_true, ite_false]
      have heq : (T.filter fun v => vType v = 4) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hvT, h4⟩
        have hvs := (hT_s_types v hvT).mp (Or.inr (Or.inr (Or.inl h4))); subst hvs
        have := (hT_prop v hvT).1; rw [h4] at this; exact h9 this
      rw [heq, card_empty]
  have hn7_eq : n7 = if Nat.beq sid 3 then 1 else 0 := by
    dsimp only [n7, sid]
    have h4_le1 : d4 s ≤ 1 := by rw [hd4_eq s, if_neg hs_nb1]; split_ifs <;> omega
    have h12s := hd_eq12 s; have h43s := hd4_le_d3 s
    have hgt7s : 7 < d2 s := hs_gt7
    by_cases h8 : d2 s = 8
    · have h12 : d2 s ≠ 12 := by omega
      have h10 : d2 s ≠ 10 := by omega
      have h9 : d2 s ≠ 9 := by omega
      have hbt : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 3 = true := by
        rw [if_neg h12, if_neg h10, if_neg h9]; rfl
      rw [hbt]; simp only [ite_true]
      have heq : (T.filter fun v => vType v = 7) = {s} := by
        ext v; simp only [mem_filter, mem_singleton]; constructor
        · rintro ⟨hvT, h7⟩; exact (hT_s_types v hvT).mp (Or.inr (Or.inr (Or.inr h7)))
        · rintro rfl; exact ⟨hsT, by dsimp only [vType]; simp [h12, h10, h9]⟩
      rw [heq, card_singleton]
    · have hbf : Nat.beq (if d2 s = 12 then 0 else if d2 s = 10 then 1 else if d2 s = 9 then 2 else 3) 3 = false := by
        have : d2 s = 12 ∨ d2 s = 10 ∨ d2 s = 9 := by omega
        rcases this with a | a | a
        · rw [if_pos a]; rfl
        · rw [if_neg (by omega), if_pos a]; rfl
        · rw [if_neg (by omega), if_neg (by omega), if_pos a]; rfl
      rw [hbf]; simp only [Bool.false_eq_true, ite_false]
      have heq : (T.filter fun v => vType v = 7) = ∅ := by
        ext v; simp only [mem_filter, notMem_empty, iff_false]; rintro ⟨hvT, h7⟩
        have hvs := (hT_s_types v hvT).mp (Or.inr (Or.inr (Or.inr h7))); subst hvs
        have := (hT_prop v hvT).1; rw [h7] at this; exact h8 this
      rw [heq, card_empty]
  -- Partition T by vType!
  have hT_part : T.card = n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7 := by
    have h1 : T.card = ∑ t : Fin 8, (T.filter fun v => vType v = t).card := by
      rw [← card_biUnion]
      · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
        exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
      · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    rw [h1, Fin.sum_univ_eight]
  -- Match n5 = #{v ∈ b₁ : d3 v = 1} and n3 + n4 = #{v ∈ b₂ : d3 v = 1}!
  have hn5_eq : n5 = (b₁.filter fun v => d3 v = 1).card := by
    dsimp only [n5]; congr 1; ext v; simp only [mem_filter, T, mem_univ, true_and]
    constructor
    · rintro ⟨hvT, h5⟩
      have hp := hT_prop v (mem_filter.mpr ⟨mem_univ _, hvT⟩); rw [h5] at hp
      exact ⟨hp.2.2.2.2.1 rfl, hp.2.1⟩
    · rintro ⟨hvb1, hd3_1⟩
      have h4e := hd4_eq v; have h43 := hd4_le_d3 v; have h12 := hd_eq12 v
      have h4_1 : d4 v = 1 := by rw [if_pos hvb1] at h4e; omega
      have h9 : d2 v = 9 := by omega
      refine ⟨by omega, ?_⟩
      have hvs : v ≠ s := fun h => hs_nb1 (h ▸ hvb1)
      dsimp only [vType]; simp [hvs, hvb1]
  have hn34_eq : n3 + n4 = (b₂.filter fun v => d3 v = 1).card := by
    have hdj : Disjoint (T.filter fun v => vType v = 3) (T.filter fun v => vType v = 4) :=
      disjoint_left.mpr fun v h1 h2 => by have e1 := (mem_filter.mp h1).2; have e2 := (mem_filter.mp h2).2; rw [e1] at e2; exact absurd e2 (by decide)
    dsimp only [n3, n4]; rw [← card_union_of_disjoint hdj]; congr 1; ext v
    simp only [mem_union, mem_filter, T, mem_univ, true_and]
    constructor
    · rintro (⟨hvT, h3⟩ | ⟨hvT, h4⟩)
      · have hp := hT_prop v (mem_filter.mpr ⟨mem_univ _, hvT⟩); rw [h3] at hp
        exact ⟨hp.2.2.2.2.2 (Or.inl rfl), hp.2.1⟩
      · have hp := hT_prop v (mem_filter.mpr ⟨mem_univ _, hvT⟩); rw [h4] at hp
        exact ⟨hp.2.2.2.2.2 (Or.inr rfl), hp.2.1⟩
    · rintro ⟨hvb2, hd3_1⟩
      have h4e := hd4_eq v; have h43 := hd4_le_d3 v; have h12 := hd_eq12 v
      have h4_1 : d4 v = 1 := by rw [if_pos hvb2] at h4e; omega
      have hnb1 : v ∉ b₁ := fun h1 => by rw [if_pos h1, if_pos hvb2] at h4e; omega
      have h9 : d2 v = 9 := by omega
      by_cases hvs : v = s
      · right; exact ⟨by omega, by dsimp only [vType]; rw [if_pos hvs, if_neg (by omega), if_neg (by omega), if_pos h9]⟩
      · left; exact ⟨by omega, by dsimp only [vType]; rw [if_neg hvs, if_neg hnb1, if_neg (by omega), if_pos h9]⟩
  have hn5_lt5 : n5 < 5 := by rw [hn5_eq]; exact ((card_le_card (filter_subset _ _)).trans hb1c.le).trans_lt (by omega)
  have hn34_le_n5 : n3 + n4 ≤ n5 := by rw [hn34_eq, hn5_eq]; exact hswap
  have hn3_ok : 0 < n3 → 0 < n0 + n2 + n4 := fun hpos => by
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hvT := (mem_filter.mp hv).1; have h3 := (mem_filter.mp hv).2
    have hnb1 : v ∉ b₁ := by by_contra h1; have hvs : v ≠ s := fun h => hs_nb1 (h ▸ h1); dsimp only [vType] at h3; simp [hvs, h1] at h3
    have h9 : d2 v = 9 := by have := (hT_prop v hvT).1; rw [h3] at this; exact this
    have hge9 : 9 ≤ d2 s := h9 ▸ hs_max v (mem_filter.mpr ⟨mem_univ _, hnb1⟩)
    have h4_le1 : d4 s ≤ 1 := by rw [hd4_eq s, if_neg hs_nb1]; split_ifs <;> omega
    have h12s := hd_eq12 s; have h43s := hd4_le_d3 s
    have hcases : d2 s = 12 ∨ d2 s = 10 ∨ d2 s = 9 := by omega
    rw [hn0_eq, hn2_eq, hn4_eq]; dsimp only [sid]
    rcases hcases with a | a | a <;> simp [a]
  have hn1_ok : 0 < n1 → 0 < n0 + n2 := fun hpos => by
    obtain ⟨v, hv⟩ := card_pos.mp hpos
    have hvT := (mem_filter.mp hv).1; have h1 := (mem_filter.mp hv).2
    have hnb1 : v ∉ b₁ := by by_contra h; have hvs : v ≠ s := fun e => hs_nb1 (e ▸ h); dsimp only [vType] at h1; simp [hvs, h] at h1
    have h10 : d2 v = 10 := by have := (hT_prop v hvT).1; rw [h1] at this; exact this
    have hge10 : 10 ≤ d2 s := h10 ▸ hs_max v (mem_filter.mpr ⟨mem_univ _, hnb1⟩)
    have h4_le1 : d4 s ≤ 1 := by rw [hd4_eq s, if_neg hs_nb1]; split_ifs <;> omega
    have h12s := hd_eq12 s; have h43s := hd4_le_d3 s
    have hcases : d2 s = 12 ∨ d2 s = 10 := by omega
    rw [hn0_eq, hn2_eq]; dsimp only [sid]
    rcases hcases with a | a <;> simp [a]
  -- Out-of-(b₁ ∪ b₂) bound: n0 + n1 + n2 + n6 + n7 ≤ k6OutCap p!
  have hout_le : n0 + n1 + n2 + n6 + n7 ≤ k6OutCap p := by
    let OutT := T.filter fun v => (vType v).1 ∈ ({0, 1, 2, 6, 7} : Finset ℕ)
    have hOut_card : OutT.card = n0 + n1 + n2 + n6 + n7 := by
      have h1 : OutT.card = ∑ t ∈ ({0, 1, 2, 6, 7} : Finset (Fin 8)), (T.filter fun v => vType v = t).card := by
        rw [← card_biUnion]
        · congr 1; ext v; simp only [OutT, mem_biUnion, mem_filter, mem_insert, mem_singleton]
          constructor
          · rintro ⟨hvT, hmem⟩
            refine ⟨vType v, ?_, hvT, rfl⟩
            match h : vType v with
            | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => simp
            | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rw [h] at hmem; simp at hmem
          · rintro ⟨t, ht, hvT, rfl⟩
            refine ⟨hvT, ?_⟩
            rcases ht with h | h | h | h | h <;> rw [h] <;> decide
        · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [h1, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_insert (by decide), sum_singleton]
      dsimp only [n0, n1, n2, n6, n7]; omega
    have hsub : OutT ⊆ Finset.univ \ (b₁ ∪ b₂) := fun v hv => by
      have hvT := (mem_filter.mp hv).1; have hmem := (mem_filter.mp hv).2
      have hd40 : d4 v = 0 := by
        rw [(hT_prop v hvT).2.2.1]
        match h : vType v with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ => rfl
        | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ => rw [h] at hmem; simp at hmem
      refine mem_sdiff.mpr ⟨mem_univ _, fun hu => ?_⟩
      have h4e := hd4_eq v; rcases mem_union.mp hu with h1 | h2
      · rw [if_pos h1] at h4e; omega
      · rw [if_pos h2] at h4e; omega
    have hU4_lb : 13 - k6OutCap p ≤ (b₁ ∪ b₂).card := by
      have hcu := card_union_add_card_inter b₁ b₂
      rw [hb1c, hb2c] at hcu
      have hint1 : (b₁ ∩ b₂).card ≤ 1 := hlin b₁ hb1L b₂ hb2L hb12
      dsimp only [k6OutCap]
      by_cases h8 : Nat.beq (k6ProfW p 0) 8 = true
      · rw [if_pos h8]
        have h8eq : k6ProfW p 0 = 8 := Nat.eq_of_beq_eq_true h8
        have hcb0 : k6ProfCB1 p = 0 ∧ k6ProfCB2 p = 0 := by
          interval_cases p <;> simp [k6ProfW, k6ProfCB1, k6ProfCB2] at h8eq ⊢
        have hcb1' : (c3 ⟨b₁, hb1L3⟩).1 = k6ProfCB1 p := hcb1
        have hcb2' : (c3 ⟨b₂, hb2L3⟩).1 = k6ProfCB2 p := hcb2
        have hc12 : c3 ⟨b₁, hb1L3⟩ = c3 ⟨b₂, hb2L3⟩ := Fin.ext (by rw [hcb1', hcb2', hcb0.1, hcb0.2])
        have hdj : (b₁ ∩ b₂).card = 0 := by
          by_contra hne
          exact hc3 ⟨b₁, hb1L3⟩ ⟨b₂, hb2L3⟩ (fun h => hb12 (Subtype.mk.inj h)) (card_pos.mp (Nat.pos_of_ne_zero hne)) hc12
        omega
      · rw [if_neg h8]; omega
    rw [← hOut_card]
    calc OutT.card ≤ (Finset.univ \ (b₁ ∪ b₂)).card := card_le_card hsub
      _ = 13 - (b₁ ∪ b₂).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      _ ≤ k6OutCap p := by omega
  -- Prove k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7 = true!
  have hvalid : k6TupleValid p n0 n1 n2 n3 n4 n5 n6 n7 = true := by
    dsimp only [k6TupleValid]
    rw [hprofL3]
    have hTpos : 1 ≤ T.card := card_pos.mpr ⟨s, hsT⟩
    have hTle13 : T.card ≤ 13 := (card_le_univ T).trans (by simp)
    have hTb : (Nat.beq (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) 0 || Nat.blt 13 (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)) = false := by
      have b1 : Nat.beq (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) 0 = false := by cases h : Nat.beq _ 0; rfl; have := Nat.eq_of_beq_eq_true h; omega
      have b2 : Nat.blt 13 (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) = false := by cases h : Nat.blt 13 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
      simp [b1, b2]
    rw [if_neg (by simp [hTb])]
    -- Bounds n5 ≤ max1 and n3 + n4 ≤ max2 via ind3free_block_deg_ge_any!
    have hsz2_cnt : (Finset.univ.filter fun c : Fin 6 => 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card).card = L3.card - 6 := by
      have hsum : ∑ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card = L3.card := by
        rw [← card_biUnion]
        · congr 1; ext b; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun ⟨_, hb, _⟩ => hb, fun hb => ⟨c3 ⟨b, hb⟩, hb, hb, rfl⟩⟩
        · intro a _ b _ hab; exact disjoint_left.mpr fun x h1 h2 =>
            hab ((mem_filter.mp h1).2.choose_spec.symm.trans (mem_filter.mp h2).2.choose_spec)
      have h1 : ∑ c : Fin 6, (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card =
          6 + (Finset.univ.filter fun c : Fin 6 => 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card).card := by
        calc _ = ∑ c : Fin 6, (1 + if 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card then 1 else 0) :=
              sum_congr rfl fun c _ => by have a := hc3_ge1 c; have b := hc3_le2 c; split_ifs <;> omega
          _ = 6 + _ := by rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, ← sum_filter, sum_const, smul_eq_mul, mul_one]
      omega
    have hmax_of_b4 : ∀ (B : (Finset (Fin 13))) (hBL3 : B ∈ L3) (hBc : B.card = 4),
        let req := L3.card - 1 - (if Nat.beq (k6ProfW p (c3 ⟨B, hBL3⟩).1) 4 then 5 else 6)
        (B.filter fun v => d3 v = 1).card ≤ 4 - (req + 3) / 4 := fun B hBL3 hBc => by
      have hdeg := ind3free_block_deg_ge_any L3 hInd3Free c3 hc3 B hBL3
      have hreq_le : L3.card - 1 - (if Nat.beq (k6ProfW p (c3 ⟨B, hBL3⟩).1) 4 then 5 else 6) ≤
          (Finset.univ.filter fun c : Fin 6 => c ≠ c3 ⟨B, hBL3⟩ ∧
            2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card).card := by
        let S2 := Finset.univ.filter fun c : Fin 6 => 2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card
        have heq_er : (Finset.univ.filter fun c : Fin 6 => c ≠ c3 ⟨B, hBL3⟩ ∧
            2 ≤ (L3.filter fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c).card) = S2.erase (c3 ⟨B, hBL3⟩) := by
          ext c; simp only [S2, mem_filter, mem_erase, mem_univ, true_and]
        rw [heq_er]
        by_cases hw4 : Nat.beq (k6ProfW p (c3 ⟨B, hBL3⟩).1) 4 = true
        · rw [if_pos hw4]
          have h4 := Nat.eq_of_beq_eq_true hw4
          have hnot : c3 ⟨B, hBL3⟩ ∉ S2 := fun hm => by
            have h2 := (mem_filter.mp hm).2
            have hwc := hw (c3 ⟨B, hBL3⟩); rw [colorSupp_card_eq_sum c3 hc3] at hwc
            have hge6 : 6 ≤ ∑ b ∈ L3.filter (fun b => ∃ hb : b ∈ L3, c3 ⟨b, hb⟩ = c3 ⟨B, hBL3⟩), b.card := by
              calc 6 = 3 * 2 := by decide
                _ ≤ 3 * _ := Nat.mul_le_mul_left 3 h2
                _ = ∑ _b ∈ _, 3 := by rw [sum_const, smul_eq_mul, mul_comm]
                _ ≤ _ := sum_le_sum fun b hb => (mem_filter.mp (mem_filter.mp hb).1).2
            omega
          rw [erase_eq_of_notMem hnot, hsz2_cnt]; omega
        · rw [if_neg hw4]
          have hle : S2.card - 1 ≤ (S2.erase (c3 ⟨B, hBL3⟩)).card := by
            by_cases hm : c3 ⟨B, hBL3⟩ ∈ S2
            · rw [card_erase_of_mem hm]
            · rw [erase_eq_of_notMem hm]; omega
          rw [hsz2_cnt] at hle; omega
      have hsum_le : ∑ v ∈ B, (d3 v - 1) ≤ 4 * (4 - (B.filter fun v => d3 v = 1).card) := by
        rw [← sum_filter_add_sum_filter_not B (fun v => d3 v = 1) (fun v => d3 v - 1)]
        have h0 : ∑ v ∈ B.filter (fun v => d3 v = 1), (d3 v - 1) = 0 :=
          sum_eq_zero fun v hv => by have := (mem_filter.mp hv).2; omega
        have hle4 : ∑ v ∈ B.filter (fun v => ¬ d3 v = 1), (d3 v - 1) ≤
            4 * (B.filter fun v => ¬ d3 v = 1).card := by
          calc _ ≤ ∑ _v ∈ B.filter (fun v => ¬ d3 v = 1), 4 := sum_le_sum fun v _ => by have : d3 v ≤ 5 := hd3_le5 v; omega
            _ = 4 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
        have hpart := card_filter_add_card_filter_not (s := B) (p := fun v => d3 v = 1)
        omega
      have hcomb : L3.card - 1 - (if Nat.beq (k6ProfW p (c3 ⟨B, hBL3⟩).1) 4 then 5 else 6) ≤
          4 * (4 - (B.filter fun v => d3 v = 1).card) := (hreq_le.trans hdeg).trans hsum_le
      have hBfle4 : (B.filter fun v => d3 v = 1).card ≤ 4 := (card_filter_le _ _).trans hBc.le
      dsimp only; omega
    have hmax1 : n5 ≤ 4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB1 p)) 4 then 5 else 6)) + 3) / 4 := by
      have h := hmax_of_b4 b₁ hb1L3 hb1c
      have hcb1' : (c3 ⟨b₁, hb1L3⟩).1 = k6ProfCB1 p := hcb1
      dsimp only at h; rw [hcb1', ← hn5_eq] at h; exact h
    have hmax2 : n3 + n4 ≤ 4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB2 p)) 4 then 5 else 6)) + 3) / 4 := by
      have h := hmax_of_b4 b₂ hb2L3 hb2c
      have hcb2' : (c3 ⟨b₂, hb2L3⟩).1 = k6ProfCB2 p := hcb2
      dsimp only at h; rw [hcb2', ← hn34_eq] at h; exact h
    have hmb : (Nat.blt (4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB1 p)) 4 then 5 else 6)) + 3) / 4) n5 ||
        Nat.blt (4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB2 p)) 4 then 5 else 6)) + 3) / 4) (n3 + n4) ||
        Nat.blt n5 (n3 + n4)) = false := by
      have a1 : Nat.blt (4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB1 p)) 4 then 5 else 6)) + 3) / 4) n5 = false := by
        cases h : Nat.blt _ n5; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
      have a2 : Nat.blt (4 - ((L3.card - 1 - (if Nat.beq (k6ProfW p (k6ProfCB2 p)) 4 then 5 else 6)) + 3) / 4) (n3 + n4) = false := by
        cases h : Nat.blt _ (n3 + n4); rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
      have a3 : Nat.blt n5 (n3 + n4) = false := by cases h : Nat.blt n5 (n3 + n4); rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
      rw [a1, a2, a3]; rfl
    rw [if_neg (by rw [hmb]; exact Bool.false_ne_true)]
    -- d4T ≤ 8, pair counting, d3H, d4H!
    have hd4T_le8 : n3 + n4 + n5 ≤ 8 := by omega
    have hsum_d3T : ∑ v ∈ T, d3 v = n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7) := by
      have h1 : ∑ v ∈ T, d3 v = ∑ t : Fin 8, ∑ v ∈ T.filter (fun v => vType v = t), d3 v := by
        rw [← sum_biUnion]
        · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [h1, Fin.sum_univ_eight]
      have ht : ∀ t : Fin 8, ∑ v ∈ T.filter (fun v => vType v = t), d3 v =
          (T.filter fun v => vType v = t).card * k6VTypeD3 t.1 := fun t => by
        calc _ = ∑ _v ∈ T.filter (fun v => vType v = t), k6VTypeD3 t.1 :=
              sum_congr rfl fun v hv => by have := (hT_prop v (mem_filter.mp hv).1).2.1; rw [(mem_filter.mp hv).2] at this; exact this
          _ = _ := by rw [sum_const, smul_eq_mul]
      rw [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5, ht 6, ht 7]
      change n0 * 0 + n1 * 1 + n2 * 1 + n3 * 1 + n4 * 1 + n5 * 1 + n6 * 2 + n7 * 2 = _; omega
    have hsum_d4T : ∑ v ∈ T, d4 v = n3 + n4 + n5 := by
      have h1 : ∑ v ∈ T, d4 v = ∑ t : Fin 8, ∑ v ∈ T.filter (fun v => vType v = t), d4 v := by
        rw [← sum_biUnion]
        · congr 1; ext v; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
          exact ⟨fun hv => ⟨vType v, hv, rfl⟩, fun ⟨_, hv, _⟩ => hv⟩
        · intro a _ b _ hab; exact disjoint_left.mpr fun v h1 h2 => hab ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      rw [h1, Fin.sum_univ_eight]
      have ht : ∀ t : Fin 8, ∑ v ∈ T.filter (fun v => vType v = t), d4 v =
          (T.filter fun v => vType v = t).card * k6VTypeD4 t.1 := fun t => by
        calc _ = ∑ _v ∈ T.filter (fun v => vType v = t), k6VTypeD4 t.1 :=
              sum_congr rfl fun v hv => by have := (hT_prop v (mem_filter.mp hv).1).2.2.1; rw [(mem_filter.mp hv).2] at this; exact this
          _ = _ := by rw [sum_const, smul_eq_mul]
      rw [ht 0, ht 1, ht 2, ht 3, ht 4, ht 5, ht 6, ht 7]
      change n0 * 0 + n1 * 0 + n2 * 0 + n3 * 1 + n4 * 1 + n5 * 1 + n6 * 0 + n7 * 0 = _; omega
    have hpc := strengthened_pair_count L hlin b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 T
    have hH_card : (Finset.univ \ T).card = 13 - T.card := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hpen4_le : n5 * (n5 - 1) + (n3 + n4) * (n3 + n4 - 1) ≤
        ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) := by
      have hsub : ({b₁, b₂} : Finset (Finset (Fin 13))) ⊆ L3 := insert_subset hb1L3 (singleton_subset_iff.mpr hb2L3)
      have hle : ∑ b ∈ ({b₁, b₂} : Finset (Finset (Fin 13))), (b ∩ T).card * ((b ∩ T).card - 1) ≤
          ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hb12] at hle
      have h1 : n5 ≤ (b₁ ∩ T).card := card_le_card fun v hv =>
        mem_inter.mpr ⟨(hT_prop v (mem_filter.mp hv).1).2.2.2.2.1 (by rw [(mem_filter.mp hv).2]; rfl), (mem_filter.mp hv).1⟩
      have h2 : n3 + n4 ≤ (b₂ ∩ T).card := by
        have hdj : Disjoint (T.filter fun v => vType v = 3) (T.filter fun v => vType v = 4) :=
          disjoint_left.mpr fun v h1' h2' => by have e1 := (mem_filter.mp h1').2; have e2 := (mem_filter.mp h2').2; rw [e1] at e2; exact absurd e2 (by decide)
        dsimp only [n3, n4]; rw [← card_union_of_disjoint hdj]
        exact card_le_card fun v hv => by
          rcases mem_union.mp hv with h3' | h4'
          · exact mem_inter.mpr ⟨(hT_prop v (mem_filter.mp h3').1).2.2.2.2.2 (Or.inl (by rw [(mem_filter.mp h3').2]; rfl)), (mem_filter.mp h3').1⟩
          · exact mem_inter.mpr ⟨(hT_prop v (mem_filter.mp h4').1).2.2.2.2.2 (Or.inr (by rw [(mem_filter.mp h4').2]; rfl)), (mem_filter.mp h4').1⟩
      have m1 : n5 * (n5 - 1) ≤ (b₁ ∩ T).card * ((b₁ ∩ T).card - 1) := Nat.mul_le_mul h1 (Nat.sub_le_sub_right h1 1)
      have m2 : (n3 + n4) * (n3 + n4 - 1) ≤ (b₂ ∩ T).card * ((b₂ ∩ T).card - 1) := Nat.mul_le_mul h2 (Nat.sub_le_sub_right h2 1)
      omega
    have hsum_2d3d4 : ∑ v ∈ T, (2 * d3 v + d4 v) = 2 * (n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)) + (n3 + n4 + n5) := by
      rw [sum_add_distrib, ← mul_sum, hsum_d3T, hsum_d4T]
    have hpc_ineq : 6 * L3.card + 12 + (n5 * (n5 - 1) + (n3 + n4) * (n3 + n4 - 1)) ≤
        (13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)) * (13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) - 1) +
        2 * (2 * (n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)) + (n3 + n4 + n5)) := by
      have hpc' : 6 * L3.card + 12 + ∑ b ∈ L3, (b ∩ T).card * ((b ∩ T).card - 1) ≤
          (Finset.univ \ T).card * ((Finset.univ \ T).card - 1) + 2 * ∑ v ∈ T, (2 * d3 v + d4 v) := hpc
      rw [hH_card, hT_part, hsum_2d3d4] at hpc'; omega
    -- Total ∑ d3 = 3*|L3| + 2 and ∑ d4 = 8!
    have htot_d3 : ∑ v : Fin 13, d3 v = 3 * L3.card + 2 := by
      have hdbl : ∑ v : Fin 13, d3 v = ∑ b ∈ L3, b.card := by
        calc ∑ v : Fin 13, d3 v = ∑ v : Fin 13, ∑ b ∈ L3, if v ∈ b then 1 else 0 := sum_congr rfl fun v _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          _ = ∑ b ∈ L3, ∑ v : Fin 13, if v ∈ b then 1 else 0 := Finset.sum_comm
          _ = ∑ b ∈ L3, b.card := sum_congr rfl fun b _ => by rw [← sum_filter, sum_const, smul_eq_mul, mul_one]; congr 1; ext v; simp
      rw [hdbl]
      have h1 : ∀ b ∈ L3, b.card = 3 + (if b = b₁ then 1 else 0) + (if b = b₂ then 1 else 0) := fun b hb => by
        by_cases e1 : b = b₁; subst e1; rw [hb1c, if_pos rfl, if_neg hb12]
        by_cases e2 : b = b₂; subst e2; rw [hb2c, if_neg e1, if_pos rfl]
        have := (mem_filter.mp hb).2; have := hb3 b (mem_filter.mp hb).1 e1 e2; rw [if_neg e1, if_neg e2]; omega
      rw [sum_congr rfl h1, sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, mul_comm]; simp [hb1L3, hb2L3]
    have htot_d4 : ∑ v : Fin 13, d4 v = 8 := by
      rw [sum_congr rfl fun v _ => hd4_eq v, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      have e1 : (Finset.univ.filter fun v : Fin 13 => v ∈ b₁) = b₁ := by ext v; simp
      have e2 : (Finset.univ.filter fun v : Fin 13 => v ∈ b₂) = b₂ := by ext v; simp
      rw [e1, e2, hb1c, hb2c]
    have hsum_d3H : ∑ v ∈ Finset.univ \ T, d3 v + (n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)) = 3 * L3.card + 2 := by
      rw [← hsum_d3T, sum_sdiff (subset_univ T), htot_d3]
    have hsum_d4H : ∑ v ∈ Finset.univ \ T, d4 v + (n3 + n4 + n5) = 8 := by
      rw [← hsum_d4T, sum_sdiff (subset_univ T), htot_d4]
    have hb_d4T : Nat.blt 8 (n3 + n4 + n5) = false := by cases h : Nat.blt 8 _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have hb_pc : Nat.blt ((13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)) * (13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) - 1) +
        2 * (2 * (n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)) + (n3 + n4 + n5)))
        (6 * L3.card + 12 + (n5 * (n5 - 1) + (n3 + n4) * (n3 + n4 - 1))) = false := by
      cases h : Nat.blt _ _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    have hb_d3T : Nat.blt (3 * L3.card + 2) (n1 + n2 + n3 + n4 + n5 + 2 * (n6 + n7)) = false := by
      cases h : Nat.blt _ _; rfl; have := (Iff.of_eq Nat.blt_eq).mp h; omega
    rw [if_neg (by simp [hb_d4T]), if_neg (by simp [hb_pc]), if_neg (by simp [hb_d3T])]
    -- Final 4 checks on d3H and d4H!
    have hd3H_le5H : ∑ v ∈ Finset.univ \ T, d3 v ≤ 5 * (Finset.univ \ T).card := by
      calc _ ≤ ∑ _v ∈ Finset.univ \ T, 5 := sum_le_sum fun v _ => hd3_le5 v
        _ = 5 * _ := by rw [sum_const, smul_eq_mul, mul_comm]
    have h2d3H_le := two_mul_sum_d3_le L hlin L3 (filter_subset _ _) (Finset.univ \ T)
    have hd4H_le : ∑ v ∈ Finset.univ \ T, d4 v ≤ (Finset.univ \ T).card + 1 := by
      rw [sum_congr rfl fun v _ => hd4_eq v, sum_add_distrib, ← sum_filter, ← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      have e1 : ((Finset.univ \ T).filter fun v => v ∈ b₁) = (Finset.univ \ T) ∩ b₁ := by ext v; simp [mem_inter]
      have e2 : ((Finset.univ \ T).filter fun v => v ∈ b₂) = (Finset.univ \ T) ∩ b₂ := by ext v; simp [mem_inter]
      rw [e1, e2, ← card_union_add_card_inter]
      have hu : ((Finset.univ \ T) ∩ b₁) ∪ ((Finset.univ \ T) ∩ b₂) ⊆ Finset.univ \ T := union_subset inter_subset_left inter_subset_left
      have hi : ((Finset.univ \ T) ∩ b₁) ∩ ((Finset.univ \ T) ∩ b₂) ⊆ b₁ ∩ b₂ := fun x hx =>
        mem_inter.mpr ⟨(mem_inter.mp (mem_inter.mp hx).1).2, (mem_inter.mp (mem_inter.mp hx).2).2⟩
      have h1 := card_le_card hu; have h2 := (card_le_card hi).trans (hlin b₁ hb1L b₂ hb2L hb12)
      omega
    have h5H_le : 5 * (Finset.univ \ T).card ≤ 2 * ∑ v ∈ Finset.univ \ T, d3 v + ∑ v ∈ Finset.univ \ T, d4 v := by
      calc 5 * (Finset.univ \ T).card = ∑ _v ∈ Finset.univ \ T, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ Finset.univ \ T, (2 * d3 v + d4 v) := sum_le_sum fun v hv => by
            have hnv : v ∉ T := (mem_sdiff.mp hv).2
            have hle7 : d2 v ≤ 7 := by by_contra hgt; exact hnv (mem_filter.mpr ⟨mem_univ _, by omega⟩)
            have := hd_eq12 v; omega
        _ = 2 * ∑ v ∈ Finset.univ \ T, d3 v + ∑ v ∈ Finset.univ \ T, d4 v := by rw [sum_add_distrib, ← mul_sum]
    have hH_eq : (Finset.univ \ T).card = 13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) := by rw [hH_card, hT_part]
    rw [hH_eq] at hd3H_le5H h2d3H_le hd4H_le h5H_le
    have h2d3H_le' : 2 * ∑ v ∈ Finset.univ \ T, d3 v ≤ 2 * L3.card + (13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7)) * (13 - (n0 + n1 + n2 + n3 + n4 + n5 + n6 + n7) - 1) := h2d3H_le
    simp only [Bool.and_eq_true, Iff.of_eq Nat.ble_eq]
    refine ⟨⟨⟨by omega, by omega⟩, by omega⟩, by omega⟩
  -- Step 5: Branch on k6IsSpecial!
  have hnd_sQ : ∀ v ∈ insert s b₁, d2 v - need v ≤ 7 := fun v _ => by
    by_cases hvT : v ∈ T
    · obtain ⟨hd2, _, _, hnd, _, _⟩ := hT_prop v hvT
      rw [hd2, hnd]; generalize vType v = t; fin_cases t <;> decide
    · have hle7 : d2 v ≤ 7 := by by_contra hgt; exact hvT (mem_filter.mpr ⟨mem_univ _, by omega⟩)
      omega
  have hnd_oth : ∀ v : Fin 13, v ∉ insert s b₁ → 7 < d2 v → d2 v - need v ≤ 6 := fun v hnv hgt => by
    have hvT : v ∈ T := mem_filter.mpr ⟨mem_univ _, hgt⟩
    have hns : v ≠ s := fun h => hnv (h ▸ mem_insert_self _ _)
    have hnb1 : v ∉ b₁ := fun h => hnv (mem_insert_of_mem h)
    obtain ⟨hd2, _, _, hnd, _, _⟩ := hT_prop v hvT
    rw [hd2, hnd]
    have h136 : vType v = 1 ∨ vType v = 3 ∨ vType v = 6 := by
      dsimp only [vType]; rw [if_neg hns, if_neg hnb1]; split_ifs <;> simp
    rcases h136 with h | h | h <;> (rw [h]; decide)
  by_cases hspec : k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 = true
  · dsimp only [k6IsSpecial] at hspec
    simp only [Bool.or_eq_true, Bool.and_eq_true] at hspec
    rcases hspec with (((hsp1 | hsp2) | hsp4) | hsp3)
    · -- Special Case 1
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp1, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hsp1
      have ep : p = 1 := Nat.eq_of_beq_eq_true hp1
      have e0 : n0 = 1 := Nat.eq_of_beq_eq_true a0
      have e1 : n1 = 3 := Nat.eq_of_beq_eq_true a1
      have e2 : n2 = 0 := Nat.eq_of_beq_eq_true a2
      have e3 : n3 = 0 := Nat.eq_of_beq_eq_true a3
      have e4 : n4 = 0 := Nat.eq_of_beq_eq_true a4
      have e5 : n5 = 0 := Nat.eq_of_beq_eq_true a5
      have e6 : n6 = 0 := Nat.eq_of_beq_eq_true a6
      have e7 : n7 = 0 := Nat.eq_of_beq_eq_true a7
      subst ep
      exact k6_close_spec1 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
        L3 rfl hprofL3.symm c3 hc3 hc3_le2 hw s T need vType hnd_sQ hnd_oth
        (fun v hv => if_neg hv) (fun v hv => let h := hT_prop v hv; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
        e0 e1 (by omega)
    · -- Special Case 2
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp7, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hsp2
      have ep : p = 7 := Nat.eq_of_beq_eq_true hp7
      have e0 : n0 = 0 := Nat.eq_of_beq_eq_true a0
      have e1 : n1 = 4 := Nat.eq_of_beq_eq_true a1
      have e2 : n2 = 1 := Nat.eq_of_beq_eq_true a2
      have e3 : n3 = 0 := Nat.eq_of_beq_eq_true a3
      have e4 : n4 = 0 := Nat.eq_of_beq_eq_true a4
      have e5 : n5 = 0 := Nat.eq_of_beq_eq_true a5
      have e6 : n6 = 0 := Nat.eq_of_beq_eq_true a6
      have e7 : n7 = 0 := Nat.eq_of_beq_eq_true a7
      subst ep
      have hall12 : ∀ v ∈ T, vType v = 1 ∨ vType v = 2 := fun v hv => by
        have hpos : 0 < (T.filter fun u => vType u = vType v).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
        match h : vType v with
        | ⟨1, _⟩ => exact Or.inl rfl
        | ⟨2, _⟩ => exact Or.inr rfl
        | ⟨0, _⟩ => rw [h] at hpos; change 0 < n0 at hpos; omega
        | ⟨3, _⟩ => rw [h] at hpos; change 0 < n3 at hpos; omega
        | ⟨4, _⟩ => rw [h] at hpos; change 0 < n4 at hpos; omega
        | ⟨5, _⟩ => rw [h] at hpos; change 0 < n5 at hpos; omega
        | ⟨6, _⟩ => rw [h] at hpos; change 0 < n6 at hpos; omega
        | ⟨7, _⟩ => rw [h] at hpos; change 0 < n7 at hpos; omega
      exact k6_close_spec2 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
        L3 rfl c3 hc3 hc3_le2 hw T (by omega)
        (fun v hv => by by_contra hgt; exact hv (mem_filter.mpr ⟨mem_univ _, by change 7 < d2 v; dsimp only [d2]; omega⟩))
        (fun v hv => by have h := hT_prop v hv; rcases hall12 v hv with ht | ht <;> (rw [ht] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩))
    · -- Special Case 4
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp12, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hsp4
      have ep : p = 12 := Nat.eq_of_beq_eq_true hp12
      have e0 : n0 = 0 := Nat.eq_of_beq_eq_true a0
      have e1 : n1 = 3 := Nat.eq_of_beq_eq_true a1
      have e2 : n2 = 1 := Nat.eq_of_beq_eq_true a2
      have e3 : n3 = 1 := Nat.eq_of_beq_eq_true a3
      have e4 : n4 = 0 := Nat.eq_of_beq_eq_true a4
      have e5 : n5 = 1 := Nat.eq_of_beq_eq_true a5
      have e6 : n6 = 1 := Nat.eq_of_beq_eq_true a6
      have e7 : n7 = 0 := Nat.eq_of_beq_eq_true a7
      subst ep
      exact k6_close_spec4 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
        L3 rfl hprofL3.symm c3 hc3 hc3_le2 hw hb1L3 hb2L3 hcb1 hcb2 T vType
        (fun v hv => by by_contra hgt; exact hv (mem_filter.mpr ⟨mem_univ _, by change 7 < d2 v; dsimp only [d2]; omega⟩))
        (fun v hv => let h := hT_prop v hv; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩)
        e1 e2 e3 e5 e6 (by omega)
    · -- Special Case 3
      obtain ⟨⟨⟨⟨⟨⟨⟨⟨hp12, a0⟩, a1⟩, a2⟩, a3⟩, a4⟩, a5⟩, a6⟩, a7⟩ := hsp3
      have hplo : 12 ≤ p := Nat.le_of_ble_eq_true hp12
      have e0 : n0 = 0 := Nat.eq_of_beq_eq_true a0
      have e1 : n1 = 5 := Nat.eq_of_beq_eq_true a1
      have e2 : n2 = 1 := Nat.eq_of_beq_eq_true a2
      have e3 : n3 = 0 := Nat.eq_of_beq_eq_true a3
      have e4 : n4 = 0 := Nat.eq_of_beq_eq_true a4
      have e5 : n5 = 0 := Nat.eq_of_beq_eq_true a5
      have e6 : n6 = 0 := Nat.eq_of_beq_eq_true a6
      have e7 : n7 = 0 := Nat.eq_of_beq_eq_true a7
      have hL3_9 : L3.card = 9 := by
        rw [← hprofL3]; have : p = 12 ∨ p = 13 ∨ p = 14 ∨ p = 15 := by omega
        rcases this with rfl | rfl | rfl | rfl <;> rfl
      have hall12 : ∀ v ∈ T, vType v = 1 ∨ vType v = 2 := fun v hv => by
        have hpos : 0 < (T.filter fun u => vType u = vType v).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, rfl⟩⟩
        match h : vType v with
        | ⟨1, _⟩ => exact Or.inl rfl
        | ⟨2, _⟩ => exact Or.inr rfl
        | ⟨0, _⟩ => rw [h] at hpos; change 0 < n0 at hpos; omega
        | ⟨3, _⟩ => rw [h] at hpos; change 0 < n3 at hpos; omega
        | ⟨4, _⟩ => rw [h] at hpos; change 0 < n4 at hpos; omega
        | ⟨5, _⟩ => rw [h] at hpos; change 0 < n5 at hpos; omega
        | ⟨6, _⟩ => rw [h] at hpos; change 0 < n6 at hpos; omega
        | ⟨7, _⟩ => rw [h] at hpos; change 0 < n7 at hpos; omega
      exact k6_close_spec3 L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
        p hplo hp L3 rfl hL3_9 c3 hc3 hc3_le2 hw T (by omega)
        (fun v hv => by by_contra hgt; exact hv (mem_filter.mpr ⟨mem_univ _, by change 7 < d2 v; dsimp only [d2]; omega⟩))
        (fun v hv => by have h := hT_prop v hv; rcases hall12 v hv with ht | ht <;> (rw [ht] at h; exact ⟨h.1, h.2.1, h.2.2.1⟩))
  · -- Non-special: call master LP closer k6_close_via_lp!
    have hnotSpec : k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7 = false := by
      cases h : k6IsSpecial p n0 n1 n2 n3 n4 n5 n6 n7; rfl; exact absurd h hspec
    exact k6_close_via_lp L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3 hMcore hInd3Free
      p hp L3 rfl c3 hc3 hc3_le2 hw hb1L3 hb2L3 hcb1 hcb2 s T need vType hnd_sQ hnd_oth
      (fun v hv => if_neg hv) hT_prop sid n0 n1 n2 n3 n4 n5 n6 n7 hsid_lt hn0_eq hn2_eq hn4_eq hn7_eq
      (fun t => by fin_cases t <;> rfl) hn5_lt5 (by omega) hn34_le_n5 hn3_ok (by omega) hn1_ok (by omega)
      hnotSpec hvalid

end E19K6

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro L L3 hsize hlin hcov hMcore hge9 _hle13 _hLlo _hLhi hW12 hex4 _hexD hleD hc6 hInd3Free
  rcases hex4 with ⟨b₁, hb1L, b₂, hb2L, hb12, hb1c, hb2c, hb3⟩
  rcases hc6 with ⟨c3, hc3⟩
  exact False.elim (E19K6.close_k6_ind3free L hsize hlin hcov b₁ b₂ hb1L hb2L hb12 hb1c hb2c hb3
    hge9 hW12 (fun v => (hleD v).trans (by omega)) hMcore hInd3Free c3 hc3)