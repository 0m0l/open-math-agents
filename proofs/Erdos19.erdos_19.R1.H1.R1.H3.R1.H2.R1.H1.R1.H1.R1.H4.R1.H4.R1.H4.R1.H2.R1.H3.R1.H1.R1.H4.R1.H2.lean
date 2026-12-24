import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H4.R1.H2` (Abstract `OptA` back-peeling for `|U| = 4`)
-/

open Finset BigOperators
open scoped Classical

namespace E19D6N4OptACases

/-- Abstract combinatorial context for `OptA` back-peeling on `Fin 6`. -/
structure OptACtx where
  P : Finset (Fin 13)
  s : Fin 13
  Out : Finset (Fin 13)
  dT : Fin 13 → ℕ
  q4 : Fin 13 → ℕ
  need6 : Fin 13 → ℕ
  bSc : Fin 6 → ℕ
  forb6 : Fin 13 → Finset (Fin 6)
  Sch : Fin 13 → Finset (Fin 6)
  hit6 : Fin 13 → Fin 6 → ℕ
  colOf : Fin 13 → Fin 6
  colB : Fin 13 → Option (Fin 6)
  hsP : s ∈ P
  hOut_sub : Out ⊆ P.erase s
  hOut_le2 : Out.card ≤ 2
  hOut_P5 : P.card ≤ 5 → Out.card ≤ 1
  hP_Out_le4 : (P \ Out).card ≤ 4
  hP_le6 : P.card ≤ 6
  hP4 : P.card = 4 → 1 ≤ ∑ v ∈ P, dT v
  hP5 : P.card = 5 → 3 ≤ ∑ v ∈ P, dT v ∧ 7 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v
  hP6 : P.card = 6 → 5 ≤ ∑ v ∈ P, dT v ∧ 1 ≤ ∑ v ∈ P, q4 v ∧ 12 ≤ 2 * (∑ v ∈ P, dT v) + ∑ v ∈ P, q4 v
  hd1 : ∀ v ∈ P, dT v ≤ 1
  hq_le : ∀ v ∈ P, q4 v ≤ dT v
  hOut_d1 : ∀ v ∈ Out, dT v = 1
  hOut_q0 : (Out.filter fun v => q4 v = 0).card ≤ 1
  hs_max : ∀ v ∈ P, 4 - 2 * dT v - q4 v ≤ 4 - 2 * dT s - q4 s
  hneed : ∀ v, need6 v =
    if v ∈ P then
      if v ∈ Out then 3 - q4 v
      else 4 - 2 * dT v - q4 v - if v = s then 1 else 0
    else 0
  hbSc_56 : ∀ c, bSc c = 5 ∨ bSc c = 6
  hB6_card : (univ.filter fun c => bSc c = 6).card = 2
  hSch_card : ∀ v, (Sch v).card = need6 v
  hSch_disj : ∀ v, Disjoint (Sch v) (forb6 v)
  hload_le8 : ∀ c, (P.filter fun v => c ∈ Sch v).card + bSc c ≤ 8
  hforb_eq : ∀ v ∈ P, forb6 v =
    match colB v with
    | none => {colOf v}
    | some cb => {colOf v, cb}
  hcolB_none : (P.filter fun v => dT v = 1 ∧ colB v = none).card ≤ 1 ∧
    ∀ v ∈ P, dT v = 1 → colB v = none → v ∈ Out ∧ q4 v = 0
  hcolB_some : ∀ v ∈ P, ∀ cb, colB v = some cb →
    dT v = 1 ∧ cb ≠ colOf v ∧ (q4 v = 1 ↔ bSc cb = 6)
  hstar_le2 : ∀ c, (P.filter fun v => colOf v = c).card ≤ 2
  hblk_le : ∀ c, (P.filter fun v => colB v = some c).card ≤ bSc c - 2
  hlin_col : ∀ v1 ∈ P, ∀ v2 ∈ P, v1 ≠ v2 → ∀ cb,
    colB v1 = some cb → colB v2 = some cb → colOf v1 ≠ colOf v2
  hhit_01 : ∀ v c, hit6 v c ≤ 1
  hhit_dT : ∀ v c, hit6 v c = 1 → dT v = 1 ∧ c ∉ forb6 v
  hhit_lb : ∀ v ∈ P, 2 * dT v + q4 v ≤ (univ.filter fun c => hit6 v c = 1).card
  hS0 : ∀ v ∈ P, ∀ c1 ∈ Sch v, ∀ c2, c2 ∉ Sch v → c2 ∉ forb6 v →
    (P.filter fun u => c1 ∈ Sch u).card + bSc c1 ≤
      (P.filter fun u => c2 ∈ Sch u).card + bSc c2 + 1
  hS1 : ∀ v ∈ P, v ≠ s → ∀ c1 ∈ Sch v, hit6 v c1 = 0 →
    ∀ c2, c2 ∉ Sch v → hit6 v c2 = 1 →
    (P.filter fun u => c1 ∈ Sch u).card + bSc c1 ≤
      (P.filter fun u => c2 ∈ Sch u).card + bSc c2
  hS6 : ∀ v1 ∈ Out, ∀ v2 ∈ Out, v1 ≠ v2 → ∀ c1 ∈ Sch v1, c1 ∈ Sch v2 →
    ∀ c2, c2 ∉ Sch v1 → c2 ∉ Sch v2 → c2 ∉ forb6 v1 → hit6 v1 c1 ≤ hit6 v1 c2 →
    (P.filter fun u => c1 ∈ Sch u).card + bSc c1 ≤
      (P.filter fun u => c2 ∈ Sch u).card + bSc c2
  hS_s : ∀ v ∈ P, v ≠ s → ∀ c1 ∈ Sch v, hit6 v c1 = 0 →
    ∀ c2 ∈ Sch s, c2 ∉ Sch v → hit6 v c2 = 1 →
    c1 ∈ Sch s ∨ c1 ∈ forb6 s
  hS_out : ∀ v ∈ Out, ∀ w ∈ P \ Out, ∀ c1 ∈ Sch v, hit6 v c1 = 0 →
    ∀ c2 ∈ Sch w, c2 ∉ Sch v → hit6 v c2 = 1 →
    c1 ∈ Sch w ∨ c1 ∈ forb6 w


namespace OptACtx

variable (C : OptACtx)

def A (c : Fin 6) : Finset (Fin 13) := C.P.filter fun v => c ∈ C.Sch v

def load (c : Fin 6) : ℕ := (C.A c).card + C.bSc c

def sc (U : Finset (Fin 6)) (c : Fin 6) (v : Fin 13) : ℕ :=
  10 - 2 * C.dT v - C.q4 v - C.bSc c + C.hit6 v c -
    min ((U.erase c).filter fun p => p ∉ C.forb6 v).card ((C.Sch v ∩ U).card - 1)

def Fails (U : Finset (Fin 6)) (c : Fin 6) : Prop :=
  ∃ b : ℕ, b + 1 ≤ ((C.A c).filter fun v => C.sc U c v ≤ b).card

def Bad0 (U : Finset (Fin 6)) (c : Fin 6) : Prop :=
  if C.bSc c = 6 then
    ∃ v ∈ C.Out, c ∈ C.Sch v ∧ C.hit6 v c = 0 ∧ C.Sch v ⊆ U ∧ (U.card = 2 → C.q4 v = 1)
  else
    C.Out.card = 2 ∧ ∀ v ∈ C.Out, c ∈ C.Sch v ∧ C.hit6 v c = 0 ∧ C.Sch v ⊆ U ∧ (U.card = 2 → C.q4 v = 1)

def Full8 (U : Finset (Fin 6)) (c : Fin 6) : Prop :=
  C.load c = 8 ∧ C.s ∉ C.A c ∧
    ∀ v ∈ C.A c \ C.Out, C.hit6 v c = 0 ∧ C.Sch v ⊆ U ∧ (U.card = 2 → C.dT v = 1)

lemma bSc_ge5 (c : Fin 6) : 5 ≤ C.bSc c := by rcases C.hbSc_56 c with h | h <;> omega
lemma bSc_le6 (c : Fin 6) : C.bSc c ≤ 6 := by rcases C.hbSc_56 c with h | h <;> omega
lemma load_le8 (c : Fin 6) : C.load c ≤ 8 := C.hload_le8 c
lemma load_ge_bSc (c : Fin 6) : C.bSc c ≤ C.load c := Nat.le_add_left _ _
lemma Out_sub_P : C.Out ⊆ C.P := C.hOut_sub.trans (erase_subset _ _)
lemma s_notMem_Out : C.s ∉ C.Out := fun h => (mem_erase.mp (C.hOut_sub h)).1 rfl

lemma sum_bSc : ∑ c : Fin 6, C.bSc c = 32 := by
  have h1 : ∀ c : Fin 6, C.bSc c = 5 + if C.bSc c = 6 then 1 else 0 := fun c => by
    rcases C.hbSc_56 c with h | h <;> simp [h]
  calc ∑ c : Fin 6, C.bSc c = ∑ c : Fin 6, (5 + if C.bSc c = 6 then 1 else 0) := sum_congr rfl fun c _ => h1 c
    _ = ∑ _c : Fin 6, 5 + (univ.filter fun c : Fin 6 => C.bSc c = 6).card := by rw [sum_add_distrib, ← card_filter]
    _ = 32 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, C.hB6_card]

lemma sum_A_eq_sum_need : ∑ c : Fin 6, (C.A c).card = ∑ v ∈ C.P, C.need6 v := by
  calc ∑ c : Fin 6, (C.A c).card = ∑ v ∈ C.P, (univ.filter fun c : Fin 6 => c ∈ C.Sch v).card := by
        dsimp only [A]; simp_rw [card_filter]; exact sum_comm
    _ = ∑ v ∈ C.P, C.need6 v := sum_congr rfl fun v _ => by
        rw [← C.hSch_card v]; congr 1; ext c; simp

lemma sum_load_eq : ∑ c : Fin 6, C.load c = 32 + ∑ v ∈ C.P, C.need6 v := by
  dsimp only [load]; rw [sum_add_distrib, C.sum_A_eq_sum_need, C.sum_bSc, add_comm]

lemma sum_need_eq :
    (∑ v ∈ C.P, C.need6 v) + (2 * (∑ v ∈ C.P, C.dT v) + ∑ v ∈ C.P, C.q4 v + 1) =
      4 * C.P.card + C.Out.card := by
  have hpt : ∀ v ∈ C.P, C.need6 v + (2 * C.dT v + C.q4 v + if v = C.s then 1 else 0) =
      4 + if v ∈ C.Out then 1 else 0 := fun v hv => by
    rw [C.hneed v, if_pos hv]
    have hd := C.hd1 v hv; have hq := C.hq_le v hv
    by_cases ho : v ∈ C.Out
    · have hnes : v ≠ C.s := fun e => C.s_notMem_Out (e ▸ ho)
      have hd1 := C.hOut_d1 v ho
      rw [if_pos ho, if_pos ho, if_neg hnes]; omega
    · rw [if_neg ho, if_neg ho]; split_ifs <;> omega
  have h := sum_congr rfl hpt
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, ← mul_sum, sum_add_distrib,
    sum_const, smul_eq_mul, mul_comm C.P.card 4] at h
  have hs1 : ∑ v ∈ C.P, (if v = C.s then 1 else 0) = 1 := by
    rw [sum_ite_eq' C.P C.s (fun _ => 1), if_pos C.hsP]
  have ho : ∑ v ∈ C.P, (if v ∈ C.Out then 1 else 0) = C.Out.card := by
    rw [← card_filter]
    have : C.P.filter (fun v => v ∈ C.Out) = C.Out := by
      ext v; simp only [mem_filter]; exact ⟨And.right, fun hv => ⟨C.Out_sub_P hv, hv⟩⟩
    rw [this]
  rw [hs1, ho] at h; exact h

lemma sum_dT_ge_Out : C.Out.card ≤ ∑ v ∈ C.P, C.dT v := by
  calc C.Out.card = ∑ _v ∈ C.Out, 1 := by rw [sum_const, smul_eq_mul, mul_one]
    _ = ∑ v ∈ C.Out, C.dT v := sum_congr rfl fun v hv => (C.hOut_d1 v hv).symm
    _ ≤ ∑ v ∈ C.P, C.dT v := sum_le_sum_of_subset C.Out_sub_P

lemma sum_q4_ge_of_Out2 (h2 : C.Out.card = 2) : 1 ≤ ∑ v ∈ C.P, C.q4 v := by
  have hex : ∃ v ∈ C.Out, C.q4 v ≠ 0 := by
    by_contra hall; push Not at hall
    have hfilt : C.Out.filter (fun v => C.q4 v = 0) = C.Out := filter_true_of_mem hall
    have hq0 := C.hOut_q0; rw [hfilt, h2] at hq0; omega
  obtain ⟨v, hv, hvq⟩ := hex
  have hle : C.q4 v ≤ ∑ u ∈ C.P, C.q4 u := single_le_sum (fun _ _ => Nat.zero_le _) (C.Out_sub_P hv)
  omega

lemma Out_eq2_of_P6 (hP6 : C.P.card = 6) : C.Out.card = 2 := by
  have hsd := card_sdiff_add_card_eq_card C.Out_sub_P
  have := C.hP_Out_le4; have := C.hOut_le2; omega

lemma P6_of_Out2 (h2 : C.Out.card = 2) : C.P.card = 6 := by
  by_contra hne
  have h5 : C.P.card ≤ 5 := by have := C.hP_le6; omega
  have := C.hOut_P5 h5; omega

lemma sum_load_le :
    (∑ c : Fin 6, C.load c ≤ 46) ∧
    (C.P.card = 6 → ∑ c : Fin 6, C.load c ≤ 45) ∧
    (C.Out.card = 0 → ∑ c : Fin 6, C.load c ≤ 45) := by
  have hL := C.sum_load_eq; have hN := C.sum_need_eq; have hO := C.sum_dT_ge_Out
  refine ⟨?_, ?_, ?_⟩
  · have hP := C.hP_le6
    by_cases h6 : C.P.card = 6
    · obtain ⟨_, _, h12⟩ := C.hP6 h6; have := C.hOut_le2; omega
    · by_cases h5 : C.P.card = 5
      · obtain ⟨_, h7⟩ := C.hP5 h5; have := C.hOut_P5 (by omega); omega
      · by_cases h4 : C.P.card = 4
        · have := C.hP4 h4; have := C.hOut_P5 (by omega); omega
        · have := C.hOut_P5 (by omega); omega
  · intro h6; obtain ⟨_, _, h12⟩ := C.hP6 h6; have := C.hOut_le2; omega
  · intro h0
    have hP := C.hP_le6
    by_cases h6 : C.P.card = 6
    · have := C.Out_eq2_of_P6 h6; omega
    · by_cases h5 : C.P.card = 5
      · obtain ⟨_, h7⟩ := C.hP5 h5; omega
      · by_cases h4 : C.P.card = 4
        · have := C.hP4 h4; omega
        · omega

lemma need6_s_le2_sum_load (hs2 : C.need6 C.s ≤ 2) :
    (∀ v ∈ C.P, C.dT v = 1) ∧
    (∑ c : Fin 6, C.load c ≤ 44) ∧
    (C.P.card ≤ 5 → ∑ c : Fin 6, C.load c ≤ 42) := by
  have hsd1 : C.dT C.s = 1 := by
    rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hs2
    have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
  have hall : ∀ v ∈ C.P, C.dT v = 1 := fun v hv => by
    have hle := C.hs_max v hv; have hd := C.hd1 v hv; have hq := C.hq_le v hv
    have hqs := C.hq_le C.s C.hsP; omega
  have hsum_dT : ∑ v ∈ C.P, C.dT v = C.P.card := by
    calc ∑ v ∈ C.P, C.dT v = ∑ _v ∈ C.P, 1 := sum_congr rfl hall
      _ = C.P.card := by rw [sum_const, smul_eq_mul, mul_one]
  have hL := C.sum_load_eq; have hN := C.sum_need_eq; rw [hsum_dT] at hN
  refine ⟨hall, ?_, ?_⟩
  · by_cases h6 : C.P.card = 6
    · have h2 := C.Out_eq2_of_P6 h6; have hq := C.sum_q4_ge_of_Out2 h2; omega
    · have h5 : C.P.card ≤ 5 := by have := C.hP_le6; omega
      have := C.hOut_P5 h5; omega
  · intro h5; have := C.hOut_P5 h5; omega

lemma forb6_card_of_q4 (v : Fin 13) (hv : v ∈ C.P) (hq : C.q4 v = 1) :
    (C.forb6 v).card = 2 := by
  have hd : C.dT v = 1 := by have := C.hd1 v hv; have := C.hq_le v hv; omega
  rw [C.hforb_eq v hv]
  cases hcb : C.colB v with
  | none => exfalso; have := (C.hcolB_none.2 v hv hd hcb).2; omega
  | some cb => exact card_pair (C.hcolB_some v hv cb hcb).2.1.symm

lemma unique_zero_hit_of_q4 (v : Fin 13) (hv : v ∈ C.P) (hq : C.q4 v = 1) :
    ((univ \ C.forb6 v).filter fun c => C.hit6 v c = 0).card ≤ 1 := by
  have hd : C.dT v = 1 := by have := C.hd1 v hv; have := C.hq_le v hv; omega
  have hfc := C.forb6_card_of_q4 v hv hq
  have hhlb := C.hhit_lb v hv
  have hsub : (univ.filter fun c => C.hit6 v c = 1) ⊆ univ \ C.forb6 v := fun c hc =>
    mem_sdiff.mpr ⟨mem_univ c, (C.hhit_dT v c (mem_filter.mp hc).2).2⟩
  have hdj : Disjoint ((univ \ C.forb6 v).filter fun c => C.hit6 v c = 0)
      (univ.filter fun c => C.hit6 v c = 1) :=
    disjoint_left.mpr fun c h1 h2 => by have := (mem_filter.mp h1).2; have := (mem_filter.mp h2).2; omega
  have hun : ((univ \ C.forb6 v).filter fun c => C.hit6 v c = 0) ∪ (univ.filter fun c => C.hit6 v c = 1) ⊆
      univ \ C.forb6 v := union_subset (filter_subset _ _) hsub
  have hle := card_le_card hun
  rw [card_union_of_disjoint hdj, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin] at hle
  omega

lemma zero_hit_eq_of_q4 (v : Fin 13) (hv : v ∈ C.P) (hq : C.q4 v = 1)
    {c1 c2 : Fin 6} (h1 : c1 ∈ C.Sch v) (hz1 : C.hit6 v c1 = 0)
    (h2 : c2 ∈ C.Sch v) (hz2 : C.hit6 v c2 = 0) : c1 = c2 := by
  have hle := C.unique_zero_hit_of_q4 v hv hq
  by_contra hne
  have hsub : ({c1, c2} : Finset (Fin 6)) ⊆ (univ \ C.forb6 v).filter fun c => C.hit6 v c = 0 := by
    intro c hc; rcases mem_insert.mp hc with rfl | hc'
    · exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (C.hSch_disj v) h1⟩, hz1⟩
    · rw [mem_singleton.mp hc']
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, disjoint_left.mp (C.hSch_disj v) h2⟩, hz2⟩
  have := card_le_card hsub; rw [card_pair hne] at this; omega

lemma sc_lb_s (U : Finset (Fin 6)) (c : Fin 6) (hsA : C.s ∈ C.A c) : 8 - C.bSc c ≤ C.sc U c C.s := by
  dsimp only [sc]
  have hs1 : 1 ≤ C.need6 C.s := by rw [← C.hSch_card C.s]; exact card_pos.mpr ⟨c, (mem_filter.mp hsA).2⟩
  have h1 : (C.Sch C.s ∩ U).card ≤ C.need6 C.s := by rw [← C.hSch_card C.s]; exact card_le_card inter_subset_left
  have h2 : min ((U.erase c).filter fun p => p ∉ C.forb6 C.s).card ((C.Sch C.s ∩ U).card - 1) ≤ C.need6 C.s - 1 :=
    (min_le_right _ _).trans (Nat.sub_le_sub_right h1 1)
  have hn := C.hneed C.s; rw [if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hn
  have hd := C.hd1 C.s C.hsP; have hq := C.hq_le C.s C.hsP; have hb := C.bSc_le6 c
  omega

lemma sc_lb_mid (U : Finset (Fin 6)) (c : Fin 6) (hcU : c ∈ U) (v : Fin 13) (hvA : v ∈ C.A c)
    (hvno : v ∉ C.Out) (hvnes : v ≠ C.s) :
    7 - C.bSc c + C.hit6 v c + (C.need6 v - (C.Sch v ∩ U).card) ≤ C.sc U c v := by
  dsimp only [sc]
  have hv := (mem_filter.mp hvA).1; have hcS := (mem_filter.mp hvA).2
  have hpos : 1 ≤ (C.Sch v ∩ U).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨hcS, hcU⟩⟩
  have h1 : (C.Sch v ∩ U).card ≤ C.need6 v := by rw [← C.hSch_card v]; exact card_le_card inter_subset_left
  have h2 : min ((U.erase c).filter fun p => p ∉ C.forb6 v).card ((C.Sch v ∩ U).card - 1) ≤ (C.Sch v ∩ U).card - 1 :=
    min_le_right _ _
  have hn := C.hneed v; rw [if_pos hv, if_neg hvno, if_neg hvnes, Nat.sub_zero] at hn
  have hd := C.hd1 v hv; have hq := C.hq_le v hv; have hb := C.bSc_le6 c
  omega

lemma sc_lb_out (U : Finset (Fin 6)) (c : Fin 6) (hcU : c ∈ U) (v : Fin 13) (hvA : v ∈ C.A c) (hvo : v ∈ C.Out) :
    6 - C.bSc c + C.hit6 v c + (C.need6 v - (C.Sch v ∩ U).card) ≤ C.sc U c v := by
  dsimp only [sc]
  have hv := C.Out_sub_P hvo; have hd := C.hOut_d1 v hvo; have hq := C.hq_le v hv
  have hpos : 1 ≤ (C.Sch v ∩ U).card := card_pos.mpr ⟨c, mem_inter.mpr ⟨(mem_filter.mp hvA).2, hcU⟩⟩
  have h1 : (C.Sch v ∩ U).card ≤ C.need6 v := by rw [← C.hSch_card v]; exact card_le_card inter_subset_left
  have h2 : min ((U.erase c).filter fun p => p ∉ C.forb6 v).card ((C.Sch v ∩ U).card - 1) ≤ (C.Sch v ∩ U).card - 1 :=
    min_le_right _ _
  have hn := C.hneed v; rw [if_pos hv, if_pos hvo] at hn
  have hb := C.bSc_le6 c
  omega

lemma sc_lb_u2 (U : Finset (Fin 6)) (hU2 : U.card = 2) (c : Fin 6) (hcU : c ∈ U) (v : Fin 13) (hv : v ∈ C.P) :
    9 - 2 * C.dT v - C.q4 v - C.bSc c + C.hit6 v c ≤ C.sc U c v := by
  dsimp only [sc]
  have h1 : ((U.erase c).filter fun p => p ∉ C.forb6 v).card ≤ 1 :=
    (card_le_card (filter_subset _ _)).trans (by rw [card_erase_of_mem hcU, hU2])
  have h2 : min ((U.erase c).filter fun p => p ∉ C.forb6 v).card ((C.Sch v ∩ U).card - 1) ≤ 1 :=
    (min_le_left _ _).trans h1
  have hd := C.hd1 v hv; have hq := C.hq_le v hv; have hb := C.bSc_le6 c
  omega

lemma fails_imp (U : Finset (Fin 6)) (_hU2 : 2 ≤ U.card) (c : Fin 6) (hcU : c ∈ U)
    (hf : C.Fails U c) : C.Bad0 U c ∨ C.Full8 U c := by
  obtain ⟨b, hb⟩ := hf
  have hAc_le : (C.A c).card ≤ 8 - C.bSc c := by have := C.load_le8 c; dsimp only [load] at this; omega
  have hb_le : b + 1 ≤ (C.A c).card := hb.trans (card_le_card (filter_subset _ _))
  rcases C.hbSc_56 c with h5 | h6
  · -- bSc c = 5: b ∈ {0, 1, 2}
    have hb2 : b ≤ 2 := by omega
    by_cases hb_eq2 : b = 2
    · right
      rw [hb_eq2] at hb
      have hAc3 : (C.A c).card = 3 := by omega
      have hld8 : C.load c = 8 := by dsimp only [load]; omega
      have hall2 : ∀ v ∈ C.A c, C.sc U c v ≤ 2 := fun v hv => by
        have heq : (C.A c).filter (fun u => C.sc U c u ≤ 2) = C.A c :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hm : v ∈ (C.A c).filter (fun u => C.sc U c u ≤ 2) := heq.symm ▸ hv
        exact (mem_filter.mp hm).2
      have hns : C.s ∉ C.A c := fun hs => by
        have h1 := hall2 C.s hs; have h2 := C.sc_lb_s U c hs; omega
      refine ⟨hld8, hns, fun v hv => ?_⟩
      have hvA := (mem_sdiff.mp hv).1; have hvno := (mem_sdiff.mp hv).2
      have hvP := (mem_filter.mp hvA).1; have hvnes : v ≠ C.s := fun e => hns (e ▸ hvA)
      have h1 := hall2 v hvA; have h2 := C.sc_lb_mid U c hcU v hvA hvno hvnes
      have hsub : C.Sch v ⊆ U := by
        have hle : (C.Sch v ∩ U).card ≤ (C.Sch v).card := card_le_card inter_subset_left
        rw [C.hSch_card v] at hle
        have heq : C.Sch v ∩ U = C.Sch v := eq_of_subset_of_card_le inter_subset_left (by rw [C.hSch_card v]; omega)
        exact fun p hp => (mem_inter.mp (heq.symm ▸ hp)).2
      refine ⟨by omega, hsub, fun hu2 => ?_⟩
      have h3 := C.sc_lb_u2 U hu2 c hcU v hvP; have hd := C.hd1 v hvP; have hq := C.hq_le v hvP; omega
    · left
      have hb_le1 : b ≤ 1 := by omega
      have hsub_Out : (C.A c).filter (fun v => C.sc U c v ≤ 1) ⊆ C.Out := fun v hv => by
        have hvA := (mem_filter.mp hv).1; have hsc1 := (mem_filter.mp hv).2
        by_contra hvno
        by_cases hes : v = C.s
        · subst hes; have := C.sc_lb_s U c hvA; omega
        · have := C.sc_lb_mid U c hcU v hvA hvno hes; omega
      have hcnt2 : 2 ≤ ((C.A c).filter fun v => C.sc U c v ≤ 1).card := by
        by_cases hb0 : b = 0
        · exfalso
          rw [hb0] at hb
          obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((C.A c).filter fun v => C.sc U c v ≤ 0).card)
          have hvA := (mem_filter.mp hv).1; have hsc0 := (mem_filter.mp hv).2
          by_cases hvo : v ∈ C.Out
          · have := C.sc_lb_out U c hcU v hvA hvo; omega
          · by_cases hes : v = C.s
            · subst hes; have := C.sc_lb_s U c hvA; omega
            · have := C.sc_lb_mid U c hcU v hvA hvo hes; omega
        · have hb1 : b = 1 := by omega
          rwa [hb1] at hb
      have hOut2 : C.Out.card = 2 := by have := card_le_card hsub_Out; have := C.hOut_le2; omega
      have heq_Out : (C.A c).filter (fun v => C.sc U c v ≤ 1) = C.Out :=
        eq_of_subset_of_card_le hsub_Out (by omega)
      dsimp only [Bad0]; rw [if_neg (by omega)]
      refine ⟨hOut2, fun v hvo => ?_⟩
      have hvm := mem_filter.mp (heq_Out.symm ▸ hvo)
      have hvA := hvm.1; have hsc1 := hvm.2
      have hlb := C.sc_lb_out U c hcU v hvA hvo
      have hsub : C.Sch v ⊆ U := by
        have heq : C.Sch v ∩ U = C.Sch v := eq_of_subset_of_card_le inter_subset_left (by rw [C.hSch_card v]; omega)
        exact fun p hp => (mem_inter.mp (heq.symm ▸ hp)).2
      refine ⟨(mem_filter.mp hvA).2, by omega, hsub, fun hu2 => ?_⟩
      have h3 := C.sc_lb_u2 U hu2 c hcU v (C.Out_sub_P hvo); have hd := C.hOut_d1 v hvo; have hq := C.hq_le v (C.Out_sub_P hvo); omega
  · -- bSc c = 6: b ∈ {0, 1}
    have hb1 : b ≤ 1 := by omega
    by_cases hb0 : b = 0
    · left
      rw [hb0] at hb
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((C.A c).filter fun v => C.sc U c v ≤ 0).card)
      have hvA := (mem_filter.mp hv).1; have hsc0 := (mem_filter.mp hv).2
      have hvo : v ∈ C.Out := by
        by_contra hvno
        by_cases hes : v = C.s
        · subst hes; have := C.sc_lb_s U c hvA; omega
        · have := C.sc_lb_mid U c hcU v hvA hvno hes; omega
      have hlb := C.sc_lb_out U c hcU v hvA hvo
      have hsub : C.Sch v ⊆ U := by
        have heq : C.Sch v ∩ U = C.Sch v := eq_of_subset_of_card_le inter_subset_left (by rw [C.hSch_card v]; omega)
        exact fun p hp => (mem_inter.mp (heq.symm ▸ hp)).2
      dsimp only [Bad0]; rw [if_pos h6]
      refine ⟨v, hvo, (mem_filter.mp hvA).2, by omega, hsub, fun hu2 => ?_⟩
      have h3 := C.sc_lb_u2 U hu2 c hcU v (C.Out_sub_P hvo); have hd := C.hOut_d1 v hvo; have hq := C.hq_le v (C.Out_sub_P hvo); omega
    · right
      have hb_eq1 : b = 1 := by omega
      rw [hb_eq1] at hb
      have hAc2 : (C.A c).card = 2 := by omega
      have hld8 : C.load c = 8 := by dsimp only [load]; omega
      have hall1 : ∀ v ∈ C.A c, C.sc U c v ≤ 1 := fun v hv => by
        have heq : (C.A c).filter (fun u => C.sc U c u ≤ 1) = C.A c :=
          eq_of_subset_of_card_le (filter_subset _ _) (by omega)
        have hm : v ∈ (C.A c).filter (fun u => C.sc U c u ≤ 1) := heq.symm ▸ hv
        exact (mem_filter.mp hm).2
      have hns : C.s ∉ C.A c := fun hs => by
        have h1 := hall1 C.s hs; have h2 := C.sc_lb_s U c hs; omega
      refine ⟨hld8, hns, fun v hv => ?_⟩
      have hvA := (mem_sdiff.mp hv).1; have hvno := (mem_sdiff.mp hv).2
      have hvP := (mem_filter.mp hvA).1; have hvnes : v ≠ C.s := fun e => hns (e ▸ hvA)
      have h1 := hall1 v hvA; have h2 := C.sc_lb_mid U c hcU v hvA hvno hvnes
      have hsub : C.Sch v ⊆ U := by
        have heq : C.Sch v ∩ U = C.Sch v := eq_of_subset_of_card_le inter_subset_left (by rw [C.hSch_card v]; omega)
        exact fun p hp => (mem_inter.mp (heq.symm ▸ hp)).2
      refine ⟨by omega, hsub, fun hu2 => ?_⟩
      have h3 := C.sc_lb_u2 U hu2 c hcU v hvP; have hd := C.hd1 v hvP; have hq := C.hq_le v hvP; omega

lemma load_ge7_of_bad0 (U : Finset (Fin 6)) (c : Fin 6) (hb : C.Bad0 U c) : 7 ≤ C.load c := by
  dsimp only [Bad0] at hb; dsimp only [load]
  split_ifs at hb with h6
  · obtain ⟨v, hvo, hcS, _⟩ := hb
    have h1 : 1 ≤ (C.A c).card := card_pos.mpr ⟨v, mem_filter.mpr ⟨C.Out_sub_P hvo, hcS⟩⟩
    omega
  · obtain ⟨hO2, hall⟩ := hb
    have hsub : C.Out ⊆ C.A c := fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hall v hvo).1⟩
    have h2 : 2 ≤ (C.A c).card := hO2 ▸ card_le_card hsub
    have := C.bSc_ge5 c; omega

lemma load_ge7_of_fails (U : Finset (Fin 6)) (hU2 : 2 ≤ U.card) (c : Fin 6) (hcU : c ∈ U)
    (hf : C.Fails U c) : 7 ≤ C.load c := by
  rcases C.fails_imp U hU2 c hcU hf with hB | hF
  · exact C.load_ge7_of_bad0 U c hB
  · have := hF.1; omega

lemma load_eq8_of_bad0_s (U : Finset (Fin 6)) (c : Fin 6) (hb : C.Bad0 U c) (hs : c ∈ C.Sch C.s) :
    C.load c = 8 := by
  have h8 := C.load_le8 c
  dsimp only [Bad0] at hb; dsimp only [load] at h8 ⊢
  split_ifs at hb with h6
  · obtain ⟨v, hvo, hcS, _⟩ := hb
    have hne : v ≠ C.s := fun e => C.s_notMem_Out (e ▸ hvo)
    have hsub : ({v, C.s} : Finset (Fin 13)) ⊆ C.A c :=
      insert_subset (mem_filter.mpr ⟨C.Out_sub_P hvo, hcS⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hs⟩))
    have h2 := card_le_card hsub; rw [card_pair hne] at h2; omega
  · obtain ⟨hO2, hall⟩ := hb
    have hsub : insert C.s C.Out ⊆ C.A c := insert_subset (mem_filter.mpr ⟨C.hsP, hs⟩)
      (fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hall v hvo).1⟩)
    have h3 := card_le_card hsub; rw [card_insert_of_notMem C.s_notMem_Out, hO2] at h3
    have := C.bSc_ge5 c; omega

lemma bad0_b5_card_le1 (U : Finset (Fin 6)) :
    ((U.filter (C.Bad0 U)).filter fun c => C.bSc c = 5).card ≤ 1 := by
  by_contra hgt
  obtain ⟨c1, hc1, c2, hc2, hne⟩ := one_lt_card.mp (by omega : 1 < ((U.filter (C.Bad0 U)).filter fun c => C.bSc c = 5).card)
  have hb1 := (mem_filter.mp (mem_filter.mp hc1).1).2
  have hb2 := (mem_filter.mp (mem_filter.mp hc2).1).2
  have h51 := (mem_filter.mp hc1).2; have h52 := (mem_filter.mp hc2).2
  dsimp only [Bad0] at hb1 hb2; rw [if_neg (by omega)] at hb1; rw [if_neg (by omega)] at hb2
  have hex : ∃ v ∈ C.Out, C.q4 v = 1 := by
    by_contra hall; push Not at hall
    have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
      mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
    have := card_le_card hsub; have := C.hOut_q0; omega
  obtain ⟨v, hvo, hvq⟩ := hex
  exact hne (C.zero_hit_eq_of_q4 v (C.Out_sub_P hvo) hvq (hb1.2 v hvo).1 (hb1.2 v hvo).2.1
    (hb2.2 v hvo).1 (hb2.2 v hvo).2.1)

lemma bad0_card_bounds (U : Finset (Fin 6)) :
    let B0 := U.filter (C.Bad0 U)
    B0.card ≤ 3 ∧
    (C.Out.card = 0 → B0.card = 0) ∧
    (C.Out.card ≤ 1 → B0.card ≤ 2) := by
  intro B0
  have hpart : B0.card = (B0.filter fun c => C.bSc c = 6).card + (B0.filter fun c => C.bSc c = 5).card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun c _ h1 h2 => by omega)]
    congr 1; ext c; simp only [mem_union, mem_filter]
    exact ⟨fun h => (C.hbSc_56 c).elim (fun h5 => Or.inr ⟨h, h5⟩) (fun h6 => Or.inl ⟨h, h6⟩),
      fun h => h.elim And.left And.left⟩
  have h6le : (B0.filter fun c => C.bSc c = 6).card ≤ 2 := by
    rw [← C.hB6_card]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
  have h5le : (B0.filter fun c => C.bSc c = 5).card ≤ 1 := C.bad0_b5_card_le1 U
  refine ⟨by omega, fun hO0 => ?_, fun hO1 => ?_⟩
  · refine card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c _ hB => ?_)
    dsimp only [Bad0] at hB; split_ifs at hB
    · obtain ⟨v, hvo, _⟩ := hB; have := card_pos.mpr ⟨v, hvo⟩; omega
    · omega
  · have h50 : (B0.filter fun c => C.bSc c = 5).card = 0 :=
      card_eq_zero.mpr (filter_eq_empty_iff.mpr fun c hc h5 => by
        have hB := (mem_filter.mp hc).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB; omega)
    omega

/-- If `P.card = 6` and `bSc c_lo = 5`, `load c_lo = 5` forces some vertex in `P` to use a color of load `≤ 6`. -/
lemma exists_other_le6_of_load5_P6 (hP6 : C.P.card = 6) (c_lo : Fin 6)
    (h5 : C.bSc c_lo = 5) (hld5 : C.load c_lo = 5) (hneed_pos : ∀ v ∈ C.P, 1 ≤ C.need6 v) :
    ∃ c' : Fin 6, c' ≠ c_lo ∧ C.load c' ≤ 6 := by
  have hA0 : C.A c_lo = ∅ := card_eq_zero.mp (by dsimp only [load] at hld5; omega)
  have hfc : (C.P.filter fun v => c_lo ∈ C.forb6 v).card ≤ 5 := by
    have hsub : (C.P.filter fun v => c_lo ∈ C.forb6 v) ⊆
        (C.P.filter fun v => C.colOf v = c_lo) ∪ (C.P.filter fun v => C.colB v = some c_lo) := fun v hv => by
      have hvP := (mem_filter.mp hv).1; have hf := (mem_filter.mp hv).2
      rw [C.hforb_eq v hvP] at hf
      cases hcb : C.colB v with
      | none => rw [hcb] at hf; exact mem_union_left _ (mem_filter.mpr ⟨hvP, (mem_singleton.mp hf).symm⟩)
      | some cb =>
        rw [hcb] at hf
        rcases mem_insert.mp hf with h1 | h2
        · exact mem_union_left _ (mem_filter.mpr ⟨hvP, h1.symm⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨hvP, by rw [hcb, mem_singleton.mp h2]⟩)
    have h1 := C.hstar_le2 c_lo; have h2 := C.hblk_le c_lo
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (by omega))
  have hex : ∃ v ∈ C.P, c_lo ∉ C.forb6 v := by
    by_contra hall; push Not at hall
    have : C.P.filter (fun v => c_lo ∈ C.forb6 v) = C.P := filter_true_of_mem hall
    rw [this, hP6] at hfc; omega
  obtain ⟨v, hvP, hnf⟩ := hex
  obtain ⟨c', hc'⟩ := card_pos.mp (by rw [C.hSch_card v]; exact hneed_pos v hvP : 0 < (C.Sch v).card)
  have hnc : c_lo ∉ C.Sch v := fun h => by
    have : v ∈ C.A c_lo := mem_filter.mpr ⟨hvP, h⟩; rw [hA0] at this; exact notMem_empty _ this
  have hne : c' ≠ c_lo := fun e => hnc (e ▸ hc')
  have hle := C.hS0 v hvP c' hc' c_lo hnc hnf
  exact ⟨c', hne, by dsimp only [load, A] at hld5 ⊢; omega⟩


/-- Super-Weapon A: at most 2 vertices in `P` can have two distinct colors `p ≠ q` both in `forb6`. -/
lemma card_forb_pair_le2 {p q : Fin 6} (hpq : p ≠ q) :
    (C.P.filter fun w => p ∈ C.forb6 w ∧ q ∈ C.forb6 w).card ≤ 2 := by
  set S := C.P.filter fun w => p ∈ C.forb6 w ∧ q ∈ C.forb6 w with hS_def
  have hchar : ∀ w ∈ S, (C.colOf w = p ∧ C.colB w = some q) ∨ (C.colOf w = q ∧ C.colB w = some p) := fun w hw => by
    have hwP := (mem_filter.mp hw).1; obtain ⟨hpf, hqf⟩ := (mem_filter.mp hw).2
    rw [C.hforb_eq w hwP] at hpf hqf
    cases hcb : C.colB w with
    | none => rw [hcb] at hpf hqf; exact absurd ((mem_singleton.mp hpf).trans (mem_singleton.mp hqf).symm) hpq
    | some cb =>
      rw [hcb] at hpf hqf
      rcases mem_insert.mp hpf with h1 | h2
      · left; refine ⟨h1.symm, ?_⟩
        have : q = cb := (mem_insert.mp hqf).resolve_left (fun h => hpq.symm (h.trans h1.symm)) |> mem_singleton.mp
        exact this ▸ rfl
      · right; have hcb_p : cb = p := (mem_singleton.mp h2).symm
        refine ⟨((mem_insert.mp hqf).resolve_right (fun h => hpq.symm ((mem_singleton.mp h).trans hcb_p))).symm, hcb_p ▸ rfl⟩
  have h1 : (S.filter fun w => C.colOf w = p).card ≤ 1 := by
    by_contra hgt
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (S.filter fun w => C.colOf w = p).card)
    have h1' := (hchar w1 (mem_filter.mp hw1).1).resolve_right (fun h => hpq ((mem_filter.mp hw1).2.symm.trans h.1))
    have h2' := (hchar w2 (mem_filter.mp hw2).1).resolve_right (fun h => hpq ((mem_filter.mp hw2).2.symm.trans h.1))
    exact C.hlin_col w1 (mem_filter.mp (mem_filter.mp hw1).1).1 w2 (mem_filter.mp (mem_filter.mp hw2).1).1
      hw12 q h1'.2 h2'.2 (h1'.1.trans h2'.1.symm)
  have h2 : (S.filter fun w => C.colOf w = q).card ≤ 1 := by
    by_contra hgt
    obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (S.filter fun w => C.colOf w = q).card)
    have h1' := (hchar w1 (mem_filter.mp hw1).1).resolve_left (fun h => hpq (h.1.symm.trans (mem_filter.mp hw1).2))
    have h2' := (hchar w2 (mem_filter.mp hw2).1).resolve_left (fun h => hpq (h.1.symm.trans (mem_filter.mp hw2).2))
    exact C.hlin_col w1 (mem_filter.mp (mem_filter.mp hw1).1).1 w2 (mem_filter.mp (mem_filter.mp hw2).1).1
      hw12 p h1'.2 h2'.2 (h1'.1.trans h2'.1.symm)
  have hpart : S.card = (S.filter fun w => C.colOf w = p).card + (S.filter fun w => C.colOf w = q).card := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ ha hb => hpq (ha.symm.trans hb))]
    congr 1; ext w; simp only [mem_union, mem_filter]
    exact ⟨fun hw => (hchar w hw).elim (fun h => Or.inl ⟨hw, h.1⟩) (fun h => Or.inr ⟨hw, h.1⟩),
      fun h => h.elim And.left And.left⟩
  omega

/-- Super-Weapon A2: if `bSc p = 6` and `bSc q = 5`, at most 1 vertex in `P` with `q4 = 0` has `{p, q} ⊆ forb6`. -/
lemma card_forb_pair_q0_le1 {p q : Fin 6} (hp6 : C.bSc p = 6) (hq5 : C.bSc q = 5) :
    (C.P.filter fun w => C.q4 w = 0 ∧ p ∈ C.forb6 w ∧ q ∈ C.forb6 w).card ≤ 1 := by
  have hpq : p ≠ q := fun e => by rw [e] at hp6; omega
  by_contra hgt
  obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (C.P.filter fun w => C.q4 w = 0 ∧ p ∈ C.forb6 w ∧ q ∈ C.forb6 w).card)
  have hget : ∀ w ∈ C.P.filter (fun w => C.q4 w = 0 ∧ p ∈ C.forb6 w ∧ q ∈ C.forb6 w), C.colOf w = p ∧ C.colB w = some q := fun w hw => by
    have hwP := (mem_filter.mp hw).1; obtain ⟨hwq0, hpf, hqf⟩ := (mem_filter.mp hw).2
    rw [C.hforb_eq w hwP] at hpf hqf
    cases hcb : C.colB w with
    | none => rw [hcb] at hpf hqf; exact absurd ((mem_singleton.mp hpf).trans (mem_singleton.mp hqf).symm) hpq
    | some cb =>
      rw [hcb] at hpf hqf
      have hcb5 : C.bSc cb = 5 := by
        have hiff := (C.hcolB_some w hwP cb hcb).2.2
        rcases C.hbSc_56 cb with h5 | h6; exact h5; exfalso; have := hiff.mpr h6; omega
      have hne_p : cb ≠ p := fun e => by rw [e] at hcb5; omega
      have hcol : C.colOf w = p := (mem_insert.mp hpf).resolve_right (fun h => hne_p (mem_singleton.mp h).symm) |>.symm
      have hcb_q : cb = q := (mem_insert.mp hqf).resolve_left (fun h => hpq (h.trans hcol).symm) |> mem_singleton.mp |>.symm
      exact ⟨hcol, hcb_q ▸ rfl⟩
  have h1 := hget w1 hw1; have h2 := hget w2 hw2
  exact C.hlin_col w1 (mem_filter.mp hw1).1 w2 (mem_filter.mp hw2).1 hw12 q h1.2 h2.2 (h1.1.trans h2.1.symm)

/-- No vertex with `q4 v = 1` can have both `bSc = 6` colors in `Sch v`. -/
lemma no_both_b6_in_Sch {v : Fin 13} (hv : v ∈ C.P) (hvq : C.q4 v = 1)
    {c0 c1 : Fin 6} (hne : c0 ≠ c1) (h0 : C.bSc c0 = 6) (h1 : C.bSc c1 = 6)
    (hS0 : c0 ∈ C.Sch v) (hS1 : c1 ∈ C.Sch v) : False := by
  have hd : C.dT v = 1 := by have := C.hd1 v hv; have := C.hq_le v hv; omega
  cases hcb : C.colB v with
  | none => have := (C.hcolB_none.2 v hv hd hcb).2; omega
  | some cb =>
    have hcb6 : C.bSc cb = 6 := (C.hcolB_some v hv cb hcb).2.2.mp hvq
    have hcb_f : cb ∈ C.forb6 v := by rw [C.hforb_eq v hv, hcb]; simp
    have hne0 : cb ≠ c0 := fun e => disjoint_left.mp (C.hSch_disj v) hS0 (e ▸ hcb_f)
    have hne1 : cb ≠ c1 := fun e => disjoint_left.mp (C.hSch_disj v) hS1 (e ▸ hcb_f)
    have hsub : ({c0, c1, cb} : Finset (Fin 6)) ⊆ univ.filter fun x => C.bSc x = 6 := by
      intro x hx; rcases mem_insert.mp hx with rfl | h'
      · exact mem_filter.mpr ⟨mem_univ _, h0⟩
      · rcases mem_insert.mp h' with rfl | h''
        · exact mem_filter.mpr ⟨mem_univ _, h1⟩
        · rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hcb6⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hne, hne0.symm]), card_pair hne1.symm, C.hB6_card] at this
    omega

/-- Any `bSc = 6` color outside two given distinct `bSc = 6` colors is impossible. -/
lemma bSc_eq5_of_ne_two_b6 {a b x : Fin 6} (hab : a ≠ b) (ha : C.bSc a = 6) (hb : C.bSc b = 6)
    (hxa : x ≠ a) (hxb : x ≠ b) : C.bSc x = 5 := by
  rcases C.hbSc_56 x with h5 | h6
  · exact h5
  · exfalso
    have hsub : ({a, b, x} : Finset (Fin 6)) ⊆ univ.filter fun c => C.bSc c = 6 := by
      intro c hc; rcases mem_insert.mp hc with rfl | h'
      · exact mem_filter.mpr ⟨mem_univ _, ha⟩
      · rcases mem_insert.mp h' with rfl | h''
        · exact mem_filter.mpr ⟨mem_univ _, hb⟩
        · rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, h6⟩
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab, hxa.symm]), card_pair hxb.symm, C.hB6_card] at this
    omega

/-- If `dT s = 0`, then `(forb6 s).card = 1` and `need6 s = 3`. -/
lemma forb6_s_card1_of_dT0 (hs0 : C.dT C.s = 0) :
    (C.forb6 C.s).card = 1 ∧ C.need6 C.s = 3 := by
  refine ⟨?_, ?_⟩
  · rw [C.hforb_eq C.s C.hsP]
    cases hcb : C.colB C.s with
    | none => simp
    | some cb => exfalso; have := (C.hcolB_some C.s C.hsP cb hcb).1; omega
  · rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl, hs0]
    have := C.hq_le C.s C.hsP; omega

/-- Super-Weapon C: if `w ∈ P \ Out`, `w ≠ s`, `dT w = 1`, `c8 ∈ Sch w`, `load c8 = 8`, and every `c ∈ Sch w`
has `hit6 w c = 0 ∧ load c = 8`, then `hit(w) ∪ Sch w ⊆ S8` and `4 ≤ (hit(w) ∪ Sch w).card`. -/
lemma w_full8_S8_lb {w : Fin 13} (hwP : w ∈ C.P) (hwno : w ∉ C.Out) (hwnes : w ≠ C.s)
    (hwd1 : C.dT w = 1) {c8 : Fin 6} (hc8S : c8 ∈ C.Sch w) (hc8_8 : C.load c8 = 8)
    (hall : ∀ c ∈ C.Sch w, C.hit6 w c = 0 ∧ C.load c = 8) :
    let Hw := univ.filter fun c : Fin 6 => C.hit6 w c = 1
    Disjoint Hw (C.Sch w) ∧
    Hw ∪ C.Sch w ⊆ univ.filter (fun c : Fin 6 => C.load c = 8) ∧
    4 ≤ (Hw ∪ C.Sch w).card := by
  intro Hw
  have hdj : Disjoint Hw (C.Sch w) := disjoint_left.mpr fun c h1 h2 => by
    have := (hall c h2).1; have := (mem_filter.mp h1).2; omega
  have hsub : Hw ∪ C.Sch w ⊆ univ.filter fun c : Fin 6 => C.load c = 8 := by
    intro c hc; rcases mem_union.mp hc with h1 | h2
    · have hnc : c ∉ C.Sch w := disjoint_left.mp hdj h1
      have hle := C.hS1 w hwP hwnes c8 hc8S (hall c8 hc8S).1 c hnc (mem_filter.mp h1).2
      have h8 := C.load_le8 c; dsimp only [load, A] at hc8_8 h8 ⊢
      exact mem_filter.mpr ⟨mem_univ c, by omega⟩
    · exact mem_filter.mpr ⟨mem_univ c, (hall c h2).2⟩
  have hcard : 4 ≤ (Hw ∪ C.Sch w).card := by
    rw [card_union_of_disjoint hdj, C.hSch_card w]
    have hhlb : 2 * C.dT w + C.q4 w ≤ Hw.card := C.hhit_lb w hwP
    rw [hwd1] at hhlb
    have hwn := C.hneed w; rw [if_pos hwP, if_neg hwno, if_neg hwnes, hwd1] at hwn
    have hq := C.hq_le w hwP; omega
  exact ⟨hdj, hsub, hcard⟩

/-- If `|S8| ≥ 4` and two colors outside `S8` both have `load ≤ 6`, then at most 2 vertices of `P` avoid both. -/
lemma no_two_le6_outside_S8 {p q : Fin 6} (hpq : p ≠ q)
    (hp6 : C.load p ≤ 6) (hq6 : C.load q ≤ 6)
    (hother8 : ∀ c : Fin 6, c ≠ p → c ≠ q → C.load c = 8)
    (hpos : ∀ v ∈ C.P \ (C.A p ∪ C.A q), 1 ≤ C.need6 v) :
    (C.P \ (C.A p ∪ C.A q)).card ≤ 2 := by
  have hsub : C.P \ (C.A p ∪ C.A q) ⊆ C.P.filter fun w => p ∈ C.forb6 w ∧ q ∈ C.forb6 w := fun w hw => by
    have hwP := (mem_sdiff.mp hw).1; have hnu := (mem_sdiff.mp hw).2
    have hnp : p ∉ C.Sch w := fun h => hnu (mem_union_left _ (mem_filter.mpr ⟨hwP, h⟩))
    have hnq : q ∉ C.Sch w := fun h => hnu (mem_union_right _ (mem_filter.mpr ⟨hwP, h⟩))
    obtain ⟨c8, hc8⟩ := card_pos.mp (by rw [C.hSch_card w]; exact hpos w hw : 0 < (C.Sch w).card)
    have hc8_nep : c8 ≠ p := fun e => hnp (e ▸ hc8)
    have hc8_neq : c8 ≠ q := fun e => hnq (e ▸ hc8)
    have h8 := hother8 c8 hc8_nep hc8_neq
    refine mem_filter.mpr ⟨hwP, ?_, ?_⟩
    · by_contra hnf; have hle := C.hS0 w hwP c8 hc8 p hnp hnf; dsimp only [load, A] at h8 hp6; omega
    · by_contra hnf; have hle := C.hS0 w hwP c8 hc8 q hnq hnf; dsimp only [load, A] at h8 hq6; omega
  exact (card_le_card hsub).trans (C.card_forb_pair_le2 hpq)

/-- Helper: for `v ∈ Out` with `q4 v = 1`, `c ∈ Sch v`, `hit6 v c = 0`, `|(hit v) \ Sch v| ≥ 2` and every `x ∈ hit v \ Sch v` has `load c ≤ load x`. -/
lemma out_q1_hit_lb {v : Fin 13} (hvo : v ∈ C.Out) (hvq : C.q4 v = 1)
    {c : Fin 6} (hcS : c ∈ C.Sch v) (hzh : C.hit6 v c = 0) :
    2 ≤ ((univ.filter fun x => C.hit6 v x = 1) \ C.Sch v).card ∧
    ∀ x ∈ (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v, C.load c ≤ C.load x := by
  have hvP := C.Out_sub_P hvo; have hvd := C.hOut_d1 v hvo
  have hScard : (C.Sch v).card = 2 := by rw [C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq]
  have hhlb := C.hhit_lb v hvP; rw [hvd, hvq] at hhlb
  have hsd := card_sdiff_add_card_inter (univ.filter fun x => C.hit6 v x = 1) (C.Sch v)
  have hi_le1 : ((univ.filter fun x => C.hit6 v x = 1) ∩ C.Sch v).card ≤ 1 := by
    have hsub : (univ.filter fun x => C.hit6 v x = 1) ∩ C.Sch v ⊆ (C.Sch v).erase c := fun x hx =>
      mem_erase.mpr ⟨fun e => by have := (mem_filter.mp (mem_inter.mp hx).1).2; rw [e, hzh] at this; omega,
        (mem_inter.mp hx).2⟩
    have := card_le_card hsub; rw [card_erase_of_mem hcS, hScard] at this; omega
  refine ⟨by omega, fun x hx => ?_⟩
  have hle := C.hS1 v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) c hcS hzh x (mem_sdiff.mp hx).2
    (mem_filter.mp (mem_sdiff.mp hx).1).2
  dsimp only [load, A]; exact hle


/-- Helper: cannot have `P.card ≥ 5`, `dT s = 0`, `need6 ≥ 1` on `P`, one color of load `5`, and five colors of load `8`. -/
lemma no_load5_and_five_load8 (hP5 : 5 ≤ C.P.card) (_hsd0 : C.dT C.s = 0)
    (hpos : ∀ v ∈ C.P, 1 ≤ C.need6 v) (p : Fin 6)
    (hp5 : C.load p = 5) (hoth8 : ∀ x : Fin 6, x ≠ p → C.load x = 8) : False := by
  have hpb5 : C.bSc p = 5 := by have := C.bSc_ge5 p; have := C.load_ge_bSc p; omega
  by_cases hP6 : C.P.card = 6
  · obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 p hpb5 hp5 hpos
    have := hoth8 c' hc'ne; omega
  · have hP5' : C.P.card = 5 := by have := C.hP_le6; omega
    have hAp0 : C.A p = ∅ := card_eq_zero.mp (by dsimp only [load] at hp5; omega)
    have hall_pf : ∀ v ∈ C.P, p ∈ C.forb6 v := fun v hvP => by
      obtain ⟨c8, hc8⟩ := card_pos.mp (by rw [C.hSch_card v]; exact hpos v hvP : 0 < (C.Sch v).card)
      have hnp : p ∉ C.Sch v := fun h => by have : v ∈ C.A p := mem_filter.mpr ⟨hvP, h⟩; rw [hAp0] at this; exact notMem_empty _ this
      have h8 := hoth8 c8 (fun e => hnp (e ▸ hc8))
      by_contra hnf; have hle := C.hS0 v hvP c8 hc8 p hnp hnf; dsimp only [load, A] at h8 hp5; omega
    have hsum45 : ∑ x : Fin 6, C.load x = 45 := by
      have hsp := add_sum_erase univ C.load (mem_univ p)
      have h5s : ∑ x ∈ univ.erase p, C.load x = 40 := by
        rw [sum_congr rfl fun x hx => hoth8 x (mem_erase.mp hx).1, sum_const, smul_eq_mul,
          card_erase_of_mem (mem_univ p), card_univ, Fintype.card_fin]
      omega
    have hO1 := C.hOut_P5 (by omega); have hN := C.sum_need_eq; have hL := C.sum_load_eq; obtain ⟨hd3, hdq7⟩ := C.hP5 hP5'
    have hsd3 : ∑ v ∈ C.P, C.dT v = 3 := by omega
    have hsq1 : ∑ v ∈ C.P, C.q4 v = 1 := by omega
    have hd0_2 : (C.P.filter fun v => C.dT v = 0).card = 2 := by
      have hpart : (C.P.filter fun v => C.dT v = 0).card + (C.P.filter fun v => C.dT v = 1).card = 5 := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
        rw [show (C.P.filter fun v => C.dT v = 0) ∪ (C.P.filter fun v => C.dT v = 1) = C.P by
          ext v; simp only [mem_union, mem_filter]
          exact ⟨fun h => h.elim And.left And.left, fun hv => by have := C.hd1 v hv; by_cases h : C.dT v = 0; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, by omega⟩⟩, hP5']
      have hsum1 : (C.P.filter fun v => C.dT v = 1).card = 3 := by
        rw [← hsd3, card_filter]; exact sum_congr rfl fun v hv => by have := C.hd1 v hv; split_ifs <;> omega
      omega
    obtain ⟨vq, hvqP, hvq1⟩ : ∃ vq ∈ C.P, C.q4 vq = 1 := by
      by_contra hall; push Not at hall
      have h0 : ∑ v ∈ C.P, C.q4 v = 0 := sum_eq_zero fun v hv => by have := (C.hq_le v hv).trans (C.hd1 v hv); have := hall v hv; omega
      omega
    have hvq_col : C.colOf vq = p := by
      have hf := hall_pf vq hvqP; rw [C.hforb_eq vq hvqP] at hf
      cases hcb : C.colB vq with
      | none => rw [hcb] at hf; exact (mem_singleton.mp hf).symm
      | some cb =>
        rw [hcb] at hf; dsimp only at hf
        have hcb6 : C.bSc cb = 6 := (C.hcolB_some vq hvqP cb hcb).2.2.mp hvq1
        exact ((mem_insert.mp hf).resolve_right (fun h => by rw [← mem_singleton.mp h] at hcb6; omega)).symm
    have hsub3 : insert vq (C.P.filter fun v => C.dT v = 0) ⊆ C.P.filter fun v => C.colOf v = p :=
      insert_subset (mem_filter.mpr ⟨hvqP, hvq_col⟩) (fun v hv => by
        have hvP := (mem_filter.mp hv).1; have hv0 := (mem_filter.mp hv).2
        have hf := hall_pf v hvP; rw [C.hforb_eq v hvP] at hf
        cases hcb : C.colB v with
        | none => rw [hcb] at hf; exact mem_filter.mpr ⟨hvP, (mem_singleton.mp hf).symm⟩
        | some cb => exfalso; have := (C.hcolB_some v hvP cb hcb).1; omega)
    have hnm : vq ∉ C.P.filter fun v => C.dT v = 0 := fun h => by have := (mem_filter.mp h).2; have := C.hq_le vq hvqP; omega
    have := (card_le_card hsub3).trans (C.hstar_le2 p); rw [card_insert_of_notMem hnm, hd0_2] at this; omega

/-- Helper: if `|P| ≥ 5`, `need6 ≥ 1` on `P`, and `|S8| ≥ 4`, then `dT s = 0`, `|forb6 s| = 1`, `need6 s = 3`,
and `S8 = univ \ {c_lo, c_7}` with `load c_lo ≤ 6` and `load c_7 = 7`. -/
lemma S8_ge4_imp_dT0_and_lo7 (hP5 : 5 ≤ C.P.card) (hpos : ∀ v ∈ C.P, 1 ≤ C.need6 v)
    (hS8_4 : 4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card) :
    C.dT C.s = 0 ∧ (C.forb6 C.s).card = 1 ∧ C.need6 C.s = 3 ∧
    ∃ c_lo c_7 : Fin 6, c_lo ≠ c_7 ∧ C.load c_lo ≤ 6 ∧ C.load c_7 = 7 ∧
      (univ.filter fun c : Fin 6 => C.load c = 8) = univ \ {c_lo, c_7} := by
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  obtain ⟨S4, hS4_sub, hS4_4⟩ := exists_subset_card_eq hS8_4
  have hcomp2 : (univ \ S4).card = 2 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS4_4]
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (univ \ S4).card)
  have hcomp_eq : univ \ S4 = {p, q} := (eq_of_subset_of_card_le
    (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq, hcomp2])).symm
  have hoth8 : ∀ x : Fin 6, x ≠ p → x ≠ q → C.load x = 8 := fun x hxp hxq => by
    have hxS4 : x ∈ S4 := by
      by_contra hn
      have hm : x ∈ ({p, q} : Finset (Fin 6)) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
      rcases mem_insert.mp hm with rfl | h'; exact hxp rfl; exact hxq (mem_singleton.mp h')
    exact (mem_filter.mp (hS4_sub hxS4)).2
  have hsum_pq : C.load p + C.load q + 32 = ∑ x : Fin 6, C.load x := by
    have hsp := sum_sdiff (subset_univ ({p, q} : Finset (Fin 6))) (f := C.load)
    have h4c : (univ \ ({p, q} : Finset (Fin 6))).card = 4 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hpq]
    have h4s : ∑ x ∈ univ \ ({p, q} : Finset (Fin 6)), C.load x = 32 := by
      rw [sum_congr rfl fun x hx => hoth8 x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
        (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))),
        sum_const, smul_eq_mul, h4c]
    rw [sum_pair hpq, h4s] at hsp; omega
  have hp5 : 5 ≤ C.load p := (C.bSc_ge5 p).trans (C.load_ge_bSc p)
  have hq5 : 5 ≤ C.load q := (C.bSc_ge5 q).trans (C.load_ge_bSc q)
  have hno_both_le6 : C.load p ≤ 6 → C.load q ≤ 6 → False := fun hp6 hq6 => by
    have hAp1 : (C.A p).card ≤ 1 := by have := C.bSc_ge5 p; dsimp only [load] at hp6; omega
    have hAq1 : (C.A q).card ≤ 1 := by have := C.bSc_ge5 q; dsimp only [load] at hq6; omega
    have hsd := card_sdiff_add_card_inter C.P (C.A p ∪ C.A q)
    have hi : (C.P ∩ (C.A p ∪ C.A q)).card ≤ 2 := (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by omega))
    have hle2 := C.no_two_le6_outside_S8 hpq hp6 hq6 hoth8 (fun v hv => hpos v (mem_sdiff.mp hv).1)
    omega
  have hsd0 : C.dT C.s = 0 := by
    by_contra hne
    have hs2 : C.need6 C.s ≤ 2 := by
      rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
      have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
    obtain ⟨_, hSL44, hSL42⟩ := C.need6_s_le2_sum_load hs2
    by_cases hP5' : C.P.card = 5
    · have := hSL42 (by omega); exact hno_both_le6 (by omega) (by omega)
    · have hP6 : C.P.card = 6 := by have := C.hP_le6; omega
      by_cases hp7 : 7 ≤ C.load p
      · have hq5' : C.load q = 5 := by omega
        have hqb5 : C.bSc q = 5 := by have := C.bSc_ge5 q; have := C.load_ge_bSc q; omega
        obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 q hqb5 hq5' hpos
        by_cases e : c' = p; rw [e] at hc'6; omega; have := hoth8 c' e hc'ne; omega
      · by_cases hq7 : 7 ≤ C.load q
        · have hp5' : C.load p = 5 := by omega
          have hpb5 : C.bSc p = 5 := by have := C.bSc_ge5 p; have := C.load_ge_bSc p; omega
          obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 p hpb5 hp5' hpos
          by_cases e : c' = q; rw [e] at hc'6; omega; have := hoth8 c' hc'ne e; omega
        · exact hno_both_le6 (by omega) (by omega)
  obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
  have hSL45 : ∑ x : Fin 6, C.load x ≤ 45 := by
    by_cases h6 : C.P.card = 6
    · exact C.sum_load_le.2.1 h6
    · have hP5' : C.P.card = 5 := by have := C.hP_le6; omega
      have hO1 := C.hOut_P5 (by omega); have hN := C.sum_need_eq; have hL := C.sum_load_eq; have := (C.hP5 hP5').2; omega
  refine ⟨hsd0, hfs1, hsn3, ?_⟩
  by_cases hp6 : C.load p ≤ 6
  · have hq7 : 7 ≤ C.load q := by by_contra hlt; exact hno_both_le6 hp6 (by omega)
    have hq7e : C.load q = 7 := by
      by_contra hne
      have hq8 : C.load q = 8 := by have := C.load_le8 q; omega
      exact C.no_load5_and_five_load8 hP5 hsd0 hpos p (by omega) (fun x hxp => if e : x = q then e ▸ hq8 else hoth8 x hxp e)
    refine ⟨p, q, hpq, hp6, hq7e, ?_⟩
    ext x; simp only [hS8_def, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h8 => by rintro (rfl | rfl) <;> omega, fun hn => hoth8 x (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e))⟩
  · have hq6 : C.load q ≤ 6 := by omega
    have hp7e : C.load p = 7 := by
      by_contra hne
      have hp8 : C.load p = 8 := by have := C.load_le8 p; omega
      exact C.no_load5_and_five_load8 hP5 hsd0 hpos q (by omega) (fun x hxq => if e : x = p then e ▸ hp8 else hoth8 x e hxq)
    refine ⟨q, p, hpq.symm, hq6, hp7e, ?_⟩
    ext x; simp only [hS8_def, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    exact ⟨fun h8 => by rintro (rfl | rfl) <;> omega, fun hn => hoth8 x (fun e => hn (Or.inr e)) (fun e => hn (Or.inl e))⟩

/-- Helper: any `Bad0 U c` color has at most 1 vertex in `A c \ Out`; if it has one, `load c = 8` and `A c \ Out` is a singleton! -/
lemma bad0_mid_unique (U : Finset (Fin 6)) {c : Fin 6} (hB : C.Bad0 U c) :
    (C.load c = 7 → C.A c ⊆ C.Out) ∧
    (∀ w ∈ C.A c \ C.Out, C.load c = 8 ∧ ∀ w' ∈ C.P \ C.Out, w' ≠ w → c ∉ C.Sch w') := by
  have hOut_A : (C.bSc c = 6 → 1 ≤ (C.A c ∩ C.Out).card) ∧ (C.bSc c = 5 → C.Out.card = 2 ∧ C.Out ⊆ C.A c) := by
    dsimp only [Bad0] at hB
    refine ⟨fun h6 => ?_, fun h5 => ?_⟩
    · rw [if_pos h6] at hB; obtain ⟨v, hvo, hcS, _⟩ := hB
      exact card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨C.Out_sub_P hvo, hcS⟩, hvo⟩⟩
    · rw [if_neg (by omega)] at hB
      exact ⟨hB.1, fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hB.2 v hvo).1⟩⟩
  have hsd := card_sdiff_add_card_inter (C.A c) C.Out
  have hle8 := C.load_le8 c
  have hmid_le1 : (C.A c \ C.Out).card ≤ 1 ∧ (C.load c = 7 → (C.A c \ C.Out).card = 0) ∧
      (1 ≤ (C.A c \ C.Out).card → C.load c = 8) := by
    rcases C.hbSc_56 c with h5 | h6
    · obtain ⟨hO2, hsub⟩ := hOut_A.2 h5
      have hi2 : (C.A c ∩ C.Out).card = 2 := by rw [inter_eq_right.mpr hsub, hO2]
      dsimp only [load] at hle8 ⊢; omega
    · have hi1 := hOut_A.1 h6
      dsimp only [load] at hle8 ⊢; omega
  refine ⟨fun h7 => sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (hmid_le1.2.1 h7)), fun w hw => ?_⟩
  have hpos : 1 ≤ (C.A c \ C.Out).card := card_pos.mpr ⟨w, hw⟩
  have heq : C.A c \ C.Out = {w} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hw) (by rw [card_singleton]; omega)).symm
  refine ⟨hmid_le1.2.2 hpos, fun w' hw' hne hcS => ?_⟩
  have hm : w' ∈ C.A c \ C.Out := mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_sdiff.mp hw').1, hcS⟩, (mem_sdiff.mp hw').2⟩
  rw [heq] at hm; exact hne (mem_singleton.mp hm)

/-- Helper: structure when `|U.filter (Bad0 U)| = 3`: `Out.card = 2`, `B0` has one `bSc=5` color `b5` and two `bSc=6` colors,
one `v ∈ Out` has `q4 v = 0, Sch v = B0, hit6 v x = 0` for all `x ∈ B0`, and the other `v' ∈ Out` has `q4 v' = 1, b5 ∈ Sch v', hit6 v' b5 = 0`. -/
lemma bad0_card3_struct (U : Finset (Fin 6))
    (hB3 : (U.filter fun c => C.Bad0 U c).card = 3) :
    let B0 := U.filter fun c => C.Bad0 U c
    C.Out.card = 2 ∧
    (∃ b5 ∈ B0, C.bSc b5 = 5 ∧ (∀ x ∈ B0.erase b5, C.bSc x = 6) ∧ (∀ x : Fin 6, x ∉ B0 → C.bSc x = 5) ∧
      ∃ v ∈ C.Out, C.q4 v = 0 ∧ C.Sch v = B0 ∧ (∀ x ∈ B0, C.hit6 v x = 0) ∧
      ∃ v' ∈ C.Out, v' ≠ v ∧ C.q4 v' = 1 ∧ b5 ∈ C.Sch v' ∧ C.hit6 v' b5 = 0 ∧ C.Sch v' ⊆ U) := by
  intro B0
  have hO2 : C.Out.card = 2 := by
    have hb := C.bad0_card_bounds U
    by_contra hne; have : C.Out.card ≤ 1 := by have := C.hOut_le2; omega
    have h2 : B0.card ≤ 2 := hb.2.2 this; change B0.card = 3 at hB3; omega
  have hB5_le1 : (B0.filter fun c => C.bSc c = 5).card ≤ 1 := C.bad0_b5_card_le1 U
  have hB6_le2 : (B0.filter fun c => C.bSc c = 6).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ (subset_univ _))).trans (le_of_eq C.hB6_card)
  have hpart : (B0.filter fun c => C.bSc c = 5).card + (B0.filter fun c => C.bSc c = 6).card = 3 := by
    rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
    rw [show (B0.filter fun c => C.bSc c = 5) ∪ (B0.filter fun c => C.bSc c = 6) = B0 by
      ext c; simp only [mem_union, mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun hc => (C.hbSc_56 c).elim (fun h5 => Or.inl ⟨hc, h5⟩) (fun h6 => Or.inr ⟨hc, h6⟩)⟩]
    exact hB3
  have hB5_1 : (B0.filter fun c => C.bSc c = 5).card = 1 := by omega
  have hB6_2 : (B0.filter fun c => C.bSc c = 6).card = 2 := by omega
  obtain ⟨b5, hb5_eq⟩ := card_eq_one.mp hB5_1
  have hb5m := mem_filter.mp (hb5_eq ▸ mem_singleton_self b5)
  have hb5B : b5 ∈ B0 := hb5m.1; have hb5_5 : C.bSc b5 = 5 := hb5m.2
  have hB6_sub : B0.filter (fun c => C.bSc c = 6) = univ.filter fun c => C.bSc c = 6 :=
    eq_of_subset_of_card_le (filter_subset_filter _ (subset_univ _)) (by rw [hB6_2, C.hB6_card])
  have hall6 : ∀ x ∈ B0.erase b5, C.bSc x = 6 := fun x hx => by
    rcases C.hbSc_56 x with h5 | h6
    · exfalso; have hm : x ∈ ({b5} : Finset (Fin 6)) := hb5_eq ▸ mem_filter.mpr ⟨mem_of_mem_erase hx, h5⟩
      exact (mem_erase.mp hx).1 (mem_singleton.mp hm)
    · exact h6
  have hout5 : ∀ x : Fin 6, x ∉ B0 → C.bSc x = 5 := fun x hxn => by
    rcases C.hbSc_56 x with h5 | h6
    · exact h5
    · exfalso; have hm : x ∈ B0.filter (fun c => C.bSc c = 6) := hB6_sub.symm ▸ mem_filter.mpr ⟨mem_univ x, h6⟩
      exact hxn (mem_filter.mp hm).1
  have hb5_Bad : C.Bad0 U b5 := (mem_filter.mp hb5B).2
  dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
  obtain ⟨b6a, hb6a, b6b, hb6b, hab⟩ := one_lt_card.mp (by rw [card_erase_of_mem hb5B, hB3]; omega : 1 < (B0.erase b5).card)
  have hb6aB := mem_of_mem_erase hb6a; have hb6bB := mem_of_mem_erase hb6b
  have ha6 : C.bSc b6a = 6 := hall6 b6a hb6a; have hb6 : C.bSc b6b = 6 := hall6 b6b hb6b
  have ha_Bad := (mem_filter.mp hb6aB).2; dsimp only [Bad0] at ha_Bad; rw [if_pos ha6] at ha_Bad
  have hb_Bad := (mem_filter.mp hb6bB).2; dsimp only [Bad0] at hb_Bad; rw [if_pos hb6] at hb_Bad
  obtain ⟨va, hvaO, hva_a, hva_h0, _, _⟩ := ha_Bad
  obtain ⟨vb, hvbO, hvb_b, hvb_h0, _, _⟩ := hb_Bad
  have hva_q0 : C.q4 va = 0 := by
    by_contra hne
    have hq1 : C.q4 va = 1 := by have := C.hq_le va (C.Out_sub_P hvaO); have := C.hOut_d1 va hvaO; omega
    exact (mem_erase.mp hb6a).1 (C.zero_hit_eq_of_q4 va (C.Out_sub_P hvaO) hq1 hva_a hva_h0 (hb5_Bad.2 va hvaO).1 (hb5_Bad.2 va hvaO).2.1)
  have hvb_q0 : C.q4 vb = 0 := by
    by_contra hne
    have hq1 : C.q4 vb = 1 := by have := C.hq_le vb (C.Out_sub_P hvbO); have := C.hOut_d1 vb hvbO; omega
    exact (mem_erase.mp hb6b).1 (C.zero_hit_eq_of_q4 vb (C.Out_sub_P hvbO) hq1 hvb_b hvb_h0 (hb5_Bad.2 vb hvbO).1 (hb5_Bad.2 vb hvbO).2.1)
  have hvab : vb = va := by
    by_contra hne
    have hsub : ({va, vb} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
      insert_subset (mem_filter.mpr ⟨hvaO, hva_q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvbO, hvb_q0⟩))
    have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair (Ne.symm hne)] at this; omega
  rw [hvab] at hvb_b hvb_h0
  have hB0_eq : B0 = {b5, b6a, b6b} := (eq_of_subset_of_card_le
    (insert_subset hb5B (insert_subset hb6aB (singleton_subset_iff.mpr hb6bB)))
    (by rw [card_insert_of_notMem (by simp [(mem_erase.mp hb6a).1.symm, (mem_erase.mp hb6b).1.symm]), card_pair hab, hB3])).symm
  have hSch_v : C.Sch va = B0 := (eq_of_subset_of_card_le
    (by rw [hB0_eq]; exact insert_subset (hb5_Bad.2 va hvaO).1 (insert_subset hva_a (singleton_subset_iff.mpr hvb_b)))
    (by rw [C.hSch_card va, C.hneed va, if_pos (C.Out_sub_P hvaO), if_pos hvaO, hva_q0, hB3])).symm
  have hhit_v : ∀ x ∈ B0, C.hit6 va x = 0 := fun x hx => by
    rw [hB0_eq] at hx; rcases mem_insert.mp hx with rfl | h1; exact (hb5_Bad.2 va hvaO).2.1
    rcases mem_insert.mp h1 with rfl | h2; exact hva_h0; rw [mem_singleton.mp h2]; exact hvb_h0
  obtain ⟨v', hv'O, hv'ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) va
  have hv'q1 : C.q4 v' = 1 := by
    by_contra hne
    have hq0 : C.q4 v' = 0 := by have := C.hq_le v' (C.Out_sub_P hv'O); have := C.hOut_d1 v' hv'O; omega
    have hsub : ({va, v'} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
      insert_subset (mem_filter.mpr ⟨hvaO, hva_q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'O, hq0⟩))
    have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv'ne.symm] at this; omega
  exact ⟨hO2, b5, hb5B, hb5_5, hall6, hout5, va, hvaO, hva_q0, hSch_v, hhit_v,
    v', hv'O, hv'ne, hv'q1, (hb5_Bad.2 v' hv'O).1, (hb5_Bad.2 v' hv'O).2.1, (hb5_Bad.2 v' hv'O).2.2.1⟩

/-- Case `u = 4` (`|U| = 4`). -/
lemma peel_u4 (U : Finset (Fin 6)) (hU4 : U.card = 4)
    (hfail : ∀ c ∈ U, C.Fails U c) : False := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hUB0_pos : 1 ≤ (U \ B0).card := by
    rw [card_sdiff_of_subset hB0_sub, hU4]; omega
  have hno_two_Out : ∀ c1 c2 : Fin 6, c1 ≠ c2 → C.load c1 = 8 → C.load c2 = 8 →
      ¬ (C.A c1 ⊆ C.Out ∧ C.A c2 ⊆ C.Out) := fun c1 c2 hne h1 h2 ⟨hs1, hs2⟩ => by
    have h1le := (card_le_card hs1).trans C.hOut_le2; have h2le := (card_le_card hs2).trans C.hOut_le2
    have hb1 : C.bSc c1 = 6 := by have := C.bSc_le6 c1; dsimp only [load] at h1; omega
    have hb2 : C.bSc c2 = 6 := by have := C.bSc_le6 c2; dsimp only [load] at h2; omega
    have hO2 : C.Out.card = 2 := by
      have hc : (C.A c1).card = 2 := by dsimp only [load] at h1; omega
      have := card_le_card hs1; have := C.hOut_le2; omega
    have h1eq : C.A c1 = C.Out := eq_of_subset_of_card_le hs1 (by dsimp only [load] at h1; omega)
    have h2eq : C.A c2 = C.Out := eq_of_subset_of_card_le hs2 (by dsimp only [load] at h2; omega)
    obtain ⟨v, hvo, hvq⟩ : ∃ v ∈ C.Out, C.q4 v = 1 := by
      by_contra hall; push Not at hall
      have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
        mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
      have := card_le_card hsub; have := C.hOut_q0; omega
    have hv1 : v ∈ C.A c1 := h1eq.symm ▸ hvo; have hv2 : v ∈ C.A c2 := h2eq.symm ▸ hvo
    exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hne hb1 hb2 (mem_filter.mp hv1).2 (mem_filter.mp hv2).2
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have hSw_eq : C.Sch w = U := eq_of_subset_of_card_le (hFc.2.2 w hw).2.1 (by rw [C.hSch_card w, hwn4, hU4])
    have hsd0 : C.dT C.s = 0 := by have := C.hs_max w hwP; have := C.hd1 C.s C.hsP; omega
    obtain ⟨_, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
    have hP5 : C.P.card ≤ 5 := by
      by_contra hgt
      have hP6 : C.P.card = 6 := by have := C.hP_le6; omega
      have hsd_le4 : ∑ v ∈ C.P, C.dT v ≤ 4 := by
        have hsub : ({w, C.s} : Finset (Fin 13)) ⊆ C.P := insert_subset hwP (singleton_subset_iff.mpr C.hsP)
        have hsp := sum_sdiff hsub (f := C.dT)
        have h0 : ∑ v ∈ ({w, C.s} : Finset (Fin 13)), C.dT v = 0 := by rw [sum_pair hwnes, hwd0, hsd0]
        have hle4 : ∑ v ∈ C.P \ {w, C.s}, C.dT v ≤ 4 := by
          calc ∑ v ∈ C.P \ {w, C.s}, C.dT v ≤ ∑ _v ∈ C.P \ {w, C.s}, 1 := sum_le_sum fun v hv => C.hd1 v (mem_sdiff.mp hv).1
            _ = (C.P \ {w, C.s}).card := by rw [sum_const, smul_eq_mul, mul_one]
            _ = 4 := by rw [card_sdiff_of_subset hsub, hP6, card_pair hwnes]
        omega
      have := (C.hP6 hP6).1; omega
    have hSs_sub : C.Sch C.s ⊆ univ \ U := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
      by_cases hxB : x ∈ B0
      · exact (C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w
          (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hSw_eq.symm ▸ hxU⟩, hwno⟩) |>.2 C.s
          (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm hx
      · exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)⟩
    have := card_le_card hSs_sub
    rw [C.hSch_card C.s, hsn3, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4] at this; omega
  have hex_mid : ∃ c8 ∈ U \ B0, (C.A c8 \ C.Out).Nonempty := by
    by_contra hall; push Not at hall
    have hsubOut : ∀ c ∈ U \ B0, C.A c ⊆ C.Out := fun c hc => sdiff_eq_empty_iff_subset.mp (hall c hc)
    obtain ⟨c1, hc1⟩ := card_pos.mp (by omega : 0 < (U \ B0).card)
    have h1le := (card_le_card (hsubOut c1 hc1)).trans C.hOut_le2
    have hb16 : C.bSc c1 = 6 := by have h1 := (hFull8_of_nB0 c1 hc1).1; have h2 := C.bSc_le6 c1; dsimp only [load] at h1; omega
    have hB0_le2 : B0.card ≤ 2 := by
      have hB5 : (B0.filter fun c => C.bSc c = 5).card ≤ 1 := C.bad0_b5_card_le1 U
      have hB6 : (B0.filter fun c => C.bSc c = 6).card ≤ 1 := by
        have hsub : B0.filter (fun c => C.bSc c = 6) ⊆ (univ.filter fun c => C.bSc c = 6).erase c1 := fun x hx =>
          mem_erase.mpr ⟨fun e => (mem_sdiff.mp hc1).2 (e ▸ (mem_filter.mp hx).1), mem_filter.mpr ⟨mem_univ x, (mem_filter.mp hx).2⟩⟩
        have := card_le_card hsub; rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ c1, hb16⟩), C.hB6_card] at this; omega
      have hpart : (B0.filter fun c => C.bSc c = 5).card + (B0.filter fun c => C.bSc c = 6).card = B0.card := by
        rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
        congr 1; ext c; simp only [mem_union, mem_filter]
        exact ⟨fun h => h.elim And.left And.left, fun hc => (C.hbSc_56 c).elim (fun h5 => Or.inl ⟨hc, h5⟩) (fun h6 => Or.inr ⟨hc, h6⟩)⟩
      omega
    obtain ⟨c2, hc2, hc12⟩ := exists_mem_ne (by rw [card_sdiff_of_subset hB0_sub, hU4]; omega : 1 < (U \ B0).card) c1
    exact hno_two_Out c1 c2 hc12.symm (hFull8_of_nB0 c1 hc1).1 (hFull8_of_nB0 c2 hc2).1 ⟨hsubOut c1 hc1, hsubOut c2 hc2⟩
  have hS8_ge4 : 4 ≤ S8.card := by
    by_contra hlt
    have hS8_le3 : S8.card ≤ 3 := by omega
    have hno_clean_w : ∀ c8 ∈ U \ B0, ∀ w ∈ C.A c8 \ C.Out, ¬ (∀ x ∈ C.Sch w, C.hit6 w x = 0) := fun c8 hc8 w hw hall0 => by
      have hFc := hFull8_of_nB0 c8 hc8
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      have hwd := hmid_dT1 c8 hc8 w hw
      have hall8 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 ∧ C.load x = 8 := fun x hx => by
        refine ⟨hall0 x hx, ?_⟩
        have hxU := (hFc.2.2 w hw).2.1 hx
        by_cases hxB : x ∈ B0
        · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
        · exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hxB⟩)).1
      obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
      change _ ⊆ S8 at hsub8
      have := card_le_card hsub8; omega
    obtain ⟨c8, hc8, w, hw⟩ := hex_mid
    have hFc := hFull8_of_nB0 c8 hc8
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    have hwd := hmid_dT1 c8 hc8 w hw
    have hwh0 := (hFc.2.2 w hw).1
    have hnex : ∃ x ∈ C.Sch w, C.hit6 w x = 1 := by
      by_contra hno; push Not at hno
      exact hno_clean_w c8 hc8 w hw (fun x hx => by have := C.hhit_01 w x; have := hno x hx; omega)
    obtain ⟨x, hxSw, hxh1⟩ := hnex
    have hxU : x ∈ U := (hFc.2.2 w hw).2.1 hxSw
    have hxc8 : x ≠ c8 := fun e => by rw [e, hwh0] at hxh1; omega
    have hxB : x ∈ B0 := by
      by_contra hnxB; have := ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).1; omega
    have hx8 : C.load x = 8 := ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).1
    have hSw_card : (C.Sch w).card = 2 := by
      have hge2 : 2 ≤ (C.Sch w).card := by rw [← card_pair hxc8]; exact card_le_card (insert_subset hxSw (singleton_subset_iff.mpr (mem_filter.mp hwA).2))
      have hle2 : C.need6 w ≤ 2 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd]; omega
      rw [C.hSch_card w] at hge2 ⊢; omega
    have hSw_eq : C.Sch w = {c8, x} := (eq_of_subset_of_card_le
      (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hxSw)) (by rw [card_pair hxc8.symm, hSw_card])).symm
    obtain ⟨y, hy⟩ := card_pos.mp (by
      have hhlb := C.hhit_lb w hwP; rw [hwd] at hhlb
      have hsd := card_sdiff_add_card_inter (univ.filter fun z => C.hit6 w z = 1) (C.Sch w)
      have hi1 : ((univ.filter fun z => C.hit6 w z = 1) ∩ C.Sch w).card ≤ 1 := by
        have hsub : (univ.filter fun z => C.hit6 w z = 1) ∩ C.Sch w ⊆ {x} := fun z hz => by
          have := (mem_inter.mp hz).2; rw [hSw_eq] at this
          exact (mem_insert.mp this).resolve_left (fun e => by have := (mem_filter.mp (mem_inter.mp hz).1).2; rw [e, hwh0] at this; omega)
        exact (card_le_card hsub).trans (by simp)
      omega : 0 < ((univ.filter fun z => C.hit6 w z = 1) \ C.Sch w).card)
    have hy8 : C.load y = 8 := by
      have hle := C.hS1 w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 y (mem_sdiff.mp hy).2 (mem_filter.mp (mem_sdiff.mp hy).1).2
      have h8 := C.load_le8 y; have hc8_8 := hFc.1; dsimp only [load, A] at hc8_8 h8 ⊢; omega
    have hyc8 : y ≠ c8 := fun e => (mem_sdiff.mp hy).2 (e ▸ (mem_filter.mp hwA).2)
    have hyx : y ≠ x := fun e => (mem_sdiff.mp hy).2 (e ▸ hxSw)
    have hS8_eq : S8 = {c8, x, y} := (eq_of_subset_of_card_le
      (insert_subset (hUB0_sub_S8 hc8) (insert_subset (mem_filter.mpr ⟨mem_univ x, hx8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ y, hy8⟩))))
      (by rw [card_insert_of_notMem (by simp [hxc8.symm, hyc8.symm]), card_pair hyx.symm]; omega)).symm
    by_cases hB3 : B0.card = 3
    · -- |B0| = 3 => use bad0_card3_struct!
      obtain ⟨hO2, b5, hb5B, hb5_5, hall6, hout5, v, hvo, hvq0, hvS, hvh0, v', hv'O, hv'ne, hv'q1, hv'b5, hv'h0, hv'sub⟩ :=
        C.bad0_card3_struct U hB3
      change C.Sch v = B0 at hvS
      have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8)
        (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU4, hB3])).symm
      have hc8_b5 : C.bSc c8 = 5 := hout5 c8 (mem_sdiff.mp hc8).2
      have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
      have hv_nc8 : v ∉ C.A c8 := fun h => (mem_sdiff.mp hc8).2 (hvS ▸ (mem_filter.mp h).2)
      have hAc8_mid2 : 2 ≤ (C.A c8 \ C.Out).card := by
        have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
        have hsub : C.A c8 ∩ C.Out ⊆ C.Out.erase v := fun u hu =>
          mem_erase.mpr ⟨fun e => hv_nc8 (e ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩
        have hle := card_le_card hsub; rw [card_erase_of_mem hvo, hO2] at hle; omega
      obtain ⟨w', hw', hww'⟩ := exists_mem_ne (by omega : 1 < (C.A c8 \ C.Out).card) w
      have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
      obtain ⟨x', hx'Sw, hx'h1⟩ : ∃ x' ∈ C.Sch w', C.hit6 w' x' = 1 := by
        by_contra hno; push Not at hno
        exact hno_clean_w c8 hc8 w' hw' (fun z hz => by have := C.hhit_01 w' z; have := hno z hz; omega)
      have hx'U := (hFc.2.2 w' hw').2.1 hx'Sw
      have hx'B : x' ∈ B0 := by
        by_contra hnx'; have := ((hFull8_of_nB0 x' (mem_sdiff.mpr ⟨hx'U, hnx'⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, hx'Sw⟩, hw'no⟩)).1; omega
      have hx'nex : x' ≠ x := fun e =>
        ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 w'
          (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hww' (e ▸ hx'Sw)
      have hx'8 : C.load x' = 8 := ((C.bad0_mid_unique U (mem_filter.mp hx'B).2).2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, hx'Sw⟩, hw'no⟩)).1
      have hHv_sub : (univ.filter fun z => C.hit6 v z = 1) ⊆ S8 \ B0 := fun z hz => by
        have hznB : z ∉ B0 := fun hzB => by have := hvh0 z hzB; have := (mem_filter.mp hz).2; omega
        have hle := C.hS1 v (C.Out_sub_P hvo) (fun e => C.s_notMem_Out (e ▸ hvo)) x (hvS.symm ▸ hxB) (hvh0 x hxB)
          z (hvS.symm ▸ hznB) (mem_filter.mp hz).2
        have h8 := C.load_le8 z
        have hz8 : C.load z = 8 := by dsimp only [load, A] at hx8 h8 ⊢; omega
        exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ z, hz8⟩, hznB⟩
      have hHv_ge2 : 2 ≤ (univ.filter fun z => C.hit6 v z = 1).card := by
        have := C.hhit_lb v (C.Out_sub_P hvo); rw [C.hOut_d1 v hvo, hvq0] at this; omega
      have hdj : Disjoint ({x, x'} : Finset (Fin 6)) (univ.filter fun z => C.hit6 v z = 1) :=
        disjoint_left.mpr fun z h1 h2 => (mem_sdiff.mp (hHv_sub h2)).2 (by rcases mem_insert.mp h1 with rfl | h'; exact hxB; rw [mem_singleton.mp h']; exact hx'B)
      have hun_sub : ({x, x'} : Finset (Fin 6)) ∪ (univ.filter fun z => C.hit6 v z = 1) ⊆ S8 :=
        union_subset (insert_subset (mem_filter.mpr ⟨mem_univ x, hx8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ x', hx'8⟩)))
          (hHv_sub.trans sdiff_subset)
      have := card_le_card hun_sub; rw [card_union_of_disjoint hdj, card_pair hx'nex.symm] at this; omega
    · -- |B0| ≤ 2 => |U \ B0| ≥ 2! Since U \ B0 ⊆ S8 = {c8, x, y} and x ∈ B0, U \ B0 = {c8, y} and |B0| = 2!
      have hUB0_ge2 : 2 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU4]; omega
      have hU_nB_sub : U \ B0 ⊆ {c8, y} := fun z hz => by
        have hm : z ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ hUB0_sub_S8 hz
        rcases mem_insert.mp hm with rfl | h1; exact mem_insert_self _ _
        rcases mem_insert.mp h1 with rfl | h2; exact absurd hxB (mem_sdiff.mp hz).2
        exact mem_insert_of_mem h2
      have hUB0_eq : U \ B0 = {c8, y} := (eq_of_subset_of_card_le hU_nB_sub (by rw [card_pair hyc8.symm]; omega)).symm.symm
      have hy_UB0 : y ∈ U \ B0 := hUB0_eq ▸ mem_insert_of_mem (mem_singleton_self y)
      have hB0_2 : B0.card = 2 := by have := card_sdiff_of_subset hB0_sub; rw [hU4, hUB0_eq, card_pair hyc8.symm] at this; omega
      obtain ⟨z, hzB, hzx⟩ := exists_mem_ne (by omega : 1 < B0.card) x
      have hz_nS8 : z ∉ S8 := fun hzS => by
        rw [hS8_eq] at hzS; rcases mem_insert.mp hzS with rfl | h1; exact (mem_sdiff.mp hc8).2 hzB
        rcases mem_insert.mp h1 with rfl | h2; exact hzx rfl; exact (mem_sdiff.mp hy_UB0).2 (mem_singleton.mp h2 ▸ hzB)
      have hz7 : C.load z = 7 := by have := hU_ge7 z (mem_filter.mp hzB).1; have := C.load_le8 z; by_contra hne; exact hz_nS8 (mem_filter.mpr ⟨mem_univ z, by omega⟩)
      have hAz_Out : C.A z ⊆ C.Out := (C.bad0_mid_unique U (mem_filter.mp hzB).2).1 hz7
      have hkill_w' : ∀ c' ∈ U \ B0, ∀ w' ∈ C.A c' \ C.Out, w' ≠ w → False := fun c' hc' w' hw' hne => by
        have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
        have hFc' := hFull8_of_nB0 c' hc'
        apply hno_clean_w c' hc' w' hw'
        intro t htSw
        have htU := (hFc'.2.2 w' hw').2.1 htSw
        by_cases htB : t ∈ B0
        · exfalso
          have hB0_pair : B0 = {x, z} := (eq_of_subset_of_card_le (insert_subset hxB (singleton_subset_iff.mpr hzB)) (by rw [card_pair hzx.symm, hB0_2])).symm
          rw [hB0_pair] at htB; rcases mem_insert.mp htB with rfl | h2
          · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne htSw
          · exact hw'no (hAz_Out (mem_filter.mpr ⟨hw'P, mem_singleton.mp h2 ▸ htSw⟩))
        · exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, htB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, htSw⟩, hw'no⟩)).1
      have hAy_Out : C.A y ⊆ C.Out := by
        by_contra hns; obtain ⟨w', hw'⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
        exact hkill_w' y hy_UB0 w' hw' (fun e => (mem_sdiff.mp hy).2 (e ▸ (mem_filter.mp (mem_sdiff.mp hw').1).2))
      have hby6 : C.bSc y = 6 := by
        have hle := (card_le_card hAy_Out).trans C.hOut_le2; have := C.bSc_le6 y; dsimp only [load] at hy8; omega
      have hO2 : C.Out.card = 2 := by
        have hc : (C.A y).card = 2 := by dsimp only [load] at hy8; omega
        have := card_le_card hAy_Out; have := C.hOut_le2; omega
      have hAy_eq : C.A y = C.Out := eq_of_subset_of_card_le hAy_Out (by dsimp only [load] at hy8; omega)
      have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
        by_contra hno; push Not at hno
        have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc =>
          mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
        have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
      obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
      have hy_neb6 : y ≠ b6 := fun e => (mem_sdiff.mp hy_UB0).2 (e.symm ▸ hb6B)
      have hc8_neb6 : c8 ≠ b6 := fun e => (mem_sdiff.mp hc8).2 (e.symm ▸ hb6B)
      have hc8_5 : C.bSc c8 = 5 := C.bSc_eq5_of_ne_two_b6 hy_neb6 hby6 hb6_6 hyc8.symm hc8_neb6
      have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
      have hAc8_mid1 : (C.A c8 \ C.Out).card ≤ 1 := by
        by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A c8 \ C.Out).card) w
        exact hkill_w' c8 hc8 w' hw' hne
      have hOut_sub_Ac8 : C.Out ⊆ C.A c8 := by
        have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
        have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out))
        have hi2 : (C.A c8 ∩ C.Out).card = 2 := by omega
        exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
      have hB0_has5 : ∃ b5 ∈ B0, C.bSc b5 = 5 := by
        by_contra hno; push Not at hno
        have hx6 := (C.hbSc_56 x).resolve_left (hno x hxB); have hz6 := (C.hbSc_56 z).resolve_left (hno z hzB)
        have hy_nex : y ≠ x := fun e => (mem_sdiff.mp hy_UB0).2 (e.symm ▸ hxB)
        have hy_nez : y ≠ z := fun e => (mem_sdiff.mp hy_UB0).2 (e.symm ▸ hzB)
        have := C.bSc_eq5_of_ne_two_b6 hzx.symm hx6 hz6 hy_nex hy_nez; omega
      obtain ⟨b5, hb5B, hb5_5⟩ := hB0_has5
      have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
      obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      have hv1y : y ∈ C.Sch v1 := by have : v1 ∈ C.A y := hAy_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
      have hv1c8 : c8 ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ac8 hv1O)).2
      have hv1b5 : b5 ∈ C.Sch v1 := (hb5_Bad.2 v1 hv1O).1
      have h3le := card_le_card (insert_subset hv1y (insert_subset hv1c8 (singleton_subset_iff.mpr hv1b5)))
      have hyb5 : y ≠ b5 := fun e => (mem_sdiff.mp hy_UB0).2 (e ▸ hb5B)
      have hc8b5 : c8 ≠ b5 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb5B)
      rw [card_insert_of_notMem (by simp [hyc8, hyb5]), card_pair hc8b5, C.hSch_card v1,
        C.hneed v1, if_pos (C.Out_sub_P hv1O), if_pos hv1O, hv1q] at h3le; omega
  have hSL42 : 42 ≤ ∑ x : Fin 6, C.load x := by
    have hsp := sum_sdiff (subset_univ S8) (f := C.load)
    have h1 : 8 * S8.card = ∑ x ∈ S8, C.load x := by
      rw [sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul, mul_comm]
    have h2 : 5 * (univ \ S8).card ≤ ∑ x ∈ univ \ S8, C.load x := by
      calc 5 * (univ \ S8).card = ∑ _x ∈ univ \ S8, 5 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun x _ => (C.bSc_ge5 x).trans (C.load_ge_bSc x)
    have h3 : (univ \ S8).card = 6 - S8.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    have hle6 : S8.card ≤ 6 := (card_le_card (subset_univ _)).trans (by rw [card_univ, Fintype.card_fin])
    omega
  have hall_pos : ∀ v ∈ C.P, 1 ≤ C.need6 v := fun v hv => by
    rw [C.hneed v, if_pos hv]; have hd := C.hd1 v hv; have hq := C.hq_le v hv
    by_cases ho : v ∈ C.Out
    · rw [if_pos ho]; omega
    · rw [if_neg ho]; by_cases e : v = C.s
      · subst e; rw [if_pos rfl]
        by_contra hlt
        have hs0 : C.need6 C.s = 0 := by rw [C.hneed C.s, if_pos hv, if_neg ho, if_pos rfl]; omega
        have hqs1 : C.q4 C.s = 1 := by omega
        have hall_q : ∀ y ∈ C.P, C.q4 y = 1 := fun y hy => by
          have := C.hs_max y hy; have := C.hd1 y hy; have := C.hq_le y hy
          have := (C.need6_s_le2_sum_load (by omega)).1 C.s C.hsP; omega
        have hsq : ∑ y ∈ C.P, C.q4 y = C.P.card := by rw [sum_congr rfl hall_q, sum_const, smul_eq_mul, mul_one]
        have hsd : ∑ y ∈ C.P, C.dT y = C.P.card := by rw [sum_congr rfl (C.need6_s_le2_sum_load (by omega)).1, sum_const, smul_eq_mul, mul_one]
        have hN := C.sum_need_eq; have hL := C.sum_load_eq; have := C.hP_le6; have := C.hOut_le2; omega
      · rw [if_neg e]; omega
  have hP_ge5 : 5 ≤ C.P.card := by
    by_contra hlt
    have hP4 : C.P.card ≤ 4 := by omega
    have hO1 : C.Out.card ≤ 1 := C.hOut_P5 (by omega)
    obtain ⟨c8, hc8, _, _⟩ := hex_mid
    have hFc := hFull8_of_nB0 c8 hc8
    have hAc2 : 2 ≤ (C.A c8).card := by have h1 := hFc.1; have h2 := C.bSc_le6 c8; dsimp only [load] at h1; omega
    have hsd2 : 2 ≤ ∑ v ∈ C.P, C.dT v := by
      have hall1 : ∀ v ∈ C.A c8, C.dT v = 1 := fun v hv =>
        if ho : v ∈ C.Out then C.hOut_d1 v ho else hmid_dT1 c8 hc8 v (mem_sdiff.mpr ⟨hv, ho⟩)
      calc 2 ≤ (C.A c8).card := hAc2
        _ = ∑ _v ∈ C.A c8, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ = ∑ v ∈ C.A c8, C.dT v := sum_congr rfl fun v hv => (hall1 v hv).symm
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hN := C.sum_need_eq; have hL := C.sum_load_eq
    have hP_eq4 : C.P.card = 4 := by omega
    by_cases hsd3 : 3 ≤ ∑ v ∈ C.P, C.dT v
    · have hSL42_eq : ∑ x : Fin 6, C.load x = 42 := by omega
      obtain ⟨S4, hS4_sub, hS4_4⟩ := exists_subset_card_eq hS8_ge4
      have hcomp2 : (univ \ S4).card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hS4_4]
      obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (univ \ S4).card)
      have hcomp_eq : univ \ S4 = {p, q} := (eq_of_subset_of_card_le (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq, hcomp2])).symm
      have hoth8 : ∀ x : Fin 6, x ≠ p → x ≠ q → C.load x = 8 := fun x hxp hxq =>
        (mem_filter.mp (hS4_sub (by by_contra hn; have hm : x ∈ ({p, q} : Finset (Fin 6)) := hcomp_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩; rcases mem_insert.mp hm with rfl | h'; exact hxp rfl; exact hxq (mem_singleton.mp h')))).2
      have hsum_pq : C.load p + C.load q + 32 = 42 := by
        have hsp := sum_sdiff (subset_univ ({p, q} : Finset (Fin 6))) (f := C.load)
        have h4s : ∑ x ∈ univ \ ({p, q} : Finset (Fin 6)), C.load x = 32 := by
          rw [sum_congr rfl fun x hx => hoth8 x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
            (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))),
            sum_const, smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hpq]
        rw [sum_pair hpq, h4s, hSL42_eq] at hsp; omega
      have hp5 : C.load p = 5 := by have := (C.bSc_ge5 p).trans (C.load_ge_bSc p); have := (C.bSc_ge5 q).trans (C.load_ge_bSc q); omega
      have hq5 : C.load q = 5 := by have := (C.bSc_ge5 p).trans (C.load_ge_bSc p); have := (C.bSc_ge5 q).trans (C.load_ge_bSc q); omega
      have hAp0 : C.A p = ∅ := card_eq_zero.mp (by have := C.bSc_ge5 p; dsimp only [load] at hp5; omega)
      have hAq0 : C.A q = ∅ := card_eq_zero.mp (by have := C.bSc_ge5 q; dsimp only [load] at hq5; omega)
      have hle2 := C.no_two_le6_outside_S8 hpq (by omega) (by omega) hoth8 (fun v hv => hall_pos v (mem_sdiff.mp hv).1)
      rw [hAp0, hAq0, union_empty, sdiff_empty, hP_eq4] at hle2; omega
    · -- ∑ dT = 2 on P (size 4) => TWO dT=0 vertices s and w0 ≠ s!
      have hsd2_eq : ∑ v ∈ C.P, C.dT v = 2 := by omega
      have hsd0 : C.dT C.s = 0 := by
        by_contra hne
        have hs2 : C.need6 C.s ≤ 2 := by rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]; have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
        have h4 : ∑ v ∈ C.P, C.dT v = 4 := by rw [sum_congr rfl (C.need6_s_le2_sum_load hs2).1, sum_const, smul_eq_mul, hP_eq4, mul_one]
        omega
      obtain ⟨_, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
      obtain ⟨w0, hw0P, hw0nes, hw0d0⟩ : ∃ w0 ∈ C.P, w0 ≠ C.s ∧ C.dT w0 = 0 := by
        by_contra hall; push Not at hall
        have h3 : 3 = ∑ v ∈ C.P.erase C.s, C.dT v := by
          calc 3 = (C.P.erase C.s).card := by rw [card_erase_of_mem C.hsP, hP_eq4]
            _ = ∑ _v ∈ C.P.erase C.s, 1 := by rw [sum_const, smul_eq_mul, mul_one]
            _ = ∑ v ∈ C.P.erase C.s, C.dT v := sum_congr rfl fun v hv => by
                have := C.hd1 v (mem_of_mem_erase hv); have := hall v (mem_of_mem_erase hv) (mem_erase.mp hv).1; omega
        have hsp := sum_erase_add C.P C.dT C.hsP; omega
      have hw0no : w0 ∉ C.Out := fun h => by have := C.hOut_d1 w0 h; omega
      have hw0q0 : C.q4 w0 = 0 := by have := C.hq_le w0 hw0P; omega
      have hw0n4 : C.need6 w0 = 4 := by rw [C.hneed w0, if_pos hw0P, if_neg hw0no, if_neg hw0nes, hw0d0, hw0q0]
      have hw0_sub : C.Sch w0 ⊆ (univ \ U) ∪ B0 := fun x hx => by
        by_cases hxU : x ∈ U
        · refine mem_union_right _ ?_; by_contra hnxB
          have := hmid_dT1 x (mem_sdiff.mpr ⟨hxU, hnxB⟩) w0 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw0P, hx⟩, hw0no⟩); omega
        · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_univ x, hxU⟩)
      have hB0_le2 : B0.card ≤ 2 := (C.bad0_card_bounds U).2.2 hO1
      have hcard_rhs : ((univ \ U) ∪ B0).card ≤ 4 :=
        (card_union_le _ _).trans (by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]; omega)
      have hw0_eq : C.Sch w0 = (univ \ U) ∪ B0 := eq_of_subset_of_card_le hw0_sub (by rw [C.hSch_card w0, hw0n4]; exact hcard_rhs)
      have hSs_sub : C.Sch C.s ⊆ univ \ U := fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
        by_cases hxB : x ∈ B0
        · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w0
            (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw0P, hw0_eq.symm ▸ mem_union_right _ hxB⟩, hw0no⟩)).2 C.s
            (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hw0nes.symm hx
        · exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)⟩
      have := card_le_card hSs_sub; rw [C.hSch_card C.s, hsn3, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4] at this; omega
  obtain ⟨hsd0, hfs1, hsn3, c_lo, c_7, hlo7, hlo6, hc7_7, hS8_eq⟩ := C.S8_ge4_imp_dT0_and_lo7 hP_ge5 hall_pos hS8_ge4
  change S8 = univ \ {c_lo, c_7} at hS8_eq
  have hlo_nU : c_lo ∉ U := fun h => by have := hU_ge7 c_lo h; omega
  have hS8_4 : S8.card = 4 := by rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
  have hlo_s_info : c_lo ∈ C.Sch C.s → C.bSc c_lo = 5 ∧ C.load c_lo = 6 ∧ C.A c_lo = {C.s} ∧ ∑ x : Fin 6, C.load x = 45 := fun hlos => by
    have h1 : 1 ≤ (C.A c_lo).card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, hlos⟩⟩
    have hb5 : C.bSc c_lo = 5 := by have := C.bSc_ge5 c_lo; dsimp only [load] at hlo6; omega
    have hl6 : C.load c_lo = 6 := by dsimp only [load] at hlo6 ⊢; omega
    have hAlo : C.A c_lo = {C.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hlos⟩))
      (by have hc1 : (C.A c_lo).card = 1 := by dsimp only [load] at hl6; omega
          change (C.A c_lo).card ≤ ({C.s} : Finset (Fin 13)).card; rw [card_singleton, hc1])).symm
    have hSL : ∑ x : Fin 6, C.load x = 45 := by
      have hsp := sum_sdiff (subset_univ ({c_lo, c_7} : Finset (Fin 6))) (f := C.load)
      have h4s : ∑ x ∈ univ \ ({c_lo, c_7} : Finset (Fin 6)), C.load x = 32 := by
        rw [← hS8_eq, sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul, hS8_4]
      rw [sum_pair hlo7, hl6, hc7_7, h4s] at hsp; omega
    exact ⟨hb5, hl6, hAlo, hSL⟩
  have hlo_ns_info : c_lo ∉ C.Sch C.s → ∀ c ∈ S8, c ∉ C.forb6 C.s := fun hlons c hcS8 hcf => by
    obtain ⟨c8, hc8⟩ := card_pos.mp (by
      have hsd := card_sdiff_add_card_inter (C.Sch C.s) S8
      have hle : (C.Sch C.s \ S8).card ≤ 2 := (card_le_card fun x hx => by
        by_contra hn; exact (mem_sdiff.mp hx).2 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)).trans (by rw [card_pair hlo7])
      rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ S8).card)
    have hc8_8 := (mem_filter.mp (mem_inter.mp hc8).2).2
    have hlo_fs : c_lo ∈ C.forb6 C.s := by
      by_contra hnf; have hle := C.hS0 C.s C.hsP c8 (mem_inter.mp hc8).1 c_lo hlons hnf; dsimp only [load, A] at hc8_8 hlo6; omega
    have hne : c ≠ c_lo := fun e => by have := (mem_filter.mp hcS8).2; rw [e] at this; omega
    have := card_le_card (insert_subset hcf (singleton_subset_iff.mpr hlo_fs)); rw [card_pair hne, hfs1] at this; omega
  have hclean_w_kill : ∀ c8 ∈ U \ B0, ∀ w ∈ C.A c8 \ C.Out, (∀ x ∈ C.Sch w, C.hit6 w x = 0) →
      (∀ y ∈ S8, y ∉ C.Sch w → y ∈ C.Sch C.s →
        C.Sch w = {c8} ∧ C.q4 w = 1 ∧ c8 ∈ C.forb6 C.s ∧ C.forb6 w = {c_lo, c_7}) := by
    intro c8 hc8 w hw hall0 y hyS8 hynSw hys
    have hFc := hFull8_of_nB0 c8 hc8
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    have hwd := hmid_dT1 c8 hc8 w hw
    have hall8 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 ∧ C.load x = 8 := fun x hx => by
      refine ⟨hall0 x hx, ?_⟩
      have hxU := (hFc.2.2 w hw).2.1 hx
      by_cases hxB : x ∈ B0
      · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
      · exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hxB⟩)).1
    obtain ⟨hdj, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
    have heqS8 : (univ.filter fun x => C.hit6 w x = 1) ∪ C.Sch w = S8 := eq_of_subset_of_card_le hsub8 (by omega)
    have hy_hit : C.hit6 w y = 1 := (mem_filter.mp ((mem_union.mp (heqS8.symm ▸ hyS8)).resolve_right hynSw)).2
    have hSw_sub_fs : C.Sch w ⊆ C.forb6 C.s := fun x hx => by
      have hx_ns : x ∉ C.Sch C.s := by
        have hxU := (hFc.2.2 w hw).2.1 hx
        by_cases hxB : x ∈ B0
        · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).2 C.s
            (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
        · exact fun h => (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      exact (C.hS_s w hwP hwnes x hx (hall0 x hx) y hys hynSw hy_hit).resolve_left hx_ns
    have hSw1 : (C.Sch w).card = 1 := by
      have h1 := card_pos.mpr ⟨c8, (mem_filter.mp hwA).2⟩
      have hle := card_le_card hSw_sub_fs; omega
    have hSw_eq : C.Sch w = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hwA).2) (by rw [card_singleton, hSw1])).symm
    have hwq1 : C.q4 w = 1 := by
      have hc1 : C.need6 w = 1 := by rw [← C.hSch_card w, hSw1]
      rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hc1; omega
    have hfw_sub : C.forb6 w ⊆ {c_lo, c_7} := fun x hxf => by
      by_contra hn
      have hm : x ∈ (univ.filter fun z => C.hit6 w z = 1) ∪ C.Sch w := heqS8.symm ▸ hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
      rcases mem_union.mp hm with h1 | h2
      · exact (C.hhit_dT w x (mem_filter.mp h1).2).2 hxf
      · exact disjoint_left.mp (C.hSch_disj w) h2 hxf
    have hfw_eq : C.forb6 w = {c_lo, c_7} := eq_of_subset_of_card_le hfw_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 w hwP hwq1])
    exact ⟨hSw_eq, hwq1, hSw_sub_fs (mem_filter.mp hwA).2, hfw_eq⟩
  have hcol_lo7 : c_lo ∈ C.Sch C.s → ∀ w ∈ C.P, C.q4 w = 1 → C.forb6 w = {c_lo, c_7} →
      C.colOf w = c_lo ∧ C.colB w = some c_7 ∧ C.bSc c_7 = 6 := fun hlos w hwP hwq1 hfw => by
    have hlo_b5 := (hlo_s_info hlos).1
    cases hcb : C.colB w with
    | none => exfalso; have := (C.hcolB_none.2 w hwP (by have := C.hq_le w hwP; have := C.hd1 w hwP; omega) hcb).2; omega
    | some cb =>
      have hcb6 : C.bSc cb = 6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
      have hf := C.hforb_eq w hwP; rw [hcb] at hf; dsimp only at hf
      have hcb_7 : cb = c_7 := (mem_insert.mp (hfw ▸ hf ▸ mem_insert_of_mem (mem_singleton_self cb))).resolve_left (fun e => by rw [e] at hcb6; omega) |> mem_singleton.mp
      have hcol_lo : C.colOf w = c_lo := (mem_insert.mp (hfw ▸ hf ▸ mem_insert_self _ _)).resolve_right
        (fun e => (C.hcolB_some w hwP cb hcb).2.1 (hcb_7.trans (mem_singleton.mp e).symm))
      exact ⟨hcol_lo, hcb_7 ▸ rfl, hcb_7 ▸ hcb6⟩
  have hno_Out_c7 : c_lo ∈ C.Sch C.s → ∀ w ∈ C.P \ C.Out, C.colOf w = c_lo → C.colB w = some c_7 →
      ∀ v ∈ C.Out, C.q4 v = 1 → C.colB v = some c_7 → (∃ x ∈ C.Sch v, C.load x = 8) → False :=
    fun hlos w hw hw_col hw_cb v hvo hvq hv_cb ⟨x, hxSv, hx8⟩ => by
      have hvP := C.Out_sub_P hvo; have hwP := (mem_sdiff.mp hw).1
      have hAlo := (hlo_s_info hlos).2.2.1; have hl6 := (hlo_s_info hlos).2.1
      have hlo_nv : c_lo ∉ C.Sch v := fun h => by
        have hv_lo : v ∈ C.A c_lo := mem_filter.mpr ⟨hvP, h⟩
        rw [hAlo] at hv_lo; exact C.s_notMem_Out (mem_singleton.mp hv_lo ▸ hvo)
      have hlo_fv : c_lo ∈ C.forb6 v := by
        by_contra hnf; have hle := C.hS0 v hvP x hxSv c_lo hlo_nv hnf; dsimp only [load, A] at hx8 hl6; omega
      have hf := C.hforb_eq v hvP; rw [hv_cb] at hf; dsimp only at hf
      have hlo_in : c_lo ∈ ({C.colOf v, c_7} : Finset (Fin 6)) := hf ▸ hlo_fv
      have hv_col : C.colOf v = c_lo := ((mem_insert.mp hlo_in).resolve_right (fun e => hlo7 (mem_singleton.mp e))).symm
      exact C.hlin_col v hvP w hwP (fun e => (mem_sdiff.mp hw).2 (e ▸ hvo)) c_7 hv_cb hw_cb (hv_col.trans hw_col.symm)
  by_cases hc7U : c_7 ∈ U
  · -- Case A: c_7 ∈ U => c_7 ∈ B0, A c_7 ⊆ Out, c_7 ∉ Sch s, and Uᶜ = {c_lo, h} with load h = 8!
    have hc7B : c_7 ∈ B0 := mem_filter.mpr ⟨hc7U, (C.fails_imp U (by omega) c_7 hc7U (hfail c_7 hc7U)).resolve_right (fun hF => by have := hF.1; omega)⟩
    have hAc7_Out : C.A c_7 ⊆ C.Out := (C.bad0_mid_unique U (mem_filter.mp hc7B).2).1 hc7_7
    have hc7_ns : c_7 ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAc7_Out (mem_filter.mpr ⟨C.hsP, h⟩))
    have hUc_card : (univ \ U).card = 2 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU4]
    have hlo_Uc : c_lo ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ c_lo, hlo_nU⟩
    obtain ⟨h, hhUc, hh_lo⟩ := exists_mem_ne (by omega : 1 < (univ \ U).card) c_lo
    have hUc_eq : univ \ U = {c_lo, h} := (eq_of_subset_of_card_le (insert_subset hlo_Uc (singleton_subset_iff.mpr hhUc)) (by rw [card_pair hh_lo.symm, hUc_card])).symm
    have hh_nU : h ∉ U := (mem_sdiff.mp hhUc).2
    have hh_ne7 : h ≠ c_7 := fun e => hh_nU (e ▸ hc7U)
    have hh_S8 : h ∈ S8 := hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ h, by simp [hh_lo, hh_ne7]⟩
    have hSs_sub : C.Sch C.s ⊆ ({c_lo, h} : Finset (Fin 6)) ∪ B0.erase c_7 := fun x hx => by
      by_cases hxU : x ∈ U
      · refine mem_union_right _ (mem_erase.mpr ⟨fun e => hc7_ns (e ▸ hx), ?_⟩)
        by_contra hnxB; exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)
      · exact mem_union_left _ (hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxU⟩)
    have hB0_er_S8 : ∀ b ∈ B0.erase c_7, b ∈ S8 := fun b hb => by
      have hb_nelo : b ≠ c_lo := fun e => hlo_nU (e ▸ (mem_filter.mp (mem_of_mem_erase hb)).1)
      exact hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ b, by simp [hb_nelo, (mem_erase.mp hb).1]⟩
    by_cases hlos : c_lo ∈ C.Sch C.s
    · -- Subcase A2: c_lo ∈ Sch s! Since |Sch s| = 3 and |{c_lo, h}| = 2, ∃ b1 ∈ Sch s ∩ B0.erase c_7!
      obtain ⟨b1, hb1⟩ := card_pos.mp (by
        have hsd := card_sdiff_add_card_inter (C.Sch C.s) (B0.erase c_7)
        have hle : (C.Sch C.s \ B0.erase c_7).card ≤ 2 := (card_le_card fun x hx =>
          (mem_union.mp (hSs_sub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2).trans (by rw [card_pair hh_lo.symm])
        rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ B0.erase c_7).card)
      have hb1_s := (mem_inter.mp hb1).1; have hb1_er := (mem_inter.mp hb1).2
      have hb1B := mem_of_mem_erase hb1_er
      have hb1_mid_no : ∀ w ∈ C.P \ C.Out, w ≠ C.s → b1 ∉ C.Sch w := fun w hw hnes =>
        ((C.bad0_mid_unique U (mem_filter.mp hb1B).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hb1_s⟩, C.s_notMem_Out⟩)).2 w hw hnes
      by_cases hB3 : B0.card = 3
      · -- |B0| = 3: B0 = {c_7, b1, b2}, U \ B0 = {c8} (bSc c8 = 5, |A c8| = 3, |A c8 \ Out| ≥ 2)!
        obtain ⟨hO2, b5, hb5B, hb5_5, hall6, hout5, v, hvo, hvq0, hvS, hvh0, v', hv'O, hv'ne, hv'q1, hv'b5, hv'h0, hv'sub⟩ :=
          C.bad0_card3_struct U hB3
        change C.Sch v = B0 at hvS
        obtain ⟨c8, hc8⟩ := card_pos.mp (by omega : 0 < (U \ B0).card)
        have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8)
          (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU4, hB3])).symm
        have hFc := hFull8_of_nB0 c8 hc8
        have hc8_b5 : C.bSc c8 = 5 := hout5 c8 (mem_sdiff.mp hc8).2
        have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
        have hv_nc8 : v ∉ C.A c8 := fun h => (mem_sdiff.mp hc8).2 (hvS ▸ (mem_filter.mp h).2)
        have hAc8_mid2 : 2 ≤ (C.A c8 \ C.Out).card := by
          have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
          have hle := card_le_card (show C.A c8 ∩ C.Out ⊆ C.Out.erase v from fun u hu =>
            mem_erase.mpr ⟨fun e => hv_nc8 (e ▸ (mem_inter.mp hu).1), (mem_inter.mp hu).2⟩)
          rw [card_erase_of_mem hvo, hO2] at hle; omega
        obtain ⟨b2, hb2_er, hb21⟩ := exists_mem_ne (by rw [card_erase_of_mem hc7B, hB3]; omega : 1 < (B0.erase c_7).card) b1
        have hb2B := mem_of_mem_erase hb2_er
        have hB0_eq : B0 = {c_7, b1, b2} := (eq_of_subset_of_card_le
          (insert_subset hc7B (insert_subset hb1B (singleton_subset_iff.mpr hb2B)))
          (by rw [card_insert_of_notMem (by simp [(mem_erase.mp hb1_er).1.symm, (mem_erase.mp hb2_er).1.symm]), card_pair hb21.symm, hB3])).symm
        have hex_w1 : ∃ w1 ∈ C.A c8 \ C.Out, b2 ∉ C.Sch w1 := by
          obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (C.A c8 \ C.Out).card)
          by_cases h1 : b2 ∈ C.Sch u1
          · refine ⟨u2, hu2, ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 u1
              (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu1).1).1, h1⟩, (mem_sdiff.mp hu1).2⟩)).2 u2
              (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hu2).1).1, (mem_sdiff.mp hu2).2⟩) hu12.symm⟩
          · exact ⟨u1, hu1, h1⟩
        obtain ⟨w1, hw1, hb2_nw1⟩ := hex_w1
        have hw1A := (mem_sdiff.mp hw1).1; have hw1no := (mem_sdiff.mp hw1).2
        have hw1P := (mem_filter.mp hw1A).1; have hw1nes : w1 ≠ C.s := fun e => hFc.2.1 (e ▸ hw1A)
        have hSw1_eq : C.Sch w1 = {c8} := eq_of_subset_of_card_le
          (fun x hx => by
            have hxU := (hFc.2.2 w1 hw1).2.1 hx
            by_cases hxB : x ∈ B0
            · exfalso; rw [hB0_eq] at hxB
              rcases mem_insert.mp hxB with rfl | h1; exact hw1no (hAc7_Out (mem_filter.mpr ⟨hw1P, hx⟩))
              rcases mem_insert.mp h1 with rfl | h2; exact hb1_mid_no w1 (mem_sdiff.mpr ⟨hw1P, hw1no⟩) hw1nes hx
              exact hb2_nw1 (mem_singleton.mp h2 ▸ hx)
            · exact hUB0_eq ▸ mem_sdiff.mpr ⟨hxU, hxB⟩)
          (by rw [card_singleton]; exact card_pos.mpr ⟨c8, (mem_filter.mp hw1A).2⟩)
        have hall0_w1 : ∀ x ∈ C.Sch w1, C.hit6 w1 x = 0 := fun x hx => by
          rw [hSw1_eq] at hx; rw [mem_singleton.mp hx]; exact (hFc.2.2 w1 hw1).1
        obtain ⟨_, hw1q1, _, hfw1⟩ := hclean_w_kill c8 hc8 w1 hw1 hall0_w1 b1 (hB0_er_S8 b1 hb1_er)
          (by rw [hSw1_eq]; exact fun hm => (mem_sdiff.mp hc8).2 (mem_singleton.mp hm ▸ hb1B)) hb1_s
        obtain ⟨hw1_col, hw1_cb, hc7_6⟩ := hcol_lo7 hlos w1 hw1P hw1q1 hfw1
        have hb5_ne7 : b5 ≠ c_7 := fun e => by rw [e] at hb5_5; omega
        have hb5_load8 : C.load b5 = 8 := (mem_filter.mp (hB0_er_S8 b5 (mem_erase.mpr ⟨hb5_ne7, hb5B⟩))).2
        cases hcb : C.colB v' with
        | none => have := (C.hcolB_none.2 v' (C.Out_sub_P hv'O) (C.hOut_d1 v' hv'O) hcb).2; omega
        | some cb =>
          have hcb6 : C.bSc cb = 6 := (C.hcolB_some v' (C.Out_sub_P hv'O) cb hcb).2.2.mp hv'q1
          by_cases e : cb = c_7
          · exact hno_Out_c7 hlos w1 (mem_sdiff.mpr ⟨hw1P, hw1no⟩) hw1_col hw1_cb v' hv'O hv'q1 (e ▸ hcb) ⟨b5, hv'b5, hb5_load8⟩
          · -- cb ∈ B0 \ {b5, c_7} (since hout5 says outside B0 has bSc = 5!), and cb ∈ forb6 v' => cb ∉ hit v' and cb ∉ Sch v'!
            have hcbB : cb ∈ B0 := by by_contra hn; have := hout5 cb hn; omega
            have hcb_f : cb ∈ C.forb6 v' := by rw [C.hforb_eq v' (C.Out_sub_P hv'O), hcb]; simp
            obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'b5 hv'h0
            have hsub2 : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' ⊆ {c8, h} := fun x hx => by
              have hx8 : C.load x = 8 := by have := hge x hx; have := C.load_le8 x; omega
              have hxne_cb : x ≠ cb := fun e' => (C.hhit_dT v' x (mem_filter.mp (mem_sdiff.mp hx).1).2).2 (e' ▸ hcb_f)
              have hxne_b5 : x ≠ b5 := fun e' => (mem_sdiff.mp hx).2 (e' ▸ hv'b5)
              have hxne_7 : x ≠ c_7 := fun e' => by rw [e'] at hx8; omega
              have hxne_lo : x ≠ c_lo := fun e' => by rw [e'] at hx8; omega
              by_cases hxU : x ∈ U
              · by_cases hxB : x ∈ B0
                · exfalso
                  have hB0_3 : B0 = {c_7, b5, cb} := (eq_of_subset_of_card_le
                    (insert_subset hc7B (insert_subset hb5B (singleton_subset_iff.mpr hcbB)))
                    (by rw [card_insert_of_notMem (by simp [hb5_ne7.symm, Ne.symm e]), card_pair (fun e' => by rw [e'] at hb5_5; omega), hB3])).symm
                  rw [hB0_3] at hxB; rcases mem_insert.mp hxB with rfl | h1; exact hxne_7 rfl
                  rcases mem_insert.mp h1 with rfl | h2'; exact hxne_b5 rfl; exact hxne_cb (mem_singleton.mp h2')
                · have hx_eq : x = c8 := mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨hxU, hxB⟩)
                  rw [hx_eq]; exact mem_insert_self _ _
              · have hm : x ∈ ({c_lo, h} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxU⟩
                exact mem_insert_of_mem ((mem_insert.mp hm).resolve_left hxne_lo)
            have hc8h : c8 ≠ h := fun e' => hh_nU (e' ▸ (mem_sdiff.mp hc8).1)
            have heq2 : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' = {c8, h} := eq_of_subset_of_card_le hsub2 (by rw [card_pair hc8h]; omega)
            have hc8_nSv' : c8 ∉ C.Sch v' := (mem_sdiff.mp (heq2.symm ▸ mem_insert_self _ _)).2
            have hc7_nSv' : c_7 ∉ C.Sch v' := fun h' => by
              have hv'7 : v' ∈ C.A c_7 := mem_filter.mpr ⟨C.Out_sub_P hv'O, h'⟩
              have hv7 : v ∈ C.A c_7 := mem_filter.mpr ⟨C.Out_sub_P hvo, hvS.symm ▸ hc7B⟩
              have h2le := card_le_card (insert_subset hv'7 (singleton_subset_iff.mpr hv7))
              rw [card_pair hv'ne] at h2le; dsimp only [load] at hc7_7; omega
            have hSv'_sub : C.Sch v' ⊆ {b5} := fun x hx => by
              have hxU := hv'sub hx
              by_cases hxB : x ∈ B0
              · have hB0_3 : B0 = {c_7, b5, cb} := (eq_of_subset_of_card_le
                  (insert_subset hc7B (insert_subset hb5B (singleton_subset_iff.mpr hcbB)))
                  (by rw [card_insert_of_notMem (by simp [hb5_ne7.symm, Ne.symm e]), card_pair (fun e' => by rw [e'] at hb5_5; omega), hB3])).symm
                rw [hB0_3] at hxB; rcases mem_insert.mp hxB with rfl | h1; exact absurd hx hc7_nSv'
                rcases mem_insert.mp h1 with rfl | h2'; exact mem_singleton_self _
                exact absurd (mem_singleton.mp h2' ▸ hcb_f) (disjoint_left.mp (C.hSch_disj v') hx)
              · exact absurd (mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨hxU, hxB⟩) ▸ hx) hc8_nSv'
            have hle1 := card_le_card hSv'_sub
            rw [card_singleton, C.hSch_card v', C.hneed v', if_pos (C.Out_sub_P hv'O), if_pos hv'O, hv'q1] at hle1; omega
      · -- |B0| = 2 (B0 = {c_7, b1}) => |U \ B0| = 2 ({c8, c8'}), Sch s = {c_lo, h, b1}!
        have hB0_2 : B0.card = 2 := by
          have hge2 : 2 ≤ B0.card := by
            rw [← card_pair (mem_erase.mp hb1_er).1]; exact card_le_card (insert_subset hb1B (singleton_subset_iff.mpr hc7B))
          omega
        have hB0_eq : B0 = {c_7, b1} := (eq_of_subset_of_card_le
          (insert_subset hc7B (singleton_subset_iff.mpr hb1B)) (by rw [card_pair (mem_erase.mp hb1_er).1.symm, hB0_2])).symm
        have hUB0_2 : (U \ B0).card = 2 := by rw [card_sdiff_of_subset hB0_sub, hU4, hB0_2]
        obtain ⟨c8, hc8, c8', hc8', hne8⟩ := one_lt_card.mp (by omega : 1 < (U \ B0).card)
        have hUB0_eq : U \ B0 = {c8, c8'} := (eq_of_subset_of_card_le (insert_subset hc8 (singleton_subset_iff.mpr hc8')) (by rw [card_pair hne8, hUB0_2])).symm
        have hmid_all : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out,
            C.Sch w = {c} ∧ C.q4 w = 1 ∧ c ∈ C.forb6 C.s ∧ C.colOf w = c_lo ∧ C.colB w = some c_7 ∧ C.bSc c_7 = 6 := fun c hc w hw => by
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 c hc).2.1 (e ▸ hwA)
          have hSw_sub : C.Sch w ⊆ U \ B0 := fun x hx => mem_sdiff.mpr ⟨((hFull8_of_nB0 c hc).2.2 w hw).2.1 hx, fun hxB => by
            rw [hB0_eq] at hxB; rcases mem_insert.mp hxB with rfl | h'
            · exact hwno (hAc7_Out (mem_filter.mpr ⟨hwP, hx⟩))
            · exact hb1_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes (mem_singleton.mp h' ▸ hx)⟩
          have hall0 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 := fun x hx =>
            ((hFull8_of_nB0 x (hSw_sub hx)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
          have hb1_nSw : b1 ∉ C.Sch w := fun h => (mem_sdiff.mp (hSw_sub h)).2 hb1B
          obtain ⟨hSw_eq, hwq1, hc_fs, hfw⟩ := hclean_w_kill c hc w hw hall0 b1 (hB0_er_S8 b1 hb1_er) hb1_nSw hb1_s
          obtain ⟨hcol, hcb, hc7_6⟩ := hcol_lo7 hlos w hwP hwq1 hfw
          exact ⟨hSw_eq, hwq1, hc_fs, hcol, hcb, hc7_6⟩
        have hkill_one_Out : ∀ a b : Fin 6, a ∈ U \ B0 → b ∈ U \ B0 → a ≠ b →
            C.A a ⊆ C.Out → (C.A b \ C.Out).Nonempty → False := fun a b ha hb hab hAa_Out ⟨w, hw⟩ => by
          obtain ⟨_, _, _, hw_col, hw_cb, hc7_6⟩ := hmid_all b hb w hw
          have ha8 := (hFull8_of_nB0 a ha).1
          have hba6 : C.bSc a = 6 := by have := (card_le_card hAa_Out).trans C.hOut_le2; have := C.bSc_le6 a; dsimp only [load] at ha8; omega
          have hO2 : C.Out.card = 2 := by have hc : (C.A a).card = 2 := by dsimp only [load] at ha8; omega
                                          have := card_le_card hAa_Out; have := C.hOut_le2; omega
          have hAa_eq : C.A a = C.Out := eq_of_subset_of_card_le hAa_Out (by dsimp only [load] at ha8; omega)
          obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
            by_contra hall; push Not at hall
            have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
              mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
            have := card_le_card hsub; have := C.hOut_q0; omega
          have hv1a : a ∈ C.Sch v1 := by have : v1 ∈ C.A a := hAa_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
          cases hcb : C.colB v1 with
          | none => have := (C.hcolB_none.2 v1 (C.Out_sub_P hv1O) (C.hOut_d1 v1 hv1O) hcb).2; omega
          | some cb =>
            have hcb6 : C.bSc cb = 6 := (C.hcolB_some v1 (C.Out_sub_P hv1O) cb hcb).2.2.mp hv1q
            have hcb_nea : cb ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (by rw [C.hforb_eq v1 (C.Out_sub_P hv1O), hcb, e]; simp)
            have ha_ne7 : a ≠ c_7 := fun e => (mem_sdiff.mp ha).2 (e ▸ hc7B)
            have hcb_7 : cb = c_7 := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 hba6 hc7_6 hcb_nea hne; omega
            exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, (mem_sdiff.mp hw).2⟩)
              hw_col hw_cb v1 hv1O hv1q (hcb_7 ▸ hcb) ⟨a, hv1a, ha8⟩
        by_cases h0ne : (C.A c8 \ C.Out).Nonempty
        · by_cases h1ne : (C.A c8' \ C.Out).Nonempty
          · obtain ⟨w0, hw0⟩ := h0ne; obtain ⟨w1, hw1⟩ := h1ne
            have hfs0 := (hmid_all c8 hc8 w0 hw0).2.2.1; have hfs1' := (hmid_all c8' hc8' w1 hw1).2.2.1
            have := card_le_card (insert_subset hfs0 (singleton_subset_iff.mpr hfs1')); rw [card_pair hne8, hfs1] at this; omega
          · exact hkill_one_Out c8' c8 hc8' hc8 hne8.symm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne)) h0ne
        · by_cases h1ne : (C.A c8' \ C.Out).Nonempty
          · exact hkill_one_Out c8 c8' hc8 hc8' hne8 (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0ne)) h1ne
          · exact hno_two_Out c8 c8' hne8 (hFull8_of_nB0 c8 hc8).1 (hFull8_of_nB0 c8' hc8').1
              ⟨sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0ne), sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne)⟩
    · -- Subcase A1: c_lo ∉ Sch s => ∀ c ∈ S8, c ∉ forb6 s! And Sch s ⊆ {h} ∪ B0.erase c_7 => |B0| = 3 and B0.erase c_7 ⊆ Sch s!
      have hSs_sub' : C.Sch C.s ⊆ insert h (B0.erase c_7) := fun x hx => by
        rcases mem_union.mp (hSs_sub hx) with h1 | h2
        · exact mem_insert.mpr (Or.inl ((mem_insert.mp h1).resolve_left (fun e => hlos (e ▸ hx)) |> mem_singleton.mp))
        · exact mem_insert_of_mem h2
      have hcard_er : (B0.erase c_7).card = 2 := by
        have hle := (card_le_card hSs_sub').trans (card_insert_le _ _)
        rw [C.hSch_card C.s, hsn3] at hle
        have hle2 : (B0.erase c_7).card ≤ 2 := by rw [card_erase_of_mem hc7B]; omega
        omega
      have hB3 : B0.card = 3 := by rw [card_erase_of_mem hc7B] at hcard_er; omega
      have hSs_eq : C.Sch C.s = insert h (B0.erase c_7) := eq_of_subset_of_card_le hSs_sub'
        (by rw [card_insert_of_notMem (fun hm => hh_nU (mem_filter.mp (mem_of_mem_erase hm)).1), hcard_er, C.hSch_card C.s, hsn3])
      obtain ⟨c8, hc8, w, hw⟩ := hex_mid
      have hFc := hFull8_of_nB0 c8 hc8
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8)
        (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU4, hB3])).symm
      have hSw_eq : C.Sch w = {c8} := eq_of_subset_of_card_le
        (fun x hx => by
          have hxU := (hFc.2.2 w hw).2.1 hx
          by_cases hxB : x ∈ B0
          · exfalso
            by_cases e : x = c_7
            · exact hwno (hAc7_Out (mem_filter.mpr ⟨hwP, e ▸ hx⟩))
            · have hxs : x ∈ C.Sch C.s := hSs_eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨e, hxB⟩)
              exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hxs⟩, C.s_notMem_Out⟩)).2 w
                (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes hx
          · exact hUB0_eq ▸ mem_sdiff.mpr ⟨hxU, hxB⟩)
        (by rw [card_singleton]; exact card_pos.mpr ⟨c8, (mem_filter.mp hwA).2⟩)
      have hall0 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 := fun x hx => by rw [hSw_eq] at hx; rw [mem_singleton.mp hx]; exact (hFc.2.2 w hw).1
      obtain ⟨_, _, hc8_fs, _⟩ := hclean_w_kill c8 hc8 w hw hall0 h hh_S8
        (by rw [hSw_eq]; exact fun hm => hh_nU (mem_singleton.mp hm ▸ (mem_sdiff.mp hc8).1)) (hSs_eq.symm ▸ mem_insert_self _ _)
      exact hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) hc8_fs
  · -- Case B: c_7 ∉ U => S8 = U and Uᶜ = {c_lo, c_7}!
    have hS8_U : S8 = U := by
      have hsub : U ⊆ S8 := fun x hx => by
        have h1 : x ≠ c_lo := fun e => hlo_nU (e ▸ hx)
        have h2 : x ≠ c_7 := fun e => hc7U (e ▸ hx)
        exact hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩
      exact (eq_of_subset_of_card_le hsub (by rw [hS8_4, hU4])).symm
    have hSs_sub : C.Sch C.s ⊆ {c_lo, c_7} ∪ B0 := fun x hx => by
      by_cases hxU : x ∈ U
      · refine mem_union_right _ ?_; by_contra hnxB
        exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)
      · exact mem_union_left _ (by by_contra hn; exact hxU (hS8_U ▸ hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩))
    obtain ⟨cb, hcb⟩ := card_pos.mp (by
      have hsd := card_sdiff_add_card_inter (C.Sch C.s) B0
      have hle : (C.Sch C.s \ B0).card ≤ 2 := (card_le_card fun x hx =>
        (mem_union.mp (hSs_sub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2).trans (by rw [card_pair hlo7])
      rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ B0).card)
    have hcb_s := (mem_inter.mp hcb).1; have hcbB := (mem_inter.mp hcb).2
    have hcb_S8 : cb ∈ S8 := hS8_U.symm ▸ (mem_filter.mp hcbB).1
    have hcb_mid_no : ∀ w ∈ C.P \ C.Out, w ≠ C.s → cb ∉ C.Sch w := fun w hw hnes =>
      ((C.bad0_mid_unique U (mem_filter.mp hcbB).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hcb_s⟩, C.s_notMem_Out⟩)).2 w hw hnes
    by_cases hlos : c_lo ∈ C.Sch C.s
    · -- Subcase B2: c_lo ∈ Sch s!
      have hclean_B2 : ∀ c8 ∈ U \ B0, ∀ w ∈ C.A c8 \ C.Out, (∀ x ∈ C.Sch w, C.hit6 w x = 0) →
          C.Sch w = {c8} ∧ C.q4 w = 1 ∧ c8 ∈ C.forb6 C.s ∧ C.colOf w = c_lo ∧ C.colB w = some c_7 ∧ C.bSc c_7 = 6 := fun c8 hc8 w hw hall0 => by
        have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
        have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 c8 hc8).2.1 (e ▸ hwA)
        obtain ⟨hSw, hwq1, hc8_fs, hfw⟩ := hclean_w_kill c8 hc8 w hw hall0 cb hcb_S8 (hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes) hcb_s
        obtain ⟨hcol, hcbw, hc7_6⟩ := hcol_lo7 hlos w hwP hwq1 hfw
        exact ⟨hSw, hwq1, hc8_fs, hcol, hcbw, hc7_6⟩
      by_cases hB1 : B0.card = 1
      · -- |B0| = 1 (B0 = {cb}): |U \ B0| = 3, EVERY w ∈ A c \ Out is clean => at most 1 of U \ B0 has A c \ Out nonempty (else |forb6 s| ≥ 2),
        have hB0_eq : B0 = {cb} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcbB) (by rw [card_singleton, hB1])).symm
        have hUB0_3 : (U \ B0).card = 3 := by rw [card_sdiff_of_subset hB0_sub, hU4, hB1]
        have hmid_clean : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, c ∈ C.forb6 C.s := fun c hc w hw => by
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 c hc).2.1 (e ▸ hwA)
          have hall0 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 := fun x hx => by
            have hxU := ((hFull8_of_nB0 c hc).2.2 w hw).2.1 hx
            have hnxB : x ∉ B0 := fun hxB => hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes (mem_singleton.mp (hB0_eq ▸ hxB) ▸ hx)
            exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
          exact (hclean_B2 c hc w hw hall0).2.2.1
        have hle1 : ((U \ B0).filter fun c => (C.A c \ C.Out).Nonempty).card ≤ 1 := by
          have hsub : (U \ B0).filter (fun c => (C.A c \ C.Out).Nonempty) ⊆ C.forb6 C.s := fun c hc => by
            obtain ⟨w, hw⟩ := (mem_filter.mp hc).2; exact hmid_clean c (mem_filter.mp hc).1 w hw
          exact (card_le_card hsub).trans (le_of_eq hfs1)
        have hge2 : 2 ≤ ((U \ B0).filter fun c => ¬ (C.A c \ C.Out).Nonempty).card := by
          have hpart := card_filter_add_card_filter_not (s := U \ B0) (p := fun c => (C.A c \ C.Out).Nonempty)
          omega
        obtain ⟨c1, hc1, c2, hc2, hc12⟩ := one_lt_card.mp (by omega : 1 < ((U \ B0).filter fun c => ¬ (C.A c \ C.Out).Nonempty).card)
        exact hno_two_Out c1 c2 hc12 (hFull8_of_nB0 c1 (mem_filter.mp hc1).1).1 (hFull8_of_nB0 c2 (mem_filter.mp hc2).1).1
          ⟨sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp (mem_filter.mp hc1).2),
           sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp (mem_filter.mp hc2).2)⟩
      · by_cases hB2 : B0.card = 2
        · -- |B0| = 2 (B0 = {cb, b2}), |U \ B0| = 2 ({c8, c8'})!
          obtain ⟨b2, hb2B, hb2ne⟩ := exists_mem_ne (by omega : 1 < B0.card) cb
          have hB0_eq : B0 = {cb, b2} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb2B)) (by rw [card_pair hb2ne.symm, hB2])).symm
          have hUB0_2 : (U \ B0).card = 2 := by rw [card_sdiff_of_subset hB0_sub, hU4, hB2]
          obtain ⟨c8, hc8, c8', hc8', hne8⟩ := one_lt_card.mp (by omega : 1 < (U \ B0).card)
          have hUB0_eq : U \ B0 = {c8, c8'} := (eq_of_subset_of_card_le (insert_subset hc8 (singleton_subset_iff.mpr hc8')) (by rw [card_pair hne8, hUB0_2])).symm
          have hno_clean_B2 : ∀ a b : Fin 6, U \ B0 = {a, b} → a ≠ b → ∀ w ∈ C.A a \ C.Out, (∀ x ∈ C.Sch w, C.hit6 w x = 0) → False :=
            fun a b hUBab hab w hw hall0 => by
              have ha : a ∈ U \ B0 := hUBab ▸ mem_insert_self _ _; have hb : b ∈ U \ B0 := hUBab ▸ mem_insert_of_mem (mem_singleton_self _)
              obtain ⟨hSw, hwq1, ha_fs, hw_col, hw_cb, hc7_6⟩ := hclean_B2 a ha w hw hall0
              have hwP := (mem_filter.mp (mem_sdiff.mp hw).1).1; have hwno := (mem_sdiff.mp hw).2
              have hb_nfs : b ∉ C.forb6 C.s := fun hbf => by
                have := card_le_card (insert_subset ha_fs (singleton_subset_iff.mpr hbf)); rw [card_pair hab, hfs1] at this; omega
              have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
                by_contra hno; push Not at hno
                have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
                have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
              obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
              have hb6_ne7 : b6 ≠ c_7 := fun e => hc7U (e ▸ (mem_filter.mp hb6B).1)
              have hbb5 : C.bSc b = 5 := C.bSc_eq5_of_ne_two_b6 hb6_ne7 hb6_6 hc7_6 (fun e => (mem_sdiff.mp hb).2 (e ▸ hb6B)) (fun e => hc7U (e ▸ (mem_sdiff.mp hb).1))
              have hAb3 : (C.A b).card = 3 := by have := (hFull8_of_nB0 b hb).1; dsimp only [load] at this; omega
              have hAb_mid1 : (C.A b \ C.Out).card ≤ 1 := by
                by_contra hgt
                obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (C.A b \ C.Out).card)
                have hget_b2 : ∀ u ∈ C.A b \ C.Out, b2 ∈ C.Sch u := fun u hu => by
                  by_contra hnb2
                  have huA := (mem_sdiff.mp hu).1; have huno := (mem_sdiff.mp hu).2
                  have huP := (mem_filter.mp huA).1; have hunes : u ≠ C.s := fun e => (hFull8_of_nB0 b hb).2.1 (e ▸ huA)
                  have hall0' : ∀ x ∈ C.Sch u, C.hit6 u x = 0 := fun x hx => by
                    have hxU := ((hFull8_of_nB0 b hb).2.2 u hu).2.1 hx
                    have hnxB : x ∉ B0 := fun hxB => by
                      rw [hB0_eq] at hxB; rcases mem_insert.mp hxB with rfl | h'
                      · exact hcb_mid_no u (mem_sdiff.mpr ⟨huP, huno⟩) hunes hx
                      · exact hnb2 (mem_singleton.mp h' ▸ hx)
                    exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 u (mem_sdiff.mpr ⟨mem_filter.mpr ⟨huP, hx⟩, huno⟩)).1
                  exact hb_nfs (hclean_B2 b hb u hu hall0').2.2.1
                exact ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 w1
                  (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw1).1).1, hget_b2 w1 hw1⟩, (mem_sdiff.mp hw1).2⟩)).2 w2
                  (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw2).1).1, (mem_sdiff.mp hw2).2⟩) hw12.symm (hget_b2 w2 hw2)
              have hO2 : C.Out.card = 2 := by
                have hsd := card_sdiff_add_card_inter (C.A b) C.Out
                have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
                have hO2le := C.hOut_le2; omega
              have hOut_sub_Ab : C.Out ⊆ C.A b := by
                have hsd := card_sdiff_add_card_inter (C.A b) C.Out
                have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
                have hi2 : (C.A b ∩ C.Out).card = 2 := by omega
                exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
              obtain ⟨b5, hb5B, hb5_ne⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
              have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hb6_ne7 hb6_6 hc7_6 hb5_ne (fun e => hc7U (e ▸ (mem_filter.mp hb5B).1))
              have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
              obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
                by_contra hall; push Not at hall
                have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
                  mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
                have := card_le_card hsub; have := C.hOut_q0; omega
              have hv1b : b ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ab hv1O)).2
              have hv1b5 : b5 ∈ C.Sch v1 := (hb5_Bad.2 v1 hv1O).1
              have hbb5_ne : b ≠ b5 := fun e => (mem_sdiff.mp hb).2 (e ▸ hb5B)
              have hSv1_eq : C.Sch v1 = {b, b5} := (eq_of_subset_of_card_le
                (insert_subset hv1b (singleton_subset_iff.mpr hv1b5))
                (by rw [card_pair hbb5_ne, C.hSch_card v1, C.hneed v1, if_pos (C.Out_sub_P hv1O), if_pos hv1O, hv1q])).symm
              obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q hv1b5 (hb5_Bad.2 v1 hv1O).2.1
              have hsub2 : (univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1 ⊆ U \ {b, b5} := fun x hx =>
                mem_sdiff.mpr ⟨hS8_U ▸ mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; have := (mem_filter.mp (hS8_U.symm ▸ (mem_filter.mp hb5B).1)).2; omega⟩,
                  hSv1_eq ▸ (mem_sdiff.mp hx).2⟩
              have hU2 : (U \ {b, b5}).card = 2 := by
                rw [card_sdiff_of_subset (insert_subset (mem_sdiff.mp hb).1 (singleton_subset_iff.mpr (mem_filter.mp hb5B).1)), hU4, card_pair hbb5_ne]
              have heq2 : (univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1 = U \ {b, b5} := eq_of_subset_of_card_le hsub2 (by omega)
              have hfv1_sub : C.forb6 v1 ⊆ {c_lo, c_7} := fun x hxf => by
                by_contra hn
                have hxU : x ∈ U := hS8_U ▸ hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
                by_cases hm : x ∈ ({b, b5} : Finset (Fin 6))
                · exact disjoint_left.mp (C.hSch_disj v1) (hSv1_eq.symm ▸ hm) hxf
                · have hxm : x ∈ (univ.filter fun y => C.hit6 v1 y = 1) \ C.Sch v1 := heq2.symm ▸ mem_sdiff.mpr ⟨hxU, hm⟩
                  exact (C.hhit_dT v1 x (mem_filter.mp (mem_sdiff.mp hxm).1).2).2 hxf
              have hfv1_eq : C.forb6 v1 = {c_lo, c_7} := eq_of_subset_of_card_le hfv1_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v1 (C.Out_sub_P hv1O) hv1q])
              obtain ⟨_, hv1_cb, _⟩ := hcol_lo7 hlos v1 (C.Out_sub_P hv1O) hv1q hfv1_eq
              exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v1 hv1O hv1q hv1_cb ⟨b, hv1b, (hFull8_of_nB0 b hb).1⟩
          obtain ⟨a, ha, w, hw⟩ := hex_mid
          have ha_in : a ∈ ({c8, c8'} : Finset (Fin 6)) := hUB0_eq ▸ ha
          obtain ⟨b, hb, hab, hUBab⟩ : ∃ b ∈ U \ B0, a ≠ b ∧ U \ B0 = {a, b} := by
            rcases mem_insert.mp ha_in with rfl | h'; exact ⟨c8', hc8', hne8, hUB0_eq⟩
            rw [mem_singleton.mp h']; exact ⟨c8, hc8, hne8.symm, hUB0_eq.trans (pair_comm c8 c8')⟩
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 a ha).2.1 (e ▸ hwA)
          have hb2_w : b2 ∈ C.Sch w := by
            by_contra hnb2; apply hno_clean_B2 a b hUBab hab w hw
            intro x hx; have hxU := ((hFull8_of_nB0 a ha).2.2 w hw).2.1 hx
            have hnxB : x ∉ B0 := fun hxB => by
              rw [hB0_eq] at hxB; rcases mem_insert.mp hxB with rfl | h'; exact hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes hx
              exact hnb2 (mem_singleton.mp h' ▸ hx)
            exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
          have hSw_eq : C.Sch w = {a, b2} := (eq_of_subset_of_card_le
            (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hb2_w))
            (by have hne : a ≠ b2 := fun e => (mem_sdiff.mp ha).2 (e ▸ hb2B)
                rw [card_pair hne, C.hSch_card w, C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hmid_dT1 a ha w hw]; omega)).symm
          have hAb_Out : C.A b ⊆ C.Out := by
            by_contra hns; obtain ⟨w', hw'⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
            have hne_ww' : w' ≠ w := fun e => by
              have hbSw : b ∈ C.Sch w := e ▸ (mem_filter.mp (mem_sdiff.mp hw').1).2
              rw [hSw_eq] at hbSw; rcases mem_insert.mp hbSw with h1 | h2; exact hab h1.symm; exact (mem_sdiff.mp hb).2 (mem_singleton.mp h2 ▸ hb2B)
            have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2
            have hw'P := (mem_filter.mp hw'A).1; have hw'nes : w' ≠ C.s := fun e => (hFull8_of_nB0 b hb).2.1 (e ▸ hw'A)
            apply hno_clean_B2 b a (hUBab.trans (pair_comm a b)) hab.symm w' hw'
            intro x hx; have hxU := ((hFull8_of_nB0 b hb).2.2 w' hw').2.1 hx
            have hnxB : x ∉ B0 := fun hxB => by
              rw [hB0_eq] at hxB; rcases mem_insert.mp hxB with rfl | h'; exact hcb_mid_no w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'nes hx
              exact ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb2_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne_ww' (mem_singleton.mp h' ▸ hx)
            exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, hx⟩, hw'no⟩)).1
          have hAa_mid1 : (C.A a \ C.Out).card ≤ 1 := by
            by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A a \ C.Out).card) w
            have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2
            have hw'P := (mem_filter.mp hw'A).1; have hw'nes : w' ≠ C.s := fun e => (hFull8_of_nB0 a ha).2.1 (e ▸ hw'A)
            apply hno_clean_B2 a b hUBab hab w' hw'
            intro x hx; have hxU := ((hFull8_of_nB0 a ha).2.2 w' hw').2.1 hx
            have hnxB : x ∉ B0 := fun hxB => by
              rw [hB0_eq] at hxB; rcases mem_insert.mp hxB with rfl | h'; exact hcb_mid_no w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'nes hx
              exact ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb2_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp h' ▸ hx)
            exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, hx⟩, hw'no⟩)).1
          have hb8 := (hFull8_of_nB0 b hb).1
          have hbb6 : C.bSc b = 6 := by have := (card_le_card hAb_Out).trans C.hOut_le2; have := C.bSc_le6 b; dsimp only [load] at hb8; omega
          have hO2 : C.Out.card = 2 := by have hc : (C.A b).card = 2 := by dsimp only [load] at hb8; omega
                                          have := card_le_card hAb_Out; have := C.hOut_le2; omega
          have hAb_eq : C.A b = C.Out := eq_of_subset_of_card_le hAb_Out (by dsimp only [load] at hb8; omega)
          have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
            by_contra hno; push Not at hno
            have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
            have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
          obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
          have hb_neb6 : b ≠ b6 := fun e => (mem_sdiff.mp hb).2 (e.symm ▸ hb6B)
          have ha_neb6 : a ≠ b6 := fun e => (mem_sdiff.mp ha).2 (e.symm ▸ hb6B)
          have hba5 : C.bSc a = 5 := C.bSc_eq5_of_ne_two_b6 hb_neb6 hbb6 hb6_6 hab ha_neb6
          have hAa3 : (C.A a).card = 3 := by have := (hFull8_of_nB0 a ha).1; dsimp only [load] at this; omega
          have hOut_sub_Aa : C.Out ⊆ C.A a := by
            have hsd := card_sdiff_add_card_inter (C.A a) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A a) (s₂ := C.Out))
            have hi2 : (C.A a ∩ C.Out).card = 2 := by omega
            exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
          obtain ⟨b5, hb5B, hb5_ne⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
          have hb5_neb : b5 ≠ b := fun e => (mem_sdiff.mp hb).2 (e ▸ hb5B)
          have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hb_neb6 hbb6 hb6_6 hb5_neb hb5_ne
          have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
          obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
            by_contra hall; push Not at hall
            have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
              mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
            have := card_le_card hsub; have := C.hOut_q0; omega
          have hv1b : b ∈ C.Sch v1 := by have : v1 ∈ C.A b := hAb_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
          have hv1a : a ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Aa hv1O)).2
          have hv1b5 : b5 ∈ C.Sch v1 := (hb5_Bad.2 v1 hv1O).1
          have h3le := card_le_card (insert_subset hv1b (insert_subset hv1a (singleton_subset_iff.mpr hv1b5)))
          have hbb5 : b ≠ b5 := fun e => (mem_sdiff.mp hb).2 (e ▸ hb5B)
          have hab5 : a ≠ b5 := fun e => (mem_sdiff.mp ha).2 (e ▸ hb5B)
          rw [card_insert_of_notMem (by simp [hab.symm, hbb5]), card_pair hab5, C.hSch_card v1,
            C.hneed v1, if_pos (C.Out_sub_P hv1O), if_pos hv1O, hv1q] at h3le; omega
        · -- |B0| = 3! By bad0_card3_struct: Out = {v, v'}, bSc c_lo = bSc c_7 = 5 (both bSc=6 in B0)!
          have hB3 : B0.card = 3 := by have : 1 ≤ B0.card := card_pos.mpr ⟨cb, hcbB⟩; omega
          obtain ⟨hO2, b5, hb5B, hb5_5, hall6, hout5, v, hvo, hvq0, hvS, hvh0, v', hv'O, hv'ne, hv'q1, hv'b5, hv'h0, hv'sub⟩ :=
            C.bad0_card3_struct U hB3
          change C.Sch v = B0 at hvS
          have hc7_5 : C.bSc c_7 = 5 := hout5 c_7 (fun h => hc7U (mem_filter.mp h).1)
          obtain ⟨c8, hc8⟩ := card_pos.mp (by omega : 0 < (U \ B0).card)
          have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8)
            (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU4, hB3])).symm
          have hFc := hFull8_of_nB0 c8 hc8
          have hc8_5 : C.bSc c8 = 5 := hout5 c8 (mem_sdiff.mp hc8).2
          have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
          have hmid_le2 : (C.A c8 \ C.Out).card ≤ 2 := by
            have hget_b : ∀ w ∈ C.A c8 \ C.Out, ∃ b' ∈ B0.erase cb, b' ∈ C.Sch w := fun w hw => by
              by_contra hno; push Not at hno
              have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
              have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
              have hall0 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 := fun x hx => by
                have hxU := (hFc.2.2 w hw).2.1 hx
                have hnxB : x ∉ B0 := fun hxB =>
                  if e : x = cb then hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes (e ▸ hx)
                  else hno x (mem_erase.mpr ⟨e, hxB⟩) hx
                exact ((hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
              have := (hclean_B2 c8 hc8 w hw hall0).2.2.2.2.2; omega
            choose f hf_mem hf_in using hget_b
            have hle : (C.A c8 \ C.Out).card ≤ (B0.erase cb).card :=
              card_le_card_of_injOn (fun w => if h : w ∈ C.A c8 \ C.Out then f w h else cb)
                (fun w hw => by dsimp only; rw [dif_pos (mem_coe.mp hw)]; exact mem_coe.mpr (hf_mem w (mem_coe.mp hw)))
                (fun w1 hw1 w2 hw2 heq => by
                  dsimp only at heq; rw [dif_pos (mem_coe.mp hw1), dif_pos (mem_coe.mp hw2)] at heq
                  by_contra hne
                  have h1 := mem_coe.mp hw1; have h2 := mem_coe.mp hw2
                  exact ((C.bad0_mid_unique U (mem_filter.mp (mem_of_mem_erase (hf_mem w1 h1))).2).2 w1
                    (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp h1).1).1, hf_in w1 h1⟩, (mem_sdiff.mp h1).2⟩)).2 w2
                    (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp h2).1).1, (mem_sdiff.mp h2).2⟩) (Ne.symm hne) (heq ▸ hf_in w2 h2))
            rw [card_erase_of_mem hcbB, hB3] at hle; exact hle
          have hv_nc8 : v ∉ C.A c8 := fun h => (mem_sdiff.mp hc8).2 (hvS ▸ (mem_filter.mp h).2)
          have hv'c8 : c8 ∈ C.Sch v' := by
            have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
            obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (C.A c8 ∩ C.Out).card)
            have huA := (mem_inter.mp hu).1; have huO := (mem_inter.mp hu).2
            have hOut_pair : C.Out = {v, v'} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv'O)) (by rw [card_pair hv'ne.symm, hO2])).symm
            rcases mem_insert.mp (hOut_pair ▸ huO) with rfl | h'
            · exact absurd huA hv_nc8
            · rw [mem_singleton.mp h'] at huA; exact (mem_filter.mp huA).2
          have hc8_neb5 : c8 ≠ b5 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb5B)
          have hSv'_eq : C.Sch v' = {c8, b5} := (eq_of_subset_of_card_le
            (insert_subset hv'c8 (singleton_subset_iff.mpr hv'b5))
            (by rw [card_pair hc8_neb5, C.hSch_card v', C.hneed v', if_pos (C.Out_sub_P hv'O), if_pos hv'O, hv'q1])).symm
          obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'b5 hv'h0
          have hsub2 : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' ⊆ U \ {c8, b5} := fun x hx =>
            mem_sdiff.mpr ⟨hS8_U ▸ mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; have := (mem_filter.mp (hS8_U.symm ▸ (mem_filter.mp hb5B).1)).2; omega⟩,
              hSv'_eq ▸ (mem_sdiff.mp hx).2⟩
          have hU2 : (U \ {c8, b5}).card = 2 := by
            rw [card_sdiff_of_subset (insert_subset (mem_sdiff.mp hc8).1 (singleton_subset_iff.mpr (mem_filter.mp hb5B).1)), hU4, card_pair hc8_neb5]
          have heq2 : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' = U \ {c8, b5} := eq_of_subset_of_card_le hsub2 (by omega)
          have hfv'_sub : C.forb6 v' ⊆ {c_lo, c_7} := fun x hxf => by
            by_contra hn
            have hxU : x ∈ U := hS8_U ▸ hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
            by_cases hm : x ∈ ({c8, b5} : Finset (Fin 6))
            · exact disjoint_left.mp (C.hSch_disj v') (hSv'_eq.symm ▸ hm) hxf
            · have hxm : x ∈ (univ.filter fun y => C.hit6 v' y = 1) \ C.Sch v' := heq2.symm ▸ mem_sdiff.mpr ⟨hxU, hm⟩
              exact (C.hhit_dT v' x (mem_filter.mp (mem_sdiff.mp hxm).1).2).2 hxf
          have hfv'_eq : C.forb6 v' = {c_lo, c_7} := eq_of_subset_of_card_le hfv'_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v' (C.Out_sub_P hv'O) hv'q1])
          have := (hcol_lo7 hlos v' (C.Out_sub_P hv'O) hv'q1 hfv'_eq).2.2; omega
    · -- Subcase B1: c_lo ∉ Sch s => ∀ c ∈ U, c ∉ forb6 s! And Sch s ⊆ {c_7} ∪ B0 => |Sch s ∩ B0| ≥ 2!
      obtain ⟨b1, hb1, b2, hb2, hb12⟩ := one_lt_card.mp (by
        have hsd := card_sdiff_add_card_inter (C.Sch C.s) B0
        have hle : (C.Sch C.s \ B0).card ≤ 1 := (card_le_card fun x hx => by
          have hm := (mem_union.mp (hSs_sub (mem_sdiff.mp hx).1)).resolve_right (mem_sdiff.mp hx).2
          exact (mem_insert.mp hm).resolve_left (fun e => hlos (e ▸ (mem_sdiff.mp hx).1))).trans (by simp)
        rw [C.hSch_card C.s, hsn3] at hsd; omega : 1 < (C.Sch C.s ∩ B0).card)
      have hb1s := (mem_inter.mp hb1).1; have hb1B := (mem_inter.mp hb1).2
      have hb2s := (mem_inter.mp hb2).1; have hb2B := (mem_inter.mp hb2).2
      obtain ⟨c8, hc8, w, hw⟩ := hex_mid
      have hFc := hFull8_of_nB0 c8 hc8
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      have hb1_nw : b1 ∉ C.Sch w := ((C.bad0_mid_unique U (mem_filter.mp hb1B).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hb1s⟩, C.s_notMem_Out⟩)).2 w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes
      have hb2_nw : b2 ∉ C.Sch w := ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hb2s⟩, C.s_notMem_Out⟩)).2 w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes
      have hwd := hmid_dT1 c8 hc8 w hw; have hwh0 := (hFc.2.2 w hw).1
      have hHw_sub : (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w ⊆ U \ C.Sch w := fun x hx =>
        mem_sdiff.mpr ⟨hS8_U ▸ mem_filter.mpr ⟨mem_univ x, by
          have hle := C.hS1 w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 x (mem_sdiff.mp hx).2 (mem_filter.mp (mem_sdiff.mp hx).1).2
          have h8 := C.load_le8 x; have hc8_8 := hFc.1; dsimp only [load, A] at hc8_8 h8 ⊢; omega⟩, (mem_sdiff.mp hx).2⟩
      have hex_y : ((univ.filter fun x => C.hit6 w x = 1) \ C.Sch w ∩ ({b1, b2} : Finset (Fin 6))).Nonempty := by
        by_contra he; rw [not_nonempty_iff_eq_empty] at he
        have hsub : (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w ⊆ U \ (C.Sch w ∪ {b1, b2}) := fun x hx =>
          mem_sdiff.mpr ⟨(mem_sdiff.mp (hHw_sub hx)).1, fun hm => by
            rcases mem_union.mp hm with h1 | h2; exact (mem_sdiff.mp hx).2 h1
            exact notMem_empty x (he ▸ mem_inter.mpr ⟨hx, h2⟩)⟩
        have hdj_w : Disjoint (C.Sch w) ({b1, b2} : Finset (Fin 6)) :=
          disjoint_right.mpr fun x hx => by rcases mem_insert.mp hx with rfl | h'; exact hb1_nw; rw [mem_singleton.mp h']; exact hb2_nw
        have hun_sub : C.Sch w ∪ {b1, b2} ⊆ U := union_subset (hFc.2.2 w hw).2.1
          (insert_subset (mem_filter.mp hb1B).1 (singleton_subset_iff.mpr (mem_filter.mp hb2B).1))
        have hle_rhs := card_le_card hsub
        rw [card_sdiff_of_subset hun_sub, card_union_of_disjoint hdj_w, card_pair hb12, hU4, C.hSch_card w] at hle_rhs
        have hhlb := C.hhit_lb w hwP; rw [hwd] at hhlb
        have hsd := card_sdiff_add_card_inter (univ.filter fun x => C.hit6 w x = 1) (C.Sch w)
        have hi_le : ((univ.filter fun x => C.hit6 w x = 1) ∩ C.Sch w).card ≤ C.need6 w - 1 := by
          have hsub' : (univ.filter fun x => C.hit6 w x = 1) ∩ C.Sch w ⊆ (C.Sch w).erase c8 := fun x hx =>
            mem_erase.mpr ⟨fun e => by have := (mem_filter.mp (mem_inter.mp hx).1).2; rw [e, hwh0] at this; omega, (mem_inter.mp hx).2⟩
          have := card_le_card hsub'; rw [card_erase_of_mem (mem_filter.mp hwA).2, C.hSch_card w] at this; exact this
        have hwn := C.hneed w; rw [if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hwn
        have hq := C.hq_le w hwP; omega
      obtain ⟨y, hy⟩ := hex_y
      have hys : y ∈ C.Sch C.s := by rcases mem_insert.mp (mem_inter.mp hy).2 with rfl | h'; exact hb1s; rw [mem_singleton.mp h']; exact hb2s
      have hc8_fs : c8 ∈ C.forb6 C.s :=
        (C.hS_s w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 y hys (mem_sdiff.mp (mem_inter.mp hy).1).2
          (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hy).1).1).2).resolve_left (fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩))
      exact hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) hc8_fs

end OptACtx

end E19D6N4OptACases


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H2 := by
  intro P O s d q b F S h co cb A L sd sq hsP hOsub hOle2 hOP5 hPO4 hPle6
    hP4 hP5 hP6 hPinfo hOd1 hOq0 hSinfo hcinfo hB6 hcbn1 hcbn2 hcbs hlin
    hhinfo hS0 hS1s hS6s hSout U hUcard hfail
  let need6 (v : Fin 13) : ℕ :=
    if v ∈ P then if v ∈ O then 3 - q v else 4 - 2 * d v - q v - if v = s then 1 else 0 else 0
  let C : E19D6N4OptACases.OptACtx := {
    P := P, s := s, Out := O, dT := d, q4 := q, need6 := need6, bSc := b,
    forb6 := F, Sch := S, hit6 := h, colOf := co, colB := cb,
    hsP := hsP, hOut_sub := hOsub, hOut_le2 := hOle2, hOut_P5 := hOP5,
    hP_Out_le4 := hPO4, hP_le6 := hPle6, hP4 := hP4, hP5 := hP5, hP6 := hP6,
    hd1 := fun v hv => (hPinfo v hv).1,
    hq_le := fun v hv => (hPinfo v hv).2.1,
    hOut_d1 := hOd1, hOut_q0 := hOq0,
    hs_max := fun v hv => (hPinfo v hv).2.2.1,
    hneed := fun _ => rfl,
    hbSc_56 := fun c => (hcinfo c).1,
    hB6_card := hB6,
    hSch_card := fun v => (hSinfo v).1,
    hSch_disj := fun v => (hSinfo v).2,
    hload_le8 := fun c => (hcinfo c).2.1,
    hforb_eq := fun v hv => by
      have hf := (hPinfo v hv).2.2.2.1
      cases hcb : cb v <;> simp [hcb] at hf ⊢ <;> exact hf,
    hcolB_none := ⟨hcbn1, hcbn2⟩,
    hcolB_some := hcbs,
    hstar_le2 := fun c => (hcinfo c).2.2.1,
    hblk_le := fun c => (hcinfo c).2.2.2,
    hlin_col := hlin,
    hhit_01 := fun v c => (hhinfo v c).1,
    hhit_dT := fun v c => (hhinfo v c).2,
    hhit_lb := fun v hv => (hPinfo v hv).2.2.2.2,
    hS0 := hS0,
    hS1 := fun v hv hns x hx hh0 y hyn hh1 => (hS1s v hv hns x hx hh0 y hyn hh1).1,
    hS6 := fun u hu v hv huv x hxu hxv y hyu hyv hyf hle => (hS6s u hu v hv huv x hxu hxv y hyu hyv hyf hle).1,
    hS_s := fun v hv hns x hx hh0 y hys hyn hh1 => (hS1s v hv hns x hx hh0 y hyn hh1).2 hys,
    hS_out := hSout
  }
  exact C.peel_u4 U hUcard hfail
