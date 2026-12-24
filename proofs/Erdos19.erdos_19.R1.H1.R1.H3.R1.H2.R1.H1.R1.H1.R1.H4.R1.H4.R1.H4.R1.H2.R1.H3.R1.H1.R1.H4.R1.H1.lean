import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H4.R1.H1` (Abstract `OptA` back-peeling for `|U| ∈ {1, 2, 5, 6}`)
-/

open Finset BigOperators
open scoped Classical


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

/-- Case `u = 6` (`U = univ`). -/
lemma peel_u6 (U : Finset (Fin 6)) (hU6 : U.card = 6)
    (hfail : ∀ c ∈ U, C.Fails U c) : False := by
  have hU_eq : U = univ := eq_univ_of_card U (by rw [Fintype.card_fin]; exact hU6)
  subst hU_eq
  set B0 := (univ : Finset (Fin 6)).filter (C.Bad0 univ) with hB0_def
  obtain ⟨hB0_le3, _, hB0_O1⟩ := C.bad0_card_bounds univ
  rw [← hB0_def] at hB0_le3 hB0_O1
  have hF_all : ∀ c ∈ univ \ B0, C.Full8 univ c := fun c hc => by
    rcases C.fails_imp univ (by omega) c (mem_univ c) (hfail c (mem_univ c)) with hB | hF
    · exact absurd (mem_filter.mpr ⟨mem_univ c, hB⟩) (mem_sdiff.mp hc).2
    · exact hF
  have hsum_lb : 48 - B0.card ≤ ∑ c : Fin 6, C.load c := by
    have hsp := sum_sdiff (subset_univ B0) (f := C.load)
    have h1 : 7 * B0.card ≤ ∑ c ∈ B0, C.load c := by
      calc 7 * B0.card = ∑ _c ∈ B0, 7 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => C.load_ge7_of_bad0 univ c (mem_filter.mp hc).2
    have h2 : 8 * (univ \ B0).card ≤ ∑ c ∈ univ \ B0, C.load c := by
      calc 8 * (univ \ B0).card = ∑ _c ∈ univ \ B0, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => by have := (hF_all c hc).1; omega
    have hsd : (univ \ B0).card = 6 - B0.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    omega
  have hSL := C.sum_load_le
  have hSch_s_sub : C.Sch C.s ⊆ B0 := fun c hc => by
    by_contra hn
    exact (hF_all c (mem_sdiff.mpr ⟨mem_univ c, hn⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hc⟩)
  by_cases hB2 : B0.card ≤ 2
  · have hs2 : C.need6 C.s ≤ 2 := by rw [← C.hSch_card C.s]; exact (card_le_card hSch_s_sub).trans hB2
    have := (C.need6_s_le2_sum_load hs2).2.1; omega
  · have hB3 : B0.card = 3 := by omega
    have hO2 : C.Out.card = 2 := by by_contra h; have := hB0_O1 (by have := C.hOut_le2; omega); omega
    have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
    have hSL45 : ∑ c : Fin 6, C.load c ≤ 45 := hSL.2.1 hP6
    have hB0_7 : ∀ c ∈ B0, C.load c = 7 := fun c hc => by
      by_contra hne
      have hge7 := C.load_ge7_of_bad0 univ c (mem_filter.mp hc).2
      have hge8 : 8 ≤ C.load c := by omega
      have h1 : 7 * B0.card + 1 ≤ ∑ x ∈ B0, C.load x := by
        rw [← add_sum_erase B0 C.load hc]
        have hrest : 7 * (B0.card - 1) ≤ ∑ x ∈ B0.erase c, C.load x := by
          calc 7 * (B0.card - 1) = ∑ _x ∈ B0.erase c, 7 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc, mul_comm]
            _ ≤ _ := sum_le_sum fun x hx => C.load_ge7_of_bad0 univ x (mem_filter.mp (mem_of_mem_erase hx)).2
        omega
      have hsp := sum_sdiff (subset_univ B0) (f := C.load)
      have h2 : 8 * (univ \ B0).card ≤ ∑ x ∈ univ \ B0, C.load x := by
        calc 8 * (univ \ B0).card = ∑ _x ∈ univ \ B0, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
          _ ≤ _ := sum_le_sum fun x hx => by have := (hF_all x hx).1; omega
      have hsd : (univ \ B0).card = 6 - B0.card := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
      omega
    have hs0 : C.need6 C.s = 0 := by
      rw [← C.hSch_card C.s]
      refine card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc => ?_)
      have hcB := hSch_s_sub hc
      have h8 := C.load_eq8_of_bad0_s univ c (mem_filter.mp hcB).2 hc
      have h7 := hB0_7 c hcB; omega
    have := (C.need6_s_le2_sum_load (by omega)).2.1; omega

/-- Case `u = 5` (`|U| = 5`). -/
lemma peel_u5 (U : Finset (Fin 6)) (hU5 : U.card = 5)
    (hfail : ∀ c ∈ U, C.Fails U c) : False := by
  have hUc1 : (univ \ U).card = 1 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU5]
  obtain ⟨co, hUc_eq⟩ := card_eq_one.mp hUc1
  have hco_nU : co ∉ U := (mem_sdiff.mp (hUc_eq ▸ mem_singleton_self co)).2
  have hU_eq : U = univ.erase co := by
    ext c; simp only [mem_erase, mem_univ, and_true]
    constructor
    · intro h e; exact hco_nU (e ▸ h)
    · intro hne; by_contra hn
      have : c ∈ univ \ U := mem_sdiff.mpr ⟨mem_univ c, hn⟩
      rw [hUc_eq] at this; exact hne (mem_singleton.mp this)
  set B0 := U.filter (C.Bad0 U) with hB0_def
  obtain ⟨hB0_le3, hB0_O0, hB0_O1⟩ := C.bad0_card_bounds U
  rw [← hB0_def] at hB0_le3 hB0_O0 hB0_O1
  have hB0_5_le1 : (B0.filter fun c => C.bSc c = 5).card ≤ 1 := by
    have := C.bad0_b5_card_le1 U; rwa [← hB0_def] at this
  have hB0_sub_U : B0 ⊆ U := filter_subset _ _
  have hF_all : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc => by
    rcases C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1) with hB | hF
    · exact absurd (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩) (mem_sdiff.mp hc).2
    · exact hF
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hsum_split : ∑ c : Fin 6, C.load c = C.load co + ∑ c ∈ U, C.load c := by
    rw [hU_eq, add_sum_erase univ C.load (mem_univ co)]
  have hsum_U_lb : 40 - B0.card + (C.Sch C.s ∩ B0).card ≤ ∑ c ∈ U, C.load c := by
    have hsp := sum_sdiff hB0_sub_U (f := C.load)
    have hF_sum : 8 * (U \ B0).card ≤ ∑ c ∈ U \ B0, C.load c := by
      calc 8 * (U \ B0).card = ∑ _c ∈ U \ B0, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
        _ ≤ _ := sum_le_sum fun c hc => by have := (hF_all c hc).1; omega
    have hB_sum : 7 * B0.card + (C.Sch C.s ∩ B0).card ≤ ∑ c ∈ B0, C.load c := by
      have hpt : ∀ c ∈ B0, 7 + (if c ∈ C.Sch C.s then 1 else 0) ≤ C.load c := fun c hc => by
        by_cases hs : c ∈ C.Sch C.s
        · rw [if_pos hs]; have := C.load_eq8_of_bad0_s U c (mem_filter.mp hc).2 hs; omega
        · rw [if_neg hs]; have := C.load_ge7_of_bad0 U c (mem_filter.mp hc).2; omega
      have h := sum_le_sum hpt
      rw [sum_add_distrib, sum_const, smul_eq_mul, mul_comm B0.card 7, ← card_filter] at h
      have heq : B0.filter (fun c => c ∈ C.Sch C.s) = C.Sch C.s ∩ B0 := by
        ext c; simp only [mem_filter, mem_inter]; exact and_comm
      rw [heq] at h; exact h
    have hsd : (U \ B0).card + B0.card = 5 := by rw [card_sdiff_add_card_eq_card hB0_sub_U, hU5]
    omega
  have hSch_s_sub : C.Sch C.s ⊆ insert co B0 := fun c hc => by
    by_cases e : c = co
    · exact e ▸ mem_insert_self _ _
    · have hcU : c ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨e, mem_univ c⟩
      by_contra hn
      have hnotB : c ∉ B0 := fun hB => hn (mem_insert_of_mem hB)
      exact (hF_all c (mem_sdiff.mpr ⟨hcU, hnotB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hc⟩)
  have hco_ge5 : 5 ≤ C.load co := (C.bSc_ge5 co).trans (C.load_ge_bSc co)
  have hco_ge6_of_s : co ∈ C.Sch C.s → 6 ≤ C.load co := fun h => by
    have h1 : 1 ≤ (C.A co).card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, h⟩⟩
    have := C.bSc_ge5 co; dsimp only [load]; omega
  have hno_co5_P6 : C.P.card = 6 → C.load co = 5 → False := fun hP6 hco5 => by
    have hb5 : C.bSc co = 5 := by have := C.bSc_ge5 co; have := C.load_ge_bSc co; omega
    by_cases hs0 : C.need6 C.s = 0
    · have := (C.need6_s_le2_sum_load (by omega)).2.1
      have hq : C.q4 C.s = 1 := by
        rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hs0
        have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
      have hall_q : ∀ v ∈ C.P, C.q4 v = 1 := fun v hv => by
        have hle := C.hs_max v hv; have hd := C.hd1 v hv; have hq' := C.hq_le v hv
        have hsd := (C.need6_s_le2_sum_load (by omega)).1 C.s C.hsP; omega
      have hsq : ∑ v ∈ C.P, C.q4 v = 6 := by
        calc ∑ v ∈ C.P, C.q4 v = ∑ _v ∈ C.P, 1 := sum_congr rfl hall_q
          _ = 6 := by rw [sum_const, smul_eq_mul, hP6, mul_one]
      have hsd : ∑ v ∈ C.P, C.dT v = 6 := by
        calc ∑ v ∈ C.P, C.dT v = ∑ _v ∈ C.P, 1 := sum_congr rfl (C.need6_s_le2_sum_load (by omega)).1
          _ = 6 := by rw [sum_const, smul_eq_mul, hP6, mul_one]
      have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hO2 := C.Out_eq2_of_P6 hP6
      omega
    · have hpos : ∀ v ∈ C.P, 1 ≤ C.need6 v := fun v hv => by
        rw [C.hneed v, if_pos hv]
        have hd := C.hd1 v hv; have hq := C.hq_le v hv
        by_cases ho : v ∈ C.Out
        · rw [if_pos ho]; omega
        · rw [if_neg ho]; by_cases e : v = C.s
          · subst e; rw [if_pos rfl]; rw [C.hneed C.s, if_pos hv, if_neg ho, if_pos rfl] at hs0; omega
          · rw [if_neg e]; omega
      obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 co hb5 hco5 hpos
      have hc'U : c' ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hc'ne, mem_univ c'⟩
      have := hU_ge7 c' hc'U; omega
  by_cases hs2 : C.need6 C.s ≤ 2
  · obtain ⟨hall_d1, hSL44, hSL42⟩ := C.need6_s_le2_sum_load hs2
    by_cases hP5 : C.P.card ≤ 5
    · have := hB0_O1 (C.hOut_P5 hP5); have := hSL42 hP5; omega
    · have hP6 : C.P.card = 6 := by have := C.hP_le6; omega
      by_cases hco5 : C.load co = 5
      · exact hno_co5_P6 hP6 hco5
      · -- load co ≥ 6, sum_load ≤ 44 => B0.card ∈ {2, 3}, at most 3 colors in Fin 6 have load = 8!
        have hO2 : C.Out.card = 2 := C.Out_eq2_of_P6 hP6
        have hB_ge2 : 2 ≤ B0.card := by omega
        have hload8_le3 : (univ.filter fun c : Fin 6 => C.load c = 8).card ≤ 3 := by
          by_contra hgt
          set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
          have hS8_ge4 : 4 ≤ S8.card := by omega
          have hsp := sum_sdiff (subset_univ S8) (f := C.load)
          have h1 : 8 * S8.card ≤ ∑ c ∈ S8, C.load c := by
            calc 8 * S8.card = ∑ _c ∈ S8, 8 := by rw [sum_const, smul_eq_mul, mul_comm]
              _ ≤ _ := sum_le_sum fun c hc => by have := (mem_filter.mp hc).2; omega
          have h2 : 6 * (univ \ S8).card + (if co ∈ S8 then (univ \ S8).card else (univ \ S8).card - 1) ≤
              ∑ c ∈ univ \ S8, C.load c := by
            have hpt : ∀ c ∈ univ \ S8, (if c = co then 6 else 7) ≤ C.load c := fun c hc => by
              by_cases e : c = co
              · rw [if_pos e, e]; omega
              · rw [if_neg e]; exact hU_ge7 c (by rw [hU_eq]; exact mem_erase.mpr ⟨e, mem_univ c⟩)
            have hs := sum_le_sum hpt
            have hite : ∑ c ∈ univ \ S8, (if c = co then 6 else 7) =
                7 * (univ \ S8).card - if co ∈ univ \ S8 then 1 else 0 := by
              have hadd : ∑ c ∈ univ \ S8, ((if c = co then 6 else 7) + if c = co then 1 else 0) = 7 * (univ \ S8).card := by
                have h7 : ∀ c ∈ univ \ S8, (if c = co then 6 else 7) + (if c = co then 1 else 0) = 7 := fun c _ => by split_ifs <;> omega
                rw [sum_congr rfl h7, sum_const, smul_eq_mul, mul_comm]
              rw [sum_add_distrib, sum_ite_eq'] at hadd; split_ifs at hadd ⊢ <;> omega
            rw [hite] at hs; by_cases hco8 : co ∈ S8
            · rw [if_pos hco8]; rw [if_neg (fun h => (mem_sdiff.mp h).2 hco8)] at hs; omega
            · rw [if_neg hco8]; rw [if_pos (mem_sdiff.mpr ⟨mem_univ co, hco8⟩)] at hs; omega
          have hsd : (univ \ S8).card + S8.card = 6 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]; omega
          split_ifs at h2 <;> omega
        have hkill_w : ∀ w ∈ C.P, w ∉ C.Out → w ≠ C.s → ∀ c8 ∈ U \ B0, c8 ∈ C.Sch w →
            C.Sch w ⊆ U \ B0 → False := fun w hwP hwno hwnes c8 hc8 hcw hsubUB => by
          have hwh0 : ∀ c ∈ C.Sch w, C.hit6 w c = 0 := fun c hc =>
            ((hF_all c (hsubUB hc)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hc⟩, hwno⟩)).1
          have hhit_disj : Disjoint (univ.filter fun c => C.hit6 w c = 1) (C.Sch w) :=
            disjoint_left.mpr fun c h1 h2 => by have := hwh0 c h2; have := (mem_filter.mp h1).2; omega
          have hhit_ld8 : (univ.filter fun c => C.hit6 w c = 1) ⊆ univ.filter fun c => C.load c = 8 := fun c hc => by
            have hnc : c ∉ C.Sch w := disjoint_left.mp hhit_disj hc
            have hle := C.hS1 w hwP hwnes c8 hcw (hwh0 c8 hcw) c hnc (mem_filter.mp hc).2
            have h8 := (hF_all c8 hc8).1; have hle8 := C.load_le8 c; dsimp only [load, A] at h8 hle8 ⊢
            exact mem_filter.mpr ⟨mem_univ c, by omega⟩
          have hSch_ld8 : C.Sch w ⊆ univ.filter fun c => C.load c = 8 := fun c hc =>
            mem_filter.mpr ⟨mem_univ c, (hF_all c (hsubUB hc)).1⟩
          have hun := card_le_card (union_subset hhit_ld8 hSch_ld8)
          rw [card_union_of_disjoint hhit_disj, C.hSch_card w] at hun
          have hhlb := C.hhit_lb w hwP; rw [hall_d1 w hwP] at hhlb
          have hwn := C.hneed w; rw [if_pos hwP, if_neg hwno, if_neg hwnes, hall_d1 w hwP] at hwn
          have hq := C.hq_le w hwP; rw [hall_d1 w hwP] at hq
          omega
        by_cases hB2 : B0.card = 2
        · -- B0.card = 2 => load co = 6, ∑_{c ∈ B0} load = 14 (all load 7), ∑ load = 44, Sch s ∩ B0 = ∅!
          have hco6 : C.load co = 6 := by omega
          have hB0_7 : ∀ c ∈ B0, C.load c = 7 := fun c hc => by
            by_contra hne
            have hge7 := C.load_ge7_of_bad0 U c (mem_filter.mp hc).2
            have hge8 : 8 ≤ C.load c := by omega
            have h1 : 15 ≤ ∑ x ∈ B0, C.load x := by
              rw [← add_sum_erase B0 C.load hc]
              have hrest : 7 ≤ ∑ x ∈ B0.erase c, C.load x := by
                calc 7 = ∑ _x ∈ B0.erase c, 7 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hc, hB2]
                  _ ≤ _ := sum_le_sum fun x hx => C.load_ge7_of_bad0 U x (mem_filter.mp (mem_of_mem_erase hx)).2
              omega
            have hsp := sum_sdiff hB0_sub_U (f := C.load)
            have hUB3 : (U \ B0).card = 3 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
            have hF_sum : 24 ≤ ∑ x ∈ U \ B0, C.load x := by
              calc 24 = ∑ _x ∈ U \ B0, 8 := by rw [sum_const, smul_eq_mul, hUB3]
                _ ≤ _ := sum_le_sum fun x hx => by have := (hF_all x hx).1; omega
            omega
          have hB0_A_Out : ∀ c ∈ B0, C.A c ⊆ C.Out := fun c hc => by
            have hB := (mem_filter.mp hc).2; have h7 := hB0_7 c hc
            dsimp only [Bad0] at hB; dsimp only [load] at h7
            by_cases h6 : C.bSc c = 6
            · rw [if_pos h6] at hB; obtain ⟨v, hvo, hcS, _⟩ := hB
              have heq : C.A c = {v} := (eq_of_subset_of_card_le
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.Out_sub_P hvo, hcS⟩))
                (by rw [card_singleton]; dsimp only [A] at h7 ⊢; omega)).symm
              rw [heq]; exact singleton_subset_iff.mpr hvo
            · rw [if_neg h6] at hB; have h5 : C.bSc c = 5 := by rcases C.hbSc_56 c with h | h <;> omega
              have hsub : C.Out ⊆ C.A c := fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hB.2 v hvo).1⟩
              exact (eq_of_subset_of_card_le hsub (by rw [hO2]; dsimp only [A] at h7 ⊢; omega)).symm ▸ Subset.rfl
          have hex_c8 : ∃ c8 ∈ U \ B0, C.bSc c8 = 5 := by
            by_contra hall; push Not at hall
            have hsub : U \ B0 ⊆ univ.filter fun c => C.bSc c = 6 := fun c hc =>
              mem_filter.mpr ⟨mem_univ c, by rcases C.hbSc_56 c with h5 | h6; exact absurd h5 (hall c hc); exact h6⟩
            have hUB3 : (U \ B0).card = 3 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
            have := card_le_card hsub; rw [C.hB6_card] at this; omega
          obtain ⟨c8, hc8, hc8_5⟩ := hex_c8
          have hc8_F := hF_all c8 hc8
          have hAc8_3 : (C.A c8).card = 3 := by have := hc8_F.1; dsimp only [load] at this; omega
          obtain ⟨w, hw⟩ := card_pos.mp (by
            have := card_sdiff_add_card_inter (C.A c8) C.Out
            have : (C.A c8 ∩ C.Out).card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
            omega : 0 < (C.A c8 \ C.Out).card)
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hc8_F.2.1 (e ▸ hwA)
          have hwU := (hc8_F.2.2 w hw).2.1
          have hsubUB : C.Sch w ⊆ U \ B0 := fun c hc =>
            mem_sdiff.mpr ⟨hwU hc, fun hB => hwno (hB0_A_Out c hB (mem_filter.mpr ⟨hwP, hc⟩))⟩
          exact hkill_w w hwP hwno hwnes c8 hc8 (mem_filter.mp hwA).2 hsubUB
        · -- B0.card = 3 => both bSc=6 colors in B0, ∑_{c ∈ B0} |A c| ≤ 5 (Out already takes 4!), so ≤ 1 slot of B0 outside Out!
          have hB3 : B0.card = 3 := by omega
          have hB0_6 : (B0.filter fun c => C.bSc c = 6).card = 2 := by
            have h5le := hB0_5_le1
            have hpart : B0.card = (B0.filter fun c => C.bSc c = 6).card + (B0.filter fun c => C.bSc c = 5).card := by
              rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
              congr 1; ext c; simp only [mem_union, mem_filter]
              exact ⟨fun h => (C.hbSc_56 c).elim (fun h5 => Or.inr ⟨h, h5⟩) (fun h6 => Or.inl ⟨h, h6⟩),
                fun h => h.elim And.left And.left⟩
            have h6le : (B0.filter fun c => C.bSc c = 6).card ≤ 2 := by
              rw [← C.hB6_card]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
            omega
          have hUB2 : (U \ B0).card = 2 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
          obtain ⟨c8, hc8⟩ := card_pos.mp (by omega : 0 < (U \ B0).card)
          have hc8_F := hF_all c8 hc8
          have hc8_5 : C.bSc c8 = 5 := by
            by_contra hne
            have h6' : C.bSc c8 = 6 := by rcases C.hbSc_56 c8 with h | h <;> omega
            have hsub : insert c8 (B0.filter fun c => C.bSc c = 6) ⊆ univ.filter fun c => C.bSc c = 6 :=
              insert_subset (mem_filter.mpr ⟨mem_univ _, h6'⟩) (fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩)
            have hnm : c8 ∉ B0.filter fun c => C.bSc c = 6 := fun h => (mem_sdiff.mp hc8).2 (mem_filter.mp h).1
            have := card_le_card hsub; rw [card_insert_of_notMem hnm, hB0_6, C.hB6_card] at this; omega
          have hAc8_3 : (C.A c8).card = 3 := by have := hc8_F.1; dsimp only [load] at this; omega
          have hB0_5_ne : (B0.filter fun c => C.bSc c = 5).Nonempty := card_pos.mp (by
            have hpart : B0.card = (B0.filter fun c => C.bSc c = 6).card + (B0.filter fun c => C.bSc c = 5).card := by
              rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
              congr 1; ext c; simp only [mem_union, mem_filter]
              exact ⟨fun h => (C.hbSc_56 c).elim (fun h5 => Or.inr ⟨h, h5⟩) (fun h6 => Or.inl ⟨h, h6⟩),
                fun h => h.elim And.left And.left⟩
            omega)
          obtain ⟨c5, hc5⟩ := hB0_5_ne
          have hc5_B0 := (mem_filter.mp hc5).1; have hc5_5 := (mem_filter.mp hc5).2
          have hc5_Bad := (mem_filter.mp hc5_B0).2; dsimp only [Bad0] at hc5_Bad; rw [if_neg (by omega)] at hc5_Bad
          have hOut_q1 : ∃ vq ∈ C.Out, C.q4 vq = 1 := by
            by_contra hall; push Not at hall
            have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
              mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
            have := card_le_card hsub; have := C.hOut_q0; omega
          obtain ⟨vq, hvqO, hvq1⟩ := hOut_q1
          obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hvqO, hO2] : (C.Out.erase vq).card = 1)
          have hv0O : v0 ∈ C.Out := mem_of_mem_erase (hv0_eq ▸ mem_singleton_self v0)
          have hOut_pair : C.Out = {v0, vq} := by
            ext u; simp only [mem_insert, mem_singleton]
            exact ⟨fun hu => if e : u = vq then Or.inr e else Or.inl (mem_singleton.mp (hv0_eq ▸ mem_erase.mpr ⟨e, hu⟩)),
              fun h => h.elim (fun e => e ▸ hv0O) (fun e => e ▸ hvqO)⟩
          have hv0_B0 : B0 ⊆ C.Sch v0 := fun c hcB => by
            by_cases e5 : c = c5
            · exact e5 ▸ (hc5_Bad.2 v0 hv0O).1
            · have h6 : C.bSc c = 6 := by
                rcases C.hbSc_56 c with h5 | h6
                · exfalso
                  have hsub : ({c, c5} : Finset (Fin 6)) ⊆ B0.filter fun x => C.bSc x = 5 :=
                    insert_subset (mem_filter.mpr ⟨hcB, h5⟩) (singleton_subset_iff.mpr hc5)
                  have := card_le_card hsub; rw [card_pair e5] at this; have := hB0_5_le1; omega
                · exact h6
              have hB := (mem_filter.mp hcB).2; dsimp only [Bad0] at hB; rw [if_pos h6] at hB
              obtain ⟨u, huO, hcS, hzh, _⟩ := hB
              rw [hOut_pair] at huO; rcases mem_insert.mp huO with rfl | hq
              · exact hcS
              · exfalso; rw [mem_singleton.mp hq] at hcS hzh
                exact e5 (C.zero_hit_eq_of_q4 vq (C.Out_sub_P hvqO) hvq1 hcS hzh (hc5_Bad.2 vq hvqO).1 (hc5_Bad.2 vq hvqO).2.1)
          have hv0_Sch : C.Sch v0 = B0 := (eq_of_subset_of_card_le hv0_B0 (by
            rw [C.hSch_card v0, C.hneed v0, if_pos (C.Out_sub_P hv0O), if_pos hv0O, hB3]; omega)).symm
          have hv0_not_c8 : v0 ∉ C.A c8 := fun h => (mem_sdiff.mp hc8).2 (hv0_Sch ▸ (mem_filter.mp h).2)
          have hAc8_out_ge2 : 2 ≤ (C.A c8 \ C.Out).card := by
            have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
            have hsub : C.A c8 ∩ C.Out ⊆ {vq} := fun u hu => by
              have huO := (mem_inter.mp hu).2; rw [hOut_pair] at huO
              rcases mem_insert.mp huO with rfl | hq
              · exact absurd (mem_inter.mp hu).1 hv0_not_c8
              · exact hq
            have hle1 : (C.A c8 ∩ C.Out).card ≤ 1 := (card_le_card hsub).trans (by simp)
            omega
          have hB0_nonOut_le1 : ∑ c ∈ B0, (C.A c \ C.Out).card ≤ 1 := by
            have hB0_b : ∑ c ∈ B0, C.bSc c = 17 := by
              have hpt : ∀ c ∈ B0, C.bSc c = 5 + if C.bSc c = 6 then 1 else 0 := fun c _ => by
                rcases C.hbSc_56 c with h | h <;> simp [h]
              rw [sum_congr rfl hpt, sum_add_distrib, sum_const, smul_eq_mul, hB3, ← card_filter, hB0_6]
            have hB0_ld_le22 : ∑ c ∈ B0, C.load c ≤ 22 := by
              have hsp := sum_sdiff hB0_sub_U (f := C.load)
              have hF_sum : 16 ≤ ∑ c ∈ U \ B0, C.load c := by
                calc 16 = ∑ _c ∈ U \ B0, 8 := by rw [sum_const, smul_eq_mul, hUB2]
                  _ ≤ _ := sum_le_sum fun c hc => by have := (hF_all c hc).1; omega
              omega
            have hB0_A_le5 : ∑ c ∈ B0, (C.A c).card ≤ 5 := by
              dsimp only [load] at hB0_ld_le22; rw [sum_add_distrib, hB0_b] at hB0_ld_le22; omega
            have hB0_O_ge4 : 4 ≤ ∑ c ∈ B0, (C.A c ∩ C.Out).card := by
              have hlb : ∀ x ∈ B0, (if C.bSc x = 6 then 1 else 2) ≤ (C.A x ∩ C.Out).card := fun x hx => by
                have hB := (mem_filter.mp hx).2; dsimp only [Bad0] at hB
                by_cases h6 : C.bSc x = 6
                · rw [if_pos h6] at hB ⊢
                  obtain ⟨v, hvo, hxS, _⟩ := hB; exact card_pos.mpr ⟨v, mem_inter.mpr ⟨mem_filter.mpr ⟨C.Out_sub_P hvo, hxS⟩, hvo⟩⟩
                · rw [if_neg h6] at hB ⊢
                  have hsub : C.Out ⊆ C.A x ∩ C.Out := fun v hvo =>
                    mem_inter.mpr ⟨mem_filter.mpr ⟨C.Out_sub_P hvo, (hB.2 v hvo).1⟩, hvo⟩
                  have := card_le_card hsub; omega
              calc 4 = ∑ x ∈ B0, (if C.bSc x = 6 then 1 else 2) := by
                    have hadd : ∑ x ∈ B0, ((if C.bSc x = 6 then 1 else 2) + if C.bSc x = 6 then 1 else 0) = 6 := by
                      have h2 : ∀ x ∈ B0, (if C.bSc x = 6 then 1 else 2) + (if C.bSc x = 6 then 1 else 0) = 2 := fun x _ => by split_ifs <;> omega
                      rw [sum_congr rfl h2, sum_const, smul_eq_mul, hB3]
                    rw [sum_add_distrib, ← card_filter, hB0_6] at hadd; omega
                _ ≤ _ := sum_le_sum hlb
            have hsp_A : ∑ c ∈ B0, (C.A c \ C.Out).card + ∑ c ∈ B0, (C.A c ∩ C.Out).card = ∑ c ∈ B0, (C.A c).card := by
              rw [← sum_add_distrib]; exact sum_congr rfl fun c _ => card_sdiff_add_card_inter (C.A c) C.Out
            omega
          obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (C.A c8 \ C.Out).card)
          have hle_two : (C.Sch w1 ∩ B0).card + (C.Sch w2 ∩ B0).card ≤ ∑ c ∈ B0, (C.A c \ C.Out).card := by
            have hsub : ({w1, w2} : Finset (Fin 13)) ⊆ C.P \ C.Out :=
              insert_subset (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw1).1).1, (mem_sdiff.mp hw1).2⟩)
                (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw2).1).1, (mem_sdiff.mp hw2).2⟩))
            calc (C.Sch w1 ∩ B0).card + (C.Sch w2 ∩ B0).card
                = ∑ w ∈ ({w1, w2} : Finset (Fin 13)), (C.Sch w ∩ B0).card :=
                    (sum_pair (f := fun w => (C.Sch w ∩ B0).card) hw12).symm
              _ ≤ ∑ w ∈ C.P \ C.Out, (C.Sch w ∩ B0).card := sum_le_sum_of_subset hsub
              _ = ∑ c ∈ B0, (C.A c \ C.Out).card := by
                  have h1 : ∀ w ∈ C.P \ C.Out, (C.Sch w ∩ B0).card = (B0.filter fun c => c ∈ C.Sch w).card := fun w _ => by
                    congr 1; ext c; simp only [mem_inter, mem_filter]; exact and_comm
                  rw [sum_congr rfl h1]; simp_rw [card_filter]; rw [sum_comm]
                  refine sum_congr rfl fun c _ => ?_
                  rw [← card_filter]; congr 1; ext w; simp only [mem_filter, mem_sdiff, A]
                  exact ⟨fun ⟨⟨hwP, hwno⟩, hcS⟩ => ⟨⟨hwP, hcS⟩, hwno⟩, fun ⟨⟨hwP, hcS⟩, hwno⟩ => ⟨⟨hwP, hwno⟩, hcS⟩⟩
          have hex_w0 : ∃ w ∈ C.A c8 \ C.Out, (C.Sch w ∩ B0).card = 0 := by
            by_cases h10 : (C.Sch w1 ∩ B0).card = 0
            · exact ⟨w1, hw1, h10⟩
            · exact ⟨w2, hw2, by omega⟩
          obtain ⟨w, hw, hw0⟩ := hex_w0
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hc8_F.2.1 (e ▸ hwA)
          have hwU := (hc8_F.2.2 w hw).2.1
          have hsubUB : C.Sch w ⊆ U \ B0 := fun c hc =>
            mem_sdiff.mpr ⟨hwU hc, fun hB => by have := card_pos.mpr ⟨c, mem_inter.mpr ⟨hc, hB⟩⟩; omega⟩
          exact hkill_w w hwP hwno hwnes c8 hc8 (mem_filter.mp hwA).2 hsubUB
  · -- need6 s = 3 (so dT s = 0, q4 s = 0)!
    have hs3 : C.need6 C.s = 3 := by
      have hne := C.hneed C.s; rw [if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hne
      have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
    have hsd0 : C.dT C.s = 0 := by
      rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hs3
      have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
    have hSch_s_3 : (C.Sch C.s).card = 3 := by rw [C.hSch_card C.s, hs3]
    have hSB0_ge2 : 2 ≤ (C.Sch C.s ∩ B0).card := by
      have hsub : C.Sch C.s \ {co} ⊆ C.Sch C.s ∩ B0 := fun c hc => by
        have hcS := (mem_sdiff.mp hc).1; have hne := mem_singleton.not.mp (mem_sdiff.mp hc).2
        rcases mem_insert.mp (hSch_s_sub hcS) with rfl | hB
        · exact absurd rfl hne
        · exact mem_inter.mpr ⟨hcS, hB⟩
      have hle := card_le_card hsub
      have hsd := card_sdiff_add_card_inter (C.Sch C.s) {co}
      have hi1 : (C.Sch C.s ∩ {co}).card ≤ 1 := (card_le_card inter_subset_right).trans (by simp)
      omega
    have hB0_ge2 : 2 ≤ B0.card := hSB0_ge2.trans (card_le_card inter_subset_right)
    by_cases hB2 : B0.card = 2
    · -- B0.card = 2 => Sch s = insert co B0, so co ∈ Sch s (load co ≥ 6), ALL 5 colors in U have load 8!
      have hSB0_eq2 : (C.Sch C.s ∩ B0).card = 2 := by have := card_le_card (inter_subset_right (s₁ := C.Sch C.s) (s₂ := B0)); omega
      have hco_s : co ∈ C.Sch C.s := by
        by_contra hnc
        have hsub : C.Sch C.s ⊆ B0 := fun c hc => by
          rcases mem_insert.mp (hSch_s_sub hc) with rfl | hB
          · exact absurd hc hnc
          · exact hB
        have := card_le_card hsub; omega
      have hco6 : 6 ≤ C.load co := hco_ge6_of_s hco_s
      have hSL := C.sum_load_le
      have hSL46 : ∑ c : Fin 6, C.load c = 46 := by omega
      have hP5 : C.P.card ≤ 5 := by
        by_contra h
        have h6 : C.P.card = 6 := by have := C.hP_le6; omega
        have := hSL.2.1 h6; omega
      have hO1 : C.Out.card ≤ 1 := C.hOut_P5 hP5
      have hco_eq6 : C.load co = 6 := by omega
      have hB0_b6 : ∀ c ∈ B0, C.bSc c = 6 := fun c hc => by
        rcases C.hbSc_56 c with h5 | h6
        · exfalso; have hB := (mem_filter.mp hc).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB; omega
        · exact h6
      have hOut_eq1 : C.Out.card = 1 := by
        by_contra hne
        have h0 : C.Out.card = 0 := by omega
        have := hB0_O0 h0; omega
      obtain ⟨v, hOut_v⟩ := card_eq_one.mp hOut_eq1
      have hvO : v ∈ C.Out := hOut_v ▸ mem_singleton_self v
      have hco_b5 : C.bSc co = 5 := by
        by_contra hne
        have h6 : C.bSc co = 6 := by rcases C.hbSc_56 co with h | h <;> omega
        have hsub : insert co B0 ⊆ univ.filter fun c => C.bSc c = 6 :=
          insert_subset (mem_filter.mpr ⟨mem_univ _, h6⟩) (fun c hc => mem_filter.mpr ⟨mem_univ _, hB0_b6 c hc⟩)
        have hnm : co ∉ B0 := fun h => hco_nU (mem_filter.mp h).1
        have := card_le_card hsub; rw [card_insert_of_notMem hnm, hB2, C.hB6_card] at this; omega
      have hA_co : C.A co = {C.s} := eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hco_s⟩))
        (by rw [card_singleton]; dsimp only [load, A] at hco_eq6 ⊢; omega) |>.symm
      have hB0_sub_s : B0 ⊆ C.Sch C.s := by
        have heq : C.Sch C.s ∩ B0 = B0 := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact fun c hc => (mem_inter.mp (heq.symm ▸ hc)).1
      have hA_B0 : ∀ c ∈ B0, C.A c = {v, C.s} := fun c hc => by
        have hB := (mem_filter.mp hc).2; dsimp only [Bad0] at hB; rw [if_pos (hB0_b6 c hc)] at hB
        obtain ⟨v', hv'O, hcS', _⟩ := hB
        have hv'eq : v' = v := mem_singleton.mp (hOut_v ▸ hv'O)
        have hne : v ≠ C.s := fun e => C.s_notMem_Out (e ▸ hvO)
        have hsub : ({v, C.s} : Finset (Fin 13)) ⊆ C.A c :=
          insert_subset (mem_filter.mpr ⟨C.Out_sub_P hvO, hv'eq ▸ hcS'⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hB0_sub_s hc⟩))
        exact (eq_of_subset_of_card_le hsub (by rw [card_pair hne]; have := C.load_le8 c; dsimp only [load] at this; have := hB0_b6 c hc; omega)).symm
      have hM_dT1 : ∀ w ∈ C.P, w ≠ C.s → w ≠ v → C.dT w = 1 := fun w hwP hns hnv => by
        have hsub : C.Sch w ⊆ U \ B0 := fun c hc => by
          have hcne : c ≠ co := fun e => hns (mem_singleton.mp (hA_co ▸ mem_filter.mpr ⟨hwP, e ▸ hc⟩))
          have hcU : c ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hcne, mem_univ c⟩
          refine mem_sdiff.mpr ⟨hcU, fun hB => ?_⟩
          have hwA : w ∈ ({v, C.s} : Finset (Fin 13)) := hA_B0 c hB ▸ mem_filter.mpr ⟨hwP, hc⟩
          rcases mem_insert.mp hwA with rfl | h2
          · exact hnv rfl
          · exact hns (mem_singleton.mp h2)
        have hle3 : C.need6 w ≤ 3 := by
          rw [← C.hSch_card w]
          have hUB3 : (U \ B0).card = 3 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
          exact (card_le_card hsub).trans (by omega)
        rw [C.hneed w, if_pos hwP, if_neg (by rw [hOut_v]; exact mem_singleton.not.mpr hnv), if_neg hns] at hle3
        have hd := C.hd1 w hwP; have hq := C.hq_le w hwP; omega
      have hsum_dT : ∑ u ∈ C.P, C.dT u = C.P.card - 1 := by
        rw [← add_sum_erase C.P C.dT C.hsP, hsd0, zero_add]
        have h1 : ∀ u ∈ C.P.erase C.s, C.dT u = 1 := fun u hu => by
          by_cases e : u = v
          · exact e ▸ C.hOut_d1 v hvO
          · exact hM_dT1 u (mem_of_mem_erase hu) (mem_erase.mp hu).1 e
        rw [sum_congr rfl h1, sum_const, smul_eq_mul, card_erase_of_mem C.hsP, mul_one]
      have hN := C.sum_need_eq; have hL := C.sum_load_eq; omega
    · -- B0.card = 3 => Out.card = 2, P.card = 6, sum_load ≤ 45!
      have hB3 : B0.card = 3 := by omega
      have hO2 : C.Out.card = 2 := by by_contra h; have := hB0_O1 (by have := C.hOut_le2; omega); omega
      have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
      have hSL45 : ∑ c : Fin 6, C.load c ≤ 45 := C.sum_load_le.2.1 hP6
      by_cases hco_s : co ∈ C.Sch C.s
      · -- co ∈ Sch s => load co ≥ 6, |Sch s ∩ B0| = 2 => sum_load ≥ 6 + 37 + 2 = 45!
        have hSB0_eq2 : (C.Sch C.s ∩ B0).card = 2 := by
          have hsub : C.Sch C.s \ {co} = C.Sch C.s ∩ B0 := by
            ext c; simp only [mem_sdiff, mem_singleton, mem_inter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h1, (mem_insert.mp (hSch_s_sub h1)).resolve_left h2⟩,
              fun ⟨h1, h2⟩ => ⟨h1, fun e => hco_nU (mem_filter.mp (e ▸ h2)).1⟩⟩
          rw [← hsub, card_sdiff_of_subset (singleton_subset_iff.mpr hco_s), hSch_s_3, card_singleton]
        have hco6 : C.load co = 6 := by have := hco_ge6_of_s hco_s; omega
        have hSL_eq45 : ∑ c : Fin 6, C.load c = 45 := by omega
        have hB0_6 : (B0.filter fun c => C.bSc c = 6).card = 2 := by
          have h5le := hB0_5_le1
          have hpart : B0.card = (B0.filter fun c => C.bSc c = 6).card + (B0.filter fun c => C.bSc c = 5).card := by
            rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
            congr 1; ext c; simp only [mem_union, mem_filter]
            exact ⟨fun h => (C.hbSc_56 c).elim (fun h5 => Or.inr ⟨h, h5⟩) (fun h6 => Or.inl ⟨h, h6⟩),
              fun h => h.elim And.left And.left⟩
          have h6le : (B0.filter fun c => C.bSc c = 6).card ≤ 2 := by
            rw [← C.hB6_card]; exact card_le_card fun c hc => mem_filter.mpr ⟨mem_univ c, (mem_filter.mp hc).2⟩
          omega
        have hB0_5_ne : (B0.filter fun c => C.bSc c = 5).Nonempty := card_pos.mp (by
          have hpart : B0.card = (B0.filter fun c => C.bSc c = 6).card + (B0.filter fun c => C.bSc c = 5).card := by
            rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
            congr 1; ext c; simp only [mem_union, mem_filter]
            exact ⟨fun h => (C.hbSc_56 c).elim (fun h5 => Or.inr ⟨h, h5⟩) (fun h6 => Or.inl ⟨h, h6⟩),
              fun h => h.elim And.left And.left⟩
          omega)
        have hnotB0_b5 : ∀ c : Fin 6, c ∉ B0 → C.bSc c = 5 := fun c hc => by
          by_contra hne
          have h6' : C.bSc c = 6 := by rcases C.hbSc_56 c with h | h <;> omega
          have hsub : insert c (B0.filter fun x => C.bSc x = 6) ⊆ univ.filter fun x => C.bSc x = 6 :=
            insert_subset (mem_filter.mpr ⟨mem_univ _, h6'⟩) (fun x hx => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩)
          have hnm : c ∉ B0.filter fun x => C.bSc x = 6 := fun h => hc (mem_filter.mp h).1
          have := card_le_card hsub; rw [card_insert_of_notMem hnm, hB0_6, C.hB6_card] at this; omega
        have hco_b5 : C.bSc co = 5 := hnotB0_b5 co (fun h => hco_nU (mem_filter.mp h).1)
        have hA_co : C.A co = {C.s} := eq_of_subset_of_card_le
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hco_s⟩))
          (by rw [card_singleton]; dsimp only [load, A] at hco6 ⊢; omega) |>.symm
        have hBs_card : (B0 \ C.Sch C.s).card = 1 := by
          have := card_sdiff_add_card_inter B0 (C.Sch C.s)
          rw [inter_comm] at this; omega
        obtain ⟨cstar, hcstar_eq⟩ := card_eq_one.mp hBs_card
        have hcstar_B0 : cstar ∈ B0 := (mem_sdiff.mp (hcstar_eq ▸ mem_singleton_self cstar)).1
        have hcstar_ns : cstar ∉ C.Sch C.s := (mem_sdiff.mp (hcstar_eq ▸ mem_singleton_self cstar)).2
        have hload_cstar : C.load cstar = 7 := by
          have hge7 := C.load_ge7_of_bad0 U cstar (mem_filter.mp hcstar_B0).2
          by_contra hne
          have hge8 : 8 ≤ C.load cstar := by omega
          have hB_sum : 24 ≤ ∑ c ∈ B0, C.load c := by
            rw [← add_sum_erase B0 C.load hcstar_B0]
            have hrest : 16 ≤ ∑ c ∈ B0.erase cstar, C.load c := by
              calc 16 = ∑ _c ∈ B0.erase cstar, 8 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hcstar_B0, hB3]
                _ ≤ _ := sum_le_sum fun c hc => by
                  have hcB := mem_of_mem_erase hc
                  have hcs : c ∈ C.Sch C.s := by
                    by_contra hns; have hm : c ∈ B0 \ C.Sch C.s := mem_sdiff.mpr ⟨hcB, hns⟩
                    rw [hcstar_eq] at hm; exact (mem_erase.mp hc).1 (mem_singleton.mp hm)
                  have := C.load_eq8_of_bad0_s U c (mem_filter.mp hcB).2 hcs; omega
            omega
          have hsp := sum_sdiff hB0_sub_U (f := C.load)
          have hUB2 : (U \ B0).card = 2 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
          have hF_sum : 16 ≤ ∑ c ∈ U \ B0, C.load c := by
            calc 16 = ∑ _c ∈ U \ B0, 8 := by rw [sum_const, smul_eq_mul, hUB2]
              _ ≤ _ := sum_le_sum fun c hc => by have := (hF_all c hc).1; omega
          omega
        have hall_dT1 : ∀ v ∈ C.P.erase C.s, C.dT v = 1 := fun v hv => by
          have h5 := (C.hP6 hP6).1
          by_contra hne
          have hv0 : C.dT v = 0 := by have := C.hd1 v (mem_of_mem_erase hv); omega
          have hle4 : ∑ u ∈ C.P, C.dT u ≤ 4 := by
            rw [← add_sum_erase C.P C.dT C.hsP, hsd0, zero_add, ← add_sum_erase (C.P.erase C.s) C.dT hv, hv0, zero_add]
            calc ∑ u ∈ (C.P.erase C.s).erase v, C.dT u ≤ ∑ _u ∈ (C.P.erase C.s).erase v, 1 :=
                  sum_le_sum fun u hu => C.hd1 u (mem_of_mem_erase (mem_of_mem_erase hu))
              _ = 4 := by rw [sum_const, smul_eq_mul, card_erase_of_mem hv, card_erase_of_mem C.hsP, hP6, mul_one]
          omega
        have hsum_q4_2 : ∑ v ∈ C.P, C.q4 v = 2 := by
          have hsd : ∑ v ∈ C.P, C.dT v = 5 := by
            rw [← add_sum_erase C.P C.dT C.hsP, hsd0, zero_add]
            rw [sum_congr rfl hall_dT1, sum_const, smul_eq_mul, card_erase_of_mem C.hsP, hP6, mul_one]
          have hN := C.sum_need_eq; have hL := C.sum_load_eq; omega
        obtain ⟨c5, hc5⟩ := hB0_5_ne
        have hc5_B0 := (mem_filter.mp hc5).1; have hc5_5 := (mem_filter.mp hc5).2
        have hOut_q1 : ∃ vq ∈ C.Out, C.q4 vq = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        obtain ⟨vq, hvqO, hvq1⟩ := hOut_q1
        obtain ⟨v0, hv0_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem hvqO, hO2] : (C.Out.erase vq).card = 1)
        have hv0O : v0 ∈ C.Out := mem_of_mem_erase (hv0_eq ▸ mem_singleton_self v0)
        have hv0_ne : v0 ≠ vq := (mem_erase.mp (hv0_eq ▸ mem_singleton_self v0)).1
        have hOut_pair : C.Out = {v0, vq} := by
          ext u; simp only [mem_insert, mem_singleton]
          constructor
          · intro hu; by_cases e : u = vq; exact Or.inr e; exact Or.inl (mem_singleton.mp (hv0_eq ▸ mem_erase.mpr ⟨e, hu⟩))
          · rintro (rfl | rfl); exact hv0O; exact hvqO
        have hc5_Bad := (mem_filter.mp hc5_B0).2; dsimp only [Bad0] at hc5_Bad; rw [if_neg (by omega)] at hc5_Bad
        have hv0_B0 : B0 ⊆ C.Sch v0 := fun c hcB => by
          by_cases e5 : c = c5
          · exact e5 ▸ (hc5_Bad.2 v0 hv0O).1
          · have h6 : C.bSc c = 6 := by
              rcases C.hbSc_56 c with h5 | h6
              · exfalso
                have hsub : ({c, c5} : Finset (Fin 6)) ⊆ B0.filter fun x => C.bSc x = 5 :=
                  insert_subset (mem_filter.mpr ⟨hcB, h5⟩) (singleton_subset_iff.mpr hc5)
                have := card_le_card hsub; rw [card_pair e5] at this; have := hB0_5_le1; omega
              · exact h6
            have hB := (mem_filter.mp hcB).2; dsimp only [Bad0] at hB; rw [if_pos h6] at hB
            obtain ⟨u, huO, hcS, hzh, _⟩ := hB
            rw [hOut_pair] at huO; rcases mem_insert.mp huO with rfl | hq
            · exact hcS
            · exfalso; rw [mem_singleton.mp hq] at hcS hzh
              exact e5 (C.zero_hit_eq_of_q4 vq (C.Out_sub_P hvqO) hvq1 hcS hzh (hc5_Bad.2 vq hvqO).1 (hc5_Bad.2 vq hvqO).2.1)
        have hv0_q0 : C.q4 v0 = 0 := by
          have hle : 3 ≤ C.need6 v0 := by rw [← C.hSch_card v0]; exact hB3 ▸ card_le_card hv0_B0
          rw [C.hneed v0, if_pos (C.Out_sub_P hv0O), if_pos hv0O] at hle; omega
        have hSch_v0 : C.Sch v0 = B0 := eq_of_subset_of_card_le hv0_B0
          (by rw [C.hSch_card v0, C.hneed v0, if_pos (C.Out_sub_P hv0O), if_pos hv0O, hv0_q0, hB3]) |>.symm
        have hv0_h0 : ∀ c ∈ B0, C.hit6 v0 c = 0 := fun c hcB => by
          by_cases e5 : c = c5
          · exact e5 ▸ (hc5_Bad.2 v0 hv0O).2.1
          · have h6 : C.bSc c = 6 := by
              rcases C.hbSc_56 c with h5 | h6
              · exfalso
                have hsub : ({c, c5} : Finset (Fin 6)) ⊆ B0.filter fun x => C.bSc x = 5 :=
                  insert_subset (mem_filter.mpr ⟨hcB, h5⟩) (singleton_subset_iff.mpr hc5)
                have := card_le_card hsub; rw [card_pair e5] at this; have := hB0_5_le1; omega
              · exact h6
            have hB := (mem_filter.mp hcB).2; dsimp only [Bad0] at hB; rw [if_pos h6] at hB
            obtain ⟨u, huO, hcS, hzh, _⟩ := hB
            rw [hOut_pair] at huO; rcases mem_insert.mp huO with rfl | hq
            · exact hzh
            · exfalso; rw [mem_singleton.mp hq] at hcS hzh
              exact e5 (C.zero_hit_eq_of_q4 vq (C.Out_sub_P hvqO) hvq1 hcS hzh (hc5_Bad.2 vq hvqO).1 (hc5_Bad.2 vq hvqO).2.1)
        have hco_forb_v0 : C.colOf v0 = co := by
          have hne_s : (C.Sch C.s ∩ B0).Nonempty := card_pos.mp (by omega)
          obtain ⟨cs, hcs⟩ := hne_s
          have hcs8 := C.load_eq8_of_bad0_s U cs (mem_filter.mp (mem_inter.mp hcs).2).2 (mem_inter.mp hcs).1
          have hco_nhit : C.hit6 v0 co = 0 := by
            by_contra hne
            have h1 : C.hit6 v0 co = 1 := by have := C.hhit_01 v0 co; omega
            have hle := C.hS1 v0 (C.Out_sub_P hv0O) (fun e => C.s_notMem_Out (e ▸ hv0O))
              cs (hSch_v0.symm ▸ (mem_inter.mp hcs).2) (hv0_h0 cs (mem_inter.mp hcs).2)
              co (by rw [hSch_v0]; exact fun h => hco_nU (mem_filter.mp h).1) h1
            dsimp only [load, A] at hcs8 hco6; omega
          have hsub_hit : (univ.filter fun c => C.hit6 v0 c = 1) ⊆ U \ B0 := fun c hc => by
            have h1 := (mem_filter.mp hc).2
            have hne_co : c ≠ co := fun e => by rw [e, hco_nhit] at h1; omega
            have hcU : c ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hne_co, mem_univ c⟩
            exact mem_sdiff.mpr ⟨hcU, fun hB => by have := hv0_h0 c hB; omega⟩
          have hUB2 : (U \ B0).card = 2 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
          have hhit_eq : (univ.filter fun c => C.hit6 v0 c = 1) = U \ B0 :=
            eq_of_subset_of_card_le hsub_hit (by have := C.hhit_lb v0 (C.Out_sub_P hv0O); rw [C.hOut_d1 v0 hv0O] at this; omega)
          have hcf : C.colOf v0 ∈ C.forb6 v0 := by
            rw [C.hforb_eq v0 (C.Out_sub_P hv0O)]; cases C.colB v0 <;> simp
          have hnotB : C.colOf v0 ∉ B0 := fun hB => disjoint_left.mp (C.hSch_disj v0) (hSch_v0.symm ▸ hB) hcf
          have hnotUB : C.colOf v0 ∉ U \ B0 := fun hUB => by
            have hm : C.colOf v0 ∈ univ.filter (fun c => C.hit6 v0 c = 1) := hhit_eq.symm ▸ hUB
            exact (C.hhit_dT v0 _ (mem_filter.mp hm).2).2 hcf
          by_contra hne
          have hU : C.colOf v0 ∈ U := by rw [hU_eq]; exact mem_erase.mpr ⟨hne, mem_univ _⟩
          exact hnotUB (mem_sdiff.mpr ⟨hU, hnotB⟩)
        set M := C.P \ insert C.s C.Out with hM_def
        have hM3 : M.card = 3 := by
          have hsd := card_sdiff_add_card_eq_card (insert_subset C.hsP C.Out_sub_P)
          rw [← hM_def, card_insert_of_notMem C.s_notMem_Out, hO2, hP6] at hsd; omega
        have hM_q4_sum : ∑ w ∈ M, C.q4 w = 1 := by
          have hsp := sum_sdiff (insert_subset C.hsP C.Out_sub_P) (f := C.q4)
          rw [← hM_def, sum_insert C.s_notMem_Out, hOut_pair, sum_pair hv0_ne, hv0_q0, hvq1] at hsp
          have hqs0 : C.q4 C.s = 0 := by have := C.hq_le C.s C.hsP; omega
          omega
        have hM_need_sum : ∑ w ∈ M, C.need6 w = 5 := by
          have hpt : ∀ w ∈ M, C.need6 w + C.q4 w = 2 := fun w hw => by
            have hwP := (mem_sdiff.mp hw).1; have hni := (mem_sdiff.mp hw).2
            have hns : w ≠ C.s := fun e => hni (e ▸ mem_insert_self _ _)
            have hno : w ∉ C.Out := fun ho => hni (mem_insert_of_mem ho)
            rw [C.hneed w, if_pos hwP, if_neg hno, if_neg hns, hall_dT1 w (mem_erase.mpr ⟨hns, hwP⟩)]
            have := C.hq_le w hwP; have := C.hd1 w hwP; omega
          have h := sum_congr rfl hpt
          rw [sum_add_distrib, sum_const, smul_eq_mul, hM3, hM_q4_sum] at h; omega
        have hUB_sum_A : ∑ c ∈ U \ B0, (C.A c).card = 6 := by
          have hUB2 : (U \ B0).card = 2 := by have := card_sdiff_add_card_eq_card hB0_sub_U; omega
          have hpt : ∀ c ∈ U \ B0, (C.A c).card = 3 := fun c hc => by
            have h8 := (hF_all c hc).1; have h5 := hnotB0_b5 c (mem_sdiff.mp hc).2; dsimp only [load] at h8; omega
          rw [sum_congr rfl hpt, sum_const, smul_eq_mul, hUB2]
        have hUB_by_v : ∑ c ∈ U \ B0, (C.A c).card = ∑ v ∈ C.P, (C.Sch v ∩ (U \ B0)).card := by
          dsimp only [A]; simp_rw [card_filter]; rw [sum_comm]
          exact sum_congr rfl fun v _ => by
            rw [← card_filter]; congr 1; ext c; simp only [mem_filter, mem_inter]; exact and_comm
        have hvq_UB_le1 : (C.Sch vq ∩ (U \ B0)).card ≤ 1 := by
          have hsub : C.Sch vq ∩ (U \ B0) ⊆ (C.Sch vq).erase c5 := fun c hc =>
            mem_erase.mpr ⟨fun e => (mem_sdiff.mp (mem_inter.mp hc).2).2 (e ▸ hc5_B0), (mem_inter.mp hc).1⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem (hc5_Bad.2 vq hvqO).1, C.hSch_card vq, C.hneed vq, if_pos (C.Out_sub_P hvqO),
            if_pos hvqO, hvq1] at hle; omega
        have hM_Sch_sub : ∀ w ∈ M, C.Sch w ⊆ U \ B0 := fun w hw => by
          have hsp := sum_sdiff (insert_subset C.hsP C.Out_sub_P) (f := fun v => (C.Sch v ∩ (U \ B0)).card)
          rw [← hM_def, sum_insert C.s_notMem_Out, hOut_pair, sum_pair hv0_ne] at hsp
          have hs_0 : (C.Sch C.s ∩ (U \ B0)).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc =>
            (mem_sdiff.mp (mem_inter.mp hc).2).2 ((mem_insert.mp (hSch_s_sub (mem_inter.mp hc).1)).resolve_left
              (fun e => hco_nU (mem_sdiff.mp (e ▸ (mem_inter.mp hc).2)).1)))
          have hv0_0 : (C.Sch v0 ∩ (U \ B0)).card = 0 := card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun c hc =>
            (mem_sdiff.mp (mem_inter.mp hc).2).2 (hSch_v0 ▸ (mem_inter.mp hc).1))
          have hle_M : ∑ u ∈ M, (C.Sch u ∩ (U \ B0)).card ≤ ∑ u ∈ M, C.need6 u :=
            sum_le_sum fun u _ => (card_le_card inter_subset_left).trans (by rw [C.hSch_card u])
          have heq_w : (C.Sch w ∩ (U \ B0)).card = C.need6 w := by
            by_contra hne
            have hlt : (C.Sch w ∩ (U \ B0)).card < C.need6 w :=
              lt_of_le_of_ne ((card_le_card inter_subset_left).trans (by rw [C.hSch_card w])) hne
            have hlt_s := sum_lt_sum (fun u _ => (card_le_card inter_subset_left).trans (by rw [C.hSch_card u])) ⟨w, hw, hlt⟩
            omega
          have heq_set : C.Sch w ∩ (U \ B0) = C.Sch w := eq_of_subset_of_card_le inter_subset_left (by rw [C.hSch_card w]; omega)
          exact fun c hc => (mem_inter.mp (heq_set.symm ▸ hc)).2
        have hM_forb : ∀ w ∈ M, C.forb6 w = {cstar, co} := fun w hw => by
          have hwP := (mem_sdiff.mp hw).1; have hni := (mem_sdiff.mp hw).2
          have hns : w ≠ C.s := fun e => hni (e ▸ mem_insert_self _ _)
          have hno : w ∉ C.Out := fun ho => hni (mem_insert_of_mem ho)
          have hwd1 := hall_dT1 w (mem_erase.mpr ⟨hns, hwP⟩)
          have hwn_pos : 1 ≤ C.need6 w := by
            rw [C.hneed w, if_pos hwP, if_neg hno, if_neg hns, hwd1]; have := C.hq_le w hwP; omega
          obtain ⟨cw, hcw⟩ := card_pos.mp (by rw [C.hSch_card w]; exact hwn_pos : 0 < (C.Sch w).card)
          have hcw_UB := hM_Sch_sub w hw hcw
          have hcw_F := hF_all cw hcw_UB
          have hwh0 : ∀ c ∈ C.Sch w, C.hit6 w c = 0 := fun c hc =>
            ((hF_all c (hM_Sch_sub w hw hc)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hc⟩, hno⟩)).1
          have hco_f : co ∈ C.forb6 w := by
            by_contra hnf
            have hnc : co ∉ C.Sch w := fun h => hco_nU (mem_sdiff.mp (hM_Sch_sub w hw h)).1
            have hle := C.hS0 w hwP cw hcw co hnc hnf
            have := hcw_F.1; dsimp only [load, A] at this hco6; omega
          have hhit_sub : (univ.filter fun c => C.hit6 w c = 1) ⊆ univ \ (C.Sch w ∪ {cstar, co}) := fun c hc => by
            have h1 := (mem_filter.mp hc).2
            refine mem_sdiff.mpr ⟨mem_univ c, fun hm => ?_⟩
            rcases mem_union.mp hm with hS | h2
            · have := hwh0 c hS; omega
            · have hnc : c ∉ C.Sch w := fun hS => by have := hwh0 c hS; omega
              have hle := C.hS1 w hwP hns cw hcw (hwh0 cw hcw) c hnc h1
              have h8 := hcw_F.1; dsimp only [load, A] at h8 hload_cstar hco6
              rcases mem_insert.mp h2 with rfl | hco'
              · omega
              · rw [mem_singleton.mp hco'] at hle; omega
          have hne_sc : cstar ≠ co := fun e => hco_nU (mem_filter.mp (e ▸ hcstar_B0)).1
          have hdj_S : Disjoint (C.Sch w) {cstar, co} := disjoint_left.mpr fun c hc hm => by
            have hUB := hM_Sch_sub w hw hc
            rcases mem_insert.mp hm with rfl | hco'
            · exact (mem_sdiff.mp hUB).2 hcstar_B0
            · exact hco_nU (mem_sdiff.mp (mem_singleton.mp hco' ▸ hUB)).1
          have hwn_eq : C.need6 w = 2 - C.q4 w := by
            rw [C.hneed w, if_pos hwP, if_neg hno, if_neg hns, hwd1]; omega
          have hcard_rhs : (univ \ (C.Sch w ∪ {cstar, co})).card = 2 + C.q4 w := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_union_of_disjoint hdj_S, C.hSch_card w, hwn_eq, card_pair hne_sc]
            have := C.hq_le w hwP; omega
          have hhit_eq : (univ.filter fun c => C.hit6 w c = 1) = univ \ (C.Sch w ∪ {cstar, co}) :=
            eq_of_subset_of_card_le hhit_sub (by have := C.hhit_lb w hwP; rw [hwd1] at this; omega)
          have hsub_f : C.forb6 w ⊆ {cstar, co} := fun c hc => by
            by_contra hn
            have hnotS : c ∉ C.Sch w := disjoint_right.mp (C.hSch_disj w) hc
            have hhit1 : c ∈ univ.filter fun x => C.hit6 w x = 1 := by
              rw [hhit_eq]; exact mem_sdiff.mpr ⟨mem_univ c, fun hu => (mem_union.mp hu).elim hnotS hn⟩
            exact (C.hhit_dT w c (mem_filter.mp hhit1).2).2 hc
          have hf2 : (C.forb6 w).card = 2 := by
            rw [C.hforb_eq w hwP]
            cases hcb : C.colB w with
            | none => exact absurd (C.hcolB_none.2 w hwP hwd1 hcb).1 hno
            | some cb => exact card_pair (C.hcolB_some w hwP cb hcb).2.1.symm
          exact eq_of_subset_of_card_le hsub_f (by rw [card_pair hne_sc, hf2])
        have hM_co_le1 : (M.filter fun w => C.colOf w = co).card ≤ 1 := by
          have hsub : insert v0 (M.filter fun w => C.colOf w = co) ⊆ C.P.filter fun v => C.colOf v = co :=
            insert_subset (mem_filter.mpr ⟨C.Out_sub_P hv0O, hco_forb_v0⟩)
              (fun w hw => mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hw).1).1, (mem_filter.mp hw).2⟩)
          have hnm : v0 ∉ M.filter fun w => C.colOf w = co := fun h =>
            (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_of_mem hv0O)
          have := (card_le_card hsub).trans (C.hstar_le2 co); rw [card_insert_of_notMem hnm] at this; omega
        have hM_nco_ge2 : 2 ≤ (M.filter fun w => C.colOf w ≠ co).card := by
          have hdj : Disjoint (M.filter fun w => C.colOf w = co) (M.filter fun w => C.colOf w ≠ co) :=
            disjoint_filter.mpr fun _ _ h1 h2 => h2 h1
          have hun : (M.filter fun w => C.colOf w = co) ∪ (M.filter fun w => C.colOf w ≠ co) = M := by
            ext w; simp only [mem_union, mem_filter]; by_cases h : C.colOf w = co <;> simp [h]
          have := card_union_of_disjoint hdj; rw [hun, hM3] at this; omega
        obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < (M.filter fun w => C.colOf w ≠ co).card)
        have hcol_cb : ∀ w ∈ M.filter (fun w => C.colOf w ≠ co), C.colOf w = cstar ∧ C.colB w = some co := fun w hw => by
          have hwM := (mem_filter.mp hw).1; have hne := (mem_filter.mp hw).2
          have hwP := (mem_sdiff.mp hwM).1; have hno : w ∉ C.Out := fun h => (mem_sdiff.mp hwM).2 (mem_insert_of_mem h)
          have hns : w ≠ C.s := fun e => (mem_sdiff.mp hwM).2 (e ▸ mem_insert_self _ _)
          have hfeq := hM_forb w hwM; rw [C.hforb_eq w hwP] at hfeq
          cases hcb : C.colB w with
          | none => exact absurd (C.hcolB_none.2 w hwP (hall_dT1 w (mem_erase.mpr ⟨hns, hwP⟩)) hcb).1 hno
          | some cb =>
            rw [hcb] at hfeq
            have hne_cb := (C.hcolB_some w hwP cb hcb).2.1
            have hc1 : C.colOf w ∈ ({cstar, co} : Finset (Fin 6)) := hfeq ▸ mem_insert_self _ _
            have hco_w : C.colOf w = cstar := (mem_insert.mp hc1).resolve_right (fun h => hne (mem_singleton.mp h))
            have hcb_m : cb ∈ ({cstar, co} : Finset (Fin 6)) := hfeq ▸ mem_insert_of_mem (mem_singleton_self _)
            have hcb_eq : cb = co := (mem_insert.mp hcb_m).resolve_left (fun h => hne_cb (h.trans hco_w.symm)) |> mem_singleton.mp
            exact ⟨hco_w, hcb_eq ▸ rfl⟩
        have h1 := hcol_cb w1 hw1; have h2 := hcol_cb w2 hw2
        exact C.hlin_col w1 (mem_sdiff.mp (mem_filter.mp hw1).1).1 w2 (mem_sdiff.mp (mem_filter.mp hw2).1).1
          hw12 co h1.2 h2.2 (h1.1.trans h2.1.symm)
      · -- co ∉ Sch s => Sch s = B0 => |Sch s ∩ B0| = 3 => sum_U ≥ 40, sum_load ≤ 45 => load co = 5 => hno_co5_P6!
        have hSB0_eq3 : (C.Sch C.s ∩ B0).card = 3 := by
          have hsub : C.Sch C.s ⊆ B0 := fun c hc => (mem_insert.mp (hSch_s_sub hc)).resolve_left (fun e => hco_s (e ▸ hc))
          rw [inter_eq_left.mpr hsub, hSch_s_3]
        exact hno_co5_P6 hP6 (by omega)

/-- Case `u = 1` (`|U| = 1`). -/
lemma peel_u1 (U : Finset (Fin 6)) (hU1 : U.card = 1)
    (hfail : ∀ c ∈ U, C.Fails U c) : False := by
  obtain ⟨c, hU_eq⟩ := card_eq_one.mp hU1
  subst hU_eq
  obtain ⟨b, hb⟩ := hfail c (mem_singleton_self c)
  have hsc_eq : ∀ v : Fin 13, C.sc {c} c v = 10 - 2 * C.dT v - C.q4 v - C.bSc c + C.hit6 v c := fun v => by
    dsimp only [sc]; rw [erase_singleton, filter_empty, card_empty, Nat.zero_min, Nat.sub_zero]
  have hAc_le : (C.A c).card ≤ 8 - C.bSc c := by have := C.load_le8 c; dsimp only [load] at this; omega
  have hb_le : b + 1 ≤ (C.A c).card := hb.trans (card_le_card (filter_subset _ _))
  have hv_q1_of_sc : ∀ v ∈ C.A c, C.sc {c} c v ≤ 7 - C.bSc c →
      C.dT v = 1 ∧ C.q4 v = 1 ∧ C.hit6 v c = 0 ∧ v ≠ C.s := fun v hvA hsc => by
    have hvP := (mem_filter.mp hvA).1; have hcS := (mem_filter.mp hvA).2
    rw [hsc_eq v] at hsc
    have hd := C.hd1 v hvP; have hq := C.hq_le v hvP; have hb6 := C.bSc_le6 c
    have hd1 : C.dT v = 1 := by omega
    have hq1 : C.q4 v = 1 := by omega
    have hh0 : C.hit6 v c = 0 := by omega
    have hns : v ≠ C.s := fun e => by
      subst e
      have hn0 : C.need6 C.s = 0 := by
        rw [C.hneed C.s, if_pos hvP, if_neg C.s_notMem_Out, if_pos rfl, hd1, hq1]
      have hpos : 1 ≤ C.need6 C.s := by rw [← C.hSch_card C.s]; exact card_pos.mpr ⟨c, hcS⟩
      omega
    exact ⟨hd1, hq1, hh0, hns⟩
  have hcolB_of_q1 : ∀ v ∈ C.A c, C.q4 v = 1 →
      ∃ cb : Fin 6, C.colB v = some cb ∧ C.bSc cb = 6 ∧ cb ≠ c ∧ cb ≠ C.colOf v ∧ C.forb6 v = {C.colOf v, cb} := fun v hvA hq1 => by
    have hvP := (mem_filter.mp hvA).1; have hcS := (mem_filter.mp hvA).2
    have hd1 : C.dT v = 1 := by have := C.hd1 v hvP; have := C.hq_le v hvP; omega
    cases hcb : C.colB v with
    | none => exfalso; have := (C.hcolB_none.2 v hvP hd1 hcb).2; omega
    | some cb =>
      obtain ⟨_, hne_col, hqiff⟩ := C.hcolB_some v hvP cb hcb
      have hf := C.hforb_eq v hvP; rw [hcb] at hf
      have hne_c : cb ≠ c := fun e => disjoint_left.mp (C.hSch_disj v) hcS (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
      exact ⟨cb, rfl, hqiff.mp hq1, hne_c, hne_col, hf⟩
  rcases C.hbSc_56 c with h5 | h6
  · -- bSc c = 5: sc ≥ 2 everywhere, so b = 2, |A c| = 3, load c = 8, ALL 3 of A c have dT=1, q4=1, hit6=0, ≠ s!
    have hb2 : b = 2 := by
      by_contra hne
      have hb_le1 : b ≤ 1 := by omega
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((C.A c).filter fun v => C.sc {c} c v ≤ b).card)
      have hvP := (mem_filter.mp (mem_filter.mp hv).1).1
      have hsc := (mem_filter.mp hv).2; rw [hsc_eq v] at hsc
      have := C.hd1 v hvP; have := C.hq_le v hvP; omega
    rw [hb2] at hb
    have hAc3 : (C.A c).card = 3 := by omega
    have hld8 : C.load c = 8 := by dsimp only [load]; omega
    have hall_q1 : ∀ v ∈ C.A c, C.dT v = 1 ∧ C.q4 v = 1 ∧ C.hit6 v c = 0 ∧ v ≠ C.s := fun v hvA => by
      have heq : (C.A c).filter (fun u => C.sc {c} c u ≤ 2) = C.A c :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hm : v ∈ (C.A c).filter (fun u => C.sc {c} c u ≤ 2) := heq.symm ▸ hvA
      exact hv_q1_of_sc v hvA (by have := (mem_filter.mp hm).2; omega)
    obtain ⟨v0, hv0⟩ := card_pos.mp (by
      have := card_sdiff_add_card_inter (C.A c) C.Out
      have : (C.A c ∩ C.Out).card ≤ 2 := (card_le_card inter_subset_right).trans C.hOut_le2
      omega : 0 < (C.A c \ C.Out).card)
    have hv0A := (mem_sdiff.mp hv0).1; have hv0no := (mem_sdiff.mp hv0).2
    have hv0P := (mem_filter.mp hv0A).1
    obtain ⟨hv0d, hv0q, hv0h0, hv0ns⟩ := hall_q1 v0 hv0A
    obtain ⟨cb, hcb_eq, hcb6, hcb_nec, hcb_necs, hf_v0⟩ := hcolB_of_q1 v0 hv0A hv0q
    set cs := C.colOf v0
    have hcs_nec : cs ≠ c := fun e => disjoint_left.mp (C.hSch_disj v0) (mem_filter.mp hv0A).2
      (hf_v0 ▸ e ▸ mem_insert_self _ _)
    have hSch_v0 : C.Sch v0 = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hv0A).2)
      (by rw [card_singleton, C.hSch_card v0, C.hneed v0, if_pos hv0P, if_neg hv0no, if_neg hv0ns, hv0d, hv0q])).symm
    have hhit_sub : (univ.filter fun x => C.hit6 v0 x = 1) ⊆ univ \ {c, cs, cb} := fun x hx => by
      have h1 := (mem_filter.mp hx).2; have hnf := (C.hhit_dT v0 x h1).2
      refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
      rcases mem_insert.mp hm with rfl | h2
      · omega
      · exact hnf (hf_v0.symm ▸ h2)
    have hcard_3 : (univ \ ({c, cs, cb} : Finset (Fin 6))).card = 3 := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hcs_nec.symm, hcb_nec.symm]), card_pair hcb_necs.symm]
    have hhit_eq : (univ.filter fun x => C.hit6 v0 x = 1) = univ \ {c, cs, cb} :=
      eq_of_subset_of_card_le hhit_sub (by have := C.hhit_lb v0 hv0P; rw [hv0d, hv0q] at this; omega)
    have hload8_other : ∀ x ∈ univ \ ({c, cs, cb} : Finset (Fin 6)), C.load x = 8 := fun x hx => by
      have hxm : x ∈ univ.filter (fun y => C.hit6 v0 y = 1) := hhit_eq.symm ▸ hx
      have hx_nS : x ∉ C.Sch v0 := by rw [hSch_v0]; exact fun e => (mem_sdiff.mp hx).2 (mem_singleton.mp e ▸ mem_insert_self _ _)
      have hle := C.hS1 v0 hv0P hv0ns c (mem_filter.mp hv0A).2 hv0h0 x hx_nS (mem_filter.mp hxm).2
      have h8 := C.load_le8 x; dsimp only [load, A] at hld8 h8 ⊢; omega
    have hSL44 : ∑ x : Fin 6, C.load x ≤ 44 := by
      have hsd_ge3 : 3 ≤ ∑ v ∈ C.P, C.dT v := by
        calc 3 = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, hAc3, mul_one]
          _ = ∑ v ∈ C.A c, C.dT v := sum_congr rfl fun v hv => (hall_q1 v hv).1.symm
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      have hsq_ge3 : 3 ≤ ∑ v ∈ C.P, C.q4 v := by
        calc 3 = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, hAc3, mul_one]
          _ = ∑ v ∈ C.A c, C.q4 v := sum_congr rfl fun v hv => (hall_q1 v hv).2.1.symm
          _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
      have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6
      by_cases h6' : C.P.card = 6
      · have h5' := (C.hP6 h6').1; have hO2 := C.hOut_le2; omega
      · have hO1 := C.hOut_P5 (by omega); omega
    have hsum_f : C.load cs + C.load cb ≤ 12 := by
      have hsp := sum_sdiff (subset_univ ({c, cs, cb} : Finset (Fin 6))) (f := C.load)
      have h3_sum : ∑ x ∈ univ \ ({c, cs, cb} : Finset (Fin 6)), C.load x = 24 := by
        rw [sum_congr rfl hload8_other, sum_const, smul_eq_mul, hcard_3]
      rw [sum_insert (by simp [hcs_nec.symm, hcb_nec.symm]), sum_pair hcb_necs.symm, hld8, h3_sum] at hsp
      omega
    have hcb_ge6 : 6 ≤ C.load cb := hcb6 ▸ C.load_ge_bSc cb
    have hcs_ge5 : 5 ≤ C.load cs := (C.bSc_ge5 cs).trans (C.load_ge_bSc cs)
    by_cases hcs5 : C.load cs = 5
    · -- load cs = 5 => bSc cs = 5, A cs = ∅ => ALL 3 vertices of A c have cs ∈ forb6 v => colOf v = cs => 3 ≤ 2!
      have hcs_b5 : C.bSc cs = 5 := by have := C.bSc_ge5 cs; have := C.load_ge_bSc cs; omega
      have hAcs0 : C.A cs = ∅ := card_eq_zero.mp (by dsimp only [load] at hcs5; omega)
      have hsub_star : C.A c ⊆ C.P.filter fun v => C.colOf v = cs := fun v hvA => by
        have hvP := (mem_filter.mp hvA).1; have hq1 := (hall_q1 v hvA).2.1
        obtain ⟨cbv, _, hcbv6, _, _, hfv⟩ := hcolB_of_q1 v hvA hq1
        have hnc : cs ∉ C.Sch v := fun h => by have : v ∈ C.A cs := mem_filter.mpr ⟨hvP, h⟩; rw [hAcs0] at this; exact notMem_empty _ this
        have hf : cs ∈ C.forb6 v := by
          by_contra hnf; have hle := C.hS0 v hvP c (mem_filter.mp hvA).2 cs hnc hnf
          dsimp only [load, A] at hld8 hcs5; omega
        rw [hfv] at hf
        rcases mem_insert.mp hf with h1 | h2
        · exact mem_filter.mpr ⟨hvP, h1.symm⟩
        · exfalso; rw [← mem_singleton.mp h2] at hcbv6; omega
      have := (card_le_card hsub_star).trans (C.hstar_le2 cs); omega
    · -- load cs = 6, load cb = 6 => A cb = ∅ (so ALL 3 of A c have cb ∈ forb6 v)!
      have hcs6 : C.load cs = 6 := by omega
      have hcb6_ld : C.load cb = 6 := by omega
      have hAcb0 : C.A cb = ∅ := card_eq_zero.mp (by dsimp only [load] at hcb6_ld; omega)
      have hall_cb_f : ∀ v ∈ C.A c, cb ∈ C.forb6 v := fun v hvA => by
        have hvP := (mem_filter.mp hvA).1
        have hnc : cb ∉ C.Sch v := fun h => by have : v ∈ C.A cb := mem_filter.mpr ⟨hvP, h⟩; rw [hAcb0] at this; exact notMem_empty _ this
        by_contra hnf; have hle := C.hS0 v hvP c (mem_filter.mp hvA).2 cb hnc hnf
        dsimp only [load, A] at hld8 hcb6_ld; omega
      have hcs_f_ge2 : 2 ≤ ((C.A c).filter fun v => cs ∈ C.forb6 v).card := by
        have hsub : C.A c \ C.A cs ⊆ (C.A c).filter fun v => cs ∈ C.forb6 v := fun v hv => by
          have hvA := (mem_sdiff.mp hv).1; have hvP := (mem_filter.mp hvA).1
          have hnc : cs ∉ C.Sch v := fun h => (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvP, h⟩)
          refine mem_filter.mpr ⟨hvA, ?_⟩
          by_contra hnf; have hle := C.hS0 v hvP c (mem_filter.mp hvA).2 cs hnc hnf
          dsimp only [load, A] at hld8 hcs6; omega
        have hAcs_le1 : (C.A cs).card ≤ 1 := by have := C.bSc_ge5 cs; dsimp only [load] at hcs6; omega
        have hsd := card_sdiff_add_card_inter (C.A c) (C.A cs)
        have hi : (C.A c ∩ C.A cs).card ≤ 1 := (card_le_card inter_subset_right).trans hAcs_le1
        exact (by omega : 2 ≤ (C.A c \ C.A cs).card).trans (card_le_card hsub)
      rcases C.hbSc_56 cs with hcs_b5 | hcs_b6
      · -- bSc cs = 5: both v1, v2 have q4 = 1 => colB ≠ cs => colOf v1 = cs = colOf v2 and colB v1 = some cb = colB v2 => hlin_col!
        obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < ((C.A c).filter fun v => cs ∈ C.forb6 v).card)
        have hget : ∀ v ∈ (C.A c).filter (fun v => cs ∈ C.forb6 v), C.colOf v = cs ∧ C.colB v = some cb := fun v hv => by
          have hvA := (mem_filter.mp hv).1; have hcsf := (mem_filter.mp hv).2
          have hcbf := hall_cb_f v hvA
          obtain ⟨cbv, hcbv_eq, hcbv6, _, hne_col, hfv⟩ := hcolB_of_q1 v hvA (hall_q1 v hvA).2.1
          rw [hfv] at hcsf hcbf
          have hcol : C.colOf v = cs := (mem_insert.mp hcsf).resolve_right (fun h => by rw [← mem_singleton.mp h] at hcbv6; omega) |>.symm
          have hcbv : cbv = cb := (mem_insert.mp hcbf).resolve_left (fun h => hcb_necs (h.trans hcol)) |> mem_singleton.mp |>.symm
          exact ⟨hcol, hcbv ▸ hcbv_eq⟩
        have h1 := hget v1 hv1; have h2 := hget v2 hv2
        exact C.hlin_col v1 (mem_filter.mp (mem_filter.mp hv1).1).1 v2 (mem_filter.mp (mem_filter.mp hv2).1).1
          hv12 cb h1.2 h2.2 (h1.1.trans h2.1.symm)
      · -- bSc cs = 6: A cs = ∅ => ALL 3 of A c have forb6 v = {cs, cb} => pigeonhole on colOf ∈ {cs, cb} gives 2 with same (colOf, colB)!
        have hAcs0 : C.A cs = ∅ := card_eq_zero.mp (by dsimp only [load] at hcs6; omega)
        have hall_both : ∀ v ∈ C.A c, (C.colOf v = cs ∧ C.colB v = some cb) ∨ (C.colOf v = cb ∧ C.colB v = some cs) := fun v hvA => by
          have hvP := (mem_filter.mp hvA).1
          have hnc : cs ∉ C.Sch v := fun h => by have : v ∈ C.A cs := mem_filter.mpr ⟨hvP, h⟩; rw [hAcs0] at this; exact notMem_empty _ this
          have hcsf : cs ∈ C.forb6 v := by
            by_contra hnf; have hle := C.hS0 v hvP c (mem_filter.mp hvA).2 cs hnc hnf
            dsimp only [load, A] at hld8 hcs6; omega
          have hcbf := hall_cb_f v hvA
          obtain ⟨cbv, hcbv_eq, _, _, hne_col, hfv⟩ := hcolB_of_q1 v hvA (hall_q1 v hvA).2.1
          rw [hfv] at hcsf hcbf
          rcases mem_insert.mp hcsf with h1 | h2
          · left; refine ⟨h1.symm, ?_⟩
            have : cb = cbv := (mem_insert.mp hcbf).resolve_left (fun h => hcb_necs (h.trans h1.symm)) |> mem_singleton.mp
            exact this ▸ hcbv_eq
          · right; have hcbv_s : cbv = cs := (mem_singleton.mp h2).symm
            refine ⟨?_, hcbv_s ▸ hcbv_eq⟩
            exact ((mem_insert.mp hcbf).resolve_right (fun h => hcb_necs (mem_singleton.mp h |>.trans hcbv_s))).symm
        have hpart : (C.A c).card = ((C.A c).filter fun v => C.colOf v = cs).card + ((C.A c).filter fun v => C.colOf v = cb).card := by
          rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => hcb_necs (h2.symm.trans h1))]
          congr 1; ext v; simp only [mem_union, mem_filter]
          exact ⟨fun hv => (hall_both v hv).elim (fun h => Or.inl ⟨hv, h.1⟩) (fun h => Or.inr ⟨hv, h.1⟩),
            fun h => h.elim And.left And.left⟩
        by_cases hge2 : 2 ≤ ((C.A c).filter fun v => C.colOf v = cs).card
        · obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < ((C.A c).filter fun v => C.colOf v = cs).card)
          have h1 := (hall_both v1 (mem_filter.mp hv1).1).resolve_right (fun h => hcb_necs (h.1.symm.trans (mem_filter.mp hv1).2))
          have h2 := (hall_both v2 (mem_filter.mp hv2).1).resolve_right (fun h => hcb_necs (h.1.symm.trans (mem_filter.mp hv2).2))
          exact C.hlin_col v1 (mem_filter.mp (mem_filter.mp hv1).1).1 v2 (mem_filter.mp (mem_filter.mp hv2).1).1
            hv12 cb h1.2 h2.2 (h1.1.trans h2.1.symm)
        · obtain ⟨v1, hv1, v2, hv2, hv12⟩ := one_lt_card.mp (by omega : 1 < ((C.A c).filter fun v => C.colOf v = cb).card)
          have h1 := (hall_both v1 (mem_filter.mp hv1).1).resolve_left (fun h => hcb_necs (h.1.symm.trans (mem_filter.mp hv1).2).symm)
          have h2 := (hall_both v2 (mem_filter.mp hv2).1).resolve_left (fun h => hcb_necs (h.1.symm.trans (mem_filter.mp hv2).2).symm)
          exact C.hlin_col v1 (mem_filter.mp (mem_filter.mp hv1).1).1 v2 (mem_filter.mp (mem_filter.mp hv2).1).1
            hv12 cs h1.2 h2.2 (h1.1.trans h2.1.symm)
  · -- bSc c = 6: sc ≥ 1 everywhere, so b = 1, |A c| = 2, load c = 8, BOTH v1, v2 ∈ A c have dT=1, q4=1, hit6=0, ≠ s!
    have hb1 : b = 1 := by
      by_contra hne
      have hb0 : b = 0 := by omega
      rw [hb0] at hb
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < ((C.A c).filter fun v => C.sc {c} c v ≤ 0).card)
      have hvP := (mem_filter.mp (mem_filter.mp hv).1).1
      have hsc := (mem_filter.mp hv).2; rw [hsc_eq v] at hsc
      have := C.hd1 v hvP; have := C.hq_le v hvP; omega
    rw [hb1] at hb
    have hAc2 : (C.A c).card = 2 := by omega
    have hld8 : C.load c = 8 := by dsimp only [load]; omega
    have hall_q1 : ∀ v ∈ C.A c, C.dT v = 1 ∧ C.q4 v = 1 ∧ C.hit6 v c = 0 ∧ v ≠ C.s := fun v hvA => by
      have heq : (C.A c).filter (fun u => C.sc {c} c u ≤ 1) = C.A c :=
        eq_of_subset_of_card_le (filter_subset _ _) (by omega)
      have hm : v ∈ (C.A c).filter (fun u => C.sc {c} c u ≤ 1) := heq.symm ▸ hvA
      exact hv_q1_of_sc v hvA (by have := (mem_filter.mp hm).2; omega)
    obtain ⟨v1, hv1A, v2, hv2A, hv12⟩ := one_lt_card.mp (by omega : 1 < (C.A c).card)
    have hAc_pair : C.A c = {v1, v2} := (eq_of_subset_of_card_le
      (insert_subset hv1A (singleton_subset_iff.mpr hv2A)) (by rw [card_pair hv12, hAc2])).symm
    have hv1P := (mem_filter.mp hv1A).1; have hv2P := (mem_filter.mp hv2A).1
    obtain ⟨hv1d, hv1q, hv1h0, hv1ns⟩ := hall_q1 v1 hv1A
    obtain ⟨hv2d, hv2q, hv2h0, hv2ns⟩ := hall_q1 v2 hv2A
    obtain ⟨c6', hcb1, hc6'_6, hc6'_nec, hc6'_ne1, hf1⟩ := hcolB_of_q1 v1 hv1A hv1q
    obtain ⟨cb2, hcb2, hcb2_6, hcb2_nec, hc6'_ne2, hf2⟩ := hcolB_of_q1 v2 hv2A hv2q
    have hcb2_eq : cb2 = c6' := by
      by_contra hne
      have hsub : ({c, c6', cb2} : Finset (Fin 6)) ⊆ univ.filter fun x => C.bSc x = 6 := by
        intro x hx; rcases mem_insert.mp hx with rfl | h2
        · exact mem_filter.mpr ⟨mem_univ _, h6⟩
        · rcases mem_insert.mp h2 with rfl | h3
          · exact mem_filter.mpr ⟨mem_univ _, hc6'_6⟩
          · rw [mem_singleton.mp h3]; exact mem_filter.mpr ⟨mem_univ _, hcb2_6⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hc6'_nec.symm, hcb2_nec.symm]), card_pair (Ne.symm hne), C.hB6_card] at this
      omega
    rw [hcb2_eq] at hcb2 hcb2_6 hcb2_nec hc6'_ne2 hf2
    have hcol_ne : C.colOf v1 ≠ C.colOf v2 := C.hlin_col v1 hv1P v2 hv2P hv12 c6' hcb1 hcb2
    have hcol1_nec : C.colOf v1 ≠ c := fun e => disjoint_left.mp (C.hSch_disj v1) (mem_filter.mp hv1A).2 (hf1 ▸ e ▸ mem_insert_self _ _)
    have hcol2_nec : C.colOf v2 ≠ c := fun e => disjoint_left.mp (C.hSch_disj v2) (mem_filter.mp hv2A).2 (hf2 ▸ e ▸ mem_insert_self _ _)
    have hhit_v : ∀ v ∈ C.A c, (univ.filter fun x => C.hit6 v x = 1) = univ \ {c, C.colOf v, c6'} := fun v hvA => by
      have hvP := (mem_filter.mp hvA).1; obtain ⟨hvd, hvq, hvh0, _⟩ := hall_q1 v hvA
      have hfv : C.forb6 v = {C.colOf v, c6'} := by
        rw [hAc_pair] at hvA; rcases mem_insert.mp hvA with rfl | h2; exact hf1; rw [mem_singleton.mp h2]; exact hf2
      have hne_c : C.colOf v ≠ c := fun e => disjoint_left.mp (C.hSch_disj v) (mem_filter.mp hvA).2 (hfv ▸ e ▸ mem_insert_self _ _)
      have hne_6 : c6' ≠ C.colOf v := by
        rw [hAc_pair] at hvA; rcases mem_insert.mp hvA with rfl | h2; exact hc6'_ne1; rw [mem_singleton.mp h2]; exact hc6'_ne2
      have hsub : (univ.filter fun x => C.hit6 v x = 1) ⊆ univ \ {c, C.colOf v, c6'} := fun x hx => by
        have h1 := (mem_filter.mp hx).2; have hnf := (C.hhit_dT v x h1).2
        refine mem_sdiff.mpr ⟨mem_univ x, fun hm => ?_⟩
        rcases mem_insert.mp hm with rfl | h2; omega; exact hnf (hfv.symm ▸ h2)
      have hc3 : (univ \ ({c, C.colOf v, c6'} : Finset (Fin 6))).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hne_c.symm, hc6'_nec.symm]), card_pair hne_6.symm]
      exact eq_of_subset_of_card_le hsub (by have := C.hhit_lb v hvP; rw [hvd, hvq] at this; omega)
    have hnonOut_load8 : ∀ v ∈ C.A c, v ∉ C.Out → ∀ x ∈ univ \ ({c, C.colOf v, c6'} : Finset (Fin 6)), C.load x = 8 := by
      intro v hvA hvno x hx
      have hvP := (mem_filter.mp hvA).1; obtain ⟨hvd, hvq, hvh0, hvns⟩ := hall_q1 v hvA
      have hSch : C.Sch v = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hvA).2)
        (by rw [card_singleton, C.hSch_card v, C.hneed v, if_pos hvP, if_neg hvno, if_neg hvns, hvd, hvq])).symm
      have hxm : x ∈ univ.filter (fun y => C.hit6 v y = 1) := (hhit_v v hvA).symm ▸ hx
      have hx_nS : x ∉ C.Sch v := by rw [hSch]; exact fun e => (mem_sdiff.mp hx).2 (mem_singleton.mp e ▸ mem_insert_self _ _)
      have hle := C.hS1 v hvP hvns c (mem_filter.mp hvA).2 hvh0 x hx_nS (mem_filter.mp hxm).2
      have h8 := C.load_le8 x; dsimp only [load, A] at hld8 h8 ⊢; omega
    have hsq_ge2 : 2 ≤ ∑ v ∈ C.P, C.q4 v := by
      calc 2 = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, hAc2, mul_one]
        _ = ∑ v ∈ C.A c, C.q4 v := sum_congr rfl fun v hv => (hall_q1 v hv).2.1.symm
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hsd_ge2 : 2 ≤ ∑ v ∈ C.P, C.dT v := by
      calc 2 = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, hAc2, mul_one]
        _ = ∑ v ∈ C.A c, C.dT v := sum_congr rfl fun v hv => (hall_q1 v hv).1.symm
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hcase_one_out : ∀ va ∈ C.A c, ∀ vb ∈ C.A c, va ≠ vb → va ∈ C.Out → vb ∉ C.Out → False := by
      intro va hvaA vb hvbA hvab hvaO hvbno
      have hvaP := (mem_filter.mp hvaA).1; have hvbP := (mem_filter.mp hvbA).1
      obtain ⟨hvad, hvaq, hvah0, hvans⟩ := hall_q1 va hvaA
      obtain ⟨hvbd, hvbq, hvbh0, hvbns⟩ := hall_q1 vb hvbA
      have hfa : C.forb6 va = {C.colOf va, c6'} := by
        rw [hAc_pair] at hvaA; rcases mem_insert.mp hvaA with rfl | h2; exact hf1; rw [mem_singleton.mp h2]; exact hf2
      have hfb : C.forb6 vb = {C.colOf vb, c6'} := by
        rw [hAc_pair] at hvbA; rcases mem_insert.mp hvbA with rfl | h2; exact hf1; rw [mem_singleton.mp h2]; exact hf2
      have hcol_ab : C.colOf va ≠ C.colOf vb := by
        rw [hAc_pair] at hvaA hvbA
        rcases mem_insert.mp hvaA with rfl | h2a <;> rcases mem_insert.mp hvbA with rfl | h2b
        · exact absurd rfl hvab
        · rw [mem_singleton.mp h2b]; exact hcol_ne
        · rw [mem_singleton.mp h2a]; exact hcol_ne.symm
        · exact absurd ((mem_singleton.mp h2a).trans (mem_singleton.mp h2b).symm) hvab
      have hcolb_nec : C.colOf vb ≠ c := fun e => disjoint_left.mp (C.hSch_disj vb) (mem_filter.mp hvbA).2 (hfb ▸ e ▸ mem_insert_self _ _)
      have hcolb_ne6 : c6' ≠ C.colOf vb := by
        rw [hAc_pair] at hvbA; rcases mem_insert.mp hvbA with rfl | h2; exact hc6'_ne1; rw [mem_singleton.mp h2]; exact hc6'_ne2
      set cb0 := C.colOf vb
      have hload8_3 : ∀ x ∈ univ \ ({c, cb0, c6'} : Finset (Fin 6)), C.load x = 8 := hnonOut_load8 vb hvbA hvbno
      have hc3 : (univ \ ({c, cb0, c6'} : Finset (Fin 6))).card = 3 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
          card_insert_of_notMem (by simp [hcolb_nec.symm, hc6'_nec.symm]), card_pair hcolb_ne6.symm]
      have hsum_rem : C.load cb0 + C.load c6' + 32 = ∑ x : Fin 6, C.load x := by
        have hsp := sum_sdiff (subset_univ ({c, cb0, c6'} : Finset (Fin 6))) (f := C.load)
        have h3s : ∑ x ∈ univ \ ({c, cb0, c6'} : Finset (Fin 6)), C.load x = 24 := by
          rw [sum_congr rfl hload8_3, sum_const, smul_eq_mul, hc3]
        rw [sum_insert (by simp [hcolb_nec.symm, hc6'_nec.symm]), sum_pair hcolb_ne6.symm, hld8, h3s] at hsp; omega
      have hcb0_b5 : C.bSc cb0 = 5 := by
        by_contra hne
        have h6' : C.bSc cb0 = 6 := by rcases C.hbSc_56 cb0 with h | h <;> omega
        have hsub : ({c, cb0, c6'} : Finset (Fin 6)) ⊆ univ.filter fun x => C.bSc x = 6 := by
          intro x hx; rcases mem_insert.mp hx with rfl | h2
          · exact mem_filter.mpr ⟨mem_univ _, h6⟩
          · rcases mem_insert.mp h2 with rfl | h3
            · exact mem_filter.mpr ⟨mem_univ _, h6'⟩
            · rw [mem_singleton.mp h3]; exact mem_filter.mpr ⟨mem_univ _, hc6'_6⟩
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hcolb_nec.symm, hc6'_nec.symm]), card_pair hcolb_ne6.symm, C.hB6_card] at this
        omega
      have hc6'_ge6 : 6 ≤ C.load c6' := hc6'_6 ▸ C.load_ge_bSc c6'
      have hcb0_ge5 : 5 ≤ C.load cb0 := hcb0_b5 ▸ C.load_ge_bSc cb0
      have hcb0_ge6 : 6 ≤ C.load cb0 := by
        by_contra hlt
        have h5' : C.load cb0 = 5 := by omega
        have hA0 : C.A cb0 = ∅ := card_eq_zero.mp (by dsimp only [load] at h5'; omega)
        have hnc : cb0 ∉ C.Sch va := fun h => by have : va ∈ C.A cb0 := mem_filter.mpr ⟨hvaP, h⟩; rw [hA0] at this; exact notMem_empty _ this
        have hnf : cb0 ∉ C.forb6 va := by rw [hfa]; simp [hcol_ab.symm, hcolb_ne6.symm]
        have hle := C.hS0 va hvaP c (mem_filter.mp hvaA).2 cb0 hnc hnf
        dsimp only [load, A] at hld8 h5'; omega
      have hsd0 : C.dT C.s = 0 := by
        by_contra hne
        have hs2 : C.need6 C.s ≤ 2 := by
          rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
          have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
        have hall1 := (C.need6_s_le2_sum_load hs2).1
        have hsd : ∑ v ∈ C.P, C.dT v = C.P.card := by
          calc ∑ v ∈ C.P, C.dT v = ∑ _v ∈ C.P, 1 := sum_congr rfl hall1
            _ = C.P.card := by rw [sum_const, smul_eq_mul, mul_one]
        have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6; have hO := C.hOut_le2
        omega
      have hs_n3 : C.need6 C.s = 3 := by
        rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl, hsd0]
        have := C.hq_le C.s C.hsP; omega
      have hforb_s_1 : (C.forb6 C.s).card = 1 := by
        rw [C.hforb_eq C.s C.hsP]
        cases hcb : C.colB C.s with
        | none => simp
        | some cb => exfalso; have := (C.hcolB_some C.s C.hsP cb hcb).1; omega
      have hSL45 : ∑ x : Fin 6, C.load x ≤ 45 := by
        have hSL := C.sum_load_le
        by_cases h6' : C.P.card = 6
        · exact hSL.2.1 h6'
        · have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6
          have hO1 := C.hOut_P5 (by omega)
          by_cases h5' : C.P.card = 5
          · have := (C.hP5 h5').1; omega
          · omega
      have hex_cl : ∃ cl : Fin 6, (cl = cb0 ∨ cl = c6') ∧ C.load cl = 6 ∧ cl ∉ C.Sch C.s := by
        by_cases h6c : C.load c6' = 6
        · refine ⟨c6', Or.inr rfl, h6c, fun h => ?_⟩
          have h1 : 1 ≤ (C.A c6').card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, h⟩⟩
          dsimp only [load] at h6c; omega
        · have hcb0_6 : C.load cb0 = 6 := by omega
          have hcb0_in_va : cb0 ∈ C.Sch va := by
            by_contra hnc
            have hnf : cb0 ∉ C.forb6 va := by rw [hfa]; simp [hcol_ab.symm, hcolb_ne6.symm]
            have hle := C.hS0 va hvaP c (mem_filter.mp hvaA).2 cb0 hnc hnf
            dsimp only [load, A] at hld8 hcb0_6; omega
          have hA_cb0 : C.A cb0 = {va} := (eq_of_subset_of_card_le
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvaP, hcb0_in_va⟩))
            (by rw [card_singleton]; dsimp only [load, A] at hcb0_6 ⊢; omega)).symm
          exact ⟨cb0, Or.inl rfl, hcb0_6, fun h => hvans (mem_singleton.mp (hA_cb0 ▸ mem_filter.mpr ⟨C.hsP, h⟩)).symm⟩
      obtain ⟨cl, hcl_or, hcl6, hcl_ns⟩ := hex_cl
      have hcl_nec : cl ≠ c := hcl_or.elim (fun e => e ▸ hcolb_nec) (fun e => e ▸ hc6'_nec)
      have hc_ns : c ∉ C.Sch C.s := fun h => by
        have hm : C.s ∈ ({v1, v2} : Finset (Fin 13)) := hAc_pair ▸ mem_filter.mpr ⟨C.hsP, h⟩
        rcases mem_insert.mp hm with h1 | h2; exact hv1ns h1.symm; exact hv2ns (mem_singleton.mp h2).symm
      have hex_c2 : ∃ c2 ∈ C.Sch C.s, c2 ∈ univ \ ({c, cb0, c6'} : Finset (Fin 6)) := by
        by_contra hall; push Not at hall
        have hsub : C.Sch C.s ⊆ ({cb0, c6'} : Finset (Fin 6)) := fun x hx => by
          have hm : x ∈ ({c, cb0, c6'} : Finset (Fin 6)) := by
            by_contra hn; exact hall x hx (mem_sdiff.mpr ⟨mem_univ x, hn⟩)
          exact (mem_insert.mp hm).resolve_left (fun e => hc_ns (e ▸ hx))
        have := card_le_card hsub; rw [C.hSch_card C.s, hs_n3, card_pair hcolb_ne6.symm] at this; omega
      obtain ⟨c2, hc2s, hc2_in⟩ := hex_c2
      have hSch_vb : C.Sch vb = {c} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mp hvbA).2)
        (by rw [card_singleton, C.hSch_card vb, C.hneed vb, if_pos hvbP, if_neg hvbno, if_neg hvbns, hvbd, hvbq])).symm
      have hc2_nvb : c2 ∉ C.Sch vb := by rw [hSch_vb]; exact fun e => (mem_sdiff.mp hc2_in).2 (mem_singleton.mp e ▸ mem_insert_self _ _)
      have hc2_hit : C.hit6 vb c2 = 1 := by
        have hm : c2 ∈ univ.filter (fun x => C.hit6 vb x = 1) := (hhit_v vb hvbA).symm ▸ hc2_in
        exact (mem_filter.mp hm).2
      have hc_fs : c ∈ C.forb6 C.s :=
        (C.hS_s vb hvbP hvbns c (mem_filter.mp hvbA).2 hvbh0 c2 hc2s hc2_nvb hc2_hit).resolve_left hc_ns
      have hcl_fs : cl ∈ C.forb6 C.s := by
        by_contra hnf
        have hle := C.hS0 C.s C.hsP c2 hc2s cl hcl_ns hnf
        have h8 := hload8_3 c2 hc2_in; dsimp only [load, A] at h8 hcl6; omega
      have h2le := card_le_card (insert_subset hc_fs (singleton_subset_iff.mpr hcl_fs))
      rw [card_pair hcl_nec.symm, hforb_s_1] at h2le; omega
    by_cases h1O : v1 ∈ C.Out
    · by_cases h2O : v2 ∈ C.Out
      · -- BOTH v1, v2 ∈ Out => Out = {v1, v2}, P.card = 6, ∑ load ≤ 45!
        have hOut_pair : C.Out = {v1, v2} := (eq_of_subset_of_card_le
          (insert_subset h1O (singleton_subset_iff.mpr h2O))
          (by rw [card_pair hv12]; exact C.hOut_le2)).symm
        have hO2 : C.Out.card = 2 := by rw [hOut_pair, card_pair hv12]
        have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
        have hSL45 : ∑ x : Fin 6, C.load x ≤ 45 := C.sum_load_le.2.1 hP6
        have hSch1_2 : (C.Sch v1).card = 2 := by rw [C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos h1O, hv1q]
        have hSch2_2 : (C.Sch v2).card = 2 := by rw [C.hSch_card v2, C.hneed v2, if_pos hv2P, if_pos h2O, hv2q]
        obtain ⟨a1, ha1_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mp hv1A).2, hSch1_2] : ((C.Sch v1).erase c).card = 1)
        obtain ⟨a2, ha2_eq⟩ := card_eq_one.mp (by rw [card_erase_of_mem (mem_filter.mp hv2A).2, hSch2_2] : ((C.Sch v2).erase c).card = 1)
        have ha1_S : a1 ∈ C.Sch v1 := mem_of_mem_erase (ha1_eq ▸ mem_singleton_self a1)
        have ha1_nec : a1 ≠ c := (mem_erase.mp (ha1_eq ▸ mem_singleton_self a1)).1
        have ha2_S : a2 ∈ C.Sch v2 := mem_of_mem_erase (ha2_eq ▸ mem_singleton_self a2)
        have ha2_nec : a2 ≠ c := (mem_erase.mp (ha2_eq ▸ mem_singleton_self a2)).1
        have hSch1_pair : C.Sch v1 = {c, a1} := by
          ext x; simp only [mem_insert, mem_singleton]
          exact ⟨fun hx => if e : x = c then Or.inl e else Or.inr (mem_singleton.mp (ha1_eq ▸ mem_erase.mpr ⟨e, hx⟩)),
            fun h => h.elim (fun e => e ▸ (mem_filter.mp hv1A).2) (fun e => e ▸ ha1_S)⟩
        have hSch2_pair : C.Sch v2 = {c, a2} := by
          ext x; simp only [mem_insert, mem_singleton]
          exact ⟨fun hx => if e : x = c then Or.inl e else Or.inr (mem_singleton.mp (ha2_eq ▸ mem_erase.mpr ⟨e, hx⟩)),
            fun h => h.elim (fun e => e ▸ (mem_filter.mp hv2A).2) (fun e => e ▸ ha2_S)⟩
        have ha1_ne6 : a1 ≠ c6' := fun e => disjoint_left.mp (C.hSch_disj v1) ha1_S (hf1 ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
        have ha2_ne6 : a2 ≠ c6' := fun e => disjoint_left.mp (C.hSch_disj v2) ha2_S (hf2 ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
        have hload8_out : ∀ x ∈ univ \ ({c, c6', a1, a2} : Finset (Fin 6)), C.load x = 8 := fun x hx => by
          have hnm := (mem_sdiff.mp hx).2
          have hx_nS1 : x ∉ C.Sch v1 := by rw [hSch1_pair]; intro h; rcases mem_insert.mp h with rfl | h'; exact hnm (by simp); rw [mem_singleton.mp h'] at hnm; exact hnm (by simp)
          have hx_nS2 : x ∉ C.Sch v2 := by rw [hSch2_pair]; intro h; rcases mem_insert.mp h with rfl | h'; exact hnm (by simp); rw [mem_singleton.mp h'] at hnm; exact hnm (by simp)
          have hx_ne6 : x ≠ c6' := fun e => hnm (by simp [e])
          by_cases e1 : x = C.colOf v1
          · have hnf2 : x ∉ C.forb6 v2 := by rw [hf2]; simp [e1 ▸ hcol_ne, hx_ne6]
            have hle := C.hS6 v2 h2O v1 h1O hv12.symm c (mem_filter.mp hv2A).2 (mem_filter.mp hv1A).2 x hx_nS2 hx_nS1 hnf2 (by omega)
            have h8 := C.load_le8 x; dsimp only [load, A] at hld8 h8 ⊢; omega
          · have hnf1 : x ∉ C.forb6 v1 := by rw [hf1]; simp [e1, hx_ne6]
            have hle := C.hS6 v1 h1O v2 h2O hv12 c (mem_filter.mp hv1A).2 (mem_filter.mp hv2A).2 x hx_nS1 hx_nS2 hnf1 (by omega)
            have h8 := C.load_le8 x; dsimp only [load, A] at hld8 h8 ⊢; omega
        have hb5_other : ∀ x : Fin 6, x ≠ c → x ≠ c6' → C.bSc x = 5 := fun x h1 h2 => by
          by_contra hne
          have hx6 : C.bSc x = 6 := by rcases C.hbSc_56 x with h | h <;> omega
          have hsub : ({c, c6', x} : Finset (Fin 6)) ⊆ univ.filter fun y => C.bSc y = 6 := by
            intro y hy; rcases mem_insert.mp hy with rfl | h'; exact mem_filter.mpr ⟨mem_univ _, h6⟩
            rcases mem_insert.mp h' with rfl | h''; exact mem_filter.mpr ⟨mem_univ _, hc6'_6⟩
            rw [mem_singleton.mp h'']; exact mem_filter.mpr ⟨mem_univ _, hx6⟩
          have := card_le_card hsub
          rw [card_insert_of_notMem (by simp [hc6'_nec.symm, h1.symm]), card_pair h2.symm, C.hB6_card] at this; omega
        have hsq_ge3 : 3 ≤ ∑ v ∈ C.P, C.q4 v := by
          have hcard_ge2 : 2 ≤ (univ \ ({c, c6', a1, a2} : Finset (Fin 6))).card := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
            have hle4 : ({c, c6', a1, a2} : Finset (Fin 6)).card ≤ 4 :=
              (card_insert_le _ _).trans (Nat.add_le_add_right ((card_insert_le _ _).trans (Nat.add_le_add_right (card_insert_le _ _) 1)) 1)
            omega
          obtain ⟨x1, hx1, x2, hx2, hx12⟩ := one_lt_card.mp (by omega : 1 < (univ \ ({c, c6', a1, a2} : Finset (Fin 6))).card)
          have hex_x : ∃ x ∈ univ \ ({c, c6', a1, a2} : Finset (Fin 6)), x ≠ C.colOf v1 :=
            if e : x1 = C.colOf v1 then ⟨x2, hx2, fun e2 => hx12 (e.trans e2.symm)⟩ else ⟨x1, hx1, e⟩
          obtain ⟨x, hx, hx_nc1⟩ := hex_x
          have hx_nec : x ≠ c := fun e => (mem_sdiff.mp hx).2 (by simp [e])
          have hx_ne6 : x ≠ c6' := fun e => (mem_sdiff.mp hx).2 (by simp [e])
          have hx_ld8 : C.load x = 8 := hload8_out x hx
          have hx_b5 : C.bSc x = 5 := hb5_other x hx_nec hx_ne6
          have hAx3 : (C.A x).card = 3 := by dsimp only [load] at hx_ld8; omega
          have hAx_disj_Out : Disjoint (C.A x) C.Out := disjoint_left.mpr fun u huA huO => by
            rw [hOut_pair] at huO
            rcases mem_insert.mp huO with rfl | hu2
            · have := (mem_filter.mp huA).2; rw [hSch1_pair] at this; rcases mem_insert.mp this with rfl | h'
              exact hx_nec rfl; rw [mem_singleton.mp h'] at hx; exact (mem_sdiff.mp hx).2 (by simp)
            · rw [mem_singleton.mp hu2] at huA; have := (mem_filter.mp huA).2; rw [hSch2_pair] at this
              rcases mem_insert.mp this with rfl | h'
              exact hx_nec rfl; rw [mem_singleton.mp h'] at hx; exact (mem_sdiff.mp hx).2 (by simp)
          have hx_hit1 : C.hit6 v1 x = 1 := by
            have hm : x ∈ univ \ ({c, C.colOf v1, c6'} : Finset (Fin 6)) :=
              mem_sdiff.mpr ⟨mem_univ x, by simp [hx_nec, hx_nc1, hx_ne6]⟩
            have hm' : x ∈ univ.filter (fun y => C.hit6 v1 y = 1) := (hhit_v v1 hv1A).symm ▸ hm
            exact (mem_filter.mp hm').2
          have hx_nS1 : x ∉ C.Sch v1 := fun h => disjoint_left.mp hAx_disj_Out (mem_filter.mpr ⟨hv1P, h⟩) h1O
          have hall_cf : ∀ w ∈ C.A x, c ∈ C.forb6 w := fun w hwA => by
            have hwP := (mem_filter.mp hwA).1; have hwno : w ∉ C.Out := disjoint_left.mp hAx_disj_Out hwA
            have hc_nw : c ∉ C.Sch w := fun h => by
              have hm : w ∈ C.Out := hOut_pair.symm ▸ hAc_pair ▸ mem_filter.mpr ⟨hwP, h⟩
              exact hwno hm
            exact (C.hS_out v1 h1O w (mem_sdiff.mpr ⟨hwP, hwno⟩) c (mem_filter.mp hv1A).2 hv1h0
              x (mem_filter.mp hwA).2 hx_nS1 hx_hit1).resolve_left hc_nw
          have hex_w : ∃ w ∈ C.A x, C.colOf w ≠ c := by
            by_contra hall; push Not at hall
            have hsub : C.A x ⊆ C.P.filter fun w => C.colOf w = c := fun w hw =>
              mem_filter.mpr ⟨(mem_filter.mp hw).1, hall w hw⟩
            have := (card_le_card hsub).trans (C.hstar_le2 c); omega
          obtain ⟨w, hwA, hw_nc⟩ := hex_w
          have hwP := (mem_filter.mp hwA).1; have hwno : w ∉ C.Out := disjoint_left.mp hAx_disj_Out hwA
          have hwq1 : C.q4 w = 1 := by
            have hcf := hall_cf w hwA; rw [C.hforb_eq w hwP] at hcf
            cases hcb : C.colB w with
            | none => rw [hcb] at hcf; exact absurd (mem_singleton.mp hcf).symm hw_nc
            | some cb =>
              rw [hcb] at hcf
              have hcb_eq : cb = c := (mem_insert.mp hcf).resolve_left (fun h => hw_nc h.symm) |> mem_singleton.mp |>.symm
              exact (C.hcolB_some w hwP cb hcb).2.2.mpr (hcb_eq ▸ h6)
          have hsub3 : ({w, v1, v2} : Finset (Fin 13)) ⊆ C.P :=
            insert_subset hwP (insert_subset hv1P (singleton_subset_iff.mpr hv2P))
          have hnw : w ∉ ({v1, v2} : Finset (Fin 13)) := hOut_pair ▸ hwno
          have hle := sum_le_sum_of_subset (f := C.q4) hsub3
          rw [sum_insert hnw, sum_pair hv12, hwq1, hv1q, hv2q] at hle; exact hle
        have hSL44 : ∑ x : Fin 6, C.load x ≤ 44 := by
          have hN := C.sum_need_eq; have hL := C.sum_load_eq; have h5' := (C.hP6 hP6).1; omega
        by_cases ha12 : a1 = a2
        · -- a1 = a2: univ \ {c, c6', a1} has 3 colors of load 8 + c (load 8) = 32, a1 has load ≥ 7 (v1, v2 ∈ A a1), c6' ≥ 6 => ∑ load ≥ 45 > 44!
          have hc3 : (univ \ ({c, c6', a1, a2} : Finset (Fin 6))).card = 3 := by
            rw [ha12]
            have heq : ({c, c6', a2, a2} : Finset (Fin 6)) = {c, c6', a2} := by ext x; simp
            rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_insert_of_notMem (by simp [hc6'_nec.symm, ha2_nec.symm]), card_pair ha2_ne6.symm]
          have ha1_ge7 : 7 ≤ C.load a1 := by
            have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hv1P, ha1_S⟩)
              (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv2P, ha12 ▸ ha2_S⟩)) : ({v1, v2} : Finset (Fin 13)) ⊆ C.A a1)
            rw [card_pair hv12] at h2; have := C.bSc_ge5 a1; dsimp only [load]; omega
          have hsp := sum_sdiff (subset_univ ({c, c6', a1} : Finset (Fin 6))) (f := C.load)
          have h3s : ∑ x ∈ univ \ ({c, c6', a1} : Finset (Fin 6)), C.load x = 24 := by
            have heq : univ \ ({c, c6', a1} : Finset (Fin 6)) = univ \ {c, c6', a1, a2} := by
              rw [ha12]; congr 1; ext x; simp
            rw [heq, sum_congr rfl hload8_out, sum_const, smul_eq_mul, hc3]
          rw [sum_insert (by simp [hc6'_nec.symm, ha1_nec.symm]), sum_pair ha1_ne6.symm, hld8, h3s] at hsp
          have hc6'_ge6 : 6 ≤ C.load c6' := hc6'_6 ▸ C.load_ge_bSc c6'
          omega
        · -- a1 ≠ a2: univ \ {c, c6', a1, a2} has 2 colors {c3, c4} of load 8!
          have hc2 : (univ \ ({c, c6', a1, a2} : Finset (Fin 6))).card = 2 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_insert_of_notMem (by simp [hc6'_nec.symm, ha1_nec.symm, ha2_nec.symm]),
              card_insert_of_notMem (by simp [ha1_ne6.symm, ha2_ne6.symm]), card_pair ha12]
          have ha1_ge6 : 6 ≤ C.load a1 := by
            have h1 : 1 ≤ (C.A a1).card := card_pos.mpr ⟨v1, mem_filter.mpr ⟨hv1P, ha1_S⟩⟩
            have := C.bSc_ge5 a1; dsimp only [load]; omega
          have ha2_ge6 : 6 ≤ C.load a2 := by
            have h1 : 1 ≤ (C.A a2).card := card_pos.mpr ⟨v2, mem_filter.mpr ⟨hv2P, ha2_S⟩⟩
            have := C.bSc_ge5 a2; dsimp only [load]; omega
          have hc6'_ge6 : 6 ≤ C.load c6' := hc6'_6 ▸ C.load_ge_bSc c6'
          have hsum_3 : C.load c6' + C.load a1 + C.load a2 + 24 = ∑ x : Fin 6, C.load x := by
            have hsp := sum_sdiff (subset_univ ({c, c6', a1, a2} : Finset (Fin 6))) (f := C.load)
            have h2s : ∑ x ∈ univ \ ({c, c6', a1, a2} : Finset (Fin 6)), C.load x = 16 := by
              rw [sum_congr rfl hload8_out, sum_const, smul_eq_mul, hc2]
            rw [sum_insert (by simp [hc6'_nec.symm, ha1_nec.symm, ha2_nec.symm]),
              sum_insert (by simp [ha1_ne6.symm, ha2_ne6.symm]), sum_pair ha12, hld8, h2s] at hsp; omega
          obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < (univ \ ({c, c6', a1, a2} : Finset (Fin 6))).card)
          have hx_nec : x ≠ c := fun e => (mem_sdiff.mp hx).2 (by simp [e])
          have hx_ne6 : x ≠ c6' := fun e => (mem_sdiff.mp hx).2 (by simp [e])
          have hx_ld8 : C.load x = 8 := hload8_out x hx
          have hx_b5 : C.bSc x = 5 := hb5_other x hx_nec hx_ne6
          have hAx3 : (C.A x).card = 3 := by dsimp only [load] at hx_ld8; omega
          have hAx_disj_Out : Disjoint (C.A x) C.Out := disjoint_left.mpr fun u huA huO => by
            rw [hOut_pair] at huO
            rcases mem_insert.mp huO with rfl | hu2
            · have := (mem_filter.mp huA).2; rw [hSch1_pair] at this; rcases mem_insert.mp this with rfl | h'
              exact hx_nec rfl; rw [mem_singleton.mp h'] at hx; exact (mem_sdiff.mp hx).2 (by simp)
            · rw [mem_singleton.mp hu2] at huA; have := (mem_filter.mp huA).2; rw [hSch2_pair] at this
              rcases mem_insert.mp this with rfl | h'
              exact hx_nec rfl; rw [mem_singleton.mp h'] at hx; exact (mem_sdiff.mp hx).2 (by simp)
          have hno_two_6 : ∀ p q : Fin 6, p ≠ q → p ∈ ({c6', a1, a2} : Finset (Fin 6)) → q ∈ ({c6', a1, a2} : Finset (Fin 6)) →
              C.load p = 6 → C.load q = 6 → False := fun p q hpq hpS hqS hp6 hq6 => by
            have hA_sub_Out : ∀ r ∈ ({c6', a1, a2} : Finset (Fin 6)), C.load r = 6 → C.A r ⊆ C.Out := fun r hrS hr6 => by
              rcases mem_insert.mp hrS with h1 | h2
              · rw [h1] at hr6 ⊢
                have h0 : C.A c6' = ∅ := card_eq_zero.mp (by dsimp only [load] at hr6; omega); rw [h0]; exact empty_subset _
              · rcases mem_insert.mp h2 with h2' | h3
                · rw [h2'] at hr6 ⊢
                  have h5r : C.bSc a1 = 5 := hb5_other a1 ha1_nec ha1_ne6
                  have heq : C.A a1 = {v1} := (eq_of_subset_of_card_le
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, ha1_S⟩))
                    (by rw [card_singleton]; dsimp only [load, A] at hr6 ⊢; omega)).symm
                  rw [heq]; exact singleton_subset_iff.mpr h1O
                · rw [mem_singleton.mp h3] at hr6 ⊢
                  have h5r : C.bSc a2 = 5 := hb5_other a2 ha2_nec ha2_ne6
                  have heq : C.A a2 = {v2} := (eq_of_subset_of_card_le
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv2P, ha2_S⟩))
                    (by rw [card_singleton]; dsimp only [load, A] at hr6 ⊢; omega)).symm
                  rw [heq]; exact singleton_subset_iff.mpr h2O
            have hall_pq : ∀ w ∈ C.A x, p ∈ C.forb6 w ∧ q ∈ C.forb6 w := fun w hwA => by
              have hwP := (mem_filter.mp hwA).1; have hwno := disjoint_left.mp hAx_disj_Out hwA
              have hnp : p ∉ C.Sch w := fun h => hwno (hA_sub_Out p hpS hp6 (mem_filter.mpr ⟨hwP, h⟩))
              have hnq : q ∉ C.Sch w := fun h => hwno (hA_sub_Out q hqS hq6 (mem_filter.mpr ⟨hwP, h⟩))
              refine ⟨?_, ?_⟩
              · by_contra hnf; have hle := C.hS0 w hwP x (mem_filter.mp hwA).2 p hnp hnf; dsimp only [load, A] at hx_ld8 hp6; omega
              · by_contra hnf; have hle := C.hS0 w hwP x (mem_filter.mp hwA).2 q hnq hnf; dsimp only [load, A] at hx_ld8 hq6; omega
            have hall_pair : ∀ w ∈ C.A x, (C.colOf w = p ∧ C.colB w = some q) ∨ (C.colOf w = q ∧ C.colB w = some p) := fun w hwA => by
              have hwP := (mem_filter.mp hwA).1; obtain ⟨hpf, hqf⟩ := hall_pq w hwA
              rw [C.hforb_eq w hwP] at hpf hqf
              cases hcb : C.colB w with
              | none => rw [hcb] at hpf hqf; exact absurd ((mem_singleton.mp hpf).trans (mem_singleton.mp hqf).symm) hpq
              | some cb =>
                rw [hcb] at hpf hqf
                have hne_col := (C.hcolB_some w hwP cb hcb).2.1
                rcases mem_insert.mp hpf with h1 | h2
                · left; refine ⟨h1.symm, ?_⟩
                  have : q = cb := (mem_insert.mp hqf).resolve_left (fun h => hpq.symm (h.trans h1.symm)) |> mem_singleton.mp
                  exact this ▸ rfl
                · right; have hcb_p : cb = p := (mem_singleton.mp h2).symm
                  refine ⟨((mem_insert.mp hqf).resolve_right (fun h => hpq.symm (mem_singleton.mp h |>.trans hcb_p))).symm, hcb_p ▸ rfl⟩
            have hpart : (C.A x).card = ((C.A x).filter fun w => C.colOf w = p).card + ((C.A x).filter fun w => C.colOf w = q).card := by
              rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => hpq (h1.symm.trans h2))]
              congr 1; ext w; simp only [mem_union, mem_filter]
              exact ⟨fun hw => (hall_pair w hw).elim (fun h => Or.inl ⟨hw, h.1⟩) (fun h => Or.inr ⟨hw, h.1⟩),
                fun h => h.elim And.left And.left⟩
            by_cases hge2 : 2 ≤ ((C.A x).filter fun w => C.colOf w = p).card
            · obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < ((C.A x).filter fun w => C.colOf w = p).card)
              have h1 := (hall_pair w1 (mem_filter.mp hw1).1).resolve_right (fun h => hpq ((mem_filter.mp hw1).2.symm.trans h.1))
              have h2 := (hall_pair w2 (mem_filter.mp hw2).1).resolve_right (fun h => hpq ((mem_filter.mp hw2).2.symm.trans h.1))
              exact C.hlin_col w1 (mem_filter.mp (mem_filter.mp hw1).1).1 w2 (mem_filter.mp (mem_filter.mp hw2).1).1
                hw12 q h1.2 h2.2 (h1.1.trans h2.1.symm)
            · obtain ⟨w1, hw1, w2, hw2, hw12⟩ := one_lt_card.mp (by omega : 1 < ((C.A x).filter fun w => C.colOf w = q).card)
              have h1 := (hall_pair w1 (mem_filter.mp hw1).1).resolve_left (fun h => hpq (h.1.symm.trans (mem_filter.mp hw1).2))
              have h2 := (hall_pair w2 (mem_filter.mp hw2).1).resolve_left (fun h => hpq (h.1.symm.trans (mem_filter.mp hw2).2))
              exact C.hlin_col w1 (mem_filter.mp (mem_filter.mp hw1).1).1 w2 (mem_filter.mp (mem_filter.mp hw2).1).1
                hw12 p h1.2 h2.2 (h1.1.trans h2.1.symm)
          have hsum_ge20 : 20 ≤ C.load c6' + C.load a1 + C.load a2 := by
            by_contra hlt
            by_cases hc6 : C.load c6' = 6
            · by_cases ha1 : C.load a1 = 6
              · exact hno_two_6 c6' a1 ha1_ne6.symm (by simp) (by simp) hc6 ha1
              · exact hno_two_6 c6' a2 ha2_ne6.symm (by simp) (by simp) hc6 (by omega)
            · exact hno_two_6 a1 a2 ha12 (by simp) (by simp) (by omega) (by omega)
          have hsd0 : C.dT C.s = 0 := by
            by_contra hne
            have hs2 : C.need6 C.s ≤ 2 := by
              rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
              have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
            have hall1 := (C.need6_s_le2_sum_load hs2).1
            have hsd : ∑ v ∈ C.P, C.dT v = 6 := by
              calc ∑ v ∈ C.P, C.dT v = ∑ _v ∈ C.P, 1 := sum_congr rfl hall1
                _ = 6 := by rw [sum_const, smul_eq_mul, hP6, mul_one]
            have hN := C.sum_need_eq; have hL := C.sum_load_eq; omega
          have hs_n3 : C.need6 C.s = 3 := by
            rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl, hsd0]
            have := C.hq_le C.s C.hsP; omega
          have hforb_s_1 : (C.forb6 C.s).card = 1 := by
            rw [C.hforb_eq C.s C.hsP]
            cases hcb : C.colB C.s with
            | none => simp
            | some cb => exfalso; have := (C.hcolB_some C.s C.hsP cb hcb).1; omega
          have hex_cl : ∃ cl ∈ ({c6', a1, a2} : Finset (Fin 6)), C.load cl = 6 ∧ cl ∉ C.Sch C.s := by
            by_cases hc6 : C.load c6' = 6
            · refine ⟨c6', by simp, hc6, fun h => ?_⟩
              have h1 : 1 ≤ (C.A c6').card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, h⟩⟩
              dsimp only [load] at hc6; omega
            · by_cases ha1 : C.load a1 = 6
              · have h5a : C.bSc a1 = 5 := hb5_other a1 ha1_nec ha1_ne6
                have hA : C.A a1 = {v1} := (eq_of_subset_of_card_le
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, ha1_S⟩))
                  (by rw [card_singleton]; dsimp only [load, A] at ha1 ⊢; omega)).symm
                exact ⟨a1, by simp, ha1, fun h => hv1ns (mem_singleton.mp (hA ▸ mem_filter.mpr ⟨C.hsP, h⟩)).symm⟩
              · have ha2 : C.load a2 = 6 := by omega
                have h5a : C.bSc a2 = 5 := hb5_other a2 ha2_nec ha2_ne6
                have hA : C.A a2 = {v2} := (eq_of_subset_of_card_le
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv2P, ha2_S⟩))
                  (by rw [card_singleton]; dsimp only [load, A] at ha2 ⊢; omega)).symm
                exact ⟨a2, by simp, ha2, fun h => hv2ns (mem_singleton.mp (hA ▸ mem_filter.mpr ⟨C.hsP, h⟩)).symm⟩
          obtain ⟨cl, hclS, hcl6, hcl_ns⟩ := hex_cl
          have hcl_nec : cl ≠ c := by
            rcases mem_insert.mp hclS with rfl | h2; exact hc6'_nec
            rcases mem_insert.mp h2 with rfl | h3; exact ha1_nec; rw [mem_singleton.mp h3]; exact ha2_nec
          have hc_ns : c ∉ C.Sch C.s := fun h => C.s_notMem_Out (hOut_pair.symm ▸ hAc_pair ▸ mem_filter.mpr ⟨C.hsP, h⟩)
          have hex_c2 : ∃ c2 ∈ C.Sch C.s, c2 ∈ univ \ ({c, c6', a1, a2} : Finset (Fin 6)) := by
            by_contra hall; push Not at hall
            have hsub : C.Sch C.s ⊆ ({c6', a1, a2} : Finset (Fin 6)).erase cl := fun y hy => by
              have hm : y ∈ ({c, c6', a1, a2} : Finset (Fin 6)) := by
                by_contra hn; exact hall y hy (mem_sdiff.mpr ⟨mem_univ y, hn⟩)
              exact mem_erase.mpr ⟨fun e => hcl_ns (e ▸ hy), (mem_insert.mp hm).resolve_left (fun e => hc_ns (e ▸ hy))⟩
            have hle := card_le_card hsub
            rw [C.hSch_card C.s, hs_n3, card_erase_of_mem hclS,
              card_insert_of_notMem (by simp [ha1_ne6.symm, ha2_ne6.symm]), card_pair ha12] at hle; omega
          obtain ⟨c2, hc2s, hc2_in⟩ := hex_c2
          have hc2_ld8 : C.load c2 = 8 := hload8_out c2 hc2_in
          have hcl_fs : cl ∈ C.forb6 C.s := by
            by_contra hnf; have hle := C.hS0 C.s C.hsP c2 hc2s cl hcl_ns hnf
            dsimp only [load, A] at hc2_ld8 hcl6; omega
          have hc2_nec : c2 ≠ c := fun e => (mem_sdiff.mp hc2_in).2 (by simp [e])
          have hc2_ne6 : c2 ≠ c6' := fun e => (mem_sdiff.mp hc2_in).2 (by simp [e])
          have hc2_nS1 : c2 ∉ C.Sch v1 := by rw [hSch1_pair]; intro h; rcases mem_insert.mp h with rfl | h'; exact hc2_nec rfl; rw [mem_singleton.mp h'] at hc2_in; exact (mem_sdiff.mp hc2_in).2 (by simp)
          have hc2_nS2 : c2 ∉ C.Sch v2 := by rw [hSch2_pair]; intro h; rcases mem_insert.mp h with rfl | h'; exact hc2_nec rfl; rw [mem_singleton.mp h'] at hc2_in; exact (mem_sdiff.mp hc2_in).2 (by simp)
          have hc_fs : c ∈ C.forb6 C.s := by
            by_cases e1 : c2 = C.colOf v1
            · have hm2 : c2 ∈ univ.filter (fun x => C.hit6 v2 x = 1) :=
                (hhit_v v2 hv2A).symm ▸ mem_sdiff.mpr ⟨mem_univ c2, by simp [hc2_nec, e1 ▸ hcol_ne, hc2_ne6]⟩
              have hh2 : C.hit6 v2 c2 = 1 := (mem_filter.mp hm2).2
              exact (C.hS_s v2 hv2P hv2ns c (mem_filter.mp hv2A).2 hv2h0 c2 hc2s hc2_nS2 hh2).resolve_left hc_ns
            · have hm1 : c2 ∈ univ.filter (fun x => C.hit6 v1 x = 1) :=
                (hhit_v v1 hv1A).symm ▸ mem_sdiff.mpr ⟨mem_univ c2, by simp [hc2_nec, e1, hc2_ne6]⟩
              have hh1 : C.hit6 v1 c2 = 1 := (mem_filter.mp hm1).2
              exact (C.hS_s v1 hv1P hv1ns c (mem_filter.mp hv1A).2 hv1h0 c2 hc2s hc2_nS1 hh1).resolve_left hc_ns
          have h2le := card_le_card (insert_subset hc_fs (singleton_subset_iff.mpr hcl_fs))
          rw [card_pair hcl_nec.symm, hforb_s_1] at h2le; omega
      · exact hcase_one_out v1 hv1A v2 hv2A hv12 h1O h2O
    · by_cases h2O : v2 ∈ C.Out
      · exact hcase_one_out v2 hv2A v1 hv1A hv12.symm h2O h1O
      · -- NEITHER v1 nor v2 in Out => ALL 5 colors of univ.erase c6' have load = 8 => ∑ load ≥ 40 + 6 = 46!
        have hload8_all : ∀ x : Fin 6, x ≠ c6' → C.load x = 8 := fun x hne6 => by
          by_cases ec : x = c
          · exact ec ▸ hld8
          · by_cases e1 : x = C.colOf v1
            · exact hnonOut_load8 v2 hv2A h2O x (mem_sdiff.mpr ⟨mem_univ x, by simp [ec, e1 ▸ hcol_ne, hne6]⟩)
            · exact hnonOut_load8 v1 hv1A h1O x (mem_sdiff.mpr ⟨mem_univ x, by simp [ec, e1, hne6]⟩)
        have hsum_46 : 46 ≤ ∑ x : Fin 6, C.load x := by
          rw [← add_sum_erase univ C.load (mem_univ c6')]
          have h5s : ∑ x ∈ univ.erase c6', C.load x = 40 := by
            rw [sum_congr rfl fun x hx => hload8_all x (mem_erase.mp hx).1, sum_const, smul_eq_mul,
              card_erase_of_mem (mem_univ c6'), card_univ, Fintype.card_fin]
          have hc6'_ge6 : 6 ≤ C.load c6' := hc6'_6 ▸ C.load_ge_bSc c6'
          omega
        have hSL := C.sum_load_le
        by_cases h6' : C.P.card = 6
        · have := hSL.2.1 h6'; omega
        · have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6
          have hO1 := C.hOut_P5 (by omega)
          by_cases h5' : C.P.card = 5
          · have := (C.hP5 h5').1; omega
          · omega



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

/-- Case `u = 2` (`|U| = 2`). -/
lemma peel_u2 (U : Finset (Fin 6)) (hU2 : U.card = 2)
    (hfail : ∀ c ∈ U, C.Fails U c) : False := by
  obtain ⟨c0, hc0U, c1, hc1U, hc01⟩ := one_lt_card.mp (by omega : 1 < U.card)
  have hU_pair : U = {c0, c1} := (eq_of_subset_of_card_le
    (insert_subset hc0U (singleton_subset_iff.mpr hc1U)) (by rw [card_pair hc01, hU2])).symm
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have h0_ge7 : 7 ≤ C.load c0 := hU_ge7 c0 hc0U
  have h1_ge7 : 7 ≤ C.load c1 := hU_ge7 c1 hc1U
  have hBad0_U2 : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Bad0 U a →
      (C.bSc a = 6 → ∃ v ∈ C.Out, C.q4 v = 1 ∧ C.Sch v = U ∧ C.hit6 v a = 0 ∧ C.hit6 v b = 1) ∧
      (C.bSc a = 5 → C.Out.card = 2 ∧ ∀ v ∈ C.Out, C.q4 v = 1 ∧ C.Sch v = U ∧ C.hit6 v a = 0 ∧ C.hit6 v b = 1) := by
    intro a b hUab hab hB
    have hget : ∀ v ∈ C.Out, a ∈ C.Sch v → C.hit6 v a = 0 → C.Sch v ⊆ U → C.q4 v = 1 →
        C.q4 v = 1 ∧ C.Sch v = U ∧ C.hit6 v a = 0 ∧ C.hit6 v b = 1 := fun v hvo haS hzh hsub hq1 => by
      have hvP := C.Out_sub_P hvo
      have hSc2 : (C.Sch v).card = 2 := by rw [C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hq1]
      have hSeq : C.Sch v = U := eq_of_subset_of_card_le hsub (by rw [hSc2, hU2])
      have hbS : b ∈ C.Sch v := hSeq.symm ▸ hUab.symm ▸ mem_insert_of_mem (mem_singleton_self b)
      have hb1 : C.hit6 v b = 1 := by
        by_contra hne
        have h0 : C.hit6 v b = 0 := by have := C.hhit_01 v b; omega
        exact hab (C.zero_hit_eq_of_q4 v hvP hq1 haS hzh hbS h0)
      exact ⟨hq1, hSeq, hzh, hb1⟩
    dsimp only [Bad0] at hB
    refine ⟨fun h6 => ?_, fun h5 => ?_⟩
    · rw [if_pos h6] at hB; obtain ⟨v, hvo, haS, hzh, hsub, hq⟩ := hB
      exact ⟨v, hvo, hget v hvo haS hzh hsub (hq hU2)⟩
    · rw [if_neg (by omega)] at hB
      exact ⟨hB.1, fun v hvo => hget v hvo (hB.2 v hvo).1 (hB.2 v hvo).2.1 (hB.2 v hvo).2.2.1 ((hB.2 v hvo).2.2.2 hU2)⟩
  have hload8_pair : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.load a = 8 := by
    intro a b hUab hab
    by_contra hne
    have haU : a ∈ U := hUab ▸ mem_insert_self _ _
    have hbU : b ∈ U := hUab ▸ mem_insert_of_mem (mem_singleton_self _)
    have ha7 : C.load a = 7 := by have := hU_ge7 a haU; have := C.load_le8 a; omega
    have haB : C.Bad0 U a := (C.fails_imp U (by omega) a haU (hfail a haU)).resolve_right (fun hF => by have := hF.1; omega)
    have hbF : C.Full8 U b := by
      rcases C.fails_imp U (by omega) b hbU (hfail b hbU) with hBb | hFb
      · exfalso
        rcases C.hbSc_56 a with ha5 | ha6
        · obtain ⟨hO2, hall⟩ := (hBad0_U2 a b hUab hab haB).2 ha5
          rcases C.hbSc_56 b with hb5 | hb6
          · obtain ⟨_, hallb⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
            obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
            have h1 := (hall v hvo).2.2.2; have h0 := (hallb v hvo).2.2.1; omega
          · obtain ⟨v, hvo, _, _, h0, _⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).1 hb6
            have h1 := (hall v hvo).2.2.2; omega
        · obtain ⟨va, hvaO, _, hvaS, _, hva_hb1⟩ := (hBad0_U2 a b hUab hab haB).1 ha6
          have hAa : C.A a = {va} := (eq_of_subset_of_card_le
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.Out_sub_P hvaO, hvaS.symm ▸ haU⟩))
            (by rw [card_singleton]; dsimp only [load, A] at ha7 ⊢; omega)).symm
          rcases C.hbSc_56 b with hb5 | hb6
          · obtain ⟨_, hallb⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
            have h0 := (hallb va hvaO).2.2.1; omega
          · obtain ⟨vb, hvbO, _, hvbS, hvb0, _⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).1 hb6
            have hvba : vb = va := mem_singleton.mp (hAa ▸ mem_filter.mpr ⟨C.Out_sub_P hvbO, hvbS.symm ▸ haU⟩)
            rw [hvba] at hvb0; omega
      · exact hFb
    have hb8 : C.load b = 8 := hbF.1
    have hkill_w_q1 : ∀ w ∈ C.A b \ C.Out, a ∉ C.Sch w →
        ∀ v0 ∈ C.Out, C.q4 v0 = 1 → C.Sch v0 = U → C.hit6 v0 a = 0 →
        (∃ c_rem : Fin 6, c_rem ≠ a ∧ c_rem ≠ b ∧ C.load c_rem ≤ 6 ∧
          ∀ x : Fin 6, x ≠ a → x ≠ c_rem → C.load x = 8) ∧
        C.q4 w = 1 ∧
        (∀ c_rem : Fin 6, c_rem ≠ a → c_rem ≠ b → C.load c_rem ≤ 6 →
          (∀ x : Fin 6, x ≠ a → x ≠ c_rem → C.load x = 8) → C.dT C.s = 0 → False) := by
      intro w hw hanw v0 hv0O hv0q hv0S hv0h0
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hbF.2.1 (e ▸ hwA)
      obtain ⟨hwh0, hwU, hwd1⟩ := hbF.2.2 w hw
      have hwd : C.dT w = 1 := hwd1 hU2
      have hSch_w : C.Sch w = {b} := by
        have hsub : C.Sch w ⊆ {b} := fun x hx => by
          have := hwU hx; rw [hUab] at this; exact (mem_insert.mp this).resolve_left (fun e => hanw (e ▸ hx))
        exact eq_of_subset_of_card_le hsub (by rw [card_singleton]; exact card_pos.mpr ⟨b, (mem_filter.mp hwA).2⟩)
      have hwq1 : C.q4 w = 1 := by
        have hc1 : C.need6 w = 1 := by rw [← C.hSch_card w, hSch_w, card_singleton]
        rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hc1; omega
      obtain ⟨hdj, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hb8
        (fun x hx => by rw [hSch_w] at hx; rw [mem_singleton.mp hx]; exact ⟨hwh0, hb8⟩)
      set Hw := univ.filter fun x : Fin 6 => C.hit6 w x = 1 with hHw_def
      have ha_nHw : a ∉ Hw ∪ C.Sch w := fun h => by
        have := (mem_filter.mp (hsub8 h)).2; omega
      have hcard_4 : (Hw ∪ C.Sch w).card = 4 := by
        have hle5 : (Hw ∪ C.Sch w).card ≤ 5 := by
          have hsub' : Hw ∪ C.Sch w ⊆ univ.erase a := fun x hx => mem_erase.mpr ⟨fun e => ha_nHw (e ▸ hx), mem_univ x⟩
          exact (card_le_card hsub').trans (by rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin])
        have hle4 : (Hw ∪ C.Sch w).card ≤ 4 := by
          rw [card_union_of_disjoint hdj, hSch_w, card_singleton]
          have hb_in : b ∈ univ \ C.forb6 w := mem_sdiff.mpr ⟨mem_univ b, disjoint_left.mp (C.hSch_disj w) (mem_filter.mp hwA).2⟩
          have hsubf : Hw ⊆ (univ \ C.forb6 w).erase b := fun x hx =>
            mem_erase.mpr ⟨fun e => disjoint_left.mp hdj hx (e ▸ (mem_filter.mp hwA).2),
              mem_sdiff.mpr ⟨mem_univ x, (C.hhit_dT w x (mem_filter.mp hx).2).2⟩⟩
          have hfc := C.forb6_card_of_q4 w hwP hwq1
          have := card_le_card hsubf
          rw [card_erase_of_mem hb_in, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hfc] at this
          omega
        omega
      have hrem1 : ((univ \ (Hw ∪ C.Sch w)).erase a).card = 1 := by
        have ha_in : a ∈ univ \ (Hw ∪ C.Sch w) := mem_sdiff.mpr ⟨mem_univ a, ha_nHw⟩
        rw [card_erase_of_mem ha_in, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hcard_4]
      obtain ⟨cr, hcr_eq⟩ := card_eq_one.mp hrem1
      have hcr_m := mem_erase.mp (hcr_eq ▸ mem_singleton_self cr)
      have hcr_nea : cr ≠ a := hcr_m.1
      have hcr_nS : cr ∉ Hw ∪ C.Sch w := (mem_sdiff.mp hcr_m.2).2
      have hcr_neb : cr ≠ b := fun e => hcr_nS (mem_union_right _ (hSch_w.symm ▸ e ▸ mem_singleton_self b))
      have hother8 : ∀ x : Fin 6, x ≠ a → x ≠ cr → C.load x = 8 := fun x hxa hxcr => by
        have hm : x ∈ Hw ∪ C.Sch w := by
          by_contra hn
          have : x ∈ (univ \ (Hw ∪ C.Sch w)).erase a := mem_erase.mpr ⟨hxa, mem_sdiff.mpr ⟨mem_univ x, hn⟩⟩
          rw [hcr_eq] at this; exact hxcr (mem_singleton.mp this)
        exact (mem_filter.mp (hsub8 hm)).2
      have hsum_cr : C.load cr + 39 = ∑ x : Fin 6, C.load x := by
        have hsp := sum_sdiff (subset_univ ({a, cr} : Finset (Fin 6))) (f := C.load)
        have h4s : ∑ x ∈ univ \ ({a, cr} : Finset (Fin 6)), C.load x = 32 := by
          have h4c : (univ \ ({a, cr} : Finset (Fin 6))).card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hcr_nea.symm]
          rw [sum_congr rfl fun x hx => hother8 x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
            (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))),
            sum_const, smul_eq_mul, h4c]
        rw [sum_pair hcr_nea.symm, ha7, h4s] at hsp; omega
      have hSL45 : ∑ x : Fin 6, C.load x ≤ 45 := by
        have hSL := C.sum_load_le
        by_cases h6 : C.P.card = 6
        · exact hSL.2.1 h6
        · have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6; have hO1 := C.hOut_P5 (by omega)
          have hsq2 : 2 ≤ ∑ u ∈ C.P, C.q4 u := by
            have hne : w ≠ v0 := fun e => hwno (e ▸ hv0O)
            have hsub : ({w, v0} : Finset (Fin 13)) ⊆ C.P := insert_subset hwP (singleton_subset_iff.mpr (C.Out_sub_P hv0O))
            have := sum_le_sum_of_subset (f := C.q4) hsub; rw [sum_pair hne, hwq1, hv0q] at this; exact this
          have hsd2 : 2 ≤ ∑ u ∈ C.P, C.dT u := by
            have hne : w ≠ v0 := fun e => hwno (e ▸ hv0O)
            have hsub : ({w, v0} : Finset (Fin 13)) ⊆ C.P := insert_subset hwP (singleton_subset_iff.mpr (C.Out_sub_P hv0O))
            have := sum_le_sum_of_subset (f := C.dT) hsub; rw [sum_pair hne, hwd, C.hOut_d1 v0 hv0O] at this; exact this
          by_cases h5 : C.P.card = 5
          · have := (C.hP5 h5).1; omega
          · omega
      refine ⟨⟨cr, hcr_nea, hcr_neb, by omega, hother8⟩, hwq1, fun cr' hcr'a hcr'b hcr'6 hoth8 hsd0 => ?_⟩
      obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
      have ha_ns : a ∉ C.Sch C.s := fun h => by have := C.load_eq8_of_bad0_s U a haB h; omega
      have hb_ns : b ∉ C.Sch C.s := fun h => hbF.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      have hSs_sub : C.Sch C.s ⊆ univ \ U := fun x hx => mem_sdiff.mpr ⟨mem_univ x, by
        rw [hUab]; intro hm; rcases mem_insert.mp hm with rfl | h2; exact ha_ns hx; exact hb_ns (mem_singleton.mp h2 ▸ hx)⟩
      have hHw_sub : Hw ⊆ univ \ U := fun x hx => mem_sdiff.mpr ⟨mem_univ x, by
        rw [hUab]; intro hm; rcases mem_insert.mp hm with rfl | h2
        · exact ha_nHw (mem_union_left _ hx)
        · exact disjoint_left.mp hdj hx (hSch_w.symm ▸ h2)⟩
      have hHw3 : Hw.card = 3 := by rw [card_union_of_disjoint hdj, hSch_w, card_singleton] at hcard_4; omega
      have hUc4 : (univ \ U).card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU2]
      have hex_c2 : (C.Sch C.s ∩ Hw).Nonempty := card_pos.mp (by
        have hun := card_union_add_card_inter (C.Sch C.s) Hw
        have hle := card_le_card (union_subset hSs_sub hHw_sub)
        rw [C.hSch_card C.s, hsn3, hHw3] at hun; rw [hUc4] at hle; omega)
      obtain ⟨c2, hc2⟩ := hex_c2
      have hb_fs : b ∈ C.forb6 C.s :=
        (C.hS_s w hwP hwnes b (mem_filter.mp hwA).2 hwh0 c2 (mem_inter.mp hc2).1
          (disjoint_left.mp hdj (mem_inter.mp hc2).2) (mem_filter.mp (mem_inter.mp hc2).2).2).resolve_left hb_ns
      obtain ⟨hv0_h2, _⟩ := C.out_q1_hit_lb hv0O hv0q (hv0S.symm ▸ haU) hv0h0
      have hv0_sub : (univ.filter fun x => C.hit6 v0 x = 1) \ C.Sch v0 ⊆ univ \ U := fun x hx =>
        mem_sdiff.mpr ⟨mem_univ x, hv0S ▸ (mem_sdiff.mp hx).2⟩
      have hex_c3 : (C.Sch C.s ∩ ((univ.filter fun x => C.hit6 v0 x = 1) \ C.Sch v0)).Nonempty := card_pos.mp (by
        have hun := card_union_add_card_inter (C.Sch C.s) ((univ.filter fun x => C.hit6 v0 x = 1) \ C.Sch v0)
        have hle := card_le_card (union_subset hSs_sub hv0_sub)
        rw [C.hSch_card C.s, hsn3] at hun; rw [hUc4] at hle; omega)
      obtain ⟨c3, hc3⟩ := hex_c3
      have ha_fs : a ∈ C.forb6 C.s :=
        (C.hS_s v0 (C.Out_sub_P hv0O) (fun e => C.s_notMem_Out (e ▸ hv0O)) a (hv0S.symm ▸ haU) hv0h0
          c3 (mem_inter.mp hc3).1 (mem_sdiff.mp (mem_inter.mp hc3).2).2
          (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hc3).2).1).2).resolve_left ha_ns
      have h2le := card_le_card (insert_subset ha_fs (singleton_subset_iff.mpr hb_fs))
      rw [card_pair hab, hfs1] at h2le; omega
    rcases C.hbSc_56 a with ha5 | ha6
    · -- bSc a = 5 => Out.card = 2 (P.card = 6), BOTH v1, v2 ∈ Out have q4 = 1, Sch = U, hit a = 0, hit b = 1!
      obtain ⟨hO2, hall⟩ := (hBad0_U2 a b hUab hab haB).2 ha5
      have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
      have hAa_eq : C.A a = C.Out := (eq_of_subset_of_card_le
        (fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hall v hvo).2.1.symm ▸ haU⟩)
        (by have hcard : (C.A a).card = 2 := by dsimp only [load] at ha7; omega
            change (C.A a).card ≤ C.Out.card; omega)).symm
      rcases C.hbSc_56 b with hb5 | hb6
      · -- bSc b = 5 => |A b| = 3, Out ⊆ A b => ∃ w ∈ A b \ Out (with a ∉ Sch w)!
        have hAb3 : (C.A b).card = 3 := by dsimp only [load] at hb8; omega
        obtain ⟨w, hw⟩ := card_pos.mp (by
          have := card_sdiff_add_card_inter (C.A b) C.Out
          have : (C.A b ∩ C.Out).card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
          omega : 0 < (C.A b \ C.Out).card)
        have hanw : a ∉ C.Sch w := fun h => (mem_sdiff.mp hw).2 (hAa_eq ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, h⟩)
        obtain ⟨v0, hv0O⟩ := card_pos.mp (by omega : 0 < C.Out.card)
        obtain ⟨⟨cr, hcra, hcrb, hcr6, hoth8⟩, hwq1, _⟩ :=
          hkill_w_q1 w hw hanw v0 hv0O (hall v0 hv0O).1 (hall v0 hv0O).2.1 (hall v0 hv0O).2.2.1
        have hsq3 : 3 ≤ ∑ u ∈ C.P, C.q4 u := by
          have hwP := (mem_filter.mp (mem_sdiff.mp hw).1).1; have hwno := (mem_sdiff.mp hw).2
          have hsub : insert w C.Out ⊆ C.P := insert_subset hwP C.Out_sub_P
          have hle := sum_le_sum_of_subset (f := C.q4) hsub
          rw [sum_insert hwno, sum_congr rfl fun u hu => (hall u hu).1, sum_const, smul_eq_mul, hO2, mul_one, hwq1] at hle
          exact hle
        have hSL44 : ∑ x : Fin 6, C.load x ≤ 44 := by
          have hN := C.sum_need_eq; have hL := C.sum_load_eq; have := (C.hP6 hP6).1; omega
        have hsum_cr : C.load cr + 39 = ∑ x : Fin 6, C.load x := by
          have hsp := sum_sdiff (subset_univ ({a, cr} : Finset (Fin 6))) (f := C.load)
          have h4c : (univ \ ({a, cr} : Finset (Fin 6))).card = 4 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hcra.symm]
          have h4s : ∑ x ∈ univ \ ({a, cr} : Finset (Fin 6)), C.load x = 32 := by
            rw [sum_congr rfl fun x hx => hoth8 x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
              (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))),
              sum_const, smul_eq_mul, h4c]
          rw [sum_pair hcra.symm, ha7, h4s] at hsp; omega
        have hcr5 : C.load cr = 5 := by have := C.bSc_ge5 cr; have := C.load_ge_bSc cr; omega
        have hcr_b5 : C.bSc cr = 5 := by have := C.bSc_ge5 cr; have := C.load_ge_bSc cr; omega
        have hpos : ∀ u ∈ C.P, 1 ≤ C.need6 u := fun u hu => by
          rw [C.hneed u, if_pos hu]; have hd := C.hd1 u hu; have hq := C.hq_le u hu
          by_cases ho : u ∈ C.Out
          · rw [if_pos ho]; omega
          · rw [if_neg ho]; by_cases e : u = C.s
            · subst e; rw [if_pos rfl]
              by_contra hlt
              have hs0 : C.need6 C.s = 0 := by rw [C.hneed C.s, if_pos hu, if_neg ho, if_pos rfl]; omega
              have hqs1 : C.q4 C.s = 1 := by omega
              have hall_q : ∀ y ∈ C.P, C.q4 y = 1 := fun y hy => by
                have := C.hs_max y hy; have := C.hd1 y hy; have := C.hq_le y hy; omega
              have hsq6 : ∑ y ∈ C.P, C.q4 y = 6 := by rw [sum_congr rfl hall_q, sum_const, smul_eq_mul, hP6, mul_one]
              have hsd6 : ∑ y ∈ C.P, C.dT y = 6 := by
                rw [sum_congr rfl (C.need6_s_le2_sum_load (by omega)).1, sum_const, smul_eq_mul, hP6, mul_one]
              have hN := C.sum_need_eq; have hL := C.sum_load_eq; omega
            · rw [if_neg e]; omega
        obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 cr hcr_b5 hcr5 hpos
        by_cases e : c' = a
        · rw [e] at hc'6; omega
        · have := hoth8 c' e hc'ne; omega
      · -- bSc b = 6, bSc a = 5, Out = {v1, v2}: both v1, v2 have q4 = 1, Sch = {a, b}, hit b = 1 =>
        obtain ⟨v1, hv1O, v2, hv2O, hv12⟩ := one_lt_card.mp (by omega : 1 < C.Out.card)
        have hOut_pair : C.Out = {v1, v2} := (eq_of_subset_of_card_le
          (insert_subset hv1O (singleton_subset_iff.mpr hv2O)) (by rw [card_pair hv12, hO2])).symm
        have hv1P := C.Out_sub_P hv1O; have hv2P := C.Out_sub_P hv2O
        obtain ⟨hv1q, hv1S, hv1h0, hv1h1⟩ := hall v1 hv1O
        obtain ⟨hv2q, hv2S, hv2h0, hv2h1⟩ := hall v2 hv2O
        have hget_cb : ∀ v ∈ C.Out, ∃ cb : Fin 6, C.colB v = some cb ∧ C.bSc cb = 6 ∧ cb ≠ a ∧ cb ≠ b ∧ cb ≠ C.colOf v ∧ C.forb6 v = {C.colOf v, cb} := fun v hvo => by
          have hvP := C.Out_sub_P hvo; obtain ⟨hvq, hvS, _, _⟩ := hall v hvo
          cases hcb : C.colB v with
          | none => exfalso; have := (C.hcolB_none.2 v hvP (C.hOut_d1 v hvo) hcb).2; omega
          | some cb =>
            obtain ⟨_, hne_col, hqiff⟩ := C.hcolB_some v hvP cb hcb
            have hf := C.hforb_eq v hvP; rw [hcb] at hf
            have hnea : cb ≠ a := fun e => disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ haU) (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
            have hneb : cb ≠ b := fun e => disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ hbU) (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
            exact ⟨cb, rfl, hqiff.mp hvq, hnea, hneb, hne_col, hf⟩
        obtain ⟨c6', hcb1, hc6'_6, hc6'_nea, hc6'_neb, hne_c1, hf1⟩ := hget_cb v1 hv1O
        obtain ⟨cb2, hcb2, hcb2_6, hcb2_nea, hcb2_neb, hne_c2, hf2⟩ := hget_cb v2 hv2O
        have hcb2_eq : cb2 = c6' := by
          by_contra hne
          have := C.bSc_eq5_of_ne_two_b6 hc6'_neb.symm hb6 hc6'_6 hcb2_neb hne; omega
        rw [hcb2_eq] at hcb2 hne_c2 hf2
        have hcol12 : C.colOf v1 ≠ C.colOf v2 := C.hlin_col v1 hv1P v2 hv2P hv12 c6' hcb1 hcb2
        have hother8 : ∀ x : Fin 6, x ≠ a → x ≠ b → x ≠ c6' → C.load x = 8 := fun x hxa hxb hx6 => by
          have hx_nS1 : x ∉ C.Sch v1 := by rw [hv1S, hUab]; simp [hxa, hxb]
          have hx_nS2 : x ∉ C.Sch v2 := by rw [hv2S, hUab]; simp [hxa, hxb]
          by_cases e1 : x = C.colOf v1
          · have hnf2 : x ∉ C.forb6 v2 := by rw [hf2]; simp [e1 ▸ hcol12, hx6]
            have hh2 : C.hit6 v2 x = 1 := by
              by_contra hn; have h0 : C.hit6 v2 x = 0 := by have := C.hhit_01 v2 x; omega
              have hsub : ({a, x} : Finset (Fin 6)) ⊆ (univ \ C.forb6 v2).filter fun y => C.hit6 v2 y = 0 :=
                insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ a, disjoint_left.mp (C.hSch_disj v2) (hv2S.symm ▸ haU)⟩, hv2h0⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hnf2⟩, h0⟩))
              have := (card_le_card hsub).trans (C.unique_zero_hit_of_q4 v2 hv2P hv2q); rw [card_pair hxa.symm] at this; omega
            have hle := C.hS6 v2 hv2O v1 hv1O hv12.symm b (hv2S.symm ▸ hbU) (hv1S.symm ▸ hbU) x hx_nS2 hx_nS1 hnf2 (by omega)
            have h8 := C.load_le8 x; dsimp only [load, A] at hb8 h8 ⊢; omega
          · have hnf1 : x ∉ C.forb6 v1 := by rw [hf1]; simp [e1, hx6]
            have hh1 : C.hit6 v1 x = 1 := by
              by_contra hn; have h0 : C.hit6 v1 x = 0 := by have := C.hhit_01 v1 x; omega
              have hsub : ({a, x} : Finset (Fin 6)) ⊆ (univ \ C.forb6 v1).filter fun y => C.hit6 v1 y = 0 :=
                insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ a, disjoint_left.mp (C.hSch_disj v1) (hv1S.symm ▸ haU)⟩, hv1h0⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hnf1⟩, h0⟩))
              have := (card_le_card hsub).trans (C.unique_zero_hit_of_q4 v1 hv1P hv1q); rw [card_pair hxa.symm] at this; omega
            have hle := C.hS6 v1 hv1O v2 hv2O hv12 b (hv1S.symm ▸ hbU) (hv2S.symm ▸ hbU) x hx_nS1 hx_nS2 hnf1 (by omega)
            have h8 := C.load_le8 x; dsimp only [load, A] at hb8 h8 ⊢; omega
        have hsum_6 : C.load c6' + 39 = ∑ x : Fin 6, C.load x := by
          have hsp := sum_sdiff (subset_univ ({a, b, c6'} : Finset (Fin 6))) (f := C.load)
          have h3c : (univ \ ({a, b, c6'} : Finset (Fin 6))).card = 3 := by
            rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
              card_insert_of_notMem (by simp [hab, hc6'_nea.symm]), card_pair hc6'_neb.symm]
          have h3s : ∑ x ∈ univ \ ({a, b, c6'} : Finset (Fin 6)), C.load x = 24 := by
            rw [sum_congr rfl fun x hx => hother8 x (fun e => (mem_sdiff.mp hx).2 (by simp [e]))
              (fun e => (mem_sdiff.mp hx).2 (by simp [e])) (fun e => (mem_sdiff.mp hx).2 (by simp [e])),
              sum_const, smul_eq_mul, h3c]
          rw [sum_insert (by simp [hab, hc6'_nea.symm]), sum_pair hc6'_neb.symm, ha7, hb8, h3s] at hsp; omega
        have hSL45 := C.sum_load_le.2.1 hP6
        have hc6'_ge6 : 6 ≤ C.load c6' := hc6'_6 ▸ C.load_ge_bSc c6'
        have hc6'_eq6 : C.load c6' = 6 := by omega
        have hAc6'_0 : C.A c6' = ∅ := card_eq_zero.mp (by dsimp only [load] at hc6'_eq6; omega)
        have hsd0 : C.dT C.s = 0 := by
          by_contra hne
          have hs2 : C.need6 C.s ≤ 2 := by
            rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
            have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
          have := (C.need6_s_le2_sum_load hs2).2.1; omega
        obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
        have ha_ns : a ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAa_eq ▸ mem_filter.mpr ⟨C.hsP, h⟩)
        have hb_ns : b ∉ C.Sch C.s := fun h => hbF.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
        have hc6'_ns : c6' ∉ C.Sch C.s := fun h => by
          have : C.s ∈ C.A c6' := mem_filter.mpr ⟨C.hsP, h⟩; rw [hAc6'_0] at this; exact notMem_empty _ this
        have hSs_sub : C.Sch C.s ⊆ univ \ {a, b, c6'} := fun x hx => mem_sdiff.mpr ⟨mem_univ x, by
          intro hm; rcases mem_insert.mp hm with rfl | h2; exact ha_ns hx
          rcases mem_insert.mp h2 with rfl | h3; exact hb_ns hx; exact hc6'_ns (mem_singleton.mp h3 ▸ hx)⟩
        obtain ⟨c2, hc2s⟩ := card_pos.mp (by rw [C.hSch_card C.s, hsn3]; omega : 0 < (C.Sch C.s).card)
        have hc2_8 : C.load c2 = 8 := hother8 c2 (fun e => ha_ns (e ▸ hc2s)) (fun e => hb_ns (e ▸ hc2s)) (fun e => hc6'_ns (e ▸ hc2s))
        have hc6'_fs : c6' ∈ C.forb6 C.s := by
          by_contra hnf; have hle := C.hS0 C.s C.hsP c2 hc2s c6' hc6'_ns hnf; dsimp only [load, A] at hc2_8 hc6'_eq6; omega
        obtain ⟨hv1_h2, _⟩ := C.out_q1_hit_lb hv1O hv1q (hv1S.symm ▸ haU) hv1h0
        have h3c : (univ \ ({a, b, c6'} : Finset (Fin 6))).card = 3 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
            card_insert_of_notMem (by simp [hab, hc6'_nea.symm]), card_pair hc6'_neb.symm]
        have hSs_eq : C.Sch C.s = univ \ {a, b, c6'} := eq_of_subset_of_card_le hSs_sub (by rw [C.hSch_card C.s, hsn3, h3c])
        obtain ⟨c3, hc3⟩ := card_pos.mp (by omega : 0 < ((univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1).card)
        have hc3_s : c3 ∈ C.Sch C.s := by
          rw [hSs_eq]; refine mem_sdiff.mpr ⟨mem_univ c3, fun hm => ?_⟩
          rcases mem_insert.mp hm with rfl | h2
          · exact (mem_sdiff.mp hc3).2 (hv1S.symm ▸ haU)
          · rcases mem_insert.mp h2 with rfl | h3
            · exact (mem_sdiff.mp hc3).2 (hv1S.symm ▸ hbU)
            · exact (C.hhit_dT v1 c3 (mem_filter.mp (mem_sdiff.mp hc3).1).2).2 (hf1 ▸ mem_singleton.mp h3 ▸ mem_insert_of_mem (mem_singleton_self _))
        have ha_fs : a ∈ C.forb6 C.s :=
          (C.hS_s v1 hv1P (fun e => C.s_notMem_Out (e ▸ hv1O)) a (hv1S.symm ▸ haU) hv1h0 c3 hc3_s
            (mem_sdiff.mp hc3).2 (mem_filter.mp (mem_sdiff.mp hc3).1).2).resolve_left ha_ns
        have h2le := card_le_card (insert_subset ha_fs (singleton_subset_iff.mpr hc6'_fs))
        rw [card_pair hc6'_nea.symm, hfs1] at h2le; omega
    · -- bSc a = 6 => A a = {v0} (v0 ∈ Out, q4 v0 = 1, Sch v0 = U, hit6 v0 a = 0, hit6 v0 b = 1)!
      obtain ⟨v0, hv0O, hv0q, hv0S, hv0h0, hv0h1⟩ := (hBad0_U2 a b hUab hab haB).1 ha6
      have hv0P := C.Out_sub_P hv0O
      have hAa_eq : C.A a = {v0} := (eq_of_subset_of_card_le
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv0P, hv0S.symm ▸ haU⟩))
        (by rw [card_singleton]; dsimp only [load, A] at ha7 ⊢; omega)).symm
      have hb5 : C.bSc b = 5 := by
        rcases C.hbSc_56 b with h5 | h6; exact h5
        exact absurd (C.no_both_b6_in_Sch hv0P hv0q hab ha6 h6 (hv0S.symm ▸ haU) (hv0S.symm ▸ hbU)) id
      have hAb3 : (C.A b).card = 3 := by dsimp only [load] at hb8; omega
      obtain ⟨w, hw⟩ := card_pos.mp (by
        have := card_sdiff_add_card_inter (C.A b) C.Out
        have : (C.A b ∩ C.Out).card ≤ 2 := (card_le_card inter_subset_right).trans C.hOut_le2
        omega : 0 < (C.A b \ C.Out).card)
      have hanw : a ∉ C.Sch w := fun h => by
        have hwv0 : w = v0 := mem_singleton.mp (hAa_eq ▸ mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, h⟩)
        exact (mem_sdiff.mp hw).2 (hwv0 ▸ hv0O)
      obtain ⟨⟨cr, hcra, hcrb, hcr6, hoth8⟩, hwq1, hkill_s0⟩ :=
        hkill_w_q1 w hw hanw v0 hv0O hv0q hv0S hv0h0
      have hsum_cr : C.load cr + 39 = ∑ x : Fin 6, C.load x := by
        have hsp := sum_sdiff (subset_univ ({a, cr} : Finset (Fin 6))) (f := C.load)
        have h4c : (univ \ ({a, cr} : Finset (Fin 6))).card = 4 := by
          rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hcra.symm]
        have h4s : ∑ x ∈ univ \ ({a, cr} : Finset (Fin 6)), C.load x = 32 := by
          rw [sum_congr rfl fun x hx => hoth8 x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
            (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))),
            sum_const, smul_eq_mul, h4c]
        rw [sum_pair hcra.symm, ha7, h4s] at hsp; omega
      by_cases hsd0 : C.dT C.s = 0
      · exact hkill_s0 cr hcra hcrb hcr6 hoth8 hsd0
      · -- dT s = 1 => ∑ dT = P.card, ∑ q4 ≥ 2 (v0, w) => ∑ load ≤ 43 (if P=6) or ≤ 41 (if P≤5)!
        have hs2 : C.need6 C.s ≤ 2 := by
          rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
          have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
        have hall1 := (C.need6_s_le2_sum_load hs2).1
        have hsd : ∑ u ∈ C.P, C.dT u = C.P.card := by rw [sum_congr rfl hall1, sum_const, smul_eq_mul, mul_one]
        have hsq2 : 2 ≤ ∑ u ∈ C.P, C.q4 u := by
          have hwP := (mem_filter.mp (mem_sdiff.mp hw).1).1; have hne : w ≠ v0 := fun e => (mem_sdiff.mp hw).2 (e ▸ hv0O)
          have := sum_le_sum_of_subset (f := C.q4) (insert_subset hwP (singleton_subset_iff.mpr hv0P))
          rw [sum_pair hne, hwq1, hv0q] at this; exact this
        have hN := C.sum_need_eq; have hL := C.sum_load_eq; have hP := C.hP_le6
        by_cases hP6 : C.P.card = 6
        · have hO2 := C.Out_eq2_of_P6 hP6
          have hSL43 : ∑ x : Fin 6, C.load x ≤ 43 := by omega
          have := C.bSc_ge5 cr; have := C.load_ge_bSc cr; omega
        · have hO1 := C.hOut_P5 (by omega)
          have hSL41 : ∑ x : Fin 6, C.load x ≤ 41 := by omega
          have := C.bSc_ge5 cr; have := C.load_ge_bSc cr; omega
  have hc0_8 : C.load c0 = 8 := hload8_pair c0 c1 hU_pair hc01
  have hc1_8 : C.load c1 = 8 := hload8_pair c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hc0_S8 : c0 ∈ S8 := mem_filter.mpr ⟨mem_univ _, hc0_8⟩
  have hc1_S8 : c1 ∈ S8 := mem_filter.mpr ⟨mem_univ _, hc1_8⟩
  have hS8_ge4 : 4 ≤ S8.card := by
    by_cases hB0_ne : C.Bad0 U c0 ∨ C.Bad0 U c1
    · -- Whichever of c0, c1 is Bad0 has a witness v ∈ Out (q4 = 1, Sch v = U, hit = 0) => 2 colors of hit v \ U in S8!
      have hex_v : ∃ c ∈ U, ∃ v ∈ C.Out, C.q4 v = 1 ∧ C.Sch v = U ∧ C.hit6 v c = 0 := by
        rcases hB0_ne with hB0 | hB1
        · rcases C.hbSc_56 c0 with h5 | h6
          · obtain ⟨hO2, hall⟩ := (hBad0_U2 c0 c1 hU_pair hc01 hB0).2 h5
            obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
            exact ⟨c0, hc0U, v, hvo, (hall v hvo).1, (hall v hvo).2.1, (hall v hvo).2.2.1⟩
          · obtain ⟨v, hvo, hq, hS, h0, _⟩ := (hBad0_U2 c0 c1 hU_pair hc01 hB0).1 h6
            exact ⟨c0, hc0U, v, hvo, hq, hS, h0⟩
        · rcases C.hbSc_56 c1 with h5 | h6
          · obtain ⟨hO2, hall⟩ := (hBad0_U2 c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hB1).2 h5
            obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
            exact ⟨c1, hc1U, v, hvo, (hall v hvo).1, (hall v hvo).2.1, (hall v hvo).2.2.1⟩
          · obtain ⟨v, hvo, hq, hS, h0, _⟩ := (hBad0_U2 c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hB1).1 h6
            exact ⟨c1, hc1U, v, hvo, hq, hS, h0⟩
      obtain ⟨c, hcU, v, hvo, hvq, hvS, hvh0⟩ := hex_v
      have hc8 : C.load c = 8 := by rw [hU_pair] at hcU; rcases mem_insert.mp hcU with rfl | h'; exact hc0_8; rw [mem_singleton.mp h']; exact hc1_8
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq (hvS.symm ▸ hcU) hvh0
      have hsub1 : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v ⊆ S8 := fun x hx =>
        mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; omega⟩
      have hsub2 : U ⊆ S8 := fun x hx => by rw [hU_pair] at hx; rcases mem_insert.mp hx with rfl | h'; exact hc0_S8; rw [mem_singleton.mp h']; exact hc1_S8
      have hdj : Disjoint ((univ.filter fun x => C.hit6 v x = 1) \ C.Sch v) U :=
        disjoint_left.mpr fun x h1 h2 => (mem_sdiff.mp h1).2 (hvS.symm ▸ h2)
      have := card_le_card (union_subset hsub1 hsub2)
      rw [card_union_of_disjoint hdj, hU2] at this; omega
    · -- NEITHER c0 nor c1 is Bad0 => BOTH are Full8!
      push Not at hB0_ne
      have hF0 : C.Full8 U c0 := (C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U)).resolve_left hB0_ne.1
      have hF1 : C.Full8 U c1 := (C.fails_imp U (by omega) c1 hc1U (hfail c1 hc1U)).resolve_left hB0_ne.2
      have hex_w : ∃ c ∈ U, ∃ w ∈ C.A c \ C.Out, C.Full8 U c := by
        by_cases h0ne : (C.A c0 \ C.Out).Nonempty
        · obtain ⟨w, hw⟩ := h0ne; exact ⟨c0, hc0U, w, hw, hF0⟩
        · by_cases h1ne : (C.A c1 \ C.Out).Nonempty
          · obtain ⟨w, hw⟩ := h1ne; exact ⟨c1, hc1U, w, hw, hF1⟩
          · exfalso
            have h0sub : C.A c0 ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h0ne)
            have h1sub : C.A c1 ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne)
            have h0le := (card_le_card h0sub).trans C.hOut_le2
            have h1le := (card_le_card h1sub).trans C.hOut_le2
            have hb06 : C.bSc c0 = 6 := by have := C.bSc_le6 c0; dsimp only [load] at hc0_8; omega
            have hb16 : C.bSc c1 = 6 := by have := C.bSc_le6 c1; dsimp only [load] at hc1_8; omega
            have hO2 : C.Out.card = 2 := by
              have hc : (C.A c0).card = 2 := by dsimp only [load] at hc0_8; omega
              have := card_le_card h0sub; have := C.hOut_le2; omega
            have h0eq : C.A c0 = C.Out := eq_of_subset_of_card_le h0sub (by dsimp only [load] at hc0_8; omega)
            have h1eq : C.A c1 = C.Out := eq_of_subset_of_card_le h1sub (by dsimp only [load] at hc1_8; omega)
            have hex_q : ∃ v ∈ C.Out, C.q4 v = 1 := by
              by_contra hall; push Not at hall
              have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
                mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
              have := card_le_card hsub; have := C.hOut_q0; omega
            obtain ⟨v, hvo, hvq⟩ := hex_q
            have hv0 : v ∈ C.A c0 := h0eq.symm ▸ hvo
            have hv1 : v ∈ C.A c1 := h1eq.symm ▸ hvo
            exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hb06 hb16 (mem_filter.mp hv0).2 (mem_filter.mp hv1).2
      obtain ⟨c, hcU, w, hw, hFc⟩ := hex_w
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      obtain ⟨_, hwU, hwd1⟩ := hFc.2.2 w hw
      have hall_w : ∀ x ∈ C.Sch w, C.hit6 w x = 0 ∧ C.load x = 8 := fun x hx => by
        have hxU := hwU hx; rw [hU_pair] at hxU
        rcases mem_insert.mp hxU with rfl | h2
        · exact ⟨(hF0.2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1, hc0_8⟩
        · rw [mem_singleton.mp h2] at hx ⊢
          exact ⟨(hF1.2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1, hc1_8⟩
      obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes (hwd1 hU2) (mem_filter.mp hwA).2 hFc.1 hall_w
      exact hc4.trans (card_le_card hsub8)
  have hex_pq : ∃ p q : Fin 6, p ≠ q ∧ p ∉ U ∧ q ∉ U ∧ ∀ x : Fin 6, x ≠ p → x ≠ q → C.load x = 8 := by
    have hS8_Uc : 2 ≤ (S8 \ U).card := by
      have hsd := card_sdiff_add_card_inter S8 U
      have hi : (S8 ∩ U).card = 2 := by
        have : S8 ∩ U = U := inter_eq_right.mpr (fun x hx => by rw [hU_pair] at hx; rcases mem_insert.mp hx with rfl | h'; exact hc0_S8; rw [mem_singleton.mp h']; exact hc1_S8)
        rw [this, hU2]
      omega
    obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (S8 \ U).card)
    have h1nU := (mem_sdiff.mp hh1).2; have h2nU := (mem_sdiff.mp hh2).2
    have hcard_rem : (univ \ ({c0, c1, h1, h2} : Finset (Fin 6))).card = 2 := by
      have hc0h1 : c0 ≠ h1 := fun e => h1nU (e ▸ hc0U)
      have hc0h2 : c0 ≠ h2 := fun e => h2nU (e ▸ hc0U)
      have hc1h1 : c1 ≠ h1 := fun e => h1nU (e ▸ hc1U)
      have hc1h2 : c1 ≠ h2 := fun e => h2nU (e ▸ hc1U)
      rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
        card_insert_of_notMem (by simp [hc01, hc0h1, hc0h2]),
        card_insert_of_notMem (by simp [hc1h1, hc1h2]), card_pair hh12]
    obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp (by omega : 1 < (univ \ ({c0, c1, h1, h2} : Finset (Fin 6))).card)
    have hrem_eq : univ \ ({c0, c1, h1, h2} : Finset (Fin 6)) = {p, q} := (eq_of_subset_of_card_le
      (insert_subset hp (singleton_subset_iff.mpr hq)) (by rw [card_pair hpq, hcard_rem])).symm
    refine ⟨p, q, hpq, fun h => (mem_sdiff.mp hp).2 (by rw [hU_pair] at h; rcases mem_insert.mp h with rfl | h'; simp; rw [mem_singleton.mp h']; simp),
      fun h => (mem_sdiff.mp hq).2 (by rw [hU_pair] at h; rcases mem_insert.mp h with rfl | h'; simp; rw [mem_singleton.mp h']; simp),
      fun x hxp hxq => ?_⟩
    have hx_in : x ∈ ({c0, c1, h1, h2} : Finset (Fin 6)) := by
      by_contra hn
      have hm : x ∈ ({p, q} : Finset (Fin 6)) := hrem_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
      rcases mem_insert.mp hm with rfl | h'; exact hxp rfl; exact hxq (mem_singleton.mp h')
    rcases mem_insert.mp hx_in with rfl | h'
    · exact hc0_8
    · rcases mem_insert.mp h' with rfl | h''
      · exact hc1_8
      · rcases mem_insert.mp h'' with rfl | h'''
        · exact (mem_filter.mp (mem_sdiff.mp hh1).1).2
        · rw [mem_singleton.mp h''']; exact (mem_filter.mp (mem_sdiff.mp hh2).1).2
  obtain ⟨p, q, hpq, hpnU, hqnU, hoth8⟩ := hex_pq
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
  have hs_n_pos : 1 ≤ C.need6 C.s := by
    by_contra hlt
    have hs0 : C.need6 C.s = 0 := by omega
    have hqs1 : C.q4 C.s = 1 := by
      rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl] at hs0
      have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
    have hall_q : ∀ y ∈ C.P, C.q4 y = 1 := fun y hy => by
      have := C.hs_max y hy; have := C.hd1 y hy; have := C.hq_le y hy
      have := (C.need6_s_le2_sum_load (by omega)).1 C.s C.hsP; omega
    have hsq : ∑ y ∈ C.P, C.q4 y = C.P.card := by rw [sum_congr rfl hall_q, sum_const, smul_eq_mul, mul_one]
    have hsd : ∑ y ∈ C.P, C.dT y = C.P.card := by
      rw [sum_congr rfl (C.need6_s_le2_sum_load (by omega)).1, sum_const, smul_eq_mul, mul_one]
    have hN := C.sum_need_eq; have hL := C.sum_load_eq; have := C.hP_le6; have := C.hOut_le2; omega
  have hall_n_pos : ∀ v ∈ C.P, 1 ≤ C.need6 v := fun v hv => by
    rw [C.hneed v, if_pos hv]; have hd := C.hd1 v hv; have hq := C.hq_le v hv
    by_cases ho : v ∈ C.Out
    · rw [if_pos ho]; omega
    · rw [if_neg ho]; by_cases e : v = C.s
      · subst e; rw [if_pos rfl]; rw [C.hneed C.s, if_pos hv, if_neg ho, if_pos rfl] at hs_n_pos; exact hs_n_pos
      · rw [if_neg e]; omega
  have hno_both_le6 : C.P.card ≥ 5 → C.load p ≤ 6 → C.load q ≤ 6 → False := fun hP5 hp6 hq6 => by
    have hAp_le1 : (C.A p).card ≤ 1 := by have := C.bSc_ge5 p; dsimp only [load] at hp6; omega
    have hAq_le1 : (C.A q).card ≤ 1 := by have := C.bSc_ge5 q; dsimp only [load] at hq6; omega
    have hsd := card_sdiff_add_card_inter C.P (C.A p ∪ C.A q)
    have hi : (C.P ∩ (C.A p ∪ C.A q)).card ≤ 2 := (card_le_card inter_subset_right).trans ((card_union_le _ _).trans (by omega))
    have hle2 := C.no_two_le6_outside_S8 hpq hp6 hq6 hoth8 (fun v hv => hall_n_pos v (mem_sdiff.mp hv).1)
    omega
  have hP_ge5 : 5 ≤ C.P.card := by
    by_contra hlt
    have hP4 : C.P.card ≤ 4 := by omega
    have hO1 : C.Out.card ≤ 1 := C.hOut_P5 (by omega)
    have hex_b5 : ∃ x : Fin 6, x ≠ p ∧ x ≠ q ∧ C.bSc x = 5 := by
      by_contra hall; push Not at hall
      have hsub : univ \ ({p, q} : Finset (Fin 6)) ⊆ univ.filter fun c => C.bSc c = 6 := fun x hx =>
        mem_filter.mpr ⟨mem_univ x, by
          rcases C.hbSc_56 x with h5 | h6
          · exact absurd h5 (hall x (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_self _ _))
              (fun e => (mem_sdiff.mp hx).2 (e ▸ mem_insert_of_mem (mem_singleton_self _))))
          · exact h6⟩
      have h4c : (univ \ ({p, q} : Finset (Fin 6))).card = 4 := by
        rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hpq]
      have := card_le_card hsub; rw [h4c, C.hB6_card] at this; omega
    obtain ⟨x5, hx5p, hx5q, hx5_5⟩ := hex_b5
    have hAx3 : (C.A x5).card = 3 := by have := hoth8 x5 hx5p hx5q; dsimp only [load] at this; omega
    have hsd_ge2 : 2 ≤ ∑ v ∈ C.P, C.dT v := by
      have hex_F : ∃ c ∈ U, C.Full8 U c := by
        by_contra hall; push Not at hall
        have hB0 : C.Bad0 U c0 := (C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U)).resolve_right (hall c0 hc0U)
        have hB1 : C.Bad0 U c1 := (C.fails_imp U (by omega) c1 hc1U (hfail c1 hc1U)).resolve_right (hall c1 hc1U)
        have hb06 : C.bSc c0 = 6 := by rcases C.hbSc_56 c0 with h5 | h6; exfalso; have := (hBad0_U2 c0 c1 hU_pair hc01 hB0).2 h5; omega; exact h6
        have hb16 : C.bSc c1 = 6 := by rcases C.hbSc_56 c1 with h5 | h6; exfalso; have := (hBad0_U2 c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hB1).2 h5; omega; exact h6
        obtain ⟨v, hvo, hvq, hvS, _⟩ := (hBad0_U2 c0 c1 hU_pair hc01 hB0).1 hb06
        exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hb06 hb16 (hvS.symm ▸ hc0U) (hvS.symm ▸ hc1U)
      obtain ⟨c, hcU, hFc⟩ := hex_F
      have hAc2 : 2 ≤ (C.A c).card := by have h1 := hFc.1; have h2 := C.bSc_le6 c; dsimp only [load] at h1; omega
      have hall1 : ∀ v ∈ C.A c, C.dT v = 1 := fun v hv => by
        by_cases ho : v ∈ C.Out
        · exact C.hOut_d1 v ho
        · exact (hFc.2.2 v (mem_sdiff.mpr ⟨hv, ho⟩)).2.2 hU2
      calc 2 ≤ (C.A c).card := hAc2
        _ = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, mul_one]
        _ = ∑ v ∈ C.A c, C.dT v := sum_congr rfl fun v hv => (hall1 v hv).symm
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have hN := C.sum_need_eq; have hL := C.sum_load_eq
    have hSL44 : ∑ x : Fin 6, C.load x ≤ 44 := by omega
    have hP_eq4 : C.P.card = 4 := by omega
    by_cases hsd3 : 3 ≤ ∑ v ∈ C.P, C.dT v
    · have hp5' : C.load p = 5 := by omega
      have hq5' : C.load q = 5 := by omega
      have hAp0 : C.A p = ∅ := card_eq_zero.mp (by have := C.bSc_ge5 p; dsimp only [load] at hp5'; omega)
      have hAq0 : C.A q = ∅ := card_eq_zero.mp (by have := C.bSc_ge5 q; dsimp only [load] at hq5'; omega)
      have hle2 := C.no_two_le6_outside_S8 hpq (by omega) (by omega) hoth8 (fun v hv => hall_n_pos v (mem_sdiff.mp hv).1)
      rw [hAp0, hAq0, union_empty, sdiff_empty, hP_eq4] at hle2; omega
    · -- ∑ dT = 2 on P (size 4), so TWO vertices have dT = 0 (need6 = 3 and 4) and TWO have dT = 1!
      have hsd2 : ∑ v ∈ C.P, C.dT v = 2 := by omega
      have hU_b6 : C.bSc c0 = 6 ∧ C.bSc c1 = 6 := by
        have h1 : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.bSc a = 6 := fun a b hUab hab => by
          rcases C.hbSc_56 a with h5 | h6
          · exfalso
            rcases C.fails_imp U (by omega) a (hUab ▸ mem_insert_self _ _) (hfail a (hUab ▸ mem_insert_self _ _)) with hB | hF
            · have := (hBad0_U2 a b hUab hab hB).2 h5; omega
            · have hAa3 : (C.A a).card = 3 := by have := hF.1; dsimp only [load] at this; omega
              have hall1 : ∀ v ∈ C.A a, C.dT v = 1 := fun v hv =>
                if ho : v ∈ C.Out then C.hOut_d1 v ho else (hF.2.2 v (mem_sdiff.mpr ⟨hv, ho⟩)).2.2 hU2
              have h3 : 3 ≤ ∑ v ∈ C.P, C.dT v := by
                calc 3 = ∑ _v ∈ C.A a, 1 := by rw [sum_const, smul_eq_mul, hAa3, mul_one]
                  _ = ∑ v ∈ C.A a, C.dT v := sum_congr rfl fun v hv => (hall1 v hv).symm
                  _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
              omega
          · exact h6
        exact ⟨h1 c0 c1 hU_pair hc01, h1 c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm⟩
      have hx5_nU : x5 ∉ U := fun h => by
        rw [hU_pair] at h; rcases mem_insert.mp h with rfl | h'; omega; rw [mem_singleton.mp h'] at hx5_5; omega
      have hex_F : ∃ c ∈ U, C.Full8 U c := by
        by_contra hall; push Not at hall
        have hB0 : C.Bad0 U c0 := (C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U)).resolve_right (hall c0 hc0U)
        obtain ⟨v, hvo, hvq, hvS, _⟩ := (hBad0_U2 c0 c1 hU_pair hc01 hB0).1 hU_b6.1
        exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hU_b6.1 hU_b6.2 (hvS.symm ▸ hc0U) (hvS.symm ▸ hc1U)
      obtain ⟨c, hcU, hFc⟩ := hex_F
      have hAc2 : (C.A c).card = 2 := by
        have hb6 : C.bSc c = 6 := by rw [hU_pair] at hcU; rcases mem_insert.mp hcU with rfl | h'; exact hU_b6.1; rw [mem_singleton.mp h']; exact hU_b6.2
        have := hFc.1; dsimp only [load] at this; omega
      have hF0 : C.Full8 U c0 := by
        rcases C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U) with hB | hF
        · exfalso; obtain ⟨v, hvo, hvq, hvS, _⟩ := (hBad0_U2 c0 c1 hU_pair hc01 hB).1 hU_b6.1
          exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hU_b6.1 hU_b6.2 (hvS.symm ▸ hc0U) (hvS.symm ▸ hc1U)
        · exact hF
      have hF1 : C.Full8 U c1 := by
        rcases C.fails_imp U (by omega) c1 hc1U (hfail c1 hc1U) with hB | hF
        · exfalso; obtain ⟨v, hvo, hvq, hvS, _⟩ := (hBad0_U2 c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hB).1 hU_b6.2
          exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hU_b6.1 hU_b6.2 (hvS.symm ▸ hc0U) (hvS.symm ▸ hc1U)
        · exact hF
      have hsd0 : C.dT C.s = 0 := by
        by_contra hne
        have hs2 : C.need6 C.s ≤ 2 := by rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]; have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
        have h4 : ∑ v ∈ C.P, C.dT v = 4 := by rw [sum_congr rfl (C.need6_s_le2_sum_load hs2).1, sum_const, smul_eq_mul, hP_eq4, mul_one]
        omega
      obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
      have hc0_ns : c0 ∉ C.Sch C.s := fun h => hF0.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      have hc1_ns : c1 ∉ C.Sch C.s := fun h => hF1.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      have hAc0_2 : (C.A c0).card = 2 := by dsimp only [load] at hc0_8; omega
      obtain ⟨w, hw⟩ := card_pos.mp (by
        have := card_sdiff_add_card_inter (C.A c0) C.Out
        have : (C.A c0 ∩ C.Out).card ≤ 1 := (card_le_card inter_subset_right).trans hO1
        omega : 0 < (C.A c0 \ C.Out).card)
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hF0.2.1 (e ▸ hwA)
      obtain ⟨hwh0, hwU, hwd1⟩ := hF0.2.2 w hw
      have hwd : C.dT w = 1 := hwd1 hU2
      have hHw_sdiff : 2 ≤ ((univ.filter fun x => C.hit6 w x = 1) \ C.Sch w).card := by
        have hall_h0 : ∀ x ∈ C.Sch w, C.hit6 w x = 0 := fun x hx => by
          have := hwU hx; rw [hU_pair] at this
          rcases mem_insert.mp this with rfl | h2
          · exact hwh0
          · rw [mem_singleton.mp h2] at hx ⊢
            exact (hF1.2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hx⟩, hwno⟩)).1
        have hdj : Disjoint (univ.filter fun x => C.hit6 w x = 1) (C.Sch w) :=
          disjoint_left.mpr fun x h1 h2 => by have := hall_h0 x h2; have := (mem_filter.mp h1).2; omega
        rw [sdiff_eq_left.mpr hdj]
        have := C.hhit_lb w hwP; rw [hwd] at this; omega
      have hHw_sub : (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w ⊆ univ \ U := by
        intro x hx; refine mem_sdiff.mpr ⟨mem_univ x, fun hxU => ?_⟩
        exfalso
        rw [hU_pair] at hxU; rcases mem_insert.mp hxU with rfl | h2
        · exact (mem_sdiff.mp hx).2 (mem_filter.mp hwA).2
        · rw [mem_singleton.mp h2] at hx
          have hc1_nS : c1 ∉ C.Sch w := (mem_sdiff.mp hx).2
          have hwq1 : C.q4 w = 1 := by
            have hsub : C.Sch w ⊆ {c0} := fun y hy => by
              have hm := hU_pair ▸ hwU hy
              rcases mem_insert.mp hm with rfl | h'
              · exact mem_singleton_self _
              · exact absurd (mem_singleton.mp h' ▸ hy) hc1_nS
            have hc1' : C.need6 w ≤ 1 := by rw [← C.hSch_card w]; exact (card_le_card hsub).trans (by simp)
            rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hc1'
            have := C.hq_le w hwP; omega
          have hsq1 : 1 ≤ ∑ u ∈ C.P, C.q4 u := hwq1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hwP
          have hSL43 : ∑ y : Fin 6, C.load y ≤ 43 := by omega
          have hpq11 : C.load p + C.load q ≤ 11 := by omega
          have hAp_Aq : (C.A p).card + (C.A q).card ≤ 1 := by
            have := C.bSc_ge5 p; have := C.bSc_ge5 q; dsimp only [load] at hpq11; omega
          have hsd := card_sdiff_add_card_inter C.P (C.A p ∪ C.A q)
          have hi : (C.P ∩ (C.A p ∪ C.A q)).card ≤ 1 := (card_le_card inter_subset_right).trans ((card_union_le _ _).trans hAp_Aq)
          have hle2 := C.no_two_le6_outside_S8 hpq (by omega) (by omega) hoth8 (fun u hu => hall_n_pos u (mem_sdiff.mp hu).1)
          omega
      have hSs_sub : C.Sch C.s ⊆ univ \ U := fun x hx => mem_sdiff.mpr ⟨mem_univ x, by
        rw [hU_pair]; intro hm; rcases mem_insert.mp hm with rfl | h2; exact hc0_ns hx; exact hc1_ns (mem_singleton.mp h2 ▸ hx)⟩
      have hUc4 : (univ \ U).card = 4 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU2]
      obtain ⟨c2, hc2⟩ := card_pos.mp (by
        have hun := card_union_add_card_inter (C.Sch C.s) ((univ.filter fun x => C.hit6 w x = 1) \ C.Sch w)
        have hle := card_le_card (union_subset hSs_sub hHw_sub)
        rw [C.hSch_card C.s, hsn3] at hun; rw [hUc4] at hle; omega :
        0 < (C.Sch C.s ∩ ((univ.filter fun x => C.hit6 w x = 1) \ C.Sch w)).card)
      have hc0_fs : c0 ∈ C.forb6 C.s :=
        (C.hS_s w hwP hwnes c0 (mem_filter.mp hwA).2 hwh0 c2 (mem_inter.mp hc2).1
          (mem_sdiff.mp (mem_inter.mp hc2).2).2 (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hc2).2).1).2).resolve_left hc0_ns
      have hc1_w : c1 ∈ C.Sch w := by
        by_contra hc1_nS
        have hsub : C.Sch w ⊆ {c0} := fun y hy => by
          have hm := hU_pair ▸ hwU hy
          rcases mem_insert.mp hm with rfl | h'
          · exact mem_singleton_self _
          · exact absurd (mem_singleton.mp h' ▸ hy) hc1_nS
        have hc1' : C.need6 w ≤ 1 := by rw [← C.hSch_card w]; exact (card_le_card hsub).trans (by simp)
        rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hc1'
        have hwq1 : C.q4 w = 1 := by have := C.hq_le w hwP; omega
        have hsq1 : 1 ≤ ∑ u ∈ C.P, C.q4 u := hwq1 ▸ single_le_sum (fun _ _ => Nat.zero_le _) hwP
        have hSL43 : ∑ y : Fin 6, C.load y ≤ 43 := by omega
        have hpq11 : C.load p + C.load q ≤ 11 := by omega
        have hAp_Aq : (C.A p).card + (C.A q).card ≤ 1 := by
          have := C.bSc_ge5 p; have := C.bSc_ge5 q; dsimp only [load] at hpq11; omega
        have hsd := card_sdiff_add_card_inter C.P (C.A p ∪ C.A q)
        have hi : (C.P ∩ (C.A p ∪ C.A q)).card ≤ 1 := (card_le_card inter_subset_right).trans ((card_union_le _ _).trans hAp_Aq)
        have hle2 := C.no_two_le6_outside_S8 hpq (by omega) (by omega) hoth8 (fun u hu => hall_n_pos u (mem_sdiff.mp hu).1)
        omega
      have hc1_h0 : C.hit6 w c1 = 0 := (hF1.2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hc1_w⟩, hwno⟩)).1
      have hc1_fs : c1 ∈ C.forb6 C.s :=
        (C.hS_s w hwP hwnes c1 hc1_w hc1_h0 c2 (mem_inter.mp hc2).1
          (mem_sdiff.mp (mem_inter.mp hc2).2).2 (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hc2).2).1).2).resolve_left hc1_ns
      have h2le := card_le_card (insert_subset hc0_fs (singleton_subset_iff.mpr hc1_fs))
      rw [card_pair hc01, hfs1] at h2le; omega
  have hsd0 : C.dT C.s = 0 := by
    by_contra hne
    have hs2 : C.need6 C.s ≤ 2 := by
      rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]
      have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
    obtain ⟨_, hSL44, hSL42⟩ := C.need6_s_le2_sum_load hs2
    by_cases hP5 : C.P.card = 5
    · have := hSL42 (by omega); exact hno_both_le6 hP_ge5 (by omega) (by omega)
    · have hP6 : C.P.card = 6 := by have := C.hP_le6; omega
      by_cases hp7 : 7 ≤ C.load p
      · have hq5' : C.load q = 5 := by omega
        have hqb5 : C.bSc q = 5 := by have := C.bSc_ge5 q; have := C.load_ge_bSc q; omega
        obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 q hqb5 hq5' hall_n_pos
        by_cases e : c' = p
        · rw [e] at hc'6; omega
        · have := hoth8 c' e hc'ne; omega
      · by_cases hq7 : 7 ≤ C.load q
        · have hp5' : C.load p = 5 := by omega
          have hpb5 : C.bSc p = 5 := by have := C.bSc_ge5 p; have := C.load_ge_bSc p; omega
          obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 p hpb5 hp5' hall_n_pos
          by_cases e : c' = q
          · rw [e] at hc'6; omega
          · have := hoth8 c' hc'ne e; omega
        · exact hno_both_le6 hP_ge5 (by omega) (by omega)
  obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
  have hSL45 : ∑ x : Fin 6, C.load x ≤ 45 := by
    have hSL := C.sum_load_le
    by_cases h6 : C.P.card = 6
    · exact hSL.2.1 h6
    · have hP5 : C.P.card = 5 := by have := C.hP_le6; omega
      have hO1 := C.hOut_P5 (by omega); have hN := C.sum_need_eq; have hL := C.sum_load_eq; have := (C.hP5 hP5).2
      omega
  have hex_clo : ∃ c_lo c_7 : Fin 6, {p, q} = ({c_lo, c_7} : Finset (Fin 6)) ∧ c_lo ≠ c_7 ∧ C.load c_lo ≤ 6 ∧ C.load c_7 = 7 := by
    by_cases hp6 : C.load p ≤ 6
    · have hq7 : 7 ≤ C.load q := by by_contra hlt; exact hno_both_le6 hP_ge5 hp6 (by omega)
      refine ⟨p, q, rfl, hpq, hp6, ?_⟩
      by_contra hne
      have hq8 : C.load q = 8 := by have := C.load_le8 q; omega
      have hp5' : C.load p = 5 := by omega
      have hpb5 : C.bSc p = 5 := by have := C.bSc_ge5 p; have := C.load_ge_bSc p; omega
      by_cases hP6 : C.P.card = 6
      · obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 p hpb5 hp5' hall_n_pos
        by_cases e : c' = q
        · rw [e] at hc'6; omega
        · have := hoth8 c' hc'ne e; omega
      · -- P.card = 5, 5 colors have load 8, 1 has load 5 => ∑ load = 45, impossible for P.card = 5!
        have hP5 : C.P.card = 5 := by have := C.hP_le6; omega
        have hAp0 : C.A p = ∅ := card_eq_zero.mp (by dsimp only [load] at hp5'; omega)
        have hall_pf : ∀ v ∈ C.P, p ∈ C.forb6 v := fun v hvP => by
          obtain ⟨c8, hc8⟩ := card_pos.mp (by rw [C.hSch_card v]; exact hall_n_pos v hvP : 0 < (C.Sch v).card)
          have hnp : p ∉ C.Sch v := fun h => by have : v ∈ C.A p := mem_filter.mpr ⟨hvP, h⟩; rw [hAp0] at this; exact notMem_empty _ this
          have h8 : C.load c8 = 8 := if e : c8 = q then e ▸ hq8 else hoth8 c8 (fun e' => hnp (e' ▸ hc8)) e
          by_contra hnf; have hle := C.hS0 v hvP c8 hc8 p hnp hnf; dsimp only [load, A] at h8 hp5'; omega
        have hO1 := C.hOut_P5 (by omega); have hN := C.sum_need_eq; have hL := C.sum_load_eq; obtain ⟨hd3, hdq7⟩ := C.hP5 hP5
        have hsd3 : ∑ v ∈ C.P, C.dT v = 3 := by omega
        have hsq1 : ∑ v ∈ C.P, C.q4 v = 1 := by omega
        have hd0_2 : (C.P.filter fun v => C.dT v = 0).card = 2 := by
          have hpart : (C.P.filter fun v => C.dT v = 0).card + (C.P.filter fun v => C.dT v = 1).card = 5 := by
            rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
            rw [show (C.P.filter fun v => C.dT v = 0) ∪ (C.P.filter fun v => C.dT v = 1) = C.P by
              ext v; simp only [mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun hv => by have := C.hd1 v hv; by_cases h : C.dT v = 0; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, by omega⟩⟩, hP5]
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
            rw [hcb] at hf; have hcb6 : C.bSc cb = 6 := (C.hcolB_some vq hvqP cb hcb).2.2.mp hvq1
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
    · have hq6 : C.load q ≤ 6 := by omega
      refine ⟨q, p, pair_comm p q, hpq.symm, hq6, ?_⟩
      by_contra hne
      have hp8 : C.load p = 8 := by have := C.load_le8 p; omega
      have hq5' : C.load q = 5 := by omega
      have hqb5 : C.bSc q = 5 := by have := C.bSc_ge5 q; have := C.load_ge_bSc q; omega
      by_cases hP6 : C.P.card = 6
      · obtain ⟨c', hc'ne, hc'6⟩ := C.exists_other_le6_of_load5_P6 hP6 q hqb5 hq5' hall_n_pos
        by_cases e : c' = p
        · rw [e] at hc'6; omega
        · have := hoth8 c' e hc'ne; omega
      · have hP5 : C.P.card = 5 := by have := C.hP_le6; omega
        have hAq0 : C.A q = ∅ := card_eq_zero.mp (by dsimp only [load] at hq5'; omega)
        have hall_qf : ∀ v ∈ C.P, q ∈ C.forb6 v := fun v hvP => by
          obtain ⟨c8, hc8⟩ := card_pos.mp (by rw [C.hSch_card v]; exact hall_n_pos v hvP : 0 < (C.Sch v).card)
          have hnq : q ∉ C.Sch v := fun h => by have : v ∈ C.A q := mem_filter.mpr ⟨hvP, h⟩; rw [hAq0] at this; exact notMem_empty _ this
          have h8 : C.load c8 = 8 := if e : c8 = p then e ▸ hp8 else hoth8 c8 e (fun e' => hnq (e' ▸ hc8))
          by_contra hnf; have hle := C.hS0 v hvP c8 hc8 q hnq hnf; dsimp only [load, A] at h8 hq5'; omega
        have hO1 := C.hOut_P5 (by omega); have hN := C.sum_need_eq; have hL := C.sum_load_eq; obtain ⟨hd3, hdq7⟩ := C.hP5 hP5
        have hsd3 : ∑ v ∈ C.P, C.dT v = 3 := by omega
        have hsq1 : ∑ v ∈ C.P, C.q4 v = 1 := by omega
        have hd0_2 : (C.P.filter fun v => C.dT v = 0).card = 2 := by
          have hpart : (C.P.filter fun v => C.dT v = 0).card + (C.P.filter fun v => C.dT v = 1).card = 5 := by
            rw [← card_union_of_disjoint (disjoint_filter.mpr fun _ _ h1 h2 => by omega)]
            rw [show (C.P.filter fun v => C.dT v = 0) ∪ (C.P.filter fun v => C.dT v = 1) = C.P by
              ext v; simp only [mem_union, mem_filter]
              exact ⟨fun h => h.elim And.left And.left, fun hv => by have := C.hd1 v hv; by_cases h : C.dT v = 0; exact Or.inl ⟨hv, h⟩; exact Or.inr ⟨hv, by omega⟩⟩, hP5]
          have hsum1 : (C.P.filter fun v => C.dT v = 1).card = 3 := by
            rw [← hsd3, card_filter]; exact sum_congr rfl fun v hv => by have := C.hd1 v hv; split_ifs <;> omega
          omega
        obtain ⟨vq, hvqP, hvq1⟩ : ∃ vq ∈ C.P, C.q4 vq = 1 := by
          by_contra hall; push Not at hall
          have h0 : ∑ v ∈ C.P, C.q4 v = 0 := sum_eq_zero fun v hv => by have := (C.hq_le v hv).trans (C.hd1 v hv); have := hall v hv; omega
          omega
        have hvq_col : C.colOf vq = q := by
          have hf := hall_qf vq hvqP; rw [C.hforb_eq vq hvqP] at hf
          cases hcb : C.colB vq with
          | none => rw [hcb] at hf; exact (mem_singleton.mp hf).symm
          | some cb =>
            rw [hcb] at hf; have hcb6 : C.bSc cb = 6 := (C.hcolB_some vq hvqP cb hcb).2.2.mp hvq1
            exact ((mem_insert.mp hf).resolve_right (fun h => by rw [← mem_singleton.mp h] at hcb6; omega)).symm
        have hsub3 : insert vq (C.P.filter fun v => C.dT v = 0) ⊆ C.P.filter fun v => C.colOf v = q :=
          insert_subset (mem_filter.mpr ⟨hvqP, hvq_col⟩) (fun v hv => by
            have hvP := (mem_filter.mp hv).1; have hv0 := (mem_filter.mp hv).2
            have hf := hall_qf v hvP; rw [C.hforb_eq v hvP] at hf
            cases hcb : C.colB v with
            | none => rw [hcb] at hf; exact mem_filter.mpr ⟨hvP, (mem_singleton.mp hf).symm⟩
            | some cb => exfalso; have := (C.hcolB_some v hvP cb hcb).1; omega)
        have hnm : vq ∉ C.P.filter fun v => C.dT v = 0 := fun h => by have := (mem_filter.mp h).2; have := C.hq_le vq hvqP; omega
        have := (card_le_card hsub3).trans (C.hstar_le2 q); rw [card_insert_of_notMem hnm, hd0_2] at this; omega
  obtain ⟨c_lo, c_7, hpq_eq, hlo7, hlo6, hc7_7⟩ := hex_clo
  have hlo_nU : c_lo ∉ U := by
    have hm : c_lo ∈ ({p, q} : Finset (Fin 6)) := hpq_eq.symm ▸ mem_insert_self _ _
    rcases mem_insert.mp hm with rfl | h'; exact hpnU; exact (mem_singleton.mp h') ▸ hqnU
  have hc7_nU : c_7 ∉ U := by
    have hm : c_7 ∈ ({p, q} : Finset (Fin 6)) := hpq_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    rcases mem_insert.mp hm with rfl | h'; exact hpnU; exact (mem_singleton.mp h') ▸ hqnU
  have hS8_eq : S8 = univ \ {c_lo, c_7} := by
    ext x; simp only [hS8_def, mem_filter, mem_univ, true_and, mem_sdiff, mem_insert, mem_singleton]
    constructor
    · intro h8; rintro (rfl | rfl) <;> omega
    · intro hn; refine hoth8 x ?_ ?_
      · intro e; apply hn; have hm : p ∈ ({c_lo, c_7} : Finset (Fin 6)) := hpq_eq ▸ mem_insert_self _ _
        rw [e]; simpa using hm
      · intro e; apply hn; have hm : q ∈ ({c_lo, c_7} : Finset (Fin 6)) := hpq_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        rw [e]; simpa using hm
  have hU_sub_S8 : U ⊆ S8 := fun x hx => by
    rw [hU_pair] at hx; rcases mem_insert.mp hx with rfl | h'; exact hc0_S8; rw [mem_singleton.mp h']; exact hc1_S8
  have hS8_4 : S8.card = 4 := by
    rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
  have hS8U_2 : (S8 \ U).card = 2 := by rw [card_sdiff_of_subset hU_sub_S8, hS8_4, hU2]
  have hno_both_Bad0 : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Bad0 U a → ¬ C.Bad0 U b := fun a b hUab hab hBa hBb => by
    rcases C.hbSc_56 a with ha5 | ha6
    · obtain ⟨hO2, halla⟩ := (hBad0_U2 a b hUab hab hBa).2 ha5
      rcases C.hbSc_56 b with hb5 | hb6
      · obtain ⟨_, hallb⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
        obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
        have h1 := (halla v hvo).2.2.2; have h0 := (hallb v hvo).2.2.1; omega
      · obtain ⟨v, hvo, _, _, h0, _⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).1 hb6
        have h1 := (halla v hvo).2.2.2; omega
    · rcases C.hbSc_56 b with hb5 | hb6
      · obtain ⟨_, hallb⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
        obtain ⟨v, hvo, _, _, h0, _⟩ := (hBad0_U2 a b hUab hab hBa).1 ha6
        have h1 := (hallb v hvo).2.2.2; omega
      · obtain ⟨v, hvo, hvq, hvS, _, _⟩ := (hBad0_U2 a b hUab hab hBa).1 ha6
        exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hab ha6 hb6
          (hvS.symm ▸ hUab ▸ mem_insert_self _ _) (hvS.symm ▸ hUab ▸ mem_insert_of_mem (mem_singleton_self _))
  have hBad0_forb_s : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Bad0 U a → a ∉ C.Sch C.s →
      (C.Sch C.s ∩ (S8 \ U)).Nonempty → a ∈ C.forb6 C.s := fun a b hUab hab hBa ha_ns hne_int => by
    have haU : a ∈ U := hUab ▸ mem_insert_self _ _
    have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
    have hex_v : ∃ v ∈ C.Out, C.q4 v = 1 ∧ C.Sch v = U ∧ C.hit6 v a = 0 := by
      rcases C.hbSc_56 a with h5 | h6
      · obtain ⟨hO2, hall⟩ := (hBad0_U2 a b hUab hab hBa).2 h5
        obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
        exact ⟨v, hvo, (hall v hvo).1, (hall v hvo).2.1, (hall v hvo).2.2.1⟩
      · obtain ⟨v, hvo, hq, hS, h0, _⟩ := (hBad0_U2 a b hUab hab hBa).1 h6
        exact ⟨v, hvo, hq, hS, h0⟩
    obtain ⟨v, hvo, hvq, hvS, hvh0⟩ := hex_v
    obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq (hvS.symm ▸ haU) hvh0
    have hsub : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v ⊆ S8 \ U := fun x hx =>
      mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; omega⟩, hvS ▸ (mem_sdiff.mp hx).2⟩
    have heq : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v = S8 \ U := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨c2, hc2⟩ := hne_int
    have hc2_h : c2 ∈ (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v := heq.symm ▸ (mem_inter.mp hc2).2
    exact (C.hS_s v (C.Out_sub_P hvo) (fun e => C.s_notMem_Out (e ▸ hvo)) a (hvS.symm ▸ haU) hvh0
      c2 (mem_inter.mp hc2).1 (mem_sdiff.mp hc2_h).2 (mem_filter.mp (mem_sdiff.mp hc2_h).1).2).resolve_left ha_ns
  have hFull8_w_forb_s : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Full8 U a →
      ∀ w ∈ C.A a \ C.Out, (b ∉ C.Sch w ∨ C.hit6 w b = 0) →
      (C.Sch C.s ∩ (S8 \ U)).Nonempty → a ∈ C.forb6 C.s := fun a b hUab hab hFa w hw hb_ok hne_int => by
    have haU : a ∈ U := hUab ▸ mem_insert_self _ _
    have ha8 : C.load a = 8 := hFa.1
    have ha_ns : a ∉ C.Sch C.s := fun h => hFa.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFa.2.1 (e ▸ hwA)
    obtain ⟨hwh0, hwU, hwd1⟩ := hFa.2.2 w hw
    have hwd := hwd1 hU2
    have hsub : (univ.filter fun x => C.hit6 w x = 1) \ U ⊆ S8 \ U := fun x hx => by
      have hnc : x ∉ C.Sch w := fun h => (mem_sdiff.mp hx).2 (hwU h)
      have hle := C.hS1 w hwP hwnes a (mem_filter.mp hwA).2 hwh0 x hnc (mem_filter.mp (mem_sdiff.mp hx).1).2
      have h8 := C.load_le8 x
      have hx8 : C.load x = 8 := by dsimp only [load, A] at ha8 h8 ⊢; omega
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, hx8⟩, (mem_sdiff.mp hx).2⟩
    have hge2 : 2 ≤ ((univ.filter fun x => C.hit6 w x = 1) \ U).card := by
      have hhlb := C.hhit_lb w hwP; rw [hwd] at hhlb
      have hsd := card_sdiff_add_card_inter (univ.filter fun x => C.hit6 w x = 1) U
      have hi : ((univ.filter fun x => C.hit6 w x = 1) ∩ U).card ≤ C.q4 w := by
        rcases hb_ok with hb_nS | hb_h0
        · have hq1 : C.q4 w = 1 := by
            have hsub1 : C.Sch w ⊆ {a} := fun y hy => by
              have hm := hUab ▸ hwU hy
              rcases mem_insert.mp hm with rfl | h'
              · exact mem_singleton_self _
              · exact absurd (mem_singleton.mp h' ▸ hy) hb_nS
            have hc1' : C.need6 w ≤ 1 := by rw [← C.hSch_card w]; exact (card_le_card hsub1).trans (by simp)
            rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hc1'
            have := C.hq_le w hwP; omega
          have hsub1 : (univ.filter fun x => C.hit6 w x = 1) ∩ U ⊆ {b} := fun x hx => by
            have := (mem_inter.mp hx).2; rw [hUab] at this
            exact (mem_insert.mp this).resolve_left (fun e => by have := (mem_filter.mp (mem_inter.mp hx).1).2; rw [e, hwh0] at this; omega)
          exact (card_le_card hsub1).trans (by simp [hq1])
        · have he : (univ.filter fun x => C.hit6 w x = 1) ∩ U = ∅ :=
            eq_empty_iff_forall_notMem.mpr fun x hx => by
              have h1 := (mem_filter.mp (mem_inter.mp hx).1).2
              have hxU := (mem_inter.mp hx).2; rw [hUab] at hxU
              rcases mem_insert.mp hxU with rfl | h2; omega; rw [mem_singleton.mp h2] at h1; omega
          rw [he, card_empty]; exact Nat.zero_le _
      omega
    have heq : (univ.filter fun x => C.hit6 w x = 1) \ U = S8 \ U := eq_of_subset_of_card_le hsub (by omega)
    obtain ⟨c2, hc2⟩ := hne_int
    have hc2_h : c2 ∈ (univ.filter fun x => C.hit6 w x = 1) \ U := heq.symm ▸ (mem_inter.mp hc2).2
    exact (C.hS_s w hwP hwnes a (mem_filter.mp hwA).2 hwh0 c2 (mem_inter.mp hc2).1
      (fun h => (mem_sdiff.mp hc2_h).2 (hwU h)) (mem_filter.mp (mem_sdiff.mp hc2_h).1).2).resolve_left ha_ns
  have hno_AaOut_Bad0b : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.A a ⊆ C.Out → C.Bad0 U b → False := fun a b hUab hab hAa_sub hBb => by
    have haU : a ∈ U := hUab ▸ mem_insert_self _ _; have hbU : b ∈ U := hUab ▸ mem_insert_of_mem (mem_singleton_self _)
    have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
    have hle := (card_le_card hAa_sub).trans C.hOut_le2
    have ha6 : C.bSc a = 6 := by have := C.bSc_le6 a; dsimp only [load] at ha8; omega
    have hO2 : C.Out.card = 2 := by
      have hc : (C.A a).card = 2 := by dsimp only [load] at ha8; omega
      have := card_le_card hAa_sub; have := C.hOut_le2; omega
    have hAa_Out : C.A a = C.Out := eq_of_subset_of_card_le hAa_sub (by dsimp only [load] at ha8; omega)
    have hb5 : C.bSc b = 5 := by
      rcases C.hbSc_56 b with h5 | h6; exact h5
      obtain ⟨v, hvo, hvq, hvS, _, _⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).1 h6
      exact absurd (C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hab ha6 h6 (hvS.symm ▸ haU) (hvS.symm ▸ hbU)) id
    obtain ⟨_, hall⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
    obtain ⟨v1, hv1O, v2, hv2O, hv12⟩ := one_lt_card.mp (by omega : 1 < C.Out.card)
    have hv1P := C.Out_sub_P hv1O; have hv2P := C.Out_sub_P hv2O
    obtain ⟨hv1q, hv1S, hv1h0, hv1h1⟩ := hall v1 hv1O
    obtain ⟨hv2q, hv2S, hv2h0, hv2h1⟩ := hall v2 hv2O
    have hget_cb : ∀ v ∈ C.Out, ∃ cb : Fin 6, C.colB v = some cb ∧ C.bSc cb = 6 ∧ cb ≠ a ∧ cb ≠ b ∧ C.forb6 v = {C.colOf v, cb} := fun v hvo => by
      have hvP := C.Out_sub_P hvo; obtain ⟨hvq, hvS, _, _⟩ := hall v hvo
      cases hcb : C.colB v with
      | none => exfalso; have := (C.hcolB_none.2 v hvP (C.hOut_d1 v hvo) hcb).2; omega
      | some cb =>
        have hf := C.hforb_eq v hvP; rw [hcb] at hf
        exact ⟨cb, rfl, (C.hcolB_some v hvP cb hcb).2.2.mp hvq,
          fun e => disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ haU) (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _)),
          fun e => disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ hbU) (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _)), hf⟩
    obtain ⟨c6', hcb1, hc6'_6, hc6'_nea, hc6'_neb, hf1⟩ := hget_cb v1 hv1O
    obtain ⟨cb2, hcb2, hcb2_6, hcb2_nea, _, hf2⟩ := hget_cb v2 hv2O
    have hcb2_eq : cb2 = c6' := by
      by_contra hne; have := C.bSc_eq5_of_ne_two_b6 hc6'_nea.symm ha6 hc6'_6 hcb2_nea hne; omega
    rw [hcb2_eq] at hcb2 hf2
    have hcol12 : C.colOf v1 ≠ C.colOf v2 := C.hlin_col v1 hv1P v2 hv2P hv12 c6' hcb1 hcb2
    have h5sub : univ.erase c6' ⊆ S8 := fun x hx => by
      have hx6 := (mem_erase.mp hx).1
      by_cases hxa : x = a
      · exact hxa ▸ hU_sub_S8 haU
      · by_cases hxb : x = b
        · exact hxb ▸ hU_sub_S8 hbU
        · have hx_nS1 : x ∉ C.Sch v1 := by rw [hv1S, hUab]; simp [hxa, hxb]
          have hx_nS2 : x ∉ C.Sch v2 := by rw [hv2S, hUab]; simp [hxa, hxb]
          have hload8 : C.load x = 8 := by
            by_cases e1 : x = C.colOf v1
            · have hnf2 : x ∉ C.forb6 v2 := by rw [hf2]; simp [e1 ▸ hcol12, hx6]
              have hh2 : C.hit6 v2 x = 1 := by
                by_contra hn; have h0 : C.hit6 v2 x = 0 := by have := C.hhit_01 v2 x; omega
                have hsub : ({b, x} : Finset (Fin 6)) ⊆ (univ \ C.forb6 v2).filter fun y => C.hit6 v2 y = 0 :=
                  insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ b, disjoint_left.mp (C.hSch_disj v2) (hv2S.symm ▸ hbU)⟩, hv2h0⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hnf2⟩, h0⟩))
                have := (card_le_card hsub).trans (C.unique_zero_hit_of_q4 v2 hv2P hv2q); rw [card_pair (Ne.symm hxb)] at this; omega
              have hle := C.hS6 v2 hv2O v1 hv1O hv12.symm a (hv2S.symm ▸ haU) (hv1S.symm ▸ haU) x hx_nS2 hx_nS1 hnf2 (by omega)
              have h8 := C.load_le8 x; dsimp only [load, A] at ha8 h8 ⊢; omega
            · have hnf1 : x ∉ C.forb6 v1 := by rw [hf1]; simp [e1, hx6]
              have hh1 : C.hit6 v1 x = 1 := by
                by_contra hn; have h0 : C.hit6 v1 x = 0 := by have := C.hhit_01 v1 x; omega
                have hsub : ({b, x} : Finset (Fin 6)) ⊆ (univ \ C.forb6 v1).filter fun y => C.hit6 v1 y = 0 :=
                  insert_subset (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ b, disjoint_left.mp (C.hSch_disj v1) (hv1S.symm ▸ hbU)⟩, hv1h0⟩)
                    (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hnf1⟩, h0⟩))
                have := (card_le_card hsub).trans (C.unique_zero_hit_of_q4 v1 hv1P hv1q); rw [card_pair (Ne.symm hxb)] at this; omega
              have hle := C.hS6 v1 hv1O v2 hv2O hv12 a (hv1S.symm ▸ haU) (hv2S.symm ▸ haU) x hx_nS1 hx_nS2 hnf1 (by omega)
              have h8 := C.load_le8 x; dsimp only [load, A] at ha8 h8 ⊢; omega
          exact mem_filter.mpr ⟨mem_univ x, hload8⟩
    have := card_le_card h5sub; rw [card_erase_of_mem (mem_univ c6'), card_univ, Fintype.card_fin, hS8_4] at this; omega
  have hno_both_Out : ¬ (C.A c0 ⊆ C.Out ∧ C.A c1 ⊆ C.Out) := fun ⟨h0, h1⟩ => by
    have h0le := (card_le_card h0).trans C.hOut_le2; have h1le := (card_le_card h1).trans C.hOut_le2
    have hb06 : C.bSc c0 = 6 := by have := C.bSc_le6 c0; dsimp only [load] at hc0_8; omega
    have hb16 : C.bSc c1 = 6 := by have := C.bSc_le6 c1; dsimp only [load] at hc1_8; omega
    have hO2 : C.Out.card = 2 := by
      have hc : (C.A c0).card = 2 := by dsimp only [load] at hc0_8; omega
      have := card_le_card h0; have := C.hOut_le2; omega
    have h0eq : C.A c0 = C.Out := eq_of_subset_of_card_le h0 (by dsimp only [load] at hc0_8; omega)
    have h1eq : C.A c1 = C.Out := eq_of_subset_of_card_le h1 (by dsimp only [load] at hc1_8; omega)
    obtain ⟨v, hvo, hvq⟩ : ∃ v ∈ C.Out, C.q4 v = 1 := by
      by_contra hall; push Not at hall
      have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
        mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
      have := card_le_card hsub; have := C.hOut_q0; omega
    have hv0 : v ∈ C.A c0 := h0eq.symm ▸ hvo
    have hv1 : v ∈ C.A c1 := h1eq.symm ▸ hvo
    exact C.no_both_b6_in_Sch (C.Out_sub_P hvo) hvq hc01 hb06 hb16 (mem_filter.mp hv0).2 (mem_filter.mp hv1).2
  by_cases hlo_s : c_lo ∈ C.Sch C.s
  · -- Subcase II: c_lo ∈ Sch s => bSc c_lo = 5, load c_lo = 6, A c_lo = {s}, ∑ load = 45!
    have hlo_b5 : C.bSc c_lo = 5 := by
      have h1 : 1 ≤ (C.A c_lo).card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, hlo_s⟩⟩
      have := C.bSc_ge5 c_lo; dsimp only [load] at hlo6; omega
    have hlo_eq6 : C.load c_lo = 6 := by
      have h1 : 1 ≤ (C.A c_lo).card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, hlo_s⟩⟩
      dsimp only [load] at hlo6 ⊢; omega
    have hA_lo : C.A c_lo = {C.s} := (eq_of_subset_of_card_le
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hlo_s⟩))
      (by have hc1 : (C.A c_lo).card = 1 := by dsimp only [load] at hlo_eq6; omega
          change (C.A c_lo).card ≤ ({C.s} : Finset (Fin 13)).card; rw [card_singleton, hc1])).symm
    have hSL45_eq : ∑ x : Fin 6, C.load x = 45 := by
      have hlpq : C.load p + C.load q = 13 := by
        have hp_in : p ∈ ({c_lo, c_7} : Finset (Fin 6)) := hpq_eq ▸ mem_insert_self _ _
        have hq_in : q ∈ ({c_lo, c_7} : Finset (Fin 6)) := hpq_eq ▸ mem_insert_of_mem (mem_singleton_self _)
        rcases mem_insert.mp hp_in with rfl | h1
        · have hq7 : q = c_7 := (mem_insert.mp hq_in).resolve_left (Ne.symm hpq) |> mem_singleton.mp
          rw [hq7]; omega
        · rw [mem_singleton.mp h1] at hpq ⊢
          have hql : q = c_lo := (mem_insert.mp hq_in).resolve_right (fun h => hpq (mem_singleton.mp h).symm)
          rw [hql]; omega
      omega
    have hno_Bad0_b5 : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Bad0 U a → C.bSc a = 5 → False := fun a b hUab hab hBa ha5 => by
      have haU : a ∈ U := hUab ▸ mem_insert_self _ _; have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
      obtain ⟨hO2, hall⟩ := (hBad0_U2 a b hUab hab hBa).2 ha5
      obtain ⟨v1, hv1O, v2, hv2O, hv12⟩ := one_lt_card.mp (by omega : 1 < C.Out.card)
      have hget : ∀ v ∈ C.Out, C.colOf v = c_lo ∧ C.colB v = some c_7 := fun v hvo => by
        have hvP := C.Out_sub_P hvo; obtain ⟨hvq, hvS, hvh0, _⟩ := hall v hvo
        obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq (hvS.symm ▸ haU) hvh0
        have hsub : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v ⊆ S8 \ U := fun x hx =>
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; omega⟩, hvS ▸ (mem_sdiff.mp hx).2⟩
        have heq : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v = S8 \ U := eq_of_subset_of_card_le hsub (by omega)
        have hf_sub : C.forb6 v ⊆ {c_lo, c_7} := fun x hxf => by
          by_contra hn
          have hxS8 : x ∈ S8 := by rw [hS8_eq]; exact mem_sdiff.mpr ⟨mem_univ x, hn⟩
          by_cases hxU : x ∈ U
          · exact disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ hxU) hxf
          · have : x ∈ (univ.filter fun y => C.hit6 v y = 1) \ C.Sch v := heq.symm ▸ mem_sdiff.mpr ⟨hxS8, hxU⟩
            exact (C.hhit_dT v x (mem_filter.mp (mem_sdiff.mp this).1).2).2 hxf
        have hfc := C.forb6_card_of_q4 v hvP hvq
        have hfeq : C.forb6 v = {c_lo, c_7} := eq_of_subset_of_card_le hf_sub (by rw [card_pair hlo7, hfc])
        cases hcb : C.colB v with
        | none => exfalso; have := (C.hcolB_none.2 v hvP (C.hOut_d1 v hvo) hcb).2; omega
        | some cb =>
          have hcb6 : C.bSc cb = 6 := (C.hcolB_some v hvP cb hcb).2.2.mp hvq
          have hf := C.hforb_eq v hvP; rw [hcb] at hf
          have hcb_in : cb ∈ ({c_lo, c_7} : Finset (Fin 6)) := hfeq ▸ hf ▸ mem_insert_of_mem (mem_singleton_self cb)
          have hcb_7 : cb = c_7 := (mem_insert.mp hcb_in).resolve_left (fun e => by rw [e] at hcb6; omega) |> mem_singleton.mp
          have hcol_in : C.colOf v ∈ ({c_lo, c_7} : Finset (Fin 6)) := hfeq ▸ hf ▸ mem_insert_self _ _
          have hne_col : cb ≠ C.colOf v := (C.hcolB_some v hvP cb hcb).2.1
          have hcol_lo : C.colOf v = c_lo := (mem_insert.mp hcol_in).resolve_right (fun e => hne_col (hcb_7.trans (mem_singleton.mp e).symm))
          exact ⟨hcol_lo, hcb_7 ▸ rfl⟩
      have h1 := hget v1 hv1O; have h2 := hget v2 hv2O
      exact C.hlin_col v1 (C.Out_sub_P hv1O) v2 (C.Out_sub_P hv2O) hv12 c_7 h1.2 h2.2 (h1.1.trans h2.1.symm)
    have hkill_Bad0_II : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Bad0 U a → False := fun a b hUab hab hBa => by
      have haU : a ∈ U := hUab ▸ mem_insert_self _ _; have hbU : b ∈ U := hUab ▸ mem_insert_of_mem (mem_singleton_self _)
      have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
      have hb8 : C.load b = 8 := (mem_filter.mp (hU_sub_S8 hbU)).2
      have ha6 : C.bSc a = 6 := (C.hbSc_56 a).resolve_left (hno_Bad0_b5 a b hUab hab hBa)
      have hbF : C.Full8 U b := (C.fails_imp U (by omega) b hbU (hfail b hbU)).resolve_left (hno_both_Bad0 a b hUab hab hBa)
      have hb_ns : b ∉ C.Sch C.s := fun h => hbF.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      obtain ⟨v, hvo, hvq, hvS, hvh0, hvh1⟩ := (hBad0_U2 a b hUab hab hBa).1 ha6
      have hvP := C.Out_sub_P hvo
      have hb5 : C.bSc b = 5 := by
        rcases C.hbSc_56 b with h5 | h6; exact h5
        exact absurd (C.no_both_b6_in_Sch hvP hvq hab ha6 h6 (hvS.symm ▸ haU) (hvS.symm ▸ hbU)) id
      have hAb3 : (C.A b).card = 3 := by dsimp only [load] at hb8; omega
      have hAa2 : (C.A a).card = 2 := by dsimp only [load] at ha8; omega
      obtain ⟨hv_col, hv_cb, hc7_6⟩ : C.colOf v = c_lo ∧ C.colB v = some c_7 ∧ C.bSc c_7 = 6 := by
        obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq (hvS.symm ▸ haU) hvh0
        have hsub : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v ⊆ S8 \ U := fun x hx =>
          mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, by have := hge x hx; have := C.load_le8 x; omega⟩, hvS ▸ (mem_sdiff.mp hx).2⟩
        have heq : (univ.filter fun x => C.hit6 v x = 1) \ C.Sch v = S8 \ U := eq_of_subset_of_card_le hsub (by omega)
        have hf_sub : C.forb6 v ⊆ {c_lo, c_7} := fun x hxf => by
          by_contra hn
          have hxS8 : x ∈ S8 := by rw [hS8_eq]; exact mem_sdiff.mpr ⟨mem_univ x, hn⟩
          by_cases hxU : x ∈ U
          · exact disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ hxU) hxf
          · have : x ∈ (univ.filter fun y => C.hit6 v y = 1) \ C.Sch v := heq.symm ▸ mem_sdiff.mpr ⟨hxS8, hxU⟩
            exact (C.hhit_dT v x (mem_filter.mp (mem_sdiff.mp this).1).2).2 hxf
        have hfeq : C.forb6 v = {c_lo, c_7} := eq_of_subset_of_card_le hf_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v hvP hvq])
        cases hcb : C.colB v with
        | none => exfalso; have := (C.hcolB_none.2 v hvP (C.hOut_d1 v hvo) hcb).2; omega
        | some cb =>
          have hcb6 : C.bSc cb = 6 := (C.hcolB_some v hvP cb hcb).2.2.mp hvq
          have hf := C.hforb_eq v hvP; rw [hcb] at hf; dsimp only at hf
          have hcb_7 : cb = c_7 := (mem_insert.mp (hfeq ▸ hf ▸ mem_insert_of_mem (mem_singleton_self cb))).resolve_left (fun e => by rw [e] at hcb6; omega) |> mem_singleton.mp
          have hcol_lo : C.colOf v = c_lo := (mem_insert.mp (hfeq ▸ hf ▸ mem_insert_self _ _)).resolve_right
            (fun e => (C.hcolB_some v hvP cb hcb).2.1 (hcb_7.trans (mem_singleton.mp e).symm))
          exact ⟨hcol_lo, hcb_7 ▸ rfl, hcb_7 ▸ hcb6⟩
      obtain ⟨w, hw⟩ := card_pos.mp (by
        have := card_sdiff_add_card_inter (C.A b) (C.A a)
        have : (C.A b ∩ C.A a).card ≤ 2 := (card_le_card inter_subset_right).trans (by omega)
        omega : 0 < (C.A b \ C.A a).card)
      have hwAb := (mem_sdiff.mp hw).1; have hwnAa := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwAb).1; have hwnes : w ≠ C.s := fun e => hbF.2.1 (e ▸ hwAb)
      have hanw : a ∉ C.Sch w := fun h => hwnAa (mem_filter.mpr ⟨hwP, h⟩)
      by_cases ha_s : a ∈ C.Sch C.s
      · -- a ∈ Sch s => A a = {v, s}, so EVERY w' ∈ A b \ Out has a ∉ Sch w', hence Sch w' = {b} and q4 w' = 1!
        have hAa_eq : C.A a = {v, C.s} := (eq_of_subset_of_card_le
          (insert_subset (mem_filter.mpr ⟨hvP, hvS.symm ▸ haU⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, ha_s⟩)))
          (by have hvs : v ≠ C.s := fun e => C.s_notMem_Out (e ▸ hvo)
              change (C.A a).card ≤ ({v, C.s} : Finset (Fin 13)).card; rw [card_pair hvs, hAa2])).symm
        obtain ⟨w1, hw1⟩ := card_pos.mp (by
          have := card_sdiff_add_card_inter (C.A b) C.Out
          have : (C.A b ∩ C.Out).card ≤ 2 := (card_le_card inter_subset_right).trans C.hOut_le2
          omega : 0 < (C.A b \ C.Out).card)
        have hq1_of_mid : ∀ u ∈ C.A b \ C.Out, C.Sch u = {b} ∧ C.q4 u = 1 := fun u hu => by
          have huA := (mem_sdiff.mp hu).1; have huno := (mem_sdiff.mp hu).2
          have huP := (mem_filter.mp huA).1; have hunes : u ≠ C.s := fun e => hbF.2.1 (e ▸ huA)
          have hna : a ∉ C.Sch u := fun h => by
            have hm : u ∈ ({v, C.s} : Finset (Fin 13)) := hAa_eq ▸ mem_filter.mpr ⟨huP, h⟩
            rcases mem_insert.mp hm with rfl | h2; exact huno hvo; exact hunes (mem_singleton.mp h2)
          obtain ⟨_, huU, hud1⟩ := hbF.2.2 u hu
          have hSu : C.Sch u = {b} := eq_of_subset_of_card_le
            (fun x hx => by
              have hm := hUab ▸ huU hx
              rcases mem_insert.mp hm with rfl | h'; exact absurd hx hna; exact h')
            (by rw [card_singleton]; exact card_pos.mpr ⟨b, (mem_filter.mp huA).2⟩)
          have hq1 : C.q4 u = 1 := by
            have hc1' : C.need6 u = 1 := by rw [← C.hSch_card u, hSu, card_singleton]
            rw [C.hneed u, if_pos huP, if_neg huno, if_neg hunes, hud1 hU2] at hc1'; omega
          exact ⟨hSu, hq1⟩
        have hw1P := (mem_filter.mp (mem_sdiff.mp hw1).1).1; have hw1ne : w1 ≠ v := fun e => (mem_sdiff.mp hw1).2 (e ▸ hvo)
        have hsq2 : 2 ≤ ∑ u ∈ C.P, C.q4 u := by
          have := sum_le_sum_of_subset (f := C.q4) (insert_subset hw1P (singleton_subset_iff.mpr hvP))
          rw [sum_pair hw1ne, (hq1_of_mid w1 hw1).2, hvq] at this; exact this
        have hN := C.sum_need_eq; have hL := C.sum_load_eq
        have hP6 : C.P.card = 6 := by
          by_contra hne
          have hP5 : C.P.card = 5 := by have := C.hP_le6; omega
          have hO1 : C.Out.card = 1 := by have := C.hOut_P5 (by omega); have : 1 ≤ C.Out.card := card_pos.mpr ⟨v, hvo⟩; omega
          have := (C.hP5 hP5).1; omega
        have hO2 := C.Out_eq2_of_P6 hP6
        have hsd5 : ∑ u ∈ C.P, C.dT u = 5 := by
          have hle : ∑ u ∈ C.P, C.dT u ≤ 5 := by
            have hsp := sum_erase_add C.P C.dT C.hsP; rw [hsd0, add_zero] at hsp
            rw [← hsp]; calc ∑ u ∈ C.P.erase C.s, C.dT u ≤ ∑ _u ∈ C.P.erase C.s, 1 := sum_le_sum fun u hu => C.hd1 u (mem_of_mem_erase hu)
              _ = 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem C.hsP, hP6, mul_one]
          have := (C.hP6 hP6).1; omega
        have hsq2_eq : ∑ u ∈ C.P, C.q4 u = 2 := by omega
        have hmid_le1 : (C.A b \ C.Out).card ≤ 1 := by
          by_contra hgt
          obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (C.A b \ C.Out).card)
          have hsub : ({v, u1, u2} : Finset (Fin 13)) ⊆ C.P :=
            insert_subset hvP (insert_subset (mem_filter.mp (mem_sdiff.mp hu1).1).1
              (singleton_subset_iff.mpr (mem_filter.mp (mem_sdiff.mp hu2).1).1))
          have h3 := sum_le_sum_of_subset (f := C.q4) hsub
          have hvu1 : v ≠ u1 := fun e => (mem_sdiff.mp hu1).2 (e ▸ hvo)
          have hvu2 : v ≠ u2 := fun e => (mem_sdiff.mp hu2).2 (e ▸ hvo)
          rw [sum_insert (by simp [hvu1, hvu2]),
            sum_pair hu12, hvq, (hq1_of_mid u1 hu1).2, (hq1_of_mid u2 hu2).2] at h3; omega
        have hOut_sub_Ab : C.Out ⊆ C.A b := by
          have hsd := card_sdiff_add_card_inter (C.A b) C.Out
          have hle2 := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
          have hi2 : (C.A b ∩ C.Out).card = 2 := by omega
          exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
        obtain ⟨u, huO, huv⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v
        have huP := C.Out_sub_P huO; have huAb := hOut_sub_Ab huO
        have huq0 : C.q4 u = 0 := by
          by_contra hne
          have huq1 : C.q4 u = 1 := by have := C.hq_le u huP; have := C.hd1 u huP; omega
          have huw1 : u ≠ w1 := fun e => (mem_sdiff.mp hw1).2 (e ▸ huO)
          have h3 := sum_le_sum_of_subset (f := C.q4) (insert_subset huP (insert_subset hvP (singleton_subset_iff.mpr hw1P)))
          rw [sum_insert (by simp [huv, huw1]),
            sum_pair hw1ne.symm, huq1, hvq, (hq1_of_mid w1 hw1).2] at h3; omega
        have huna : a ∉ C.Sch u := fun h => by
          have hm : u ∈ ({v, C.s} : Finset (Fin 13)) := hAa_eq ▸ mem_filter.mpr ⟨huP, h⟩
          rcases mem_insert.mp hm with rfl | h2; exact huv rfl; exact C.s_notMem_Out (mem_singleton.mp h2 ▸ huO)
        have hSu_U : C.Sch u ∩ U = {b} := eq_singleton_iff_unique_mem.mpr
          ⟨mem_inter.mpr ⟨(mem_filter.mp huAb).2, hbU⟩, fun x hx => by
            have := (mem_inter.mp hx).2; rw [hUab] at this
            exact (mem_insert.mp this).resolve_left (fun e => huna (e ▸ (mem_inter.mp hx).1)) |> mem_singleton.mp⟩
        have hsc_u : 3 ≤ C.sc U b u := by
          dsimp only [sc]; rw [C.hOut_d1 u huO, huq0, hb5, hSu_U, card_singleton]; omega
        have hsc_v : 2 ≤ C.sc U b v := by
          dsimp only [sc]; rw [C.hOut_d1 v hvo, hvq, hb5, hvh1, hvS, inter_self, hU2]; omega
        have hsc_w1 : 2 ≤ C.sc U b w1 := by
          have hw1A := (mem_sdiff.mp hw1).1
          dsimp only [sc]; rw [(hbF.2.2 w1 hw1).2.2 hU2, (hq1_of_mid w1 hw1).2, hb5, (hq1_of_mid w1 hw1).1]
          have : ({b} ∩ U).card = 1 := by rw [inter_eq_left.mpr (singleton_subset_iff.mpr hbU), card_singleton]
          rw [this]; omega
        have huw1 : u ≠ w1 := fun e => (mem_sdiff.mp hw1).2 (e ▸ huO)
        have hAb_eq : C.A b = {v, u, w1} := (eq_of_subset_of_card_le
          (insert_subset (hOut_sub_Ab hvo) (insert_subset huAb (singleton_subset_iff.mpr (mem_sdiff.mp hw1).1)))
          (by rw [card_insert_of_notMem (by simp [huv.symm, hw1ne.symm]), card_pair huw1, hAb3])).symm
        obtain ⟨k, hk⟩ := hfail b hbU
        by_cases hk2 : k ≤ 1
        · have he : (C.A b).filter (fun x => C.sc U b x ≤ k) = ∅ := filter_eq_empty_iff.mpr fun x hx => by
            rw [hAb_eq] at hx; rcases mem_insert.mp hx with rfl | h1; omega
            rcases mem_insert.mp h1 with rfl | h2; omega; rw [mem_singleton.mp h2]; omega
          rw [he, card_empty] at hk; omega
        · by_cases hk2e : k = 2
          · have hsub : (C.A b).filter (fun x => C.sc U b x ≤ k) ⊆ (C.A b).erase u := fun x hx =>
              mem_erase.mpr ⟨fun e => by rw [e] at hx; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
            have := card_le_card hsub; rw [card_erase_of_mem huAb, hAb3] at this; omega
          · have := card_le_card (filter_subset (fun x => C.sc U b x ≤ k) (C.A b)); omega
      · -- a ∉ Sch s, b ∉ Sch s => (Sch s ∩ (S8 \ U)).Nonempty, so Bad0 a gives a ∈ forb6 s, hence forb6 s = {a} and b ∉ forb6 s!
        have hSs_sub : C.Sch C.s ⊆ (S8 \ U) ∪ {c_lo, c_7} := fun x hx => by
          by_cases hxS8 : x ∈ S8
          · refine mem_union_left _ (mem_sdiff.mpr ⟨hxS8, fun hxU => ?_⟩)
            rw [hUab] at hxU; rcases mem_insert.mp hxU with rfl | h2; exact ha_s hx; exact hb_ns (mem_singleton.mp h2 ▸ hx)
          · refine mem_union_right _ ?_; by_contra hn; exact hxS8 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)
        have hne_int : (C.Sch C.s ∩ (S8 \ U)).Nonempty := card_pos.mp (by
          have hun := card_union_add_card_inter (C.Sch C.s) (S8 \ U)
          have hle := card_le_card (union_subset hSs_sub subset_union_left)
          have h4 : ((S8 \ U) ∪ {c_lo, c_7}).card ≤ 4 := (card_union_le _ _).trans (by rw [hS8U_2, card_pair hlo7])
          rw [C.hSch_card C.s, hsn3, hS8U_2] at hun; omega)
        have ha_fs : a ∈ C.forb6 C.s := hBad0_forb_s a b hUab hab hBa ha_s hne_int
        have hb_nfs : b ∉ C.forb6 C.s := fun hbf => by
          have := card_le_card (insert_subset ha_fs (singleton_subset_iff.mpr hbf)); rw [card_pair hab, hfs1] at this; omega
        by_cases hwo : w ∈ C.Out
        · -- w ∈ Out, w ≠ v, Sch w ∩ U = {b}!
          have hwv : w ≠ v := fun e => hwnAa (e ▸ mem_filter.mpr ⟨hvP, hvS.symm ▸ haU⟩)
          have hSw_U : C.Sch w ∩ U = {b} := eq_singleton_iff_unique_mem.mpr
            ⟨mem_inter.mpr ⟨(mem_filter.mp hwAb).2, hbU⟩, fun x hx => by
              have := (mem_inter.mp hx).2; rw [hUab] at this
              exact (mem_insert.mp this).resolve_left (fun e => hanw (e ▸ (mem_inter.mp hx).1)) |> mem_singleton.mp⟩
          by_cases hwq1 : C.q4 w = 1
          · by_cases hwh0 : C.hit6 w b = 0
            · -- out_q1_hit_lb on w: |hit w \ Sch w| ≥ 2 and ⊆ S8 \ {b} = {a} ∪ (S8 \ U)!
              obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hwo hwq1 (mem_filter.mp hwAb).2 hwh0
              obtain ⟨h1, hh1⟩ := hne_int
              by_cases hh1_hit : h1 ∈ (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w
              · exact hb_nfs ((C.hS_s w hwP hwnes b (mem_filter.mp hwAb).2 hwh0 h1 (mem_inter.mp hh1).1
                  (mem_sdiff.mp hh1_hit).2 (mem_filter.mp (mem_sdiff.mp hh1_hit).1).2).resolve_left hb_ns)
              · -- h1 ∉ hit w \ Sch w => a ∈ hit w \ Sch w (so a ∉ forb6 w)!
                have ha_in_hw : a ∈ (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w := by
                  by_contra hna_hw
                  have hsub1 : (univ.filter fun x => C.hit6 w x = 1) \ C.Sch w ⊆ (S8 \ U).erase h1 := fun x hx => by
                    have hx8 : C.load x = 8 := by have := hge x hx; have := C.load_le8 x; omega
                    refine mem_erase.mpr ⟨fun e => hh1_hit (e ▸ hx), mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ x, hx8⟩, fun hxU => ?_⟩⟩
                    rw [hUab] at hxU; rcases mem_insert.mp hxU with rfl | h'
                    · exact hna_hw hx
                    · exact (mem_sdiff.mp hx).2 (mem_singleton.mp h' ▸ (mem_filter.mp hwAb).2)
                  have := card_le_card hsub1; rw [card_erase_of_mem (mem_inter.mp hh1).2, hS8U_2] at this; omega
                have ha_nfw : a ∉ C.forb6 w := (C.hhit_dT w a (mem_filter.mp (mem_sdiff.mp ha_in_hw).1).2).2
                cases hcb : C.colB w with
                | none => have := (C.hcolB_none.2 w hwP (C.hOut_d1 w hwo) hcb).2; omega
                | some cb =>
                  have hcb6 : C.bSc cb = 6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
                  have hf := C.hforb_eq w hwP; rw [hcb] at hf; dsimp only at hf
                  have hcb_nea : cb ≠ a := fun e => ha_nfw (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
                  have ha_ne7 : a ≠ c_7 := fun e => hc7_nU (e ▸ haU)
                  have hcb_7 : cb = c_7 := by
                    by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 ha6 hc7_6 hcb_nea hne; omega
                  have hlo_nw : c_lo ∉ C.Sch w := fun h => hwnes (mem_singleton.mp (hA_lo ▸ mem_filter.mpr ⟨hwP, h⟩))
                  have hlo_fw : c_lo ∈ C.forb6 w := by
                    by_contra hnf; have hle := C.hS0 w hwP b (mem_filter.mp hwAb).2 c_lo hlo_nw hnf; dsimp only [load, A] at hb8 hlo_eq6; omega
                  have hlo_in : c_lo ∈ ({C.colOf w, cb} : Finset (Fin 6)) := hf ▸ hlo_fw
                  have hcol_lo : C.colOf w = c_lo := ((mem_insert.mp hlo_in).resolve_right
                    (fun e => hlo7 (mem_singleton.mp e |>.trans hcb_7))).symm
                  exact C.hlin_col w hwP v hvP hwv c_7 (hcb_7 ▸ hcb) hv_cb (hcol_lo.trans hv_col.symm)
            · -- hit6 w b = 1 => sc U b w ≥ 3! And every x ∈ A b has sc U b x ≥ 2!
              have hwh1 : C.hit6 w b = 1 := by have := C.hhit_01 w b; omega
              have hsc_w : 3 ≤ C.sc U b w := by
                dsimp only [sc]; rw [C.hOut_d1 w hwo, hwq1, hb5, hwh1, hSw_U, card_singleton]; omega
              have hall2 : ∀ x ∈ C.A b, 2 ≤ C.sc U b x := fun x hx => by
                by_cases hxo : x ∈ C.Out
                · by_cases hxv : x = v
                  · subst hxv; dsimp only [sc]; rw [C.hOut_d1 x hxo, hvq, hb5, hvh1, hvS, inter_self, hU2]; omega
                  · have hxw : x = w := by
                      have hO2 : C.Out.card = 2 := by
                        have hle := card_le_card (insert_subset hwo (singleton_subset_iff.mpr hvo))
                        rw [card_pair hwv] at hle; have := C.hOut_le2; omega
                      have hOp : C.Out = {w, v} := (eq_of_subset_of_card_le (insert_subset hwo (singleton_subset_iff.mpr hvo)) (by rw [card_pair hwv, hO2])).symm
                      exact (mem_insert.mp (hOp ▸ hxo)).resolve_right (fun e => hxv (mem_singleton.mp e))
                    rw [hxw]; omega
                · have hx_s := mem_sdiff.mpr ⟨hx, hxo⟩
                  obtain ⟨_, hxU, hxd1⟩ := hbF.2.2 x hx_s
                  have hxd := hxd1 hU2
                  have hxnes : x ≠ C.s := fun e => hbF.2.1 (e ▸ hx)
                  have hne_c : (C.Sch x ∩ U).card = C.need6 x := by rw [inter_eq_left.mpr hxU, C.hSch_card x]
                  have hxn : C.need6 x = 2 - C.q4 x := by
                    rw [C.hneed x, if_pos (mem_filter.mp hx).1, if_neg hxo, if_neg hxnes, hxd]; omega
                  have hq := C.hq_le x (mem_filter.mp hx).1
                  dsimp only [sc]; rw [hxd, hb5, hne_c, hxn]; omega
              obtain ⟨k, hk⟩ := hfail b hbU
              by_cases hk1 : k ≤ 1
              · have he : (C.A b).filter (fun x => C.sc U b x ≤ k) = ∅ := filter_eq_empty_iff.mpr fun x hx => by have := hall2 x hx; omega
                rw [he, card_empty] at hk; omega
              · by_cases hk2 : k = 2
                · have hsub : (C.A b).filter (fun x => C.sc U b x ≤ k) ⊆ (C.A b).erase w := fun x hx =>
                    mem_erase.mpr ⟨fun e => by rw [e] at hx; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
                  have := card_le_card hsub; rw [card_erase_of_mem hwAb, hAb3] at this; omega
                · have := card_le_card (filter_subset (fun x => C.sc U b x ≤ k) (C.A b)); omega
          · -- q4 w = 0 => sc U b w ≥ 3! Same kill on hfail b!
            have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; have := C.hOut_d1 w hwo; omega
            have hsc_w : 3 ≤ C.sc U b w := by
              dsimp only [sc]; rw [C.hOut_d1 w hwo, hwq0, hb5, hSw_U, card_singleton]; omega
            have hall2 : ∀ x ∈ C.A b, 2 ≤ C.sc U b x := fun x hx => by
              by_cases hxo : x ∈ C.Out
              · by_cases hxv : x = v
                · subst hxv; dsimp only [sc]; rw [C.hOut_d1 x hxo, hvq, hb5, hvh1, hvS, inter_self, hU2]; omega
                · have hO2 : C.Out.card = 2 := by
                    have hle := card_le_card (insert_subset hwo (singleton_subset_iff.mpr hvo))
                    rw [card_pair hwv] at hle; have := C.hOut_le2; omega
                  have hOp : C.Out = {w, v} := (eq_of_subset_of_card_le (insert_subset hwo (singleton_subset_iff.mpr hvo)) (by rw [card_pair hwv, hO2])).symm
                  have hxw : x = w := (mem_insert.mp (hOp ▸ hxo)).resolve_right (fun e => hxv (mem_singleton.mp e))
                  rw [hxw]; omega
              · have hx_s := mem_sdiff.mpr ⟨hx, hxo⟩
                obtain ⟨_, hxU, hxd1⟩ := hbF.2.2 x hx_s
                have hxd := hxd1 hU2
                have hxnes : x ≠ C.s := fun e => hbF.2.1 (e ▸ hx)
                have hne_c : (C.Sch x ∩ U).card = C.need6 x := by rw [inter_eq_left.mpr hxU, C.hSch_card x]
                have hxn : C.need6 x = 2 - C.q4 x := by
                  rw [C.hneed x, if_pos (mem_filter.mp hx).1, if_neg hxo, if_neg hxnes, hxd]; omega
                have hq := C.hq_le x (mem_filter.mp hx).1
                dsimp only [sc]; rw [hxd, hb5, hne_c, hxn]; omega
            obtain ⟨k, hk⟩ := hfail b hbU
            by_cases hk1 : k ≤ 1
            · have he : (C.A b).filter (fun x => C.sc U b x ≤ k) = ∅ := filter_eq_empty_iff.mpr fun x hx => by have := hall2 x hx; omega
              rw [he, card_empty] at hk; omega
            · by_cases hk2 : k = 2
              · have hsub : (C.A b).filter (fun x => C.sc U b x ≤ k) ⊆ (C.A b).erase w := fun x hx =>
                  mem_erase.mpr ⟨fun e => by rw [e] at hx; have := (mem_filter.mp hx).2; omega, (mem_filter.mp hx).1⟩
                have := card_le_card hsub; rw [card_erase_of_mem hwAb, hAb3] at this; omega
              · have := card_le_card (filter_subset (fun x => C.sc U b x ≤ k) (C.A b)); omega
        · -- w ∈ A b \ Out with a ∉ Sch w => hFull8_w_forb_s gives b ∈ forb6 s, contradicting hb_nfs!
          exact hb_nfs (hFull8_w_forb_s b a (hUab.trans (pair_comm a b)) hab.symm hbF w (mem_sdiff.mpr ⟨hwAb, hwo⟩) (Or.inl hanw) hne_int)
    have hF0 : C.Full8 U c0 := (C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U)).resolve_left (hkill_Bad0_II c0 c1 hU_pair hc01)
    have hF1 : C.Full8 U c1 := (C.fails_imp U (by omega) c1 hc1U (hfail c1 hc1U)).resolve_left (hkill_Bad0_II c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm)
    have hc0_ns : c0 ∉ C.Sch C.s := fun h => hF0.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
    have hc1_ns : c1 ∉ C.Sch C.s := fun h => hF1.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
    have hSs_sub : C.Sch C.s ⊆ (S8 \ U) ∪ {c_lo, c_7} := fun x hx => by
      by_cases hxS8 : x ∈ S8
      · refine mem_union_left _ (mem_sdiff.mpr ⟨hxS8, fun hxU => ?_⟩)
        rw [hU_pair] at hxU; rcases mem_insert.mp hxU with rfl | h2; exact hc0_ns hx; exact hc1_ns (mem_singleton.mp h2 ▸ hx)
      · refine mem_union_right _ ?_; by_contra hn; exact hxS8 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)
    have hne_int : (C.Sch C.s ∩ (S8 \ U)).Nonempty := card_pos.mp (by
      have hun := card_union_add_card_inter (C.Sch C.s) (S8 \ U)
      have hle := card_le_card (union_subset hSs_sub subset_union_left)
      have h4 : ((S8 \ U) ∪ {c_lo, c_7}).card ≤ 4 := (card_union_le _ _).trans (by rw [hS8U_2, card_pair hlo7])
      rw [C.hSch_card C.s, hsn3, hS8U_2] at hun; omega)
    have hkill_AaOut_II : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.A a ⊆ C.Out → C.Full8 U b → False := fun a b hUab hab hAa_sub hFb => by
      have haU : a ∈ U := hUab ▸ mem_insert_self _ _; have hbU : b ∈ U := hUab ▸ mem_insert_of_mem (mem_singleton_self _)
      have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2; have hb8 : C.load b = 8 := hFb.1
      have hle := (card_le_card hAa_sub).trans C.hOut_le2
      have ha6 : C.bSc a = 6 := by have := C.bSc_le6 a; dsimp only [load] at ha8; omega
      have hO2 : C.Out.card = 2 := by
        have hc : (C.A a).card = 2 := by dsimp only [load] at ha8; omega
        have := card_le_card hAa_sub; have := C.hOut_le2; omega
      have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
      have hAa_Out : C.A a = C.Out := eq_of_subset_of_card_le hAa_sub (by dsimp only [load] at ha8; omega)
      have hAb_ne : (C.A b \ C.Out).Nonempty := by
        by_contra he; apply hno_both_Out
        have hAb_sub : C.A b ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
        have h01 : (a = c0 ∧ b = c1) ∨ (a = c1 ∧ b = c0) := by
          have ha_in : a ∈ ({c0, c1} : Finset (Fin 6)) := hU_pair ▸ haU
          have hb_in : b ∈ ({c0, c1} : Finset (Fin 6)) := hU_pair ▸ hbU
          rcases mem_insert.mp ha_in with rfl | h1
          · exact Or.inl ⟨rfl, (mem_insert.mp hb_in).resolve_left (Ne.symm hab) |> mem_singleton.mp⟩
          · rw [mem_singleton.mp h1] at hab ⊢
            exact Or.inr ⟨rfl, (mem_insert.mp hb_in).resolve_right (fun h => hab (mem_singleton.mp h).symm)⟩
        rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hAa_sub, hAb_sub⟩; exact ⟨hAb_sub, hAa_sub⟩
      have hmid_q1 : ∀ u ∈ C.A b \ C.Out, C.q4 u = 1 ∧ C.colOf u = c_lo ∧ C.colB u = some c_7 ∧ C.bSc c_7 = 6 := fun u hu => by
        have huA := (mem_sdiff.mp hu).1; have huno := (mem_sdiff.mp hu).2
        have huP := (mem_filter.mp huA).1; have hunes : u ≠ C.s := fun e => hFb.2.1 (e ▸ huA)
        have hna : a ∉ C.Sch u := fun h => huno (hAa_Out ▸ mem_filter.mpr ⟨huP, h⟩)
        obtain ⟨huh0, huU, hud1⟩ := hFb.2.2 u hu
        have hSu : C.Sch u = {b} := eq_of_subset_of_card_le
          (fun x hx => by
            have hm := hUab ▸ huU hx
            rcases mem_insert.mp hm with rfl | h'; exact absurd hx hna; exact h')
          (by rw [card_singleton]; exact card_pos.mpr ⟨b, (mem_filter.mp huA).2⟩)
        have huq1 : C.q4 u = 1 := by
          have hc1' : C.need6 u = 1 := by rw [← C.hSch_card u, hSu, card_singleton]
          rw [C.hneed u, if_pos huP, if_neg huno, if_neg hunes, hud1 hU2] at hc1'; omega
        obtain ⟨hdj, hsub8, hc4⟩ := C.w_full8_S8_lb huP huno hunes (hud1 hU2) (mem_filter.mp huA).2 hb8
          (fun x hx => by rw [hSu] at hx; rw [mem_singleton.mp hx]; exact ⟨huh0, hb8⟩)
        have heq_S8 : (univ.filter fun x => C.hit6 u x = 1) ∪ C.Sch u = S8 := eq_of_subset_of_card_le hsub8 (by omega)
        have hf_sub : C.forb6 u ⊆ {c_lo, c_7} := fun x hxf => by
          by_contra hn
          have hm : x ∈ (univ.filter fun y => C.hit6 u y = 1) ∪ C.Sch u := heq_S8.symm ▸ hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩
          rcases mem_union.mp hm with h1 | h2
          · exact (C.hhit_dT u x (mem_filter.mp h1).2).2 hxf
          · exact disjoint_left.mp (C.hSch_disj u) h2 hxf
        have hfeq : C.forb6 u = {c_lo, c_7} := eq_of_subset_of_card_le hf_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 u huP huq1])
        cases hcb : C.colB u with
        | none => exfalso; have := (C.hcolB_none.2 u huP (hud1 hU2) hcb).2; omega
        | some cb =>
          have hcb6 : C.bSc cb = 6 := (C.hcolB_some u huP cb hcb).2.2.mp huq1
          have hf := C.hforb_eq u huP; rw [hcb] at hf; dsimp only at hf
          have hcb_7 : cb = c_7 := (mem_insert.mp (hfeq ▸ hf ▸ mem_insert_of_mem (mem_singleton_self cb))).resolve_left (fun e => by rw [e] at hcb6; omega) |> mem_singleton.mp
          have hcol_lo : C.colOf u = c_lo := (mem_insert.mp (hfeq ▸ hf ▸ mem_insert_self _ _)).resolve_right
            (fun e => (C.hcolB_some u huP cb hcb).2.1 (hcb_7.trans (mem_singleton.mp e).symm))
          exact ⟨huq1, hcol_lo, hcb_7 ▸ rfl, hcb_7 ▸ hcb6⟩
      obtain ⟨w, hw⟩ := hAb_ne
      obtain ⟨hwq1, hw_col, hw_cb, hc7_6⟩ := hmid_q1 w hw
      have hwP := (mem_filter.mp (mem_sdiff.mp hw).1).1
      obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      have hv1P := C.Out_sub_P hv1O
      have hv1Aa : v1 ∈ C.A a := hAa_Out.symm ▸ hv1O
      have hv1a : a ∈ C.Sch v1 := (mem_filter.mp hv1Aa).2
      cases hcb : C.colB v1 with
      | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
      | some cb =>
        have hcb6 : C.bSc cb = 6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q
        have hf := C.hforb_eq v1 hv1P; rw [hcb] at hf; dsimp only at hf
        have hcb_nea : cb ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (hf ▸ e ▸ mem_insert_of_mem (mem_singleton_self _))
        have ha_ne7 : a ≠ c_7 := fun e => hc7_nU (e ▸ haU)
        have hcb_7 : cb = c_7 := by
          by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 ha6 hc7_6 hcb_nea hne; omega
        have hlo_nv1 : c_lo ∉ C.Sch v1 := fun h => by
          have hv1_lo : v1 ∈ C.A c_lo := mem_filter.mpr ⟨hv1P, h⟩
          rw [hA_lo] at hv1_lo
          exact C.s_notMem_Out (mem_singleton.mp hv1_lo ▸ hv1O)
        have hlo_fv1 : c_lo ∈ C.forb6 v1 := by
          by_contra hnf; have hle := C.hS0 v1 hv1P a hv1a c_lo hlo_nv1 hnf; dsimp only [load, A] at ha8 hlo_eq6; omega
        have hlo_in : c_lo ∈ ({C.colOf v1, cb} : Finset (Fin 6)) := hf ▸ hlo_fv1
        have hcol_lo : C.colOf v1 = c_lo := ((mem_insert.mp hlo_in).resolve_right
          (fun e => hlo7 (mem_singleton.mp e |>.trans hcb_7))).symm
        exact C.hlin_col v1 hv1P w hwP (fun e => (mem_sdiff.mp hw).2 (e ▸ hv1O)) c_7 (hcb_7 ▸ hcb) hw_cb (hcol_lo.trans hw_col.symm)
    have h0ne : (C.A c0 \ C.Out).Nonempty := by
      by_contra he; exact hkill_AaOut_II c0 c1 hU_pair hc01 (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)) hF1
    have h1ne : (C.A c1 \ C.Out).Nonempty := by
      by_contra he; exact hkill_AaOut_II c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)) hF0
    obtain ⟨w0, hw0⟩ := h0ne; obtain ⟨w1, hw1⟩ := h1ne
    have hc0_fs : c0 ∈ C.forb6 C.s := hFull8_w_forb_s c0 c1 hU_pair hc01 hF0 w0 hw0
      (if h : c1 ∈ C.Sch w0 then Or.inr (hF1.2.2 w0 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw0).1).1, h⟩, (mem_sdiff.mp hw0).2⟩)).1 else Or.inl h) hne_int
    have hc1_fs : c1 ∈ C.forb6 C.s := hFull8_w_forb_s c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hF1 w1 hw1
      (if h : c0 ∈ C.Sch w1 then Or.inr (hF0.2.2 w1 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw1).1).1, h⟩, (mem_sdiff.mp hw1).2⟩)).1 else Or.inl h) hne_int
    have := card_le_card (insert_subset hc0_fs (singleton_subset_iff.mpr hc1_fs))
    rw [card_pair hc01, hfs1] at this; omega
  · -- Subcase I: c_lo ∉ Sch s => c_lo ∈ forb6 s, so forb6 s = {c_lo} and NEITHER c0 nor c1 is in forb6 s!
    have hlo_fs : c_lo ∈ C.forb6 C.s := by
      obtain ⟨c8, hc8⟩ := card_pos.mp (by
        have hsd := card_sdiff_add_card_inter (C.Sch C.s) S8
        have hle : (C.Sch C.s \ S8).card ≤ 2 := (card_le_card fun x hx => by
          by_contra hn; exact (mem_sdiff.mp hx).2 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)).trans (by rw [card_pair hlo7])
        rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ S8).card)
      have hc8_8 : C.load c8 = 8 := (mem_filter.mp (mem_inter.mp hc8).2).2
      by_contra hnf
      have hle := C.hS0 C.s C.hsP c8 (mem_inter.mp hc8).1 c_lo hlo_s hnf; dsimp only [load, A] at hc8_8 hlo6; omega
    have hno_U_fs : ∀ c ∈ U, c ∉ C.forb6 C.s := fun c hc hcf => by
      have hne : c ≠ c_lo := fun e => hlo_nU (e ▸ hc)
      have := card_le_card (insert_subset hcf (singleton_subset_iff.mpr hlo_fs))
      rw [card_pair hne, hfs1] at this; omega
    have hkill_Full8_I : ∀ a b : Fin 6, U = {a, b} → a ≠ b → C.Full8 U a → False := fun a b hUab hab hFa => by
      have haU : a ∈ U := hUab ▸ mem_insert_self _ _; have hbU : b ∈ U := hUab ▸ mem_insert_of_mem (mem_singleton_self _)
      have ha_ns : a ∉ C.Sch C.s := fun h => hFa.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
      have hSs_sub : C.Sch C.s ⊆ (S8 \ U) ∪ {b, c_7} := fun x hx => by
        by_cases hxS8 : x ∈ S8
        · by_cases hxb : x = b
          · exact mem_union_right _ (hxb ▸ mem_insert_self _ _)
          · refine mem_union_left _ (mem_sdiff.mpr ⟨hxS8, fun hxU => ?_⟩)
            rw [hUab] at hxU; rcases mem_insert.mp hxU with rfl | h2; exact ha_ns hx; exact hxb (mem_singleton.mp h2)
        · have hx_in : x ∈ ({c_lo, c_7} : Finset (Fin 6)) := by
            by_contra hn; exact hxS8 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)
          have hx7 : x = c_7 := (mem_insert.mp hx_in).resolve_left (fun e => hlo_s (e ▸ hx)) |> mem_singleton.mp
          exact mem_union_right _ (hx7 ▸ mem_insert_of_mem (mem_singleton_self _))
      have hne_int : (C.Sch C.s ∩ (S8 \ U)).Nonempty := card_pos.mp (by
        have hun := card_union_add_card_inter (C.Sch C.s) (S8 \ U)
        have hle := card_le_card (union_subset hSs_sub subset_union_left)
        have hb_ne7 : b ≠ c_7 := fun e => hc7_nU (e ▸ hbU)
        have h4 : ((S8 \ U) ∪ {b, c_7}).card ≤ 4 := (card_union_le _ _).trans (by rw [hS8U_2, card_pair hb_ne7])
        rw [C.hSch_card C.s, hsn3, hS8U_2] at hun; omega)
      by_cases hw_ex : (C.A a \ C.Out).Nonempty
      · obtain ⟨w, hw⟩ := hw_ex
        by_cases hb_ok : b ∉ C.Sch w ∨ C.hit6 w b = 0
        · exact hno_U_fs a haU (hFull8_w_forb_s a b hUab hab hFa w hw hb_ok hne_int)
        · push Not at hb_ok
          have hBb : C.Bad0 U b := (C.fails_imp U (by omega) b hbU (hfail b hbU)).resolve_right (fun hFb => by
            have := (hFb.2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, hb_ok.1⟩, (mem_sdiff.mp hw).2⟩)).1
            omega)
          have hb8 : C.load b = 8 := (mem_filter.mp (hU_sub_S8 hbU)).2
          have hb_ns : b ∉ C.Sch C.s := fun hbs => by
            have hwAb : w ∈ C.A b := mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, hb_ok.1⟩
            have hwnes : w ≠ C.s := fun e => hFa.2.1 (e ▸ (mem_sdiff.mp hw).1)
            rcases C.hbSc_56 b with hb5 | hb6
            · obtain ⟨hO2, hall⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).2 hb5
              have hsub : insert C.s (insert w C.Out) ⊆ C.A b :=
                insert_subset (mem_filter.mpr ⟨C.hsP, hbs⟩) (insert_subset hwAb (fun v hvo => mem_filter.mpr ⟨C.Out_sub_P hvo, (hall v hvo).2.1.symm ▸ hbU⟩))
              have h4 := card_le_card hsub
              rw [card_insert_of_notMem (by simp [hwnes.symm, C.s_notMem_Out]), card_insert_of_notMem (mem_sdiff.mp hw).2, hO2] at h4
              dsimp only [load] at hb8; omega
            · obtain ⟨v, hvo, _, hvS, _, _⟩ := (hBad0_U2 b a (hUab.trans (pair_comm a b)) hab.symm hBb).1 hb6
              have hsub : ({C.s, w, v} : Finset (Fin 13)) ⊆ C.A b :=
                insert_subset (mem_filter.mpr ⟨C.hsP, hbs⟩) (insert_subset hwAb (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.Out_sub_P hvo, hvS.symm ▸ hbU⟩)))
              have h3 := card_le_card hsub
              have hsv : C.s ≠ v := fun e => C.s_notMem_Out (e ▸ hvo)
              have hwv : w ≠ v := fun e => (mem_sdiff.mp hw).2 (e ▸ hvo)
              rw [card_insert_of_notMem (by simp [hwnes.symm, hsv]), card_pair hwv] at h3
              dsimp only [load] at hb8; omega
          exact hno_U_fs b hbU (hBad0_forb_s b a (hUab.trans (pair_comm a b)) hab.symm hBb hb_ns hne_int)
      · -- A a ⊆ Out => b CANNOT be Bad0 (Fact D), so b ∈ Full8, A b \ Out ≠ ∅ (Fact E), pick w ∈ A b \ Out => a ∉ Sch w => b ∈ forb6 s!
        have hAa_sub : C.A a ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hw_ex)
        have hFb : C.Full8 U b := (C.fails_imp U (by omega) b hbU (hfail b hbU)).resolve_left (hno_AaOut_Bad0b a b hUab hab hAa_sub)
        have hAb_ne : (C.A b \ C.Out).Nonempty := by
          by_contra he; apply hno_both_Out
          have hAb_sub : C.A b ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)
          have h01 : (a = c0 ∧ b = c1) ∨ (a = c1 ∧ b = c0) := by
            have ha_in : a ∈ ({c0, c1} : Finset (Fin 6)) := hU_pair ▸ haU
            have hb_in : b ∈ ({c0, c1} : Finset (Fin 6)) := hU_pair ▸ hbU
            rcases mem_insert.mp ha_in with rfl | h1
            · exact Or.inl ⟨rfl, (mem_insert.mp hb_in).resolve_left (Ne.symm hab) |> mem_singleton.mp⟩
            · rw [mem_singleton.mp h1] at hab ⊢
              exact Or.inr ⟨rfl, (mem_insert.mp hb_in).resolve_right (fun h => hab (mem_singleton.mp h).symm)⟩
          rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩; exact ⟨hAa_sub, hAb_sub⟩; exact ⟨hAb_sub, hAa_sub⟩
        obtain ⟨w, hw⟩ := hAb_ne
        have hanw : a ∉ C.Sch w := fun h => (mem_sdiff.mp hw).2 (hAa_sub (mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, h⟩))
        exact hno_U_fs b hbU (hFull8_w_forb_s b a (hUab.trans (pair_comm a b)) hab.symm hFb w hw (Or.inl hanw) hne_int)
    rcases C.fails_imp U (by omega) c0 hc0U (hfail c0 hc0U) with hB0 | hF0
    · have hF1 : C.Full8 U c1 := (C.fails_imp U (by omega) c1 hc1U (hfail c1 hc1U)).resolve_left (hno_both_Bad0 c0 c1 hU_pair hc01 hB0)
      exact hkill_Full8_I c1 c0 (hU_pair.trans (pair_comm c0 c1)) hc01.symm hF1
    · exact hkill_Full8_I c0 c1 hU_pair hc01 hF0

end OptACtx

end E19D6N4OptACases

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  rcases hUcard with h1 | h2 | h5 | h6
  · exact C.peel_u1 U h1 hfail
  · exact C.peel_u2 U h2 hfail
  · exact C.peel_u5 U h5 hfail
  · exact C.peel_u6 U h6 hfail
