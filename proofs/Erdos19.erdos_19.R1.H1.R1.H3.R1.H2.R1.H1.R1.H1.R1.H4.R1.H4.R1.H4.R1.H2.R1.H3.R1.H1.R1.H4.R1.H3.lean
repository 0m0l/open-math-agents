import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1

/-!
# Proof of `Erdos19.erdos_19.R1.H1.R1.H3.R1.H2.R1.H1.R1.H1.R1.H4.R1.H4.R1.H4.R1.H2.R1.H3.R1.H1.R1.H4.R1.H3` (Abstract `OptA` back-peeling for `|U| = 3`)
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


private lemma u3_no_two_Out : ∀ c1 c2 : Fin 6, c1 ≠ c2 → C.load c1 = 8 → C.load c2 = 8 →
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

private lemma u3_hall_pos_of_S8 :
    4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card →
    42 ≤ ∑ x : Fin 6, C.load x ∧ ∀ v ∈ C.P, 1 ≤ C.need6 v := fun h4 => by
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8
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
  refine ⟨hSL42, fun v hv => ?_⟩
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

private lemma u3_forb_le2 : ∀ v ∈ C.P, (C.forb6 v).card ≤ 2 := fun v hv => by
  rw [C.hforb_eq v hv]; cases C.colB v with
  | none => simp
  | some cb => exact card_le_two

set_option maxHeartbeats 2000000 in
private lemma u3_bad0_le2 (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c) :
    (U.filter fun c => C.Bad0 U c).card ≤ 2 := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  by_contra hgt
  have hB3 : B0.card = 3 := by omega
  have hB0_U : B0 = U := eq_of_subset_of_card_le hB0_sub (by rw [hU3, hB3])
  obtain ⟨hO2, b5, hb5B, hb5_5, hall6, hout5, v, hvo, hvq0, hvS, hvh0, v', hv'O, hv'ne, hv'q1, hv'b5, hv'h0, hv'sub⟩ :=
    C.bad0_card3_struct U hB3
  change C.Sch v = B0 at hvS
  have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
  have hvP := C.Out_sub_P hvo; have hv'P := C.Out_sub_P hv'O
  have hv'c2 : (C.Sch v').card = 2 := by rw [C.hSch_card v', C.hneed v', if_pos hv'P, if_pos hv'O, hv'q1]
  obtain ⟨b6, hb6v', hb6_ne5⟩ := exists_mem_ne (by omega : 1 < (C.Sch v').card) b5
  have hb6B : b6 ∈ B0 := hB0_U.symm ▸ hv'sub hb6v'
  have hb6_6 : C.bSc b6 = 6 := hall6 b6 (mem_erase.mpr ⟨hb6_ne5, hb6B⟩)
  have hSv'_eq : C.Sch v' = {b5, b6} := (eq_of_subset_of_card_le (insert_subset hv'b5 (singleton_subset_iff.mpr hb6v'))
    (by rw [card_pair hb6_ne5.symm, hv'c2])).symm
  obtain ⟨b6', hb6'er, hb6'ne⟩ := exists_mem_ne (by rw [card_erase_of_mem hb5B, hB3]; omega : 1 < (B0.erase b5).card) b6
  have hb6'B := mem_of_mem_erase hb6'er
  have hb6'_6 : C.bSc b6' = 6 := hall6 b6' hb6'er
  have hB0_3 : B0 = {b5, b6, b6'} := (eq_of_subset_of_card_le
    (insert_subset hb5B (insert_subset hb6B (singleton_subset_iff.mpr hb6'B)))
    (by rw [card_insert_of_notMem (by simp [hb6_ne5.symm, (mem_erase.mp hb6'er).1.symm]), card_pair hb6'ne.symm, hB3])).symm
  have hb6_8 : C.load b6 = 8 := by
    have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hvP, hvS.symm ▸ hb6B⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'P, hb6v'⟩)) : ({v, v'} : Finset (Fin 13)) ⊆ C.A b6)
    rw [card_pair hv'ne.symm] at h2; have := C.load_le8 b6; dsimp only [load, A] at h2 this ⊢; omega
  have hv'b6_1 : C.hit6 v' b6 = 1 := by
    by_contra hn; have h0 : C.hit6 v' b6 = 0 := by have := C.hhit_01 v' b6; omega
    exact hb6_ne5 (C.zero_hit_eq_of_q4 v' hv'P hv'q1 hb6v' h0 hv'b5 hv'h0)
  have hv'_cb : C.colB v' = some b6' := by
    cases hcb : C.colB v' with
    | none => exfalso; have := (C.hcolB_none.2 v' hv'P (C.hOut_d1 v' hv'O) hcb).2; omega
    | some cb =>
      have hcb6 : C.bSc cb = 6 := (C.hcolB_some v' hv'P cb hcb).2.2.mp hv'q1
      have hcb_f : cb ∈ C.forb6 v' := by rw [C.hforb_eq v' hv'P, hcb]; simp
      have hcb_neb6 : cb ≠ b6 := fun e => disjoint_left.mp (C.hSch_disj v') hb6v' (e ▸ hcb_f)
      have hcb_eq : cb = b6' := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 hb6'ne.symm hb6_6 hb6'_6 hcb_neb6 hne; omega
      exact hcb_eq ▸ rfl
  have hb6'_fv' : b6' ∈ C.forb6 v' := by rw [C.hforb_eq v' hv'P, hv'_cb]; simp
  obtain ⟨hHv'_2, _⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'b5 hv'h0
  have hHv'_sub : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' ⊆ (univ \ B0) ∩ S8 := fun x hx => by
    have hx_hit : C.hit6 v' x = 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hx_nf : x ∉ C.forb6 v' := (C.hhit_dT v' x hx_hit).2
    have hxnB : x ∉ B0 := fun hxB => by
      rw [hB0_3] at hxB; rcases mem_insert.mp hxB with rfl | h1; exact (mem_sdiff.mp hx).2 hv'b5
      rcases mem_insert.mp h1 with rfl | h2; exact (mem_sdiff.mp hx).2 hb6v'
      exact hx_nf (mem_singleton.mp h2 ▸ hb6'_fv')
    have hle := C.hS6 v' hv'O v hvo hv'ne b6 hb6v' (hvS.symm ▸ hb6B) x (mem_sdiff.mp hx).2 (hvS.symm ▸ hxnB) hx_nf (by omega)
    have h8 := C.load_le8 x
    have hx8 : C.load x = 8 := by dsimp only [load, A] at hb6_8 h8 ⊢; omega
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxnB⟩, mem_filter.mpr ⟨mem_univ x, hx8⟩⟩
  obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < ((univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v').card)
  have hh1_nB := (mem_sdiff.mp (mem_inter.mp (hHv'_sub hh1)).1).2
  have hh2_nB := (mem_sdiff.mp (mem_inter.mp (hHv'_sub hh2)).1).2
  have hh1_8 : C.load h1 = 8 := (mem_filter.mp (mem_inter.mp (hHv'_sub hh1)).2).2
  have hh2_8 : C.load h2 = 8 := (mem_filter.mp (mem_inter.mp (hHv'_sub hh2)).2).2
  have hUc3 : (univ \ B0).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hB3]
  have hrem1 : ((univ \ B0) \ {h1, h2}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset (mem_sdiff.mpr ⟨mem_univ h1, hh1_nB⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ h2, hh2_nB⟩))),
      hUc3, card_pair hh12]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hrem1
  have hzm := mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)
  have hz_nB : z ∉ B0 := (mem_sdiff.mp hzm.1).2
  have hz_ne1 : z ≠ h1 := fun e => hzm.2 (e ▸ mem_insert_self _ _)
  have hz_ne2 : z ≠ h2 := fun e => hzm.2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have hUc_eq : univ \ B0 = {h1, h2, z} := (eq_of_subset_of_card_le
    (insert_subset (mem_sdiff.mpr ⟨mem_univ h1, hh1_nB⟩) (insert_subset (mem_sdiff.mpr ⟨mem_univ h2, hh2_nB⟩) (singleton_subset_iff.mpr hzm.1)))
    (by rw [card_insert_of_notMem (by simp [hh12, hz_ne1.symm]), card_pair hz_ne2.symm, hUc3])).symm
  have hv'_col : C.colOf v' = z := by
    have hf := C.hforb_eq v' hv'P; rw [hv'_cb] at hf; dsimp only at hf
    have hcol_f : C.colOf v' ∈ C.forb6 v' := hf ▸ mem_insert_self _ _
    have hcol_nB : C.colOf v' ∉ B0 := fun hB => by
      rw [hB0_3] at hB; rcases mem_insert.mp hB with h | h1'
      · exact disjoint_left.mp (C.hSch_disj v') (h ▸ hv'b5) hcol_f
      · rcases mem_insert.mp h1' with h | h2'
        · exact disjoint_left.mp (C.hSch_disj v') (h ▸ hb6v') hcol_f
        · exact (C.hcolB_some v' hv'P b6' hv'_cb).2.1 (mem_singleton.mp h2').symm
    have hm : C.colOf v' ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcol_nB⟩
    rcases mem_insert.mp hm with h | h1'
    · exact absurd hcol_f (C.hhit_dT v' h1 (mem_filter.mp (mem_sdiff.mp hh1).1).2 |>.2 |> (h.symm ▸ ·))
    · rcases mem_insert.mp h1' with h | h2'
      · exact absurd hcol_f (C.hhit_dT v' h2 (mem_filter.mp (mem_sdiff.mp hh2).1).2 |>.2 |> (h.symm ▸ ·))
      · exact mem_singleton.mp h2'
  have hHv_sub : (univ.filter fun y => C.hit6 v y = 1) ⊆ (univ \ B0) ∩ S8 := fun y hy => by
    have hynB : y ∉ B0 := fun hyB => by have := hvh0 y hyB; have := (mem_filter.mp hy).2; omega
    have hle := C.hS1 v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b6 (hvS.symm ▸ hb6B) (hvh0 b6 hb6B)
      y (hvS.symm ▸ hynB) (mem_filter.mp hy).2
    have h8 := C.load_le8 y
    have hy8 : C.load y = 8 := by dsimp only [load, A] at hb6_8 h8 ⊢; omega
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, hynB⟩, mem_filter.mpr ⟨mem_univ y, hy8⟩⟩
  have hHv_2 : 2 ≤ (univ.filter fun y => C.hit6 v y = 1).card := by
    have := C.hhit_lb v hvP; rw [C.hOut_d1 v hvo, hvq0] at this; omega
  by_cases hz_hv : C.hit6 v z = 1
  · -- z ∈ hit v => load z = 8 => {b6, h1, h2, z} ⊆ S8 (size 4), univ \ S8 ⊆ {b5, b6'} ⊆ U (all ≥ 7), contradicts S8_ge4_imp_dT0_and_lo7!
    have hz8 : C.load z = 8 := (mem_filter.mp (mem_inter.mp (hHv_sub (mem_filter.mpr ⟨mem_univ z, hz_hv⟩))).2).2
    have hS8_4 : 4 ≤ S8.card := by
      have hsub : ({b6, h1, h2, z} : Finset (Fin 6)) ⊆ S8 :=
        insert_subset (mem_filter.mpr ⟨mem_univ b6, hb6_8⟩)
          (insert_subset (mem_filter.mpr ⟨mem_univ h1, hh1_8⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ h2, hh2_8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ z, hz8⟩))))
      have hne1 : b6 ≠ h1 := fun e => hh1_nB (e ▸ hb6B)
      have hne2 : b6 ≠ h2 := fun e => hh2_nB (e ▸ hb6B)
      have hne3 : b6 ≠ z := fun e => hz_nB (e ▸ hb6B)
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hne1, hne2, hne3]), card_insert_of_notMem (by simp [hh12, hz_ne1.symm]), card_pair hz_ne2.symm] at this
      exact this
    obtain ⟨_, _, _, c_lo, _, _, hlo6, _, hS8_eq⟩ := C.S8_ge4_imp_dT0_and_lo7 (by omega) (hall_pos_of_S8 hS8_4).2 hS8_4
    have hlo_U : c_lo ∈ U := by
      rw [← hB0_U]; by_contra hn
      have hm : c_lo ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ c_lo, hn⟩
      rcases mem_insert.mp hm with rfl | h1'; omega
      rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2'] at hlo6; omega
    have := hU_ge7 c_lo hlo_U; omega
  · -- z ∉ hit v => hit v = {h1, h2}, so colOf v = z (BOTH v and v' have colOf = z!)!
    have hHv_eq : univ.filter (fun y => C.hit6 v y = 1) = {h1, h2} := by
      have hsub : univ.filter (fun y => C.hit6 v y = 1) ⊆ {h1, h2} := fun y hy => by
        have hm : y ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ (mem_inter.mp (hHv_sub hy)).1
        rcases mem_insert.mp hm with rfl | h1'; exact mem_insert_self _ _
        rcases mem_insert.mp h1' with rfl | h2'; exact mem_insert_of_mem (mem_singleton_self _)
        exfalso; exact hz_hv (mem_singleton.mp h2' ▸ (mem_filter.mp hy).2)
      exact eq_of_subset_of_card_le hsub (by rw [card_pair hh12]; exact hHv_2)
    have hv_col : C.colOf v = z := by
      have hcol_f : C.colOf v ∈ C.forb6 v := by rw [C.hforb_eq v hvP]; cases C.colB v <;> simp
      have hcol_nB : C.colOf v ∉ B0 := fun hB => disjoint_left.mp (C.hSch_disj v) (hvS.symm ▸ hB) hcol_f
      have hm : C.colOf v ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ _, hcol_nB⟩
      rcases mem_insert.mp hm with h | h1'
      · exfalso; have hh : C.hit6 v h1 = 1 := (mem_filter.mp (hHv_eq.symm ▸ mem_insert_self _ _ : h1 ∈ univ.filter fun y => C.hit6 v y = 1)).2
        exact (C.hhit_dT v h1 hh).2 (h ▸ hcol_f)
      · rcases mem_insert.mp h1' with h | h2'
        · exfalso; have hh : C.hit6 v h2 = 1 := (mem_filter.mp (hHv_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : h2 ∈ univ.filter fun y => C.hit6 v y = 1)).2
          exact (C.hhit_dT v h2 hh).2 (h ▸ hcol_f)
        · exact mem_singleton.mp h2'
    by_cases h4_ex : C.load b5 = 8 ∨ C.load b6' = 8
    · obtain ⟨u8, hu8B, hu8_ne, hu8_8⟩ : ∃ u8 ∈ B0, u8 ≠ b6 ∧ C.load u8 = 8 := by
        rcases h4_ex with h5 | h6'
        · exact ⟨b5, hb5B, hb6_ne5.symm, h5⟩
        · exact ⟨b6', hb6'B, hb6'ne, h6'⟩
      have hS8_4 : 4 ≤ S8.card := by
        have hsub : ({u8, b6, h1, h2} : Finset (Fin 6)) ⊆ S8 :=
          insert_subset (mem_filter.mpr ⟨mem_univ u8, hu8_8⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ b6, hb6_8⟩)
              (insert_subset (mem_filter.mpr ⟨mem_univ h1, hh1_8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ h2, hh2_8⟩))))
        have h1' : u8 ≠ h1 := fun e => hh1_nB (e ▸ hu8B); have h2' : u8 ≠ h2 := fun e => hh2_nB (e ▸ hu8B)
        have h3' : b6 ≠ h1 := fun e => hh1_nB (e ▸ hb6B); have h4' : b6 ≠ h2 := fun e => hh2_nB (e ▸ hb6B)
        have := card_le_card hsub
        rw [card_insert_of_notMem (by simp [hu8_ne, h1', h2']), card_insert_of_notMem (by simp [h3', h4']), card_pair hh12] at this
        exact this
      obtain ⟨hsd0, _, hsn3, c_lo, c_7, hlo7, hlo6, hc7_7, hS8_eq⟩ := C.S8_ge4_imp_dT0_and_lo7 (by omega) (hall_pos_of_S8 hS8_4).2 hS8_4
      change S8 = univ \ {c_lo, c_7} at hS8_eq
      have hlo_z : c_lo = z := by
        have hlo_nB : c_lo ∉ B0 := fun h => by have := hU_ge7 c_lo (hB0_U ▸ h); omega
        have hm : c_lo ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ c_lo, hlo_nB⟩
        rcases mem_insert.mp hm with rfl | h1'; omega
        rcases mem_insert.mp h1' with rfl | h2'; omega; exact mem_singleton.mp h2'
      rw [hlo_z] at hlo7 hlo6 hS8_eq
      have hz_b5 : C.bSc z = 5 := hout5 z hz_nB
      by_cases hzs : z ∈ C.Sch C.s
      · -- z ∈ Sch s => load z = 6, A z = {s}, ∑ load = 45, ∑ dT = 5, ∑ q4 = 2 => ∃ w ∈ P \ (Out ∪ {s}) with q4 w = 1 => colOf w = z, contradicting hstar_le2 z!
        have hz6 : C.load z = 6 := by have : 1 ≤ (C.A z).card := card_pos.mpr ⟨C.s, mem_filter.mpr ⟨C.hsP, hzs⟩⟩; dsimp only [load] at hlo6 ⊢; omega
        have hAz : C.A z = {C.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hzs⟩))
          (by have hc1 : (C.A z).card = 1 := by dsimp only [load] at hz6; omega
              change (C.A z).card ≤ ({C.s} : Finset (Fin 13)).card; rw [card_singleton, hc1])).symm
        have hSL45 : ∑ x : Fin 6, C.load x = 45 := by
          have hsp := sum_sdiff (subset_univ ({z, c_7} : Finset (Fin 6))) (f := C.load)
          have hS8c4 : S8.card = 4 := by rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
          have h4s : ∑ x ∈ univ \ ({z, c_7} : Finset (Fin 6)), C.load x = 32 := by
            rw [← hS8_eq, sum_congr rfl fun x hx => (mem_filter.mp hx).2, sum_const, smul_eq_mul, hS8c4]
          rw [sum_pair hlo7, hz6, hc7_7, h4s] at hsp; omega
        have hN := C.sum_need_eq; have hL := C.sum_load_eq
        have hsd5 : ∑ u ∈ C.P, C.dT u = 5 := by
          have hle : ∑ u ∈ C.P, C.dT u ≤ 5 := by
            have hsp := sum_erase_add C.P C.dT C.hsP; rw [hsd0, add_zero] at hsp; rw [← hsp]
            calc ∑ u ∈ C.P.erase C.s, C.dT u ≤ ∑ _u ∈ C.P.erase C.s, 1 := sum_le_sum fun u hu => C.hd1 u (mem_of_mem_erase hu)
              _ = 5 := by rw [sum_const, smul_eq_mul, card_erase_of_mem C.hsP, hP6, mul_one]
          have := (C.hP6 hP6).1; omega
        have hsq2 : ∑ u ∈ C.P, C.q4 u = 2 := by omega
        obtain ⟨w, hwP, hwne_v', hwq1⟩ : ∃ w ∈ C.P, w ≠ v' ∧ C.q4 w = 1 := by
          by_contra hall; push Not at hall
          have h1 : ∑ u ∈ C.P, C.q4 u = 1 := by
            have hsp := add_sum_erase C.P C.q4 hv'P
            have h0 : ∑ u ∈ C.P.erase v', C.q4 u = 0 := sum_eq_zero fun u hu => by
              have := C.hq_le u (mem_of_mem_erase hu); have := C.hd1 u (mem_of_mem_erase hu)
              have := hall u (mem_of_mem_erase hu) (mem_erase.mp hu).1; omega
            rw [hv'q1, h0, add_zero] at hsp; exact hsp.symm
          omega
        have hwno : w ∉ C.Out := fun h => by
          have hOp : C.Out = {v, v'} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv'O)) (by rw [card_pair hv'ne.symm, hO2])).symm
          rcases mem_insert.mp (hOp ▸ h) with rfl | h'; omega; exact hwne_v' (mem_singleton.mp h')
        have hwnes : w ≠ C.s := fun e => by have := C.hq_le C.s C.hsP; rw [e] at hwq1; omega
        obtain ⟨cw, hcw⟩ := card_pos.mp (by rw [C.hSch_card w]; exact (hall_pos_of_S8 hS8_4).2 w hwP : 0 < (C.Sch w).card)
        have hcw_nez : cw ≠ z := fun e => by
          have hwz : w ∈ C.A z := mem_filter.mpr ⟨hwP, e ▸ hcw⟩
          rw [hAz] at hwz; exact hwnes (mem_singleton.mp hwz)
        have hc7_B0 : c_7 ∈ B0 := by
          by_contra hn; have hm : c_7 ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ c_7, hn⟩
          rcases mem_insert.mp hm with rfl | h1'; omega
          rcases mem_insert.mp h1' with rfl | h2'; omega; exact hlo7 (mem_singleton.mp h2').symm
        have hcw_ne7 : cw ≠ c_7 := fun e => hwno ((C.bad0_mid_unique U (mem_filter.mp hc7_B0).2).1 hc7_7 (mem_filter.mpr ⟨hwP, e ▸ hcw⟩))
        have hcw8 : C.load cw = 8 := (mem_filter.mp (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ cw, by simp [hcw_nez, hcw_ne7]⟩ : cw ∈ S8)).2
        have hz_nw : z ∉ C.Sch w := fun h => hwnes (mem_singleton.mp (hAz ▸ mem_filter.mpr ⟨hwP, h⟩))
        have hz_fw : z ∈ C.forb6 w := by
          by_contra hnf; have hle := C.hS0 w hwP cw hcw z hz_nw hnf; dsimp only [load, A] at hcw8 hz6; omega
        have hw_col : C.colOf w = z := by
          rw [C.hforb_eq w hwP] at hz_fw
          cases hcb : C.colB w with
          | none => rw [hcb] at hz_fw; exact (mem_singleton.mp hz_fw).symm
          | some cb =>
            rw [hcb] at hz_fw; dsimp only at hz_fw
            have hcb6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
            exact ((mem_insert.mp hz_fw).resolve_right (fun h => by rw [← mem_singleton.mp h] at hcb6; omega)).symm
        have h3sub : ({v, v', w} : Finset (Fin 13)) ⊆ C.P.filter fun u => C.colOf u = z :=
          insert_subset (mem_filter.mpr ⟨hvP, hv_col⟩) (insert_subset (mem_filter.mpr ⟨hv'P, hv'_col⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hwP, hw_col⟩)))
        have hvw : v ≠ w := fun e => hwno (e ▸ hvo)
        have := (card_le_card h3sub).trans (C.hstar_le2 z)
        rw [card_insert_of_notMem (by simp [hv'ne.symm, hvw]), card_pair hwne_v'.symm] at this; omega
      · -- z ∉ Sch s => z ∈ forb6 s (hS0 from some c8 ∈ Sch s ∩ S8) => colOf s = z, contradicting hstar_le2 z!
        obtain ⟨c8, hc8⟩ := card_pos.mp (by
          have hsd := card_sdiff_add_card_inter (C.Sch C.s) S8
          have hle : (C.Sch C.s \ S8).card ≤ 2 := (card_le_card fun x hx => by
            by_contra hn; exact (mem_sdiff.mp hx).2 (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, hn⟩)).trans (by rw [card_pair hlo7])
          rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ S8).card)
        have hc8_8 := (mem_filter.mp (mem_inter.mp hc8).2).2
        have hz_fs : z ∈ C.forb6 C.s := by
          by_contra hnf; have hle := C.hS0 C.s C.hsP c8 (mem_inter.mp hc8).1 z hzs hnf; dsimp only [load, A] at hc8_8 hlo6; omega
        have hs_col : C.colOf C.s = z := by
          rw [C.hforb_eq C.s C.hsP] at hz_fs
          cases hcb : C.colB C.s with
          | none => rw [hcb] at hz_fs; exact (mem_singleton.mp hz_fs).symm
          | some cb => exfalso; have := (C.hcolB_some C.s C.hsP cb hcb).1; omega
        have h3sub : ({v, v', C.s} : Finset (Fin 13)) ⊆ C.P.filter fun u => C.colOf u = z :=
          insert_subset (mem_filter.mpr ⟨hvP, hv_col⟩) (insert_subset (mem_filter.mpr ⟨hv'P, hv'_col⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hs_col⟩)))
        have hvs : v ≠ C.s := fun e => C.s_notMem_Out (e ▸ hvo)
        have hv's : v' ≠ C.s := fun e => C.s_notMem_Out (e ▸ hv'O)
        have := (card_le_card h3sub).trans (C.hstar_le2 z)
        rw [card_insert_of_notMem (by simp [hv'ne.symm, hvs]), card_pair hv's] at this; omega
    · -- load b5 = 7 ∧ load b6' = 7 => A c ⊆ Out for ALL c ∈ U!
      push Not at h4_ex
      have hb5_7 : C.load b5 = 7 := by have := hU_ge7 b5 (hB0_U ▸ hb5B); have := C.load_le8 b5; omega
      have hb6'_7 : C.load b6' = 7 := by have := hU_ge7 b6' (hB0_U ▸ hb6'B); have := C.load_le8 b6'; omega
      have hall_Out : ∀ c ∈ B0, C.A c ⊆ C.Out := fun c hc => by
        rw [hB0_3] at hc; rcases mem_insert.mp hc with rfl | h1'
        · exact (C.bad0_mid_unique U (mem_filter.mp hb5B).2).1 hb5_7
        · rcases mem_insert.mp h1' with hcb6 | h2'
          · rw [hcb6]
            have h2 : ({v, v'} : Finset (Fin 13)) ⊆ C.A b6 :=
              insert_subset (mem_filter.mpr ⟨hvP, hvS.symm ▸ hb6B⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'P, hb6v'⟩))
            have hEq : C.A b6 = {v, v'} := (eq_of_subset_of_card_le h2 (by rw [card_pair hv'ne.symm]; dsimp only [load] at hb6_8; omega)).symm
            rw [hEq]; exact insert_subset hvo (singleton_subset_iff.mpr hv'O)
          · rw [mem_singleton.mp h2']; exact (C.bad0_mid_unique U (mem_filter.mp hb6'B).2).1 hb6'_7
      have hh1_b5 : C.bSc h1 = 5 := hout5 h1 hh1_nB
      have hAh1_3 : (C.A h1).card = 3 := by dsimp only [load] at hh1_8; omega
      obtain ⟨w, hwA⟩ := card_pos.mp (by omega : 0 < (C.A h1).card)
      have hwP := (mem_filter.mp hwA).1; have hwh1 := (mem_filter.mp hwA).2
      have hwno : w ∉ C.Out := fun ho => by
        have hOp : C.Out = {v, v'} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv'O)) (by rw [card_pair hv'ne.symm, hO2])).symm
        rcases mem_insert.mp (hOp ▸ ho) with rfl | h'
        · exact hh1_nB (hvS ▸ hwh1)
        · exact hh1_nB (hB0_U.symm ▸ hv'sub (mem_singleton.mp h' ▸ hwh1))
      have hB0_sub_fw : B0 ⊆ C.forb6 w := fun c hc => by
        have hc_nw : c ∉ C.Sch w := fun h => hwno (hall_Out c hc (mem_filter.mpr ⟨hwP, h⟩))
        exact (C.hS_out v hvo w (mem_sdiff.mpr ⟨hwP, hwno⟩) c (hvS.symm ▸ hc) (hvh0 c hc) h1 hwh1 (hvS.symm ▸ hh1_nB)
          (mem_filter.mp (hHv_eq.symm ▸ mem_insert_self _ _ : h1 ∈ univ.filter fun y => C.hit6 v y = 1)).2).resolve_left hc_nw
      have := (card_le_card hB0_sub_fw).trans (hforb_le2 w hwP); omega

set_option maxHeartbeats 2000000 in
private lemma u3_hex_mid (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (hS_ov2_s : ∀ v1 ∈ C.Out, ∀ v2 ∈ C.Out, v1 ≠ v2 →
      ∀ c1 ∈ C.Sch v1, c1 ∈ C.Sch v2 →
      ∀ c2 ∈ C.Sch C.s, c2 ∉ C.Sch v1 → c2 ∉ C.Sch v2 → c2 ∉ C.forb6 v1 →
      C.hit6 v1 c1 ≤ C.hit6 v1 c2 →
      c1 ∈ C.Sch C.s ∨ c1 ∈ C.forb6 C.s)
    (hB0_le2 : (U.filter fun c => C.Bad0 U c).card ≤ 2) :
    ∃ c8 ∈ U \ (U.filter fun c => C.Bad0 U c), (C.A c8 \ C.Out).Nonempty := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
  by_contra hall; push Not at hall
  have hsubOut : ∀ c ∈ U \ B0, C.A c ⊆ C.Out := fun c hc => sdiff_eq_empty_iff_subset.mp (hall c hc)
  obtain ⟨c8, hc8⟩ := card_pos.mp (by omega : 0 < (U \ B0).card)
  have hUB0_1 : (U \ B0).card = 1 := by
    by_contra hgt; obtain ⟨c9, hc9, hne⟩ := exists_mem_ne (by omega : 1 < (U \ B0).card) c8
    exact hno_two_Out c8 c9 hne.symm (hFull8_of_nB0 c8 hc8).1 (hFull8_of_nB0 c9 hc9).1 ⟨hsubOut c8 hc8, hsubOut c9 hc9⟩
  have hB0_2 : B0.card = 2 := by have := card_sdiff_of_subset hB0_sub; rw [hU3, hUB0_1] at this; omega
  have hc8_8 := (hFull8_of_nB0 c8 hc8).1
  have hc8_6 : C.bSc c8 = 6 := by have := (card_le_card (hsubOut c8 hc8)).trans C.hOut_le2; have := C.bSc_le6 c8; dsimp only [load] at hc8_8; omega
  have hO2 : C.Out.card = 2 := by
    have hc : (C.A c8).card = 2 := by dsimp only [load] at hc8_8; omega
    have := card_le_card (hsubOut c8 hc8); have := C.hOut_le2; omega
  have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
  have hAc8_Out : C.A c8 = C.Out := eq_of_subset_of_card_le (hsubOut c8 hc8) (by dsimp only [load] at hc8_8; omega)
  have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
    by_contra hno; push Not at hno
    have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
    have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
  obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
  obtain ⟨b5, hb5B, hb5_ne6⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
  have hc8_neb6 : c8 ≠ b6 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb6B)
  have hb5_nec8 : b5 ≠ c8 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb5B)
  have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hc8_neb6 hc8_6 hb6_6 hb5_nec8 hb5_ne6
  have hU_eq : U = {c8, b5, b6} := (eq_of_subset_of_card_le
    (insert_subset (mem_sdiff.mp hc8).1 (insert_subset (mem_filter.mp hb5B).1 (singleton_subset_iff.mpr (mem_filter.mp hb6B).1)))
    (by rw [card_insert_of_notMem (by simp [hb5_nec8.symm, hc8_neb6]), card_pair hb5_ne6, hU3])).symm
  have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
  have hb6_Bad := (mem_filter.mp hb6B).2; dsimp only [Bad0] at hb6_Bad; rw [if_pos hb6_6] at hb6_Bad
  obtain ⟨v, hvo, hvb6, hvb6_h0, hvsub, _⟩ := hb6_Bad
  have hvP := C.Out_sub_P hvo
  have hvc8 : c8 ∈ C.Sch v := by have : v ∈ C.A c8 := hAc8_Out.symm ▸ hvo; exact (mem_filter.mp this).2
  have hvb5 : b5 ∈ C.Sch v := (hb5_Bad.2 v hvo).1
  have hSv_eq : C.Sch v = U := (eq_of_subset_of_card_le (by rw [hU_eq]; exact insert_subset hvc8 (insert_subset hvb5 (singleton_subset_iff.mpr hvb6)))
    (by rw [C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hU3]; omega)).symm
  have hvq0 : C.q4 v = 0 := by have := C.hSch_card v; rw [hSv_eq, hU3, C.hneed v, if_pos hvP, if_pos hvo] at this; omega
  obtain ⟨v', hv'O, hv'ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v
  have hv'P := C.Out_sub_P hv'O
  have hv'q1 : C.q4 v' = 1 := by
    by_contra hne; have hq0 : C.q4 v' = 0 := by have := C.hq_le v' hv'P; have := C.hOut_d1 v' hv'O; omega
    have hsub : ({v, v'} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
      insert_subset (mem_filter.mpr ⟨hvo, hvq0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'O, hq0⟩))
    have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv'ne.symm] at this; omega
  have hv'c8 : c8 ∈ C.Sch v' := by have : v' ∈ C.A c8 := hAc8_Out.symm ▸ hv'O; exact (mem_filter.mp this).2
  have hv'b5 : b5 ∈ C.Sch v' := (hb5_Bad.2 v' hv'O).1
  have hSv'_eq : C.Sch v' = {c8, b5} := (eq_of_subset_of_card_le (insert_subset hv'c8 (singleton_subset_iff.mpr hv'b5))
    (by rw [card_pair hb5_nec8.symm, C.hSch_card v', C.hneed v', if_pos hv'P, if_pos hv'O, hv'q1])).symm
  have hv'c8_1 : C.hit6 v' c8 = 1 := by
    by_contra hn; have h0 : C.hit6 v' c8 = 0 := by have := C.hhit_01 v' c8; omega
    exact hb5_nec8.symm (C.zero_hit_eq_of_q4 v' hv'P hv'q1 hv'c8 h0 hv'b5 (hb5_Bad.2 v' hv'O).2.1)
  have hv'_cb : C.colB v' = some b6 := by
    cases hcb : C.colB v' with
    | none => exfalso; have := (C.hcolB_none.2 v' hv'P (C.hOut_d1 v' hv'O) hcb).2; omega
    | some cb =>
      have hcb6 := (C.hcolB_some v' hv'P cb hcb).2.2.mp hv'q1
      have hne : cb ≠ c8 := fun e => disjoint_left.mp (C.hSch_disj v') hv'c8 (by rw [C.hforb_eq v' hv'P, hcb, e]; simp)
      have heq : cb = b6 := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 hc8_neb6 hc8_6 hb6_6 hne hne'; omega
      exact heq ▸ rfl
  have hb6_fv' : b6 ∈ C.forb6 v' := by rw [C.hforb_eq v' hv'P, hv'_cb]; simp
  obtain ⟨hHv'_2, _⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'b5 (hb5_Bad.2 v' hv'O).2.1
  have hHv'_sub : (univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v' ⊆ (univ \ U) ∩ S8 := fun x hx => by
    have hx_hit : C.hit6 v' x = 1 := (mem_filter.mp (mem_sdiff.mp hx).1).2
    have hx_nf : x ∉ C.forb6 v' := (C.hhit_dT v' x hx_hit).2
    have hxnU : x ∉ U := fun hxU => by
      rw [hU_eq] at hxU; rcases mem_insert.mp hxU with rfl | h1; exact (mem_sdiff.mp hx).2 hv'c8
      rcases mem_insert.mp h1 with rfl | h2; exact (mem_sdiff.mp hx).2 hv'b5
      exact hx_nf (mem_singleton.mp h2 ▸ hb6_fv')
    have hle := C.hS6 v' hv'O v hvo hv'ne c8 hv'c8 hvc8 x (mem_sdiff.mp hx).2 (hSv_eq.symm ▸ hxnU) hx_nf (by omega)
    have h8 := C.load_le8 x
    have hx8 : C.load x = 8 := by dsimp only [load, A] at hc8_8 h8 ⊢; omega
    exact mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxnU⟩, mem_filter.mpr ⟨mem_univ x, hx8⟩⟩
  obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < ((univ.filter fun x => C.hit6 v' x = 1) \ C.Sch v').card)
  have hh1_nU := (mem_sdiff.mp (mem_inter.mp (hHv'_sub hh1)).1).2; have hh2_nU := (mem_sdiff.mp (mem_inter.mp (hHv'_sub hh2)).1).2
  have hh1_8 : C.load h1 = 8 := (mem_filter.mp (mem_inter.mp (hHv'_sub hh1)).2).2
  have hh2_8 : C.load h2 = 8 := (mem_filter.mp (mem_inter.mp (hHv'_sub hh2)).2).2
  have hUc3 : (univ \ U).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU3]
  have hrem1 : ((univ \ U) \ {h1, h2}).card = 1 := by
    rw [card_sdiff_of_subset (insert_subset (mem_sdiff.mpr ⟨mem_univ h1, hh1_nU⟩) (singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_univ h2, hh2_nU⟩))),
      hUc3, card_pair hh12]
  obtain ⟨z, hz_eq⟩ := card_eq_one.mp hrem1
  have hzm := mem_sdiff.mp (hz_eq ▸ mem_singleton_self z)
  have hz_nU : z ∉ U := (mem_sdiff.mp hzm.1).2
  have hz_ne1 : z ≠ h1 := fun e => hzm.2 (e ▸ mem_insert_self _ _)
  have hz_ne2 : z ≠ h2 := fun e => hzm.2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have hUc_eq : univ \ U = {h1, h2, z} := (eq_of_subset_of_card_le
    (insert_subset (mem_sdiff.mpr ⟨mem_univ h1, hh1_nU⟩) (insert_subset (mem_sdiff.mpr ⟨mem_univ h2, hh2_nU⟩) (singleton_subset_iff.mpr hzm.1)))
    (by rw [card_insert_of_notMem (by simp [hh12, hz_ne1.symm]), card_pair hz_ne2.symm, hUc3])).symm
  have hUc_b5 : ∀ x ∈ univ \ U, C.bSc x = 5 := fun x hx =>
    C.bSc_eq5_of_ne_two_b6 hc8_neb6 hc8_6 hb6_6 (fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_sdiff.mp hc8).1)) (fun e => (mem_sdiff.mp hx).2 (e ▸ (mem_filter.mp hb6B).1))
  have hvc8_1 : C.hit6 v c8 = 1 := by
    by_contra hn; have h0 : C.hit6 v c8 = 0 := by have := C.hhit_01 v c8; omega
    apply (mem_sdiff.mp hc8).2; refine mem_filter.mpr ⟨(mem_sdiff.mp hc8).1, ?_⟩
    dsimp only [Bad0]; rw [if_pos hc8_6]; exact ⟨v, hvo, hvc8, h0, hSv_eq ▸ subset_rfl, fun h => by omega⟩
  obtain ⟨y, hy⟩ := card_pos.mp (by
    have hhlb := C.hhit_lb v hvP; rw [C.hOut_d1 v hvo, hvq0] at hhlb
    have hsd := card_sdiff_add_card_inter (univ.filter fun x => C.hit6 v x = 1) U
    have hi1 : ((univ.filter fun x => C.hit6 v x = 1) ∩ U).card ≤ 1 := by
      have hsub : (univ.filter fun x => C.hit6 v x = 1) ∩ U ⊆ {c8} := fun x hx => by
        have := (mem_inter.mp hx).2; rw [hU_eq] at this
        rcases mem_insert.mp this with rfl | h1'; exact mem_singleton_self _
        rcases mem_insert.mp h1' with rfl | h2'; exfalso; have := (hb5_Bad.2 v hvo).2.1; have := (mem_filter.mp (mem_inter.mp hx).1).2; omega
        exfalso; rw [mem_singleton.mp h2'] at hx; have := (mem_filter.mp (mem_inter.mp hx).1).2; omega
      exact (card_le_card hsub).trans (by simp)
    omega : 0 < ((univ.filter fun x => C.hit6 v x = 1) \ U).card)
  have hy_hit : C.hit6 v y = 1 := (mem_filter.mp (mem_sdiff.mp hy).1).2
  have hy_nU : y ∉ U := (mem_sdiff.mp hy).2
  by_cases h4_ex : C.load b5 = 8 ∨ C.load b6 = 8
  · -- 4 ≤ S8.card => S8_ge4_imp_dT0_and_lo7 => dT s = 0, univ \ S8 = {z, c_7}, load z ≤ 6!
    obtain ⟨u8, hu8B, hu8_ne, hu8_8⟩ : ∃ u8 ∈ B0, u8 ≠ c8 ∧ C.load u8 = 8 := by
      rcases h4_ex with h5 | h6; exact ⟨b5, hb5B, hb5_nec8, h5⟩; exact ⟨b6, hb6B, hc8_neb6.symm, h6⟩
    have hS8_4 : 4 ≤ S8.card := by
      have hsub : ({u8, c8, h1, h2} : Finset (Fin 6)) ⊆ S8 :=
        insert_subset (mem_filter.mpr ⟨mem_univ u8, hu8_8⟩)
          (insert_subset (mem_filter.mpr ⟨mem_univ c8, hc8_8⟩)
            (insert_subset (mem_filter.mpr ⟨mem_univ h1, hh1_8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ h2, hh2_8⟩))))
      have h1' : u8 ≠ h1 := fun e => hh1_nU (e ▸ (mem_filter.mp hu8B).1); have h2' : u8 ≠ h2 := fun e => hh2_nU (e ▸ (mem_filter.mp hu8B).1)
      have h3' : c8 ≠ h1 := fun e => hh1_nU (e ▸ (mem_sdiff.mp hc8).1); have h4' : c8 ≠ h2 := fun e => hh2_nU (e ▸ (mem_sdiff.mp hc8).1)
      have := card_le_card hsub
      rw [card_insert_of_notMem (by simp [hu8_ne, h1', h2']), card_insert_of_notMem (by simp [h3', h4']), card_pair hh12] at this
      exact this
    obtain ⟨hsd0, hfs1, hsn3, c_lo, c_7, hlo7, hlo6, hc7_7, hS8_eq⟩ := C.S8_ge4_imp_dT0_and_lo7 (by omega) (hall_pos_of_S8 hS8_4).2 hS8_4
    change S8 = univ \ {c_lo, c_7} at hS8_eq
    have hlo_z : c_lo = z := by
      have hlo_nU : c_lo ∉ U := fun h => by have := hU_ge7 c_lo h; omega
      have hm : c_lo ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ c_lo, hlo_nU⟩
      rcases mem_insert.mp hm with rfl | h1'; omega
      rcases mem_insert.mp h1' with rfl | h2'; omega; exact mem_singleton.mp h2'
    rw [hlo_z] at hlo7 hlo6 hS8_eq
    have hc7B : c_7 ∈ B0 := by
      by_contra hn
      have hc7_nU : c_7 ∉ U := fun hU => by rw [hU_eq] at hU; rcases mem_insert.mp hU with rfl | h1'; omega; exact hn (by rcases mem_insert.mp h1' with rfl | h2'; exact hb5B; rw [mem_singleton.mp h2']; exact hb6B)
      have hm : c_7 ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ c_7, hc7_nU⟩
      rcases mem_insert.mp hm with rfl | h1'; omega
      rcases mem_insert.mp h1' with rfl | h2'; omega; exact hlo7 (mem_singleton.mp h2').symm
    have hSs_sub : C.Sch C.s ⊆ {h1, h2, z, u8} := fun x hx => by
      by_cases hxU : x ∈ U
      · rw [hU_eq] at hxU; rcases mem_insert.mp hxU with hxc8' | h1'
        · rw [hxc8'] at hx; exact absurd (mem_filter.mpr ⟨C.hsP, hx⟩) (hFull8_of_nB0 c8 hc8).2.1
        · have hxB : x ∈ B0 := by rcases mem_insert.mp h1' with rfl | h2'; exact hb5B; rw [mem_singleton.mp h2']; exact hb6B
          have hxne7 : x ≠ c_7 := fun e => C.s_notMem_Out ((C.bad0_mid_unique U (mem_filter.mp hc7B).2).1 hc7_7 (mem_filter.mpr ⟨C.hsP, e ▸ hx⟩))
          have hB0_pair : B0 = {u8, c_7} := (eq_of_subset_of_card_le (insert_subset hu8B (singleton_subset_iff.mpr hc7B))
            (by rw [card_pair (fun e => by rw [e] at hu8_8; omega), hB0_2])).symm
          have hxu8 : x = u8 := (mem_insert.mp (hB0_pair ▸ hxB)).resolve_right (fun e => hxne7 (mem_singleton.mp e))
          rw [hxu8]; simp
      · have hm : x ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxU⟩
        rcases mem_insert.mp hm with rfl | h1'; simp; rcases mem_insert.mp h1' with rfl | h2'; simp; rw [mem_singleton.mp h2']; simp
    obtain ⟨hi, hhi⟩ := card_pos.mp (by
      have hsd := card_sdiff_add_card_inter (C.Sch C.s) ({h1, h2} : Finset (Fin 6))
      have hle : (C.Sch C.s \ {h1, h2}).card ≤ 2 := (card_le_card fun x hx => by
        have hm := hSs_sub (mem_sdiff.mp hx).1
        rcases mem_insert.mp hm with rfl | h1'; exact absurd (mem_insert_self _ _) (mem_sdiff.mp hx).2
        rcases mem_insert.mp h1' with rfl | h2'; exact absurd (mem_insert_of_mem (mem_singleton_self _)) (mem_sdiff.mp hx).2
        exact h2').trans card_le_two
      rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ {h1, h2}).card)
    have hhi_s := (mem_inter.mp hhi).1
    have hhi_hv' : C.hit6 v' hi = 1 := by
      rcases mem_insert.mp (mem_inter.mp hhi).2 with rfl | h'; exact (mem_filter.mp (mem_sdiff.mp hh1).1).2
      rw [mem_singleton.mp h']; exact (mem_filter.mp (mem_sdiff.mp hh2).1).2
    have hhi_nSv' : hi ∉ C.Sch v' := by
      rcases mem_insert.mp (mem_inter.mp hhi).2 with rfl | h'; exact (mem_sdiff.mp hh1).2
      rw [mem_singleton.mp h']; exact (mem_sdiff.mp hh2).2
    have hhi_nSv : hi ∉ C.Sch v := by rw [hSv_eq]; rcases mem_insert.mp (mem_inter.mp hhi).2 with rfl | h'; exact hh1_nU; rw [mem_singleton.mp h']; exact hh2_nU
    have hc8_fs : c8 ∈ C.forb6 C.s :=
      (hS_ov2_s v' hv'O v hvo hv'ne c8 hv'c8 hvc8 hi hhi_s hhi_nSv' hhi_nSv (C.hhit_dT v' hi hhi_hv').2 (by omega)).resolve_left
        (fun h => (hFull8_of_nB0 c8 hc8).2.1 (mem_filter.mpr ⟨C.hsP, h⟩))
    by_cases hzs : z ∈ C.Sch C.s
    · by_cases hb5s : b5 ∈ C.Sch C.s
      · -- u8 = b5, c_7 = b6, A c8 = Out, A b5 = Out ∪ {s}, A b6 = {v}, A z = {s}!
        have hb5_u8 : b5 = u8 := by
          have hB0_pair : B0 = {u8, c_7} := (eq_of_subset_of_card_le (insert_subset hu8B (singleton_subset_iff.mpr hc7B))
            (by rw [card_pair (fun e => by rw [e] at hu8_8; omega), hB0_2])).symm
          exact (mem_insert.mp (hB0_pair ▸ hb5B)).resolve_right (fun e => by
            have e' := mem_singleton.mp e; rw [e'] at hb5s
            exact C.s_notMem_Out ((C.bad0_mid_unique U (mem_filter.mp hc7B).2).1 hc7_7 (mem_filter.mpr ⟨C.hsP, hb5s⟩)))
        have hb6_7 : b6 = c_7 := by
          have hB0_pair : B0 = {u8, c_7} := (eq_of_subset_of_card_le (insert_subset hu8B (singleton_subset_iff.mpr hc7B))
            (by rw [card_pair (fun e => by rw [e] at hu8_8; omega), hB0_2])).symm
          exact (mem_insert.mp (hB0_pair ▸ hb6B)).resolve_left (fun e => hb5_ne6 (hb5_u8.trans e.symm)) |> mem_singleton.mp
        have hz6 : C.load z = 6 := by
          have h1 := card_pos.mpr ⟨C.s, (mem_filter.mpr ⟨C.hsP, hzs⟩ : C.s ∈ C.A z)⟩
          have hb5z := hUc_b5 z hzm.1; dsimp only [load, A] at h1 hlo6 ⊢; omega
        have hAz : C.A z = {C.s} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨C.hsP, hzs⟩))
          (by have hc1 : (C.A z).card = 1 := by have := hUc_b5 z hzm.1; dsimp only [load] at hz6; omega
              change (C.A z).card ≤ ({C.s} : Finset (Fin 13)).card; rw [card_singleton, hc1])).symm
        have hy_nez : y ≠ z := fun e => by
          have hle := C.hS1 v hvP (fun e' => C.s_notMem_Out (e' ▸ hvo)) b6 hvb6 hvb6_h0 y (hSv_eq.symm ▸ hy_nU) hy_hit
          rw [e] at hle; rw [hb6_7] at hle; dsimp only [load, A] at hc7_7 hz6; omega
        have hy_8 : C.load y = 8 := by
          have hm : y ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩
          rcases mem_insert.mp hm with rfl | h1'; exact hh1_8
          rcases mem_insert.mp h1' with rfl | h2'; exact hh2_8; exact absurd (mem_singleton.mp h2') hy_nez
        have hAy_3 : (C.A y).card = 3 := by have := hUc_b5 y (mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩); dsimp only [load] at hy_8; omega
        obtain ⟨w, hwA, hwnes⟩ := exists_mem_ne (by omega : 1 < (C.A y).card) C.s
        have hwP := (mem_filter.mp hwA).1; have hwy := (mem_filter.mp hwA).2
        have hwno : w ∉ C.Out := fun ho => by
          have hOp : C.Out = {v, v'} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv'O)) (by rw [card_pair hv'ne.symm, hO2])).symm
          rcases mem_insert.mp (hOp ▸ ho) with rfl | h'; exact hy_nU (hSv_eq ▸ hwy)
          exact hy_nU ((hb5_Bad.2 v' hv'O).2.2.1 (mem_singleton.mp h' ▸ hwy))
        have hb5_nw : b5 ∉ C.Sch w := ((C.bad0_mid_unique U (mem_filter.mp hb5B).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hb5s⟩, C.s_notMem_Out⟩)).2 w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes
        have hb6_nw : b6 ∉ C.Sch w := fun h => hwno ((C.bad0_mid_unique U (mem_filter.mp hb6B).2).1 (hb6_7 ▸ hc7_7) (mem_filter.mpr ⟨hwP, h⟩))
        have hz_nw : z ∉ C.Sch w := fun h => hwnes (mem_singleton.mp (hAz ▸ mem_filter.mpr ⟨hwP, h⟩))
        have hb5_fw : b5 ∈ C.forb6 w := (C.hS_out v hvo w (mem_sdiff.mpr ⟨hwP, hwno⟩) b5 hvb5 (hb5_Bad.2 v hvo).2.1 y hwy (hSv_eq.symm ▸ hy_nU) hy_hit).resolve_left hb5_nw
        have hb6_fw : b6 ∈ C.forb6 w := (C.hS_out v hvo w (mem_sdiff.mpr ⟨hwP, hwno⟩) b6 hvb6 hvb6_h0 y hwy (hSv_eq.symm ▸ hy_nU) hy_hit).resolve_left hb6_nw
        have hz_fw : z ∈ C.forb6 w := by
          by_contra hnf; have hle := C.hS0 w hwP y hwy z hz_nw hnf; dsimp only [load, A] at hy_8 hz6; omega
        have h3le := (card_le_card (insert_subset hb5_fw (insert_subset hb6_fw (singleton_subset_iff.mpr hz_fw)))).trans (hforb_le2 w hwP)
        have hb5_nez : b5 ≠ z := fun e => hz_nU (e ▸ (mem_filter.mp hb5B).1)
        have hb6_nez : b6 ≠ z := fun e => hz_nU (e ▸ (mem_filter.mp hb6B).1)
        rw [card_insert_of_notMem (by simp [hb5_ne6, hb5_nez]), card_pair hb6_nez] at h3le; omega
      · -- b5 ∉ Sch s => hS_s on v' gives b5 ∈ forb6 s, contradicting c8 ∈ forb6 s (|forb6 s| = 1)!
        have hb5_fs : b5 ∈ C.forb6 C.s :=
          (C.hS_s v' hv'P (fun e => C.s_notMem_Out (e ▸ hv'O)) b5 hv'b5 (hb5_Bad.2 v' hv'O).2.1 hi hhi_s hhi_nSv' hhi_hv').resolve_left hb5s
        have := card_le_card (insert_subset hb5_fs (singleton_subset_iff.mpr hc8_fs)); rw [card_pair hb5_nec8, hfs1] at this; omega
    · -- z ∉ Sch s => z ∈ forb6 s (hS0 from hi of load 8 to z of load ≤ 6), contradicting c8 ∈ forb6 s!
      have hhi_8 : C.load hi = 8 := by rcases mem_insert.mp (mem_inter.mp hhi).2 with rfl | h'; exact hh1_8; rw [mem_singleton.mp h']; exact hh2_8
      have hz_fs : z ∈ C.forb6 C.s := by
        by_contra hnf; have hle := C.hS0 C.s C.hsP hi hhi_s z hzs hnf; dsimp only [load, A] at hhi_8 hlo6; omega
      have hc8_nez : c8 ≠ z := fun e => hz_nU (e ▸ (mem_sdiff.mp hc8).1)
      have := card_le_card (insert_subset hc8_fs (singleton_subset_iff.mpr hz_fs)); rw [card_pair hc8_nez, hfs1] at this; omega
  · -- load b5 = 7 ∧ load b6 = 7 => A c ⊆ Out for all c ∈ U!
    push Not at h4_ex
    have hb5_7 : C.load b5 = 7 := by have := hU_ge7 b5 (mem_filter.mp hb5B).1; have := C.load_le8 b5; omega
    have hb6_7 : C.load b6 = 7 := by have := hU_ge7 b6 (mem_filter.mp hb6B).1; have := C.load_le8 b6; omega
    have hAb5_Out := (C.bad0_mid_unique U (mem_filter.mp hb5B).2).1 hb5_7
    have hAb6_Out := (C.bad0_mid_unique U (mem_filter.mp hb6B).2).1 hb6_7
    have hy_ge7 : 7 ≤ C.load y := by
      have hle := C.hS1 v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b5 hvb5 (hb5_Bad.2 v hvo).2.1 y (hSv_eq.symm ▸ hy_nU) hy_hit
      dsimp only [load, A] at hb5_7 ⊢; omega
    have hAy_Out0 : ∀ w ∈ C.A y, w ∉ C.Out := fun w hw ho => by
      have hOp : C.Out = {v, v'} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv'O)) (by rw [card_pair hv'ne.symm, hO2])).symm
      rcases mem_insert.mp (hOp ▸ ho) with rfl | h'; exact hy_nU (hSv_eq ▸ (mem_filter.mp hw).2)
      exact hy_nU ((hb5_Bad.2 v' hv'O).2.2.1 (mem_singleton.mp h' ▸ (mem_filter.mp hw).2))
    have hAy_sub_pair : C.A y ⊆ C.P.filter fun w => b5 ∈ C.forb6 w ∧ b6 ∈ C.forb6 w := fun w hw => by
      have hwP := (mem_filter.mp hw).1; have hwy := (mem_filter.mp hw).2; have hwno := hAy_Out0 w hw
      have hb5_nw : b5 ∉ C.Sch w := fun h => hwno (hAb5_Out (mem_filter.mpr ⟨hwP, h⟩))
      have hb6_nw : b6 ∉ C.Sch w := fun h => hwno (hAb6_Out (mem_filter.mpr ⟨hwP, h⟩))
      exact mem_filter.mpr ⟨hwP,
        (C.hS_out v hvo w (mem_sdiff.mpr ⟨hwP, hwno⟩) b5 hvb5 (hb5_Bad.2 v hvo).2.1 y hwy (hSv_eq.symm ▸ hy_nU) hy_hit).resolve_left hb5_nw,
        (C.hS_out v hvo w (mem_sdiff.mpr ⟨hwP, hwno⟩) b6 hvb6 hvb6_h0 y hwy (hSv_eq.symm ▸ hy_nU) hy_hit).resolve_left hb6_nw⟩
    have hAy_le2 := (card_le_card hAy_sub_pair).trans (C.card_forb_pair_le2 hb5_ne6)
    have hy_b5 := hUc_b5 y (mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩)
    have hy_7 : C.load y = 7 := by dsimp only [load] at hy_ge7 ⊢; omega
    have hy_z : y = z := by
      have hm : y ∈ ({h1, h2, z} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩
      rcases mem_insert.mp hm with rfl | h1'; omega
      rcases mem_insert.mp h1' with rfl | h2'; omega; exact mem_singleton.mp h2'
    have hSL45 : ∑ x : Fin 6, C.load x = 45 := by
      have hsp := sum_sdiff (subset_univ U) (f := C.load)
      have hUs : ∑ x ∈ U, C.load x = 22 := by
        rw [hU_eq, sum_insert (by simp [hb5_nec8.symm, hc8_neb6]), sum_pair hb5_ne6, hc8_8, hb5_7, hb6_7]
        rfl
      have hUcs : ∑ x ∈ univ \ U, C.load x = 23 := by
        rw [hUc_eq, sum_insert (by simp [hh12, hz_ne1.symm]), sum_pair hz_ne2.symm, hh1_8, hh2_8, ← hy_z, hy_7]
        rfl
      omega
    have hsd0 : C.dT C.s = 0 := by
      by_contra hne
      have hs2 : C.need6 C.s ≤ 2 := by rw [C.hneed C.s, if_pos C.hsP, if_neg C.s_notMem_Out, if_pos rfl]; have := C.hd1 C.s C.hsP; have := C.hq_le C.s C.hsP; omega
      have := (C.need6_s_le2_sum_load hs2).2.1; omega
    obtain ⟨hfs1, hsn3⟩ := C.forb6_s_card1_of_dT0 hsd0
    have hSs_eq : C.Sch C.s = univ \ U := eq_of_subset_of_card_le
      (fun x hx => mem_sdiff.mpr ⟨mem_univ x, fun hxU => by
        rw [hU_eq] at hxU; rcases mem_insert.mp hxU with rfl | h1'; exact C.s_notMem_Out (hAc8_Out ▸ mem_filter.mpr ⟨C.hsP, hx⟩)
        rcases mem_insert.mp h1' with rfl | h2'; exact C.s_notMem_Out (hAb5_Out (mem_filter.mpr ⟨C.hsP, hx⟩))
        exact C.s_notMem_Out (hAb6_Out (mem_filter.mpr ⟨C.hsP, mem_singleton.mp h2' ▸ hx⟩))⟩)
      (by rw [C.hSch_card C.s, hsn3, hUc3])
    have hsy : y ∈ C.Sch C.s := hSs_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩
    have h2 := hAy_sub_pair (mem_filter.mpr ⟨C.hsP, hsy⟩)
    have := card_le_card (insert_subset (mem_filter.mp h2).2.1 (singleton_subset_iff.mpr (mem_filter.mp h2).2.2))
    rw [card_pair hb5_ne6, hfs1] at this; omega

set_option maxHeartbeats 4000000 in
private lemma u3_S8_ge4 (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (hB0_le2 : (U.filter fun c => C.Bad0 U c).card ≤ 2)
    (hex_mid : ∃ c8 ∈ U \ (U.filter fun c => C.Bad0 U c), (C.A c8 \ C.Out).Nonempty) :
    4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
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
    change _ ⊆ S8 at hsub8; have := card_le_card hsub8; omega
  obtain ⟨c8, hc8, w, hw⟩ := hex_mid
  have hFc := hFull8_of_nB0 c8 hc8
  have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
  have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
  have hwd := hmid_dT1 c8 hc8 w hw; have hwh0 := (hFc.2.2 w hw).1
  obtain ⟨x, hxSw, hxh1⟩ : ∃ x ∈ C.Sch w, C.hit6 w x = 1 := by
    by_contra hno; push Not at hno
    exact hno_clean_w c8 hc8 w hw (fun z hz => by have := C.hhit_01 w z; have := hno z hz; omega)
  have hxU := (hFc.2.2 w hw).2.1 hxSw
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
  by_cases hyU : y ∈ U \ B0
  · -- y ∈ U \ B0 => U = {c8, x, y}, B0 = {x}!
    have hB0_eq : B0 = {x} := by
      have hsub : U \ B0 ⊇ {c8, y} := insert_subset hc8 (singleton_subset_iff.mpr hyU)
      have h2 : 2 ≤ (U \ B0).card := by rw [← card_pair hyc8.symm]; exact card_le_card hsub
      have hB1 : B0.card = 1 := by
        have hsd := card_sdiff_of_subset hB0_sub; have hpos := card_pos.mpr ⟨x, hxB⟩; rw [hU3] at hsd; omega
      exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hxB) (by rw [card_singleton, hB1])).symm
    have hU_eq : U = {c8, x, y} := (eq_of_subset_of_card_le
      (insert_subset (mem_sdiff.mp hc8).1 (insert_subset hxU (singleton_subset_iff.mpr (mem_sdiff.mp hyU).1)))
      (by rw [card_insert_of_notMem (by simp [hxc8.symm, hyc8.symm]), card_pair hyx.symm, hU3])).symm
    have hkill_w' : ∀ c' ∈ U \ B0, ∀ w' ∈ C.A c' \ C.Out, w' ≠ w → False := fun c' hc' w' hw' hne => by
      have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
      apply hno_clean_w c' hc' w' hw'
      intro t htSw; have htU := ((hFull8_of_nB0 c' hc').2.2 w' hw').2.1 htSw
      have hntB : t ∉ B0 := fun htB =>
        ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 w'
          (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp (hB0_eq ▸ htB) ▸ htSw)
      exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, htSw⟩, hw'no⟩)).1
    have hAy_Out : C.A y ⊆ C.Out := by
      by_contra hns; obtain ⟨w', hw'⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
      exact hkill_w' y hyU w' hw' (fun e => (mem_sdiff.mp hy).2 (e ▸ (mem_filter.mp (mem_sdiff.mp hw').1).2))
    have hby6 : C.bSc y = 6 := by have := (card_le_card hAy_Out).trans C.hOut_le2; have := C.bSc_le6 y; dsimp only [load] at hy8; omega
    have hO2 : C.Out.card = 2 := by have hc : (C.A y).card = 2 := by dsimp only [load] at hy8; omega
                                    have := card_le_card hAy_Out; have := C.hOut_le2; omega
    have hAy_eq : C.A y = C.Out := eq_of_subset_of_card_le hAy_Out (by dsimp only [load] at hy8; omega)
    rcases C.hbSc_56 x with hx5 | hx6
    · -- bSc x = 5 => Out ⊆ A x; v1 ∈ Out (q4 = 1) has Sch v1 = {y, x}, hit6 v1 x = 0 => out_q1_hit_lb gives 2 colors in S8 \ {y, x}!
      have hx_Bad := (mem_filter.mp hxB).2; dsimp only [Bad0] at hx_Bad; rw [if_neg (by omega)] at hx_Bad
      obtain ⟨v1, hv1O, hv1q⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      have hv1y : y ∈ C.Sch v1 := by have : v1 ∈ C.A y := hAy_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
      have hv1x : x ∈ C.Sch v1 := (hx_Bad.2 v1 hv1O).1
      have hSv1_eq : C.Sch v1 = {y, x} := (eq_of_subset_of_card_le (insert_subset hv1y (singleton_subset_iff.mpr hv1x))
        (by rw [card_pair hyx, C.hSch_card v1, C.hneed v1, if_pos (C.Out_sub_P hv1O), if_pos hv1O, hv1q])).symm
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q hv1x (hx_Bad.2 v1 hv1O).2.1
      have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ S8 \ {y, x} := fun t ht =>
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, hSv1_eq ▸ (mem_sdiff.mp ht).2⟩
      have hle := card_le_card hsub
      have hyx_sub : ({y, x} : Finset (Fin 6)) ⊆ S8 := insert_subset (mem_filter.mpr ⟨mem_univ y, hy8⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ x, hx8⟩))
      rw [card_sdiff_of_subset hyx_sub, card_pair hyx] at hle; omega
    · -- bSc x = 6 => bSc c8 = 5 (|A c8| = 3), A c8 \ Out = {w} => Out ⊆ A c8!
      have hc8_5 : C.bSc c8 = 5 := C.bSc_eq5_of_ne_two_b6 hyx hby6 hx6 hyc8.symm hxc8.symm
      have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
      have hAc8_mid1 : (C.A c8 \ C.Out).card ≤ 1 := by
        by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A c8 \ C.Out).card) w
        exact hkill_w' c8 hc8 w' hw' hne
      have hOut_sub_Ac8 : C.Out ⊆ C.A c8 := by
        have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
        have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out))
        have hi2 : (C.A c8 ∩ C.Out).card = 2 := by omega
        exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
      have hx_Bad := (mem_filter.mp hxB).2; dsimp only [Bad0] at hx_Bad; rw [if_pos hx6] at hx_Bad
      obtain ⟨v0, hv0O, hv0x, _, _, _⟩ := hx_Bad
      have hv0P := C.Out_sub_P hv0O
      have hv0y : y ∈ C.Sch v0 := by have : v0 ∈ C.A y := hAy_eq.symm ▸ hv0O; exact (mem_filter.mp this).2
      have hv0c8 : c8 ∈ C.Sch v0 := (mem_filter.mp (hOut_sub_Ac8 hv0O)).2
      have hSv0_eq : C.Sch v0 = U := (eq_of_subset_of_card_le (by rw [hU_eq]; exact insert_subset hv0c8 (insert_subset hv0x (singleton_subset_iff.mpr hv0y)))
        (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hU3]; omega)).symm
      have hv0q0 : C.q4 v0 = 0 := by have := C.hSch_card v0; rw [hSv0_eq, hU3, C.hneed v0, if_pos hv0P, if_pos hv0O] at this; omega
      obtain ⟨v1, hv1O, hv1ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v0
      have hv1P := C.Out_sub_P hv1O
      have hv1q1 : C.q4 v1 = 1 := by
        by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
        have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
          insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
        have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
      have hv1y : y ∈ C.Sch v1 := by have : v1 ∈ C.A y := hAy_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
      have hv1c8 : c8 ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ac8 hv1O)).2
      have hSv1_eq : C.Sch v1 = {y, c8} := (eq_of_subset_of_card_le (insert_subset hv1y (singleton_subset_iff.mpr hv1c8))
        (by rw [card_pair hyc8, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
      have hv1_cb : C.colB v1 = some x := by
        cases hcb : C.colB v1 with
        | none => exfalso; have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
        | some cb =>
          have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
          have hne : cb ≠ y := fun e => disjoint_left.mp (C.hSch_disj v1) hv1y (by rw [C.hforb_eq v1 hv1P, hcb, e]; simp)
          have heq : cb = x := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 hyx hby6 hx6 hne hne'; omega
          exact heq ▸ rfl
      have hx_fv1 : x ∈ C.forb6 v1 := by rw [C.hforb_eq v1 hv1P, hv1_cb]; simp
      obtain ⟨t, ht⟩ := card_pos.mp (by
        have hhlb := C.hhit_lb v1 hv1P; rw [C.hOut_d1 v1 hv1O, hv1q1] at hhlb
        have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 v1 t = 1) (C.Sch v1)
        have hi2 : ((univ.filter fun t => C.hit6 v1 t = 1) ∩ C.Sch v1).card ≤ 2 := (card_le_card inter_subset_right).trans (by rw [hSv1_eq, card_pair hyc8])
        omega : 0 < ((univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1).card)
      have ht_hit : C.hit6 v1 t = 1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
      have ht_nf : t ∉ C.forb6 v1 := (C.hhit_dT v1 t ht_hit).2
      have ht_nU : t ∉ U := fun htU => by
        rw [hU_eq] at htU; rcases mem_insert.mp htU with rfl | h1; exact (mem_sdiff.mp ht).2 hv1c8
        rcases mem_insert.mp h1 with rfl | h2; exact ht_nf hx_fv1; exact (mem_sdiff.mp ht).2 (mem_singleton.mp h2 ▸ hv1y)
      have hle := C.hS6 v1 hv1O v0 hv0O hv1ne y hv1y hv0y t (mem_sdiff.mp ht).2 (hSv0_eq.symm ▸ ht_nU) ht_nf (by have := C.hhit_01 v1 y; omega)
      have h8 := C.load_le8 t
      have ht8 : C.load t = 8 := by dsimp only [load, A] at hy8 h8 ⊢; omega
      have ht_inS8 : t ∈ S8 := mem_filter.mpr ⟨mem_univ t, ht8⟩
      rw [hS8_eq] at ht_inS8
      exact ht_nU (hU_eq.symm ▸ ht_inS8)
  · -- y ∉ U \ B0 => U \ B0 = {c8} (since U \ B0 ⊆ S8 = {c8, x, y} and x ∈ B0, y ∉ U \ B0)!
    have hUB0_eq : U \ B0 = {c8} := eq_of_subset_of_card_le
      (fun t ht => by
        have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ hUB0_sub_S8 ht
        rcases mem_insert.mp hm with rfl | h1; exact mem_singleton_self _
        rcases mem_insert.mp h1 with rfl | h2; exact absurd hxB (mem_sdiff.mp ht).2
        exact absurd (mem_singleton.mp h2 ▸ ht) hyU)
      (by rw [card_singleton]; exact hUB0_pos)
    have hB0_2 : B0.card = 2 := by have := card_sdiff_of_subset hB0_sub; rw [hU3, hUB0_eq, card_singleton] at this; omega
    obtain ⟨z, hzB, hzx⟩ := exists_mem_ne (by omega : 1 < B0.card) x
    have hB0_eq : B0 = {x, z} := (eq_of_subset_of_card_le (insert_subset hxB (singleton_subset_iff.mpr hzB)) (by rw [card_pair hzx.symm, hB0_2])).symm
    have hU_eq : U = {c8, x, z} := (eq_of_subset_of_card_le
      (insert_subset (mem_sdiff.mp hc8).1 (insert_subset hxU (singleton_subset_iff.mpr (mem_filter.mp hzB).1)))
      (by have hc8_nez : c8 ≠ z := fun e => (mem_sdiff.mp hc8).2 (e ▸ hzB)
          rw [card_insert_of_notMem (by simp [hxc8.symm, hc8_nez]), card_pair hzx.symm, hU3])).symm
    by_cases hzy : z = y
    · -- z = y => S8 = U = {c8, x, z}!
      subst hzy
      have hS8_U : S8 = U := by rw [hS8_eq, hU_eq]
      have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
        by_contra hno; push Not at hno
        have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
        have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
      obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
      have hb6_Bad := (mem_filter.mp hb6B).2; dsimp only [Bad0] at hb6_Bad; rw [if_pos hb6_6] at hb6_Bad
      obtain ⟨v, hvo, hvb6, hvb6_h0, hvsub, _⟩ := hb6_Bad
      have hvP := C.Out_sub_P hvo
      have hb6_8 : C.load b6 = 8 := (mem_filter.mp (hS8_U.symm ▸ (mem_filter.mp hb6B).1 : b6 ∈ S8)).2
      have hHv_sub : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v ⊆ U \ C.Sch v := fun t ht =>
        mem_sdiff.mpr ⟨hS8_U ▸ mem_filter.mpr ⟨mem_univ t, by
          have hle := C.hS1 v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b6 hvb6 hvb6_h0 t (mem_sdiff.mp ht).2 (mem_filter.mp (mem_sdiff.mp ht).1).2
          have h8 := C.load_le8 t; dsimp only [load, A] at hb6_8 h8 ⊢; omega⟩, (mem_sdiff.mp ht).2⟩
      have hvq0 : C.q4 v = 0 := by
        by_contra hne
        have hvq1 : C.q4 v = 1 := by have := C.hq_le v hvP; have := C.hOut_d1 v hvo; omega
        obtain ⟨h2, _⟩ := C.out_q1_hit_lb hvo hvq1 hvb6 hvb6_h0
        have hle := card_le_card hHv_sub
        rw [card_sdiff_of_subset hvsub, hU3, C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq1] at hle; omega
      have hSv_eq : C.Sch v = U := eq_of_subset_of_card_le hvsub (by rw [C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq0, hU3])
      have hHv_eq : univ.filter (fun t => C.hit6 v t = 1) = U.erase b6 := by
        have hsub : univ.filter (fun t => C.hit6 v t = 1) ⊆ U.erase b6 := fun t ht => by
          by_cases htU : t ∈ U
          · exact mem_erase.mpr ⟨fun e => by have := (mem_filter.mp ht).2; rw [e, hvb6_h0] at this; omega, htU⟩
          · exfalso; exact (mem_sdiff.mp (hHv_sub (mem_sdiff.mpr ⟨ht, hSv_eq.symm ▸ htU⟩))).2 (hSv_eq.symm ▸ (mem_sdiff.mp (hHv_sub (mem_sdiff.mpr ⟨ht, hSv_eq.symm ▸ htU⟩))).1)
        have hhlb := C.hhit_lb v hvP; rw [C.hOut_d1 v hvo, hvq0] at hhlb
        exact eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem (mem_filter.mp hb6B).1, hU3]; omega)
      obtain ⟨b', hb'B, hb'ne⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
      have hvb'_1 : C.hit6 v b' = 1 := (mem_filter.mp (hHv_eq.symm ▸ mem_erase.mpr ⟨hb'ne, (mem_filter.mp hb'B).1⟩ : b' ∈ univ.filter fun t => C.hit6 v t = 1)).2
      have hb'_6 : C.bSc b' = 6 := by
        rcases C.hbSc_56 b' with h5 | h6
        · exfalso; have hB := (mem_filter.mp hb'B).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
          have := (hB.2 v hvo).2.1; omega
        · exact h6
      have hb'_Bad := (mem_filter.mp hb'B).2; dsimp only [Bad0] at hb'_Bad; rw [if_pos hb'_6] at hb'_Bad
      obtain ⟨v', hv'O, hv'b', hv'h0, hv'sub, _⟩ := hb'_Bad
      have hv'ne : v' ≠ v := fun e => by rw [e] at hv'h0; omega
      have hv'P := C.Out_sub_P hv'O
      have hv'q1 : C.q4 v' = 1 := by
        by_contra hne; have hq0 : C.q4 v' = 0 := by have := C.hq_le v' hv'P; have := C.hOut_d1 v' hv'O; omega
        have hsub : ({v, v'} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
          insert_subset (mem_filter.mpr ⟨hvo, hvq0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'O, hq0⟩))
        have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv'ne.symm] at this; omega
      have hb'_8 : C.load b' = 8 := (mem_filter.mp (hS8_U.symm ▸ (mem_filter.mp hb'B).1 : b' ∈ S8)).2
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'b' hv'h0
      have hsub : (univ.filter fun t => C.hit6 v' t = 1) \ C.Sch v' ⊆ U \ C.Sch v' := fun t ht =>
        mem_sdiff.mpr ⟨hS8_U ▸ mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, (mem_sdiff.mp ht).2⟩
      have hle := card_le_card hsub
      rw [card_sdiff_of_subset hv'sub, hU3, C.hSch_card v', C.hneed v', if_pos hv'P, if_pos hv'O, hv'q1] at hle; omega
    · -- z ≠ y => z ∉ S8, so load z = 7 and A z ⊆ Out!
      have hz_nS8 : z ∉ S8 := fun h => by
        rw [hS8_eq] at h; rcases mem_insert.mp h with rfl | h1; exact (mem_sdiff.mp hc8).2 hzB
        rcases mem_insert.mp h1 with rfl | h2; exact hzx rfl; exact hzy (mem_singleton.mp h2)
      have hz7 : C.load z = 7 := by
        have := hU_ge7 z (mem_filter.mp hzB).1; have := C.load_le8 z
        by_contra hne; exact hz_nS8 (mem_filter.mpr ⟨mem_univ z, by omega⟩)
      have hAz_Out := (C.bad0_mid_unique U (mem_filter.mp hzB).2).1 hz7
      have hAc8_mid1 : (C.A c8 \ C.Out).card ≤ 1 := by
        by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A c8 \ C.Out).card) w
        have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
        apply hno_clean_w c8 hc8 w' hw'
        intro t htSw; have htU := (hFc.2.2 w' hw').2.1 htSw
        have hntB : t ∉ B0 := fun htB => by
          rw [hB0_eq] at htB; rcases mem_insert.mp htB with rfl | h'
          · exact ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne htSw
          · exact hw'no (hAz_Out (mem_filter.mpr ⟨hw'P, mem_singleton.mp h' ▸ htSw⟩))
        exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, htSw⟩, hw'no⟩)).1
      have hc8_5 : C.bSc c8 = 5 := by
        rcases C.hbSc_56 c8 with h5 | hc8_6
        · exact h5
        · exfalso
          have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
            by_contra hno; push Not at hno
            have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
            have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
          obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
          obtain ⟨b5, hb5B, hb5_ne6⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
          have hc8_neb6 : c8 ≠ b6 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb6B)
          have hb5_nec8 : b5 ≠ c8 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb5B)
          have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hc8_neb6 hc8_6 hb6_6 hb5_nec8 hb5_ne6
          have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
          have hO2 := hb5_Bad.1
          have hb6_Bad := (mem_filter.mp hb6B).2; dsimp only [Bad0] at hb6_Bad; rw [if_pos hb6_6] at hb6_Bad
          obtain ⟨v0, hv0O, hv0b6, hv0b6_h0, hv0sub, _⟩ := hb6_Bad
          have hv0P := C.Out_sub_P hv0O
          have hv0q0 : C.q4 v0 = 0 := by
            by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
            exact hb5_ne6.symm (C.zero_hit_eq_of_q4 v0 hv0P hq1 hv0b6 hv0b6_h0 (hb5_Bad.2 v0 hv0O).1 (hb5_Bad.2 v0 hv0O).2.1)
          have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hv0sub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
          obtain ⟨v1, hv1O, hv1ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v0
          have hv1P := C.Out_sub_P hv1O
          have hv1q1 : C.q4 v1 = 1 := by
            by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
            have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
              insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
            have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
          have hAc8_eq : C.A c8 = {v0, w} := (eq_of_subset_of_card_le
            (insert_subset (mem_filter.mpr ⟨hv0P, hSv0_eq.symm ▸ (mem_sdiff.mp hc8).1⟩) (singleton_subset_iff.mpr hwA))
            (by have hne : v0 ≠ w := fun e => hwno (e ▸ hv0O); change (C.A c8).card ≤ ({v0, w} : Finset (Fin 13)).card
                rw [card_pair hne]; have hle := hFc.1; rw [load, hc8_6] at hle; omega)).symm
          have hc8_nv1 : c8 ∉ C.Sch v1 := fun h => by
            have hm : v1 ∈ ({v0, w} : Finset (Fin 13)) := hAc8_eq ▸ mem_filter.mpr ⟨hv1P, h⟩
            rcases mem_insert.mp hm with h1 | h2; exact hv1ne h1; exact hwno (mem_singleton.mp h2 ▸ hv1O)
          have hv1b6 : b6 ∈ C.Sch v1 := by
            have hv1_sub : C.Sch v1 ⊆ {b5, b6} := fun t ht => by
              have htU := (hb5_Bad.2 v1 hv1O).2.2.1 ht; rw [hU_eq] at htU
              rcases mem_insert.mp htU with rfl | h1; exact absurd ht hc8_nv1
              have htB : t ∈ B0 := by rcases mem_insert.mp h1 with rfl | h2; exact hxB; rw [mem_singleton.mp h2]; exact hzB
              have hB0p : B0 = {b5, b6} := (eq_of_subset_of_card_le (insert_subset hb5B (singleton_subset_iff.mpr hb6B)) (by rw [card_pair hb5_ne6, hB0_2])).symm
              exact hB0p ▸ htB
            have hv1_eq : C.Sch v1 = {b5, b6} := eq_of_subset_of_card_le hv1_sub (by rw [card_pair hb5_ne6, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])
            exact hv1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
          have hAb6_ge2 : 2 ≤ (C.A b6).card := by
            rw [← card_pair hv1ne.symm]; exact card_le_card (insert_subset (mem_filter.mpr ⟨hv0P, hv0b6⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, hv1b6⟩)))
          rcases mem_insert.mp (hB0_eq ▸ hb6B) with rfl | h'
          · have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨hwP, hxSw⟩)
              (insert_subset (mem_filter.mpr ⟨hv0P, hv0b6⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, hv1b6⟩))) : ({w, v0, v1} : Finset (Fin 13)) ⊆ C.A b6)
            have h1 : w ≠ v0 := fun e => hwno (e ▸ hv0O); have h2 : w ≠ v1 := fun e => hwno (e ▸ hv1O)
            rw [card_insert_of_notMem (by simp [h1, h2]), card_pair hv1ne.symm] at h3; dsimp only [load] at hx8; omega
          · rw [mem_singleton.mp h'] at hAb6_ge2 hb6_6; dsimp only [load] at hz7; omega
      have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
      have hO2 : C.Out.card = 2 := by
        have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
        have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out))
        have hO2le := C.hOut_le2; omega
      have hOut_sub_Ac8 : C.Out ⊆ C.A c8 := by
        have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
        have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out))
        have hi2 : (C.A c8 ∩ C.Out).card = 2 := by omega
        exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
      obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      obtain ⟨v0, hv0O, hv0ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v1
      have hv1P := C.Out_sub_P hv1O; have hv0P := C.Out_sub_P hv0O
      have hv1c8 : c8 ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ac8 hv1O)).2
      have hv0c8 : c8 ∈ C.Sch v0 := (mem_filter.mp (hOut_sub_Ac8 hv0O)).2
      by_cases hvc8_0 : C.hit6 v1 c8 = 0
      · -- out_q1_hit_lb on v1 (c8 ∈ Sch v1, hit6 v1 c8 = 0, load c8 = 8): |hit v1 \ Sch v1| ≥ 2 in S8 \ {c8} = {x, y}!
        obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1c8 hvc8_0
        have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {x, y} := fun t ht => by
          have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; have := hFc.1; omega
          have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
          exact (mem_insert.mp hm).resolve_left (fun e => (mem_sdiff.mp ht).2 (e ▸ hv1c8))
        have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = {x, y} := eq_of_subset_of_card_le hsub (by rw [card_pair hyx.symm]; omega)
        have hx_nv1 : x ∉ C.Sch v1 := (mem_sdiff.mp (heq.symm ▸ mem_insert_self _ _)).2
        have hx6 : C.bSc x = 6 := by
          rcases C.hbSc_56 x with h5 | h6
          · exfalso; have hB := (mem_filter.mp hxB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
            exact hx_nv1 (hB.2 v1 hv1O).1
          · exact h6
        have hx_Bad := (mem_filter.mp hxB).2; dsimp only [Bad0] at hx_Bad; rw [if_pos hx6] at hx_Bad
        obtain ⟨vx, hvxO, hvxx, hvxh0, hvxsub, _⟩ := hx_Bad
        have hvx_v0 : vx = v0 := by
          have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
          exact (mem_insert.mp (hOp ▸ hvxO)).resolve_left (fun e => by rw [e] at hvxx; exact hx_nv1 hvxx) |> mem_singleton.mp
        rw [hvx_v0] at hvxx hvxh0 hvxsub
        have hv0q0 : C.q4 v0 = 0 := by
          by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
          obtain ⟨h2', hge'⟩ := C.out_q1_hit_lb hv0O hq1 hvxx hvxh0
          have hsub' : (univ.filter fun t => C.hit6 v0 t = 1) \ C.Sch v0 ⊆ {y} := fun t ht => by
            have ht8 : C.load t = 8 := by have := hge' t ht; have := C.load_le8 t; omega
            have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
            rcases mem_insert.mp hm with rfl | h1'; exact absurd hv0c8 (mem_sdiff.mp ht).2
            rcases mem_insert.mp h1' with rfl | h2''; exact absurd hvxx (mem_sdiff.mp ht).2
            exact h2''
          have := card_le_card hsub'; rw [card_singleton] at this; omega
        have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvxsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
        have hz_nv1 : z ∉ C.Sch v1 := fun hzv1 => by
          rcases C.hbSc_56 z with hz5 | hz6
          · have hB := (mem_filter.mp hzB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
            exact (fun e : c8 = z => (mem_sdiff.mp hc8).2 (e ▸ hzB)) (C.zero_hit_eq_of_q4 v1 hv1P hv1q1 hv1c8 hvc8_0 hzv1 (hB.2 v1 hv1O).2.1)
          · cases hcb : C.colB v1 with
            | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
            | some cb =>
              have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
              have hcb_f : cb ∈ C.forb6 v1 := by rw [C.hforb_eq v1 hv1P, hcb]; simp
              have hcb_nex : cb ≠ x := fun e => (C.hhit_dT v1 x (mem_filter.mp (mem_sdiff.mp (heq.symm ▸ mem_insert_self _ _ : x ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1)).1).2).2 (e ▸ hcb_f)
              have hcb_nez : cb ≠ z := fun e => disjoint_left.mp (C.hSch_disj v1) hzv1 (e ▸ hcb_f)
              have := C.bSc_eq5_of_ne_two_b6 hzx.symm hx6 hz6 hcb_nex hcb_nez; omega
        have hz6 : C.bSc z = 6 := by
          rcases C.hbSc_56 z with h5 | h6
          · exfalso; have hB := (mem_filter.mp hzB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
            exact hz_nv1 (hB.2 v1 hv1O).1
          · exact h6
        have hy_b5 : C.bSc y = 5 := C.bSc_eq5_of_ne_two_b6 hzx.symm hx6 hz6 hyx (Ne.symm hzy)
        have hAy_3 : (C.A y).card = 3 := by dsimp only [load] at hy8; omega
        have hy_nv0 : y ∉ C.Sch v0 := by rw [hSv0_eq, hU_eq]; simp [hyc8, hyx, Ne.symm hzy]
        have hy_nv1 : y ∉ C.Sch v1 := (mem_sdiff.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
        have hy_nw : y ∉ C.Sch w := (mem_sdiff.mp hy).2
        have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
        have hAy_sub : C.A y ⊆ C.P \ {v0, v1, w} := fun u hu => by
          refine mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun hm => ?_⟩
          rcases mem_insert.mp hm with rfl | h1; exact hy_nv0 (mem_filter.mp hu).2
          rcases mem_insert.mp h1 with rfl | h2; exact hy_nv1 (mem_filter.mp hu).2
          exact hy_nw (mem_singleton.mp h2 ▸ (mem_filter.mp hu).2)
        have h3sub : ({v0, v1, w} : Finset (Fin 13)) ⊆ C.P :=
          insert_subset hv0P (insert_subset hv1P (singleton_subset_iff.mpr hwP))
        have hvw0 : v0 ≠ w := fun e => hwno (e ▸ hv0O); have hvw1 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
        have hP3 : (C.P \ {v0, v1, w}).card = 3 := by
          rw [card_sdiff_of_subset h3sub, hP6, card_insert_of_notMem (by simp [hv0ne, hvw0]), card_pair hvw1]
        have hAy_eq : C.A y = C.P \ {v0, v1, w} := eq_of_subset_of_card_le hAy_sub (by rw [hP3, hAy_3])
        have hsy : y ∈ C.Sch C.s := by
          have hs_in : C.s ∈ C.A y := hAy_eq.symm ▸ mem_sdiff.mpr ⟨C.hsP, by
            have h1 : C.s ≠ v0 := fun e => C.s_notMem_Out (e ▸ hv0O)
            have h2 : C.s ≠ v1 := fun e => C.s_notMem_Out (e ▸ hv1O)
            simp [h1, h2, hwnes.symm]⟩
          exact (mem_filter.mp hs_in).2
        have hv0zh0 : C.hit6 v0 z = 0 := by
          have hB := (mem_filter.mp hzB).2; dsimp only [Bad0] at hB; rw [if_pos hz6] at hB
          obtain ⟨vz, hvzO, hvzz, hvzh0, _, _⟩ := hB
          have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
          have hvz_eq : vz = v0 := (mem_insert.mp (hOp ▸ hvzO)).resolve_left (fun e => by rw [e] at hvzz; exact hz_nv1 hvzz) |> mem_singleton.mp
          exact hvz_eq ▸ hvzh0
        have hv0_hy : C.hit6 v0 y = 1 := by
          obtain ⟨t, ht⟩ := card_pos.mp (by
            have hhlb := C.hhit_lb v0 hv0P; rw [C.hOut_d1 v0 hv0O, hv0q0] at hhlb
            have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 v0 t = 1) U
            have hi1 : ((univ.filter fun t => C.hit6 v0 t = 1) ∩ U).card ≤ 1 := by
              have hsub' : (univ.filter fun t => C.hit6 v0 t = 1) ∩ U ⊆ {c8} := fun t ht => by
                have := (mem_inter.mp ht).2; rw [hU_eq] at this
                rcases mem_insert.mp this with rfl | h1'; exact mem_singleton_self _
                rcases mem_insert.mp h1' with rfl | h2'; exfalso; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
                exfalso; rw [mem_singleton.mp h2'] at ht; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
              exact (card_le_card hsub').trans (by simp)
            omega : 0 < ((univ.filter fun t => C.hit6 v0 t = 1) \ U).card)
          have ht_hit : C.hit6 v0 t = 1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
          have ht_nU : t ∉ U := (mem_sdiff.mp ht).2
          have hle := C.hS1 v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x hvxx hvxh0 t (hSv0_eq.symm ▸ ht_nU) ht_hit
          have h8 := C.load_le8 t
          have ht8 : C.load t = 8 := by dsimp only [load, A] at hx8 h8 ⊢; omega
          have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
          rcases mem_insert.mp hm with rfl | h1'; exact absurd (mem_sdiff.mp hc8).1 ht_nU
          rcases mem_insert.mp h1' with rfl | h2'; exact absurd hxU ht_nU
          exact mem_singleton.mp h2' ▸ ht_hit
        have hc8_ns : c8 ∉ C.Sch C.s := fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
        have hx_ns : x ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
        have hz_ns : z ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAz_Out (mem_filter.mpr ⟨C.hsP, h⟩))
        have hc8_fs : c8 ∈ C.forb6 C.s :=
          (C.hS_s v1 hv1P (fun e => C.s_notMem_Out (e ▸ hv1O)) c8 hv1c8 hvc8_0 y hsy hy_nv1
            (mem_filter.mp (mem_sdiff.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : y ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1)).1).2).resolve_left hc8_ns
        have hx_fs : x ∈ C.forb6 C.s :=
          (C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x hvxx hvxh0 y hsy hy_nv0 hv0_hy).resolve_left hx_ns
        have hz_fs : z ∈ C.forb6 C.s :=
          (C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) z (hSv0_eq.symm ▸ (mem_filter.mp hzB).1) hv0zh0 y hsy hy_nv0 hv0_hy).resolve_left hz_ns
        have h3le := (card_le_card (insert_subset hc8_fs (insert_subset hx_fs (singleton_subset_iff.mpr hz_fs)))).trans (hforb_le2 C.s C.hsP)
        have hc8_nez : c8 ≠ z := fun e => (mem_sdiff.mp hc8).2 (e ▸ hzB)
        rw [card_insert_of_notMem (by simp [hxc8.symm, hc8_nez]), card_pair hzx.symm] at h3le; omega
      · -- hit6 v1 c8 = 1! Use hS6 on (v1, v0) for c8 (c8 ∈ Sch v1 ∩ Sch v0, load c8 = 8, hit6 v1 c8 = 1)!
        have hvc8_1 : C.hit6 v1 c8 = 1 := by have := C.hhit_01 v1 c8; omega
        have hH1_S8 : ∀ t ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1, t ∉ C.Sch v0 → t ∈ S8 := fun t ht htn0 => by
          have hth : C.hit6 v1 t = 1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
          have hle := C.hS6 v1 hv1O v0 hv0O hv0ne.symm c8 hv1c8 hv0c8 t (mem_sdiff.mp ht).2 htn0 (C.hhit_dT v1 t hth).2 (by omega)
          have h8 := C.load_le8 t; have hc8_8 := hFc.1; exact mem_filter.mpr ⟨mem_univ t, by dsimp only [load, A] at hc8_8 h8 ⊢; omega⟩
        by_cases hB5_ex : ∃ b5 ∈ B0, C.bSc b5 = 5
        · obtain ⟨b5, hb5B, hb5_5⟩ := hB5_ex
          have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
          have hv1b5 := (hb5_Bad.2 v1 hv1O).1; have hv1b5_0 := (hb5_Bad.2 v1 hv1O).2.1
          have hb5_nec8 : b5 ≠ c8 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb5B)
          have hSv1_eq : C.Sch v1 = {c8, b5} := (eq_of_subset_of_card_le (insert_subset hv1c8 (singleton_subset_iff.mpr hv1b5))
            (by rw [card_pair hb5_nec8.symm, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
          obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1b5 hv1b5_0
          rcases mem_insert.mp (hB0_eq ▸ hb5B) with rfl | h'
          · -- b5 = x (load x = 8): hit v1 \ {c8, x} has size ≥ 2 and ⊆ S8 \ {c8, x} = {y} (size 1)!
            have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {y} := fun t ht => by
              have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; omega
              have hm : t ∈ ({c8, b5, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
              rcases mem_insert.mp hm with rfl | h1'; exact absurd hv1c8 (mem_sdiff.mp ht).2
              rcases mem_insert.mp h1' with rfl | h2'; exact absurd hv1b5 (mem_sdiff.mp ht).2
              exact h2'
            have := card_le_card hsub; rw [card_singleton] at this; omega
          · -- b5 = z (load z = 7), so x ∈ B0 has bSc x = 6 (v0 witnesses Bad0 U x since x ∉ Sch v1 = {c8, z}!)
            have hb5_z : b5 = z := mem_singleton.mp h'; subst hb5_z
            have hx6 : C.bSc x = 6 := by
              rcases C.hbSc_56 x with h5 | h6
              · exfalso; have hsub : ({x, b5} : Finset (Fin 6)) ⊆ B0.filter fun c => C.bSc c = 5 :=
                  insert_subset (mem_filter.mpr ⟨hxB, h5⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hb5B, hb5_5⟩))
                have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); rw [card_pair hzx.symm] at this; omega
              · exact h6
            have hx_nv1 : x ∉ C.Sch v1 := by rw [hSv1_eq]; simp [hxc8, hzx.symm]
            have hx_Bad := (mem_filter.mp hxB).2; dsimp only [Bad0] at hx_Bad; rw [if_pos hx6] at hx_Bad
            obtain ⟨vx, hvxO, hvxx, hvxh0, hvxsub, _⟩ := hx_Bad
            have hvx_v0 : vx = v0 := by
              have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
              exact (mem_insert.mp (hOp ▸ hvxO)).resolve_left (fun e => by rw [e] at hvxx; exact hx_nv1 hvxx) |> mem_singleton.mp
            rw [hvx_v0] at hvxx hvxh0 hvxsub
            have hv0q0 : C.q4 v0 = 0 := by
              by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
              exact hzx.symm (C.zero_hit_eq_of_q4 v0 hv0P hq1 hvxx hvxh0 (hb5_Bad.2 v0 hv0O).1 (hb5_Bad.2 v0 hv0O).2.1)
            have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvxsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
            have hH1_sub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {x, y} := fun t ht => by
              by_cases htx : t = x
              · exact htx ▸ mem_insert_self _ _
              · have htn0 : t ∉ C.Sch v0 := by
                  rw [hSv0_eq, hU_eq]; simp only [mem_insert, mem_singleton]; rintro (rfl | rfl | rfl)
                  exact (mem_sdiff.mp ht).2 hv1c8; exact htx rfl; exact (mem_sdiff.mp ht).2 hv1b5
                have htS8 := hH1_S8 t ht htn0; rw [hS8_eq] at htS8
                rcases mem_insert.mp htS8 with rfl | h1'; exact absurd hv1c8 (mem_sdiff.mp ht).2
                rcases mem_insert.mp h1' with rfl | h2'; exact mem_insert_self _ _; exact mem_insert_of_mem h2'
            have hH1_eq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = {x, y} := eq_of_subset_of_card_le hH1_sub (by rw [card_pair hyx.symm]; omega)
            have hy5 : C.bSc y = 5 := by
              rcases C.hbSc_56 y with h5 | hy6
              · exact h5
              · exfalso; cases hcb : C.colB v1 with
                | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
                | some cb =>
                  have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
                  have hcb_f : cb ∈ C.forb6 v1 := by rw [C.hforb_eq v1 hv1P, hcb]; simp
                  have hcb_nex : cb ≠ x := fun e => (C.hhit_dT v1 x (mem_filter.mp (mem_sdiff.mp (hH1_eq.symm ▸ mem_insert_self _ _ : x ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1)).1).2).2 (e ▸ hcb_f)
                  have hcb_ney : cb ≠ y := fun e => (C.hhit_dT v1 y (mem_filter.mp (mem_sdiff.mp (hH1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : y ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1)).1).2).2 (e ▸ hcb_f)
                  have := C.bSc_eq5_of_ne_two_b6 hyx.symm hx6 hy6 hcb_nex hcb_ney; omega
            have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
            have hAy_3 : (C.A y).card = 3 := by dsimp only [load] at hy8; omega
            have hy_nv0 : y ∉ C.Sch v0 := by rw [hSv0_eq, hU_eq]; simp [hyc8, hyx, Ne.symm hzy]
            have hy_nv1 : y ∉ C.Sch v1 := (mem_sdiff.mp (hH1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _))).2
            have hy_nw : y ∉ C.Sch w := (mem_sdiff.mp hy).2
            have hAy_sub : C.A y ⊆ C.P \ {v0, v1, w} := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun hm => by
              rcases mem_insert.mp hm with rfl | h1'; exact hy_nv0 (mem_filter.mp hu).2
              rcases mem_insert.mp h1' with rfl | h2'; exact hy_nv1 (mem_filter.mp hu).2
              exact hy_nw (mem_singleton.mp h2' ▸ (mem_filter.mp hu).2)⟩
            have hvw0 : v0 ≠ w := fun e => hwno (e ▸ hv0O); have hvw1 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
            have hP3 : (C.P \ {v0, v1, w}).card = 3 := by
              rw [card_sdiff_of_subset (insert_subset hv0P (insert_subset hv1P (singleton_subset_iff.mpr hwP))), hP6,
                card_insert_of_notMem (by simp [hv0ne, hvw0]), card_pair hvw1]
            have hAy_eq : C.A y = C.P \ {v0, v1, w} := eq_of_subset_of_card_le hAy_sub (by rw [hP3, hAy_3])
            have hsy : y ∈ C.Sch C.s := (mem_filter.mp (hAy_eq.symm ▸ mem_sdiff.mpr ⟨C.hsP, by
              have h1 : C.s ≠ v0 := fun e => C.s_notMem_Out (e ▸ hv0O)
              have h2 : C.s ≠ v1 := fun e => C.s_notMem_Out (e ▸ hv1O)
              simp [h1, h2, hwnes.symm]⟩ : C.s ∈ C.A y)).2
            have hv0_hy : C.hit6 v0 y = 1 := by
              obtain ⟨t, ht⟩ := card_pos.mp (by
                have hhlb := C.hhit_lb v0 hv0P; rw [C.hOut_d1 v0 hv0O, hv0q0] at hhlb
                have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 v0 t = 1) U
                have hi1 : ((univ.filter fun t => C.hit6 v0 t = 1) ∩ U).card ≤ 1 := by
                  have hsub' : (univ.filter fun t => C.hit6 v0 t = 1) ∩ U ⊆ {c8} := fun t ht => by
                    have := (mem_inter.mp ht).2; rw [hU_eq] at this
                    rcases mem_insert.mp this with rfl | h1'; exact mem_singleton_self _
                    rcases mem_insert.mp h1' with rfl | h2'; exfalso; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
                    exfalso; rw [mem_singleton.mp h2'] at ht; have := (mem_filter.mp (mem_inter.mp ht).1).2; have := (hb5_Bad.2 v0 hv0O).2.1; omega
                  exact (card_le_card hsub').trans (by simp)
                omega : 0 < ((univ.filter fun t => C.hit6 v0 t = 1) \ U).card)
              have hle := C.hS1 v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x hvxx hvxh0 t (hSv0_eq.symm ▸ (mem_sdiff.mp ht).2) (mem_filter.mp (mem_sdiff.mp ht).1).2
              have h8 := C.load_le8 t; have ht8 : C.load t = 8 := by dsimp only [load, A] at hx8 h8 ⊢; omega
              have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
              rcases mem_insert.mp hm with rfl | h1'; exact absurd (mem_sdiff.mp hc8).1 (mem_sdiff.mp ht).2
              rcases mem_insert.mp h1' with rfl | h2'; exact absurd hxU (mem_sdiff.mp ht).2
              exact mem_singleton.mp h2' ▸ (mem_filter.mp (mem_sdiff.mp ht).1).2
            have hc8_ns : c8 ∉ C.Sch C.s := fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
            have hx_ns : x ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
            have hb5_ns : b5 ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAz_Out (mem_filter.mpr ⟨C.hsP, h⟩))
            have hc8_fs : c8 ∈ C.forb6 C.s := (C.hS_s w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 y hsy hy_nw (mem_filter.mp (mem_sdiff.mp hy).1).2).resolve_left hc8_ns
            have hx_fs : x ∈ C.forb6 C.s := (C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x hvxx hvxh0 y hsy hy_nv0 hv0_hy).resolve_left hx_ns
            have hb5_fs : b5 ∈ C.forb6 C.s := (C.hS_s v1 hv1P (fun e => C.s_notMem_Out (e ▸ hv1O)) b5 hv1b5 hv1b5_0 y hsy hy_nv1 (mem_filter.mp (mem_sdiff.mp (hH1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : y ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1)).1).2).resolve_left hb5_ns
            have h3le := (card_le_card (insert_subset hc8_fs (insert_subset hx_fs (singleton_subset_iff.mpr hb5_fs)))).trans (hforb_le2 C.s C.hsP)
            rw [card_insert_of_notMem (by simp [hxc8.symm, hb5_nec8.symm]), card_pair hzx.symm] at h3le; omega
        · -- BOTH x, z ∈ B0 have bSc = 6!
          push Not at hB5_ex
          have hx6 := (C.hbSc_56 x).resolve_left (hB5_ex x hxB)
          have hz6 := (C.hbSc_56 z).resolve_left (hB5_ex z hzB)
          have hy5 : C.bSc y = 5 := C.bSc_eq5_of_ne_two_b6 hzx.symm hx6 hz6 hyx (Ne.symm hzy)
          cases hcb : C.colB v1 with
          | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
          | some cb =>
            have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
            have hcb_f : cb ∈ C.forb6 v1 := by rw [C.hforb_eq v1 hv1P, hcb]; simp
            have hcb_in : cb ∈ ({x, z} : Finset (Fin 6)) := by
              by_contra hn; have h1 : cb ≠ x := fun e => hn (e ▸ mem_insert_self _ _)
              have h2 : cb ≠ z := fun e => hn (e ▸ mem_insert_of_mem (mem_singleton_self _))
              have := C.bSc_eq5_of_ne_two_b6 hzx.symm hx6 hz6 h1 h2; omega
            have hcb_nv1 : cb ∉ C.Sch v1 := fun h => disjoint_left.mp (C.hSch_disj v1) h hcb_f
            have hcbB : cb ∈ B0 := hB0_eq.symm ▸ hcb_in
            have hcb_Bad := (mem_filter.mp hcbB).2; dsimp only [Bad0] at hcb_Bad; rw [if_pos hcb6] at hcb_Bad
            obtain ⟨vc, hvcO, hvcc, hvch0, hvcsub, _⟩ := hcb_Bad
            have hvc_v0 : vc = v0 := by
              have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
              exact (mem_insert.mp (hOp ▸ hvcO)).resolve_left (fun e => by rw [e] at hvcc; exact hcb_nv1 hvcc) |> mem_singleton.mp
            rw [hvc_v0] at hvcc hvch0 hvcsub
            have hy_nv0 : y ∉ C.Sch v0 := fun h => by
              have hyU' := hvcsub h; rw [hU_eq] at hyU'
              rcases mem_insert.mp hyU' with h1' | h2'; exact hyc8 h1'
              rcases mem_insert.mp h2' with h1'' | h2''; exact hyx h1''
              exact hzy (mem_singleton.mp h2'').symm
            obtain ⟨b', hb'B, hb'ne⟩ := exists_mem_ne (by omega : 1 < B0.card) cb
            by_cases hb'v1 : b' ∈ C.Sch v1
            · -- Sch v1 = {c8, b'} (so y ∉ Sch v1)! Since hit6 v1 c8 = 1, |hit v1 \ Sch v1| ≥ 1 (or ≥ 2 if hit6 v1 b' = 0)!
              have hSv1_eq : C.Sch v1 = {c8, b'} := (eq_of_subset_of_card_le (insert_subset hv1c8 (singleton_subset_iff.mpr hb'v1))
                (by have hc8_neb' : c8 ≠ b' := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb'B)
                    rw [card_pair hc8_neb', C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
              have hy_neb' : y ≠ b' := fun e => by
                have hyU' : y ∈ U := e ▸ (mem_filter.mp hb'B).1
                rw [hU_eq] at hyU'; rcases mem_insert.mp hyU' with h1' | h2'; exact hyc8 h1'
                rcases mem_insert.mp h2' with h1'' | h2''; exact hyx h1''; exact hzy (mem_singleton.mp h2'').symm
              have hy_nv1' : y ∉ C.Sch v1 := by rw [hSv1_eq]; simp [hyc8, hy_neb']
              have hH1_sub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {y} := fun t ht => by
                have htn0 : t ∉ C.Sch v0 := fun ht0 => by
                  have htU := hvcsub ht0; rw [hU_eq] at htU
                  rcases mem_insert.mp htU with rfl | h1'; exact (mem_sdiff.mp ht).2 hv1c8
                  have htB : t ∈ B0 := by rcases mem_insert.mp h1' with rfl | h2'; exact hxB; rw [mem_singleton.mp h2']; exact hzB
                  have hB0p : B0 = {cb, b'} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb'B)) (by rw [card_pair hb'ne.symm, hB0_2])).symm
                  rcases mem_insert.mp (hB0p ▸ htB) with rfl | h2'
                  · exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp ht).1).2).2 hcb_f
                  · exact (mem_sdiff.mp ht).2 (mem_singleton.mp h2' ▸ hb'v1)
                have htS8 := hH1_S8 t ht htn0; rw [hS8_eq] at htS8
                rcases mem_insert.mp htS8 with rfl | h1'; exact absurd hv1c8 (mem_sdiff.mp ht).2
                rcases mem_insert.mp h1' with rfl | h2'
                · exfalso; rcases mem_insert.mp (hB0_eq ▸ hcbB) with hcx | hcz
                  · exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp ht).1).2).2 (hcx ▸ hcb_f)
                  · have hb'x : b' = t := by
                      have hB0p : B0 = {cb, b'} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb'B)) (by rw [card_pair hb'ne.symm, hB0_2])).symm
                      exact ((mem_insert.mp (hB0p ▸ hxB)).resolve_left (fun e => hzx (mem_singleton.mp hcz |>.symm.trans e.symm)) |> mem_singleton.mp).symm
                    exact (mem_sdiff.mp ht).2 (hb'x ▸ hb'v1)
                · exact h2'
              have hv1b'_1 : C.hit6 v1 b' = 1 := by
                by_contra hn; have h0 : C.hit6 v1 b' = 0 := by have := C.hhit_01 v1 b'; omega
                obtain ⟨h2, _⟩ := C.out_q1_hit_lb hv1O hv1q1 hb'v1 h0
                have := card_le_card hH1_sub; rw [card_singleton] at this; omega
              have hb'_6 : C.bSc b' = 6 := (C.hbSc_56 b').resolve_left (hB5_ex b' hb'B)
              have hb'_Bad := (mem_filter.mp hb'B).2; dsimp only [Bad0] at hb'_Bad; rw [if_pos hb'_6] at hb'_Bad
              obtain ⟨vb', hvb'O, hvb'b', hvb'h0, _, _⟩ := hb'_Bad
              have hvb'_v0 : vb' = v0 := by
                have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
                exact (mem_insert.mp (hOp ▸ hvb'O)).resolve_left (fun e => by rw [e] at hvb'h0; omega) |> mem_singleton.mp
              rw [hvb'_v0] at hvb'b' hvb'h0
              have hv0q0 : C.q4 v0 = 0 := by
                by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
                exact hb'ne (C.zero_hit_eq_of_q4 v0 hv0P hq1 hvb'b' hvb'h0 hvcc hvch0)
              have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvcsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
              have hB0p : B0 = {cb, b'} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb'B)) (by rw [card_pair hb'ne.symm, hB0_2])).symm
              have hv0_B0_0 : ∀ t ∈ B0, C.hit6 v0 t = 0 := fun t ht => by
                rw [hB0p] at ht; rcases mem_insert.mp ht with rfl | h'; exact hvch0; rw [mem_singleton.mp h']; exact hvb'h0
              have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
              have hAy_3 : (C.A y).card = 3 := by dsimp only [load] at hy8; omega
              have hAy_sub : C.A y ⊆ C.P \ {v0, v1, w} := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun hm => by
                rcases mem_insert.mp hm with rfl | h1'; exact hy_nv0 (mem_filter.mp hu).2
                rcases mem_insert.mp h1' with rfl | h2'; exact hy_nv1' (mem_filter.mp hu).2
                exact (mem_sdiff.mp hy).2 (mem_singleton.mp h2' ▸ (mem_filter.mp hu).2)⟩
              have hvw0 : v0 ≠ w := fun e => hwno (e ▸ hv0O); have hvw1 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
              have hP3 : (C.P \ {v0, v1, w}).card = 3 := by
                rw [card_sdiff_of_subset (insert_subset hv0P (insert_subset hv1P (singleton_subset_iff.mpr hwP))), hP6,
                  card_insert_of_notMem (by simp [hv0ne, hvw0]), card_pair hvw1]
              have hAy_eq : C.A y = C.P \ {v0, v1, w} := eq_of_subset_of_card_le hAy_sub (by rw [hP3, hAy_3])
              have hsy : y ∈ C.Sch C.s := (mem_filter.mp (hAy_eq.symm ▸ mem_sdiff.mpr ⟨C.hsP, by
                have h1 : C.s ≠ v0 := fun e => C.s_notMem_Out (e ▸ hv0O)
                have h2 : C.s ≠ v1 := fun e => C.s_notMem_Out (e ▸ hv1O)
                simp [h1, h2, hwnes.symm]⟩ : C.s ∈ C.A y)).2
              have hv0_hy : C.hit6 v0 y = 1 := by
                obtain ⟨t, ht⟩ := card_pos.mp (by
                  have hhlb := C.hhit_lb v0 hv0P; rw [C.hOut_d1 v0 hv0O, hv0q0] at hhlb
                  have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 v0 t = 1) U
                  have hi1 : ((univ.filter fun t => C.hit6 v0 t = 1) ∩ U).card ≤ 1 := by
                    have hsub' : (univ.filter fun t => C.hit6 v0 t = 1) ∩ U ⊆ {c8} := fun t ht => by
                      have := (mem_inter.mp ht).2; rw [hU_eq] at this
                      rcases mem_insert.mp this with rfl | h1'; exact mem_singleton_self _
                      exfalso; have htB : t ∈ B0 := by rcases mem_insert.mp h1' with rfl | h2'; exact hxB; rw [mem_singleton.mp h2']; exact hzB
                      have := hv0_B0_0 t htB; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
                    exact (card_le_card hsub').trans (by simp)
                  omega : 0 < ((univ.filter fun t => C.hit6 v0 t = 1) \ U).card)
                have hle := C.hS1 v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x (hSv0_eq.symm ▸ hxU) (hv0_B0_0 x hxB)
                  t (hSv0_eq.symm ▸ (mem_sdiff.mp ht).2) (mem_filter.mp (mem_sdiff.mp ht).1).2
                have h8 := C.load_le8 t; have ht8 : C.load t = 8 := by dsimp only [load, A] at hx8 h8 ⊢; omega
                have hm : t ∈ ({c8, x, y} : Finset (Fin 6)) := hS8_eq ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩
                rcases mem_insert.mp hm with rfl | h1'; exact absurd (mem_sdiff.mp hc8).1 (mem_sdiff.mp ht).2
                rcases mem_insert.mp h1' with rfl | h2'; exact absurd hxU (mem_sdiff.mp ht).2
                exact mem_singleton.mp h2' ▸ (mem_filter.mp (mem_sdiff.mp ht).1).2
              have hc8_ns : c8 ∉ C.Sch C.s := fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩)
              have hx_ns : x ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hxB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hxSw⟩, hwno⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
              have hz_ns : z ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAz_Out (mem_filter.mpr ⟨C.hsP, h⟩))
              have hc8_fs : c8 ∈ C.forb6 C.s := (C.hS_s w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 y hsy (mem_sdiff.mp hy).2 (mem_filter.mp (mem_sdiff.mp hy).1).2).resolve_left hc8_ns
              have hx_fs : x ∈ C.forb6 C.s := (C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) x (hSv0_eq.symm ▸ hxU) (hv0_B0_0 x hxB) y hsy hy_nv0 hv0_hy).resolve_left hx_ns
              have hz_fs : z ∈ C.forb6 C.s := (C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) z (hSv0_eq.symm ▸ (mem_filter.mp hzB).1) (hv0_B0_0 z hzB) y hsy hy_nv0 hv0_hy).resolve_left hz_ns
              have h3le := (card_le_card (insert_subset hc8_fs (insert_subset hx_fs (singleton_subset_iff.mpr hz_fs)))).trans (hforb_le2 C.s C.hsP)
              have hc8_nez : c8 ≠ z := fun e => (mem_sdiff.mp hc8).2 (e ▸ hzB)
              rw [card_insert_of_notMem (by simp [hxc8.symm, hc8_nez]), card_pair hzx.symm] at h3le; omega
            · -- b' ∉ Sch v1 => BOTH cb, b' ∉ Sch v1 => Sch v1 ∩ U = {c8}!!
              have hSv1_U : C.Sch v1 ∩ U = {c8} := eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hv1c8, (mem_sdiff.mp hc8).1⟩, fun t ht => by
                have htU := (mem_inter.mp ht).2; rw [hU_eq] at htU
                rcases mem_insert.mp htU with rfl | h1'; rfl
                exfalso; have htB : t ∈ B0 := by rcases mem_insert.mp h1' with rfl | h2'; exact hxB; rw [mem_singleton.mp h2']; exact hzB
                have hB0p : B0 = {cb, b'} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb'B)) (by rw [card_pair hb'ne.symm, hB0_2])).symm
                rcases mem_insert.mp (hB0p ▸ htB) with rfl | h2'; exact hcb_nv1 (mem_inter.mp ht).1; exact hb'v1 (mem_singleton.mp h2' ▸ (mem_inter.mp ht).1)⟩
              have hsc_v1 : 3 ≤ C.sc U c8 v1 := by dsimp only [sc]; rw [C.hOut_d1 v1 hv1O, hv1q1, hc8_5, hvc8_1, hSv1_U, card_singleton]; omega
              have hb'_6 : C.bSc b' = 6 := (C.hbSc_56 b').resolve_left (hB5_ex b' hb'B)
              have hb'_Bad := (mem_filter.mp hb'B).2; dsimp only [Bad0] at hb'_Bad; rw [if_pos hb'_6] at hb'_Bad
              obtain ⟨vb', hvb'O, hvb'b', hvb'h0, _, _⟩ := hb'_Bad
              have hvb'_v0 : vb' = v0 := by
                have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
                exact (mem_insert.mp (hOp ▸ hvb'O)).resolve_left (fun e => by rw [e] at hvb'b'; exact hb'v1 hvb'b') |> mem_singleton.mp
              rw [hvb'_v0] at hvb'b' hvb'h0
              have hv0q0 : C.q4 v0 = 0 := by
                by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
                exact hb'ne (C.zero_hit_eq_of_q4 v0 hv0P hq1 hvb'b' hvb'h0 hvcc hvch0)
              have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvcsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
              have hsc_v0 : 1 ≤ C.sc U c8 v0 := by
                dsimp only [sc]; rw [C.hOut_d1 v0 hv0O, hv0q0, hc8_5, hSv0_eq, inter_self, hU3]; omega
              have hsc_w : 2 ≤ C.sc U c8 w := by
                have hSwU : C.Sch w ∩ U = C.Sch w := inter_eq_left.mpr (hFc.2.2 w hw).2.1
                have hwn : C.need6 w = 2 - C.q4 w := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd]; omega
                have hqle : C.q4 w ≤ 1 := by have := C.hq_le w hwP; omega
                dsimp only [sc]; rw [hwd, hc8_5, hSwU, C.hSch_card w, hwn]; omega
              have hvw0 : v0 ≠ w := fun e => hwno (e ▸ hv0O)
              have hvw1 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
              have hAc8_eq : C.A c8 = {v0, v1, w} := (eq_of_subset_of_card_le
                (insert_subset (hOut_sub_Ac8 hv0O) (insert_subset (hOut_sub_Ac8 hv1O) (singleton_subset_iff.mpr hwA)))
                (by rw [card_insert_of_notMem (by simp [hv0ne, hvw0]), card_pair hvw1, hAc8_3])).symm
              obtain ⟨k, hk⟩ := hfail c8 (mem_sdiff.mp hc8).1
              have hk3 : k ≤ 2 := by
                by_contra hge; have := card_le_card (filter_subset (fun v => C.sc U c8 v ≤ k) (C.A c8)); omega
              interval_cases k
              · have hsub : (C.A c8).filter (fun v => C.sc U c8 v ≤ 0) ⊆ ∅ := fun u hu => by
                  have huA := (mem_filter.mp hu).1; have husc := (mem_filter.mp hu).2; rw [hAc8_eq] at huA
                  rcases mem_insert.mp huA with rfl | h1'; omega
                  rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2'] at husc; omega
                have := card_le_card hsub; rw [card_empty] at this; omega
              · have hsub : (C.A c8).filter (fun v => C.sc U c8 v ≤ 1) ⊆ {v0} := fun u hu => by
                  have huA := (mem_filter.mp hu).1; have husc := (mem_filter.mp hu).2; rw [hAc8_eq] at huA
                  rcases mem_insert.mp huA with rfl | h1'; exact mem_singleton_self _
                  rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2'] at husc; omega
                have := card_le_card hsub; rw [card_singleton] at this; omega
              · have hsub : (C.A c8).filter (fun v => C.sc U c8 v ≤ 2) ⊆ {v0, w} := fun u hu => by
                  have huA := (mem_filter.mp hu).1; have husc := (mem_filter.mp hu).2; rw [hAc8_eq] at huA
                  rcases mem_insert.mp huA with rfl | h1'; exact mem_insert_self _ _
                  rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2']; exact mem_insert_of_mem (mem_singleton_self _)
                have := (card_le_card hsub).trans (card_le_two); omega

set_option maxHeartbeats 4000000 in
private lemma u3_c7_not_mem_U (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (_hS_ov2_s : ∀ v1 ∈ C.Out, ∀ v2 ∈ C.Out, v1 ≠ v2 →
      ∀ c1 ∈ C.Sch v1, c1 ∈ C.Sch v2 →
      ∀ c2 ∈ C.Sch C.s, c2 ∉ C.Sch v1 → c2 ∉ C.Sch v2 → c2 ∉ C.forb6 v1 →
      C.hit6 v1 c1 ≤ C.hit6 v1 c2 →
      c1 ∈ C.Sch C.s ∨ c1 ∈ C.forb6 C.s)
    (hB0_le2 : (U.filter fun c => C.Bad0 U c).card ≤ 2)
    (hex_mid : ∃ c8 ∈ U \ (U.filter fun c => C.Bad0 U c), (C.A c8 \ C.Out).Nonempty)
    (_hS8_ge4 : 4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card)
    (_hP_ge5 : 5 ≤ C.P.card)
    (_hsd0 : C.dT C.s = 0) (hfs1 : (C.forb6 C.s).card = 1) (hsn3 : C.need6 C.s = 3)
    (c_lo c_7 : Fin 6) (hlo7 : c_lo ≠ c_7) (hlo6 : C.load c_lo ≤ 6) (hc7_7 : C.load c_7 = 7)
    (hS8_eq : (univ.filter fun c : Fin 6 => C.load c = 8) = univ \ {c_lo, c_7}) :
    c_7 ∉ U := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
  have hlo_nU : c_lo ∉ U := fun h => by have := hU_ge7 c_lo h; omega
  have hS8_4 : S8.card = 4 := by rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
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
    obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
    change _ ⊆ S8 at hsub8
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
      have hcb6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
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
  intro hc7U
  have hc7B : c_7 ∈ B0 := mem_filter.mpr ⟨hc7U, (C.fails_imp U (by omega) c_7 hc7U (hfail c_7 hc7U)).resolve_right (fun hF => by have := hF.1; omega)⟩
  have hAc7_Out := (C.bad0_mid_unique U (mem_filter.mp hc7B).2).1 hc7_7
  have hc7_ns : c_7 ∉ C.Sch C.s := fun h => C.s_notMem_Out (hAc7_Out (mem_filter.mpr ⟨C.hsP, h⟩))
  have hUc3 : (univ \ U).card = 3 := by rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hU3]
  have hS8_Uc : (S8 \ U).card = 2 := by
    have h1 : S8 \ U = (univ \ U).erase c_lo := by
      ext x; simp only [mem_sdiff, mem_univ, true_and, mem_erase]
      rw [hS8_eq]; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨hn, hxU⟩ => ⟨fun e => hn (Or.inl e), hxU⟩, fun ⟨hne, hxU⟩ => ⟨by rintro (rfl | rfl); exact hne rfl; exact hxU hc7U, hxU⟩⟩
    rw [h1, card_erase_of_mem (mem_sdiff.mpr ⟨mem_univ c_lo, hlo_nU⟩), hUc3]
  obtain ⟨h1, hh1, h2, hh2, hh12⟩ := one_lt_card.mp (by omega : 1 < (S8 \ U).card)
  have hS8U_eq : S8 \ U = {h1, h2} := (eq_of_subset_of_card_le (insert_subset hh1 (singleton_subset_iff.mpr hh2)) (by rw [card_pair hh12, hS8_Uc])).symm
  have hSs_sub : C.Sch C.s ⊆ ({h1, h2, c_lo} : Finset (Fin 6)) ∪ B0.erase c_7 := fun x hx => by
    by_cases hxU : x ∈ U
    · refine mem_union_right _ (mem_erase.mpr ⟨fun e => hc7_ns (e ▸ hx), ?_⟩)
      by_contra hnxB; exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)
    · by_cases hxlo : x = c_lo
      · exact mem_union_left _ (hxlo ▸ mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)))
      · have hxne7 : x ≠ c_7 := fun e => hxU (e ▸ hc7U)
        have hxS8 : x ∈ S8 \ U := mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [hxlo, hxne7]⟩, hxU⟩
        rw [hS8U_eq] at hxS8; rcases mem_insert.mp hxS8 with rfl | h'; simp; rw [mem_singleton.mp h']; simp
  have hB0er_le1 : (B0.erase c_7).card ≤ 1 := by rw [card_erase_of_mem hc7B]; omega
  obtain ⟨hi, hhi⟩ := card_pos.mp (by
    have hsd := card_sdiff_add_card_inter (C.Sch C.s) ({h1, h2} : Finset (Fin 6))
    have hle : (C.Sch C.s \ {h1, h2}).card ≤ 2 := (card_le_card (fun x hx => by
      have hm := hSs_sub (mem_sdiff.mp hx).1
      rcases mem_union.mp hm with h_l | h_r
      · rcases mem_insert.mp h_l with rfl | h1'; exact absurd (mem_insert_self _ _) (mem_sdiff.mp hx).2
        rcases mem_insert.mp h1' with rfl | h2'; exact absurd (mem_insert_of_mem (mem_singleton_self _)) (mem_sdiff.mp hx).2
        rw [mem_singleton.mp h2']; exact mem_insert_self _ _
      · exact mem_insert_of_mem h_r : C.Sch C.s \ {h1, h2} ⊆ insert c_lo (B0.erase c_7))).trans ((card_insert_le _ _).trans (by omega))
    rw [C.hSch_card C.s, hsn3] at hsd; omega : 0 < (C.Sch C.s ∩ {h1, h2}).card)
  have hhi_s := (mem_inter.mp hhi).1
  have hhi_S8 : hi ∈ S8 := (mem_sdiff.mp (hS8U_eq.symm ▸ (mem_inter.mp hhi).2)).1
  have hhi_nU : hi ∉ U := (mem_sdiff.mp (hS8U_eq.symm ▸ (mem_inter.mp hhi).2)).2
  by_cases hlos : c_lo ∈ C.Sch C.s
  · -- c_lo ∈ Sch s! Split on (Sch s ∩ B0.erase c_7).Nonempty vs empty!
    by_cases hb1_ex : (C.Sch C.s ∩ B0.erase c_7).Nonempty
    · obtain ⟨b1, hb1⟩ := hb1_ex
      have hb1s := (mem_inter.mp hb1).1; have hb1er := (mem_inter.mp hb1).2; have hb1B := mem_of_mem_erase hb1er
      have hB0_2 : B0.card = 2 := by rw [card_erase_of_mem hc7B] at hB0er_le1; have := card_pos.mpr ⟨b1, hb1er⟩; rw [card_erase_of_mem hc7B] at this; omega
      have hB0_eq : B0 = {c_7, b1} := (eq_of_subset_of_card_le (insert_subset hc7B (singleton_subset_iff.mpr hb1B)) (by rw [card_pair (mem_erase.mp hb1er).1.symm, hB0_2])).symm
      obtain ⟨u1, hu1, w, hw⟩ := hex_mid
      have hUB0_eq : U \ B0 = {u1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu1) (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU3, hB0_2])).symm
      have hmid_all : ∀ w' ∈ C.A u1 \ C.Out, C.Sch w' = {u1} ∧ C.q4 w' = 1 ∧ C.colOf w' = c_lo ∧ C.colB w' = some c_7 ∧ C.bSc c_7 = 6 := fun w' hw' => by
        have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2
        have hw'P := (mem_filter.mp hw'A).1; have hw'nes : w' ≠ C.s := fun e => (hFull8_of_nB0 u1 hu1).2.1 (e ▸ hw'A)
        have hSw' : C.Sch w' = {u1} := eq_of_subset_of_card_le (fun t ht => by
          have htU := ((hFull8_of_nB0 u1 hu1).2.2 w' hw').2.1 ht
          by_cases htB : t ∈ B0
          · exfalso; rw [hB0_eq] at htB; rcases mem_insert.mp htB with rfl | h'; exact hw'no (hAc7_Out (mem_filter.mpr ⟨hw'P, ht⟩))
            exact ((C.bad0_mid_unique U (mem_filter.mp hb1B).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hb1s⟩, C.s_notMem_Out⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'nes (mem_singleton.mp h' ▸ ht)
          · exact hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩) (by rw [card_singleton]; exact card_pos.mpr ⟨u1, (mem_filter.mp hw'A).2⟩)
        have hall0 : ∀ t ∈ C.Sch w', C.hit6 w' t = 0 := fun t ht => by rw [hSw'] at ht; rw [mem_singleton.mp ht]; exact ((hFull8_of_nB0 u1 hu1).2.2 w' hw').1
        obtain ⟨_, hq1, _, hfw'⟩ := hclean_w_kill u1 hu1 w' hw' hall0 hi hhi_S8 (by rw [hSw']; exact fun hm => hhi_nU (mem_singleton.mp hm ▸ (mem_sdiff.mp hu1).1)) hhi_s
        obtain ⟨hcol, hcb, hc7_6⟩ := hcol_lo7 hlos w' hw'P hq1 hfw'
        exact ⟨hSw', hq1, hcol, hcb, hc7_6⟩
      obtain ⟨_, hwq1, hw_col, hw_cb, hc7_6⟩ := hmid_all w hw
      have hwP := (mem_filter.mp (mem_sdiff.mp hw).1).1; have hwno := (mem_sdiff.mp hw).2
      have hmid1 : (C.A u1 \ C.Out).card ≤ 1 := by
        by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A u1 \ C.Out).card) w
        obtain ⟨_, _, hw'_col, hw'_cb, _⟩ := hmid_all w' hw'
        exact C.hlin_col w' (mem_filter.mp (mem_sdiff.mp hw').1).1 w hwP hne c_7 hw'_cb hw_cb (hw'_col.trans hw_col.symm)
      rcases C.hbSc_56 b1 with hb1_5 | hb1_6
      · have hb1_Bad := (mem_filter.mp hb1B).2; dsimp only [Bad0] at hb1_Bad; rw [if_neg (by omega)] at hb1_Bad
        have hO2 := hb1_Bad.1
        obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        have hv1P := C.Out_sub_P hv1O; have hv1b1 := (hb1_Bad.2 v1 hv1O).1
        have hb1_8 : C.load b1 = 8 := (mem_filter.mp (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ b1, by
          have h1' : b1 ≠ c_lo := fun e => hlo_nU (e ▸ (mem_filter.mp hb1B).1)
          simp [h1', (mem_erase.mp hb1er).1]⟩ : b1 ∈ S8)).2
        cases hcb : C.colB v1 with
        | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
        | some cb =>
          have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
          by_cases e : cb = c_7
          · exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v1 hv1O hv1q1 (e ▸ hcb) ⟨b1, hv1b1, hb1_8⟩
          · -- cb ≠ c_7 has bSc = 6; if cb = u1 then u1 ∉ Sch v1 => Sch v1 = {b1, c_7} => hit6 v1 c_7 = 1 => v0 ≠ v1 witnesses c_7 => |A c_7| ≥ 2 (load c_7 = 8)!
            by_cases eu : cb = u1
            · have hu1_nv1 : u1 ∉ C.Sch v1 := fun h => disjoint_left.mp (C.hSch_disj v1) h (by rw [C.hforb_eq v1 hv1P, hcb, eu]; simp)
              have hSv1_sub : C.Sch v1 ⊆ {b1, c_7} := fun t ht => by
                have htU := (hb1_Bad.2 v1 hv1O).2.2.1 ht
                by_cases htB : t ∈ B0
                · exact (hB0_eq ▸ htB) |> fun hm => by rcases mem_insert.mp hm with rfl | h'; exact mem_insert_of_mem (mem_singleton_self _); exact mem_insert.mpr (Or.inl (mem_singleton.mp h'))
                · exact absurd (mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩) ▸ ht) hu1_nv1
              have hSv1_eq : C.Sch v1 = {b1, c_7} := eq_of_subset_of_card_le hSv1_sub (by rw [card_pair (mem_erase.mp hb1er).1, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])
              have hv1c7 : c_7 ∈ C.Sch v1 := hSv1_eq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
              have hv1c7_1 : C.hit6 v1 c_7 = 1 := by
                by_contra hn; have h0 : C.hit6 v1 c_7 = 0 := by have := C.hhit_01 v1 c_7; omega
                exact (mem_erase.mp hb1er).1 (C.zero_hit_eq_of_q4 v1 hv1P hv1q1 hv1b1 (hb1_Bad.2 v1 hv1O).2.1 hv1c7 h0)
              have hc7_Bad := (mem_filter.mp hc7B).2; dsimp only [Bad0] at hc7_Bad; rw [if_pos hc7_6] at hc7_Bad
              obtain ⟨v0, hv0O, hv0c7, hv0h0, _, _⟩ := hc7_Bad
              have hv0ne : v0 ≠ v1 := fun e' => by rw [e'] at hv0h0; omega
              have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨C.Out_sub_P hv0O, hv0c7⟩)
                (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, hv1c7⟩)) : ({v0, v1} : Finset (Fin 13)) ⊆ C.A c_7)
              rw [card_pair hv0ne] at h2; dsimp only [load, A] at h2 hc7_7; omega
            · have hu1_5 : C.bSc u1 = 5 := C.bSc_eq5_of_ne_two_b6 (Ne.symm e) hc7_6 hcb6 (fun e' => (mem_sdiff.mp hu1).2 (e' ▸ hc7B)) (Ne.symm eu)
              have hAu1_3 : (C.A u1).card = 3 := by have := (hFull8_of_nB0 u1 hu1).1; dsimp only [load] at this; omega
              have hOut_sub : C.Out ⊆ C.A u1 := by
                have hsd := card_sdiff_add_card_inter (C.A u1) C.Out
                have hle := card_le_card (inter_subset_right (s₁ := C.A u1) (s₂ := C.Out))
                have hi2 : (C.A u1 ∩ C.Out).card = 2 := by omega
                exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
              have hv1u1 : u1 ∈ C.Sch v1 := (mem_filter.mp (hOut_sub hv1O)).2
              have hu1_neb1 : u1 ≠ b1 := fun e' => (mem_sdiff.mp hu1).2 (e' ▸ hb1B)
              have hSv1_eq : C.Sch v1 = {u1, b1} := (eq_of_subset_of_card_le (insert_subset hv1u1 (singleton_subset_iff.mpr hv1b1))
                (by rw [card_pair hu1_neb1, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
              obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1b1 (hb1_Bad.2 v1 hv1O).2.1
              have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ S8 \ {u1, b1} := fun t ht =>
                mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, hSv1_eq ▸ (mem_sdiff.mp ht).2⟩
              have hS8_2 : (S8 \ {u1, b1}).card = 2 := by
                rw [card_sdiff_of_subset (insert_subset (hUB0_sub_S8 hu1) (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ b1, hb1_8⟩))), hS8_4, card_pair hu1_neb1]
              have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = S8 \ {u1, b1} := eq_of_subset_of_card_le hsub (by omega)
              have hfv1_sub : C.forb6 v1 ⊆ {c_lo, c_7} := fun t htf => by
                by_contra hn
                have htS8 : t ∈ S8 := hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ t, hn⟩
                by_cases hm : t ∈ ({u1, b1} : Finset (Fin 6))
                · exact disjoint_left.mp (C.hSch_disj v1) (hSv1_eq.symm ▸ hm) htf
                · have htm : t ∈ (univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1 := heq.symm ▸ mem_sdiff.mpr ⟨htS8, hm⟩
                  exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp htm).1).2).2 htf
              have hfv1_eq : C.forb6 v1 = {c_lo, c_7} := eq_of_subset_of_card_le hfv1_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v1 hv1P hv1q1])
              obtain ⟨_, hv1_cb, _⟩ := hcol_lo7 hlos v1 hv1P hv1q1 hfv1_eq
              exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v1 hv1O hv1q1 hv1_cb ⟨b1, hv1b1, hb1_8⟩
      · -- bSc b1 = 6 AND bSc c_7 = 6 => bSc u1 = 5 (|A u1| = 3), |A u1 \ Out| ≤ 1 => Out.card = 2, Out ⊆ A u1!
        have hu1_5 : C.bSc u1 = 5 := C.bSc_eq5_of_ne_two_b6 (mem_erase.mp hb1er).1 hb1_6 hc7_6 (fun e => (mem_sdiff.mp hu1).2 (e ▸ hb1B)) (fun e => (mem_sdiff.mp hu1).2 (e ▸ hc7B))
        have hAu1_3 : (C.A u1).card = 3 := by have := (hFull8_of_nB0 u1 hu1).1; dsimp only [load] at this; omega
        have hO2 : C.Out.card = 2 := by
          have hsd := card_sdiff_add_card_inter (C.A u1) C.Out
          have hle := card_le_card (inter_subset_right (s₁ := C.A u1) (s₂ := C.Out)); have := C.hOut_le2; omega
        have hOut_sub : C.Out ⊆ C.A u1 := by
          have hsd := card_sdiff_add_card_inter (C.A u1) C.Out
          have hle := card_le_card (inter_subset_right (s₁ := C.A u1) (s₂ := C.Out))
          have hi2 : (C.A u1 ∩ C.Out).card = 2 := by omega
          exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
        obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        have hv1P := C.Out_sub_P hv1O; have hv1u1 : u1 ∈ C.Sch v1 := (mem_filter.mp (hOut_sub hv1O)).2
        cases hcb : C.colB v1 with
        | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb).2; omega
        | some cb =>
          have hcb6 := (C.hcolB_some v1 hv1P cb hcb).2.2.mp hv1q1
          by_cases e : cb = c_7
          · exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v1 hv1O hv1q1 (e ▸ hcb) ⟨u1, hv1u1, (hFull8_of_nB0 u1 hu1).1⟩
          · have hcb_b1 : cb = b1 := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 (mem_erase.mp hb1er).1 hb1_6 hc7_6 hne e; omega
            have hb1_nv1 : b1 ∉ C.Sch v1 := fun h => disjoint_left.mp (C.hSch_disj v1) h (by rw [C.hforb_eq v1 hv1P, hcb, hcb_b1]; simp)
            obtain ⟨v0, hv0O, hv0ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v1
            have hv0P := C.Out_sub_P hv0O
            have hb1_Bad := (mem_filter.mp hb1B).2; dsimp only [Bad0] at hb1_Bad; rw [if_pos hb1_6] at hb1_Bad
            obtain ⟨vb, hvbO, hvbb, hvbh0, hvbsub, _⟩ := hb1_Bad
            have hvb_v0 : vb = v0 := by
              have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
              exact (mem_insert.mp (hOp ▸ hvbO)).resolve_left (fun e' => by rw [e'] at hvbb; exact hb1_nv1 hvbb) |> mem_singleton.mp
            rw [hvb_v0] at hvbb hvbh0 hvbsub
            by_cases hv0q1 : C.q4 v0 = 1
            · cases hcb0 : C.colB v0 with
              | none => have := (C.hcolB_none.2 v0 hv0P (C.hOut_d1 v0 hv0O) hcb0).2; omega
              | some cb0 =>
                have hcb06 := (C.hcolB_some v0 hv0P cb0 hcb0).2.2.mp hv0q1
                have hne_b1 : cb0 ≠ b1 := fun e' => disjoint_left.mp (C.hSch_disj v0) hvbb (by rw [C.hforb_eq v0 hv0P, hcb0, e']; simp)
                have hcb0_7 : cb0 = c_7 := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 (mem_erase.mp hb1er).1 hb1_6 hc7_6 hne_b1 hne; omega
                exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v0 hv0O hv0q1 (hcb0_7 ▸ hcb0) ⟨u1, (mem_filter.mp (hOut_sub hv0O)).2, (hFull8_of_nB0 u1 hu1).1⟩
            · have hv0q0 : C.q4 v0 = 0 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
              have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvbsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
              have hc7_nv1 : c_7 ∉ C.Sch v1 := fun h => by
                have h2 := card_le_card (insert_subset (mem_filter.mpr ⟨hv0P, hSv0_eq.symm ▸ hc7U⟩)
                  (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, h⟩)) : ({v0, v1} : Finset (Fin 13)) ⊆ C.A c_7)
                rw [card_pair hv0ne] at h2; dsimp only [load, A] at h2 hc7_7; omega
              have hSv1_U : C.Sch v1 ∩ U = {u1} := eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hv1u1, (mem_sdiff.mp hu1).1⟩, fun t ht => by
                have htU := (mem_inter.mp ht).2
                by_cases htB : t ∈ B0
                · exfalso; rw [hB0_eq] at htB; rcases mem_insert.mp htB with rfl | h'; exact hc7_nv1 (mem_inter.mp ht).1
                  exact hb1_nv1 (mem_singleton.mp h' ▸ (mem_inter.mp ht).1)
                · exact mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩)⟩
              have hv1u1_1 : C.hit6 v1 u1 = 1 := by
                by_contra hn; have h0 : C.hit6 v1 u1 = 0 := by have := C.hhit_01 v1 u1; omega
                obtain ⟨h2_lb, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1u1 h0
                have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {h1, h2} := fun t ht => by
                  have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; have := (hFull8_of_nB0 u1 hu1).1; omega
                  have htnU : t ∉ U := fun htU => by
                    by_cases htB : t ∈ B0
                    · rw [hB0_eq] at htB; rcases mem_insert.mp htB with rfl | h'; omega
                      exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp ht).1).2).2 (by rw [C.hforb_eq v1 hv1P, hcb, hcb_b1, mem_singleton.mp h']; simp)
                    · exact (mem_sdiff.mp ht).2 (mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩) ▸ hv1u1)
                  exact hS8U_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, ht8⟩, htnU⟩
                have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = {h1, h2} := eq_of_subset_of_card_le hsub (by rw [card_pair hh12]; omega)
                have hSv1_sub : C.Sch v1 ⊆ {u1} := fun t ht => by
                  by_cases htU : t ∈ U
                  · exact mem_singleton.mpr (mem_singleton.mp (hSv1_U ▸ mem_inter.mpr ⟨ht, htU⟩))
                  · exfalso
                    by_cases htl : t = c_lo
                    · have : v1 ∈ C.A c_lo := mem_filter.mpr ⟨hv1P, htl ▸ ht⟩
                      rw [(hlo_s_info hlos).2.2.1] at this; exact C.s_notMem_Out (mem_singleton.mp this ▸ hv1O)
                    · have htne7 : t ≠ c_7 := fun e' => htU (e' ▸ hc7U)
                      have htS8 : t ∈ S8 \ U := mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [htl, htne7]⟩, htU⟩
                      exact (mem_sdiff.mp (heq.symm ▸ hS8U_eq ▸ htS8)).2 ht
                have h1le := card_le_card hSv1_sub; rw [card_singleton, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1] at h1le; omega
              have hsc_v1 : 3 ≤ C.sc U u1 v1 := by dsimp only [sc]; rw [C.hOut_d1 v1 hv1O, hv1q1, hu1_5, hv1u1_1, hSv1_U, card_singleton]; omega
              have hsc_w : 2 ≤ C.sc U u1 w := by
                dsimp only [sc]; rw [hmid_dT1 u1 hu1 w hw, hwq1, hu1_5, (hmid_all w hw).1]
                have : ({u1} ∩ U).card = 1 := by rw [inter_eq_left.mpr (singleton_subset_iff.mpr (mem_sdiff.mp hu1).1), card_singleton]
                rw [this]; omega
              have hsc_v0 : 1 ≤ C.sc U u1 v0 := by dsimp only [sc]; rw [C.hOut_d1 v0 hv0O, hv0q0, hu1_5, hSv0_eq, inter_self, hU3]; omega
              have hAu1_eq : C.A u1 = {v0, v1, w} := (eq_of_subset_of_card_le
                (insert_subset (hOut_sub hv0O) (insert_subset (hOut_sub hv1O) (singleton_subset_iff.mpr (mem_sdiff.mp hw).1)))
                (by have h1' : v0 ≠ w := fun e' => hwno (e' ▸ hv0O); have h2' : v1 ≠ w := fun e' => hwno (e' ▸ hv1O)
                    rw [card_insert_of_notMem (by simp [hv0ne, h1']), card_pair h2', hAu1_3])).symm
              obtain ⟨k, hk⟩ := hfail u1 (mem_sdiff.mp hu1).1
              by_cases hk0 : k = 0
              · have he : (C.A u1).filter (fun z => C.sc U u1 z ≤ k) = ∅ := filter_eq_empty_iff.mpr fun z hz => by
                  rw [hAu1_eq] at hz; rcases mem_insert.mp hz with rfl | h1'; omega
                  rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2']; omega
                rw [he, card_empty] at hk; omega
              · by_cases hk1 : k = 1
                · have hsub : (C.A u1).filter (fun z => C.sc U u1 z ≤ k) ⊆ {v0} := fun z hz => by
                    have hzA := (mem_filter.mp hz).1; have hzs := (mem_filter.mp hz).2
                    rw [hAu1_eq] at hzA; rcases mem_insert.mp hzA with rfl | h1'; exact mem_singleton_self _
                    rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2'] at hzs; omega
                  have := card_le_card hsub; rw [card_singleton] at this; omega
                · by_cases hk2 : k = 2
                  · have hsub : (C.A u1).filter (fun z => C.sc U u1 z ≤ k) ⊆ (C.A u1).erase v1 := fun z hz =>
                      mem_erase.mpr ⟨fun e' => by rw [e'] at hz; have := (mem_filter.mp hz).2; omega, (mem_filter.mp hz).1⟩
                    have := card_le_card hsub; rw [card_erase_of_mem (hOut_sub hv1O), hAu1_3] at this; omega
                  · have := card_le_card (filter_subset (fun z => C.sc U u1 z ≤ k) (C.A u1)); omega
    · -- (Sch s ∩ B0.erase c_7) = ∅ => Sch s = {h1, h2, c_lo}!
      rw [not_nonempty_iff_eq_empty] at hb1_ex
      have hSs_eq : C.Sch C.s = {h1, h2, c_lo} := eq_of_subset_of_card_le
        (fun x hx => (mem_union.mp (hSs_sub hx)).resolve_right fun h => notMem_empty x (hb1_ex ▸ mem_inter.mpr ⟨hx, h⟩))
        (by have h1l : h1 ≠ c_lo := fun e => by have := (mem_filter.mp (mem_sdiff.mp hh1).1).2; rw [e] at this; omega
            have h2l : h2 ≠ c_lo := fun e => by have := (mem_filter.mp (mem_sdiff.mp hh2).1).2; rw [e] at this; omega
            rw [card_insert_of_notMem (by simp [hh12, h1l]), card_pair h2l, C.hSch_card C.s, hsn3])
      have hh1_s : h1 ∈ C.Sch C.s := hSs_eq.symm ▸ mem_insert_self _ _
      have hh2_s : h2 ∈ C.Sch C.s := hSs_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
      by_cases hB1 : B0.card = 1
      · -- B0 = {c_7}, U \ B0 = {u1, u2} (size 2)! Every w ∈ A u \ Out is clean => u ∈ forb6 s AND colOf w = c_lo, colB w = some c_7, bSc c_7 = 6!
        have hB0_eq : B0 = {c_7} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc7B) (by rw [card_singleton, hB1])).symm
        have hUB0_2 : (U \ B0).card = 2 := by rw [card_sdiff_of_subset hB0_sub, hU3, hB1]
        obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U \ B0).card)
        have hmid_all : ∀ u ∈ U \ B0, ∀ w ∈ C.A u \ C.Out, u ∈ C.forb6 C.s ∧ C.colOf w = c_lo ∧ C.colB w = some c_7 ∧ C.bSc c_7 = 6 := fun u hu w hw => by
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2; have hwP := (mem_filter.mp hwA).1
          have hall0 : ∀ t ∈ C.Sch w, C.hit6 w t = 0 := fun t ht => by
            have htU := ((hFull8_of_nB0 u hu).2.2 w hw).2.1 ht
            have hntB : t ∉ B0 := fun htB => hwno (hAc7_Out (mem_filter.mpr ⟨hwP, mem_singleton.mp (hB0_eq ▸ htB) ▸ ht⟩))
            exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ht⟩, hwno⟩)).1
          have hh1_nw : h1 ∉ C.Sch w := fun h => (mem_sdiff.mp hh1).2 (((hFull8_of_nB0 u hu).2.2 w hw).2.1 h)
          obtain ⟨_, hwq1, hu_fs, hfw⟩ := hclean_w_kill u hu w hw hall0 h1 (mem_sdiff.mp hh1).1 hh1_nw hh1_s
          obtain ⟨hcol, hcb, hc7_6⟩ := hcol_lo7 hlos w hwP hwq1 hfw
          exact ⟨hu_fs, hcol, hcb, hc7_6⟩
        have hkill_Out : ∀ a b : Fin 6, a ∈ U \ B0 → b ∈ U \ B0 → a ≠ b → C.A a ⊆ C.Out → (C.A b \ C.Out).Nonempty → False :=
          fun a b ha hb hab hAa_Out ⟨w, hw⟩ => by
            obtain ⟨_, hw_col, hw_cb, hc7_6⟩ := hmid_all b hb w hw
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
              have hcb6 := (C.hcolB_some v1 (C.Out_sub_P hv1O) cb hcb).2.2.mp hv1q
              have hne_a : cb ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (by rw [C.hforb_eq v1 (C.Out_sub_P hv1O), hcb, e]; simp)
              have ha_ne7 : a ≠ c_7 := fun e => (mem_sdiff.mp ha).2 (e ▸ hc7B)
              have hcb_7 : cb = c_7 := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 hba6 hc7_6 hne_a hne; omega
              exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, (mem_sdiff.mp hw).2⟩)
                hw_col hw_cb v1 hv1O hv1q (hcb_7 ▸ hcb) ⟨a, hv1a, ha8⟩
        by_cases h1ne : (C.A u1 \ C.Out).Nonempty
        · by_cases h2ne : (C.A u2 \ C.Out).Nonempty
          · obtain ⟨w1, hw1⟩ := h1ne; obtain ⟨w2, hw2⟩ := h2ne
            have := card_le_card (insert_subset (hmid_all u1 hu1 w1 hw1).1 (singleton_subset_iff.mpr (hmid_all u2 hu2 w2 hw2).1))
            rw [card_pair hu12, hfs1] at this; omega
          · exact hkill_Out u2 u1 hu2 hu1 hu12.symm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h2ne)) h1ne
        · by_cases h2ne : (C.A u2 \ C.Out).Nonempty
          · exact hkill_Out u1 u2 hu1 hu2 hu12 (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne)) h2ne
          · exact hno_two_Out u1 u2 hu12 (hFull8_of_nB0 u1 hu1).1 (hFull8_of_nB0 u2 hu2).1
              ⟨sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne), sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h2ne)⟩
      · -- B0.card = 2 (B0 = {c_7, b1}), U \ B0 = {u1}, Sch s = {h1, h2, c_lo}!
        have hB0_2 : B0.card = 2 := by have : 1 ≤ B0.card := card_pos.mpr ⟨c_7, hc7B⟩; omega
        obtain ⟨b1, hb1B, hb1_ne7⟩ := exists_mem_ne (by omega : 1 < B0.card) c_7
        obtain ⟨u1, hu1, w, hw⟩ := hex_mid
        have hFc := hFull8_of_nB0 u1 hu1
        have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
        have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
        have hwd := hmid_dT1 u1 hu1 w hw; have hwh0 := (hFc.2.2 w hw).1
        have hu1_fs : u1 ∈ C.forb6 C.s := by
          have hHw_sub : (univ.filter fun t => C.hit6 w t = 1) \ C.Sch w ⊆ S8 \ C.Sch w := fun t ht =>
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by
              have hle := C.hS1 w hwP hwnes u1 (mem_filter.mp hwA).2 hwh0 t (mem_sdiff.mp ht).2 (mem_filter.mp (mem_sdiff.mp ht).1).2
              have h8 := C.load_le8 t; have hu18 := hFc.1; dsimp only [load, A] at hu18 h8 ⊢; omega⟩, (mem_sdiff.mp ht).2⟩
          have hne_int : (((univ.filter fun t => C.hit6 w t = 1) \ C.Sch w) ∩ {h1, h2}).Nonempty := by
            by_contra he; rw [not_nonempty_iff_eq_empty] at he
            have hsub : (univ.filter fun t => C.hit6 w t = 1) \ C.Sch w ⊆ (S8 \ {h1, h2}) \ C.Sch w := fun t ht =>
              mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(mem_sdiff.mp (hHw_sub ht)).1, fun hm => notMem_empty t (he ▸ mem_inter.mpr ⟨ht, hm⟩)⟩, (mem_sdiff.mp ht).2⟩
            have hsub_in : C.Sch w ⊆ S8 \ {h1, h2} := fun t ht => by
              have htU := (hFc.2.2 w hw).2.1 ht
              have htne7 : t ≠ c_7 := fun e => hwno (hAc7_Out (mem_filter.mpr ⟨hwP, e ▸ ht⟩))
              have htne_lo : t ≠ c_lo := fun e => hlo_nU (e ▸ htU)
              exact mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ t, by simp [htne_lo, htne7]⟩, fun hm => (mem_sdiff.mp (hS8U_eq.symm ▸ hm)).2 htU⟩
            have hS8_er : (S8 \ {h1, h2}).card = 2 := by rw [card_sdiff_of_subset (hS8U_eq ▸ sdiff_subset), hS8_4, card_pair hh12]
            have hle_rhs := card_le_card hsub; rw [card_sdiff_of_subset hsub_in, hS8_er, C.hSch_card w] at hle_rhs
            have hhlb := C.hhit_lb w hwP; rw [hwd] at hhlb
            have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 w t = 1) (C.Sch w)
            have hi_le : ((univ.filter fun t => C.hit6 w t = 1) ∩ C.Sch w).card ≤ C.need6 w - 1 := by
              have hsub' : (univ.filter fun t => C.hit6 w t = 1) ∩ C.Sch w ⊆ (C.Sch w).erase u1 := fun t ht =>
                mem_erase.mpr ⟨fun e => by have := (mem_filter.mp (mem_inter.mp ht).1).2; rw [e, hwh0] at this; omega, (mem_inter.mp ht).2⟩
              have := card_le_card hsub'; rw [card_erase_of_mem (mem_filter.mp hwA).2, C.hSch_card w] at this; exact this
            have hwn := C.hneed w; rw [if_pos hwP, if_neg hwno, if_neg hwnes, hwd] at hwn; have := C.hq_le w hwP; omega
          obtain ⟨hj, hhj⟩ := hne_int
          have hjs : hj ∈ C.Sch C.s := by rcases mem_insert.mp (mem_inter.mp hhj).2 with rfl | h'; exact hh1_s; rw [mem_singleton.mp h']; exact hh2_s
          exact (C.hS_s w hwP hwnes u1 (mem_filter.mp hwA).2 hwh0 hj hjs (mem_sdiff.mp (mem_inter.mp hhj).1).2
            (mem_filter.mp (mem_sdiff.mp (mem_inter.mp hhj).1).1).2).resolve_left (fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩))
        have hget_B0_fs : ∀ b ∈ B0, ∃ v ∈ C.Out, b ∈ C.Sch v ∧ C.hit6 v b = 0 ∧ C.Sch v ⊆ U := fun b hb => by
          have hB := (mem_filter.mp hb).2; dsimp only [Bad0] at hB
          rcases C.hbSc_56 b with h5 | h6
          · rw [if_neg (by omega)] at hB; obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
            exact ⟨v, hvo, (hB.2 v hvo).1, (hB.2 v hvo).2.1, (hB.2 v hvo).2.2.1⟩
          · rw [if_pos h6] at hB; obtain ⟨v, hvo, hbS, h0, hsub, _⟩ := hB; exact ⟨v, hvo, hbS, h0, hsub⟩
        have hkill_b_hit : ∀ b ∈ B0, ∀ v ∈ C.Out, b ∈ C.Sch v → C.hit6 v b = 0 → C.Sch v ⊆ U →
            (∃ hj ∈ ({h1, h2} : Finset (Fin 6)), C.hit6 v hj = 1) → False := fun b hb v hvo hbS hbh0 hvsub ⟨hj, hhj, hj1⟩ => by
          have hjs : hj ∈ C.Sch C.s := by rcases mem_insert.mp hhj with rfl | h'; exact hh1_s; rw [mem_singleton.mp h']; exact hh2_s
          have hjnU : hj ∉ U := (mem_sdiff.mp (hS8U_eq.symm ▸ hhj)).2
          have hb_ns : b ∉ C.Sch C.s := fun hbs => by
            rw [hSs_eq] at hbs; rcases mem_insert.mp hbs with rfl | h1'; exact (mem_sdiff.mp hh1).2 (mem_filter.mp hb).1
            rcases mem_insert.mp h1' with rfl | h2'; exact (mem_sdiff.mp hh2).2 (mem_filter.mp hb).1
            exact hlo_nU (mem_singleton.mp h2' ▸ (mem_filter.mp hb).1)
          have hb_fs : b ∈ C.forb6 C.s := (C.hS_s v (C.Out_sub_P hvo) (fun e => C.s_notMem_Out (e ▸ hvo)) b hbS hbh0 hj hjs (fun h => hjnU (hvsub h)) hj1).resolve_left hb_ns
          have hne : b ≠ u1 := fun e => (mem_sdiff.mp hu1).2 (e ▸ hb)
          have := card_le_card (insert_subset hb_fs (singleton_subset_iff.mpr hu1_fs)); rw [card_pair hne, hfs1] at this; omega
        obtain ⟨vb1, hvb1O, hvb1S, hvb1_0, hvb1sub⟩ := hget_B0_fs b1 hb1B
        have hvb1P := C.Out_sub_P hvb1O
        have hb1_8 : C.load b1 = 8 := (mem_filter.mp (hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ b1, by
          have h1' : b1 ≠ c_lo := fun e => hlo_nU (e ▸ (mem_filter.mp hb1B).1)
          simp [h1', hb1_ne7]⟩ : b1 ∈ S8)).2
        by_cases hq1 : C.q4 vb1 = 1
        · obtain ⟨h2_lb, hge⟩ := C.out_q1_hit_lb hvb1O hq1 hvb1S hvb1_0
          have hsub : (univ.filter fun t => C.hit6 vb1 t = 1) \ C.Sch vb1 ⊆ {u1, h1, h2} := fun t ht => by
            have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; omega
            by_cases htU : t ∈ U
            · have htne7 : t ≠ c_7 := fun e => by rw [e] at ht8; omega
              have htneb1 : t ≠ b1 := fun e => (mem_sdiff.mp ht).2 (e ▸ hvb1S)
              have htnB : t ∉ B0 := fun htB => by
                have hBp : B0 = {c_7, b1} := (eq_of_subset_of_card_le (insert_subset hc7B (singleton_subset_iff.mpr hb1B)) (by rw [card_pair hb1_ne7.symm, hB0_2])).symm
                rw [hBp] at htB; rcases mem_insert.mp htB with rfl | h'; exact htne7 rfl; exact htneb1 (mem_singleton.mp h')
              have hUB0_eq : U \ B0 = {u1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu1) (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU3, hB0_2])).symm
              have htu1 : t = u1 := mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htnB⟩)
              rw [htu1]; exact mem_insert_self _ _
            · exact mem_insert_of_mem (hS8U_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, ht8⟩, htU⟩)
          obtain ⟨hj, hhj, hj_ne⟩ := exists_mem_ne (by omega : 1 < ((univ.filter fun t => C.hit6 vb1 t = 1) \ C.Sch vb1).card) u1
          have hhj_in : hj ∈ ({h1, h2} : Finset (Fin 6)) := (mem_insert.mp (hsub hhj)).resolve_left hj_ne
          exact hkill_b_hit b1 hb1B vb1 hvb1O hvb1S hvb1_0 hvb1sub ⟨hj, hhj_in, (mem_filter.mp (mem_sdiff.mp hhj).1).2⟩
        · -- q4 vb1 = 0 => Sch vb1 = U! If hit6 vb1 c_7 = 0 then |hit vb1 \ U| ≥ 1 (in S8 \ U = {h1, h2}) => kill!
          have hq0 : C.q4 vb1 = 0 := by have := C.hq_le vb1 hvb1P; have := C.hOut_d1 vb1 hvb1O; omega
          have hSvb1 : C.Sch vb1 = U := eq_of_subset_of_card_le hvb1sub (by rw [C.hSch_card vb1, C.hneed vb1, if_pos hvb1P, if_pos hvb1O, hq0, hU3])
          by_cases hc7_0 : C.hit6 vb1 c_7 = 0
          · obtain ⟨hj, hhj⟩ := card_pos.mp (by
              have hhlb := C.hhit_lb vb1 hvb1P; rw [C.hOut_d1 vb1 hvb1O, hq0] at hhlb
              have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 vb1 t = 1) U
              have hi1 : ((univ.filter fun t => C.hit6 vb1 t = 1) ∩ U).card ≤ 1 := by
                have hUB0_eq : U \ B0 = {u1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hu1) (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU3, hB0_2])).symm
                have hsub' : (univ.filter fun t => C.hit6 vb1 t = 1) ∩ U ⊆ {u1} := fun t ht => by
                  have htU := (mem_inter.mp ht).2
                  by_cases htB : t ∈ B0
                  · exfalso; have hBp : B0 = {c_7, b1} := (eq_of_subset_of_card_le (insert_subset hc7B (singleton_subset_iff.mpr hb1B)) (by rw [card_pair hb1_ne7.symm, hB0_2])).symm
                    rw [hBp] at htB; rcases mem_insert.mp htB with rfl | h'; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
                    rw [mem_singleton.mp h'] at ht; have := (mem_filter.mp (mem_inter.mp ht).1).2; omega
                  · exact hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩
                exact (card_le_card hsub').trans (by simp)
              omega : 0 < ((univ.filter fun t => C.hit6 vb1 t = 1) \ U).card)
            have hj8 : C.load hj = 8 := by
              have hle := C.hS1 vb1 hvb1P (fun e => C.s_notMem_Out (e ▸ hvb1O)) b1 hvb1S hvb1_0 hj (hSvb1.symm ▸ (mem_sdiff.mp hhj).2) (mem_filter.mp (mem_sdiff.mp hhj).1).2
              have h8 := C.load_le8 hj; dsimp only [load, A] at hb1_8 h8 ⊢; omega
            have hhj_in : hj ∈ ({h1, h2} : Finset (Fin 6)) := hS8U_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ hj, hj8⟩, (mem_sdiff.mp hhj).2⟩
            exact hkill_b_hit b1 hb1B vb1 hvb1O hvb1S hvb1_0 hvb1sub ⟨hj, hhj_in, (mem_filter.mp (mem_sdiff.mp hhj).1).2⟩
          · obtain ⟨vc7, hvc7O, hvc7S, hvc7_0, hvc7sub⟩ := hget_B0_fs c_7 hc7B
            have hvc7_ne : vc7 ≠ vb1 := fun e => hc7_0 (e ▸ hvc7_0)
            have hvc7P := C.Out_sub_P hvc7O
            have hvc7q1 : C.q4 vc7 = 1 := by
              by_contra hne; have hq0' : C.q4 vc7 = 0 := by have := C.hq_le vc7 hvc7P; have := C.hOut_d1 vc7 hvc7O; omega
              have hsub : ({vb1, vc7} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
                insert_subset (mem_filter.mpr ⟨hvb1O, hq0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvc7O, hq0'⟩))
              have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hvc7_ne.symm] at this; omega
            obtain ⟨h2', hge'⟩ := C.out_q1_hit_lb hvc7O hvc7q1 hvc7S hvc7_0
            obtain ⟨hj, hhj⟩ := card_pos.mp (by
              have hsd := card_sdiff_add_card_inter ((univ.filter fun t => C.hit6 vc7 t = 1) \ C.Sch vc7) U
              have hi1 : (((univ.filter fun t => C.hit6 vc7 t = 1) \ C.Sch vc7) ∩ U).card ≤ 1 := by
                have hsub : ((univ.filter fun t => C.hit6 vc7 t = 1) \ C.Sch vc7) ∩ U ⊆ U \ C.Sch vc7 := fun t ht =>
                  mem_sdiff.mpr ⟨(mem_inter.mp ht).2, (mem_sdiff.mp (mem_inter.mp ht).1).2⟩
                have hle := card_le_card hsub
                rw [card_sdiff_of_subset hvc7sub, hU3, C.hSch_card vc7, C.hneed vc7, if_pos hvc7P, if_pos hvc7O, hvc7q1] at hle; exact hle
              omega : 0 < (((univ.filter fun t => C.hit6 vc7 t = 1) \ C.Sch vc7) \ U).card)
            have hj_m := (mem_sdiff.mp hhj).1; have hj_nU := (mem_sdiff.mp hhj).2
            have hj_ge7 : 7 ≤ C.load hj := hc7_7 ▸ hge' hj hj_m
            have hj_nelo : hj ≠ c_lo := fun e => by have := (hlo_s_info hlos).2.1; rw [e] at hj_ge7; omega
            have hj_ne7 : hj ≠ c_7 := fun e => hj_nU (e ▸ hc7U)
            have hj_S8 : hj ∈ S8 \ U := mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ hj, by simp [hj_nelo, hj_ne7]⟩, hj_nU⟩
            exact hkill_b_hit c_7 hc7B vc7 hvc7O hvc7S hvc7_0 hvc7sub ⟨hj, hS8U_eq ▸ hj_S8, (mem_filter.mp (mem_sdiff.mp hj_m).1).2⟩
  · -- c_lo ∉ Sch s => ∀ c ∈ S8, c ∉ forb6 s!
    obtain ⟨c8, hc8, w, hw⟩ := hex_mid
    have hFc := hFull8_of_nB0 c8 hc8
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_cases hclean : ∀ t ∈ C.Sch w, C.hit6 w t = 0
    · have hhi_nw : hi ∉ C.Sch w := fun h => hhi_nU ((hFc.2.2 w hw).2.1 h)
      exact hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) (hclean_w_kill c8 hc8 w hw hclean hi hhi_S8 hhi_nw hhi_s).2.2.1
    · push Not at hclean; obtain ⟨b1, hb1w, hb1h1⟩ := hclean
      have hb1U := (hFc.2.2 w hw).2.1 hb1w
      have hb1B : b1 ∈ B0 := by
        by_contra hn; have := ((hFull8_of_nB0 b1 (mem_sdiff.mpr ⟨hb1U, hn⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb1w⟩, hwno⟩)).1; omega
      have hb1_ne7 : b1 ≠ c_7 := fun e => hwno (hAc7_Out (mem_filter.mpr ⟨hwP, e ▸ hb1w⟩))
      have hb1_ns : b1 ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hb1B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb1w⟩, hwno⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
      have hB0er_eq : B0.erase c_7 = {b1} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_erase.mpr ⟨hb1_ne7, hb1B⟩)) (by rw [card_singleton]; exact hB0er_le1)).symm
      have hSs_sub2 : C.Sch C.s ⊆ {h1, h2} := fun t ht => by
        rcases mem_union.mp (hSs_sub ht) with hl | hr
        · rcases mem_insert.mp hl with rfl | h1'; exact mem_insert_self _ _
          rcases mem_insert.mp h1' with rfl | h2'; exact mem_insert_of_mem (mem_singleton_self _)
          exact absurd (mem_singleton.mp h2' ▸ ht) hlos
        · exact absurd (mem_singleton.mp (hB0er_eq ▸ hr) ▸ ht) hb1_ns
      have := card_le_card hSs_sub2; rw [C.hSch_card C.s, hsn3, card_pair hh12] at this; omega

set_option maxHeartbeats 4000000 in
private lemma u3_step7_sU_ne (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (_hS_ov2_s : ∀ v1 ∈ C.Out, ∀ v2 ∈ C.Out, v1 ≠ v2 →
      ∀ c1 ∈ C.Sch v1, c1 ∈ C.Sch v2 →
      ∀ c2 ∈ C.Sch C.s, c2 ∉ C.Sch v1 → c2 ∉ C.Sch v2 → c2 ∉ C.forb6 v1 →
      C.hit6 v1 c1 ≤ C.hit6 v1 c2 →
      c1 ∈ C.Sch C.s ∨ c1 ∈ C.forb6 C.s)
    (hB0_le2 : (U.filter fun c => C.Bad0 U c).card ≤ 2)
    (hex_mid : ∃ c8 ∈ U \ (U.filter fun c => C.Bad0 U c), (C.A c8 \ C.Out).Nonempty)
    (_hS8_ge4 : 4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card)
    (_hP_ge5 : 5 ≤ C.P.card)
    (_hsd0 : C.dT C.s = 0) (hfs1 : (C.forb6 C.s).card = 1) (hsn3 : C.need6 C.s = 3)
    (c_lo c_7 : Fin 6) (hlo7 : c_lo ≠ c_7) (hlo6 : C.load c_lo ≤ 6) (hc7_7 : C.load c_7 = 7)
    (hS8_eq : (univ.filter fun c : Fin 6 => C.load c = 8) = univ \ {c_lo, c_7})
    (hc7_nU : c_7 ∉ U) (hlos : c_lo ∈ C.Sch C.s)
    (hsU_ne : (C.Sch C.s ∩ U).Nonempty) : False := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
  have hlo_nU : c_lo ∉ U := fun h => by have := hU_ge7 c_lo h; omega
  have hS8_4 : S8.card = 4 := by rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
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
    obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
    change _ ⊆ S8 at hsub8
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
      have hcb6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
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
  have hU_sub_S8 : U ⊆ S8 := fun x hx => by
    have h1 : x ≠ c_lo := fun e => hlo_nU (e ▸ hx)
    have h2 : x ≠ c_7 := fun e => hc7_nU (e ▸ hx)
    exact hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩
  have hS8U_1 : (S8 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub_S8, hS8_4, hU3]
  obtain ⟨h, hh_eq⟩ := card_eq_one.mp hS8U_1
  have hhm := mem_sdiff.mp (hh_eq ▸ mem_singleton_self h)
  have hh_S8 : h ∈ S8 := hhm.1; have hh_nU : h ∉ U := hhm.2
  have hh_8 : C.load h = 8 := (mem_filter.mp hh_S8).2
  have hh_ne7 : h ≠ c_7 := fun e => by rw [e] at hh_8; omega
  have hh_nelo : h ≠ c_lo := fun e => by rw [e] at hh_8; omega
  have hS8_ins : S8 = insert h U := by
    ext x; simp only [mem_insert]
    constructor
    · intro hx; by_cases hxU : x ∈ U; exact Or.inr hxU; exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hx, hxU⟩))
    · rintro (rfl | hxU); exact hh_S8; exact hU_sub_S8 hxU
  have hUc_eq : univ \ U = {h, c_7, c_lo} := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hx; by_cases h1 : x = c_lo; exact Or.inr (Or.inr h1)
      by_cases h2 : x = c_7; exact Or.inr (Or.inl h2)
      exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩, hx⟩))
    · rintro (rfl | rfl | rfl); exact hh_nU; exact hc7_nU; exact hlo_nU
  obtain ⟨hlo_b5, hlo_6, hA_lo, hSL45⟩ := hlo_s_info hlos
  obtain ⟨cb, hcb⟩ := hsU_ne
  have hcb_s := (mem_inter.mp hcb).1; have hcbU := (mem_inter.mp hcb).2
  have hcbB : cb ∈ B0 := by by_contra hn; exact (hFull8_of_nB0 cb (mem_sdiff.mpr ⟨hcbU, hn⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hcb_s⟩)
  have hcb_S8 : cb ∈ S8 := hU_sub_S8 hcbU
  have hcb_mid_no : ∀ w ∈ C.P \ C.Out, w ≠ C.s → cb ∉ C.Sch w := fun w hw hnes =>
    ((C.bad0_mid_unique U (mem_filter.mp hcbB).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hcb_s⟩, C.s_notMem_Out⟩)).2 w hw hnes
  by_cases hB1 : B0.card = 1
  · -- B0 = {cb}, U \ B0 = {u1, u2}! Every w ∈ A u \ Out is clean => u ∈ forb6 s, colOf w = c_lo, colB w = some c_7, bSc c_7 = 6!
    have hB0_eq : B0 = {cb} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hcbB) (by rw [card_singleton, hB1])).symm
    have hUB0_2 : (U \ B0).card = 2 := by rw [card_sdiff_of_subset hB0_sub, hU3, hB1]
    obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U \ B0).card)
    have hmid_all : ∀ u ∈ U \ B0, ∀ w ∈ C.A u \ C.Out, u ∈ C.forb6 C.s ∧ C.colOf w = c_lo ∧ C.colB w = some c_7 ∧ C.bSc c_7 = 6 := fun u hu w hw => by
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 u hu).2.1 (e ▸ hwA)
      have hall0 : ∀ t ∈ C.Sch w, C.hit6 w t = 0 := fun t ht => by
        have htU := ((hFull8_of_nB0 u hu).2.2 w hw).2.1 ht
        have hntB : t ∉ B0 := fun htB => hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
        exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ht⟩, hwno⟩)).1
      obtain ⟨_, hwq1, hu_fs, hfw⟩ := hclean_w_kill u hu w hw hall0 cb hcb_S8 (hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes) hcb_s
      obtain ⟨hcol, hcbw, hc7_6⟩ := hcol_lo7 hlos w hwP hwq1 hfw
      exact ⟨hu_fs, hcol, hcbw, hc7_6⟩
    have hkill_Out : ∀ a b : Fin 6, a ∈ U \ B0 → b ∈ U \ B0 → a ≠ b → C.A a ⊆ C.Out → (C.A b \ C.Out).Nonempty → False :=
      fun a b ha hb hab hAa_Out ⟨w, hw⟩ => by
        obtain ⟨_, hw_col, hw_cb, hc7_6⟩ := hmid_all b hb w hw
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
        cases hcb' : C.colB v1 with
        | none => have := (C.hcolB_none.2 v1 (C.Out_sub_P hv1O) (C.hOut_d1 v1 hv1O) hcb').2; omega
        | some cb' =>
          have hcb6 := (C.hcolB_some v1 (C.Out_sub_P hv1O) cb' hcb').2.2.mp hv1q
          have hne_a : cb' ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (by rw [C.hforb_eq v1 (C.Out_sub_P hv1O), hcb', e]; simp)
          have ha_ne7 : a ≠ c_7 := fun e => hc7_nU (e ▸ (mem_sdiff.mp ha).1)
          have hcb_7 : cb' = c_7 := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 hba6 hc7_6 hne_a hne; omega
          exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, (mem_sdiff.mp hw).2⟩)
            hw_col hw_cb v1 hv1O hv1q (hcb_7 ▸ hcb') ⟨a, hv1a, ha8⟩
    by_cases h1ne : (C.A u1 \ C.Out).Nonempty
    · by_cases h2ne : (C.A u2 \ C.Out).Nonempty
      · obtain ⟨w1, hw1⟩ := h1ne; obtain ⟨w2, hw2⟩ := h2ne
        have := card_le_card (insert_subset (hmid_all u1 hu1 w1 hw1).1 (singleton_subset_iff.mpr (hmid_all u2 hu2 w2 hw2).1))
        rw [card_pair hu12, hfs1] at this; omega
      · exact hkill_Out u2 u1 hu2 hu1 hu12.symm (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h2ne)) h1ne
    · by_cases h2ne : (C.A u2 \ C.Out).Nonempty
      · exact hkill_Out u1 u2 hu1 hu2 hu12 (sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne)) h2ne
      · exact hno_two_Out u1 u2 hu12 (hFull8_of_nB0 u1 hu1).1 (hFull8_of_nB0 u2 hu2).1
          ⟨sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1ne), sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h2ne)⟩
  · -- B0.card = 2 (B0 = {cb, b2}), U \ B0 = {c8}!
    have hB0_2 : B0.card = 2 := by have : 1 ≤ B0.card := card_pos.mpr ⟨cb, hcbB⟩; omega
    obtain ⟨b2, hb2B, hb2ne⟩ := exists_mem_ne (by omega : 1 < B0.card) cb
    have hB0_eq : B0 = {cb, b2} := (eq_of_subset_of_card_le (insert_subset hcbB (singleton_subset_iff.mpr hb2B)) (by rw [card_pair hb2ne.symm, hB0_2])).symm
    obtain ⟨c8, hc8, w0, hw0⟩ := hex_mid
    have hFc := hFull8_of_nB0 c8 hc8
    have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8) (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU3, hB0_2])).symm
    have hno_clean : ∀ w ∈ C.A c8 \ C.Out, ¬ (∀ t ∈ C.Sch w, C.hit6 w t = 0) := fun w hw hall0 => by
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      obtain ⟨_, hwq1, _, hfw⟩ := hclean_w_kill c8 hc8 w hw hall0 cb hcb_S8 (hcb_mid_no w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes) hcb_s
      obtain ⟨hw_col, hw_cb, hc7_6⟩ := hcol_lo7 hlos w hwP hwq1 hfw
      have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
        by_contra hno; push Not at hno
        have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
        have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
      obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
      obtain ⟨b5, hb5B, hb5_ne6⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
      have hb6_ne7 : b6 ≠ c_7 := fun e => hc7_nU (e ▸ (mem_filter.mp hb6B).1)
      have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hb6_ne7 hb6_6 hc7_6 hb5_ne6 (fun e => hc7_nU (e ▸ (mem_filter.mp hb5B).1))
      have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
      have hO2 := hb5_Bad.1
      obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      have hv1P := C.Out_sub_P hv1O; have hv1b5 := (hb5_Bad.2 v1 hv1O).1
      have hb5_8 : C.load b5 = 8 := (mem_filter.mp (hU_sub_S8 (mem_filter.mp hb5B).1)).2
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1b5 (hb5_Bad.2 v1 hv1O).2.1
      have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ S8 \ C.Sch v1 := fun t ht =>
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, (mem_sdiff.mp ht).2⟩
      have hSv1_sub : C.Sch v1 ⊆ S8 := (hb5_Bad.2 v1 hv1O).2.2.1.trans hU_sub_S8
      have hS8_2 : (S8 \ C.Sch v1).card = 2 := by rw [card_sdiff_of_subset hSv1_sub, hS8_4, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1]
      have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = S8 \ C.Sch v1 := eq_of_subset_of_card_le hsub (by omega)
      have hfv1_sub : C.forb6 v1 ⊆ {c_lo, c_7} := fun t htf => by
        by_contra hn
        have htS8 : t ∈ S8 := hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ t, hn⟩
        by_cases hm : t ∈ C.Sch v1
        · exact disjoint_left.mp (C.hSch_disj v1) hm htf
        · have htm : t ∈ (univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1 := heq.symm ▸ mem_sdiff.mpr ⟨htS8, hm⟩
          exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp htm).1).2).2 htf
      have hfv1_eq : C.forb6 v1 = {c_lo, c_7} := eq_of_subset_of_card_le hfv1_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v1 hv1P hv1q1])
      obtain ⟨_, hv1_cb, _⟩ := hcol_lo7 hlos v1 hv1P hv1q1 hfv1_eq
      exact hno_Out_c7 hlos w (mem_sdiff.mpr ⟨hwP, hwno⟩) hw_col hw_cb v1 hv1O hv1q1 hv1_cb ⟨b5, hv1b5, hb5_8⟩
    have hw0A := (mem_sdiff.mp hw0).1; have hw0no := (mem_sdiff.mp hw0).2
    have hw0P := (mem_filter.mp hw0A).1; have hw0nes : w0 ≠ C.s := fun e => hFc.2.1 (e ▸ hw0A)
    have hb2_w0 : b2 ∈ C.Sch w0 ∧ C.hit6 w0 b2 = 1 := by
      have hnex : ∃ t ∈ C.Sch w0, C.hit6 w0 t = 1 := by
        by_contra hno; push Not at hno
        exact hno_clean w0 hw0 (fun t ht => by have := C.hhit_01 w0 t; have := hno t ht; omega)
      obtain ⟨t, htSw, hth1⟩ := hnex
      have htU := (hFc.2.2 w0 hw0).2.1 htSw
      have htB : t ∈ B0 := by by_contra hn; have := ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hn⟩)).2.2 w0 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw0P, htSw⟩, hw0no⟩)).1; omega
      rcases mem_insert.mp (hB0_eq ▸ htB) with rfl | h'; exact absurd htSw (hcb_mid_no w0 (mem_sdiff.mpr ⟨hw0P, hw0no⟩) hw0nes)
      rw [mem_singleton.mp h'] at htSw hth1; exact ⟨htSw, hth1⟩
    have hb2_ns : b2 ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 w0 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw0P, hb2_w0.1⟩, hw0no⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hw0nes.symm
    have hAc8_mid1 : (C.A c8 \ C.Out).card ≤ 1 := by
      by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A c8 \ C.Out).card) w0
      have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2
      have hw'P := (mem_filter.mp hw'A).1; have hw'nes : w' ≠ C.s := fun e => hFc.2.1 (e ▸ hw'A)
      apply hno_clean w' hw'
      intro t ht; have htU := (hFc.2.2 w' hw').2.1 ht
      have hntB : t ∉ B0 := fun htB => by
        rw [hB0_eq] at htB; rcases mem_insert.mp htB with rfl | h'; exact hcb_mid_no w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'nes ht
        exact ((C.bad0_mid_unique U (mem_filter.mp hb2B).2).2 w0 (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw0P, hb2_w0.1⟩, hw0no⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp h' ▸ ht)
      exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, ht⟩, hw'no⟩)).1
    by_cases hhs : h ∈ C.Sch C.s
    · -- h ∈ Sch s => Sch s = {c_lo, cb, h}!
      have hSw0_eq : C.Sch w0 = {c8, b2} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hw0A).2 (singleton_subset_iff.mpr hb2_w0.1))
        (by have hne : c8 ≠ b2 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb2B)
            rw [card_pair hne, C.hSch_card w0, C.hneed w0, if_pos hw0P, if_neg hw0no, if_neg hw0nes, hmid_dT1 c8 hc8 w0 hw0]; omega)).symm
      obtain ⟨y0, hy0⟩ := card_pos.mp (by
        have hhlb := C.hhit_lb w0 hw0P; rw [hmid_dT1 c8 hc8 w0 hw0] at hhlb
        have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 w0 t = 1) (C.Sch w0)
        have hi1 : ((univ.filter fun t => C.hit6 w0 t = 1) ∩ C.Sch w0).card ≤ 1 := by
          have hsub : (univ.filter fun t => C.hit6 w0 t = 1) ∩ C.Sch w0 ⊆ {b2} := fun t ht => by
            have := (mem_inter.mp ht).2; rw [hSw0_eq] at this
            exact (mem_insert.mp this).resolve_left (fun e => by have := (hFc.2.2 w0 hw0).1; have := (mem_filter.mp (mem_inter.mp ht).1).2; rw [e] at this; omega)
          exact (card_le_card hsub).trans (by simp)
        omega : 0 < ((univ.filter fun t => C.hit6 w0 t = 1) \ C.Sch w0).card)
      have hy0_S8 : y0 ∈ S8 := mem_filter.mpr ⟨mem_univ y0, by
        have hle := C.hS1 w0 hw0P hw0nes c8 (mem_filter.mp hw0A).2 (hFc.2.2 w0 hw0).1 y0 (mem_sdiff.mp hy0).2 (mem_filter.mp (mem_sdiff.mp hy0).1).2
        have h8 := C.load_le8 y0; have hc8_8 := hFc.1; dsimp only [load, A] at hc8_8 h8 ⊢; omega⟩
      have hy0_s : y0 ∈ C.Sch C.s := by
        rcases mem_insert.mp (hS8_ins ▸ hy0_S8) with rfl | hyU
        · exact hhs
        · by_cases hyB : y0 ∈ B0
          · rcases mem_insert.mp (hB0_eq ▸ hyB) with rfl | h'; exact hcb_s; exact absurd (mem_singleton.mp h' ▸ hb2_w0.1) (mem_sdiff.mp hy0).2
          · exact absurd (mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨hyU, hyB⟩) ▸ (mem_filter.mp hw0A).2) (mem_sdiff.mp hy0).2
      have hc8_fs : c8 ∈ C.forb6 C.s :=
        (C.hS_s w0 hw0P hw0nes c8 (mem_filter.mp hw0A).2 (hFc.2.2 w0 hw0).1 y0 hy0_s (mem_sdiff.mp hy0).2
          (mem_filter.mp (mem_sdiff.mp hy0).1).2).resolve_left (fun h => hFc.2.1 (mem_filter.mpr ⟨C.hsP, h⟩))
      have hb2_nfs : b2 ∉ C.forb6 C.s := fun hbf => by
        have hne : b2 ≠ c8 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb2B)
        have := card_le_card (insert_subset hbf (singleton_subset_iff.mpr hc8_fs)); rw [card_pair hne, hfs1] at this; omega
      have hkill_vb2 : ∀ v ∈ C.Out, b2 ∈ C.Sch v → C.hit6 v b2 = 0 → C.Sch v ⊆ U → False := fun v hvo hb2v hb2h0 hvsub => by
        have hvP := C.Out_sub_P hvo; have hb2_8 : C.load b2 = 8 := (mem_filter.mp (hU_sub_S8 (mem_filter.mp hb2B).1)).2
        by_cases hvq1 : C.q4 v = 1
        · obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq1 hb2v hb2h0
          have hsub : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v ⊆ S8 \ C.Sch v := fun t ht =>
            mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, (mem_sdiff.mp ht).2⟩
          have hSv_S8 : C.Sch v ⊆ S8 := hvsub.trans hU_sub_S8
          have heq : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v = S8 \ C.Sch v :=
            eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hSv_S8, hS8_4, C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq1]; omega)
          have hh_m : h ∈ (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v := heq.symm ▸ mem_sdiff.mpr ⟨hh_S8, fun hm => hh_nU (hvsub hm)⟩
          exact hb2_nfs ((C.hS_s v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b2 hb2v hb2h0 h hhs (mem_sdiff.mp hh_m).2 (mem_filter.mp (mem_sdiff.mp hh_m).1).2).resolve_left hb2_ns)
        · have hvq0 : C.q4 v = 0 := by have := C.hq_le v hvP; have := C.hOut_d1 v hvo; omega
          have hSv_eq : C.Sch v = U := eq_of_subset_of_card_le hvsub (by rw [C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq0, hU3])
          have hh_nv : h ∉ C.Sch v := fun hm => hh_nU (hSv_eq ▸ hm)
          have hh_nhit : C.hit6 v h = 0 := by
            by_contra hne; have h1 : C.hit6 v h = 1 := by have := C.hhit_01 v h; omega
            exact hb2_nfs ((C.hS_s v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b2 hb2v hb2h0 h hhs hh_nv h1).resolve_left hb2_ns)
          have hHv_sub : univ.filter (fun t => C.hit6 v t = 1) ⊆ U.erase b2 := fun t ht => by
            by_cases htU : t ∈ U
            · exact mem_erase.mpr ⟨fun e => by have := (mem_filter.mp ht).2; rw [e, hb2h0] at this; omega, htU⟩
            · exfalso
              have hle := C.hS1 v hvP (fun e => C.s_notMem_Out (e ▸ hvo)) b2 hb2v hb2h0 t (hSv_eq.symm ▸ htU) (mem_filter.mp ht).2
              have h8 := C.load_le8 t; have ht8 : C.load t = 8 := by dsimp only [load, A] at hb2_8 h8 ⊢; omega
              have hth : t = h := mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, ht8⟩, htU⟩)
              have := (mem_filter.mp ht).2; rw [hth] at this; omega
          have hhlb := C.hhit_lb v hvP; rw [C.hOut_d1 v hvo, hvq0] at hhlb
          have hHv_eq : univ.filter (fun t => C.hit6 v t = 1) = U.erase b2 :=
            eq_of_subset_of_card_le hHv_sub (by rw [card_erase_of_mem (mem_filter.mp hb2B).1, hU3]; omega)
          have hvcb_1 : C.hit6 v cb = 1 := (mem_filter.mp (hHv_eq.symm ▸ mem_erase.mpr ⟨hb2ne.symm, hcbU⟩ : cb ∈ univ.filter fun t => C.hit6 v t = 1)).2
          have hcb6 : C.bSc cb = 6 := by
            rcases C.hbSc_56 cb with h5 | h6
            · exfalso; have hB := (mem_filter.mp hcbB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
              have := (hB.2 v hvo).2.1; omega
            · exact h6
          have hcb_Bad := (mem_filter.mp hcbB).2; dsimp only [Bad0] at hcb_Bad; rw [if_pos hcb6] at hcb_Bad
          obtain ⟨v', hv'O, hv'cb, hv'h0, hv'sub, _⟩ := hcb_Bad
          have hv'ne : v' ≠ v := fun e => by rw [e] at hv'h0; omega
          have hv'P := C.Out_sub_P hv'O
          have hv'q1 : C.q4 v' = 1 := by
            by_contra hne; have hq0' : C.q4 v' = 0 := by have := C.hq_le v' hv'P; have := C.hOut_d1 v' hv'O; omega
            have hsub : ({v, v'} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
              insert_subset (mem_filter.mpr ⟨hvo, hvq0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv'O, hq0'⟩))
            have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv'ne.symm] at this; omega
          have hb2_6 : C.bSc b2 = 6 := by
            rcases C.hbSc_56 b2 with h5 | h6
            · exfalso; have hB := (mem_filter.mp hb2B).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
              exact hb2ne (C.zero_hit_eq_of_q4 v' hv'P hv'q1 (hB.2 v' hv'O).1 (hB.2 v' hv'O).2.1 hv'cb hv'h0)
            · exact h6
          have hb2_fv' : b2 ∈ C.forb6 v' := by
            cases hcb' : C.colB v' with
            | none => exfalso; have := (C.hcolB_none.2 v' hv'P (C.hOut_d1 v' hv'O) hcb').2; omega
            | some cb' =>
              have hcb'6 := (C.hcolB_some v' hv'P cb' hcb').2.2.mp hv'q1
              have hne : cb' ≠ cb := fun e => disjoint_left.mp (C.hSch_disj v') hv'cb (by rw [C.hforb_eq v' hv'P, hcb', e]; simp)
              have heq : cb' = b2 := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 hb2ne.symm hcb6 hb2_6 hne hne'; omega
              rw [C.hforb_eq v' hv'P, hcb', heq]; simp
          have hb2_nv' : b2 ∉ C.Sch v' := fun hm => disjoint_left.mp (C.hSch_disj v') hm hb2_fv'
          obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv'O hv'q1 hv'cb hv'h0
          have hsub1 : (univ.filter fun t => C.hit6 v' t = 1) \ C.Sch v' ⊆ {h} := fun t ht => by
            have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; have := (mem_filter.mp hcb_S8).2; omega
            by_cases htU : t ∈ U
            · exfalso
              have htneb2 : t ≠ b2 := fun e => (C.hhit_dT v' t (mem_filter.mp (mem_sdiff.mp ht).1).2).2 (e ▸ hb2_fv')
              have hSv'_eq : C.Sch v' = U.erase b2 := eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun e => hb2_nv' (e ▸ hz), hv'sub hz⟩)
                (by rw [card_erase_of_mem (mem_filter.mp hb2B).1, hU3, C.hSch_card v', C.hneed v', if_pos hv'P, if_pos hv'O, hv'q1])
              exact (mem_sdiff.mp ht).2 (hSv'_eq.symm ▸ mem_erase.mpr ⟨htneb2, htU⟩)
            · exact hh_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, ht8⟩, htU⟩
          have := card_le_card hsub1; rw [card_singleton] at this; omega
      have hb2_Bad := (mem_filter.mp hb2B).2; dsimp only [Bad0] at hb2_Bad
      rcases C.hbSc_56 b2 with h5 | h6
      · rw [if_neg (by omega)] at hb2_Bad; obtain ⟨v, hvo⟩ := card_pos.mp (by omega : 0 < C.Out.card)
        exact hkill_vb2 v hvo (hb2_Bad.2 v hvo).1 (hb2_Bad.2 v hvo).2.1 (hb2_Bad.2 v hvo).2.2.1
      · rw [if_pos h6] at hb2_Bad; obtain ⟨v, hvo, hb2v, hb2h0, hvsub, _⟩ := hb2_Bad
        exact hkill_vb2 v hvo hb2v hb2h0 hvsub
    · -- h ∉ Sch s! Wait: |Out| = 2 and EVERY v ∈ Out has Sch v ⊆ U, AND w0 has Sch w0 ⊆ U, AND s has h ∉ Sch s!
      have hP6_and_Out : C.Out.card = 2 ∧ ∀ v ∈ C.Out, h ∉ C.Sch v := by
        by_cases hB5_ex : ∃ b5 ∈ B0, C.bSc b5 = 5
        · obtain ⟨b5, hb5B, hb5_5⟩ := hB5_ex
          have hB := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
          exact ⟨hB.1, fun v hvo hv => hh_nU ((hB.2 v hvo).2.2.1 hv)⟩
        · push Not at hB5_ex
          have hcb6 := (C.hbSc_56 cb).resolve_left (hB5_ex cb hcbB)
          have hb2_6 := (C.hbSc_56 b2).resolve_left (hB5_ex b2 hb2B)
          have hc8_5 : C.bSc c8 = 5 := C.bSc_eq5_of_ne_two_b6 hb2ne.symm hcb6 hb2_6 (fun e => (mem_sdiff.mp hc8).2 (e ▸ hcbB)) (fun e => (mem_sdiff.mp hc8).2 (e ▸ hb2B))
          have hAc8_3 : (C.A c8).card = 3 := by have := hFc.1; dsimp only [load] at this; omega
          have hO2 : C.Out.card = 2 := by
            have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out)); have := C.hOut_le2; omega
          refine ⟨hO2, fun v hvo hvh => ?_⟩
          have hOut_sub_Ac8 : C.Out ⊆ C.A c8 := by
            have hsd := card_sdiff_add_card_inter (C.A c8) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A c8) (s₂ := C.Out))
            have hi2 : (C.A c8 ∩ C.Out).card = 2 := by omega
            exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
          obtain ⟨v0, hv0O, hv0ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v
          have hvP := C.Out_sub_P hvo; have hv0P := C.Out_sub_P hv0O
          have hcb_Bad := (mem_filter.mp hcbB).2; dsimp only [Bad0] at hcb_Bad; rw [if_pos hcb6] at hcb_Bad
          obtain ⟨vcb, hvcbO, hvcbS, hvcb0, hvcbsub, _⟩ := hcb_Bad
          have hvcb_v0 : vcb = v0 := by
            have hOp : C.Out = {v, v0} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
            exact (mem_insert.mp (hOp ▸ hvcbO)).resolve_left (fun e => hh_nU (hvcbsub (e ▸ hvh))) |> mem_singleton.mp
          rw [hvcb_v0] at hvcbS hvcb0 hvcbsub
          have hb2_Bad := (mem_filter.mp hb2B).2; dsimp only [Bad0] at hb2_Bad; rw [if_pos hb2_6] at hb2_Bad
          obtain ⟨vb2, hvb2O, hvb2S, hvb20, hvb2sub, _⟩ := hb2_Bad
          have hvb2_v0 : vb2 = v0 := by
            have hOp : C.Out = {v, v0} := (eq_of_subset_of_card_le (insert_subset hvo (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
            exact (mem_insert.mp (hOp ▸ hvb2O)).resolve_left (fun e => hh_nU (hvb2sub (e ▸ hvh))) |> mem_singleton.mp
          rw [hvb2_v0] at hvb2S hvb20
          have hv0q0 : C.q4 v0 = 0 := by
            by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
            exact hb2ne (C.zero_hit_eq_of_q4 v0 hv0P hq1 hvb2S hvb20 hvcbS hvcb0)
          have hvq1 : C.q4 v = 1 := by
            by_contra hne; have hq0 : C.q4 v = 0 := by have := C.hq_le v hvP; have := C.hOut_d1 v hvo; omega
            have hsub : ({v0, v} : Finset (Fin 13)) ⊆ C.Out.filter fun u => C.q4 u = 0 :=
              insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvo, hq0⟩))
            have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv0ne] at this; omega
          have hvc8 : c8 ∈ C.Sch v := (mem_filter.mp (hOut_sub_Ac8 hvo)).2
          have hc8_neh : c8 ≠ h := fun e => hh_nU (e ▸ (mem_sdiff.mp hc8).1)
          have hSv_eq : C.Sch v = {c8, h} := (eq_of_subset_of_card_le (insert_subset hvc8 (singleton_subset_iff.mpr hvh))
            (by rw [card_pair hc8_neh, C.hSch_card v, C.hneed v, if_pos hvP, if_pos hvo, hvq1])).symm
          have hvc8_1 : C.hit6 v c8 = 1 := by
            by_contra hn; have h0 : C.hit6 v c8 = 0 := by have := C.hhit_01 v c8; omega
            obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq1 hvc8 h0
            have hsub : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v ⊆ {cb, b2} := fun t ht => by
              have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; have := hFc.1; omega
              have htS8 : t ∈ S8 := mem_filter.mpr ⟨mem_univ t, ht8⟩
              rw [hS8_ins] at htS8
              rcases mem_insert.mp htS8 with rfl | htU
              · exact absurd hvh (mem_sdiff.mp ht).2
              · by_cases htB : t ∈ B0; exact hB0_eq ▸ htB
                exact absurd (mem_singleton.mp (hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩) ▸ hvc8) (mem_sdiff.mp ht).2
            have heq : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v = {cb, b2} := eq_of_subset_of_card_le hsub (by rw [card_pair hb2ne.symm]; omega)
            cases hcb' : C.colB v with
            | none => have := (C.hcolB_none.2 v hvP (C.hOut_d1 v hvo) hcb').2; omega
            | some cb' =>
              have hcb'6 := (C.hcolB_some v hvP cb' hcb').2.2.mp hvq1
              have hcb'_f : cb' ∈ C.forb6 v := by rw [C.hforb_eq v hvP, hcb']; simp
              have hne1 : cb' ≠ cb := fun e => (C.hhit_dT v cb (mem_filter.mp (mem_sdiff.mp (heq.symm ▸ mem_insert_self _ _ : cb ∈ (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v)).1).2).2 (e ▸ hcb'_f)
              have hne2 : cb' ≠ b2 := fun e => (C.hhit_dT v b2 (mem_filter.mp (mem_sdiff.mp (heq.symm ▸ mem_insert_of_mem (mem_singleton_self _) : b2 ∈ (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v)).1).2).2 (e ▸ hcb'_f)
              have := C.bSc_eq5_of_ne_two_b6 hb2ne.symm hcb6 hb2_6 hne1 hne2; omega
          have hSv_U : C.Sch v ∩ U = {c8} := eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hvc8, (mem_sdiff.mp hc8).1⟩, fun t ht => by
            have hm := (mem_inter.mp ht).1; rw [hSv_eq] at hm
            rcases mem_insert.mp hm with rfl | h'; rfl; exact absurd (mem_singleton.mp h' ▸ (mem_inter.mp ht).2) hh_nU⟩
          have hsc_v : 3 ≤ C.sc U c8 v := by dsimp only [sc]; rw [C.hOut_d1 v hvo, hvq1, hc8_5, hvc8_1, hSv_U, card_singleton]; omega
          have hSw0_eq : C.Sch w0 = {c8, b2} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hw0A).2 (singleton_subset_iff.mpr hb2_w0.1))
            (by have hne : c8 ≠ b2 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb2B)
                rw [card_pair hne, C.hSch_card w0, C.hneed w0, if_pos hw0P, if_neg hw0no, if_neg hw0nes, hmid_dT1 c8 hc8 w0 hw0]; omega)).symm
          have hc8_neb2 : c8 ≠ b2 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb2B)
          have hw0q0 : C.q4 w0 = 0 := by
            have h2 := C.hSch_card w0; rw [hSw0_eq, card_pair hc8_neb2,
              C.hneed w0, if_pos hw0P, if_neg hw0no, if_neg hw0nes, hmid_dT1 c8 hc8 w0 hw0] at h2; omega
          have hsc_w0 : 2 ≤ C.sc U c8 w0 := by
            dsimp only [sc]; rw [hmid_dT1 c8 hc8 w0 hw0, hw0q0, hc8_5, inter_eq_left.mpr (hFc.2.2 w0 hw0).2.1, hSw0_eq, card_pair hc8_neb2]; omega
          have hsc_v0 : 1 ≤ C.sc U c8 v0 := by
            have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hvcbsub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
            dsimp only [sc]; rw [C.hOut_d1 v0 hv0O, hv0q0, hc8_5, hSv0_eq, inter_self, hU3]; omega
          have hAc8_eq : C.A c8 = {v0, v, w0} := (eq_of_subset_of_card_le
            (insert_subset (hOut_sub_Ac8 hv0O) (insert_subset (hOut_sub_Ac8 hvo) (singleton_subset_iff.mpr hw0A)))
            (by have h1' : v0 ≠ w0 := fun e => hw0no (e ▸ hv0O); have h2' : v ≠ w0 := fun e => hw0no (e ▸ hvo)
                rw [card_insert_of_notMem (by simp [hv0ne, h1']), card_pair h2', hAc8_3])).symm
          obtain ⟨k, hk⟩ := hfail c8 (mem_sdiff.mp hc8).1
          by_cases hk0 : k = 0
          · have he : (C.A c8).filter (fun z => C.sc U c8 z ≤ k) = ∅ := filter_eq_empty_iff.mpr fun z hz => by
              rw [hAc8_eq] at hz; rcases mem_insert.mp hz with rfl | h1'; omega
              rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2']; omega
            rw [he, card_empty] at hk; omega
          · by_cases hk1 : k = 1
            · have hsub : (C.A c8).filter (fun z => C.sc U c8 z ≤ k) ⊆ {v0} := fun z hz => by
                have hzA := (mem_filter.mp hz).1; have hzs := (mem_filter.mp hz).2
                rw [hAc8_eq] at hzA; rcases mem_insert.mp hzA with rfl | h1'; exact mem_singleton_self _
                rcases mem_insert.mp h1' with rfl | h2'; omega; rw [mem_singleton.mp h2'] at hzs; omega
              have := card_le_card hsub; rw [card_singleton] at this; omega
            · by_cases hk2 : k = 2
              · have hsub : (C.A c8).filter (fun z => C.sc U c8 z ≤ k) ⊆ (C.A c8).erase v := fun z hz =>
                  mem_erase.mpr ⟨fun e => by rw [e] at hz; have := (mem_filter.mp hz).2; omega, (mem_filter.mp hz).1⟩
                have := card_le_card hsub; rw [card_erase_of_mem (hOut_sub_Ac8 hvo), hAc8_3] at this; omega
              · have := card_le_card (filter_subset (fun z => C.sc U c8 z ≤ k) (C.A c8)); omega
      obtain ⟨hO2, hOut_nh⟩ := hP6_and_Out
      have hP6 : C.P.card = 6 := C.P6_of_Out2 hO2
      have hh_nw0 : h ∉ C.Sch w0 := fun hm => hh_nU ((hFc.2.2 w0 hw0).2.1 hm)
      have hAh_sub : C.A h ⊆ C.P \ insert C.s (insert w0 C.Out) := fun u hu => mem_sdiff.mpr ⟨(mem_filter.mp hu).1, fun hm => by
        rcases mem_insert.mp hm with rfl | h1; exact hhs (mem_filter.mp hu).2
        rcases mem_insert.mp h1 with rfl | h2; exact hh_nw0 (mem_filter.mp hu).2
        exact hOut_nh u h2 (mem_filter.mp hu).2⟩
      have h4sub : insert C.s (insert w0 C.Out) ⊆ C.P := insert_subset C.hsP (insert_subset hw0P C.Out_sub_P)
      have h4card : (insert C.s (insert w0 C.Out)).card = 4 := by
        rw [card_insert_of_notMem (by simp [hw0nes.symm, C.s_notMem_Out]), card_insert_of_notMem hw0no, hO2]
      have hAh_le2 : (C.A h).card ≤ 2 := (card_le_card hAh_sub).trans (by rw [card_sdiff_of_subset h4sub, hP6, h4card])
      have hh6 : C.bSc h = 6 := by have := C.bSc_le6 h; dsimp only [load] at hh_8; omega
      have hB0_has6 : ∃ b6 ∈ B0, C.bSc b6 = 6 := by
        by_contra hno; push Not at hno
        have hsub : B0 ⊆ B0.filter fun c => C.bSc c = 5 := fun c hc => mem_filter.mpr ⟨hc, (C.hbSc_56 c).resolve_right (hno c hc)⟩
        have := (card_le_card hsub).trans (C.bad0_b5_card_le1 U); omega
      obtain ⟨b6, hb6B, hb6_6⟩ := hB0_has6
      obtain ⟨b5, hb5B, hb5_ne6⟩ := exists_mem_ne (by omega : 1 < B0.card) b6
      have hh_neb6 : h ≠ b6 := fun e => hh_nU (e ▸ (mem_filter.mp hb6B).1)
      have hc7_5 : C.bSc c_7 = 5 := C.bSc_eq5_of_ne_two_b6 hh_neb6 hh6 hb6_6 hh_ne7.symm (fun e => hc7_nU (e ▸ (mem_filter.mp hb6B).1))
      have hb5_5 : C.bSc b5 = 5 := C.bSc_eq5_of_ne_two_b6 hh_neb6 hh6 hb6_6 (fun e => hh_nU (e ▸ (mem_filter.mp hb5B).1)) hb5_ne6
      have hb5_Bad := (mem_filter.mp hb5B).2; dsimp only [Bad0] at hb5_Bad; rw [if_neg (by omega)] at hb5_Bad
      obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
        by_contra hall; push Not at hall
        have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
          mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
        have := card_le_card hsub; have := C.hOut_q0; omega
      have hv1P := C.Out_sub_P hv1O; have hv1b5 := (hb5_Bad.2 v1 hv1O).1
      have hb5_8 : C.load b5 = 8 := (mem_filter.mp (hU_sub_S8 (mem_filter.mp hb5B).1)).2
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1b5 (hb5_Bad.2 v1 hv1O).2.1
      have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ S8 \ C.Sch v1 := fun t ht =>
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, (mem_sdiff.mp ht).2⟩
      have hSv1_S8 : C.Sch v1 ⊆ S8 := (hb5_Bad.2 v1 hv1O).2.2.1.trans hU_sub_S8
      have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = S8 \ C.Sch v1 :=
        eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset hSv1_S8, hS8_4, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1]; omega)
      have hfv1_sub : C.forb6 v1 ⊆ {c_lo, c_7} := fun t htf => by
        by_contra hn
        have htS8 : t ∈ S8 := hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ t, hn⟩
        by_cases hm : t ∈ C.Sch v1
        · exact disjoint_left.mp (C.hSch_disj v1) hm htf
        · have htm : t ∈ (univ.filter fun x => C.hit6 v1 x = 1) \ C.Sch v1 := heq.symm ▸ mem_sdiff.mpr ⟨htS8, hm⟩
          exact (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp htm).1).2).2 htf
      have hfv1_eq : C.forb6 v1 = {c_lo, c_7} := eq_of_subset_of_card_le hfv1_sub (by rw [card_pair hlo7, C.forb6_card_of_q4 v1 hv1P hv1q1])
      have := (hcol_lo7 hlos v1 hv1P hv1q1 hfv1_eq).2.2; omega

set_option maxHeartbeats 4000000 in
private lemma u3_step7_sU_empty (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (hS_ov2_s : ∀ v1 ∈ C.Out, ∀ v2 ∈ C.Out, v1 ≠ v2 →
      ∀ c1 ∈ C.Sch v1, c1 ∈ C.Sch v2 →
      ∀ c2 ∈ C.Sch C.s, c2 ∉ C.Sch v1 → c2 ∉ C.Sch v2 → c2 ∉ C.forb6 v1 →
      C.hit6 v1 c1 ≤ C.hit6 v1 c2 →
      c1 ∈ C.Sch C.s ∨ c1 ∈ C.forb6 C.s)
    (hB0_le2 : (U.filter fun c => C.Bad0 U c).card ≤ 2)
    (_hex_mid : ∃ c8 ∈ U \ (U.filter fun c => C.Bad0 U c), (C.A c8 \ C.Out).Nonempty)
    (_hS8_ge4 : 4 ≤ (univ.filter fun c : Fin 6 => C.load c = 8).card)
    (_hP_ge5 : 5 ≤ C.P.card)
    (_hsd0 : C.dT C.s = 0) (hfs1 : (C.forb6 C.s).card = 1) (hsn3 : C.need6 C.s = 3)
    (c_lo c_7 : Fin 6) (hlo7 : c_lo ≠ c_7) (hlo6 : C.load c_lo ≤ 6) (hc7_7 : C.load c_7 = 7)
    (hS8_eq : (univ.filter fun c : Fin 6 => C.load c = 8) = univ \ {c_lo, c_7})
    (hc7_nU : c_7 ∉ U) (hlos : c_lo ∈ C.Sch C.s)
    (hsU_ne : ¬ (C.Sch C.s ∩ U).Nonempty) : False := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
  have hlo_nU : c_lo ∉ U := fun h => by have := hU_ge7 c_lo h; omega
  have hS8_4 : S8.card = 4 := by rw [hS8_eq, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hlo7]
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
    obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
    change _ ⊆ S8 at hsub8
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
      have hcb6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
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
  have hU_sub_S8 : U ⊆ S8 := fun x hx => by
    have h1 : x ≠ c_lo := fun e => hlo_nU (e ▸ hx)
    have h2 : x ≠ c_7 := fun e => hc7_nU (e ▸ hx)
    exact hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩
  have hS8U_1 : (S8 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub_S8, hS8_4, hU3]
  obtain ⟨h, hh_eq⟩ := card_eq_one.mp hS8U_1
  have hhm := mem_sdiff.mp (hh_eq ▸ mem_singleton_self h)
  have hh_S8 : h ∈ S8 := hhm.1; have hh_nU : h ∉ U := hhm.2
  have hh_8 : C.load h = 8 := (mem_filter.mp hh_S8).2
  have hh_ne7 : h ≠ c_7 := fun e => by rw [e] at hh_8; omega
  have hh_nelo : h ≠ c_lo := fun e => by rw [e] at hh_8; omega
  have hS8_ins : S8 = insert h U := by
    ext x; simp only [mem_insert]
    constructor
    · intro hx; by_cases hxU : x ∈ U; exact Or.inr hxU; exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hx, hxU⟩))
    · rintro (rfl | hxU); exact hh_S8; exact hU_sub_S8 hxU
  have hUc_eq : univ \ U = {h, c_7, c_lo} := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hx; by_cases h1 : x = c_lo; exact Or.inr (Or.inr h1)
      by_cases h2 : x = c_7; exact Or.inr (Or.inl h2)
      exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩, hx⟩))
    · rintro (rfl | rfl | rfl); exact hh_nU; exact hc7_nU; exact hlo_nU
  obtain ⟨hlo_b5, hlo_6, hA_lo, hSL45⟩ := hlo_s_info hlos
  rw [not_nonempty_iff_eq_empty] at hsU_ne
  have hSs_sub : C.Sch C.s ⊆ {h, c_7, c_lo} ∪ B0 := fun x hx => by
    by_cases hxU : x ∈ U
    · refine mem_union_right _ ?_; by_contra hnxB
      exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)
    · exact mem_union_left _ (hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxU⟩)
  have hU_ns : ∀ c ∈ U, c ∉ C.Sch C.s := fun c hc hcs => notMem_empty c (hsU_ne ▸ mem_inter.mpr ⟨hcs, hc⟩)
  have hSs_eq : C.Sch C.s = {h, c_7, c_lo} := eq_of_subset_of_card_le
    (fun x hx => (mem_union.mp (hSs_sub hx)).resolve_right fun hB => hU_ns x (mem_filter.mp hB).1 hx)
    (by rw [card_insert_of_notMem (by simp [hh_ne7, hh_nelo]), card_pair hlo7.symm, C.hSch_card C.s, hsn3])
  have hhs : h ∈ C.Sch C.s := hSs_eq.symm ▸ mem_insert_self _ _
  have hc7s : c_7 ∈ C.Sch C.s := hSs_eq.symm ▸ mem_insert_of_mem (mem_insert_self _ _)
  have hU_nf_ge2 : 2 ≤ (U \ C.forb6 C.s).card := by
    have hsd := card_sdiff_add_card_inter U (C.forb6 C.s)
    have hi1 : (U ∩ C.forb6 C.s).card ≤ 1 := (card_le_card inter_subset_right).trans (le_of_eq hfs1); omega
  obtain ⟨u1, hu1, u2, hu2, hu12⟩ := one_lt_card.mp (by omega : 1 < (U \ C.forb6 C.s).card)
  have hu1U := (mem_sdiff.mp hu1).1; have hu1_nfs := (mem_sdiff.mp hu1).2
  have hu2U := (mem_sdiff.mp hu2).1; have hu2_nfs := (mem_sdiff.mp hu2).2
  have hrem1 : (U \ {u1, u2}).card = 1 := by rw [card_sdiff_of_subset (insert_subset hu1U (singleton_subset_iff.mpr hu2U)), hU3, card_pair hu12]
  obtain ⟨u0, hu0_eq⟩ := card_eq_one.mp hrem1
  have hu0m := mem_sdiff.mp (hu0_eq ▸ mem_singleton_self u0)
  have hu0U : u0 ∈ U := hu0m.1
  have hu0_ne1 : u0 ≠ u1 := fun e => hu0m.2 (e ▸ mem_insert_self _ _)
  have hu0_ne2 : u0 ≠ u2 := fun e => hu0m.2 (e ▸ mem_insert_of_mem (mem_singleton_self _))
  have hU_eq : U = {u0, u1, u2} := (eq_of_subset_of_card_le
    (insert_subset hu0U (insert_subset hu1U (singleton_subset_iff.mpr hu2U)))
    (by rw [card_insert_of_notMem (by simp [hu0_ne1, hu0_ne2]), card_pair hu12, hU3])).symm
  have hno_clean_nf : ∀ u ∈ U \ B0, u ∉ C.forb6 C.s → ∀ w ∈ C.A u \ C.Out, ¬ (∀ t ∈ C.Sch w, C.hit6 w t = 0) :=
    fun u hu hunfs w hw hall0 =>
      hunfs (hclean_w_kill u hu w hw hall0 h hh_S8 (fun hm => hh_nU (((hFull8_of_nB0 u hu).2.2 w hw).2.1 hm)) hhs).2.2.1
  have hBad0_nf_info : ∀ u ∈ B0, u ∉ C.forb6 C.s →
      C.bSc u = 6 ∧ ∃ v0 ∈ C.Out, C.q4 v0 = 0 ∧ C.Sch v0 = U ∧ C.hit6 v0 u = 0 ∧ C.hit6 v0 h = 0 := fun u huB hunfs => by
    have huU := (mem_filter.mp huB).1; have hu8 : C.load u = 8 := (mem_filter.mp (hU_sub_S8 huU)).2
    have hno_q1 : ∀ v ∈ C.Out, u ∈ C.Sch v → C.hit6 v u = 0 → C.Sch v ⊆ U → C.q4 v = 1 → False := fun v hvo huS huh0 hvsub hvq1 => by
      obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hvo hvq1 huS huh0
      have hsub : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v ⊆ S8 \ C.Sch v := fun t ht =>
        mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, by have := hge t ht; have := C.load_le8 t; omega⟩, (mem_sdiff.mp ht).2⟩
      have heq : (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v = S8 \ C.Sch v :=
        eq_of_subset_of_card_le hsub (by rw [card_sdiff_of_subset (hvsub.trans hU_sub_S8), hS8_4, C.hSch_card v, C.hneed v, if_pos (C.Out_sub_P hvo), if_pos hvo, hvq1]; omega)
      have hhm' : h ∈ (univ.filter fun t => C.hit6 v t = 1) \ C.Sch v := heq.symm ▸ mem_sdiff.mpr ⟨hh_S8, fun hm => hh_nU (hvsub hm)⟩
      exact hunfs ((C.hS_s v (C.Out_sub_P hvo) (fun e => C.s_notMem_Out (e ▸ hvo)) u huS huh0 h hhs (mem_sdiff.mp hhm').2 (mem_filter.mp (mem_sdiff.mp hhm').1).2).resolve_left (hU_ns u huU))
    have hu6 : C.bSc u = 6 := by
      rcases C.hbSc_56 u with h5 | h6
      · exfalso; have hB := (mem_filter.mp huB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
        have hO2 := hB.1
        obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        exact hno_q1 v1 hv1O (hB.2 v1 hv1O).1 (hB.2 v1 hv1O).2.1 (hB.2 v1 hv1O).2.2.1 hv1q1
      · exact h6
    have hB := (mem_filter.mp huB).2; dsimp only [Bad0] at hB; rw [if_pos hu6] at hB
    obtain ⟨v0, hv0O, hv0u, hv0h0, hv0sub, _⟩ := hB
    have hv0P := C.Out_sub_P hv0O
    have hv0q0 : C.q4 v0 = 0 := by
      by_contra hne; have hq1 : C.q4 v0 = 1 := by have := C.hq_le v0 hv0P; have := C.hOut_d1 v0 hv0O; omega
      exact hno_q1 v0 hv0O hv0u hv0h0 hv0sub hq1
    have hSv0_eq : C.Sch v0 = U := eq_of_subset_of_card_le hv0sub (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hv0q0, hU3])
    have hv0_nh : C.hit6 v0 h = 0 := by
      by_contra hne; have h1 : C.hit6 v0 h = 1 := by have := C.hhit_01 v0 h; omega
      exact hunfs ((C.hS_s v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) u hv0u hv0h0 h hhs (hSv0_eq.symm ▸ hh_nU) h1).resolve_left (hU_ns u huU))
    exact ⟨hu6, v0, hv0O, hv0q0, hSv0_eq, hv0h0, hv0_nh⟩
  have hkill_ov2 : ∀ v0 ∈ C.Out, ∀ v1 ∈ C.Out, v0 ≠ v1 → C.Sch v0 = U → C.q4 v1 = 1 →
      ∀ a ∈ U, a ∉ C.forb6 C.s → a ∈ C.Sch v1 → C.Sch v1 ⊆ U →
      ∀ cb ∈ U, cb ∈ C.forb6 v1 → False := fun v0 hv0O v1 hv1O hv01 hSv0 hv1q1 a haU hanfs hav1 hv1sub cb hcbU hcb_f => by
    have hv1P := C.Out_sub_P hv1O
    have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
    have hlo_nv1 : c_lo ∉ C.Sch v1 := fun hm => hlo_nU (hv1sub hm)
    have hlo_fv1 : c_lo ∈ C.forb6 v1 := by
      by_contra hnf; have hle := C.hS0 v1 hv1P a hav1 c_lo hlo_nv1 hnf; dsimp only [load, A] at ha8 hlo_6; omega
    have hcb_nelo : cb ≠ c_lo := fun e => hlo_nU (e ▸ hcbU)
    have hfv1_eq : C.forb6 v1 = {c_lo, cb} := (eq_of_subset_of_card_le (insert_subset hlo_fv1 (singleton_subset_iff.mpr hcb_f))
      (by rw [card_pair hcb_nelo.symm, C.forb6_card_of_q4 v1 hv1P hv1q1])).symm
    have hc7_necb : c_7 ≠ cb := fun e => hc7_nU (e ▸ hcbU)
    have hh_necb : h ≠ cb := fun e => hh_nU (e ▸ hcbU)
    have hc7_nfv1 : c_7 ∉ C.forb6 v1 := by rw [hfv1_eq]; simp [hlo7.symm, hc7_necb]
    have hh_nfv1 : h ∉ C.forb6 v1 := by rw [hfv1_eq]; simp [hh_nelo, hh_necb]
    have hc7_nv1 : c_7 ∉ C.Sch v1 := fun hm => hc7_nU (hv1sub hm)
    have hh_nv1 : h ∉ C.Sch v1 := fun hm => hh_nU (hv1sub hm)
    obtain ⟨y, hy⟩ := card_pos.mp (by
      have hhlb := C.hhit_lb v1 hv1P; rw [C.hOut_d1 v1 hv1O, hv1q1] at hhlb
      have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 v1 t = 1) (C.Sch v1)
      have hi2 : ((univ.filter fun t => C.hit6 v1 t = 1) ∩ C.Sch v1).card ≤ 2 :=
        (card_le_card inter_subset_right).trans (by rw [C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])
      omega : 0 < ((univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1).card)
    have hy_hit : C.hit6 v1 y = 1 := (mem_filter.mp (mem_sdiff.mp hy).1).2
    have hy_nf : y ∉ C.forb6 v1 := (C.hhit_dT v1 y hy_hit).2
    have hy_nU : y ∉ U := fun hyU => by
      have hcb_nv1 : cb ∉ C.Sch v1 := fun hm => disjoint_left.mp (C.hSch_disj v1) hm hcb_f
      have hSv1_eq : C.Sch v1 = U.erase cb := eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun e => hcb_nv1 (e ▸ hz), hv1sub hz⟩)
        (by rw [card_erase_of_mem hcbU, hU3, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])
      have hne : y ≠ cb := fun e => hy_nf (e ▸ hcb_f)
      exact (mem_sdiff.mp hy).2 (hSv1_eq.symm ▸ mem_erase.mpr ⟨hne, hyU⟩)
    have hy_in : y ∈ ({h, c_7} : Finset (Fin 6)) := by
      have hm : y ∈ ({h, c_7, c_lo} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ y, hy_nU⟩
      rcases mem_insert.mp hm with rfl | h1; exact mem_insert_self _ _
      rcases mem_insert.mp h1 with rfl | h2; exact mem_insert_of_mem (mem_singleton_self _)
      exact absurd (mem_singleton.mp h2 ▸ hlo_fv1) hy_nf
    rcases mem_insert.mp hy_in with hyh | h'
    · rw [hyh] at hy_hit
      exact hanfs ((hS_ov2_s v1 hv1O v0 hv0O hv01.symm a hav1 (hSv0.symm ▸ haU) h hhs hh_nv1 (hSv0.symm ▸ hh_nU) hh_nfv1 (by have := C.hhit_01 v1 a; omega)).resolve_left (hU_ns a haU))
    · rw [mem_singleton.mp h'] at hy_hit
      have hle := C.hS6 v1 hv1O v0 hv0O hv01.symm a hav1 (hSv0.symm ▸ haU) c_7 hc7_nv1 (hSv0.symm ▸ hc7_nU) hc7_nfv1 (by have := C.hhit_01 v1 a; omega)
      dsimp only [load, A] at ha8 hc7_7; omega
  by_cases hB_nf : u1 ∈ B0 ∨ u2 ∈ B0
  · -- WLOG a ∈ {u1, u2} has a ∈ B0 (a ∉ forb6 s), and b ∈ {u1, u2} \ {a} (b ∉ forb6 s)!
    obtain ⟨a, haB, hanfs, b, hbU, hbnfs, hab, hU_ab0⟩ :
        ∃ a ∈ B0, a ∉ C.forb6 C.s ∧ ∃ b ∈ U, b ∉ C.forb6 C.s ∧ a ≠ b ∧ U = {u0, a, b} := by
      rcases hB_nf with h1 | h2
      · exact ⟨u1, h1, hu1_nfs, u2, hu2U, hu2_nfs, hu12, hU_eq⟩
      · exact ⟨u2, h2, hu2_nfs, u1, hu1U, hu1_nfs, hu12.symm, by rw [hU_eq]; ext x; simp [or_comm, or_left_comm]⟩
    have haU := (mem_filter.mp haB).1
    obtain ⟨ha6, v0, hv0O, hv0q0, hSv0, hv0a0, hv0_nh⟩ := hBad0_nf_info a haB hanfs
    have hv0P := C.Out_sub_P hv0O
    have ha8 : C.load a = 8 := (mem_filter.mp (hU_sub_S8 haU)).2
    have hHv0_sub : univ.filter (fun t => C.hit6 v0 t = 1) ⊆ U.erase a := fun t ht => by
      by_cases htU : t ∈ U
      · exact mem_erase.mpr ⟨fun e => by have := (mem_filter.mp ht).2; rw [e, hv0a0] at this; omega, htU⟩
      · exfalso
        have hle := C.hS1 v0 hv0P (fun e => C.s_notMem_Out (e ▸ hv0O)) a (hSv0.symm ▸ haU) hv0a0 t (hSv0.symm ▸ htU) (mem_filter.mp ht).2
        have h8 := C.load_le8 t; have ht8 : C.load t = 8 := by dsimp only [load, A] at ha8 h8 ⊢; omega
        have hth : t = h := mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ t, ht8⟩, htU⟩)
        have := (mem_filter.mp ht).2; rw [hth] at this; omega
    have hhlb := C.hhit_lb v0 hv0P; rw [C.hOut_d1 v0 hv0O, hv0q0] at hhlb
    have hHv0_eq : univ.filter (fun t => C.hit6 v0 t = 1) = U.erase a :=
      eq_of_subset_of_card_le hHv0_sub (by rw [card_erase_of_mem haU, hU3]; omega)
    have hv0b_1 : C.hit6 v0 b = 1 := (mem_filter.mp (hHv0_eq.symm ▸ mem_erase.mpr ⟨hab.symm, hbU⟩ : b ∈ univ.filter fun t => C.hit6 v0 t = 1)).2
    have ha_neu0 : a ≠ u0 := fun e => by rw [e] at hanfs; exact (hU_ab0 ▸ haU |> fun _ => by
      have h3 : ({u0, a, b} : Finset (Fin 6)).card = 3 := hU_ab0 ▸ hU3
      rw [e, insert_idem] at h3; have := card_le_two (a := u0) (b := b); omega)
    have hb_neu0 : b ≠ u0 := fun e => by
      have h3 : ({u0, a, b} : Finset (Fin 6)).card = 3 := hU_ab0 ▸ hU3
      rw [e, insert_comm u0 a, insert_eq_of_mem (mem_singleton_self u0)] at h3; have := card_le_two (a := a) (b := u0); omega
    have hv0u0_1 : C.hit6 v0 u0 = 1 := (mem_filter.mp (hHv0_eq.symm ▸ mem_erase.mpr ⟨ha_neu0.symm, hu0U⟩ : u0 ∈ univ.filter fun t => C.hit6 v0 t = 1)).2
    have hb_nB0 : b ∉ B0 := fun hbB => by
      obtain ⟨_, vb, hvbO, hvbq0, _, hvbh0, _⟩ := hBad0_nf_info b hbB hbnfs
      have hvb_eq : vb = v0 := by
        by_contra hne
        have hsub : ({v0, vb} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
          insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvbO, hvbq0⟩))
        have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair (Ne.symm hne)] at this; omega
      rw [hvb_eq] at hvbh0; omega
    have hb_UB0 : b ∈ U \ B0 := mem_sdiff.mpr ⟨hbU, hb_nB0⟩
    have hFb := hFull8_of_nB0 b hb_UB0
    by_cases hu0B : u0 ∈ B0
    · -- B0 = {a, u0}! Since hit6 v0 u0 = 1, bSc u0 = 6 and v1 ∈ Out (v1 ≠ v0, q4 v1 = 1) witnesses Bad0 U u0!
      have hu06 : C.bSc u0 = 6 := by
        rcases C.hbSc_56 u0 with h5 | h6
        · exfalso; have hB := (mem_filter.mp hu0B).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
          have := (hB.2 v0 hv0O).2.1; omega
        · exact h6
      have hu0_Bad := (mem_filter.mp hu0B).2; dsimp only [Bad0] at hu0_Bad; rw [if_pos hu06] at hu0_Bad
      obtain ⟨v1, hv1O, hv1u0, hv1h0, hv1sub, _⟩ := hu0_Bad
      have hv1ne : v1 ≠ v0 := fun e => by rw [e] at hv1h0; omega
      have hv1P := C.Out_sub_P hv1O
      have hv1q1 : C.q4 v1 = 1 := by
        by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
        have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
          insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
        have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
      have ha_fv1 : a ∈ C.forb6 v1 := by
        cases hcb' : C.colB v1 with
        | none => exfalso; have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
        | some cb' =>
          have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
          have hne : cb' ≠ u0 := fun e => disjoint_left.mp (C.hSch_disj v1) hv1u0 (by rw [C.hforb_eq v1 hv1P, hcb', e]; simp)
          have heq : cb' = a := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 ha_neu0 ha6 hu06 hne' hne; omega
          rw [C.hforb_eq v1 hv1P, hcb', heq]; simp
      have ha_nv1 : a ∉ C.Sch v1 := fun hm => disjoint_left.mp (C.hSch_disj v1) hm ha_fv1
      have hSv1_eq : C.Sch v1 = U.erase a := eq_of_subset_of_card_le (fun z hz => mem_erase.mpr ⟨fun e => ha_nv1 (e ▸ hz), hv1sub hz⟩)
        (by rw [card_erase_of_mem haU, hU3, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])
      have hv1b : b ∈ C.Sch v1 := hSv1_eq.symm ▸ mem_erase.mpr ⟨hab.symm, hbU⟩
      exact hkill_ov2 v0 hv0O v1 hv1O hv1ne.symm hSv0 hv1q1 b hbU hbnfs hv1b hv1sub a haU ha_fv1
    · -- u0 ∉ B0 => B0 = {a}! Check A b \ Out empty vs nonempty!
      have hB0_eq : B0 = {a} := eq_of_subset_of_card_le (fun t ht => by
        have htU := (mem_filter.mp ht).1; rw [hU_ab0] at htU
        rcases mem_insert.mp htU with rfl | h1; exact absurd ht hu0B
        rcases mem_insert.mp h1 with rfl | h2; exact mem_singleton_self _
        exact absurd (mem_singleton.mp h2 ▸ ht) hb_nB0) (by rw [card_singleton]; exact card_pos.mpr ⟨a, haB⟩)
      have hu0_UB0 : u0 ∈ U \ B0 := mem_sdiff.mpr ⟨hu0U, hu0B⟩
      have hkill_v1_a : ∀ v1 ∈ C.Out, v1 ≠ v0 → C.q4 v1 = 1 → b ∈ C.Sch v1 → C.colB v1 = some a →
          (C.bSc b = 6 ∨ (∃ w ∈ C.A b \ C.Out, C.Sch w = {b, a})) → False := fun v1 hv1O hv1ne hv1q1 hv1b hv1cb hb_alt => by
        have hv1P := C.Out_sub_P hv1O
        have ha_fv1 : a ∈ C.forb6 v1 := by rw [C.hforb_eq v1 hv1P, hv1cb]; simp
        by_cases hv1sub : C.Sch v1 ⊆ U
        · exact hkill_ov2 v0 hv0O v1 hv1O hv1ne.symm hSv0 hv1q1 b hbU hbnfs hv1b hv1sub a haU ha_fv1
        · -- Sch v1 ⊈ U => Sch v1 ∩ U = {b} (since a ∈ forb6 v1 and |Sch v1| = 2)!
          have hu0_nv1 : u0 ∉ C.Sch v1 := fun hu0v1 => hv1sub (fun z hz => by
            have hSv1_eq : C.Sch v1 = {b, u0} := (eq_of_subset_of_card_le (insert_subset hv1b (singleton_subset_iff.mpr hu0v1))
              (by rw [card_pair hb_neu0, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
            rw [hSv1_eq] at hz; rcases mem_insert.mp hz with rfl | h'; exact hbU; rw [mem_singleton.mp h']; exact hu0U)
          have ha_nv1 : a ∉ C.Sch v1 := fun hm => disjoint_left.mp (C.hSch_disj v1) hm ha_fv1
          have hSv1_U : C.Sch v1 ∩ U = {b} := eq_singleton_iff_unique_mem.mpr ⟨mem_inter.mpr ⟨hv1b, hbU⟩, fun z hz => by
            have hzU := (mem_inter.mp hz).2; rw [hU_ab0] at hzU
            rcases mem_insert.mp hzU with rfl | h1; exact absurd (mem_inter.mp hz).1 hu0_nv1
            rcases mem_insert.mp h1 with rfl | h2; exact absurd (mem_inter.mp hz).1 ha_nv1
            exact mem_singleton.mp h2⟩
          have hv1b_1 : C.hit6 v1 b = 1 := by
            by_contra hn; have h0 : C.hit6 v1 b = 0 := by have := C.hhit_01 v1 b; omega
            obtain ⟨h2, hge⟩ := C.out_q1_hit_lb hv1O hv1q1 hv1b h0
            have hsub : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 ⊆ {u0, h} := fun t ht => by
              have ht8 : C.load t = 8 := by have := hge t ht; have := C.load_le8 t; have := hFb.1; omega
              have htS8 : t ∈ S8 := mem_filter.mpr ⟨mem_univ t, ht8⟩
              rw [hS8_ins] at htS8
              rcases mem_insert.mp htS8 with rfl | htU
              · exact mem_insert_of_mem (mem_singleton_self _)
              · rw [hU_ab0] at htU; rcases mem_insert.mp htU with rfl | h1; exact mem_insert_self _ _
                rcases mem_insert.mp h1 with rfl | h2'; exact absurd ha_fv1 (C.hhit_dT v1 t (mem_filter.mp (mem_sdiff.mp ht).1).2).2
                exact absurd (mem_singleton.mp h2' ▸ hv1b) (mem_sdiff.mp ht).2
            have hu0_neh : u0 ≠ h := fun e => hh_nU (e ▸ hu0U)
            have heq : (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 = {u0, h} := eq_of_subset_of_card_le hsub (by rw [card_pair hu0_neh]; omega)
            have hhm' : h ∈ (univ.filter fun t => C.hit6 v1 t = 1) \ C.Sch v1 := heq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
            exact hbnfs ((C.hS_s v1 hv1P (fun e => C.s_notMem_Out (e ▸ hv1O)) b hv1b h0 h hhs (mem_sdiff.mp hhm').2 (mem_filter.mp (mem_sdiff.mp hhm').1).2).resolve_left (hU_ns b hbU))
          rcases hb_alt with hb6 | ⟨w, hw, hSw_eq⟩
          · -- bSc b = 6 => A b = {v0, v1}, sc U b v1 = 2, sc U b v0 = 1 => Fails U b FAILS!
            have hsc_v1 : 2 ≤ C.sc U b v1 := by dsimp only [sc]; rw [C.hOut_d1 v1 hv1O, hv1q1, hb6, hv1b_1, hSv1_U, card_singleton]; omega
            have hsc_v0 : 1 ≤ C.sc U b v0 := by dsimp only [sc]; rw [C.hOut_d1 v0 hv0O, hv0q0, hb6, hv0b_1, hSv0, inter_self, hU3]; omega
            have hAb_eq : C.A b = {v0, v1} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mpr ⟨hv0P, hSv0.symm ▸ hbU⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1P, hv1b⟩)))
              (by change (C.A b).card ≤ ({v0, v1} : Finset (Fin 13)).card; rw [card_pair hv1ne.symm]; have := hFb.1; dsimp only [load] at this; omega)).symm
            obtain ⟨k, hk⟩ := hfail b hbU
            by_cases hk0 : k = 0
            · have he : (C.A b).filter (fun z => C.sc U b z ≤ k) = ∅ := filter_eq_empty_iff.mpr fun z hz => by
                rw [hAb_eq] at hz; rcases mem_insert.mp hz with rfl | h'; omega; rw [mem_singleton.mp h']; omega
              rw [he, card_empty] at hk; omega
            · by_cases hk1 : k = 1
              · have hsub : (C.A b).filter (fun z => C.sc U b z ≤ k) ⊆ {v0} := fun z hz => by
                  have hzA := (mem_filter.mp hz).1; have hzs := (mem_filter.mp hz).2
                  rw [hAb_eq] at hzA; rcases mem_insert.mp hzA with rfl | h'; exact mem_singleton_self _; rw [mem_singleton.mp h'] at hzs; omega
                have := card_le_card hsub; rw [card_singleton] at this; omega
              · have hAb2 : (C.A b).card = 2 := by have := hFb.1; dsimp only [load] at this; omega
                have := card_le_card (filter_subset (fun z => C.sc U b z ≤ k) (C.A b)); omega
          · -- bSc b = 5, A b = {v0, v1, w}, sc U b v1 = 3, sc U b v0 = 2, sc U b w = 2 => Fails U b FAILS!
            have hb5 : C.bSc b = 5 := by
              rcases C.hbSc_56 b with h5 | h6; exact h5
              exfalso; have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
              have h3 := card_le_card (insert_subset (mem_filter.mpr ⟨hv0P, hSv0.symm ▸ hbU⟩) (insert_subset (mem_filter.mpr ⟨hv1P, hv1b⟩) (singleton_subset_iff.mpr hwA)))
              have h1 : v0 ≠ w := fun e => hwno (e ▸ hv0O); have h2 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
              rw [card_insert_of_notMem (by simp [hv1ne.symm, h1]), card_pair h2] at h3; have := hFb.1; dsimp only [load, A] at this; omega
            have hsc_v1 : 3 ≤ C.sc U b v1 := by dsimp only [sc]; rw [C.hOut_d1 v1 hv1O, hv1q1, hb5, hv1b_1, hSv1_U, card_singleton]; omega
            have hsc_v0 : 2 ≤ C.sc U b v0 := by dsimp only [sc]; rw [C.hOut_d1 v0 hv0O, hv0q0, hb5, hv0b_1, hSv0, inter_self, hU3]; omega
            have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
            have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFb.2.1 (e ▸ hwA)
            have hwq0 : C.q4 w = 0 := by
              have h2 := C.hSch_card w; rw [hSw_eq, card_pair hab.symm, C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hmid_dT1 b hb_UB0 w hw] at h2; omega
            have hsc_w : 2 ≤ C.sc U b w := by
              dsimp only [sc]; rw [hmid_dT1 b hb_UB0 w hw, hwq0, hb5, inter_eq_left.mpr (hFb.2.2 w hw).2.1, hSw_eq, card_pair hab.symm]; omega
            have hAb3 : (C.A b).card = 3 := by have := hFb.1; dsimp only [load] at this; omega
            have hAb_eq : C.A b = {v0, v1, w} := (eq_of_subset_of_card_le
              (insert_subset (mem_filter.mpr ⟨hv0P, hSv0.symm ▸ hbU⟩) (insert_subset (mem_filter.mpr ⟨hv1P, hv1b⟩) (singleton_subset_iff.mpr hwA)))
              (by have h1 : v0 ≠ w := fun e => hwno (e ▸ hv0O); have h2 : v1 ≠ w := fun e => hwno (e ▸ hv1O)
                  change (C.A b).card ≤ ({v0, v1, w} : Finset (Fin 13)).card
                  rw [card_insert_of_notMem (by simp [hv1ne.symm, h1]), card_pair h2, hAb3])).symm
            obtain ⟨k, hk⟩ := hfail b hbU
            by_cases hk1 : k ≤ 1
            · have he : (C.A b).filter (fun z => C.sc U b z ≤ k) = ∅ := filter_eq_empty_iff.mpr fun z hz => by
                rw [hAb_eq] at hz; rcases mem_insert.mp hz with rfl | h1; omega
                rcases mem_insert.mp h1 with rfl | h2; omega; rw [mem_singleton.mp h2]; omega
              rw [he, card_empty] at hk; omega
            · by_cases hk2 : k = 2
              · have hsub : (C.A b).filter (fun z => C.sc U b z ≤ k) ⊆ (C.A b).erase v1 := fun z hz =>
                  mem_erase.mpr ⟨fun e => by rw [e] at hz; have := (mem_filter.mp hz).2; omega, (mem_filter.mp hz).1⟩
                have h1m : v1 ∈ C.A b := mem_filter.mpr ⟨hv1P, hv1b⟩
                have := card_le_card hsub; rw [card_erase_of_mem h1m, hAb3] at this; omega
              · have := card_le_card (filter_subset (fun z => C.sc U b z ≤ k) (C.A b)); omega
      by_cases hAb_mid : (C.A b \ C.Out).Nonempty
      · obtain ⟨w, hw⟩ := hAb_mid
        have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
        have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFb.2.1 (e ▸ hwA)
        have ha_w : a ∈ C.Sch w := by
          by_contra hna; apply hno_clean_nf b hb_UB0 hbnfs w hw
          intro t ht; have htU := (hFb.2.2 w hw).2.1 ht
          have hntB : t ∉ B0 := fun htB => hna (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
          exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ht⟩, hwno⟩)).1
        have hSw_eq : C.Sch w = {b, a} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr ha_w))
          (by rw [card_pair hab.symm, C.hSch_card w, C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hmid_dT1 b hb_UB0 w hw]; omega)).symm
        have hAb_mid1 : (C.A b \ C.Out).card ≤ 1 := by
          by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A b \ C.Out).card) w
          have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
          apply hno_clean_nf b hb_UB0 hbnfs w' hw'
          intro t ht; have htU := (hFb.2.2 w' hw').2.1 ht
          have hntB : t ∉ B0 := fun htB => ((C.bad0_mid_unique U (mem_filter.mp haB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ha_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
          exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, ht⟩, hw'no⟩)).1
        by_cases hu0_mid : (C.A u0 \ C.Out).Nonempty
        · obtain ⟨w', hw'⟩ := hu0_mid
          have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
          have hw'ne : w' ≠ w := fun e => by
            have hu0Sw : u0 ∈ C.Sch w := e ▸ (mem_filter.mp hw'A).2
            rw [hSw_eq] at hu0Sw; rcases mem_insert.mp hu0Sw with h1 | h2; exact hb_neu0 h1.symm; exact ha_neu0 (mem_singleton.mp h2).symm
          have hall0' : ∀ t ∈ C.Sch w', C.hit6 w' t = 0 := fun t ht => by
            have htU := ((hFull8_of_nB0 u0 hu0_UB0).2.2 w' hw').2.1 ht
            have hntB : t ∉ B0 := fun htB => ((C.bad0_mid_unique U (mem_filter.mp haB).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ha_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'ne (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
            exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, ht⟩, hw'no⟩)).1
          obtain ⟨_, hw'q1, _, hfw'⟩ := hclean_w_kill u0 hu0_UB0 w' hw' hall0' h hh_S8 (fun hm => hh_nU (((hFull8_of_nB0 u0 hu0_UB0).2.2 w' hw').2.1 hm)) hhs
          obtain ⟨hw'_col, hw'_cb, hc7_6⟩ := hcol_lo7 hlos w' hw'P hw'q1 hfw'
          have ha_ne7 : a ≠ c_7 := fun e => hc7_nU (e ▸ haU)
          have hb5 : C.bSc b = 5 := C.bSc_eq5_of_ne_two_b6 ha_ne7 ha6 hc7_6 hab.symm (fun e => hc7_nU (e ▸ hbU))
          have hAb3 : (C.A b).card = 3 := by have := hFb.1; dsimp only [load] at this; omega
          have hO2 : C.Out.card = 2 := by
            have hsd := card_sdiff_add_card_inter (C.A b) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out)); have := C.hOut_le2; omega
          have hOut_sub_Ab : C.Out ⊆ C.A b := by
            have hsd := card_sdiff_add_card_inter (C.A b) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
            have hi2 : (C.A b ∩ C.Out).card = 2 := by omega
            exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
          obtain ⟨v1, hv1O, hv1ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v0
          have hv1P := C.Out_sub_P hv1O; have hv1b : b ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ab hv1O)).2
          have hv1q1 : C.q4 v1 = 1 := by
            by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
            have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
              insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
            have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
          cases hcb' : C.colB v1 with
          | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
          | some cb' =>
            have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
            by_cases e : cb' = c_7
            · exact hno_Out_c7 hlos w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hw'_col hw'_cb v1 hv1O hv1q1 (e ▸ hcb') ⟨b, hv1b, hFb.1⟩
            · have hcb'_a : cb' = a := by by_contra hne; have := C.bSc_eq5_of_ne_two_b6 ha_ne7 ha6 hc7_6 hne e; omega
              exact hkill_v1_a v1 hv1O hv1ne hv1q1 hv1b (hcb'_a ▸ hcb') (Or.inr ⟨w, hw, hSw_eq⟩)
        · -- A u0 ⊆ Out => bSc u0 = 6, Out = A u0, Out.card = 2!
          have hAu0_Out : C.A u0 ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hu0_mid)
          have hu08 := (hFull8_of_nB0 u0 hu0_UB0).1
          have hu06 : C.bSc u0 = 6 := by have := (card_le_card hAu0_Out).trans C.hOut_le2; have := C.bSc_le6 u0; dsimp only [load] at hu08; omega
          have hO2 : C.Out.card = 2 := by have hc : (C.A u0).card = 2 := by dsimp only [load] at hu08; omega
                                          have := card_le_card hAu0_Out; have := C.hOut_le2; omega
          have hAu0_eq : C.A u0 = C.Out := eq_of_subset_of_card_le hAu0_Out (by dsimp only [load] at hu08; omega)
          have hb5 : C.bSc b = 5 := C.bSc_eq5_of_ne_two_b6 ha_neu0 ha6 hu06 hab.symm hb_neu0
          have hAb3 : (C.A b).card = 3 := by have := hFb.1; dsimp only [load] at this; omega
          have hOut_sub_Ab : C.Out ⊆ C.A b := by
            have hsd := card_sdiff_add_card_inter (C.A b) C.Out
            have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
            have hi2 : (C.A b ∩ C.Out).card = 2 := by omega
            exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
          obtain ⟨v1, hv1O, hv1ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v0
          have hv1P := C.Out_sub_P hv1O; have hv1b : b ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ab hv1O)).2
          have hv1u0 : u0 ∈ C.Sch v1 := by have : v1 ∈ C.A u0 := hAu0_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
          have hv1q1 : C.q4 v1 = 1 := by
            by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
            have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
              insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
            have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
          cases hcb' : C.colB v1 with
          | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
          | some cb' =>
            have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
            have hne : cb' ≠ u0 := fun e => disjoint_left.mp (C.hSch_disj v1) hv1u0 (by rw [C.hforb_eq v1 hv1P, hcb', e]; simp)
            have hcb'_a : cb' = a := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 ha_neu0 ha6 hu06 hne' hne; omega
            exact hkill_v1_a v1 hv1O hv1ne hv1q1 hv1b (hcb'_a ▸ hcb') (Or.inr ⟨w, hw, hSw_eq⟩)
      · -- A b ⊆ Out => bSc b = 6, Out = A b, Out.card = 2!
        have hAb_Out : C.A b ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp hAb_mid)
        have hb8 := hFb.1
        have hb6 : C.bSc b = 6 := by have := (card_le_card hAb_Out).trans C.hOut_le2; have := C.bSc_le6 b; dsimp only [load] at hb8; omega
        have hO2 : C.Out.card = 2 := by have hc : (C.A b).card = 2 := by dsimp only [load] at hb8; omega
                                        have := card_le_card hAb_Out; have := C.hOut_le2; omega
        have hAb_eq : C.A b = C.Out := eq_of_subset_of_card_le hAb_Out (by dsimp only [load] at hb8; omega)
        obtain ⟨v1, hv1O, hv1ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v0
        have hv1P := C.Out_sub_P hv1O
        have hv1b : b ∈ C.Sch v1 := by have : v1 ∈ C.A b := hAb_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
        have hv1q1 : C.q4 v1 = 1 := by
          by_contra hne; have hq0 : C.q4 v1 = 0 := by have := C.hq_le v1 hv1P; have := C.hOut_d1 v1 hv1O; omega
          have hsub : ({v0, v1} : Finset (Fin 13)) ⊆ C.Out.filter fun v => C.q4 v = 0 :=
            insert_subset (mem_filter.mpr ⟨hv0O, hv0q0⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hv1O, hq0⟩))
          have := (card_le_card hsub).trans C.hOut_q0; rw [card_pair hv1ne.symm] at this; omega
        cases hcb' : C.colB v1 with
        | none => have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
        | some cb' =>
          have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
          have hne : cb' ≠ b := fun e => disjoint_left.mp (C.hSch_disj v1) hv1b (by rw [C.hforb_eq v1 hv1P, hcb', e]; simp)
          have hcb'_a : cb' = a := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 hab ha6 hb6 hne' hne; omega
          exact hkill_v1_a v1 hv1O hv1ne hv1q1 hv1b (hcb'_a ▸ hcb') (Or.inl hb6)
  · -- NEITHER u1 NOR u2 is in B0 => u1, u2 ∈ U \ B0, B0 ⊆ {u0}!
    push Not at hB_nf
    have hu1_UB0 : u1 ∈ U \ B0 := mem_sdiff.mpr ⟨hu1U, hB_nf.1⟩
    have hu2_UB0 : u2 ∈ U \ B0 := mem_sdiff.mpr ⟨hu2U, hB_nf.2⟩
    by_cases hu0B : u0 ∈ B0
    · -- B0 = {u0}!
      have hB0_eq : B0 = {u0} := eq_of_subset_of_card_le (fun t ht => by
        have htU := (mem_filter.mp ht).1; rw [hU_eq] at htU
        rcases mem_insert.mp htU with rfl | h1; exact mem_singleton_self _
        rcases mem_insert.mp h1 with rfl | h2; exact absurd ht hB_nf.1; exact absurd (mem_singleton.mp h2 ▸ ht) hB_nf.2)
        (by rw [card_singleton]; exact card_pos.mpr ⟨u0, hu0B⟩)
      obtain ⟨a, ha, hanfs, b, hb, hbnfs, hab, hAa_Out, w, hw, hw_mid⟩ :
          ∃ a ∈ U \ B0, a ∉ C.forb6 C.s ∧ ∃ b ∈ U \ B0, b ∉ C.forb6 C.s ∧ a ≠ b ∧
            C.A a ⊆ C.Out ∧ ∃ w ∈ C.A b \ C.Out, C.Sch w = {b, u0} := by
        by_cases h1 : (C.A u1 \ C.Out).Nonempty
        · obtain ⟨w, hw⟩ := h1
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 u1 hu1_UB0).2.1 (e ▸ hwA)
          have hu0_w : u0 ∈ C.Sch w := by
            by_contra hnu0; apply hno_clean_nf u1 hu1_UB0 hu1_nfs w hw
            intro t ht; have htU := ((hFull8_of_nB0 u1 hu1_UB0).2.2 w hw).2.1 ht
            have hntB : t ∉ B0 := fun htB => hnu0 (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
            exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ht⟩, hwno⟩)).1
          have hSw_eq : C.Sch w = {u1, u0} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hu0_w))
            (by rw [card_pair hu0_ne1.symm, C.hSch_card w, C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hmid_dT1 u1 hu1_UB0 w hw]; omega)).symm
          have hAu2_Out : C.A u2 ⊆ C.Out := by
            by_contra hns; obtain ⟨w', hw'⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
            have hne : w' ≠ w := fun e => by
              have hm : u2 ∈ C.Sch w := e ▸ (mem_filter.mp (mem_sdiff.mp hw').1).2
              rw [hSw_eq] at hm; rcases mem_insert.mp hm with h' | h''; exact hu12 h'.symm; exact hu0_ne2 (mem_singleton.mp h'').symm
            have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
            apply hno_clean_nf u2 hu2_UB0 hu2_nfs w' hw'
            intro t ht; have htU := ((hFull8_of_nB0 u2 hu2_UB0).2.2 w' hw').2.1 ht
            have hntB : t ∉ B0 := fun htB => ((C.bad0_mid_unique U (mem_filter.mp hu0B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hu0_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
            exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, ht⟩, hw'no⟩)).1
          exact ⟨u2, hu2_UB0, hu2_nfs, u1, hu1_UB0, hu1_nfs, hu12.symm, hAu2_Out, w, hw, hSw_eq⟩
        · have hAu1_Out : C.A u1 ⊆ C.Out := sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp h1)
          have h2 : (C.A u2 \ C.Out).Nonempty := by
            by_contra he; exact hno_two_Out u1 u2 hu12 (hFull8_of_nB0 u1 hu1_UB0).1 (hFull8_of_nB0 u2 hu2_UB0).1
              ⟨hAu1_Out, sdiff_eq_empty_iff_subset.mp (not_nonempty_iff_eq_empty.mp he)⟩
          obtain ⟨w, hw⟩ := h2
          have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
          have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => (hFull8_of_nB0 u2 hu2_UB0).2.1 (e ▸ hwA)
          have hu0_w : u0 ∈ C.Sch w := by
            by_contra hnu0; apply hno_clean_nf u2 hu2_UB0 hu2_nfs w hw
            intro t ht; have htU := ((hFull8_of_nB0 u2 hu2_UB0).2.2 w hw).2.1 ht
            have hntB : t ∉ B0 := fun htB => hnu0 (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
            exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, ht⟩, hwno⟩)).1
          have hSw_eq : C.Sch w = {u2, u0} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hu0_w))
            (by rw [card_pair hu0_ne2.symm, C.hSch_card w, C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hmid_dT1 u2 hu2_UB0 w hw]; omega)).symm
          exact ⟨u1, hu1_UB0, hu1_nfs, u2, hu2_UB0, hu2_nfs, hu12, hAu1_Out, w, hw, hSw_eq⟩
      have haU := (mem_sdiff.mp ha).1; have hbU := (mem_sdiff.mp hb).1
      have ha8 := (hFull8_of_nB0 a ha).1; have hb8 := (hFull8_of_nB0 b hb).1
      have ha6 : C.bSc a = 6 := by have := (card_le_card hAa_Out).trans C.hOut_le2; have := C.bSc_le6 a; dsimp only [load] at ha8; omega
      have hO2 : C.Out.card = 2 := by have hc : (C.A a).card = 2 := by dsimp only [load] at ha8; omega
                                      have := card_le_card hAa_Out; have := C.hOut_le2; omega
      have hAa_eq : C.A a = C.Out := eq_of_subset_of_card_le hAa_Out (by dsimp only [load] at ha8; omega)
      have ha_neu0 : a ≠ u0 := fun e => (mem_sdiff.mp ha).2 (e ▸ hu0B)
      have hb_neu0 : b ≠ u0 := fun e => (mem_sdiff.mp hb).2 (e ▸ hu0B)
      have hU_abu0 : U = {u0, a, b} := (eq_of_subset_of_card_le (insert_subset hu0U (insert_subset haU (singleton_subset_iff.mpr hbU)))
        (by rw [card_insert_of_notMem (by simp [ha_neu0.symm, hb_neu0.symm]), card_pair hab, hU3])).symm
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2; have hwP := (mem_filter.mp hwA).1
      have hu0_w : u0 ∈ C.Sch w := hw_mid.symm ▸ mem_insert_of_mem (mem_singleton_self _)
      have hAb_mid1 : (C.A b \ C.Out).card ≤ 1 := by
        by_contra hgt; obtain ⟨w', hw', hne⟩ := exists_mem_ne (by omega : 1 < (C.A b \ C.Out).card) w
        have hw'A := (mem_sdiff.mp hw').1; have hw'no := (mem_sdiff.mp hw').2; have hw'P := (mem_filter.mp hw'A).1
        apply hno_clean_nf b hb hbnfs w' hw'
        intro t ht; have htU := ((hFull8_of_nB0 b hb).2.2 w' hw').2.1 ht
        have hntB : t ∉ B0 := fun htB => ((C.bad0_mid_unique U (mem_filter.mp hu0B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hu0_w⟩, hwno⟩)).2 w' (mem_sdiff.mpr ⟨hw'P, hw'no⟩) hne (mem_singleton.mp (hB0_eq ▸ htB) ▸ ht)
        exact ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨htU, hntB⟩)).2.2 w' (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hw'P, ht⟩, hw'no⟩)).1
      rcases C.hbSc_56 b with hb5 | hb6
      · -- bSc b = 5 (|A b| = 3) => Out ⊆ A b! So BOTH a and b are in Sch v for EVERY v ∈ Out!
        have hAb3 : (C.A b).card = 3 := by dsimp only [load] at hb8; omega
        have hOut_sub_Ab : C.Out ⊆ C.A b := by
          have hsd := card_sdiff_add_card_inter (C.A b) C.Out
          have hle := card_le_card (inter_subset_right (s₁ := C.A b) (s₂ := C.Out))
          have hi2 : (C.A b ∩ C.Out).card = 2 := by omega
          exact (eq_of_subset_of_card_le inter_subset_right (by rw [hO2, hi2])).symm ▸ inter_subset_left
        obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        obtain ⟨v0, hv0O, hv0ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v1
        have hv1P := C.Out_sub_P hv1O; have hv0P := C.Out_sub_P hv0O
        have hv1a : a ∈ C.Sch v1 := by have : v1 ∈ C.A a := hAa_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
        have hv1b : b ∈ C.Sch v1 := (mem_filter.mp (hOut_sub_Ab hv1O)).2
        have hv0a : a ∈ C.Sch v0 := by have : v0 ∈ C.A a := hAa_eq.symm ▸ hv0O; exact (mem_filter.mp this).2
        have hv0b : b ∈ C.Sch v0 := (mem_filter.mp (hOut_sub_Ab hv0O)).2
        have hSv1_eq : C.Sch v1 = {a, b} := (eq_of_subset_of_card_le (insert_subset hv1a (singleton_subset_iff.mpr hv1b))
          (by rw [card_pair hab, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
        have hu0_nv1 : u0 ∉ C.Sch v1 := by rw [hSv1_eq]; simp [ha_neu0.symm, hb_neu0.symm]
        have hu06 : C.bSc u0 = 6 := by
          rcases C.hbSc_56 u0 with h5 | h6
          · exfalso; have hB := (mem_filter.mp hu0B).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB
            exact hu0_nv1 (hB.2 v1 hv1O).1
          · exact h6
        have hu0_Bad := (mem_filter.mp hu0B).2; dsimp only [Bad0] at hu0_Bad; rw [if_pos hu06] at hu0_Bad
        obtain ⟨vu, hvuO, hvuS, _, hvusub, _⟩ := hu0_Bad
        have hvu_v0 : vu = v0 := by
          have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
          exact (mem_insert.mp (hOp ▸ hvuO)).resolve_left (fun e => by rw [e] at hvuS; exact hu0_nv1 hvuS) |> mem_singleton.mp
        rw [hvu_v0] at hvuS hvusub
        have hSv0_eq : C.Sch v0 = U := (eq_of_subset_of_card_le (by rw [hU_abu0]; exact insert_subset hvuS (insert_subset hv0a (singleton_subset_iff.mpr hv0b)))
          (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hU3]; omega)).symm
        have hu0_fv1 : u0 ∈ C.forb6 v1 := by
          cases hcb' : C.colB v1 with
          | none => exfalso; have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
          | some cb' =>
            have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
            have hne : cb' ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (by rw [C.hforb_eq v1 hv1P, hcb', e]; simp)
            have heq : cb' = u0 := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 ha_neu0 ha6 hu06 hne hne'; omega
            rw [C.hforb_eq v1 hv1P, hcb', heq]; simp
        exact hkill_ov2 v0 hv0O v1 hv1O hv0ne hSv0_eq hv1q1 a haU hanfs hv1a (by rw [hSv1_eq]; exact insert_subset haU (singleton_subset_iff.mpr hbU)) u0 hu0U hu0_fv1
      · -- bSc b = 6 AND bSc a = 6 => bSc u0 = 5 (Out ⊆ A u0), pick v1 ∈ Out (q4 v1 = 1):
        have hu05 : C.bSc u0 = 5 := C.bSc_eq5_of_ne_two_b6 hab ha6 hb6 ha_neu0.symm hb_neu0.symm
        have hu0_Bad := (mem_filter.mp hu0B).2; dsimp only [Bad0] at hu0_Bad; rw [if_neg (by omega)] at hu0_Bad
        obtain ⟨v1, hv1O, hv1q1⟩ : ∃ v1 ∈ C.Out, C.q4 v1 = 1 := by
          by_contra hall; push Not at hall
          have hsub : C.Out ⊆ C.Out.filter fun v => C.q4 v = 0 := fun v hvo =>
            mem_filter.mpr ⟨hvo, by have := C.hq_le v (C.Out_sub_P hvo); have := C.hOut_d1 v hvo; have := hall v hvo; omega⟩
          have := card_le_card hsub; have := C.hOut_q0; omega
        obtain ⟨v0, hv0O, hv0ne⟩ := exists_mem_ne (by omega : 1 < C.Out.card) v1
        have hv1P := C.Out_sub_P hv1O; have hv0P := C.Out_sub_P hv0O
        have hv1a : a ∈ C.Sch v1 := by have : v1 ∈ C.A a := hAa_eq.symm ▸ hv1O; exact (mem_filter.mp this).2
        have hv1u0 : u0 ∈ C.Sch v1 := (hu0_Bad.2 v1 hv1O).1
        have hSv1_eq : C.Sch v1 = {a, u0} := (eq_of_subset_of_card_le (insert_subset hv1a (singleton_subset_iff.mpr hv1u0))
          (by rw [card_pair ha_neu0, C.hSch_card v1, C.hneed v1, if_pos hv1P, if_pos hv1O, hv1q1])).symm
        have hb_nv1 : b ∉ C.Sch v1 := fun h => C.no_both_b6_in_Sch hv1P hv1q1 hab ha6 hb6 hv1a h
        have hv0b : b ∈ C.Sch v0 := by
          have hAb2 : (C.A b).card = 2 := by dsimp only [load] at hb8; omega
          have hsd := card_sdiff_add_card_inter (C.A b) C.Out
          obtain ⟨u, hu⟩ := card_pos.mp (by omega : 0 < (C.A b ∩ C.Out).card)
          have huA := (mem_inter.mp hu).1; have huO := (mem_inter.mp hu).2
          have hOp : C.Out = {v1, v0} := (eq_of_subset_of_card_le (insert_subset hv1O (singleton_subset_iff.mpr hv0O)) (by rw [card_pair hv0ne.symm, hO2])).symm
          rcases mem_insert.mp (hOp ▸ huO) with rfl | h'; exact absurd (mem_filter.mp huA).2 hb_nv1
          rw [mem_singleton.mp h'] at huA; exact (mem_filter.mp huA).2
        have hv0a : a ∈ C.Sch v0 := by have : v0 ∈ C.A a := hAa_eq.symm ▸ hv0O; exact (mem_filter.mp this).2
        have hv0u0 : u0 ∈ C.Sch v0 := (hu0_Bad.2 v0 hv0O).1
        have hSv0_eq : C.Sch v0 = U := (eq_of_subset_of_card_le (by rw [hU_abu0]; exact insert_subset hv0u0 (insert_subset hv0a (singleton_subset_iff.mpr hv0b)))
          (by rw [C.hSch_card v0, C.hneed v0, if_pos hv0P, if_pos hv0O, hU3]; omega)).symm
        have hb_fv1 : b ∈ C.forb6 v1 := by
          cases hcb' : C.colB v1 with
          | none => exfalso; have := (C.hcolB_none.2 v1 hv1P (C.hOut_d1 v1 hv1O) hcb').2; omega
          | some cb' =>
            have hcb'6 := (C.hcolB_some v1 hv1P cb' hcb').2.2.mp hv1q1
            have hne : cb' ≠ a := fun e => disjoint_left.mp (C.hSch_disj v1) hv1a (by rw [C.hforb_eq v1 hv1P, hcb', e]; simp)
            have heq : cb' = b := by by_contra hne'; have := C.bSc_eq5_of_ne_two_b6 hab ha6 hb6 hne hne'; omega
            rw [C.hforb_eq v1 hv1P, hcb', heq]; simp
        exact hkill_ov2 v0 hv0O v1 hv1O hv0ne hSv0_eq hv1q1 a haU hanfs hv1a (by rw [hSv1_eq]; exact insert_subset haU (singleton_subset_iff.mpr hu0U)) b hbU hb_fv1
    · -- B0 = ∅! Every w ∈ A u \ Out (u ∈ {u1, u2}) is automatically clean => contradicts hno_clean_nf!
      have hB0_emp : B0 = ∅ := eq_empty_iff_forall_notMem.mpr fun t ht => by
        have htU := (mem_filter.mp ht).1; rw [hU_eq] at htU
        rcases mem_insert.mp htU with rfl | h1; exact hu0B ht
        rcases mem_insert.mp h1 with rfl | h2; exact hB_nf.1 ht; exact hB_nf.2 (mem_singleton.mp h2 ▸ ht)
      have hsub1 : C.A u1 ⊆ C.Out := by
        by_contra hns; obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
        exact hno_clean_nf u1 hu1_UB0 hu1_nfs w hw (fun t ht =>
          ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨((hFull8_of_nB0 u1 hu1_UB0).2.2 w hw).2.1 ht, hB0_emp ▸ notMem_empty t⟩)).2.2 w
            (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, ht⟩, (mem_sdiff.mp hw).2⟩)).1)
      have hsub2 : C.A u2 ⊆ C.Out := by
        by_contra hns; obtain ⟨w, hw⟩ := nonempty_iff_ne_empty.mpr (mt sdiff_eq_empty_iff_subset.mp hns)
        exact hno_clean_nf u2 hu2_UB0 hu2_nfs w hw (fun t ht =>
          ((hFull8_of_nB0 t (mem_sdiff.mpr ⟨((hFull8_of_nB0 u2 hu2_UB0).2.2 w hw).2.1 ht, hB0_emp ▸ notMem_empty t⟩)).2.2 w
            (mem_sdiff.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp (mem_sdiff.mp hw).1).1, ht⟩, (mem_sdiff.mp hw).2⟩)).1)
      exact hno_two_Out u1 u2 hu12 (hFull8_of_nB0 u1 hu1_UB0).1 (hFull8_of_nB0 u2 hu2_UB0).1 ⟨hsub1, hsub2⟩


set_option maxHeartbeats 2000000 in
/-- Case `u = 3` (`|U| = 3`), using `hS_ov2_s` (overlap-reducing 2-swap between `Out` and `s`). -/
lemma peel_u3 (U : Finset (Fin 6)) (hU3 : U.card = 3)
    (hfail : ∀ c ∈ U, C.Fails U c)
    (hS_ov2_s : ∀ v1 ∈ C.Out, ∀ v2 ∈ C.Out, v1 ≠ v2 →
      ∀ c1 ∈ C.Sch v1, c1 ∈ C.Sch v2 →
      ∀ c2 ∈ C.Sch C.s, c2 ∉ C.Sch v1 → c2 ∉ C.Sch v2 → c2 ∉ C.forb6 v1 →
      C.hit6 v1 c1 ≤ C.hit6 v1 c2 →
      c1 ∈ C.Sch C.s ∨ c1 ∈ C.forb6 C.s) : False := by
  set B0 := U.filter fun c => C.Bad0 U c with hB0_def
  set S8 := univ.filter fun c : Fin 6 => C.load c = 8 with hS8_def
  have hB0_sub : B0 ⊆ U := filter_subset _ _
  have hU_ge7 : ∀ c ∈ U, 7 ≤ C.load c := fun c hc => C.load_ge7_of_fails U (by omega) c hc (hfail c hc)
  have hFull8_of_nB0 : ∀ c ∈ U \ B0, C.Full8 U c := fun c hc =>
    (C.fails_imp U (by omega) c (mem_sdiff.mp hc).1 (hfail c (mem_sdiff.mp hc).1)).resolve_left
      (fun hB => (mem_sdiff.mp hc).2 (mem_filter.mpr ⟨(mem_sdiff.mp hc).1, hB⟩))
  have hUB0_sub_S8 : U \ B0 ⊆ S8 := fun c hc => mem_filter.mpr ⟨mem_univ c, (hFull8_of_nB0 c hc).1⟩
  have hB0_le3 : B0.card ≤ 3 := (C.bad0_card_bounds U).1
  have hno_two_Out := C.u3_no_two_Out
  have hall_pos_of_S8 := C.u3_hall_pos_of_S8
  have hforb_le2 := C.u3_forb_le2
  have hB0_le2 : B0.card ≤ 2 := C.u3_bad0_le2 U hU3 hfail
  have hUB0_pos : 1 ≤ (U \ B0).card := by rw [card_sdiff_of_subset hB0_sub, hU3]; omega
  have hmid_dT1 : ∀ c ∈ U \ B0, ∀ w ∈ C.A c \ C.Out, C.dT w = 1 := fun c hc w hw => by
    have hFc := hFull8_of_nB0 c hc
    have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
    have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
    by_contra hne
    have hwd0 : C.dT w = 0 := by have := C.hd1 w hwP; omega
    have hwq0 : C.q4 w = 0 := by have := C.hq_le w hwP; omega
    have hwn4 : C.need6 w = 4 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd0, hwq0]
    have := card_le_card (hFc.2.2 w hw).2.1; rw [C.hSch_card w, hwn4, hU3] at this; omega
  have hex_mid : ∃ c8 ∈ U \ B0, (C.A c8 \ C.Out).Nonempty := C.u3_hex_mid U hU3 hfail hS_ov2_s hB0_le2
  have hS8_ge4 : 4 ≤ S8.card := C.u3_S8_ge4 U hU3 hfail hB0_le2 hex_mid
  obtain ⟨hSL42, hall_pos⟩ := hall_pos_of_S8 hS8_ge4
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
    · -- ∑ dT = 2 on P (size 4) => TWO dT=0 vertices s and w0 ≠ s; w0 avoids U \ B0 => Sch w0 ⊆ (univ \ U) ∪ B0;
      have hsd2_eq : ∑ v ∈ C.P, C.dT v = 2 := by omega
      have hU_b6 : ∀ c ∈ U, C.bSc c = 6 := fun c hc => by
        by_cases hcB : c ∈ B0
        · rcases C.hbSc_56 c with h5 | h6
          · exfalso; have hB := (mem_filter.mp hcB).2; dsimp only [Bad0] at hB; rw [if_neg (by omega)] at hB; omega
          · exact h6
        · rcases C.hbSc_56 c with h5 | h6
          · exfalso; have hFc' := hFull8_of_nB0 c (mem_sdiff.mpr ⟨hc, hcB⟩)
            have hAc3 : (C.A c).card = 3 := by have := hFc'.1; dsimp only [load] at this; omega
            have hall1 : ∀ v ∈ C.A c, C.dT v = 1 := fun v hv =>
              if ho : v ∈ C.Out then C.hOut_d1 v ho else hmid_dT1 c (mem_sdiff.mpr ⟨hc, hcB⟩) v (mem_sdiff.mpr ⟨hv, ho⟩)
            have h3 : 3 ≤ ∑ v ∈ C.P, C.dT v := by
              calc 3 = (C.A c).card := hAc3.symm
                _ = ∑ _v ∈ C.A c, 1 := by rw [sum_const, smul_eq_mul, mul_one]
                _ = ∑ v ∈ C.A c, C.dT v := sum_congr rfl fun v hv => (hall1 v hv).symm
                _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
            omega
          · exact h6
      have hsub : U ⊆ univ.filter fun c => C.bSc c = 6 := fun c hc => mem_filter.mpr ⟨mem_univ c, hU_b6 c hc⟩
      have := card_le_card hsub; rw [hU3, C.hB6_card] at this; omega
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
    obtain ⟨_, hsub8, hc4⟩ := C.w_full8_S8_lb hwP hwno hwnes hwd (mem_filter.mp hwA).2 hFc.1 hall8
    change _ ⊆ S8 at hsub8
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
      have hcb6 := (C.hcolB_some w hwP cb hcb).2.2.mp hwq1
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
  have hc7_nU : c_7 ∉ U := C.u3_c7_not_mem_U U hU3 hfail hS_ov2_s hB0_le2 hex_mid hS8_ge4 hP_ge5 hsd0 hfs1 hsn3 c_lo c_7 hlo7 hlo6 hc7_7 hS8_eq
  have hU_sub_S8 : U ⊆ S8 := fun x hx => by
    have h1 : x ≠ c_lo := fun e => hlo_nU (e ▸ hx)
    have h2 : x ≠ c_7 := fun e => hc7_nU (e ▸ hx)
    exact hS8_eq.symm ▸ mem_sdiff.mpr ⟨mem_univ x, by simp [h1, h2]⟩
  have hS8U_1 : (S8 \ U).card = 1 := by rw [card_sdiff_of_subset hU_sub_S8, hS8_4, hU3]
  obtain ⟨h, hh_eq⟩ := card_eq_one.mp hS8U_1
  have hhm := mem_sdiff.mp (hh_eq ▸ mem_singleton_self h)
  have hh_S8 : h ∈ S8 := hhm.1; have hh_nU : h ∉ U := hhm.2
  have hh_8 : C.load h = 8 := (mem_filter.mp hh_S8).2
  have hh_ne7 : h ≠ c_7 := fun e => by rw [e] at hh_8; omega
  have hh_nelo : h ≠ c_lo := fun e => by rw [e] at hh_8; omega
  have hS8_ins : S8 = insert h U := by
    ext x; simp only [mem_insert]
    constructor
    · intro hx; by_cases hxU : x ∈ U; exact Or.inr hxU; exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hx, hxU⟩))
    · rintro (rfl | hxU); exact hh_S8; exact hU_sub_S8 hxU
  have hUc_eq : univ \ U = {h, c_7, c_lo} := by
    ext x; simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro hxnU; by_cases hxS8 : x ∈ S8
      · exact Or.inl (mem_singleton.mp (hh_eq ▸ mem_sdiff.mpr ⟨hxS8, hxnU⟩))
      · rw [hS8_eq, mem_sdiff] at hxS8; push Not at hxS8
        rcases mem_insert.mp (hxS8 (mem_univ x)) with rfl | h'; exact Or.inr (Or.inr rfl); exact Or.inr (Or.inl (mem_singleton.mp h'))
    · rintro (rfl | rfl | rfl); exact hh_nU; exact hc7_nU; exact hlo_nU
  have hSs_sub : C.Sch C.s ⊆ {h, c_7, c_lo} ∪ B0 := fun x hx => by
    by_cases hxU : x ∈ U
    · refine mem_union_right _ ?_; by_contra hnxB
      exact (hFull8_of_nB0 x (mem_sdiff.mpr ⟨hxU, hnxB⟩)).2.1 (mem_filter.mpr ⟨C.hsP, hx⟩)
    · exact mem_union_left _ (hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ x, hxU⟩)
  by_cases hlos : c_lo ∈ C.Sch C.s
  swap
  · -- c_lo ∉ Sch s => ∀ c ∈ S8, c ∉ forb6 s!
    by_cases hhs : h ∈ C.Sch C.s
    · -- h ∈ Sch s! Pick c8 ∈ U \ B0, w ∈ A c8 \ Out:
      obtain ⟨c8, hc8, w, hw⟩ := hex_mid
      have hFc := hFull8_of_nB0 c8 hc8
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      have hwd := hmid_dT1 c8 hc8 w hw; have hwh0 := (hFc.2.2 w hw).1
      have hh_nw : h ∉ C.Sch w := fun hm => hh_nU ((hFc.2.2 w hw).2.1 hm)
      by_cases hclean : ∀ t ∈ C.Sch w, C.hit6 w t = 0
      · exact hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) (hclean_w_kill c8 hc8 w hw hclean h hh_S8 hh_nw hhs).2.2.1
      · push Not at hclean; obtain ⟨b1, hb1w, hb1h1⟩ := hclean
        have hb1U := (hFc.2.2 w hw).2.1 hb1w
        have hb1B : b1 ∈ B0 := by by_contra hn; have := ((hFull8_of_nB0 b1 (mem_sdiff.mpr ⟨hb1U, hn⟩)).2.2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb1w⟩, hwno⟩)).1; omega
        have hb1_ns : b1 ∉ C.Sch C.s := ((C.bad0_mid_unique U (mem_filter.mp hb1B).2).2 w (mem_sdiff.mpr ⟨mem_filter.mpr ⟨hwP, hb1w⟩, hwno⟩)).2 C.s (mem_sdiff.mpr ⟨C.hsP, C.s_notMem_Out⟩) hwnes.symm
        have hSw_card : (C.Sch w).card = 2 := by
          have hne : c8 ≠ b1 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb1B)
          have h2 : 2 ≤ (C.Sch w).card := by rw [← card_pair hne]; exact card_le_card (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hb1w))
          have hle2 : C.need6 w ≤ 2 := by rw [C.hneed w, if_pos hwP, if_neg hwno, if_neg hwnes, hwd]; omega
          rw [C.hSch_card w] at h2 ⊢; omega
        have hc8_neb1 : c8 ≠ b1 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb1B)
        have hSw_eq : C.Sch w = {c8, b1} := (eq_of_subset_of_card_le (insert_subset (mem_filter.mp hwA).2 (singleton_subset_iff.mpr hb1w)) (by rw [card_pair hc8_neb1, hSw_card])).symm
        obtain ⟨t, ht⟩ := card_pos.mp (by
          have hhlb := C.hhit_lb w hwP; rw [hwd] at hhlb
          have hsd := card_sdiff_add_card_inter (univ.filter fun t => C.hit6 w t = 1) (C.Sch w)
          have hi1 : ((univ.filter fun t => C.hit6 w t = 1) ∩ C.Sch w).card ≤ 1 := by
            have hsub : (univ.filter fun t => C.hit6 w t = 1) ∩ C.Sch w ⊆ {b1} := fun z hz => by
              have := (mem_inter.mp hz).2; rw [hSw_eq] at this
              exact (mem_insert.mp this).resolve_left (fun e => by have := (mem_filter.mp (mem_inter.mp hz).1).2; rw [e, hwh0] at this; omega)
            exact (card_le_card hsub).trans (by simp)
          omega : 0 < ((univ.filter fun t => C.hit6 w t = 1) \ C.Sch w).card)
        have ht_hit : C.hit6 w t = 1 := (mem_filter.mp (mem_sdiff.mp ht).1).2
        have ht_ns : t ∉ C.Sch C.s := fun hts =>
          hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) ((C.hS_s w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 t hts (mem_sdiff.mp ht).2 ht_hit).resolve_left (fun hm => hFc.2.1 (mem_filter.mpr ⟨C.hsP, hm⟩)))
        have ht_neh : t ≠ h := fun e => ht_ns (e ▸ hhs)
        have ht8 : C.load t = 8 := by
          have hle := C.hS1 w hwP hwnes c8 (mem_filter.mp hwA).2 hwh0 t (mem_sdiff.mp ht).2 ht_hit
          have h8 := C.load_le8 t; have hc8_8 := hFc.1; dsimp only [load, A] at hc8_8 h8 ⊢; omega
        have htU : t ∈ U := (mem_insert.mp (hS8_ins ▸ mem_filter.mpr ⟨mem_univ t, ht8⟩)).resolve_left ht_neh
        have hU_eq : U = {c8, b1, t} := (eq_of_subset_of_card_le
          (insert_subset (mem_sdiff.mp hc8).1 (insert_subset hb1U (singleton_subset_iff.mpr htU)))
          (by have h1 : c8 ≠ b1 := fun e => (mem_sdiff.mp hc8).2 (e ▸ hb1B)
              have h2 : c8 ≠ t := fun e => (mem_sdiff.mp ht).2 (e ▸ (mem_filter.mp hwA).2)
              have h3 : b1 ≠ t := fun e => (mem_sdiff.mp ht).2 (e ▸ hb1w)
              rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3, hU3])).symm
        have hSs_sub2 : C.Sch C.s ⊆ {h, c_7} := fun z hz => by
          by_cases hzU : z ∈ U
          · exfalso; rw [hU_eq] at hzU; rcases mem_insert.mp hzU with rfl | h1'; exact hFc.2.1 (mem_filter.mpr ⟨C.hsP, hz⟩)
            rcases mem_insert.mp h1' with rfl | h2'; exact hb1_ns hz; exact ht_ns (mem_singleton.mp h2' ▸ hz)
          · have hm : z ∈ ({h, c_7, c_lo} : Finset (Fin 6)) := hUc_eq ▸ mem_sdiff.mpr ⟨mem_univ z, hzU⟩
            rcases mem_insert.mp hm with rfl | h1'; exact mem_insert_self _ _
            rcases mem_insert.mp h1' with rfl | h2'; exact mem_insert_of_mem (mem_singleton_self _)
            exact absurd (mem_singleton.mp h2' ▸ hz) hlos
        have := card_le_card hSs_sub2; rw [C.hSch_card C.s, hsn3, card_pair hh_ne7] at this; omega
    · -- h ∉ Sch s AND c_lo ∉ Sch s => Sch s ⊆ {c_7} ∪ B0 => B0.card = 2 and B0 ⊆ Sch s!
      have hSs_sub' : C.Sch C.s ⊆ insert c_7 B0 := fun x hx => by
        rcases mem_union.mp (hSs_sub hx) with hl | hr
        · rcases mem_insert.mp hl with rfl | h1'; exact absurd hx hhs
          rcases mem_insert.mp h1' with rfl | h2'; exact mem_insert_self _ _
          exact absurd (mem_singleton.mp h2' ▸ hx) hlos
        · exact mem_insert_of_mem hr
      have hB2 : B0.card = 2 := by
        have hle := (card_le_card hSs_sub').trans (card_insert_le _ _); rw [C.hSch_card C.s, hsn3] at hle; omega
      have hSs_eq : C.Sch C.s = insert c_7 B0 := eq_of_subset_of_card_le hSs_sub'
        (by rw [card_insert_of_notMem (fun hm => hc7_nU (mem_filter.mp hm).1), hB2, C.hSch_card C.s, hsn3])
      obtain ⟨c8, hc8, w, hw⟩ := hex_mid
      have hFc := hFull8_of_nB0 c8 hc8
      have hwA := (mem_sdiff.mp hw).1; have hwno := (mem_sdiff.mp hw).2
      have hwP := (mem_filter.mp hwA).1; have hwnes : w ≠ C.s := fun e => hFc.2.1 (e ▸ hwA)
      have hUB0_eq : U \ B0 = {c8} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hc8) (by rw [card_singleton, card_sdiff_of_subset hB0_sub, hU3, hB2])).symm
      have hSw_eq : C.Sch w = {c8} := eq_of_subset_of_card_le (fun t ht => by
        have htU := (hFc.2.2 w hw).2.1 ht
        by_cases htB : t ∈ B0
        · exfalso; exact ((C.bad0_mid_unique U (mem_filter.mp htB).2).2 C.s (mem_sdiff.mpr ⟨mem_filter.mpr ⟨C.hsP, hSs_eq.symm ▸ mem_insert_of_mem htB⟩, C.s_notMem_Out⟩)).2 w (mem_sdiff.mpr ⟨hwP, hwno⟩) hwnes ht
        · exact hUB0_eq ▸ mem_sdiff.mpr ⟨htU, htB⟩) (by rw [card_singleton]; exact card_pos.mpr ⟨c8, (mem_filter.mp hwA).2⟩)
      have hall0 : ∀ t ∈ C.Sch w, C.hit6 w t = 0 := fun t ht => by rw [hSw_eq] at ht; rw [mem_singleton.mp ht]; exact (hFc.2.2 w hw).1
      obtain ⟨b1, hb1B⟩ := card_pos.mp (by omega : 0 < B0.card)
      have hc8_fs := (hclean_w_kill c8 hc8 w hw hall0 b1 (hU_sub_S8 (mem_filter.mp hb1B).1)
        (by rw [hSw_eq]; exact fun hm => (mem_sdiff.mp hc8).2 (mem_singleton.mp hm ▸ hb1B)) (hSs_eq.symm ▸ mem_insert_of_mem hb1B)).2.2.1
      exact hlo_ns_info hlos c8 (hUB0_sub_S8 hc8) hc8_fs
  obtain ⟨hlo_b5, hlo_6, hA_lo, hSL45⟩ := hlo_s_info hlos
  by_cases hsU_ne : (C.Sch C.s ∩ U).Nonempty
  · exact C.u3_step7_sU_ne U hU3 hfail hS_ov2_s hB0_le2 hex_mid hS8_ge4 hP_ge5 hsd0 hfs1 hsn3 c_lo c_7 hlo7 hlo6 hc7_7 hS8_eq hc7_nU hlos hsU_ne
  · exact C.u3_step7_sU_empty U hU3 hfail hS_ov2_s hB0_le2 hex_mid hS8_ge4 hP_ge5 hsd0 hfs1 hsn3 c_lo c_7 hlo7 hlo6 hc7_7 hS8_eq hc7_nU hlos hsU_ne

end OptACtx

end E19D6N4OptACases


theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1.H3 := by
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
  exact C.peel_u3 U hUcard hfail (fun u hu v hv huv x hxu hxv y hys hyu hyv hyf hle =>
    (hS6s u hu v hv huv x hxu hxv y hyu hyv hyf hle).2 hys)
