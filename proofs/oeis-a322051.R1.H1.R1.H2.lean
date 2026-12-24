import OMAReductions.R_oeis_a322051_R1_H1_R1
import Mathlib

-- Credit: @mjkang-estrella (Codex)

/-!
Represent a cell (x,y) at time t by bit x + 100 y + 202 t.
On the reachable box up to time 19 this is injective. The shift in
time makes all eight neighbor operations left shifts. Accumulate two
masks, recording at least one and at least two neighbors respectively.
Two short certificates for the final bit positions suffice for the counts.
-/
open OMA.S_oeis_a322051 OMA.R_oeis_a322051_R1_H1_R1

namespace KnightCount

abbrev Cell := ℤ × ℤ

def steps : List Cell :=
  [(1,2),(2,1),(-1,2),(-2,1),(1,-2),(2,-1),(-1,-2),(-2,-1)]

def shift (d : Cell) : ℕ := (202 - d.1 - 100*d.2).toNat

def seen (b : ℕ) : List Cell → ℕ × ℕ
  | [] => (0,0)
  | d::ds =>
    let p := seen b ds
    let u := b <<< shift d
    (p.1 ||| u,p.2 ||| (p.1 &&& u))

def step (b : ℕ) : ℕ :=
  let p := seen b steps
  (b <<< 202) ||| (p.1 ^^^ p.2)

def board : ℕ → ℕ
  | 0 => 1
  | t+1 => step (board t)

def fresh (t : ℕ) := board (t+1) ^^^ (board t <<< 202)

def hits (b k : ℕ) (s : Finset Cell) := s.filter (fun d => (b <<< shift d).testBit k)

lemma seen_spec (b k : ℕ) (ds : List Cell) (h : ds.Nodup) :
    ((seen b ds).1.testBit k = true ↔ 1 ≤ (hits b k ds.toFinset).card) ∧
    ((seen b ds).2.testBit k = true ↔ 2 ≤ (hits b k ds.toFinset).card) := by
  induction ds with
  | nil => simp [seen,hits]
  | cons d ds ih =>
    obtain ⟨hd,hs⟩ := List.nodup_cons.mp h
    obtain ⟨h1,h2⟩ := ih hs
    have hn : d ∉ hits b k ds.toFinset := by simp [hits,hd]
    have hc : (hits b k (d::ds).toFinset).card =
        if (b <<< shift d).testBit k then (hits b k ds.toFinset).card + 1
        else (hits b k ds.toFinset).card := by
      rw [List.toFinset_cons,hits,Finset.filter_insert]
      split
      · exact Finset.card_insert_of_notMem hn
      rfl
    simp only [seen,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,h1,h2,hc]
    clear hc h1 h2
    by_cases hu : (b <<< shift d).testBit k = true <;> simp [hu]
    exact fun h => Finset.card_pos.mp (by omega)

lemma bit_xor {x y k : ℕ} (hx : y.testBit k = true → x.testBit k = true) :
    (x ^^^ y).testBit k = true ↔ x.testBit k = true ∧ ¬ y.testBit k = true := by
  rw [Nat.testBit_xor]
  cases he : x.testBit k <;> cases hf : y.testBit k <;> simp_all

lemma step_spec (b k : ℕ) : (step b).testBit k = true ↔
    (b <<< 202).testBit k = true ∨ (hits b k knight).card = 1 := by
  obtain ⟨h1,h2⟩ := seen_spec b k steps (by decide)
  have eq : steps.toFinset = knight := by decide
  rw [eq] at h1 h2
  simp only [step,Nat.testBit_or,Bool.or_eq_true]
  rw [bit_xor (fun h => h1.mpr (le_trans (by decide) (h2.mp h))),h1,h2]
  exact or_congr Iff.rfl (by omega)

def addr (t : ℕ) (c : Cell) := c.1 + 100*c.2 + 202*(t:ℤ)

lemma small {d : Cell} (h : d ∈ knight) :
    -2 ≤ d.1 ∧ d.1 ≤ 2 ∧ -2 ≤ d.2 ∧ d.2 ≤ 2 := by
  rw [knight_mem] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma neg_move {d : Cell} (h : d ∈ knight) : -d ∈ knight := by
  rw [knight_mem] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

lemma bounds (t : ℕ) (c : Cell) (h : c ∈ gen t) :
    -2 * (t:ℤ) ≤ c.1 ∧ c.1 ≤ 2 * (t:ℤ) ∧ -2 * (t:ℤ) ≤ c.2 ∧ c.2 ≤ 2 * (t:ℤ) := by
  induction t generalizing c with
  | zero => simp [gen] at h;subst c;decide
  | succ t ih =>
    rcases (mem_gen_succ t c).mp h with h|⟨⟨a,ha,hc⟩,_⟩
    · have := ih c h;omega
    have e := small ((mem_nbrs _ _).mp hc)
    have ea := ih a ha
    simp only [Prod.fst_sub,Prod.snd_sub] at e
    omega

lemma nonneg {t : ℕ} {c : Cell} (h : c ∈ gen t) : 0 ≤ addr t c := by
  have := bounds t c h
  unfold addr;omega

lemma addr_inj {x y : Cell} (hx : -42 ≤ x.1 ∧ x.1 ≤ 42)
    (hy : -42 ≤ y.1 ∧ y.1 ≤ 42) {t : ℕ} (eq : addr t x = addr t y) : x = y := by
  unfold addr at eq
  have he : x.2 = y.2 := by omega
  exact Prod.ext (by omega) he

lemma birth (t : ℕ) (c : Cell) : c ∈ gen (t+1) ↔
    c ∈ gen t ∨ ((nbrs c).filter (fun d => d ∈ gen t)).card = 1 := by
  rw [mem_gen_succ]
  constructor
  · rintro (h|h);exact .inl h;exact .inr h.2.2
  rintro (h|h)
  · exact Or.inl h
  by_cases hc : c ∈ gen t
  · exact Or.inl hc
  obtain ⟨p,hp⟩ := Finset.card_pos.mp (by rw [h];decide :
    0 < ((nbrs c).filter (fun d => d ∈ gen t)).card)
  obtain ⟨ha,hb⟩ := Finset.mem_filter.mp hp
  refine Or.inr ⟨⟨p,hb,(mem_nbrs _ _).mpr ?_⟩,hc,h⟩
  rw [← neg_sub]
  exact neg_move ((mem_nbrs _ _).mp ha)

def valid (t b : ℕ) := ∀ k : ℕ, b.testBit k = true ↔ ∃ c ∈ gen t, addr t c = k

lemma shifted {t b : ℕ} (h : valid t b) (k r : ℕ) :
    (b <<< r).testBit k = true ↔ ∃ c ∈ gen t, addr t c + r = k := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,h]
  constructor
  · rintro ⟨h1,c,hc,eq⟩
    exact ⟨c,hc,by omega⟩
  rintro ⟨c,hc,eq⟩
  have := nonneg hc
  exact ⟨by omega,c,hc,by omega⟩

lemma near {t b : ℕ} (h : valid t b) (k : ℕ) {d : Cell} (hd : d ∈ knight) :
    (b <<< shift d).testBit k = true ↔ ∃ c ∈ gen t, addr (t+1) (c-d) = k := by
  have he := small hd
  rw [shifted h]
  refine exists_congr fun c => and_congr Iff.rfl ?_
  simp only [addr,shift,Prod.fst_sub,Prod.snd_sub]
  omega

lemma old {t b : ℕ} (h : valid t b) (k : ℕ) :
    (b <<< 202).testBit k = true ↔ ∃ c ∈ gen t, addr (t+1) c = k := by
  rw [shifted h]
  refine exists_congr fun c => and_congr Iff.rfl ?_
  unfold addr;omega

lemma match_count {t b : ℕ} (ht : t < 19) (h : valid t b)
    {c : Cell} (hc : -38 ≤ c.1 ∧ c.1 ≤ 38)
    {k : ℕ} (eq : addr (t+1) c = k) :
    (hits b k knight).card = ((nbrs c).filter (fun u => u ∈ gen t)).card := by
  rw [nbrs,Finset.filter_image,Finset.card_image_of_injective _
    (show Function.Injective (fun d : Cell => c + d) from add_right_injective c)]
  congr 1
  apply Finset.filter_congr
  intro d hd
  rw [near h k hd]
  have hm := small hd
  constructor
  · rintro ⟨p,hp,he⟩
    have ep := bounds t p hp
    have ep' : p-d = c := addr_inj
      (by simp only [Prod.fst_sub];omega) (by omega) (he.trans eq.symm)
    rwa [← ep',sub_add_cancel]
  intro ha
  exact ⟨c+d,ha,by rwa [add_sub_cancel_right]⟩

lemma step_valid {t b : ℕ} (ht : t < 19) (h : valid t b) : valid (t+1) (step b) := by
  intro k
  rw [step_spec,old h]
  constructor
  · rintro (⟨c,hc,eq⟩|hm)
    · exact ⟨c,gen_mono _ hc,eq⟩
    obtain ⟨d,hd⟩ := Finset.card_pos.mp
      (by rw [hm];decide : 0 < (hits b k knight).card)
    obtain ⟨hk,hb⟩ := Finset.mem_filter.mp hd
    obtain ⟨p,hp,he⟩ := (near h k hk).mp hb
    have hs := small hk
    have hq := bounds t p hp
    have hh : -38 ≤ (p-d).1 ∧ (p-d).1 ≤ 38 := by simp only [Prod.fst_sub];omega
    rw [match_count ht h hh he] at hm
    exact ⟨p-d,(birth _ _).mpr (Or.inr hm),he⟩
  rintro ⟨c,hc,eq⟩
  have hh := bounds _ _ hc
  rcases (birth t c).mp hc with ho|hn
  · exact Or.inl ⟨c,ho,eq⟩
  right
  rw [match_count ht h (c := c) (by omega) eq]
  exact hn

lemma spec (t : ℕ) (ht : t ≤ 19) : valid t (board t) := by
  induction t with
  | zero =>
    intro k
    rw [board,show (1:ℕ) = 2^0 by rfl,Nat.testBit_two_pow]
    simp [gen,addr,eq_comm]
  | succ t ih => exact step_valid (by omega) (ih (by omega))

lemma born (t : ℕ) (ht : t < 19) (k : ℕ) :
    (fresh t).testBit k = true ↔ ∃ c ∈ gen (t+1) \ gen t, addr (t+1) c = k := by
  have h := spec (t+1) (by omega)
  have g := old (spec t ht.le) k
  have he : (board t <<< 202).testBit k = true → (board (t+1)).testBit k = true := by
    rw [g,h]
    rintro ⟨c,hc,eq⟩
    exact ⟨c,gen_mono _ hc,eq⟩
  rw [fresh,bit_xor he,h,g]
  constructor
  · rintro ⟨⟨c,hc,eq⟩,hn⟩
    exact ⟨c,Finset.mem_sdiff.mpr ⟨hc,fun q => hn ⟨c,q,eq⟩⟩,eq⟩
  rintro ⟨c,hc,eq⟩
  obtain ⟨hc,hn⟩ := Finset.mem_sdiff.mp hc
  refine ⟨⟨c,hc,eq⟩,?_⟩
  rintro ⟨p,hp,he'⟩
  have hc' := bounds _ _ hc
  have hp' := bounds _ _ hp
  exact hn ((addr_inj (by omega) (by omega) (he'.trans eq.symm)) ▸ hp)

def pos11 : List ℕ := [
  11,13,15,17,27,29,31,33,110,118,126,134,209,211,
  217,219,225,227,233,235,308,310,312,316,318,320,324,326,
  328,332,334,336,411,417,427,433,508,520,524,536,708,720,
  724,736,803,805,807,809,835,837,839,841,902,908,910,912,
  916,920,924,928,932,934,936,942,1001,1003,1009,1011,1017,1019,
  1025,1027,1033,1035,1041,1043,1100,1102,1104,1110,1134,1140,1142,1144,
  1203,1209,1235,1241,1300,1344,1500,1544,1603,1609,1635,1641,1700,1702,
  1704,1710,1734,1740,1742,1744,1801,1803,1841,1843,1902,1910,1934,1942,
  2003,2005,2007,2009,2035,2037,2039,2041,2403,2405,2407,2409,2435,2437,
  2439,2441,2502,2510,2534,2542,2601,2603,2641,2643,2700,2702,2704,2710,
  2734,2740,2742,2744,2803,2809,2835,2841,2900,2944,3100,3144,3203,3209,
  3235,3241,3300,3302,3304,3310,3334,3340,3342,3344,3401,3403,3409,3411,
  3417,3419,3425,3427,3433,3435,3441,3443,3502,3508,3510,3512,3516,3520,
  3524,3528,3532,3534,3536,3542,3603,3605,3607,3609,3635,3637,3639,3641,
  3708,3720,3724,3736,3908,3920,3924,3936,4011,4017,4027,4033,4108,4110,
  4112,4116,4118,4120,4124,4126,4128,4132,4134,4136,4209,4211,4217,4219,
  4225,4227,4233,4235,4310,4318,4326,4334,4411,4413,4415,4417,4427,4429,
  4431,4433]

set_option maxRecDepth 6000 in
lemma check11 : fresh 10 = (pos11.map (fun i => 2^i)).sum := by decide +kernel
set_option maxRecDepth 6000 in
lemma order11 : List.IsChain (· < ·) pos11 := by decide +kernel

def pos19 : List ℕ := [
  19,21,23,25,51,53,55,57,118,126,150,158,217,219,
  225,227,249,251,257,259,316,318,320,324,326,328,348,350,
  352,356,358,360,419,425,451,457,516,528,548,560,716,728,
  748,760,916,920,924,928,948,952,956,960,1017,1019,1025,1027,
  1049,1051,1057,1059,1603,1605,1607,1609,1667,1669,1671,1673,1702,1710,
  1766,1774,1801,1803,1873,1875,1900,1902,1904,1910,1966,1972,1974,1976,
  2003,2009,2067,2073,2100,2176,2300,2376,2403,2409,2467,2473,2500,2502,
  2504,2510,2566,2572,2574,2576,2601,2603,2673,2675,2702,2710,2766,2774,
  2803,2805,2807,2809,2867,2869,2871,2873,4803,4805,4807,4809,4867,4869,
  4871,4873,4902,4910,4966,4974,5001,5003,5073,5075,5100,5102,5104,5110,
  5166,5172,5174,5176,5203,5209,5267,5273,5300,5376,5500,5576,5603,5609,
  5667,5673,5700,5702,5704,5710,5766,5772,5774,5776,5801,5803,5873,5875,
  5902,5910,5966,5974,6003,6005,6007,6009,6067,6069,6071,6073,6617,6619,
  6625,6627,6649,6651,6657,6659,6716,6720,6724,6728,6748,6752,6756,6760,
  6916,6928,6948,6960,7116,7128,7148,7160,7219,7225,7251,7257,7316,7318,
  7320,7324,7326,7328,7348,7350,7352,7356,7358,7360,7417,7419,7425,7427,
  7449,7451,7457,7459,7518,7526,7550,7558,7619,7621,7623,7625,7651,7653,
  7655,7657]

set_option maxRecDepth 6000 in
lemma check19 : fresh 18 = (pos19.map (fun i => 2^i)).sum := by decide +kernel
set_option maxRecDepth 6000 in
lemma order19 : List.IsChain (· < ·) pos19 := by decide +kernel

lemma card (t : ℕ) (ht : t < 19) (L : List ℕ)
    (ls : List.IsChain (· < ·) L) (he : fresh t = (L.map (fun i => 2^i)).sum) :
    (gen (t+1) \ gen t).card = L.length := by
  let f : Cell → ℕ := fun c => (addr (t+1) c).toNat
  have hs : (gen (t+1) \ gen t).image f = (fresh t).bitIndices.toFinset := by
    ext k
    rw [List.mem_toFinset,Nat.mem_bitIndices,born t ht,Finset.mem_image]
    refine exists_congr fun c => and_congr_right fun hc => ?_
    have hn := nonneg (Finset.mem_sdiff.mp hc).1
    unfold f;omega
  have hi : Set.InjOn f ↑(gen (t+1) \ gen t) := by
    intro a ha b hb eq
    have h1 := (Finset.mem_sdiff.mp ha).1
    have h2 := (Finset.mem_sdiff.mp hb).1
    have e1 := bounds _ _ h1
    have e2 := bounds _ _ h2
    have p1 := nonneg h1
    have p2 := nonneg h2
    unfold f at eq
    exact addr_inj (t := t+1) (by omega) (by omega) (by omega)
  have hl : L.SortedLT := ls.pairwise.sortedLT
  rw [← Finset.card_image_iff.mpr hi,hs,he,Nat.bitIndices_sum_map_two_pow hl,
    List.toFinset_card_of_nodup ls.pairwise.nodup]

end KnightCount

open KnightCount in
theorem OMA.solution : OMA.R_oeis_a322051_R1_H1_R1.H2 := by
  exact (card 10 (by decide) pos11 order11 check11).trans
    ((by decide +kernel : pos11.length = pos19.length).trans
      (card 18 (by decide) pos19 order19 check19).symm)

