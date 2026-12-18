import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.List.Lex
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
A Tutte obstruction partitions a linear family of large blocks into odd
classes. After putting a pentad on the first five points, a finite search
checks the possible class sizes. The search retains all compatible rows and
checks the exceptional terminal rows by coloring the classes directly.
-/

namespace E19EightLarge

open Finset
open scoped Classical

private abbrev Block := Finset (Fin 12)
private abbrev Space := Finset Block
private abbrev Triples (L : Space) := L.filter fun a => 3 ≤ a.card

private abbrev Coloring (K : Space) (k : ℕ) :=
  ∃ c : K → Fin k, ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B

private abbrev Linear (K : Space) :=
  ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1

private def disjGraph (H : Space) : SimpleGraph ↑H where
  Adj A B := A ≠ B ∧ Disjoint A.1 B.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private lemma disjGraph_adj {H : Space} (A B : ↑H) :
    (disjGraph H).Adj A B ↔ A ≠ B ∧ Disjoint A.1 B.1 := Iff.rfl

private def gauxAdj (K : Space) (d : ℕ) : ↑K ⊕ Fin d → ↑K ⊕ Fin d → Prop
  | Sum.inl A, Sum.inl B => (disjGraph K).Adj A B
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => True
  | Sum.inr i, Sum.inr j => i ≠ j


private def decode (m : ℕ) : Block := univ.filter (fun i => m.testBit i.val)
private def size (m : ℕ) : ℕ := (decode m).card

private def candidates : List (ℕ × ℕ) := [
  (97,2), (98,2), (100,2), (104,2), (112,2), (161,2), (162,2), (164,2), (168,2), (176,2), (193,2), (194,2),
  (196,2), (200,2), (208,2), (224,2), (225,5), (226,5), (228,5), (232,5), (240,5), (289,2), (290,2), (292,2),
  (296,2), (304,2), (321,2), (322,2), (324,2), (328,2), (336,2), (352,2), (353,5), (354,5), (356,5), (360,5),
  (368,5), (385,2), (386,2), (388,2), (392,2), (400,2), (416,2), (417,5), (418,5), (420,5), (424,5), (432,5),
  (448,2), (449,5), (450,5), (452,5), (456,5), (464,5), (480,5), (481,9), (482,9), (484,9), (488,9), (496,9),
  (545,2), (546,2), (548,2), (552,2), (560,2), (577,2), (578,2), (580,2), (584,2), (592,2), (608,2), (609,5),
  (610,5), (612,5), (616,5), (624,5), (641,2), (642,2), (644,2), (648,2), (656,2), (672,2), (673,5), (674,5),
  (676,5), (680,5), (688,5), (704,2), (705,5), (706,5), (708,5), (712,5), (720,5), (736,5), (737,9), (738,9),
  (740,9), (744,9), (752,9), (769,2), (770,2), (772,2), (776,2), (784,2), (800,2), (801,5), (802,5), (804,5),
  (808,5), (816,5), (832,2), (833,5), (834,5), (836,5), (840,5), (848,5), (864,5), (865,9), (866,9), (868,9),
  (872,9), (880,9), (896,2), (897,5), (898,5), (900,5), (904,5), (912,5), (928,5), (929,9), (930,9), (932,9),
  (936,9), (944,9), (960,5), (961,9), (962,9), (964,9), (968,9), (976,9), (992,9), (1057,2), (1058,2), (1060,2),
  (1064,2), (1072,2), (1089,2), (1090,2), (1092,2), (1096,2), (1104,2), (1120,2), (1121,5), (1122,5), (1124,5), (1128,5),
  (1136,5), (1153,2), (1154,2), (1156,2), (1160,2), (1168,2), (1184,2), (1185,5), (1186,5), (1188,5), (1192,5), (1200,5),
  (1216,2), (1217,5), (1218,5), (1220,5), (1224,5), (1232,5), (1248,5), (1249,9), (1250,9), (1252,9), (1256,9), (1264,9),
  (1281,2), (1282,2), (1284,2), (1288,2), (1296,2), (1312,2), (1313,5), (1314,5), (1316,5), (1320,5), (1328,5), (1344,2),
  (1345,5), (1346,5), (1348,5), (1352,5), (1360,5), (1376,5), (1377,9), (1378,9), (1380,9), (1384,9), (1392,9), (1408,2),
  (1409,5), (1410,5), (1412,5), (1416,5), (1424,5), (1440,5), (1441,9), (1442,9), (1444,9), (1448,9), (1456,9), (1472,5),
  (1473,9), (1474,9), (1476,9), (1480,9), (1488,9), (1504,9), (1537,2), (1538,2), (1540,2), (1544,2), (1552,2), (1568,2),
  (1569,5), (1570,5), (1572,5), (1576,5), (1584,5), (1600,2), (1601,5), (1602,5), (1604,5), (1608,5), (1616,5), (1632,5),
  (1633,9), (1634,9), (1636,9), (1640,9), (1648,9), (1664,2), (1665,5), (1666,5), (1668,5), (1672,5), (1680,5), (1696,5),
  (1697,9), (1698,9), (1700,9), (1704,9), (1712,9), (1728,5), (1729,9), (1730,9), (1732,9), (1736,9), (1744,9), (1760,9),
  (1792,2), (1793,5), (1794,5), (1796,5), (1800,5), (1808,5), (1824,5), (1825,9), (1826,9), (1828,9), (1832,9), (1840,9),
  (1856,5), (1857,9), (1858,9), (1860,9), (1864,9), (1872,9), (1888,9), (1920,5), (1921,9), (1922,9), (1924,9), (1928,9),
  (1936,9), (1952,9), (1984,9), (2081,2), (2082,2), (2084,2), (2088,2), (2096,2), (2113,2), (2114,2), (2116,2), (2120,2),
  (2128,2), (2144,2), (2145,5), (2146,5), (2148,5), (2152,5), (2160,5), (2177,2), (2178,2), (2180,2), (2184,2), (2192,2),
  (2208,2), (2209,5), (2210,5), (2212,5), (2216,5), (2224,5), (2240,2), (2241,5), (2242,5), (2244,5), (2248,5), (2256,5),
  (2272,5), (2273,9), (2274,9), (2276,9), (2280,9), (2288,9), (2305,2), (2306,2), (2308,2), (2312,2), (2320,2), (2336,2),
  (2337,5), (2338,5), (2340,5), (2344,5), (2352,5), (2368,2), (2369,5), (2370,5), (2372,5), (2376,5), (2384,5), (2400,5),
  (2401,9), (2402,9), (2404,9), (2408,9), (2416,9), (2432,2), (2433,5), (2434,5), (2436,5), (2440,5), (2448,5), (2464,5),
  (2465,9), (2466,9), (2468,9), (2472,9), (2480,9), (2496,5), (2497,9), (2498,9), (2500,9), (2504,9), (2512,9), (2528,9),
  (2561,2), (2562,2), (2564,2), (2568,2), (2576,2), (2592,2), (2593,5), (2594,5), (2596,5), (2600,5), (2608,5), (2624,2),
  (2625,5), (2626,5), (2628,5), (2632,5), (2640,5), (2656,5), (2657,9), (2658,9), (2660,9), (2664,9), (2672,9), (2688,2),
  (2689,5), (2690,5), (2692,5), (2696,5), (2704,5), (2720,5), (2721,9), (2722,9), (2724,9), (2728,9), (2736,9), (2752,5),
  (2753,9), (2754,9), (2756,9), (2760,9), (2768,9), (2784,9), (2816,2), (2817,5), (2818,5), (2820,5), (2824,5), (2832,5),
  (2848,5), (2849,9), (2850,9), (2852,9), (2856,9), (2864,9), (2880,5), (2881,9), (2882,9), (2884,9), (2888,9), (2896,9),
  (2912,9), (2944,5), (2945,9), (2946,9), (2948,9), (2952,9), (2960,9), (2976,9), (3008,9), (3073,2), (3074,2), (3076,2),
  (3080,2), (3088,2), (3104,2), (3105,5), (3106,5), (3108,5), (3112,5), (3120,5), (3136,2), (3137,5), (3138,5), (3140,5),
  (3144,5), (3152,5), (3168,5), (3169,9), (3170,9), (3172,9), (3176,9), (3184,9), (3200,2), (3201,5), (3202,5), (3204,5),
  (3208,5), (3216,5), (3232,5), (3233,9), (3234,9), (3236,9), (3240,9), (3248,9), (3264,5), (3265,9), (3266,9), (3268,9),
  (3272,9), (3280,9), (3296,9), (3328,2), (3329,5), (3330,5), (3332,5), (3336,5), (3344,5), (3360,5), (3361,9), (3362,9),
  (3364,9), (3368,9), (3376,9), (3392,5), (3393,9), (3394,9), (3396,9), (3400,9), (3408,9), (3424,9), (3456,5), (3457,9),
  (3458,9), (3460,9), (3464,9), (3472,9), (3488,9), (3520,9), (3584,2), (3585,5), (3586,5), (3588,5), (3592,5), (3600,5),
  (3616,5), (3617,9), (3618,9), (3620,9), (3624,9), (3632,9), (3648,5), (3649,9), (3650,9), (3652,9), (3656,9), (3664,9),
  (3680,9), (3712,5), (3713,9), (3714,9), (3716,9), (3720,9), (3728,9), (3744,9), (3776,9), (3840,5), (3841,9), (3842,9),
  (3844,9), (3848,9), (3856,9), (3872,9), (3904,9), (3968,9)]

private def single (m : ℕ) : Bool := m != 0 && (m &&& (m-1)) == 0

private def compatible (same : Bool) (x y : ℕ) : Bool :=
  let i := x &&& y
  single i || (same && i == 0)

private def canonical (ties x : ℕ) : Bool :=
  (((x >>> 1) &&& (4095 ^^^ x)) &&& ties) == 0

private def newTies (ties x : ℕ) : ℕ :=
  ties &&& (4095 ^^^ (x ^^^ (x >>> 1)))

private def partitions : ℕ → ℕ → ℕ → List (List ℕ)
  | n, _, 0 => if n = 0 then [[]] else []
  | n, lo, q+1 =>
    (List.range (n+1)).flatMap fun a =>
      if lo ≤ a && a%2 == 1 then
        (partitions (n-a) a q).map (a :: ·)
      else []

private def agenda (s : List ℕ) (g : ℕ) : List (ℕ × ℕ) :=
  (List.range 15).flatMap fun k =>
    (((List.range s.length).map fun j => (j,k + if j = g then 1 else 0)).filter
      fun p => p.2 < s[p.1]!)

private def goodEnd (g cap : ℕ) (xs : List (ℕ × ℕ)) : Bool :=
  cap < 2 && g ≤ 8 && xs.all fun ⟨j,x⟩ =>
    j < 8 && xs.all fun ⟨k,y⟩ => j != k || x == y || (x &&& y) == 0

private abbrev Pool := List (ℕ × ℕ)

private def pool (global : Pool) (tab : List (ℕ × Pool)) (j : ℕ) : Pool :=
  match tab with
  | [] => global
  | (k,ps) :: tail => if j = k then ps else pool global tail j

private def search (g : ℕ) (agenda : List ℕ) (global : Pool) (tab : List (ℕ × Pool))
    (placed : List (ℕ × ℕ)) (ties cap : ℕ) : Bool :=
  match agenda with
  | [] => goodEnd g cap placed
  | j :: rest =>
    (pool global tab j).all fun ⟨x,w⟩ =>
      if w + 2 * rest.length ≤ cap && canonical ties x then
        let keep (same : Bool) (ys : Pool) := ys.filter fun ⟨y,v⟩ =>
          v + w + 2 * (rest.length - 1) ≤ cap && compatible same x y
        let newGlobal := keep false global
        let others := tab.filterMap fun (k,ys) => if k = j || !(rest.contains k) then
          none else some (k, keep false ys)
        let newTab := if rest.contains j then (j, keep true (pool global tab j)) :: others else others
        if rest.all fun k => rest.count k ≤ (pool newGlobal newTab k).length then
          search g rest newGlobal newTab ((j,x) :: placed) (newTies ties x) (cap-w)
        else true
      else true

private def unpruned (s : List ℕ) (j : ℕ) : Bool :=
  let rows := (agenda s j).map Prod.fst
  let global := candidates.filter (fun (x,w) =>
    w + 2 * (rows.length - 1) ≤ 29 && compatible (j == s.length) 31 x)
  let tab := if j < s.length then [(j,candidates.filter (fun (x,w) =>
    w + 2 * (rows.length - 1) ≤ 29 && compatible true 31 x))] else []
  search s.length rows global tab [(j,31)] 2031 29

private def required (s : List ℕ) (k : ℕ) : ℕ :=
  if 14 ≤ s.sum && s[k]! == 1 then 5 else 2

private def wideShape (s : List ℕ) : Prop :=
  14 ≤ s.sum ∧ 38 < 2 * s.sum + 3 * (s.filter (fun a => a < s.sum - 9)).length + 4

private instance (s : List ℕ) : Decidable (wideShape s) := by unfold wideShape; infer_instance

private def shape (s : List ℕ) (j : ℕ) : Bool :=
  if wideShape s then true else
  if 29 < ((agenda s j).map fun p => required s p.1).sum then true
  else unpruned s j

private def encode (a : Block) : ℕ :=
  (BitVec.ofBoolListLE (List.ofFn fun i : Fin 12 => decide (i ∈ a))).toNat

private lemma encode_lt (a : Block) : encode a < 4096 := by
  have h := (BitVec.ofBoolListLE (List.ofFn fun i : Fin 12 => decide (i ∈ a))).isLt
  simpa [encode] using h

private lemma bit_encode (a : Block) (i : Fin 12) : (encode a).testBit i.val = decide (i ∈ a) := by
  change (BitVec.ofBoolListLE _).getLsbD i.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases i <;> rfl

private lemma decode_encode (a : Block) : decode (encode a) = a := by
  ext i
  simp [decode, bit_encode, Finset.mem_filter]

private lemma decode_and (x y : ℕ) : decode (x &&& y) = decode x ∩ decode y := by
  ext i
  simp [decode]

private lemma bit_of_decode (x : ℕ) (i : Fin 12) : decide (i ∈ decode x) = x.testBit i.val := by
  simp [decode]

private lemma land_lt {x : ℕ} (hx : x < 4096) (y : ℕ) : x &&& y < 4096 := by
  change x &&& y < 2^12
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2^12 from hx) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hi))]

private lemma decode_zero : decode 0 = ∅ := by
  ext i
  simp [decode]

private lemma decode_eq_empty {x : ℕ} (hx : x < 4096) (hz : decode x = ∅) : x = 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · simpa [hz] using (bit_of_decode x ⟨i,hi⟩).symm
  · simp [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2^12 from hx) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ i)))]

private lemma single_pow (i : ℕ) : single (2^i) = true := by
  simp only [single, Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  refine ⟨pow_ne_zero _ (by decide), Nat.eq_of_testBit_eq fun j => ?_⟩
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_zero]
  by_cases h : i = j <;> simp [h]

private lemma single_if_card_one {x : ℕ} (hx : x < 4096) (hs : (decode x).card = 1) :
    single x = true := by
  obtain ⟨i, hi⟩ := card_eq_one.mp hs
  have hh : x = 2 ^ i.val := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < 12
    · rw [Nat.testBit_two_pow]
      simpa [hi, Fin.ext_iff, eq_comm] using (bit_of_decode x ⟨j,hj⟩).symm
    · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show x < 2^12 from hx) (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ j))), Nat.testBit_two_pow]
      simp [show i.val ≠ j by omega]
  rw [hh]
  exact single_pow _

private lemma compatible_of {x y : ℕ} (hx : x < 4096) (same : Bool)
    (h : (decode x ∩ decode y).card ≤ 1)
    (hpos : same = false → (decode x ∩ decode y).Nonempty) : compatible same x y = true := by
  rw [← decode_and] at h hpos
  change (single (x &&& y) || (same && (x &&& y) == 0)) = true
  by_cases h0 : (decode (x &&& y)).card = 0
  · have hZ := decode_eq_empty (land_lt hx y) (card_eq_zero.mp h0)
    cases same
    · have hp := card_pos.mpr (hpos rfl)
      omega
    · simp [hZ]
  · rw [single_if_card_one (land_lt hx y) (by omega)]
    rfl

private def weight (a : Block) := a.card.choose 2 - 1

private def generatedCandidates : List (ℕ × ℕ) :=
  (List.range 4096).filterMap fun m =>
    let s := size m
    if 3 ≤ s && s ≤ 5 && compatible true 31 m then
      some (m, if s = 3 then 2 else if s = 4 then 5 else 9)
    else none

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
private theorem candidate_cert : candidates = generatedCandidates := by rfl

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_0_0 : shape [1, 1, 1, 1, 1, 7] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_0_5 : shape [1, 1, 1, 1, 1, 7] 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_0_6 : shape [1, 1, 1, 1, 1, 7] 6 = true := by
  decide +kernel

private theorem cert12_0 (j : ℕ) (hj : j ≤ 6)
    (hh : j = 0 ∨ j = 6 ∨ ([1, 1, 1, 1, 1, 7] : List ℕ)[j-1]! ≠ ([1, 1, 1, 1, 1, 7] : List ℕ)[j]!) :
    shape [1, 1, 1, 1, 1, 7] j = true := by
  interval_cases j
  · exact case12_0_0
  · simp at hh
  · simp at hh
  · simp at hh
  · simp at hh
  · exact case12_0_5
  · exact case12_0_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_1_0 : shape [1, 1, 1, 1, 3, 5] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_1_4 : shape [1, 1, 1, 1, 3, 5] 4 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_1_5 : shape [1, 1, 1, 1, 3, 5] 5 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_1_6 : shape [1, 1, 1, 1, 3, 5] 6 = true := by
  decide +kernel

private theorem cert12_1 (j : ℕ) (hj : j ≤ 6)
    (hh : j = 0 ∨ j = 6 ∨ ([1, 1, 1, 1, 3, 5] : List ℕ)[j-1]! ≠ ([1, 1, 1, 1, 3, 5] : List ℕ)[j]!) :
    shape [1, 1, 1, 1, 3, 5] j = true := by
  interval_cases j
  · exact case12_1_0
  · simp at hh
  · simp at hh
  · simp at hh
  · exact case12_1_4
  · exact case12_1_5
  · exact case12_1_6

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_2_0 : shape [1, 1, 1, 3, 3, 3] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_2_3 : shape [1, 1, 1, 3, 3, 3] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case12_2_6 : shape [1, 1, 1, 3, 3, 3] 6 = true := by
  decide +kernel

private theorem cert12_2 (j : ℕ) (hj : j ≤ 6)
    (hh : j = 0 ∨ j = 6 ∨ ([1, 1, 1, 3, 3, 3] : List ℕ)[j-1]! ≠ ([1, 1, 1, 3, 3, 3] : List ℕ)[j]!) :
    shape [1, 1, 1, 3, 3, 3] j = true := by
  interval_cases j
  · exact case12_2_0
  · simp at hh
  · simp at hh
  · exact case12_2_3
  · simp at hh
  · simp at hh
  · exact case12_2_6

private theorem partition12 : partitions 12 1 6 = [[1, 1, 1, 1, 1, 7], [1, 1, 1, 1, 3, 5], [1, 1, 1, 3, 3, 3]] := by decide +kernel

private theorem covers12 (s : List ℕ) (hs : s ∈ partitions 12 1 6)
    (j : ℕ) (hj : j ≤ s.length) (hh : j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) :
    shape s j = true := by
  rw [partition12] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl
  · exact cert12_0 j hj hh
  · exact cert12_1 j hj hh
  · exact cert12_2 j hj hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_0_0 : shape [1, 1, 1, 11] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_0_3 : shape [1, 1, 1, 11] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_0_4 : shape [1, 1, 1, 11] 4 = true := by
  decide +kernel

private theorem cert14_0 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([1, 1, 1, 11] : List ℕ)[j-1]! ≠ ([1, 1, 1, 11] : List ℕ)[j]!) :
    shape [1, 1, 1, 11] j = true := by
  interval_cases j
  · exact case14_0_0
  · simp at hh
  · simp at hh
  · exact case14_0_3
  · exact case14_0_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_1_0 : shape [1, 1, 3, 9] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_1_2 : shape [1, 1, 3, 9] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_1_3 : shape [1, 1, 3, 9] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_1_4 : shape [1, 1, 3, 9] 4 = true := by
  decide +kernel

private theorem cert14_1 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([1, 1, 3, 9] : List ℕ)[j-1]! ≠ ([1, 1, 3, 9] : List ℕ)[j]!) :
    shape [1, 1, 3, 9] j = true := by
  interval_cases j
  · exact case14_1_0
  · simp at hh
  · exact case14_1_2
  · exact case14_1_3
  · exact case14_1_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_2_0 : shape [1, 1, 5, 7] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_2_2 : shape [1, 1, 5, 7] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_2_3 : shape [1, 1, 5, 7] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_2_4 : shape [1, 1, 5, 7] 4 = true := by
  decide +kernel

private theorem cert14_2 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([1, 1, 5, 7] : List ℕ)[j-1]! ≠ ([1, 1, 5, 7] : List ℕ)[j]!) :
    shape [1, 1, 5, 7] j = true := by
  interval_cases j
  · exact case14_2_0
  · simp at hh
  · exact case14_2_2
  · exact case14_2_3
  · exact case14_2_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_3_0 : shape [1, 3, 3, 7] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_3_1 : shape [1, 3, 3, 7] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_3_3 : shape [1, 3, 3, 7] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_3_4 : shape [1, 3, 3, 7] 4 = true := by
  decide +kernel

private theorem cert14_3 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([1, 3, 3, 7] : List ℕ)[j-1]! ≠ ([1, 3, 3, 7] : List ℕ)[j]!) :
    shape [1, 3, 3, 7] j = true := by
  interval_cases j
  · exact case14_3_0
  · exact case14_3_1
  · simp at hh
  · exact case14_3_3
  · exact case14_3_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_4_0 : shape [1, 3, 5, 5] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_4_1 : shape [1, 3, 5, 5] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_4_2 : shape [1, 3, 5, 5] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_4_4 : shape [1, 3, 5, 5] 4 = true := by
  decide +kernel

private theorem cert14_4 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([1, 3, 5, 5] : List ℕ)[j-1]! ≠ ([1, 3, 5, 5] : List ℕ)[j]!) :
    shape [1, 3, 5, 5] j = true := by
  interval_cases j
  · exact case14_4_0
  · exact case14_4_1
  · exact case14_4_2
  · simp at hh
  · exact case14_4_4

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_5_0 : shape [3, 3, 3, 5] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_5_3 : shape [3, 3, 3, 5] 3 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case14_5_4 : shape [3, 3, 3, 5] 4 = true := by
  decide +kernel

private theorem cert14_5 (j : ℕ) (hj : j ≤ 4)
    (hh : j = 0 ∨ j = 4 ∨ ([3, 3, 3, 5] : List ℕ)[j-1]! ≠ ([3, 3, 3, 5] : List ℕ)[j]!) :
    shape [3, 3, 3, 5] j = true := by
  interval_cases j
  · exact case14_5_0
  · simp at hh
  · simp at hh
  · exact case14_5_3
  · exact case14_5_4

private theorem partition14 : partitions 14 1 4 = [[1, 1, 1, 11], [1, 1, 3, 9], [1, 1, 5, 7], [1, 3, 3, 7], [1, 3, 5, 5], [3, 3, 3, 5]] := by decide +kernel

private theorem covers14 (s : List ℕ) (hs : s ∈ partitions 14 1 4)
    (j : ℕ) (hj : j ≤ s.length) (hh : j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) :
    shape s j = true := by
  rw [partition14] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert14_0 j hj hh
  · exact cert14_1 j hj hh
  · exact cert14_2 j hj hh
  · exact cert14_3 j hj hh
  · exact cert14_4 j hj hh
  · exact cert14_5 j hj hh

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_0_0 : shape [1, 1, 13] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_0_2 : shape [1, 1, 13] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_0_3 : shape [1, 1, 13] 3 = true := by
  decide +kernel

private theorem cert15_0 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([1, 1, 13] : List ℕ)[j-1]! ≠ ([1, 1, 13] : List ℕ)[j]!) :
    shape [1, 1, 13] j = true := by
  interval_cases j
  · exact case15_0_0
  · simp at hh
  · exact case15_0_2
  · exact case15_0_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_1_0 : shape [1, 3, 11] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_1_1 : shape [1, 3, 11] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_1_2 : shape [1, 3, 11] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_1_3 : shape [1, 3, 11] 3 = true := by
  decide +kernel

private theorem cert15_1 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([1, 3, 11] : List ℕ)[j-1]! ≠ ([1, 3, 11] : List ℕ)[j]!) :
    shape [1, 3, 11] j = true := by
  interval_cases j
  · exact case15_1_0
  · exact case15_1_1
  · exact case15_1_2
  · exact case15_1_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_2_0 : shape [1, 5, 9] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_2_1 : shape [1, 5, 9] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_2_2 : shape [1, 5, 9] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_2_3 : shape [1, 5, 9] 3 = true := by
  decide +kernel

private theorem cert15_2 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([1, 5, 9] : List ℕ)[j-1]! ≠ ([1, 5, 9] : List ℕ)[j]!) :
    shape [1, 5, 9] j = true := by
  interval_cases j
  · exact case15_2_0
  · exact case15_2_1
  · exact case15_2_2
  · exact case15_2_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_3_0 : shape [1, 7, 7] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_3_1 : shape [1, 7, 7] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_3_3 : shape [1, 7, 7] 3 = true := by
  decide +kernel

private theorem cert15_3 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([1, 7, 7] : List ℕ)[j-1]! ≠ ([1, 7, 7] : List ℕ)[j]!) :
    shape [1, 7, 7] j = true := by
  interval_cases j
  · exact case15_3_0
  · exact case15_3_1
  · simp at hh
  · exact case15_3_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_4_0 : shape [3, 3, 9] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_4_2 : shape [3, 3, 9] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_4_3 : shape [3, 3, 9] 3 = true := by
  decide +kernel

private theorem cert15_4 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([3, 3, 9] : List ℕ)[j-1]! ≠ ([3, 3, 9] : List ℕ)[j]!) :
    shape [3, 3, 9] j = true := by
  interval_cases j
  · exact case15_4_0
  · simp at hh
  · exact case15_4_2
  · exact case15_4_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_5_0 : shape [3, 5, 7] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_5_1 : shape [3, 5, 7] 1 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_5_2 : shape [3, 5, 7] 2 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_5_3 : shape [3, 5, 7] 3 = true := by
  decide +kernel

private theorem cert15_5 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([3, 5, 7] : List ℕ)[j-1]! ≠ ([3, 5, 7] : List ℕ)[j]!) :
    shape [3, 5, 7] j = true := by
  interval_cases j
  · exact case15_5_0
  · exact case15_5_1
  · exact case15_5_2
  · exact case15_5_3

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_6_0 : shape [5, 5, 5] 0 = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem case15_6_3 : shape [5, 5, 5] 3 = true := by
  decide +kernel

private theorem cert15_6 (j : ℕ) (hj : j ≤ 3)
    (hh : j = 0 ∨ j = 3 ∨ ([5, 5, 5] : List ℕ)[j-1]! ≠ ([5, 5, 5] : List ℕ)[j]!) :
    shape [5, 5, 5] j = true := by
  interval_cases j
  · exact case15_6_0
  · simp at hh
  · simp at hh
  · exact case15_6_3

private theorem partition15 : partitions 15 1 3 = [[1, 1, 13], [1, 3, 11], [1, 5, 9], [1, 7, 7], [3, 3, 9], [3, 5, 7], [5, 5, 5]] := by decide +kernel

private theorem covers15 (s : List ℕ) (hs : s ∈ partitions 15 1 3)
    (j : ℕ) (hj : j ≤ s.length) (hh : j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) :
    shape s j = true := by
  rw [partition15] at hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact cert15_0 j hj hh
  · exact cert15_1 j hj hh
  · exact cert15_2 j hj hh
  · exact cert15_3 j hj hh
  · exact cert15_4 j hj hh
  · exact cert15_5 j hj hh
  · exact cert15_6 j hj hh

private lemma mem_candidates (candidate_cert : candidates = generatedCandidates) {a : Block} (h₃ : 3 ≤ a.card) (h₅ : a.card ≤ 5)
    (hc : compatible true 31 (encode a) = true) :
    (encode a, weight a) ∈ candidates := by
  rw [candidate_cert]
  unfold generatedCandidates
  apply List.mem_filterMap.mpr
  refine ⟨encode a, List.mem_range.mpr (encode_lt a), ?_⟩
  simp only [size, decode_encode, h₃, h₅, decide_true, Bool.and_self, hc, if_true]
  congr 1
  interval_cases h : a.card <;> simp [weight, h] <;> decide

private lemma weight_ge_two {a : Block} (h : 3 ≤ a.card) : 2 ≤ weight a := by
  have h' := Nat.choose_le_choose 2 h
  change 3 ≤ a.card.choose 2 at h'
  unfold weight
  omega

private abbrev Row := ℕ × (ℕ × ℕ)
private def stamp (r : Row) : ℕ × ℕ := (r.1,r.2.1)
private def total (rs : List Row) : ℕ := (rs.map fun r => r.2.2).sum

private inductive OrderedRows : ℕ → List Row → Prop
  | nil (ties : ℕ) : OrderedRows ties []
  | cons {ties : ℕ} {r : Row} {rs : List Row} (ok : canonical ties r.2.1 = true)
    (next : OrderedRows (newTies ties r.2.1) rs) : OrderedRows ties (r :: rs)

private lemma total_lower {rs : List Row} (h : ∀ r ∈ rs, 2 ≤ r.2.2) :
    2 * rs.length ≤ total rs := by
  induction rs with
  | nil => simp [total]
  | cons r rs ih =>
    have hr := h r (by simp)
    have ht := ih (fun r hr => h r (by simp [hr]))
    simp only [total, List.map_cons, List.sum_cons, List.length_cons]
    change 2 * rs.length ≤ (rs.map fun r => r.2.2).sum at ht
    omega

private lemma pool_count {rs : List Row} {ps : Pool} (hn : (rs.map stamp).Nodup)
    (k : ℕ) (hp : ∀ r ∈ rs, r.1 = k → r.2 ∈ ps) :
    (rs.map Prod.fst).count k ≤ ps.length := by
  let sub := rs.filter (fun r => r.1 == k)
  have hh : ∀ r ∈ sub, r.1 = k := by
    intro r hr
    exact beq_iff_eq.mp (List.mem_filter.mp hr).2
  have hn' : (sub.map Prod.snd).Nodup := by
    have hsub : sub.Sublist rs := List.filter_sublist
    have hs := List.Nodup.sublist (hsub.map stamp) hn
    have hu : sub.Nodup := hs.of_map
    rw [List.nodup_map_iff_inj_on hu] at hs ⊢
    exact fun a ha b hb h => hs a ha b hb (by simp [stamp, hh a ha, hh b hb, h])
  have hc : (sub.map Prod.snd).toFinset ⊆ ps.toFinset := by
    intro p hp'
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hp')
    apply List.mem_toFinset.mpr
    exact hp r (List.mem_filter.mp hr).1 (hh r hr)
  have hle := (Finset.card_le_card hc).trans (List.toFinset_card_le _)
  rw [List.toFinset_card_of_nodup hn', List.length_map] at hle
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  exact hle
private lemma lookup_filterMap {global : Pool} (tab : List (ℕ × Pool))
    (keep : Pool → Pool) (p : ℕ → Bool) {k : ℕ} (hk : p k = true) :
    pool (keep global) (tab.filterMap fun (j,ys) => if p j then some (j, keep ys) else none) k =
      keep (pool global tab k) := by
  induction tab with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨j, ys⟩ := head
    by_cases h : j = k
    · subst j
      simp [List.filterMap_cons, pool, hk]
    · cases hp : p j <;> simp [List.filterMap_cons, pool, Ne.symm h, hp, ih]

private lemma search_sound {g cap ties : ℕ} {rs : List Row} {global : Pool}
    {tab : List (ℕ × Pool)} {placed : List (ℕ × ℕ)}
    (hsearch : search g (rs.map Prod.fst) global tab placed ties cap = true)
    (hn : (rs.map stamp).Nodup) (hw : ∀ r ∈ rs, 2 ≤ r.2.2)
    (hb : total rs ≤ cap) (ho : OrderedRows ties rs)
    (hp : ∀ r ∈ rs, r.2 ∈ pool global tab r.1)
    (hc : rs.Pairwise fun r s => compatible (r.1 == s.1) r.2.1 s.2.1 = true) :
    goodEnd g (cap - total rs) ((rs.map stamp).reverse ++ placed) = true := by
  induction rs generalizing ties cap global tab placed with
  | nil => simpa [total, search] using hsearch
  | cons r rest ih =>
    obtain ⟨j,x,w⟩ := r
    set r : Row := (j,x,w) with hr
    change search g (r.1 :: rest.map Prod.fst) global tab placed ties cap = true at hsearch
    change OrderedRows ties (r :: rest) at ho
    cases ho with
    | cons hok hrest =>
      have hp' := hp r List.mem_cons_self
      have htail : ∀ x ∈ rest, 2 ≤ x.2.2 := fun x hx => hw x (List.mem_cons_of_mem _ hx)
      have hc1 := (List.pairwise_cons.mp hc).1
      have hc2 := (List.pairwise_cons.mp hc).2
      have hnod := (List.nodup_cons.mp hn).2
      have hsum : total (r :: rest) = r.2.2 + total rest := rfl
      have hbound : r.2.2 + 2 * rest.length ≤ cap := by
        have hh := total_lower htail
        omega
      let keep (same : Bool) (ys : Pool) := ys.filter fun ⟨y,v⟩ =>
        v + r.2.2 + 2 * (rest.length - 1) ≤ cap && compatible same r.2.1 y
      let labs := rest.map Prod.fst
      let newGlobal := keep false global
      let others := tab.filterMap fun (k,ys) => if k = r.1 || !(labs.contains k) then
        none else some (k, keep false ys)
      let newTab := if labs.contains r.1 then (r.1, keep true (pool global tab r.1)) :: others else others
      have hget (x : Row) (hx : x ∈ rest) : x.2 ∈ pool newGlobal newTab x.1 := by
        have hl : labs.contains x.1 = true := by
          rw [List.contains_iff_mem]
          exact List.mem_map.mpr ⟨x,hx,rfl⟩
        have heq : pool newGlobal newTab x.1 = keep (r.1 == x.1) (pool global tab x.1) := by
          by_cases h : r.1 = x.1
          · rw [← h] at hl ⊢
            dsimp only [newTab]
            rw [if_pos hl]
            simp [pool]
          · have hp0 : ((fun k : ℕ => k != r.1 && labs.contains k) x.1) = true := by exact Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (Ne.symm h), hl⟩
            have he := lookup_filterMap (global := global) tab (keep false)
              (fun k => k != r.1 && labs.contains k) hp0
            have hothers : others = tab.filterMap (fun (k,ys) =>
                if k != r.1 && labs.contains k then some (k, keep false ys) else none) := by
              unfold others
              congr 1
              funext e
              obtain ⟨k,ys⟩ := e
              by_cases kk : k = r.1 <;> cases hb : labs.contains k <;> simp [kk,hb]
            rw [← hothers] at he
            have he' : pool newGlobal others x.1 = keep false (pool global tab x.1) := he
            have hx : (r.1 == x.1) = false := beq_eq_false_iff_ne.mpr h
            rw [hx]
            dsimp only [newTab]
            split
            · rw [pool, if_neg (Ne.symm h)]
              exact he'
            · exact he' 
        rw [heq]
        apply List.mem_filter.mpr
        refine ⟨hp x (List.mem_cons_of_mem _ hx), ?_⟩
        have hlow : 2 * (rest.length - 1) ≤ total (rest.erase x) :=
          by simpa [List.length_erase_of_mem hx] using
            (total_lower (rs := rest.erase x) (fun y hy => htail y (List.mem_of_mem_erase hy)))
        have hsplit : total rest = x.2.2 + total (rest.erase x) := by
          have hperm : (x :: rest.erase x).Perm rest := (List.perm_cons_erase hx).symm
          unfold total
          rw [← (hperm.map (fun r : Row => r.2.2)).sum_eq]
          rfl
        simp [hc1 x hx, show x.2.2 + r.2.2 + 2 * (rest.length - 1) ≤ cap by omega]
      have havail : labs.all (fun k => decide (labs.count k ≤ (pool newGlobal newTab k).length)) = true := by
        apply List.all_eq_true.mpr
        intro k _
        exact decide_eq_true (pool_count hnod k (fun x hx hxk => hxk ▸ hget x hx))
      have hbranch := List.all_eq_true.mp (show (pool global tab r.1).all _ = true from hsearch) r.2 hp'
      have hsub : search g labs newGlobal newTab ((r.1,r.2.1) :: placed)
          (newTies ties r.2.1) (cap - r.2.2) = true := by
        have htest : (decide (r.2.2 + 2 * labs.length ≤ cap) && canonical ties r.2.1) = true := by
          simp only [labs, List.length_map, hbound, hok, decide_true, Bool.and_self]
        simp only [Prod.eta, List.length_map] at hbranch
        change (if (decide (r.2.2 + 2 * rest.length ≤ cap) && canonical ties r.2.1) then
          if labs.all (fun k => decide (labs.count k ≤ (pool newGlobal newTab k).length)) then
            search g labs newGlobal newTab ((r.1,r.2.1) :: placed) (newTies ties r.2.1) (cap - r.2.2)
          else true else true) = true at hbranch
        have htest' : (decide (r.2.2 + 2 * rest.length ≤ cap) && canonical ties r.2.1) = true := by simp [hbound,hok]
        rwa [if_pos htest', if_pos havail] at hbranch
      have hz := ih hsub hnod htail (by omega) hrest hget hc2
      simpa [hsum, Nat.sub_sub, List.reverse_cons, List.append_assoc, stamp] using hz

private def rowOf (p : ℕ × Block) : Row := (p.1, encode p.2, weight p.2)
private def col (rs : List (ℕ × Block)) (i : Fin 12) : List Bool :=
  rs.map fun p => decide (i ∈ p.2)

private lemma cons_head_le {a b : Bool} {xs ys : List Bool} (h : a :: xs ≤ b :: ys) :
    a ≤ b := by
  rcases le_iff_lt_or_eq.mp h with hl | he
  · exact List.head_le_of_lt hl
  · simpa [List.cons.inj he |>.1]

private lemma cons_tail_le {a : Bool} {xs ys : List Bool} (h : a :: xs ≤ a :: ys) :
    xs ≤ ys := by
  rcases le_iff_lt_or_eq.mp h with hl | he
  · exact le_of_lt (show xs < ys from List.lex_cons_iff.mp hl)
  · exact le_of_eq (List.cons.inj he).2

private lemma ordered_of_cols (rs : List (ℕ × Block)) (ties : ℕ)
    (ht : ∀ (i : ℕ) (hi : i < 11), ties.testBit i = true →
      col rs ⟨i+1,by omega⟩ ≤ col rs ⟨i,by omega⟩) :
    OrderedRows ties (rs.map rowOf) := by
  induction rs generalizing ties with
  | nil => exact .nil _
  | cons r rest ih =>
    constructor
    · change canonical ties (encode r.2) = true
      unfold canonical
      apply beq_iff_eq.mpr
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight, Nat.testBit_zero]
      by_cases hi : i < 11
      · let a : Fin 12 := ⟨i,by omega⟩
        let b : Fin 12 := ⟨i+1,by omega⟩
        by_cases hT : ties.testBit i = true
        · have h := cons_head_le (ht i hi hT)
          change decide (b ∈ r.2) ≤ decide (a ∈ r.2) at h
          rw [show 1+i = b.val by simp [b, Nat.add_comm], show i = a.val by rfl, bit_encode, bit_encode, hT]
          have h31 : (4095 : ℕ).testBit a.val = true := by
            change (2^12-1 : ℕ).testBit a.val = true
            exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true a.isLt)
          rw [h31]
          cases ha : decide (a ∈ r.2) <;> cases hb : decide (b ∈ r.2) <;> simp_all <;> exact (by decide : ¬ true ≤ false) h
        · simp [Bool.eq_false_iff.mpr hT]
      · have hh : (encode r.2).testBit (i+1) = false := by
          exact Nat.testBit_lt_two_pow ((encode_lt r.2).trans_le
            (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ i+1)))
        simp [Nat.add_comm 1 i, hh]
    · apply ih
      intro i hi h
      let a : Fin 12 := ⟨i,by omega⟩
      let b : Fin 12 := ⟨i+1,by omega⟩
      change (newTies ties (encode r.2)).testBit i = true at h
      simp only [newTies, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_shiftRight,
        Bool.and_eq_true] at h
      have hc := ht i hi h.1
      have h31 : (4095 : ℕ).testBit i = true := by
        change (2^12-1 : ℕ).testBit i = true
        exact (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true (by omega : i < 12))
      have he := h.2
      rw [h31, show 1+i = b.val by simp [b, Nat.add_comm], show i = a.val by rfl, bit_encode, bit_encode] at he
      have he' : decide (b ∈ r.2) = decide (a ∈ r.2) := by
        cases ha : decide (a ∈ r.2) <;> cases hb : decide (b ∈ r.2) <;> simp_all
      change decide (b ∈ r.2) :: col rest b ≤ decide (a ∈ r.2) :: col rest a at hc
      rw [he'] at hc
      exact cons_tail_le hc

private lemma encode_decode_small {x : ℕ} (hx : x < 4096) : encode (decode x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 12
  · simpa [bit_of_decode] using bit_encode (decode x) (⟨i,hi⟩ : Fin 12)
  · have hb (m : ℕ) (hm : m < 4096) : m.testBit i = false :=
      Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (by omega : 12 ≤ i)))
    rw [hb _ (encode_lt _), hb _ hx]

private lemma standard_pentad {a : Block} (ha : a.card = 5)
    (hs : Antitone fun i : Fin 12 => decide (i ∈ a)) : encode a = 31 := by
  have ht : (4 : Fin 12) ∈ a := by
    by_contra h
    have hsub : a ⊆ decode 15 := by
      intro i hi
      have hb : i < 4 := by
        by_contra! hn
        have hh := hs hn
        exact (by decide : ¬ true ≤ false) (by simpa [h,hi] using hh)
      have hb' : i.val < 4 := hb
      simp [decode, Nat.testBit_two_pow_sub_one (n := 4), hb']
    have h := Finset.card_le_card hsub
    change a.card ≤ 4 at h
    omega
  have he : decode 31 = a := by
    apply Finset.eq_of_subset_of_card_le _ (by rw [ha]; decide)
    intro i hi
    have hi' : i.val < 5 := by
      have hb := (mem_filter.mp hi).2
      change (2^5-1 : ℕ).testBit i.val = true at hb
      simpa only [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] using hb
    have ho : i ≤ (4 : Fin 12) := by exact Nat.le_of_lt_succ hi'
    have hu := hs ho
    by_contra hnot
    exact (by decide : ¬ true ≤ false) (by simpa [ht,hnot] using hu)
  rw [← he, encode_decode_small (by decide : 31 < 4096)]

private lemma normalize (j : ℕ) (a : Block) (ha : a.card = 5) (rs : List (ℕ × Block)) :
    ∃ (e : Equiv.Perm (Fin 12)), encode (a.map e.toEmbedding) = 31 ∧
      OrderedRows 2031 ((rs.map fun (k,b) => (k, b.map e.toEmbedding)).map rowOf) := by
  classical
  let f (i : Fin 12) : (List Bool)ᵒᵈ := col ((j,a) :: rs) i
  let e := Tuple.sort f
  let rs' := ((j,a) :: rs).map fun (k,b) => (k,b.map e.symm.toEmbedding)
  have hf (i : Fin 12) : col rs' i = col ((j,a) :: rs) (e i) := by
    unfold col rs'
    rw [List.map_map]
    apply List.map_congr_left
    rintro ⟨k,b⟩ _
    simp
  have hd : Antitone (col rs') := by
    intro a b hab
    rw [hf, hf]
    exact Tuple.monotone_sort f hab
  have hl : Antitone (fun i : Fin 12 => decide (i ∈ a.map e.symm.toEmbedding)) :=
    fun _ _ hab => cons_head_le (hd hab)
  have h31 := standard_pentad (by simpa using ha : (a.map e.symm.toEmbedding).card = 5) hl
  have hord := ordered_of_cols rs' 2047 (fun i hi _ => hd (show
    (⟨i,by omega⟩ : Fin 12) ≤ ⟨i+1,by omega⟩ by exact Nat.le_succ _))
  change OrderedRows 2047
    (rowOf (j,a.map e.symm.toEmbedding) :: ((rs.map fun (k,b) =>
      (k,b.map e.symm.toEmbedding)).map rowOf)) at hord
  cases hord with
  | cons _ hnext =>
    refine ⟨e.symm,h31,?_⟩
    change OrderedRows (newTies 2047 (encode (a.map e.symm.toEmbedding))) _ at hnext
    simpa only [h31, show newTies 2047 31 = 2031 from rfl] using hnext

private lemma partitions_complete {s : List ℕ} {lo : ℕ} (hs : s.Pairwise (· ≤ ·))
    (hlo : ∀ a ∈ s, lo ≤ a) (hodd : ∀ a ∈ s, Odd a) :
    s ∈ partitions s.sum lo s.length := by
  induction s generalizing lo with
  | nil => simp [partitions]
  | cons a s ih =>
    have ha := hlo a List.mem_cons_self
    have ha' : a % 2 = 1 := by obtain ⟨k,hk⟩ := hodd a List.mem_cons_self; omega
    have h := List.pairwise_cons.mp hs
    simp only [List.sum_cons, List.length_cons, partitions, List.mem_flatMap]
    refine ⟨a,List.mem_range.mpr (by omega),?_⟩
    simp only [ha, ha', decide_true, beq_self_eq_true, Bool.and_self, if_true]
    apply List.mem_map.mpr
    exact ⟨s,by simpa using ih h.2 h.1 (fun a ha => hodd a (List.mem_cons_of_mem _ ha)),rfl⟩

private lemma agenda_mem {s : List ℕ} {g : ℕ} (hs : ∀ a ∈ s, a ≤ 15) {j i : ℕ} :
    (j,i) ∈ agenda s g ↔ j < s.length ∧ i < s[j]! ∧ (j = g → 0 < i) := by
  simp only [agenda, List.mem_flatMap, List.mem_filter, List.mem_map, List.mem_range,
    decide_eq_true_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨k,hk,⟨l,hl,rfl,rfl⟩,hi⟩
    exact ⟨hl,hi,fun h => by simp [h]⟩
  · rintro ⟨hj,hi,hg⟩
    let k := i - if j = g then 1 else 0
    have hk' : k + (if j = g then 1 else 0) = i := by
      unfold k
      split <;> omega
    have hj' : s[j]! ≤ 15 := hs _ (by
      rw [getElem!_pos s j hj]
      exact List.getElem_mem hj)
    exact ⟨k,by omega,⟨j,hj,rfl,hk'⟩,hi⟩

private lemma agenda_nodup (s : List ℕ) (g : ℕ) : (agenda s g).Nodup := by
  unfold agenda
  rw [List.nodup_flatMap]
  constructor
  · intro k _
    exact (List.nodup_range.map (fun _ _ h => congrArg Prod.fst h)).filter _
  · exact List.nodup_range.pairwise_of_forall_ne (fun k _ l _ hne => by
      intro p hk hl
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hk).1
      obtain ⟨b,_,hb⟩ := List.mem_map.mp (List.mem_filter.mp hl).1
      have e : b = a := congrArg Prod.fst hb
      subst b
      exact hne ((Nat.add_right_cancel (congrArg Prod.snd hb)).symm))


private def fiber {α : Type*} [Fintype α] {β : Type*} [DecidableEq β]
    (f : α → β) (j : β) : Finset α := univ.filter fun x => f x = j

private lemma fiber_sum {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (f : α → β) : ∑ j : β, (fiber f j).card = Fintype.card α := by
  simpa [fiber] using
    (Finset.card_eq_sum_card_fiberwise (s := (univ : Finset α)) (t := (univ : Finset β))
      (f := f) (fun _ _ => mem_univ _)).symm

private lemma odd_partition (H : Space) (h15 : H.card ≤ 15)
    (hbad : 16 < H.card + (disjGraph H).oddComponents.ncard) :
    ∃ (q : ℕ) (f : ↑H → Fin q), q = 18 - H.card ∧ 9 ≤ H.card ∧
      (∀ j, Odd (fiber f j).card) ∧
      (∀ a b, f a ≠ f b → (a.1 ∩ b.1).Nonempty) := by
  classical
  let G := disjGraph H
  let Comp := G.ConnectedComponent
  let f : ↑H → Comp := G.connectedComponentMk
  let C := fun c : Comp => (fiber f c).card
  have hs : ∑ c : Comp, C c = H.card := by simpa [C] using fiber_sum f
  have hnc (c : Comp) : c.supp.ncard = C c := by
    have heq : c.supp = (fiber f c : Set ↑H) := by
      ext x
      simp [fiber, f, SimpleGraph.ConnectedComponent.mem_supp_iff]
    rw [heq, Set.ncard_coe_finset]
  let odds : Finset Comp := univ.filter fun c => Odd (C c)
  have ho : odds.card = G.oddComponents.ncard := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext c
    change c ∈ (odds : Set Comp) ↔ c ∈ G.oddComponents
    rw [mem_coe, show odds = _ from rfl, mem_filter]
    simp only [mem_univ, true_and]
    change Odd (C c) ↔ Odd c.supp.ncard
    rw [hnc]
  have hodd_sum : odds.card = ∑ c : Comp, if Odd (C c) then 1 else 0 := by
    exact Finset.card_filter _ _
  have hpar : Even (H.card + odds.card) := by
    rw [← hs, hodd_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_induction _ (fun n => Even n) (fun _ _ a b => a.add b) (⟨0,rfl⟩ : Even 0) ?_
    intro c _
    rcases Nat.even_or_odd (C c) with he | ho'
    · simpa [Nat.not_odd_iff_even.mpr he] using he
    · simpa [ho'] using ho'.add_odd odd_one
  have hob : odds.card ≤ H.card := by
    rw [hodd_sum, ← hs]
    exact sum_le_sum fun c _ => by split_ifs with h <;> first | exact h.pos | exact Nat.zero_le _
  have hbad' : 16 < H.card + odds.card := by rw [ho]; exact hbad
  obtain ⟨n,hn⟩ := hpar
  have hm : 9 ≤ H.card := by omega
  let q := 18 - H.card
  have hq : 3 ≤ q := by omega
  have hselect : q-1 ≤ odds.card := by omega
  obtain ⟨S,hS,hSc⟩ := Finset.exists_subset_card_eq hselect
  let label (a : ↑H) : Option ↑S :=
    if h : f a ∈ S then some ⟨f a,h⟩ else none
  have hsome (c : ↑S) : fiber label (some c) = fiber f c.val := by
    ext a
    have hc := c.property
    by_cases ha : f a ∈ S
    · simp [fiber, label, ha, Subtype.ext_iff]
    · simp [fiber, label, ha, (fun hh : f a = c.val => ha (hh.symm ▸ hc))]
  have hsome_odd (c : ↑S) : Odd (fiber label (some c)).card := by
    rw [hsome]
    exact (mem_filter.mp (hS c.property)).2
  have hnone_odd : Odd (fiber label none).card := by
    have hl := fiber_sum label
    rw [Fintype.sum_option] at hl
    simp only [Fintype.card_coe] at hl
    have hE : Even ((∑ c : ↑S, (fiber label (some c)).card) + S.card) := by
      have heq : S.card = ∑ _c : ↑S, 1 := by simp
      rw [heq, ← Finset.sum_add_distrib]
      exact Finset.sum_induction _ (fun n => Even n) (fun _ _ a b => a.add b)
        (⟨0,rfl⟩ : Even 0) (fun c _ => (hsome_odd c).add_odd odd_one)
    obtain ⟨w,hw⟩ := hE
    refine ⟨(fiber label none).card / 2, ?_⟩
    omega
  let e : Option ↑S ≃ Fin q := Fintype.equivFinOfCardEq (by
    simp only [Fintype.card_option, Fintype.card_coe, hSc]
    omega)
  refine ⟨q, e ∘ label, rfl, hm, ?_, ?_⟩
  · intro j
    have heq : fiber (e ∘ label) j = fiber label (e.symm j) := by
      ext a
      simp only [fiber, mem_filter, mem_univ, true_and, Function.comp_apply]
      rw [← e.apply_eq_iff_eq, e.apply_symm_apply]
    rw [heq]
    rcases h : e.symm j with _ | c
    · exact hnone_odd
    · exact hsome_odd c
  · intro a b hab
    have hf : f a ≠ f b := by
      intro hv
      apply hab
      have hla : label a = label b := by
        unfold label
        simp only [hv]
      exact congrArg e hla
    by_contra! hinter
    rw [← Finset.disjoint_iff_inter_eq_empty] at hinter
    have hadj : G.Adj a b := (disjGraph_adj a b).mpr ⟨fun eq => hf (congrArg f eq), hinter⟩
    exact hf (SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩)

private lemma sorted_partition (H : Space) (P : Block) {q : ℕ} (f : ↑H → Fin q)
    (hodd : ∀ i, Odd (fiber f i).card)
    (hcross : ∀ a b, f a ≠ f b → (a.1 ∩ b.1).Nonempty) :
    ∃ (g : ↑H → Fin q) (s : List ℕ),
      s.length = q ∧ s.sum = H.card ∧ s.Pairwise (· ≤ ·) ∧
      (∀ n ∈ s, Odd n) ∧ (∀ i : Fin q, s[i.val]! = (fiber g i).card) ∧
      (∀ a b, g a ≠ g b → (a.1 ∩ b.1).Nonempty) ∧
      (∀ hP : P ∈ H, let j := (g ⟨P,hP⟩).val; j = 0 ∨ s[j-1]! ≠ s[j]!) := by
  classical
  let n (i : Fin q) := (fiber f i).card
  let special (i : Fin q) : Prop := ∃ hP : P ∈ H, f ⟨P,hP⟩ = i
  let penalty (i : Fin q) : ℕ := if special i then 0 else 1
  let key (i : Fin q) : ℕ := 2 * n i + penalty i
  let e := Tuple.sort key
  let g := e.symm ∘ f
  let s := List.ofFn (n ∘ e)
  have hpen (i : Fin q) : penalty i ≤ 1 := by unfold penalty; split <;> omega
  have hf (i : Fin q) : fiber g i = fiber f (e i) := by
    ext a
    simp [fiber, g, ← e.symm_apply_eq]
  have hsE (i : Fin q) : s[i.val]! = n (e i) := by
    rw [getElem!_pos s i.val (by simpa [s] using i.isLt), List.getElem_ofFn]
    rfl
  refine ⟨g,s,List.length_ofFn,?_,?_,?_,?_,?_,?_⟩
  · rw [List.sum_ofFn]
    calc
      ∑ i, n (e i) = ∑ i, n i := Fintype.sum_equiv e (n ∘ e) n (fun _ => rfl)
      _ = H.card := by simpa [n] using fiber_sum f
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj hij
    let a : Fin q := ⟨i,by simpa [s] using hi⟩
    let b : Fin q := ⟨j,by simpa [s] using hj⟩
    have h := Tuple.monotone_sort key (show a ≤ b from hij.le)
    change 2*n (e a) + penalty (e a) ≤ 2*n (e b) + penalty (e b) at h
    have h₁ := hpen (e a)
    have h₂ := hpen (e b)
    simp only [s,List.getElem_ofFn]
    change n (e a) ≤ n (e b)
    omega
  · intro a ha
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
    exact hodd (e i)
  · intro i
    rw [hf,hsE]
  · intro a b hab
    exact hcross a b fun eq => hab (congrArg e.symm eq)
  · intro hP
    let b := g ⟨P,hP⟩
    change b.val = 0 ∨ s[b.val-1]! ≠ s[b.val]!
    by_cases h0 : b.val = 0
    · exact Or.inl h0
    · right
      intro he
      let a : Fin q := ⟨b.val-1,by have := b.isLt; omega⟩
      change s[a.val]! = s[b.val]! at he
      rw [hsE,hsE] at he
      have h := Tuple.monotone_sort key (show a ≤ b from Nat.sub_le _ _)
      change 2*n (e a) + penalty (e a) ≤ 2*n (e b) + penalty (e b) at h
      have hb : e b = f ⟨P,hP⟩ := e.apply_symm_apply _
      have hp : penalty (e b) = 0 := if_pos ⟨hP,hb.symm⟩
      rw [he,hp] at h
      have hpa : special (e a) := by
        by_contra hp0
        rw [show penalty (e a) = 1 from if_neg hp0] at h
        omega
      obtain ⟨hm,ha⟩ := hpa
      have hab : a = b := e.injective (ha.symm.trans hb.symm)
      have hens := congrArg Fin.val hab
      change b.val - 1 = b.val at hens
      omega

private lemma eight_coloring (K : Space) (hK : K.card ≤ 15)
    (hno : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 16) :
    Coloring K 8 := by
  let d := 16 - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm
          ⟩
      loopless := ⟨fun u h => by
        rcases u with A | i <;> dsimp only [gauxAdj] at h
        · exact (disjGraph K).loopless.irrefl A h
        · exact h rfl⟩ }
  have hno_tutte : ∀ U : Set W, ¬ Gaux.IsTutteViolator U := by
    intro U
    rw [SimpleGraph.IsTutteViolator, not_lt]
    set GU := ((⊤ : Gaux.Subgraph).deleteVerts U).coe
    by_cases hex_apex : ∃ j : Fin d, Sum.inr j ∉ U
    · obtain ⟨j0, hj0⟩ := hex_apex
      let w0 : ((⊤ : Gaux.Subgraph).deleteVerts U).verts :=
        ⟨Sum.inr j0, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          exact ⟨trivial, hj0⟩⟩
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts,
          w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq
          apply hne; apply Subtype.ext; rw [hw, heq]
      have hsub_comp : GU.oddComponents ⊆ {GU.connectedComponentMk w0} := by
        intro C _
        rw [Set.mem_singleton_iff]
        obtain ⟨w, hwC⟩ := C.nonempty_supp
        have hC_eq : C = GU.connectedComponentMk w :=
          ((SimpleGraph.ConnectedComponent.mem_supp_iff C w).mp hwC).symm
        rw [hC_eq]
        by_cases hww0 : w = w0
        · rw [hww0]
        · exact SimpleGraph.ConnectedComponent.sound
            ⟨SimpleGraph.Walk.cons (hadj_all w hww0) SimpleGraph.Walk.nil⟩
      have hle1 : GU.oddComponents.ncard ≤ 1 :=
        (Set.ncard_le_ncard hsub_comp (Set.toFinite _)).trans_eq (Set.ncard_singleton _)
      by_cases hU0 : U.ncard = 0
      · have hUempty : U = ∅ := (Set.ncard_eq_zero (Set.toFinite U)).mp hU0
        have heven_verts : Even (Nat.card ((⊤ : Gaux.Subgraph).deleteVerts U).verts) := by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top, hUempty,
            Set.sdiff_empty, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
            Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
          refine ⟨8, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · have hpos : 1 ≤ U.ncard := Nat.pos_of_ne_zero hU0
        exact hle1.trans hpos
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and]
          rcases w with x | j
          · constructor
            · intro hx; exact Or.inl ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩
            · rintro (⟨y, hy, heq⟩ | ⟨j, heq⟩)
              · cases heq; exact (Finset.mem_filter.mp hy).2
              · cases heq
          · constructor
            · intro _; exact Or.inr ⟨j, rfl⟩
            · rintro (⟨y, _, heq⟩ | ⟨j', _⟩)
              · cases heq
              · exact hex_apex j
        have hdisj : Disjoint (S.image Sum.inl : Finset W) (Finset.univ.image Sum.inr : Finset W) := by
          rw [Finset.disjoint_left]; intro w h1 h2
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp h1
          obtain ⟨j, _, heq⟩ := Finset.mem_image.mp h2
          cases heq
        rw [hU_eq, Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ Sum.inl_injective,
          Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ, Fintype.card_fin]
      have hH_card : H.card + S.card = K.card := by
        have hsub : S.image Subtype.val ⊆ K := fun b hb => by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hb; exact x.2
        rw [Finset.card_sdiff_of_subset hsub, Finset.card_image_of_injective _ Subtype.val_injective]
        have : S.card ≤ K.card := by
          have := Finset.card_le_univ S; rwa [Fintype.card_coe] at this
        omega
      have hV_notU : ∀ x : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, x.1 ∉ U := fun x => x.2.2
      let eFun : ((⊤ : Gaux.Subgraph).deleteVerts U).verts → ↑H := fun x =>
        match hw : x.1 with
        | Sum.inl A => ⟨A.1, Finset.mem_sdiff.mpr ⟨A.2, fun himg => by
            obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp himg
            have hy' : y = A := Subtype.ext hyx
            exact hV_notU x (hw ▸ hy' ▸ (Finset.mem_filter.mp hy).2)⟩⟩
        | Sum.inr j => False.elim (hV_notU x (hw ▸ hex_apex j))
      let eInv : ↑H → ((⊤ : Gaux.Subgraph).deleteVerts U).verts := fun ⟨b, hb⟩ =>
        ⟨Sum.inl ⟨b, (Finset.mem_sdiff.mp hb).1⟩, by
          rw [SimpleGraph.Subgraph.deleteVerts_verts, SimpleGraph.Subgraph.verts_top]
          refine ⟨trivial, fun hU => (Finset.mem_sdiff.mp hb).2 ?_⟩
          exact Finset.mem_image.mpr ⟨⟨b, (Finset.mem_sdiff.mp hb).1⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩, rfl⟩⟩
      have heFun_inl : ∀ (A : ↑K) (hx : Sum.inl A ∈ ((⊤ : Gaux.Subgraph).deleteVerts U).verts),
          (eFun ⟨Sum.inl A, hx⟩).1 = A.1 := fun _ _ => rfl
      let iso : GU ≃g disjGraph H :=
        { toFun := eFun
          invFun := eInv
          left_inv := fun x => by
            rcases x with ⟨w, hw⟩
            rcases w with A | j
            · rfl
            · exact False.elim (hV_notU ⟨Sum.inr j, hw⟩ (hex_apex j))
          right_inv := fun ⟨b, hb⟩ => rfl
          map_rel_iff' := by
            intro x y
            rcases x with ⟨A1 | j1, hx⟩
            · rcases y with ⟨A2 | j2, hy⟩
              · change (disjGraph H).Adj (eFun ⟨Sum.inl A1, hx⟩) (eFun ⟨Sum.inl A2, hy⟩) ↔
                    GU.Adj ⟨Sum.inl A1, hx⟩ ⟨Sum.inl A2, hy⟩
                rw [disjGraph_adj]
                constructor
                · rintro ⟨hne, hdisj⟩
                  refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
                    ⟨by simp, hV_notU ⟨Sum.inl A1, hx⟩, by simp, hV_notU ⟨Sum.inl A2, hy⟩, ?_⟩)
                  change Gaux.Adj (Sum.inl A1) (Sum.inl A2)
                  dsimp only [Gaux, gauxAdj]
                  rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj
                  rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]
                    exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent :=
          iso.connectedComponentEquiv
        have hf_card : ∀ C : GU.ConnectedComponent, Fintype.card C.supp = Fintype.card (f C).supp := by
          intro C
          refine Fintype.card_congr
            { toFun := fun ⟨x, hx⟩ => ⟨iso x, by
                change (disjGraph H).connectedComponentMk (iso x) = f C
                have hx' : GU.connectedComponentMk x = C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx
                rw [← hx']; rfl⟩
              invFun := fun ⟨y, hy⟩ => ⟨iso.symm y, by
                have hy' : (disjGraph H).connectedComponentMk y = f C :=
                  (SimpleGraph.ConnectedComponent.mem_supp_iff (f C) y).mp hy
                change GU.connectedComponentMk (iso.symm y) = C
                apply f.injective
                have : f (GU.connectedComponentMk (iso.symm y)) =
                    (disjGraph H).connectedComponentMk (iso (iso.symm y)) := rfl
                rw [this, iso.apply_symm_apply, hy']⟩
              left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.symm_apply_apply x)
              right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.apply_symm_apply y) }
        have h1 : GU.oddComponents.ncard = ∑ C : GU.ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : GU.oddComponents =
              ((Finset.univ.filter (fun C : GU.ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset GU.ConnectedComponent) : Set GU.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        have h2 : (disjGraph H).oddComponents.ncard =
            ∑ C : (disjGraph H).ConnectedComponent, if Odd (Fintype.card C.supp) then 1 else 0 := by
          have hset : (disjGraph H).oddComponents =
              ((Finset.univ.filter (fun C : (disjGraph H).ConnectedComponent => Odd (Fintype.card C.supp)) :
                Finset (disjGraph H).ConnectedComponent) : Set (disjGraph H).ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, Finset.mem_coe,
              Finset.mem_filter, Finset.mem_univ, true_and]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset, Finset.card_filter]
        rw [h1, h2]
        exact Fintype.sum_equiv f _ _ fun C => by rw [hf_card C]
      have hntv := hno H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v
    rw [h] at h'
    exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq16 : W ≃ Fin 16 := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq16 v < eq16 (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq16 (partner v) < eq16 v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2
    have := (Finset.mem_filter.mp h2).2
    omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h
      have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps8 : reps.card = 8 := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin 8 := Finset.equivFinOfCardEq hreps8
  let rep (v : W) : W := if eq16 v < eq16 (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq16 v ≠ eq16 (partner v) := fun h => hpart_ne v (eq16.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin 8 := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_⟩
  · intro A B hAB hinter heq
    have hrep : rep (Sum.inl A) = rep (Sum.inl B) := by
      have := congrArg eReps.symm heq
      simp only [c3, Equiv.symm_apply_apply, Subtype.mk.injEq] at this
      exact this
    rcases hrep_eq _ _ hrep with h | h
    · exact hAB (Sum.inl.inj h)
    · have hadj : Gaux.Adj (Sum.inl A) (Sum.inl B) := M.adj_sub (h ▸ hpart_adj (Sum.inl A))
      dsimp only [Gaux, gauxAdj] at hadj
      have hdisj : Disjoint A.1 B.1 := ((disjGraph_adj A B).mp hadj).2
      exact Finset.not_nonempty_iff_eq_empty.mpr (Finset.disjoint_iff_inter_eq_empty.mp hdisj) hinter

private theorem color_of_partition (K : Space) (hK : K.card ≤ 15)
    (hclose : ∀ (H : Space), H ⊆ K → ∀ (q : ℕ) (f : ↑H → Fin q),
      q = 18 - H.card → 9 ≤ H.card → (∀ j, Odd (fiber f j).card) →
      (∀ a b, f a ≠ f b → (a.1 ∩ b.1).Nonempty) → Coloring K 8) :
    Coloring K 8 := by
  by_cases h : Coloring K 8
  · exact h
  · apply eight_coloring K hK
    intro H hHK
    by_contra! hbad
    obtain ⟨q,f,hq,hm,ho,hcross⟩ :=
      odd_partition H ((card_le_card hHK).trans hK) hbad
    exact h (hclose H hHK q f hq hm ho hcross)

private lemma schedule {H : Space} {q : ℕ} (g : ↑H → Fin q) (s : List ℕ)
    (hslen : s.length = q) (hsc : ∀ j : Fin q, s[j.val]! = (fiber g j).card)
    (hs15 : ∀ a ∈ s, a ≤ 15) (P : Block) :
    ∃ (j : ℕ) (xs : List (ℕ × Block)), j ≤ s.length ∧ (P ∉ H → j = s.length) ∧
      xs.map Prod.fst = (agenda s j).map Prod.fst ∧
      ((P :: xs.map Prod.snd).Nodup) ∧
      (P :: xs.map Prod.snd).toFinset = insert P H ∧
      (∀ k b, (k,b) ∈ (j,P) :: xs → ∀ hb : b ∈ H, k = (g ⟨b,hb⟩).val) := by
  classical
  let j := if h : P ∈ H then (g ⟨P,h⟩).val else q
  have hjP (h : P ∈ H) : j = (g ⟨P,h⟩).val := dif_pos h
  have hj0 (h : P ∉ H) : j = q := dif_neg h
  have hj : j ≤ s.length := by
    rw [hslen]
    by_cases h : P ∈ H
    · rw [hjP h]
      exact (g ⟨P,h⟩).isLt.le
    · simp [hj0 h]
  let fb (k : ℕ) : List Block :=
    if hk : k < q then (fiber g (⟨k,hk⟩ : Fin q)).toList.map Subtype.val else []
  have hfb {k} (hk : k < q) (b : Block) :
      b ∈ fb k ↔ ∃ hb : b ∈ H, (g ⟨b,hb⟩).val = k := by
    unfold fb
    rw [dif_pos hk]
    simp only [List.mem_map, mem_toList, fiber, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2, congrArg Fin.val hx⟩
    · rintro ⟨hb,hgb⟩
      exact ⟨⟨b,hb⟩,Fin.ext hgb,rfl⟩
  have hPfb {k} (hk : k < q) : P ∈ fb k ↔ k = j := by
    rw [hfb hk]
    constructor
    · rintro ⟨h,e⟩
      exact e.symm.trans (hjP h).symm
    · intro e
      by_cases h : P ∈ H
      · exact ⟨h,(hjP h).symm.trans e.symm⟩
      · rw [hj0 h] at e
        omega
  let f (k : ℕ) : List Block := if k = j then P :: (fb k).erase P else fb k
  have hperm {k} (hk : k < q) : (f k).Perm (fb k) := by
    unfold f
    split
    · rename_i h
      exact (List.perm_cons_erase ((hPfb hk).mpr h)).symm
    · exact List.Perm.refl _
  have hfL {k} (hk : k < q) : (f k).length = s[k]! := by
    rw [(hperm hk).length_eq]
    unfold fb
    rw [dif_pos hk, List.length_map, Finset.length_toList]
    exact (hsc ⟨k,hk⟩).symm
  have hfN {k} (hk : k < q) : (f k).Nodup := by
    apply (hperm hk).nodup_iff.mpr
    unfold fb
    rw [dif_pos hk]
    exact (Finset.nodup_toList _).map Subtype.val_injective
  have hfM {k} (hk : k < q) (b : Block) : b ∈ f k ↔ ∃ hb : b ∈ H, (g ⟨b,hb⟩).val = k :=
    (hperm hk).mem_iff.trans (hfb hk b)
  have hf0 {k} (hk : k < q) (h : k = j) : (f k)[0]! = P := by simp [f,h]
  let a := agenda s j
  let xs := a.map fun (k,i) => (k,(f k)[i]!)
  have horig {k i : ℕ} (h : (k,i) ∈ a) :
      ∃ hb : (f k)[i]! ∈ H, (g ⟨(f k)[i]!,hb⟩).val = k := by
    obtain ⟨hk,hi,_⟩ := (agenda_mem hs15).mp h
    have hkq : k < q := hslen ▸ hk
    have hi' : i < (f k).length := (hfL hkq).symm ▸ hi
    apply (hfM hkq _).mp
    rw [getElem!_pos (f k) i hi']
    exact List.getElem_mem hi'
  have hnp {k i : ℕ} (h : (k,i) ∈ a) : (f k)[i]! ≠ P := by
    obtain ⟨hk,hi,hgj⟩ := (agenda_mem hs15).mp h
    have hkq : k < q := hslen ▸ hk
    have hi' : i < (f k).length := (hfL hkq).symm ▸ hi
    intro he
    obtain ⟨hb,hkb⟩ := horig h
    have hP : P ∈ H := he ▸ hb
    have hkj : k = j := by
      rw [hjP hP]
      simpa [he] using hkb.symm
    have hi0 : 0 < (f k).length := by omega
    have hfz := hf0 hkq hkj
    rw [getElem!_pos (f k) i hi'] at he
    rw [getElem!_pos (f k) 0 hi0] at hfz
    have hz := (hfN hkq).getElem_inj_iff.mp (he.trans hfz.symm)
    have := hgj hkj
    omega
  have hlabels : ∀ k b, (k,b) ∈ xs → ∃ hb : b ∈ H, (g ⟨b,hb⟩).val = k := by
    intro k b he
    obtain ⟨⟨k',i⟩,hk',h⟩ := List.mem_map.mp he
    cases h
    exact horig hk'
  refine ⟨j,xs,hj,fun h => (hj0 h).trans hslen.symm,?_,?_,?_,?_⟩
  · simp [xs, a, List.map_map, Function.comp_def]
  · apply List.nodup_cons.mpr
    constructor
    · intro h
      have hh : P ∈ a.map (fun (k,i) => (f k)[i]!) := by simpa [xs,List.map_map,Function.comp_def] using h
      obtain ⟨⟨k,i⟩,hi,he⟩ := List.mem_map.mp hh
      exact hnp hi he
    · rw [show xs.map Prod.snd = a.map (fun (k,i) => (f k)[i]!) by simp [xs,List.map_map,Function.comp_def]]
      refine List.Nodup.map_on ?_ (agenda_nodup s j)
      rintro ⟨k,i⟩ ha ⟨l,t⟩ hb h
      obtain ⟨haH,hk⟩ := horig ha
      obtain ⟨hbH,hl⟩ := horig hb
      have e : k = l := by
        have hh : (⟨(f k)[i]!,haH⟩ : ↑H) = ⟨(f l)[t]!,hbH⟩ := Subtype.ext h
        exact hk.symm.trans ((congrArg (fun x => (g x).val) hh).trans hl)
      subst l
      have hkq : k < q := hslen ▸ (agenda_mem hs15).mp ha |>.1
      have hi : i < (f k).length := by rw [hfL hkq]; exact ((agenda_mem hs15).mp ha).2.1
      have ht : t < (f k).length := by rw [hfL hkq]; exact ((agenda_mem hs15).mp hb).2.1
      change (f k)[i]! = (f k)[t]! at h
      rw [getElem!_pos (f k) i hi, getElem!_pos (f k) t ht] at h
      rw [(hfN hkq).getElem_inj_iff.mp h]
  · ext b
    simp only [List.mem_toFinset, List.mem_cons, mem_insert]
    constructor
    · rintro (rfl | h)
      · exact Or.inl rfl
      · obtain ⟨⟨k,b⟩,hk,rfl⟩ := List.mem_map.mp h
        exact Or.inr (hlabels k b hk).choose
    · rintro (rfl | hb)
      · exact Or.inl rfl
      · by_cases e : b = P
        · exact Or.inl e
        · right
          let k := (g ⟨b,hb⟩).val
          have hkq : k < q := (g ⟨b,hb⟩).isLt
          obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp ((hfM hkq b).mpr ⟨hb,rfl⟩)
          have hget : (f k)[i]! = b := by rwa [getElem!_pos (f k) i hi]
          have hii : (k,i) ∈ a := (agenda_mem hs15).mpr ⟨hslen.symm ▸ hkq,by simpa [hfL hkq] using hi,
            fun hkj => by
              by_contra! hz
              have hi0 : i = 0 := by omega
              subst i
              exact e (hget.symm.trans (hf0 hkq hkj))⟩
          have hex : (k,b) ∈ xs := List.mem_map.mpr ⟨(k,i),hii,by simp [hget]⟩
          exact List.mem_map.mpr ⟨(k,b),hex,rfl⟩
  · intro k b hb hbH
    rcases List.mem_cons.mp hb with he | he
    · cases he
      exact hjP hbH
    · exact (hlabels k b he).choose_spec.symm

private lemma list_weight {xs : List Block} (hn : xs.Nodup) :
    (xs.map weight).sum = ∑ a ∈ xs.toFinset, weight a := by
  have he : xs.toFinset.val = (xs : Multiset Block) := by
    exact Multiset.dedup_eq_self.mpr (show (xs : Multiset Block).Nodup from hn)
  change _ = (xs.toFinset.val.map weight).sum
  rw [he]
  rfl

private lemma sum_at_one {K U : Space} (hUK : U ⊆ K)
    (hw : ∀ a ∈ K, 2 ≤ weight a) (hcap : ∑ a ∈ K, weight a ≤ 38)
    (hU : 37 ≤ ∑ a ∈ U, weight a) : U = K := by
  apply Finset.Subset.antisymm hUK
  intro a ha
  by_contra hn
  have hsub : insert a U ⊆ K := insert_subset_iff.mpr ⟨ha,hUK⟩
  have hsum := Finset.sum_le_sum_of_subset (f := weight) hsub
  rw [sum_insert hn] at hsum
  have := hw a ha
  omega

set_option maxRecDepth 3000 in
private lemma verify_schedule (candidate_cert : candidates = generatedCandidates)
    {K H : Space} (hHK : H ⊆ K) {P : Block} (hPK : P ∈ K) (hP5 : P.card = 5)
    (hsz : ∀ a ∈ K, 3 ≤ a.card ∧ a.card ≤ 5) (hlin : Linear K)
    (hcap : ∑ a ∈ K, weight a ≤ 38) {q : ℕ} (f : ↑H → Fin q) (s : List ℕ)
    (hslen : s.length = q) (hsumS : s.sum = H.card) (hsc : ∀ j : Fin q, s[j.val]! = (fiber f j).card)
    (hs15 : ∀ a ∈ s, a ≤ 15)
    (hc : ∀ a b, f a ≠ f b → (a.1 ∩ b.1).Nonempty)
    (hwide : ¬ wideShape s)
    (hfirst : ∀ hP : P ∈ H, let j := (f ⟨P,hP⟩).val; j = 0 ∨ s[j-1]! ≠ s[j]!)
    (hcert : ∀ j ≤ s.length, (j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) →
      shape s j = true) : Coloring K 8 := by
  classical
  obtain ⟨j,xs,hj,hjext,hlabs,hn,hset,hgroup⟩ := schedule f s hslen hsc hs15 P
  obtain ⟨e,hpe,hord⟩ := normalize j P hP5 xs
  let ys := xs.map fun (k,b) => (k,b.map e.toEmbedding)
  let rs := ys.map rowOf
  have pack (x : ℕ × Block) : x ∈ xs → x.2 ∈ K := by
    intro hx
    have hm : x.2 ∈ (P :: xs.map Prod.snd).toFinset := List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    rw [hset] at hm
    exact (insert_subset_iff.mpr ⟨hPK,hHK⟩) hm
  have inHeader (x : ℕ × Block) (hx : x ∈ xs) :
      x.2 ≠ P ∧ ∃ hu : x.2 ∈ H, x.1 = (f ⟨x.2,hu⟩).val := by
    have hneq : x.2 ≠ P := fun he => (List.nodup_cons.mp hn).1 (he ▸ List.mem_map.mpr ⟨x,hx,rfl⟩)
    have hm : x.2 ∈ (P :: xs.map Prod.snd).toFinset := List.mem_toFinset.mpr
      (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨x,hx,rfl⟩))
    rw [hset] at hm
    have hu : x.2 ∈ H := (mem_insert.mp hm).resolve_left hneq
    exact ⟨hneq,hu,hgroup _ _ (List.mem_cons_of_mem _ hx) hu⟩
  have hmeet (x y : ℕ × Block) (hx : x ∈ xs) (hy : y ∈ xs) (hne : x.1 ≠ y.1) :
      (x.2 ∩ y.2).Nonempty := by
    obtain ⟨_,ha,ha'⟩ := inHeader x hx
    obtain ⟨_,hb,hb'⟩ := inHeader y hy
    exact hc ⟨x.2,ha⟩ ⟨y.2,hb⟩ (fun he => hne (ha'.trans ((congrArg Fin.val he).trans hb'.symm)))
  have hrel (a b : Block) : a.map e.toEmbedding ∩ b.map e.toEmbedding = (a ∩ b).map e.toEmbedding := by
    exact (Finset.map_inter (f := e.toEmbedding) a b).symm
  have hrelcard (a b : Block) : (a.map e.toEmbedding ∩ b.map e.toEmbedding).card = (a ∩ b).card := by
    rw [hrel,card_map]
  have hrlen : rs.length = (agenda s j).length := by
    have hEq := congrArg List.length hlabs
    simpa [rs,ys] using hEq
  have hrgrp : rs.map Prod.fst = (agenda s j).map Prod.fst := by
    simpa [rs,ys,rowOf,List.map_map,Function.comp_def] using hlabs
  have hweight (x : ℕ × Block) : (rowOf (x.1,x.2.map e.toEmbedding)).2.2 = weight x.2 := by
    simp [rowOf,weight]
  have hb : total rs = ∑ a ∈ H.erase P, weight a := by
    have hset' : (xs.map Prod.snd).toFinset = H.erase P := by
      ext b
      have heq : b ∈ (P :: xs.map Prod.snd).toFinset ↔ b ∈ insert P H := by rw [hset]
      simp only [List.mem_toFinset,List.mem_cons,mem_insert] at heq
      simp only [List.mem_toFinset,mem_erase]
      constructor
      · intro hm
        have hn' : b ≠ P := fun he => (List.nodup_cons.mp hn).1 (he ▸ hm)
        exact ⟨hn',(heq.mp (Or.inr hm)).resolve_left hn'⟩
      · rintro ⟨hne,hb⟩
        exact (heq.mpr (Or.inr hb)).resolve_left hne
    rw [← hset', ← list_weight (List.nodup_cons.mp hn).2]
    unfold total rs ys
    simp [List.map_map,Function.comp_def,hweight]
  have hsum : 9 + total rs = ∑ a ∈ insert P H, weight a := by
    have hI : insert P (H.erase P) = insert P H := by
      by_cases h : P ∈ H
      · rw [insert_erase h,insert_eq_of_mem h]
      · rw [erase_eq_of_notMem h]
    have hW : weight P = 9 := by rw [weight,hP5]; decide
    calc
      9 + total rs = weight P + ∑ a ∈ H.erase P, weight a := by rw [hW,hb]
      _ = ∑ a ∈ insert P (H.erase P), weight a := (sum_insert (notMem_erase _ _)).symm
      _ = ∑ a ∈ insert P H, weight a := congrArg (fun A : Space => ∑ a ∈ A, weight a) hI
  have h39 : total rs ≤ 29 := by
    have hh := Finset.sum_le_sum_of_subset (f := weight)
      (show insert P H ⊆ K from insert_subset_iff.mpr ⟨hPK,hHK⟩)
    omega
  have hnodup : (rs.map stamp).Nodup := by
    have hn' := (List.nodup_cons.mp hn).2
    have hmap : xs.Nodup := hn'.of_map Prod.snd
    unfold rs ys
    rw [List.map_map,List.map_map]
    refine hmap.map_on ?_
    intro a ha b hb he
    refine Prod.ext ?_ ?_
    · exact congrArg (fun p : ℕ × ℕ => p.1) he
    · have hv := congrArg Prod.snd he
      change encode (a.2.map e.toEmbedding) = encode (b.2.map e.toEmbedding) at hv
      exact Finset.map_injective e.toEmbedding (by simpa [decode_encode] using congrArg decode hv)
  have hrw : ∀ r ∈ rs, 2 ≤ r.2.2 := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    rw [hweight]
    exact weight_ge_two (hsz _ (pack _ hx)).1
  have hlower := total_lower hrw
  have hcR : rs.Pairwise fun r t => compatible (r.1 == t.1) r.2.1 t.2.1 = true := by
    have hn' := (List.nodup_cons.mp hn).2
    simp only [rs, ys, List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ (List.pairwise_map.mp hn')
    intro a b ha hb hab
    have hle := hlin _ (pack _ ha) _ (pack _ hb) hab
    apply compatible_of (encode_lt _) _
    · simpa only [rowOf,decode_encode,hrelcard] using hle
    · intro hne
      have he : a.1 ≠ b.1 := by simpa [rowOf] using hne
      simpa only [rowOf,decode_encode,hrel] using (hmeet a b ha hb he).map
  let labs := (agenda s j).map Prod.fst
  let global := candidates.filter (fun (x,w) =>
    w + 2 * (labs.length - 1) ≤ 29 && compatible (j == s.length) 31 x)
  let tab := if j < s.length then [(j,candidates.filter (fun (x,w) =>
    w + 2 * (labs.length - 1) ≤ 29 && compatible true 31 x))] else []
  have hpool : ∀ r ∈ rs, r.2 ∈ pool global tab r.1 := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hne,hxH,hl⟩ := inHeader x hx
    have hj' : x.1 < s.length := by rw [hslen,hl]; exact (f ⟨x.2,hxH⟩).isLt
    have hB := hsz _ (pack _ hx)
    have hcbase (same : Bool) (he : same = false → x.1 ≠ j → (P ∩ x.2).Nonempty) :
        same = true ∨ x.1 ≠ j → compatible same 31 (encode (x.2.map e.toEmbedding)) = true := by
      intro hp
      apply compatible_of (by decide : 31 < 4096)
      · rw [← hpe,decode_encode,decode_encode,hrelcard]
        exact hlin P hPK x.2 (pack _ hx) hne.symm
      · intro hf
        rw [← hpe, decode_encode,decode_encode,hrel]
        exact (he hf (hp.resolve_left (by simp [hf]))).map
    have hcc := hcbase true (by simp) (Or.inl rfl)
    have hm := mem_candidates candidate_cert (a := x.2.map e.toEmbedding)
      (by simpa using hB.1) (by simpa using hB.2) hcc
    have hr0 : rowOf (x.1,x.2.map e.toEmbedding) ∈ rs :=
      List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩
    have hsmall : weight (x.2.map e.toEmbedding) + 2 * (labs.length - 1) ≤ 29 := by
      let rr := rowOf (x.1,x.2.map e.toEmbedding)
      have hp := (List.perm_cons_erase hr0).symm.map (fun r : Row => r.2.2)
      have hEq := hp.sum_eq
      have he := total_lower (rs := rs.erase rr) (fun r hr => hrw r (List.mem_of_mem_erase hr))
      have hh := List.length_erase_of_mem hr0
      change weight (x.2.map e.toEmbedding) + total (rs.erase rr) = total rs at hEq
      change rs.length = (agenda s j).length at hrlen
      have hlens : labs.length = rs.length := by simpa [labs] using hrlen.symm
      change (rs.erase rr).length = rs.length - 1 at hh
      omega
    change (encode (x.2.map e.toEmbedding),weight (x.2.map e.toEmbedding)) ∈ pool global tab x.1
    by_cases hEq : x.1 = j
    · have hlt : j < s.length := hEq ▸ hj'
      simp [tab,pool,hEq,hlt,hm,hcc,hsmall]
    · have hlc : compatible (j == s.length) 31 (encode (x.2.map e.toEmbedding)) = true := by
        apply hcbase _ _ (Or.inr hEq)
        intro hfalse hh
        have hjne : j ≠ s.length := beq_eq_false_iff_ne.mp hfalse
        have hpH : P ∈ H := by
          by_contra hnP
          exact hjne (hjext hnP)
        exact hc ⟨P,hpH⟩ ⟨x.2,hxH⟩ (fun he =>
          hh (hl.trans ((congrArg Fin.val he).symm.trans (hgroup _ _ List.mem_cons_self hpH).symm)))
      have hrj : x.1 ≠ j := hEq
      by_cases hlt : j < s.length <;> simp [pool,tab,global,hrj,hm,hsmall,hlc,hlt]
  have hreq : ∀ r ∈ rs, required s r.1 ≤ r.2.2 := by
    intro r hr
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hr
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    change required s x.1 ≤ _
    rw [hweight]
    have hB := hsz _ (pack _ hx)
    unfold required
    split
    · rename_i h
      have hxcard : 14 ≤ H.card := by simpa [hsumS] using (Bool.and_eq_true_iff.mp h).1
      have hx1 : s[x.1]! = 1 := beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
      obtain ⟨_,hxH,hl⟩ := inHeader x hx
      have hFib : (fiber f (f ⟨x.2,hxH⟩)).card = 1 := by
        rw [← hsc, ← hl]
        exact hx1
      have hhit (b : Block) (hb : b ∈ H.erase x.2) : (x.2 ∩ b).Nonempty := by
        obtain ⟨hne,hbH⟩ := mem_erase.mp hb
        apply hc ⟨x.2,hxH⟩ ⟨b,hbH⟩
        intro he
        have h1 : (⟨x.2,hxH⟩ : ↑H) ∈ fiber f (f ⟨x.2,hxH⟩) := by simp [fiber]
        have h2 : (⟨b,hbH⟩ : ↑H) ∈ fiber f (f ⟨x.2,hxH⟩) := by simp [fiber,he]
        exact hne (congrArg Subtype.val ((card_le_one.mp hFib.le) _ h2 _ h1))
      have hcount := E19Wave5.hit_card_le_sum_deg_outside H (H.erase x.2) x.2
        (Subset.refl _) hhit
      rw [card_erase_of_mem hxH] at hcount
      have hD (v : Fin 12) (hv : v ∈ x.2) :
          ((H.erase x.2).filter (fun b => v ∈ b)).card ≤ 4 := by
        have hh := E19Wave5.vertex_deg_le (r := 3) H
          (fun a ha => (hsz a (hHK ha)).1)
          (fun a ha b hb hn => hlin a (hHK ha) b (hHK hb) hn) v
        have heq : (H.erase x.2).filter (fun b => v ∈ b) =
            (H.filter (fun b => v ∈ b)).erase x.2 := by ext b; simp [and_left_comm,and_comm]
        rw [heq,card_erase_of_mem (mem_filter.mpr ⟨hxH,hv⟩)]
        change (H.filter (fun b => v ∈ b)).card * 2 ≤ 11 at hh
        omega
      have hle := hcount.trans (Finset.sum_le_sum hD)
      simp only [Finset.sum_const, smul_eq_mul] at hle
      have hs4 : 4 ≤ x.2.card := by omega
      exact Nat.le_sub_of_add_le (Nat.choose_le_choose 2 hs4)
    · exact weight_ge_two hB.1
  have hsumReq : ((agenda s j).map fun p => required s p.1).sum ≤ 29 := by
    have he : (rs.map (fun r => required s r.1)).sum =
        ((agenda s j).map fun p => required s p.1).sum := by
      simpa only [List.map_map,Function.comp_def] using
        congrArg (fun l => (l.map (required s)).sum) hrgrp
    rw [← he]
    apply le_trans _ h39
    have hsummed (ts : List Row) (ht : ∀ r ∈ ts, required s r.1 ≤ r.2.2) :
        (ts.map (fun r => required s r.1)).sum ≤ total ts := by
      induction ts with
      | nil => simp [total]
      | cons r rest ih =>
        have h1 := ht r List.mem_cons_self
        have h2 := ih (fun t ht' => ht t (List.mem_cons_of_mem _ ht'))
        exact Nat.add_le_add h1 h2
    exact hsummed rs hreq
  have hSel : j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]! := by
    by_cases h : P ∈ H
    · rw [hgroup j P List.mem_cons_self h]
      rcases hfirst h with z | nz
      · exact Or.inl z
      · exact Or.inr (Or.inr nz)
    · exact Or.inr (Or.inl (hjext h))
  have hon := hcert j hj hSel
  unfold shape at hon
  rw [if_neg hwide, if_neg (Nat.not_lt.mpr hsumReq)] at hon
  have hsearch : search s.length (rs.map Prod.fst) global tab [(j,31)] 2031 29 = true := by
    rw [hrgrp]
    exact hon
  have hend := search_sound hsearch hnodup hrw h39 hord hpool hcR
  have h37 : 37 ≤ ∑ a ∈ insert P H, weight a := by
    unfold goodEnd at hend
    have hh := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hend).1).1
    have ht : 29 - total rs < 2 := of_decide_eq_true hh
    omega
  have hK := sum_at_one (insert_subset_iff.mpr ⟨hPK,hHK⟩) (fun a ha => weight_ge_two (hsz _ ha).1) hcap h37
  let stamps := (rs.map stamp).reverse ++ [(j,31)]
  have hall : ∀ a ∈ K, ∃ k, (k,encode (a.map e.toEmbedding)) ∈ stamps := by
    intro a ha
    have ha' : a ∈ insert P H := hK ▸ ha
    rw [← hset] at ha'
    rcases List.mem_cons.mp (List.mem_toFinset.mp ha') with rfl | ha'
    · exact ⟨j,by simp [stamps,hpe]⟩
    · obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha'
      exact ⟨x.1,List.mem_append_left _ (List.mem_reverse.mpr
        (List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨x,hx,rfl⟩,rfl⟩,rfl⟩))⟩
  have hpairs : ∀ (r : ℕ × ℕ), r ∈ stamps → r.1 < 8 ∧
    ∀ t : ℕ × ℕ, t ∈ stamps → r.1 = t.1 → r.2 ≠ t.2 → r.2 &&& t.2 = 0 := by
    intro r hr
    have he := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hend).2 r hr
    refine ⟨of_decide_eq_true (Bool.and_eq_true_iff.mp he).1,?_⟩
    intro t ht hrt hrt'
    have hh := List.all_eq_true.mp (Bool.and_eq_true_iff.mp he).2 t ht
    simpa [hrt,hrt'] using hh
  let label (b : ↑K) : ℕ := (hall b.1 b.2).choose
  have hlabel (b : ↑K) : (label b,encode (b.1.map e.toEmbedding)) ∈ stamps := (hall b.1 b.2).choose_spec
  refine ⟨fun a => ⟨label a,(hpairs _ (hlabel a)).1⟩,?_⟩
  intro a b hne hab he
  have hz := (hpairs _ (hlabel a)).2 _ (hlabel b) (congrArg Fin.val he) fun hh =>
    hne (Subtype.ext (Finset.map_injective e.toEmbedding (by simpa [decode_encode] using congrArg decode hh)))
  have h0 := congrArg decode hz
  rw [decode_and,decode_encode,decode_encode,hrel,decode_zero] at h0
  exact ((hab.map (f := e.toEmbedding)).ne_empty h0)

private lemma same_line {H : Space} (hlin : Linear H) {a b : Block}
    (ha : a ∈ H) (hb : b ∈ H) {v w : Fin 12} (hvw : v ≠ w)
    (hva : v ∈ a) (hvb : v ∈ b) (hwa : w ∈ a) (hwb : w ∈ b) : a = b := by
  by_contra hn
  have hs : ({v,w} : Block) ⊆ a ∩ b := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨hva,hvb⟩
    · rw [mem_singleton.mp hx]
      exact mem_inter.mpr ⟨hwa,hwb⟩
  have hh := card_le_card hs
  rw [card_pair hvw] at hh
  have := hlin a ha b hb hn
  omega

private lemma weight_many {H : Space} (p : Block → Prop) [DecidablePred p]
    (c : ℕ) (hc : ∀ a ∈ H, 2 + (if p a then c else 0) ≤ weight a) :
    2 * H.card + c * (H.filter p).card ≤ ∑ a ∈ H, weight a := by
  have h := sum_le_sum hc
  rw [sum_add_distrib, sum_ite] at h
  simpa [sum_const, smul_eq_mul, Nat.mul_comm] using h

private lemma no_clique_nine (H : Space) (h9 : H.card = 9)
    (hs : ∀ a ∈ H, 3 ≤ a.card ∧ a.card ≤ 5) (hl : Linear H)
    (hb : ∑ a ∈ H, weight a ≤ 38)
    (hw : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty) : False := by
  let fat := H.filter fun b => 4 ≤ b.card
  let five := H.filter fun b => b.card = 5
  have hfat : fat.card ≤ 6 := by
    have hb' := weight_many (H := H) (fun b => 4 ≤ b.card) 3 (fun a ha => by
      obtain ⟨h3,h5⟩ := hs a ha
      interval_cases he : a.card <;> simp [weight,he] <;> decide)
    change 2 * H.card + 3 * fat.card ≤ _ at hb'
    omega
  have hfive : five.card ≤ 2 := by
    have hb' := weight_many (H := H) (fun b => b.card = 5) 7 (fun a ha => by
      obtain ⟨h3,h5⟩ := hs a ha
      interval_cases he : a.card <;> simp [weight,he] <;> decide)
    change 2 * H.card + 7 * five.card ≤ _ at hb'
    omega
  obtain ⟨b,hb⟩ : (H \ fat).Nonempty := by
    apply card_pos.mp
    rw [show H \ fat = H \ fat from rfl, card_sdiff_of_subset (show fat ⊆ H from filter_subset _ _)]
    omega
  have hbH := (mem_sdiff.mp hb).1
  have hb3 : b.card = 3 := by
    have h' := (mem_sdiff.mp hb).2
    have h'' := hs b hbH
    by_contra! hn
    exact h' (mem_filter.mpr ⟨hbH,by omega⟩)
  let deg (v : Fin 12) := (H.filter fun a => v ∈ a).card
  have hv4 : ∃ v : Fin 12, 4 ≤ deg v := by
    by_contra! hn
    have hcount := E19Wave5.hit_card_le_sum_deg_outside H (H.erase b) b (Subset.refl _)
      (fun a ha => hw b hbH a (mem_erase.mp ha).2 (mem_erase.mp ha).1.symm)
    rw [card_erase_of_mem hbH,h9] at hcount
    have ht : ∑ v ∈ b, ((H.erase b).filter (fun a => v ∈ a)).card ≤ ∑ _v ∈ b, 2 := by
      apply sum_le_sum
      intro v hv
      rw [Finset.filter_erase, card_erase_of_mem (mem_filter.mpr ⟨hbH,hv⟩)]
      have hh := hn v
      change (H.filter fun a => v ∈ a).card < 4 at hh
      omega
    have hh : (∑ _v ∈ b, (2 : ℕ)) = 6 := by simp [hb3]
    have heq : ∑ v ∈ b, ((H.erase b).filter (fun a => v ∈ a)).card ≤ 6 := ht.trans_eq hh
    change 8 ≤ ∑ v ∈ b, ((H.erase b).filter (fun a => v ∈ a)).card at hcount
    omega
  obtain ⟨v,hv⟩ := hv4
  let S := H.filter fun a => v ∈ a
  let T := H \ S
  have hs4 : 4 ≤ S.card := hv
  have hs5 : S.card ≤ 5 := by
    have hd := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (hs a ha).1) hl v
    change S.card * 2 ≤ 11 at hd
    omega
  have htcard : T.card = H.card - S.card := card_sdiff_of_subset (filter_subset _ _)
  have htBig (a : Block) (ha : a ∈ T) : S.card ≤ a.card := by
    obtain ⟨haH,haS⟩ := mem_sdiff.mp ha
    have hva : v ∉ a := fun h => haS (mem_filter.mpr ⟨haH,h⟩)
    have hei : ∀ s : ↑S, ∃ x : ↑a, x.val ∈ s.val := by
      intro s
      have hs' := mem_filter.mp s.2
      have ha' : a ≠ s.val := fun h => hva (h.symm ▸ hs'.2)
      obtain ⟨x,hx⟩ := hw a haH s.val hs'.1 ha'
      exact ⟨⟨x,(mem_inter.mp hx).1⟩,(mem_inter.mp hx).2⟩
    choose pick hp using hei
    have hinj : Function.Injective pick := by
      intro s t h
      have hs' := mem_filter.mp s.2
      have ht' := mem_filter.mp t.2
      have hne : v ≠ (pick s).val := fun e => hva (e.symm ▸ (pick s).property)
      exact Subtype.ext (same_line hl hs'.1 ht'.1 hne hs'.2 ht'.2
        (hp s) (congrArg Subtype.val h ▸ hp t))
    simpa using Fintype.card_le_of_injective pick hinj
  have hsEq : S.card = 4 := by
    by_contra hn
    have he : S.card = 5 := by omega
    have hsub : T ⊆ five := by
      intro a ha
      have haH := (mem_sdiff.mp ha).1
      have h := (hs a haH).2
      have he' := htBig a ha
      exact mem_filter.mpr ⟨haH,by omega⟩
    have := card_le_card hsub
    omega
  have hTf : T ⊆ fat := fun a ha => mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hs4.trans (htBig a ha)⟩
  have hfew : (S ∩ fat).card ≤ 1 := by
    have hdisj : Disjoint (S ∩ fat) T :=
      Finset.disjoint_left.mpr fun a ha hb => (mem_sdiff.mp hb).2 (mem_inter.mp ha).1
    have hsub : (S ∩ fat) ∪ T ⊆ fat := union_subset inter_subset_right hTf
    have hh := card_le_card hsub
    rw [card_union_of_disjoint hdisj] at hh
    omega
  have hgood : 2 ≤ (S \ fat).card := by
    have := card_sdiff_add_card_inter S fat
    omega
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < (S \ fat).card)
  obtain ⟨b,hb⟩ : ((S \ fat).erase a).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem ha]
    omega
  obtain ⟨hba,hb⟩ := mem_erase.mp hb
  obtain ⟨haS,haf⟩ := mem_sdiff.mp ha
  obtain ⟨hbS,hbf⟩ := mem_sdiff.mp hb
  obtain ⟨haH,hva⟩ := mem_filter.mp haS
  obtain ⟨hbH,hvb⟩ := mem_filter.mp hbS
  have ha3 : a.card = 3 := by
    have := hs a haH
    by_contra hn
    exact haf (mem_filter.mpr ⟨haH,by omega⟩)
  have hb3 : b.card = 3 := by
    have := hs b hbH
    by_contra hn
    exact hbf (mem_filter.mpr ⟨hbH,by omega⟩)
  have hex (x : ↑T) : ∃ r : ↑(a.erase v), ∃ s : ↑(b.erase v), r.val ∈ x.val ∧ s.val ∈ x.val ∧ r.val ≠ s.val := by
    have hx := mem_sdiff.mp x.2
    have hvx : v ∉ x.val := fun hh => hx.2 (mem_filter.mpr ⟨hx.1,hh⟩)
    obtain ⟨r,hr⟩ := hw a haH x.val hx.1 (fun he => hvx (he ▸ hva))
    obtain ⟨s,hs⟩ := hw b hbH x.val hx.1 (fun he => hvx (he ▸ hvb))
    have hrn : r ≠ v := fun he => hvx (he ▸ (mem_inter.mp hr).2)
    have hsn : s ≠ v := fun he => hvx (he ▸ (mem_inter.mp hs).2)
    refine ⟨⟨r,mem_erase.mpr ⟨hrn,(mem_inter.mp hr).1⟩⟩,
      ⟨s,mem_erase.mpr ⟨hsn,(mem_inter.mp hs).1⟩⟩,(mem_inter.mp hr).2,(mem_inter.mp hs).2,?_⟩
    intro he
    change r = s at he
    exact hba (same_line hl haH hbH hrn.symm hva hvb (mem_inter.mp hr).1
      (he.symm ▸ (mem_inter.mp hs).1)).symm
  choose p q hp hq hpq using hex
  let funn (x : ↑T) : ↑(a.erase v) × ↑(b.erase v) := (p x,q x)
  have hin : Function.Injective funn := by
    intro x y h
    have h1 := congrArg (fun e : ↑(a.erase v) × ↑(b.erase v) => e.1.val) h
    have h2 := congrArg (fun e : ↑(a.erase v) × ↑(b.erase v) => e.2.val) h
    exact Subtype.ext (same_line hl (mem_sdiff.mp x.2).1 (mem_sdiff.mp y.2).1
      (hpq x) (hp x) (h1.symm ▸ hp y) (hq x) (h2.symm ▸ hq y))
  have hh := Fintype.card_le_of_injective funn hin
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe,
    card_erase_of_mem hva,card_erase_of_mem hvb,ha3,hb3] at hh
  change T.card ≤ 4 at hh
  omega
private lemma star_hits {H : Space} (hl : Linear H) (v : Fin 12)
    (S : Finset ↑H) (hs : ∀ a ∈ S, v ∈ a.val) (B : Block) (hv : v ∉ B)
    (hm : ∀ a ∈ S, (B ∩ a.val).Nonempty) : S.card ≤ B.card := by
  classical
  have he (s : ↑S) : ∃ p : ↑B, p.val ∈ s.val.val := by
    obtain ⟨p,hp⟩ := hm s.val s.property
    exact ⟨⟨p,(mem_inter.mp hp).1⟩,(mem_inter.mp hp).2⟩
  choose p hp using he
  have hi : Function.Injective p := by
    intro a b hab
    have hne : v ≠ (p a).val := fun hvp => hv (hvp.symm ▸ (p a).property)
    apply Subtype.ext
    apply Subtype.ext
    exact same_line hl a.val.property b.val.property hne (hs a.val a.property)
      (hs b.val b.property) (hp a) (congrArg Subtype.val hab ▸ hp b)
  simpa using Fintype.card_le_of_injective p hi

private lemma fat_le_four {K H : Space} (hHK : H ⊆ K) {P : Block}
    (hP : P ∈ K) (hp : P.card = 5) (hm : 10 ≤ H.card)
    (hsz : ∀ b ∈ K, 3 ≤ b.card ∧ b.card ≤ 5)
    (hW : ∑ b ∈ K, weight b ≤ 38) :
    (H.filter (fun b => 4 ≤ b.card)).card ≤ 4 := by
  classical
  have hc (a : Block) (ha : a ∈ K) :
      2 + (if 4 ≤ a.card then 3 else 0) + (if a = P then 4 else 0) ≤ weight a := by
    by_cases h : a = P
    · subst a
      simp [weight,hp] <;> decide
    · obtain ⟨h3,h5⟩ := hsz a ha
      interval_cases he : a.card <;> simp [weight,h,he] <;> decide
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,sum_add_distrib,sum_ite,sum_ite] at hsum
  have hK : 10 ≤ K.card := hm.trans (card_le_card hHK)
  have hF := card_le_card (filter_subset_filter (fun b : Block => 4 ≤ b.card) hHK)
  have hEq : (K.filter fun a => a = P).card = 1 := by
    have hset : K.filter (fun a => a = P) = {P} := by
      ext a
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun h => ⟨h ▸ hP,h⟩⟩
    rw [hset,card_singleton]
  simp only [sum_const,smul_eq_mul,hEq,mul_zero,add_zero] at hsum
  omega

private lemma no_small_partition {K H : Space} (hHK : H ⊆ K)
    {P : Block} (hP : P ∈ K) (hp : P.card = 5) (hm : 10 ≤ H.card) (hM : H.card ≤ 11)
    (hs : ∀ b ∈ K, 3 ≤ b.card ∧ b.card ≤ 5) (hlK : Linear K)
    (hwK : ∑ b ∈ K, weight b ≤ 38)
    {q : ℕ} (f : ↑H → Fin q) (hq : q = 18 - H.card)
    (ho : ∀ i, Odd (fiber f i).card)
    (hmix : ∀ a b, f a ≠ f b → (a.val ∩ b.val).Nonempty) : False := by
  classical
  let fat := H.filter fun b => 4 ≤ b.card
  let pentads := H.filter fun b => b.card = 5
  have hfat : fat.card ≤ 4 := fat_le_four hHK hP hp hm hs hwK
  have hlin : Linear H := fun a ha b hb h => hlK a (hHK ha) b (hHK hb) h
  have hsz : ∀ a ∈ H, 3 ≤ a.card ∧ a.card ≤ 5 := fun a ha => hs a (hHK ha)
  have hW := (Finset.sum_le_sum_of_subset (f := weight) hHK).trans hwK
  have hpent : pentads.card ≤ 2 := by
    have hterm : ∀ a ∈ H, 2 + (if a.card = 5 then 7 else 0) ≤ weight a := by
      intro a ha
      obtain ⟨h3,h5⟩ := hsz a ha
      interval_cases he : a.card <;> simp [weight,he] <;> decide
    have h := weight_many (fun a => a.card = 5) 7 hterm
    change 2 * H.card + 7 * pentads.card ≤ _ at h
    omega
  let select (j : Fin q) : ↑H := (card_pos.mp (ho j).pos).choose
  have hsel (j : Fin q) : f (select j) = j :=
    (mem_filter.mp (card_pos.mp (ho j).pos).choose_spec).2
  have himg (S : Finset ↑H) (v : Fin 12) (hS : ∀ a, a ∈ S ↔ v ∈ a.val) (h5 : S.card = 5) :
      5 ≤ (S.image f).card := by
    let D := univ \ S.image f
    have hu : D.card + (S.image f).card = q := by
      have ht := card_sdiff_add_card_eq_card (subset_univ (S.image f))
      simpa [D] using ht
    have he (j : ↑D) : (select j.val).val ∈ pentads := by
      have hD := (mem_sdiff.mp j.property).2
      have hnot (a : ↑H) (ha : a ∈ S) : j.val ≠ f a := fun hh =>
        hD (mem_image.mpr ⟨a,ha,hh.symm⟩)
      have hv : v ∉ (select j.val).val := by
        intro hv
        exact hD (mem_image.mpr ⟨select j.val,(hS _).mpr hv,hsel _⟩)
      have hh := star_hits hlin v S (fun a ha => (hS a).mp ha) _ hv (fun a ha => hmix (select j.val) a
        (fun h => hnot a ha ((hsel _).symm.trans h)))
      have hsz' := (hsz _ (select j.val).property).2
      exact mem_filter.mpr ⟨(select j.val).property,by omega⟩
    let g (j : ↑D) : ↑pentads := ⟨(select j.val).val,he j⟩
    have hg : Function.Injective g := by
      intro i j h
      have h0 : select i.val = select j.val := Subtype.ext (congrArg (fun z : ↑pentads => z.val) h)
      apply Subtype.ext
      rw [← hsel i.val,← hsel j.val,h0]
    have h := Fintype.card_le_of_injective g hg
    simp only [Fintype.card_coe] at h
    omega
  have hD (v : Fin 12) : (H.filter (fun b => v ∈ b)).card ≤ 4 := by
    by_contra! hn
    have hmax := E19Wave5.vertex_deg_le (r := 3) H (fun a ha => (hsz a ha).1) hlin v
    change (H.filter (fun b => v ∈ b)).card * 2 ≤ 11 at hmax
    let S := (univ : Finset ↑H).filter fun a => v ∈ a.val
    have hS (a : ↑H) : a ∈ S ↔ v ∈ a.val := by simp [S]
    have hS5 : S.card = 5 := by
      have hI : S.image Subtype.val = H.filter (fun b => v ∈ b) := by
        ext a; constructor
        · intro h
          obtain ⟨b,hb,rfl⟩ := mem_image.mp h
          exact mem_filter.mpr ⟨b.2,(hS b).mp hb⟩
        · intro h
          obtain ⟨h1,h2⟩ := mem_filter.mp h
          exact mem_image.mpr ⟨⟨a,h1⟩,(hS _).mpr h2,rfl⟩
      have he := congrArg Finset.card hI
      rw [card_image_of_injective _ Subtype.val_injective] at he
      omega
    have him := himg S v hS hS5
    have hT : H.filter (fun a => v ∉ a) ⊆ fat := by
      intro b hb
      obtain ⟨hbH,hvb⟩ := mem_filter.mp hb
      let B : ↑H := ⟨b,hbH⟩
      let A := S.filter (fun a => f a ≠ f B)
      have hsub : (S.image f).erase (f B) ⊆ A.image f := by
        intro i hi
        obtain ⟨hne,hm⟩ := mem_erase.mp hi
        obtain ⟨a,ha,rfl⟩ := mem_image.mp hm
        exact mem_image.mpr ⟨a,mem_filter.mpr ⟨ha,hne⟩,rfl⟩
      have hA4 : 4 ≤ A.card := by
        have h2 := (card_le_card hsub).trans card_image_le
        by_cases hb' : f B ∈ S.image f
        · have h1 := card_erase_add_one hb'
          omega
        · rw [erase_eq_of_notMem hb'] at h2
          omega
      have hhit := star_hits hlin v A (fun a ha => (hS a).mp (mem_filter.mp ha).1) b hvb
        (fun a ha => hmix B a (mem_filter.mp ha).2.symm)
      exact mem_filter.mpr ⟨hbH,hA4.trans hhit⟩
    have hlen := card_filter_add_card_filter_not (s := H) (p := fun a => v ∈ a)
    have := card_le_card hT
    omega
  let singles := (univ : Finset (Fin q)).filter fun i => (fiber f i).card = 1
  let isolated := singles.image (fun i => (select i).val)
  have hi (a : Block) (ha : a ∈ isolated) : a ∈ H ∧
      ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    refine ⟨(select i).property,?_⟩
    intro b hb hn
    apply hmix (select i) ⟨b,hb⟩
    intro he
    have h1 : select i ∈ fiber f i := mem_filter.mpr ⟨mem_univ _,hsel _⟩
    have h2 : (⟨b,hb⟩ : ↑H) ∈ fiber f i := mem_filter.mpr ⟨mem_univ _,he.symm.trans (hsel _)⟩
    exact hn (congrArg Subtype.val ((card_le_one.mp (mem_filter.mp hi).2.le) _ h1 _ h2))
  have hiCard : 3*q - H.card ≤ 2*isolated.card := by
    have hinj : Function.Injective (fun i => (select i).val) := by
      intro i j e
      exact (hsel i).symm.trans ((congrArg f (Subtype.ext e)).trans (hsel j))
    have hCard : isolated.card = singles.card := card_image_of_injective _ hinj
    have h := fiber_sum f
    have hs' : ∑ i : Fin q, (if (fiber f i).card = 1 then 1 else 3 : ℕ) ≤
        ∑ i : Fin q, (fiber f i).card := by
      apply sum_le_sum
      intro i _
      obtain ⟨a,ha⟩ := ho i
      split <;> omega
    rw [sum_ite] at hs'
    simp only [sum_const,smul_eq_mul,mul_one,Fintype.card_coe] at h hs'
    have hh := card_filter_add_card_filter_not (s := (univ : Finset (Fin q)))
      (p := fun i => (fiber f i).card = 1)
    rw [card_univ,Fintype.card_fin] at hh
    change singles.card + _ = q at hh
    change singles.card + _ ≤ _ at hs'
    omega
  let triples := isolated \ fat
  have htr : isolated.card ≤ triples.card + 4 := by
    have h := card_sdiff_add_card_inter isolated fat
    change triples.card + (isolated ∩ fat).card = isolated.card at h
    have hc := card_le_card (inter_subset_right : isolated ∩ fat ⊆ fat)
    omega
  have ht3 (a : Block) (ha : a ∈ triples) : a.card = 3 := by
    obtain ⟨hai,hn⟩ := mem_sdiff.mp ha
    have hh := hsz a (hi a hai).1
    by_contra he
    exact hn (mem_filter.mpr ⟨(hi a hai).1,by omega⟩)
  obtain ⟨A,hA⟩ : triples.Nonempty := card_pos.mp (by omega)
  have hAo := (mem_sdiff.mp hA).1
  have HA := (hi A hAo).1
  have hA3 := ht3 A hA
  let d (v : Fin 12) : ℕ := ((H.erase A).filter (fun b => v ∈ b)).card
  have hCnt := E19Wave5.hit_card_le_sum_deg_outside H (H.erase A) A (Subset.refl _)
    (fun x hx => (hi A hAo).2 x (mem_erase.mp hx).2 (mem_erase.mp hx).1.symm)
  rw [card_erase_of_mem HA] at hCnt
  change H.card - 1 ≤ ∑ v ∈ A, d v at hCnt
  have hd (v : Fin 12) (hv : v ∈ A) : d v ≤ 3 := by
    unfold d
    rw [filter_erase, card_erase_of_mem (mem_filter.mpr ⟨HA,hv⟩)]
    have := hD v
    omega
  have hmax : ∑ v ∈ A, d v ≤ 9 := by
    have hh := sum_le_sum hd
    simpa [hA3] using hh
  have H10 : H.card = 10 := by omega
  have hfull (v : Fin 12) (hv : v ∈ A) : d v = 3 := by
    have hh := sum_le_sum (s := A.erase v) (fun w hw => hd w (mem_erase.mp hw).2)
    simp only [sum_const,smul_eq_mul,card_erase_of_mem hv,hA3] at hh
    rw [← add_sum_erase _ _ hv] at hCnt
    have := hd v hv
    omega
  obtain ⟨B,hB⟩ : (triples.erase A).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem hA]
    omega
  obtain ⟨hBA,hB⟩ := mem_erase.mp hB
  have hBo := (mem_sdiff.mp hB).1
  have HB := (hi B hBo).1
  have hB3 := ht3 B hB
  obtain ⟨v,hvA,hvB⟩ : ∃ v, v ∈ A ∧ v ∉ B := by
    by_contra! hn
    exact hBA (eq_of_subset_of_card_le hn (by omega)).symm
  let S := (univ : Finset ↑H).filter fun a => v ∈ a.val
  have hS4 : S.card = 4 := by
    have he : S.image Subtype.val = H.filter (fun a => v ∈ a) := by
      ext a
      simp only [S,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨b,hb,rfl⟩; exact ⟨b.2,hb⟩
      · rintro ⟨ha,hv⟩; exact ⟨⟨a,ha⟩,hv,rfl⟩
    have hh := congrArg Finset.card he
    rw [card_image_of_injective _ Subtype.val_injective] at hh
    have hx := hfull v hvA
    unfold d at hx
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨HA,hvA⟩)] at hx
    omega
  have hcap := star_hits hlin v S (fun a ha => (mem_filter.mp ha).2) B hvB
    (fun a ha => (hi B hBo).2 a.val a.property (fun h => hvB (h.symm ▸ (mem_filter.mp ha).2)))
  omega
private lemma fat_budget {K H : Space} (hHK : H ⊆ K)
    {P : Block} (hP : P ∈ K) (hp : P.card = 5)
    (hsz : ∀ b ∈ K, 3 ≤ b.card ∧ b.card ≤ 5)
    (hW : ∑ b ∈ K, weight b ≤ 38) :
    2 * H.card + 3 * (H.filter (fun b => 4 ≤ b.card)).card + 4 ≤ 38 := by
  classical
  have hc (a : Block) (ha : a ∈ K) :
      2 + (if 4 ≤ a.card then 3 else 0) + (if a = P then 4 else 0) ≤ weight a := by
    by_cases h : a = P
    · subst a
      simp [weight,hp] <;> decide
    · obtain ⟨h3,h5⟩ := hsz a ha
      interval_cases he : a.card <;> simp [weight,h,he] <;> decide
  have hsum := sum_le_sum hc
  rw [sum_add_distrib,sum_add_distrib,sum_ite,sum_ite] at hsum
  have hK := card_le_card hHK
  have hF := card_le_card (filter_subset_filter (fun b : Block => 4 ≤ b.card) hHK)
  have hEq : (K.filter fun a => a = P).card = 1 := by
    have hset : K.filter (fun a => a = P) = {P} := by
      ext a
      simp only [mem_filter,mem_singleton]
      exact ⟨And.right,fun h => ⟨h ▸ hP,h⟩⟩
    rw [hset,card_singleton]
  simp only [sum_const,smul_eq_mul,hEq,mul_zero,add_zero] at hsum
  omega

private lemma outside_card {H : Space} (hl : Linear H) {a b : Block} (hab : Disjoint a b)
    (S : Finset ↑H) (ha : ∀ c ∈ S, (a ∩ c.val).Nonempty)
    (hb : ∀ c ∈ S, (b ∩ c.val).Nonempty) : S.card ≤ a.card * b.card := by
  classical
  have hex (x : ↑S) : ∃ r : ↑a, ∃ s : ↑b, r.val ∈ x.val.val ∧ s.val ∈ x.val.val := by
    obtain ⟨r,hr⟩ := ha x.val x.property
    obtain ⟨s,hs⟩ := hb x.val x.property
    exact ⟨⟨r,(mem_inter.mp hr).1⟩,⟨s,(mem_inter.mp hs).1⟩,
      (mem_inter.mp hr).2,(mem_inter.mp hs).2⟩
  choose p q hp hq using hex
  let funn (x : ↑S) : ↑a × ↑b := (p x,q x)
  have hin : Function.Injective funn := by
    intro x y h
    have h1 := congrArg (fun e : ↑a × ↑b => e.1.val) h
    have h2 := congrArg (fun e : ↑a × ↑b => e.2.val) h
    have hne : (p x).val ≠ (q x).val := fun he =>
      Finset.disjoint_left.mp hab (p x).property (he.symm ▸ (q x).property)
    exact Subtype.ext (Subtype.ext (same_line hl x.val.property y.val.property
      hne (hp x) (h1.symm ▸ hp y) (hq x) (h2.symm ▸ hq y)))
  have hh := Fintype.card_le_of_injective funn hin
  rwa [Fintype.card_prod,Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hh

private lemma shape_fat {H : Space} (hm : 14 ≤ H.card)
    (hsz : ∀ b ∈ H, 3 ≤ b.card) (hl : Linear H)
    {q : ℕ} (f : ↑H → Fin q) (ho : ∀ i, Odd (fiber f i).card)
    (hc : ∀ a b, f a ≠ f b → (a.val ∩ b.val).Nonempty) :
    (univ.filter (fun j : Fin q => (fiber f j).card < H.card-9)).card ≤
      (H.filter (fun b => 4 ≤ b.card)).card := by
  classical
  have hdis (a : ↑H) (ha : a.val.card = 3) : ∃ b : ↑H, a ≠ b ∧ Disjoint a.val b.val := by
    by_contra! hn
    have hcount := E19Wave5.hit_card_le_sum_deg_outside H (H.erase a.val) a.val (Subset.refl _)
      (fun x hx => by
        let b : ↑H := ⟨x,mem_of_mem_erase hx⟩
        have hne : a ≠ b := fun h => (mem_erase.mp hx).1 (congrArg Subtype.val h).symm
        by_contra! he
        exact hn b hne (Finset.disjoint_iff_inter_eq_empty.mpr he))
    rw [card_erase_of_mem a.property] at hcount
    have hD (v : Fin 12) (hv : v ∈ a.val) :
        ((H.erase a.val).filter (fun b => v ∈ b)).card ≤ 4 := by
      have hd := E19Wave5.vertex_deg_le (r := 3) H hsz hl v
      change (H.filter (fun b => v ∈ b)).card * 2 ≤ 11 at hd
      rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨a.property,hv⟩)]
      omega
    have h := hcount.trans (sum_le_sum hD)
    simp only [sum_const,smul_eq_mul,ha] at h
    omega
  let small := univ.filter (fun j : Fin q => (fiber f j).card < H.card-9)
  have hex (j : ↑small) : ∃ a : ↑H, f a = j.val ∧ 4 ≤ a.val.card := by
    by_contra! hno
    obtain ⟨a,ha⟩ := card_pos.mp (ho j.val).pos
    have ha' := (mem_filter.mp ha).2
    have da := hno a ha'
    have da' := hsz a.val a.property
    obtain ⟨b,hab,hd⟩ := hdis a (by omega)
    have hb : f b = j.val := by
      by_contra hne
      have hna := hc a b (fun h => hne (h.symm.trans ha'))
      exact hna.ne_empty (Finset.disjoint_iff_inter_eq_empty.mp hd)
    have db := hno b hb
    have db' := hsz b.val b.property
    let R := (univ : Finset ↑H) \ fiber f j.val
    have hOut := outside_card hl hd R
      (fun c h => hc a c (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,he.symm.trans ha'⟩)))
      (fun c h => hc b c (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,he.symm.trans hb⟩)))
    have hR := card_sdiff_of_subset (subset_univ (fiber f j.val))
    rw [card_univ,Fintype.card_coe] at hR
    change R.card = H.card - (fiber f j.val).card at hR
    have hsmall := (mem_filter.mp j.property).2
    have da3 : a.val.card = 3 := by omega
    have db3 : b.val.card = 3 := by omega
    rw [da3,db3] at hOut
    omega
  choose a ha hs using hex
  let g (i : ↑small) : ↑(H.filter (fun b => 4 ≤ b.card)) :=
    ⟨(a i).val,mem_filter.mpr ⟨(a i).property,hs i⟩⟩
  have hg : Function.Injective g := by
    intro i j he
    have heq : a i = a j := Subtype.ext (congrArg (fun z : ↑(H.filter (fun b => 4 ≤ b.card)) => z.val) he)
    exact Subtype.ext ((ha i).symm.trans ((congrArg f heq).trans (ha j)))
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g hg

private lemma count_list_fibers {H : Space} {q : ℕ} (f : ↑H → Fin q) (s : List ℕ)
    (hl : s.length = q) (hs : ∀ i : Fin q, s[i.val]! = (fiber f i).card) (n : ℕ) :
    (s.filter (fun a => a < n)).length =
      (univ.filter (fun j : Fin q => (fiber f j).card < n)).card := by
  classical
  have hEq : s = List.ofFn (fun j : Fin q => (fiber f j).card) := by
    apply List.ext_getElem
    · simpa using hl
    · intro i hi hi'
      rw [List.getElem_ofFn]
      exact (getElem!_pos s i hi).symm.trans (hs ⟨i,hl ▸ hi⟩)
  rw [hEq,List.ofFn_eq_map,List.filter_map,List.length_map]
  let l := (List.finRange q).filter (fun a => (fiber f a).card < n)
  have hnod : l.Nodup := (List.nodup_finRange q).filter _
  have hs' : l.toFinset = univ.filter (fun j : Fin q => (fiber f j).card < n) := by
    ext i
    simp [l]
  change l.length = _
  rw [← hs',List.toFinset_card_of_nodup hnod]
private abbrev Universal (H : Space) (a : Block) : Prop :=
  ∀ b ∈ H, a ≠ b → (a ∩ b).Nonempty

private lemma five_of_universal {H : Space} (h13 : H.card = 13)
    (hs : ∀ a ∈ H, 3 ≤ a.card) (hl : Linear H) {a : Block} (ha : a ∈ H)
    (ha3 : a.card = 3) (hu : Universal H a) (v : Fin 12) (hv : v ∈ a) :
    (H.filter (fun b => v ∈ b)).card = 5 := by
  classical
  let d (x : Fin 12) := ((H.erase a).filter (fun b => x ∈ b)).card
  have hsum := E19Wave5.hit_card_le_sum_deg_outside H (H.erase a) a (Subset.refl _)
    (fun b hb => hu b (mem_erase.mp hb).2 (mem_erase.mp hb).1.symm)
  rw [card_erase_of_mem ha,h13] at hsum
  change 12 ≤ ∑ x ∈ a, d x at hsum
  have hD (x : Fin 12) (hx : x ∈ a) : d x ≤ 4 := by
    have h := E19Wave5.vertex_deg_le (r := 3) H hs hl x
    change (H.filter (fun b => x ∈ b)).card * 2 ≤ 11 at h
    unfold d
    rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ha,hx⟩)]
    omega
  have hout := sum_le_sum (s := a.erase v) (fun x hx => hD x (mem_erase.mp hx).2)
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hv,ha3] at hout
  rw [← add_sum_erase _ _ hv] at hsum
  have hD4 : d v = 4 := by have := hD v hv; omega
  unfold d at hD4
  rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨ha,hv⟩)] at hD4
  omega

private lemma no_thirteen_partition {K H : Space} (hHK : H ⊆ K)
    {P : Block} (hP : P ∈ K) (hp : P.card = 5) (h13 : H.card = 13)
    (hs : ∀ b ∈ K, 3 ≤ b.card ∧ b.card ≤ 5) (hlK : Linear K)
    (hwK : ∑ b ∈ K, weight b ≤ 38)
    {q : ℕ} (f : ↑H → Fin q) (hq : q = 18 - H.card)
    (ho : ∀ i, Odd (fiber f i).card)
    (hmix : ∀ a b, f a ≠ f b → (a.val ∩ b.val).Nonempty) : False := by
  classical
  have hlin : Linear H := fun a ha b hb h => hlK a (hHK ha) b (hHK hb) h
  have hsz : ∀ a ∈ H, 3 ≤ a.card := fun a ha => (hs a (hHK ha)).1
  have hff (a : Block) (ha : a ∈ H) (ha3 : a.card = 3) (hu : Universal H a) (v : Fin 12) (hv : v ∈ a) :
      (H.filter (fun b => v ∈ b)).card = 5 :=
    five_of_universal h13 hsz hlin ha ha3 hu v hv
  let fat := H.filter fun b => 4 ≤ b.card
  let ut := H.filter fun b => b.card = 3 ∧ Universal H b
  have hut : ut.card ≤ 1 := by
    apply card_le_one.mpr
    intro A hA B hB
    obtain ⟨hAH,hA3,hAU⟩ := mem_filter.mp hA
    obtain ⟨hBH,hB3,hBU⟩ := mem_filter.mp hB
    by_contra hn
    obtain ⟨v,hvA,hvB⟩ : ∃ v, v ∈ A ∧ v ∉ B := by
      by_contra! he
      exact hn (eq_of_subset_of_card_le he (by omega))
    let S := (univ : Finset ↑H).filter fun a => v ∈ a.val
    have he : S.image Subtype.val = H.filter (fun a => v ∈ a) := by
      ext a
      simp only [S,mem_image,mem_filter,mem_univ,true_and]
      constructor
      · rintro ⟨b,hb,rfl⟩; exact ⟨b.2,hb⟩
      · rintro ⟨ha,hv⟩; exact ⟨⟨a,ha⟩,hv,rfl⟩
    have hS := congrArg Finset.card he
    rw [card_image_of_injective _ Subtype.val_injective, hff A hAH hA3 hAU v hvA] at hS
    have hcap := star_hits hlin v S (fun a ha => (mem_filter.mp ha).2) B hvB
      (fun a ha => hBU a.val a.property (fun h => hvB (h.symm ▸ (mem_filter.mp ha).2)))
    omega
  have hBad : (fat ∪ ut).card ≤ 2 := by
    have hsum := fat_budget hHK hP hp hs hwK
    change 2 * H.card + 3 * fat.card + 4 ≤ 38 at hsum
    have h0 := card_union_le fat ut
    by_cases ht : ut.Nonempty
    · obtain ⟨a,ha⟩ := ht
      obtain ⟨haH,ha3,haU⟩ := mem_filter.mp ha
      have hnP : P ∉ H := by
        intro hPH
        have hne : a ≠ P := fun he => by rw [he] at ha3; omega
        obtain ⟨v,hv⟩ := haU P hPH hne
        have hvA := (mem_inter.mp hv).1
        have hvP := (mem_inter.mp hv).2
        have le' := E19Wave5.vertex_deg_outside_block_le (r := 3) H hsz hlin hPH hvP
        rw [filter_erase,card_erase_of_mem (mem_filter.mpr ⟨hPH,hvP⟩),
          hff a haH ha3 haU v hvA,hp] at le'
        omega
      have hcap := (sum_le_sum_of_subset (f := weight)
        (show insert P H ⊆ K from insert_subset_iff.mpr ⟨hP,hHK⟩)).trans hwK
      rw [sum_insert hnP,show weight P = 9 by rw [weight,hp]; decide] at hcap
      have hsum' := weight_many (H := H) (fun b => 4 ≤ b.card) 3 (fun b hb => by
        obtain ⟨h3,h5⟩ := hs b (hHK hb)
        interval_cases he : b.card <;> simp [weight,he] <;> decide)
      change 2 * H.card + 3 * fat.card ≤ _ at hsum'
      omega
    · have ht0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp ht)
      omega
  let small := univ.filter fun i : Fin q => (fiber f i).card < 5
  have hfind (j : ↑small) : ∃ a : ↑H, f a = j.val ∧ a.val ∈ fat ∪ ut := by
    by_contra! hn
    obtain ⟨a,ha⟩ := card_pos.mp (ho j.val).pos
    have hai := (mem_filter.mp ha).2
    have htr (b : ↑H) (hb : f b = j.val) : b.val.card = 3 ∧ ¬ Universal H b.val := by
      have hfat : ¬ 4 ≤ b.val.card := fun h => hn b hb
        (mem_union_left _ (mem_filter.mpr ⟨b.property,h⟩))
      have := hsz b.val b.property
      have hc : b.val.card = 3 := by omega
      exact ⟨hc,fun h => hn b hb (mem_union_right _ (mem_filter.mpr ⟨b.property,hc,h⟩))⟩
    have hh := (htr a hai).2
    simp only [Universal,not_forall,_root_.not_imp] at hh
    obtain ⟨b,hb,hne,hdis⟩ := hh
    have hN : ¬ (a.val ∩ b).Nonempty := hdis
    let B : ↑H := ⟨b,hb⟩
    have hB : f B = j.val := by
      by_contra h
      exact hN (hmix a B (fun he => h (he.symm.trans hai)))
    let R := (univ : Finset ↑H) \ fiber f j.val
    have hOut := outside_card hlin (Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hN)) R
      (fun c h => hmix a c (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,he.symm.trans hai⟩)))
      (fun c h => hmix B c (fun he => (mem_sdiff.mp h).2 (mem_filter.mpr ⟨mem_univ _,he.symm.trans hB⟩)))
    have hR := card_sdiff_of_subset (subset_univ (fiber f j.val))
    rw [card_univ,Fintype.card_coe] at hR
    change R.card = H.card - (fiber f j.val).card at hR
    have hsmall := (mem_filter.mp j.property).2
    obtain ⟨n,hn'⟩ := ho j.val
    rw [(htr a hai).1,(htr B hB).1] at hOut
    omega
  choose a ha haBad using hfind
  let inj (j : ↑small) : ↑(fat ∪ ut) := ⟨(a j).val,haBad j⟩
  have hi : Function.Injective inj := by
    intro j k he
    have heq : a j = a k := Subtype.ext (congrArg (fun z : ↑(fat ∪ ut) => z.val) he)
    exact Subtype.ext ((ha j).symm.trans ((congrArg f heq).trans (ha k)))
  have hsm := Fintype.card_le_of_injective inj hi
  simp only [Fintype.card_coe] at hsm
  let large := (univ : Finset (Fin q)) \ small
  have hlarge : 3 ≤ large.card := by
    have he := card_sdiff_add_card_eq_card (subset_univ small)
    rw [card_univ,Fintype.card_fin] at he
    change large.card + small.card = q at he
    omega
  have hcap : ∑ _i ∈ large, 5 ≤ ∑ i ∈ large, (fiber f i).card := by
    apply sum_le_sum
    intro i hi
    by_contra! hlt
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ _,hlt⟩)
  have hsum := fiber_sum f
  rw [Fintype.card_coe] at hsum
  have hlen := (sum_le_sum_of_subset (f := fun i => (fiber f i).card)
    (subset_univ large)).trans_eq hsum
  simp only [sum_const,smul_eq_mul] at hcap
  omega
private lemma close (candidate_cert : candidates = generatedCandidates)
    (cert : ∀ m : ℕ, 12 ≤ m → m ≤ 15 → m ≠ 13 → ∀ s ∈ partitions m 1 (18 - m),
      ∀ j ≤ s.length, (j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) → shape s j = true)
    (K : Space) (hK : K.card ≤ 15) (hsz : ∀ a ∈ K, 3 ≤ a.card ∧ a.card ≤ 5)
    (hlin : Linear K) (hbudget : ∑ a ∈ K, weight a ≤ 38)
    (P : Block) (hP : P ∈ K) (hP5 : P.card = 5) : Coloring K 8 := by
  apply color_of_partition K hK
  intro H hHK q f hq hm ho hc
  by_cases h9 : H.card = 9
  · exfalso
    have hq9 : q = 9 := by omega
    have hs1 (j : Fin q) : (fiber f j).card ≤ 1 := by
      by_contra! hn
      have hs := fiber_sum f
      have hsum : ∑ k : Fin q, (1 + if k = j then 1 else 0 : ℕ) ≤
          ∑ k : Fin q, (fiber f k).card := by
        apply sum_le_sum
        intro k _
        have hpos := (ho k).pos
        by_cases he : k = j
        · subst k
          simp only [if_true]
          omega
        · simpa [he] using hpos
      rw [sum_add_distrib] at hsum
      simp [hs,h9,hq9] at hsum
    refine no_clique_nine H h9 (fun a ha => hsz a (hHK ha))
      (fun a ha b hb hne => hlin a (hHK ha) b (hHK hb) hne)
      ((Finset.sum_le_sum_of_subset (f := weight) hHK).trans hbudget) ?_
    intro a ha b hb hne
    apply hc ⟨a,ha⟩ ⟨b,hb⟩
    intro he
    have hmA : (⟨a,ha⟩ : ↑H) ∈ fiber f (f ⟨a,ha⟩) := by simp [fiber]
    have hmB : (⟨b,hb⟩ : ↑H) ∈ fiber f (f ⟨a,ha⟩) := by simp [fiber,he]
    exact hne (congrArg Subtype.val (card_le_one.mp (hs1 _) _ hmA _ hmB))
  by_cases hsmall : H.card ≤ 11
  · exact (no_small_partition hHK hP hP5 (by omega) hsmall hsz hlin hbudget f hq ho hc).elim
  by_cases h13 : H.card = 13
  · exact (no_thirteen_partition hHK hP hP5 h13 hsz hlin hbudget f hq ho hc).elim
  have hm12 : 12 ≤ H.card := by omega
  obtain ⟨g,s,hl,hs,hordered,hodd,hsize,hcross,hfirst⟩ := sorted_partition H P f ho hc
  have hm15 := (Finset.card_le_card hHK).trans hK
  have hs15 (a : ℕ) (ha : a ∈ s) : a ≤ 15 :=
    (List.le_sum_of_mem ha).trans (hs ▸ hm15)
  have hpart : s ∈ partitions H.card 1 (18 - H.card) := by
    have hh := partitions_complete hordered (fun a ha => (hodd a ha).pos) hodd
    simpa [hl,hq,hs] using hh
  have hwide : ¬ wideShape s := by
    intro ⟨h14,hgt⟩
    rw [hs] at h14 hgt
    have hlim := fat_budget hHK hP hP5 hsz hbudget
    have hF (i : Fin q) : Odd (fiber g i).card := by
      rw [← hsize i]
      exact hodd _ (by
        rw [getElem!_pos s i.val (hl.symm ▸ i.isLt)]
        exact List.getElem_mem _)
    have hfat := shape_fat h14 (fun a ha => (hsz a (hHK ha)).1)
      (fun a ha b hb hn => hlin a (hHK ha) b (hHK hb) hn) g hF hcross
    rw [count_list_fibers g s hl hsize] at hgt
    omega
  exact verify_schedule candidate_cert hHK hP hP5 hsz hlin hbudget g s hl hs hsize
    hs15 hcross hwide hfirst (cert H.card hm12 hm15 h13 s hpart)

end E19EightLarge

theorem E19EightLarge.conditional
    (candidate_cert : E19EightLarge.candidates = E19EightLarge.generatedCandidates)
    (cert : ∀ m : ℕ, 12 ≤ m → m ≤ 15 → m ≠ 13 → ∀ s ∈ E19EightLarge.partitions m 1 (18 - m),
      ∀ j ≤ s.length, (j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) → E19EightLarge.shape s j = true) :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 := by
  classical
  intro L h _
  obtain ⟨hsize,hlinear,hcovers,hupper,hfive,_,hlines,_,_,hlarge,_,_⟩ := h
  let K := E19EightLarge.Triples L
  have hs : ∀ a ∈ K, 3 ≤ a.card ∧ a.card ≤ 5 := fun a ha =>
    ⟨(Finset.mem_filter.mp ha).2, hupper a (Finset.mem_filter.mp ha).1⟩
  have hl : E19EightLarge.Linear K := fun a ha b hb hne =>
    hlinear a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hb : ∑ a ∈ K, E19EightLarge.weight a ≤ 38 := by
    have hh := E19H4Analytic.sum_excess_add_card L hsize hlinear hcovers
    have h28 := hlines
    change ∑ a ∈ L, E19EightLarge.weight a + L.card = 66 at hh
    have h38 : ∑ a ∈ L, E19EightLarge.weight a ≤ 38 := by omega
    have hKL : K ⊆ L := Finset.filter_subset _ _
    exact (Finset.sum_le_sum_of_subset (f := E19EightLarge.weight) hKL).trans h38
  obtain ⟨P,hP⟩ := Finset.card_pos.mp (Nat.lt_of_lt_of_le (by decide : 0 < 1) hfive)
  have hP5 := (Finset.mem_filter.mp hP).2
  have hPK : P ∈ K := Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hP).1, by omega⟩
  exact E19EightLarge.close candidate_cert cert K hlarge hs hl hb P hPK hP5

namespace E19EightLarge

private theorem complete_shapes (m : ℕ) (hm : 12 ≤ m) (hM : m ≤ 15) (h13 : m ≠ 13)
    (s : List ℕ) (hs : s ∈ partitions m 1 (18 - m)) (j : ℕ)
    (hj : j ≤ s.length) (hh : j = 0 ∨ j = s.length ∨ s[j-1]! ≠ s[j]!) :
    shape s j = true := by
  have hc : m = 12 ∨ m = 14 ∨ m = 15 := by omega
  rcases hc with rfl | rfl | rfl
  · exact covers12 s hs j hj hh
  · exact covers14 s hs j hj hh
  · exact covers15 s hs j hj hh

end E19EightLarge

theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H4_R1.H1 :=
  E19EightLarge.conditional E19EightLarge.candidate_cert E19EightLarge.complete_shapes
