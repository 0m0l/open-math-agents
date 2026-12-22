import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1

namespace E19Leaf_H3_H3

open Finset E19H21Shared_H3
open scoped Classical

def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)

def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)

def count12 (mask : Nat) : Nat := mask.bitIndices.length

theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp

theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩

theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 10) :
    encode12 A < 1024 := by
  change encode12 A < 2 ^ 10
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))

theorem decode12_dom {mask : Nat} (hlt : mask < 1024) :
    ∀ x ∈ decode12 mask, x.val < 10 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ x.val)))
  rw [this] at ht; contradiction

theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]

theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq

theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega

theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩

theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h

theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]

theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]

theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]

theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]

def clearBit (x : Nat) : Nat := x &&& (x - 1)

theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
  induction x using Nat.binaryRec with
  | zero => simp [count12, clearBit]
  | bit b x ih =>
    cases b
    · by_cases h : x = 0
      · subst x; simp [count12, clearBit]
      have pred : Nat.bit false x - 1 = Nat.bit true (x - 1) := by change 2 * x - 1 = 2 * (x - 1) + 1; omega
      have eq : clearBit (Nat.bit false x) = Nat.bit false (clearBit x) := by
        simp only [clearBit, pred, Nat.land_bit, Bool.false_and]
      simpa only [eq, count12, Nat.bitIndices_bit_false, List.length_map] using ih
    · have pred : Nat.bit true x - 1 = Nat.bit false x := by change 2 * x + 1 - 1 = 2 * x; omega
      have eq : clearBit (Nat.bit true x) = Nat.bit false x := by
        simp only [clearBit, pred, Nat.land_bit, Bool.true_and, Nat.and_self]
      rw [eq]; simp only [count12, Nat.bitIndices_bit_true, Nat.bitIndices_bit_false,
        List.length_cons, List.length_map, Nat.add_sub_cancel]

theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]

theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega

def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)

def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12

def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)

def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]

theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

def cand3 : List Nat := [7,11,19,35,67,131,259,515,13,21,37,69,133,261,517,25,41,73,137,265,521,49,81,145,273,529,97,161,289,545,193,321,577,385,641,769,14,22,38,70,134,262,518,26,42,74,138,266,522,50,82,146,274,530,98,162,290,546,194,322,578,386,642,770,28,44,76,140,268,524,52,84,148,276,532,100,164,292,548,196,324,580,388,644,772,56,88,152,280,536,104,168,296,552,200,328,584,392,648,776,112,176,304,560,208,336,592,400,656,784,224,352,608,416,672,800,448,704,832,896]
def cand4 : List Nat := [15,23,39,71,135,263,519,27,43,75,139,267,523,51,83,147,275,531,99,163,291,547,195,323,579,387,643,771,29,45,77,141,269,525,53,85,149,277,533,101,165,293,549,197,325,581,389,645,773,57,89,153,281,537,105,169,297,553,201,329,585,393,649,777,113,177,305,561,209,337,593,401,657,785,225,353,609,417,673,801,449,705,833,897,30,46,78,142,270,526,54,86,150,278,534,102,166,294,550,198,326,582,390,646,774,58,90,154,282,538,106,170,298,554,202,330,586,394,650,778,114,178,306,562,210,338,594,402,658,786,226,354,610,418,674,802,450,706,834,898,60,92,156,284,540,108,172,300,556,204,332,588,396,652,780,116,180,308,564,212,340,596,404,660,788,228,356,612,420,676,804,452,708,836,900,120,184,312,568,216,344,600,408,664,792,232,360,616,424,680,808,456,712,840,904,240,368,624,432,688,816,464,720,848,912,480,736,864,928,960]
def cand5 : List Nat := [31,47,79,143,271,527,55,87,151,279,535,103,167,295,551,199,327,583,391,647,775,59,91,155,283,539,107,171,299,555,203,331,587,395,651,779,115,179,307,563,211,339,595,403,659,787,227,355,611,419,675,803,451,707,835,899,61,93,157,285,541,109,173,301,557,205,333,589,397,653,781,117,181,309,565,213,341,597,405,661,789,229,357,613,421,677,805,453,709,837,901,121,185,313,569,217,345,601,409,665,793,233,361,617,425,681,809,457,713,841,905,241,369,625,433,689,817,465,721,849,913,481,737,865,929,961,62,94,158,286,542,110,174,302,558,206,334,590,398,654,782,118,182,310,566,214,342,598,406,662,790,230,358,614,422,678,806,454,710,838,902,122,186,314,570,218,346,602,410,666,794,234,362,618,426,682,810,458,714,842,906,242,370,626,434,690,818,466,722,850,914,482,738,866,930,962,124,188,316,572,220,348,604,412,668,796,236,364,620,428,684,812,460,716,844,908,244,372,628,436,692,820,468,724,852,916,484,740,868,932,964,248,376,632,440,696,824,472,728,856,920,488,744,872,936,968,496,752,880,944,976,992]

def candOfSz : Nat → List Nat
  | 3 => cand3
  | 4 => cand4
  | 5 => cand5
  | _ => []

set_option maxHeartbeats 8000000 in
theorem mem_candOfSz (x s : Nat) (hlt : x < 1024) (hs : s = 3 ∨ s = 4 ∨ s = 5) (hc : count12 x = s) :
    x ∈ candOfSz s := by
  rcases hs with rfl | rfl | rfl
  · have hall : (List.range 1024).all (fun y => !(count12 y == 3) || cand3.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 4) || cand4.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm
  · have hall : (List.range 1024).all (fun y => !(count12 y == 5) || cand5.contains y) = true := by
      decide +kernel
    have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
    simp only [Bool.or_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, ne_eq, List.contains_iff_mem] at hmem
    rcases hmem with hne | hm
    · exact (hne hc).elim
    · exact hm

inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α

def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)

def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15

def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)

def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0)

theorem and_two_pow_ne_zero (x i : Nat) :
    ((x &&& (1 <<< i)) != 0) = x.testBit i := by
  rw [Nat.shiftLeft_eq, one_mul]
  apply Bool.eq_iff_iff.mpr; rw [bne_iff_ne, ne_eq]
  constructor
  · intro hne; by_contra hf; apply hne; apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hik : i = k
    · subst hik; simp [Bool.eq_false_iff.mpr hf]
    · simp [hik]
  · intro ht h0; have := congrArg (fun t => t.testBit i) h0
    simp [Nat.testBit_and, ht] at this

theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]

theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 1024) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 10, x.testBit i = true ∧ pos i = j := by
  have bits (A : Finset (Fin 12)) :
      (A.fold (fun a b : Nat => a ||| b) 0 (fun i : Fin 12 => 2 ^ pos i.val)).testBit j = true ↔
        ∃ i ∈ A, pos i.val = j := by
    induction A using Finset.induction_on with
    | empty => simp
    | @insert a A ha ih =>
      rw [fold_insert ha, Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
      simp
  rw [permuteM, bits]
  constructor
  · rintro ⟨i, hi, h2⟩
    have ht : x.testBit i.val = true := (mem_filter.mp hi).2
    have hlt : i.val < 10 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩

theorem permuteMBits_eq (w x : Nat) (hx : x < 1024) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4)
      (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) x =
      permuteM (posM w) x := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [testBit_permuteM _ _ _ hx]
  simp only [permuteMBits, Nat.testBit_or, Bool.or_eq_true,
    ite_mask_testBit x 0 1 _ j rfl,
    ite_mask_testBit x 1 2 _ j rfl,
    ite_mask_testBit x 2 4 _ j rfl,
    ite_mask_testBit x 3 8 _ j rfl,
    ite_mask_testBit x 4 16 _ j rfl,
    ite_mask_testBit x 5 32 _ j rfl,
    ite_mask_testBit x 6 64 _ j rfl,
    ite_mask_testBit x 7 128 _ j rfl,
    ite_mask_testBit x 8 256 _ j rfl,
    ite_mask_testBit x 9 512 _ j rfl]
  constructor
  · intro h; rcases h with (((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h)
    · exact ⟨0, by decide, h⟩
    · exact ⟨1, by decide, h⟩
    · exact ⟨2, by decide, h⟩
    · exact ⟨3, by decide, h⟩
    · exact ⟨4, by decide, h⟩
    · exact ⟨5, by decide, h⟩
    · exact ⟨6, by decide, h⟩
    · exact ⟨7, by decide, h⟩
    · exact ⟨8, by decide, h⟩
    · exact ⟨9, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]

theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) = 1023) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 10 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 10 → (e i).val < 10) := by
  have hlt_m : ∀ k < 10, posM w k < 10 := by
    intro k hk; by_contra hge
    have hbit : (1023 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 10 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
          (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 10 → Fin 10 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (1023 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with (((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
    · exact ⟨⟨0, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨1, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨2, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨3, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨4, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨5, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨6, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨7, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨8, by decide⟩, Fin.ext hk⟩
    · exact ⟨⟨9, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 10 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 10 <;> by_cases hb : b.val < 10
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 10)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 10; simp [g, hi, f]; exact hlt_m i.val hi

theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 10) (he : ∀ x : Fin 12, x.val < 10 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha10 : a.val < 10 := hdom a (mem_insert_self _ _)
    have hA10 : ∀ x ∈ A, x.val < 10 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha10, ih hA10]

def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _ => true
  | x :: xs, code, c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11 =>
      let d := code &&& 15
      let next := code >>> 4
      match d with
      | 0  => (c0  &&& x) == 0 && checkColorGo12 xs next (c0  ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 1  => (c1  &&& x) == 0 && checkColorGo12 xs next c0 (c1  ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 2  => (c2  &&& x) == 0 && checkColorGo12 xs next c0 c1 (c2  ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11
      | 3  => (c3  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 (c3  ||| x) c4 c5 c6 c7 c8 c9 c10 c11
      | 4  => (c4  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 (c4  ||| x) c5 c6 c7 c8 c9 c10 c11
      | 5  => (c5  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 (c5  ||| x) c6 c7 c8 c9 c10 c11
      | 6  => (c6  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 (c6  ||| x) c7 c8 c9 c10 c11
      | 7  => (c7  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 (c7  ||| x) c8 c9 c10 c11
      | 8  => (c8  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 (c8  ||| x) c9 c10 c11
      | 9  => (c9  &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9  ||| x) c10 c11
      | 10 => (c10 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11
      | _  => (c11 &&& x) == 0 && checkColorGo12 xs next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x)

def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0

def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11

theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]

def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩

theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]

theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all

theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h

theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
    {d : Fin 12}
    (hhead : (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d &&& x) = 0)
    (h1 : ∀ (i : Nat) (hi : i < xs.length),
      ((if colorOf12 next i = d then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 d ||| x
        else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 next i)) &&& xs[i]) = 0)
    (h2 : ∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 next i = colorOf12 next j → (xs[i] &&& xs[j]) = 0) :
    (∀ (i : Nat) (hi : i < (x :: xs).length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
        (if i = 0 then d else colorOf12 next (i - 1)) &&& (x :: xs)[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < (x :: xs).length) (hj : j < (x :: xs).length),
      i < j → (if i = 0 then d else colorOf12 next (i - 1)) = (if j = 0 then d else colorOf12 next (j - 1)) →
      ((x :: xs)[i] &&& (x :: xs)[j]) = 0) := by
  constructor
  · intro i hi
    cases i with
    | zero => simpa using hhead
    | succ i' =>
      have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
      have hspec := h1 i' hi'
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, List.getElem_cons_succ]
      split_ifs at hspec with heq
      · rw [heq]; exact land_or_zero_left hspec
      · exact hspec
  · intro i j hi hj hij hcol
    cases i with
    | zero =>
      cases j with
      | zero => omega
      | succ j' =>
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [↓reduceIte, Nat.succ_ne_zero, Nat.add_sub_cancel] at hcol
        have hspec := h1 j' hj'
        rw [if_pos hcol.symm] at hspec
        simpa [List.getElem_cons_zero, List.getElem_cons_succ] using land_or_zero_right hspec
    | succ i' =>
      cases j with
      | zero => omega
      | succ j' =>
        have hi' : i' < xs.length := Nat.lt_of_succ_lt_succ hi
        have hj' : j' < xs.length := Nat.lt_of_succ_lt_succ hj
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hcol
        simpa [List.getElem_cons_succ] using h2 i' j' hi' hj' (Nat.lt_of_succ_lt_succ hij) hcol

theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
    (h : checkColorGo12 xs code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 = true) :
    (∀ (i : Nat) (hi : i < xs.length),
      (getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 (colorOf12 code i) &&& xs[i]) = 0) ∧
    (∀ (i j : Nat) (hi : i < xs.length) (hj : j < xs.length),
      i < j → colorOf12 code i = colorOf12 code j → (xs[i] &&& xs[j]) = 0) := by
  induction xs generalizing code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 with
  | nil => exact ⟨fun _ hi => by simp at hi, fun _ _ hi => by simp at hi⟩
  | cons x xs ih =>
    have hcol_eq : ∀ i, colorOf12 code i =
        if i = 0 then ⟨min 11 (code &&& 15), by omega⟩ else colorOf12 (code >>> 4) (i - 1) := by
      intro i; cases i with
      | zero => simp [colorOf12]
      | succ k => simp [colorOf12_succ]
    simp only [hcol_eq]
    simp only [checkColorGo12] at h
    split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨0, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd0]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨1, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd1]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨2, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd2]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨3, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd3]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨4, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd4]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨5, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd5]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨6, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd6]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨7, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd7]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨8, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd8]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨9, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd9]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨10, by decide⟩ := by apply Fin.ext; simp_all
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd10]; exact h1 i hi
    · simp only [Bool.and_eq_true, beq_iff_eq] at h
      have ⟨h1, h2⟩ := ih _ _ _ _ _ _ _ _ _ _ _ _ _ h.2
      have hd11 : 11 ≤ code &&& 15 := by
        have haux : ∀ n : Nat, (n = 0 → False) → (n = 1 → False) → (n = 2 → False) → (n = 3 → False) →
            (n = 4 → False) → (n = 5 → False) → (n = 6 → False) → (n = 7 → False) → (n = 8 → False) →
            (n = 9 → False) → (n = 10 → False) → 11 ≤ n := by
          intro n h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
          by_contra hlt; have : n < 11 := by omega
          interval_cases n <;> simp_all
        exact haux (code &&& 15) ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›
      have hd : (⟨min 11 (code &&& 15), by omega⟩ : Fin 12) = ⟨11, by decide⟩ := by
        apply Fin.ext; exact Nat.min_eq_left hd11
      rw [hd]; apply checkColorGo12_step h.1 _ h2; intro i hi; rw [← getAcc12_upd11]; exact h1 i hi

theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hchk : checkColor12 blocks col = true) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 blocks) A → eligible12 (stateOf12 blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  let ms := blocks ++ allPairs12.filter (quickFits blocks)
  have hspec := (checkColorGo12_spec ms col 0 0 0 0 0 0 0 0 0 0 0 0 hchk).2
  have hmem : ∀ A, eligible12 (stateOf12 blocks) A → encode12 A ∈ ms := by
    intro A hA
    rcases hA with hF | ⟨hA2, hfit⟩
    · simp only [stateOf12, Finset.mem_image, List.mem_toFinset] at hF
      obtain ⟨x, hx, rfl⟩ := hF
      rw [encode12_decode12 (hlt x hx)]
      exact List.mem_append_left _ hx
    · obtain ⟨i, j, hij, heq⟩ := (pair12_mask_iff A).mp hA2
      refine List.mem_append_right _ (List.mem_filter.mpr ⟨heq ▸ mem_allPairs12 i j hij, ?_⟩)
      rw [quickFits, List.all_eq_true]
      intro u hu
      rw [clearBit_zero_iff, ← encode12_decode12 (hlt u hu), ← encode12_inter, count12_encode12]
      rw [Finset.inter_comm]
      exact hfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  let c : Finset (Fin 12) → Fin 12 := fun A => colorOf12 col (ms.idxOf (encode12 A))
  refine ⟨c, ?_⟩
  intro A B hA hB hne hmeet heq
  have hmA : encode12 A ∈ ms := hmem A hA
  have hmB : encode12 B ∈ ms := hmem B hB
  let i := ms.idxOf (encode12 A)
  let j := ms.idxOf (encode12 B)
  have hi : i < ms.length := List.idxOf_lt_length_iff.mpr hmA
  have hj : j < ms.length := List.idxOf_lt_length_iff.mpr hmB
  have hgi : ms[i] = encode12 A := List.getElem_idxOf hi
  have hgj : ms[j] = encode12 B := List.getElem_idxOf hj
  have hij : i ≠ j := by
    intro h; apply hne; apply encode12_injective
    have hms : ms[i] = ms[j] := by congr
    exact hgi.symm.trans (hms.trans hgj)
  have hdisj : (encode12 A &&& encode12 B) = 0 := by
    rcases lt_or_gt_of_ne hij with hltij | hgtij
    · rw [← hgi, ← hgj]; exact hspec i j hi hj hltij heq
    · rw [Nat.and_comm, ← hgi, ← hgj]; exact hspec j i hj hi hgtij heq.symm
  exact (inter12_nonzero_iff A B).mpr hmeet hdisj

structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat

def minBlockSize (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => min acc (count12 b)) 5

theorem le_minBlockSize (blocks : List Nat) (k : Nat) (hk : k ≤ 5)
    (hall : ∀ x ∈ blocks, k ≤ count12 x) : k ≤ minBlockSize blocks := by
  have hgen : ∀ (l : List Nat) (init : Nat), k ≤ init →
      (∀ y ∈ l, k ≤ count12 y) → k ≤ l.foldl (fun acc b => min acc (count12 b)) init := by
    intro l
    induction l with
    | nil => intro init hi _; exact hi
    | cons a l ih =>
      intro init hi ha
      exact ih (min init (count12 a)) (le_min hi (ha a (List.mem_cons_self ..)))
        (fun y hy => ha y (List.mem_cons_of_mem _ hy))
  exact hgen blocks 5 hk hall

def exOfSz : Nat → Nat
  | 3 => 2
  | 4 => 5
  | 5 => 9
  | _ => 0

def exOf (b : Nat) : Nat := exOfSz (count12 b)

def sumEx (blocks : List Nat) : Nat :=
  blocks.foldl (fun acc b => acc + exOf b) 0

def unionMask (blocks : List Nat) : Nat :=
  blocks.foldl (· ||| ·) 0

def isStrictlySorted : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && isStrictlySorted (b :: rest)

theorem nodup_of_isStrictlySorted (l : List Nat) (h : isStrictlySorted l = true) : l.Nodup := by
  have hlt : ∀ (l : List Nat), isStrictlySorted l = true → l.Pairwise (· < ·) := by
    intro xs
    induction xs with
    | nil => intro _; exact List.Pairwise.nil
    | cons a rest ih =>
      cases rest with
      | nil => intro _; exact List.pairwise_singleton _ _
      | cons b tl =>
        intro h1
        simp only [isStrictlySorted, Bool.and_eq_true, decide_eq_true_eq] at h1
        have hp := ih h1.2
        refine List.Pairwise.cons ?_ hp
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hytl
        · exact h1.1
        · exact lt_trans h1.1 ((List.pairwise_cons.mp hp).1 y hytl)
  exact (hlt l h).imp (fun hab => ne_of_lt hab)

def degIn (blocks : List Nat) (v : Nat) : Nat :=
  blocks.foldl (fun acc b => if b.testBit v then acc + 1 else acc) 0

def degFits (blocks : List Nat) (b cap : Nat) : Bool :=
  if 10 ≤ cap then true
  else
    (!b.testBit 0 || decide (degIn blocks 0 < cap)) &&
    (!b.testBit 1 || decide (degIn blocks 1 < cap)) &&
    (!b.testBit 2 || decide (degIn blocks 2 < cap)) &&
    (!b.testBit 3 || decide (degIn blocks 3 < cap)) &&
    (!b.testBit 4 || decide (degIn blocks 4 < cap)) &&
    (!b.testBit 5 || decide (degIn blocks 5 < cap)) &&
    (!b.testBit 6 || decide (degIn blocks 6 < cap)) &&
    (!b.testBit 7 || decide (degIn blocks 7 < cap)) &&
    (!b.testBit 8 || decide (degIn blocks 8 < cap)) &&
    (!b.testBit 9 || decide (degIn blocks 9 < cap))

def rowCands (allowSz : List Nat) (degCap : Nat) (blocks : List Nat) : List Nat :=
  let ms := minBlockSize blocks
  let ex := sumEx blocks
  allowSz.flatMap fun s =>
    if s ≤ ms && ex + exOfSz s ≤ 30 then
      (candOfSz s).filter (fun b => quickFits blocks b && degFits blocks b degCap)
    else []

def checkOneExt (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 40
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) |||
            (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9)) == 1023 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false

def checkExts (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt rowsCount tree blocks b code && checkExts rowsCount tree blocks bs cs
  | _, _ => false

theorem checkExts_mem (rowsCount : Nat) (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts rowsCount tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt rowsCount tree blocks b code = true := by
  induction bs generalizing cs with
  | nil => simp at hb
  | cons x xs ih =>
    cases cs with
    | nil => simp [checkExts] at h
    | cons c cs' =>
      simp only [checkExts, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hb with rfl | hmem
      · exact ⟨c, h.1⟩
      · exact ih cs' h.2 hmem

def checkRow (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 1024) &&
  isStrictlySorted r.blocks &&
  (if unionMask r.blocks == 1023 && 4 ≤ r.blocks.length then checkColor12 r.blocks r.col else true) &&
  checkExts rowsCount tree r.blocks (rowCands allowSz degCap r.blocks) r.exts

def checkIdx (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow allowSz degCap rowsCount tree r

def checkRange (allowSz : List Nat) (degCap rowsCount : Nat) (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx allowSz degCap rowsCount tree start && checkRange allowSz degCap rowsCount tree (start + 1) n

theorem checkRange_mem {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {start len idx : Nat}
    (h : checkRange allowSz degCap rowsCount tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx allowSz degCap rowsCount tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)

theorem checkRange_add {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange allowSz degCap rowsCount tree s a = true)
    (hb : checkRange allowSz degCap rowsCount tree s2 b = true) :
    checkRange allowSz degCap rowsCount tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩

theorem sumEx_eq_sum_finset (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096)
    (hsz : ∀ x ∈ blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5) :
    sumEx blocks = ∑ B ∈ stateOf12 blocks, (B.card.choose 2 - 1) := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => acc + exOf b) init = init + (l.map exOf).sum := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih => intro init; simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]; omega
  rw [sumEx, hfold, Nat.zero_add]
  have hcard_eq : ∀ x ∈ blocks, exOf x = (decode12 x).card.choose 2 - 1 := by
    intro x hx
    have hcx : (decode12 x).card = count12 x := by
      rw [← count12_encode12, encode12_decode12 (hlt x hx)]
    rw [hcx, exOf]
    rcases hsz x hx with h | h | h <;> rw [h] <;> decide
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.sum_image hinj]
  have hsum : (blocks.map exOf).sum = ∑ x ∈ blocks.toFinset, exOf x := by
    rw [List.sum_toFinset _ hnd]
  rw [hsum]
  apply Finset.sum_congr rfl
  intro x hx
  exact hcard_eq x (List.mem_toFinset.mp hx)

theorem degIn_eq_card_filter (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) (v : Fin 12) :
    degIn blocks v.val = ((stateOf12 blocks).filter fun B => v ∈ B).card := by
  have hfold : ∀ (l : List Nat) (init : Nat),
      l.foldl (fun acc b => if b.testBit v.val then acc + 1 else acc) init =
        init + (l.filter fun b => b.testBit v.val).length := by
    intro l
    induction l with
    | nil => intro init; simp
    | cons a tl ih =>
      intro init; simp only [List.foldl_cons, List.filter_cons]
      cases h : a.testBit v.val <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons, ih] <;> omega
  rw [degIn, hfold, Nat.zero_add]
  have hfilt_nd : (blocks.filter fun b => b.testBit v.val).Nodup := hnd.filter _
  have hinj : ∀ a ∈ (blocks.filter fun b => b.testBit v.val).toFinset,
      ∀ b ∈ (blocks.filter fun b => b.testBit v.val).toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_filter.mp (List.mem_toFinset.mp ha)).1
    have hb' := hlt b (List.mem_filter.mp (List.mem_toFinset.mp hb)).1
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  have hset : (stateOf12 blocks).filter (fun B => v ∈ B) =
      ((blocks.filter fun b => b.testBit v.val).toFinset).image decode12 := by
    ext B
    simp only [stateOf12, Finset.mem_filter, Finset.mem_image, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hv⟩
      exact ⟨x, ⟨hx, (Finset.mem_filter.mp hv).2⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hbit⟩, rfl⟩
      exact ⟨⟨x, hx, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbit⟩⟩
  rw [hset, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hfilt_nd]

theorem unionMask_eq_1023_of_card_10 (blocks : List Nat)
    (hlt : ∀ x ∈ blocks, x < 1024)
    (hcard : ((stateOf12 blocks).biUnion id).card = 10) :
    unionMask blocks = 1023 := by
  have hfold : ∀ (l : List Nat) (init j : Nat),
      (l.foldl (· ||| ·) init).testBit j = true ↔ init.testBit j = true ∨ ∃ x ∈ l, x.testBit j = true := by
    intro l
    induction l with
    | nil => intro init j; simp
    | cons a tl ih =>
      intro init j
      simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨x, hx, hxbit⟩)
        · exact Or.inl h
        · exact Or.inr ⟨a, Or.inl rfl, h⟩
        · exact Or.inr ⟨x, Or.inr hx, hxbit⟩
      · rintro (h | ⟨x, rfl | hx, hxbit⟩)
        · exact Or.inl (Or.inl h)
        · exact Or.inl (Or.inr hxbit)
        · exact Or.inr ⟨x, hx, hxbit⟩
  have hsub : (stateOf12 blocks).biUnion id ⊆ Finset.univ.filter (fun i : Fin 12 => i.val < 10) := by
    intro v hv
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hv
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, decode12_dom (hlt x (List.mem_toFinset.mp hx)) v hvB⟩
  have hpref_card : (Finset.univ.filter (fun i : Fin 12 => i.val < 10)).card = 10 := by decide
  have heq_set : (stateOf12 blocks).biUnion id = Finset.univ.filter (fun i : Fin 12 => i.val < 10) :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hpref_card, hcard])
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [unionMask, hfold, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or]
  by_cases hj : j < 10
  · have h1023 : (1023 : Nat).testBit j = true := by interval_cases j <;> rfl
    rw [h1023]; simp only [iff_true]
    have hmem : (⟨j, by omega⟩ : Fin 12) ∈ (stateOf12 blocks).biUnion id := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
    obtain ⟨B, hB, hvB⟩ := Finset.mem_biUnion.mp hmem
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
    exact ⟨x, List.mem_toFinset.mp hx, (Finset.mem_filter.mp hvB).2⟩
  · have h1023 : (1023 : Nat).testBit j = false :=
      Nat.testBit_lt_two_pow ((by decide : 1023 < 2 ^ 10).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j)))
    rw [h1023]; simp only [Bool.false_eq_true, iff_false, not_exists, not_and]
    intro x hx
    have hlt_x : x < 2 ^ j := (hlt x hx).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 10 ≤ j))
    rw [Nat.testBit_lt_two_pow hlt_x]; decide

theorem length_eq_card_stateOf12 (blocks : List Nat) (hnd : blocks.Nodup)
    (hlt : ∀ x ∈ blocks, x < 4096) :
    blocks.length = (stateOf12 blocks).card := by
  have hinj : ∀ a ∈ blocks.toFinset, ∀ b ∈ blocks.toFinset, decode12 a = decode12 b → a = b := by
    intro a ha b hb heq
    have ha' := hlt a (List.mem_toFinset.mp ha)
    have hb' := hlt b (List.mem_toFinset.mp hb)
    rw [← encode12_decode12 ha', ← encode12_decode12 hb', heq]
  rw [stateOf12, Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hnd]

theorem get?_some_of_lt {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩

theorem row_colored {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (hw10 : ((stateOf12 row.blocks).biUnion id).card = 10)
    (hm4 : 4 ≤ (stateOf12 row.blocks).card) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  have hlt1024 : ∀ x ∈ row.blocks, x < 1024 := h.1.1.1
  have hlt4096 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hlt1024 x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks h.1.1.2
  have hu : unionMask row.blocks = 1023 := unionMask_eq_1023_of_card_10 row.blocks hlt1024 hw10
  have hlen : 4 ≤ row.blocks.length := by rw [length_eq_card_stateOf12 row.blocks hnd hlt4096]; exact hm4
  have hcol_chk : checkColor12 row.blocks row.col = true := by
    have hcond := h.1.2
    rw [if_pos (by simp [hu, hlen])] at hcond
    exact hcond
  exact coloring_of_checkColor12 row.blocks row.col hlt4096 hcol_chk

theorem step_of_checked {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 5)
    (hBallow : B.card ∈ allowSz)
    (hBdom : ∀ x ∈ B, x.val < 10)
    (hBmin : ∀ U ∈ stateOf12 row.blocks, B.card ≤ U.card)
    (hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1)
    (hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30)
    (hBdeg : 10 ≤ degCap ∨ ∀ v ∈ B, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (e x).val < 10) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 1024 := hrow.1.1.1
  have hblks_lt4 : ∀ x ∈ row.blocks, x < 4096 := fun x hx => lt_trans (hblks_lt x hx) (by decide : 1024 < 4096)
  have hnd : row.blocks.Nodup := nodup_of_isStrictlySorted row.blocks hrow.1.1.2
  have hbm_lt : encode12 B < 1024 := encode12_lt_of_dom hBdom
  have hBsz345 : B.card = 3 ∨ B.card = 4 ∨ B.card = 5 := by omega
  have hb_in_cand : encode12 B ∈ candOfSz B.card :=
    mem_candOfSz (encode12 B) B.card hbm_lt hBsz345 (count12_encode12 B)
  have hb_le_min : B.card ≤ minBlockSize row.blocks := by
    apply le_minBlockSize row.blocks B.card hBmax
    intro u hu
    have hu_lt := hblks_lt4 u hu
    have hmemU : decode12 u ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩
    have hc := hBmin (decode12 u) hmemU
    rw [← count12_encode12 (decode12 u), encode12_decode12 hu_lt] at hc
    exact hc
  have hu_sz345 : ∀ x ∈ row.blocks, count12 x = 3 ∨ count12 x = 4 ∨ count12 x = 5 := by
    intro x hx
    have hmemU : decode12 x ∈ stateOf12 row.blocks :=
      Finset.mem_image.mpr ⟨x, List.mem_toFinset.mpr hx, rfl⟩
    have ⟨h3, h5⟩ := hU35 (decode12 x) hmemU
    have hcx : (decode12 x).card = count12 x := by rw [← count12_encode12, encode12_decode12 (hblks_lt4 x hx)]
    omega
  have hex_eq : sumEx row.blocks = ∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1) :=
    sumEx_eq_sum_finset row.blocks hnd hblks_lt4 hu_sz345
  have hexB_eq : exOfSz B.card = B.card.choose 2 - 1 := by
    rcases hBsz345 with h | h | h <;> rw [h] <;> decide
  have hex_le30 : sumEx row.blocks + exOfSz B.card ≤ 30 := by rw [hex_eq, hexB_eq]; exact hBex
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := hblks_lt4 u hu
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12, Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hb_dfits : degFits row.blocks (encode12 B) degCap = true := by
    unfold degFits
    rcases hBdeg with hcap10 | hdeg_lt
    · rw [if_pos hcap10]
    · split_ifs
      · rfl
      · have hbit_ok : ∀ (v : Nat) (hv : v < 10),
            (!(encode12 B).testBit v || decide (degIn row.blocks v < degCap)) = true := by
          intro v hv
          by_cases htv : (encode12 B).testBit v = true
          · simp only [htv, Bool.not_true, Bool.false_or, decide_eq_true_eq]
            have hvB : (⟨v, by omega⟩ : Fin 12) ∈ B := (testBit_encode12 B ⟨v, by omega⟩).mp htv
            have hdeq := degIn_eq_card_filter row.blocks hnd hblks_lt4 ⟨v, by omega⟩
            rw [hdeq]; exact hdeg_lt ⟨v, by omega⟩ hvB
          · have htf : (encode12 B).testBit v = false := Bool.eq_false_iff.mpr htv
            simp [htf]
        simp only [Bool.and_eq_true]
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hbit_ok 0 (by decide), hbit_ok 1 (by decide)⟩, hbit_ok 2 (by decide)⟩,
          hbit_ok 3 (by decide)⟩, hbit_ok 4 (by decide)⟩, hbit_ok 5 (by decide)⟩,
          hbit_ok 6 (by decide)⟩, hbit_ok 7 (by decide)⟩, hbit_ok 8 (by decide)⟩, hbit_ok 9 (by decide)⟩
  have hb_rc : encode12 B ∈ rowCands allowSz degCap row.blocks := by
    unfold rowCands
    rw [List.mem_flatMap]
    refine ⟨B.card, hBallow, ?_⟩
    rw [if_pos (by simp [hb_le_min, hex_le30])]
    exact List.mem_filter.mpr ⟨hb_in_cand, by simp [hb_qfits, hb_dfits]⟩
  obtain ⟨code, hcode⟩ := checkExts_mem rowsCount tree row.blocks (rowCands allowSz degCap row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 40) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 40) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 1024 := hdst_row.1.1.1
        refine ⟨code >>> 40, hdest_lt, dst, hgd, e, he_dom, ?_⟩
        ext X
        simp only [stateOf12, Finset.mem_image, List.mem_toFinset, Finset.mem_insert]
        constructor
        · rintro ⟨y, hy_dst, rfl⟩
          have hy_img := hcode.2 y hy_dst
          obtain ⟨u, hu_cons, huy⟩ := List.mem_map.mp hy_img
          rcases List.mem_cons.mp hu_cons with rfl | hu_row
          · refine ⟨B, Or.inl rfl, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom B e (posM code) hBdom he_pos,
              ← permuteMBits_eq code (encode12 B) hbm_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 1024 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 1024 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 1024 < 4096))]
      · contradiction
  · contradiction

theorem reaches_descending_from_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hJ0_ge : ∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J, B.card ≤ 5)
    (hallow : ∀ B ∈ J \ J0, B.card ∈ allowSz)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 10)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1)
    (hsumEx : ∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      (∀ B ∈ J \ J0, ∀ U ∈ J0, B.card ≤ U.card) →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J, B.card ≤ 5) →
      (∀ B ∈ J \ J0, B.card ∈ allowSz) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 10) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      (∑ B ∈ J, (B.card.choose 2 - 1) ≤ 30) →
      (10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 10 → (g x).val < 10) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hJ0_ge hlarge hmax hallow hdom hlin hsumEx hdeg
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _ _ _ _
    have hJe : J = J0 := by
      apply Finset.Subset.antisymm _ hsub
      intro x hx; by_contra hx0
      have : 0 < (J \ J0).card := Finset.card_pos.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hx0⟩⟩
      omega
    obtain ⟨r0, hr0⟩ := get?_some_of_lt hall hinit_lt
    have hr0b : r0.blocks = seedBlocks := by
      simp only [hr0, Option.map_some, Option.some.injEq] at hinit_get; exact hinit_get
    refine ⟨initIdx, hinit_lt, r0, hr0, Equiv.refl _, fun _ hx => hx, ?_⟩
    rw [hr0b, hseed_eq, hJe]; ext X; simp
  | succ k ih =>
    intro J hk hsub hge hlarge hmax hallow hdom hlin hsumEx hdeg
    have hne_sd : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hBsd, hBmin_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne_sd
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hBsd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hBsd).2
    let J' := J.erase B
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    have hJ0_sub' : J0 ⊆ J' := fun U hU => Finset.mem_erase.mpr ⟨fun h => hBJ0 (h ▸ hU), hsub hU⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext X; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by
      rw [hsd_eq, Finset.card_erase_of_mem hBsd, hk]; omega
    have hsumEx' : ∑ U ∈ J', (U.card.choose 2 - 1) ≤ 30 :=
      (Finset.sum_le_sum_of_subset hJ'_sub).trans hsumEx
    have hdeg' : 10 ≤ degCap ∨ ∀ v : Fin 12, (J'.filter fun U => v ∈ U).card ≤ degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · exact Or.inr fun v => (Finset.card_le_card (Finset.filter_subset_filter _ hJ'_sub)).trans (hd v)
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ := ih J' hk' hJ0_sub'
      (fun X hX U hU => hge X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩) U hU)
      (fun X hX => hlarge X (hJ'_sub hX))
      (fun X hX => hmax X (hJ'_sub hX))
      (fun X hX => hallow X (Finset.mem_sdiff.mpr ⟨hJ'_sub (Finset.mem_sdiff.mp hX).1, (Finset.mem_sdiff.mp hX).2⟩))
      (fun X hX => hdom X (hJ'_sub hX))
      (fun X hX Y hY hne => hlin X (hJ'_sub hX) Y (hJ'_sub hY) hne)
      hsumEx' hdeg'
    let Bg := B.map g.toEmbedding
    have hBg_card : Bg.card = B.card := Finset.card_map _
    have hBg3 : 3 ≤ Bg.card := by rw [hBg_card]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 5 := by rw [hBg_card]; exact hmax B hBJ
    have hBgallow : Bg.card ∈ allowSz := by rw [hBg_card]; exact hallow B hBsd
    have hBgdom : ∀ x ∈ Bg, x.val < 10 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hBgmin : ∀ U ∈ stateOf12 row.blocks, Bg.card ≤ U.card := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [hBg_card, Finset.card_map]
      by_cases hAJ0 : A ∈ J0
      · exact hge B hBsd A hAJ0
      · exact hBmin_sd A (Finset.mem_sdiff.mpr ⟨hJ'_sub hAJ', hAJ0⟩)
    have hU35 : ∀ U ∈ stateOf12 row.blocks, 3 ≤ U.card ∧ U.card ≤ 5 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      rw [Finset.card_map]; exact ⟨hlarge A (hJ'_sub hAJ'), hmax A (hJ'_sub hAJ')⟩
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    have hBex : (∑ U ∈ stateOf12 row.blocks, (U.card.choose 2 - 1)) + (Bg.card.choose 2 - 1) ≤ 30 := by
      rw [hstate, Finset.sum_image (fun A _ C _ h => Finset.map_injective g.toEmbedding h)]
      have hcongr : ∑ A ∈ J', ((A.map g.toEmbedding).card.choose 2 - 1) = ∑ A ∈ J', (A.card.choose 2 - 1) := by
        apply Finset.sum_congr rfl; intro A _; rw [Finset.card_map]
      rw [hcongr, hBg_card]
      have hadd := Finset.add_sum_erase J (fun A => A.card.choose 2 - 1) hBJ
      change (∑ A ∈ J.erase B, (A.card.choose 2 - 1)) + (B.card.choose 2 - 1) ≤ 30
      omega
    have hBdeg : 10 ≤ degCap ∨ ∀ v ∈ Bg, ((stateOf12 row.blocks).filter fun U => v ∈ U).card < degCap := by
      rcases hdeg with h10 | hd
      · exact Or.inl h10
      · right; intro v hv
        obtain ⟨a, haB, rfl⟩ := Finset.mem_map.mp hv
        have heq_f : (stateOf12 row.blocks).filter (fun U => g a ∈ U) =
            (J'.filter fun A => a ∈ A).image (Finset.map g.toEmbedding) := by
          ext U; rw [hstate]
          simp only [Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨A, hAJ', rfl⟩, hga⟩
            refine ⟨A, ⟨hAJ', ?_⟩, rfl⟩
            obtain ⟨b, hbA, hgb⟩ := Finset.mem_map.mp hga
            exact (g.injective hgb) ▸ hbA
          · rintro ⟨A, ⟨hAJ', haA⟩, rfl⟩
            exact ⟨⟨A, hAJ', rfl⟩, Finset.mem_map.mpr ⟨a, haA, rfl⟩⟩
        simp only [Equiv.coe_toEmbedding]
        rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]
        have hlt_card : (J'.filter fun A => a ∈ A).card < (J.filter fun A => a ∈ A).card := by
          have hmem : B ∈ J.filter (fun A => a ∈ A) := Finset.mem_filter.mpr ⟨hBJ, haB⟩
          have hsub_er : J'.filter (fun A => a ∈ A) = (J.filter fun A => a ∈ A).erase B := by
            ext A; simp only [J', Finset.mem_filter, Finset.mem_erase]; tauto
          rw [hsub_er, Finset.card_erase_of_mem hmem]
          have hpos : 0 < (J.filter fun A => a ∈ A).card := Finset.card_pos.mpr ⟨B, hmem⟩
          omega
        exact lt_of_lt_of_le hlt_card (hd a)
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgallow hBgdom hBgmin hU35 hBgfit hBex hBdeg
    refine ⟨dest, hdest, dst, hdst, g.trans e, fun x hx => he_dom (g x) (hg_dom x hx), ?_⟩
    rw [hdst_state, hstate]
    ext X
    simp only [Finset.mem_image, Finset.mem_insert]
    constructor
    · rintro ⟨Y, rfl | ⟨A, hAJ', rfl⟩, rfl⟩
      · refine ⟨B, hBJ, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
      · refine ⟨A, hJ'_sub hAJ', ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩, fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩⟩
    · rintro ⟨A, hAJ, rfl⟩
      by_cases hAB : A = B
      · subst hAB; refine ⟨Bg, Or.inl rfl, ?_⟩
        ext z; simp only [Bg, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩
      · refine ⟨A.map g.toEmbedding, Or.inr ⟨A, Finset.mem_erase.mpr ⟨hAB, hAJ⟩, rfl⟩, ?_⟩
        ext z; simp only [Finset.mem_map, Equiv.coe_toEmbedding, Equiv.trans_apply]
        exact ⟨fun ⟨y, ⟨a, ha, hga⟩, hy⟩ => ⟨a, ha, by rw [hga]; exact hy⟩, fun ⟨a, ha, hy⟩ => ⟨g a, ⟨a, ha, rfl⟩, hy⟩⟩

theorem pullback_coloring_12 (L : Finset (Finset (Fin 12))) (e : Fin 12 ≃ Fin 12)
    (hc : ∃ c : ↑(L.image (Finset.map e.toEmbedding)) → Fin 12,
      ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun A => c ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩, fun A B hne hmeet => ?_⟩
  refine hc ⟨A.1.map e.toEmbedding, Finset.mem_image_of_mem _ A.2⟩
    ⟨B.1.map e.toEmbedding, Finset.mem_image_of_mem _ B.2⟩
    (fun h => hne (Subtype.ext (Finset.map_injective e.toEmbedding (Subtype.mk.inj h)))) ?_
  rw [← Finset.map_inter]; exact hmeet.map


theorem map_triple_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c : Fin 12) (ia ib ic mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic)
    (h10 : ia < 10 ∧ ib < 10 ∧ ic < 10) :
    ({a, b, c} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl ha.symm)
    · exact Or.inl (Or.inr hb.symm)
    · exact Or.inr hc.symm
  · rintro ((h | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr rfl), Fin.ext (hc.trans h)⟩

theorem map_quad_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d : Fin 12) (ia ib ic id mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id) :
    ({a, b, c, d} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl ha.symm))
    · exact Or.inl (Or.inl (Or.inr hb.symm))
    · exact Or.inl (Or.inr hc.symm)
    · exact Or.inr hd.symm
  · rintro (((h | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), Fin.ext (hd.trans h)⟩

theorem map_pent_eq_decode12 (e : Fin 12 ≃ Fin 12) (a b c d f : Fin 12) (ia ib ic id i_f mask : Nat)
    (ha : (e a).val = ia) (hb : (e b).val = ib) (hc : (e c).val = ic) (hd : (e d).val = id) (hf : (e f).val = i_f)
    (hm : mask = 2 ^ ia ||| 2 ^ ib ||| 2 ^ ic ||| 2 ^ id ||| 2 ^ i_f) :
    ({a, b, c, d, f} : Finset (Fin 12)).map e.toEmbedding = decode12 mask := by
  ext x
  simp only [decode12, Finset.mem_map, Finset.mem_insert, Finset.mem_singleton,
    Finset.mem_filter, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
  rw [hm, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or,
    Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow, Nat.testBit_two_pow,
    decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨y, rfl | rfl | rfl | rfl | rfl, rfl⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl ha.symm)))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hb.symm)))
    · exact Or.inl (Or.inl (Or.inr hc.symm))
    · exact Or.inl (Or.inr hd.symm)
    · exact Or.inr hf.symm
  · rintro ((((h | h) | h) | h) | h)
    · exact ⟨a, Or.inl rfl, Fin.ext (ha.trans h)⟩
    · exact ⟨b, Or.inr (Or.inl rfl), Fin.ext (hb.trans h)⟩
    · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), Fin.ext (hc.trans h)⟩
    · exact ⟨d, Or.inr (Or.inr (Or.inr (Or.inl rfl))), Fin.ext (hd.trans h)⟩
    · exact ⟨f, Or.inr (Or.inr (Or.inr (Or.inr rfl))), Fin.ext (hf.trans h)⟩


/-- Finish coloring `L` once `L'` (`L` mapped by `e`) contains seed `J0 = stateOf12 seedBlocks`
and all hypotheses of `reaches_descending_from_seed` hold. -/
theorem close_of_seed {allowSz : List Nat} {degCap rowsCount : Nat} {tree : BTree Row}
    (hall : ∀ idx < rowsCount, checkIdx allowSz degCap rowsCount tree idx = true)
    (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hcov : ∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hle5 : ∀ b ∈ L, b.card ≤ 5)
    (hLcard : 36 ≤ L.card)
    (hm4 : 4 ≤ (L.filter fun b => 3 ≤ b.card).card)
    (hw10 : ((L.filter fun b => 3 ≤ b.card).biUnion id).card = 10)
    (e : Fin 12 ≃ Fin 12)
    (he_dom : ∀ x ∈ (L.filter fun b => 3 ≤ b.card).biUnion id, (e x).val < 10)
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hseed_sub : stateOf12 seedBlocks ⊆ (L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card)
    (hseed_ge : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      ∀ U ∈ stateOf12 seedBlocks, B.card ≤ U.card)
    (hallow : ∀ B ∈ ((L.image (Finset.map e.toEmbedding)).filter fun b => 3 ≤ b.card) \ stateOf12 seedBlocks,
      B.card ∈ allowSz)
    (hdeg : 10 ≤ degCap ∨ ∀ v : Fin 12, ((L.filter fun b => 3 ≤ b.card).filter fun U => v ∈ U).card ≤ degCap) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  refine pullback_coloring_12 L e ?_
  let L' := L.image (Finset.map e.toEmbedding)
  let J := L'.filter fun b => 3 ≤ b.card
  have hL'_lin : ∀ a ∈ L', ∀ b ∈ L', a ≠ b → (a ∩ b).card ≤ 1 := by
    intro a ha b hb hne
    obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    have hne₀ : a₀ ≠ b₀ := fun h => hne (by subst h; rfl)
    rw [← Finset.map_inter, Finset.card_map]; exact hlin a₀ ha₀ b₀ hb₀ hne₀
  have hL'_size : ∀ a ∈ L', 2 ≤ a.card := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hsize a₀ ha₀
  have hL'_le5 : ∀ a ∈ L', a.card ≤ 5 := by
    intro a ha; obtain ⟨a₀, ha₀, rfl⟩ := Finset.mem_image.mp ha; simpa using hle5 a₀ ha₀
  have hJ_eq : J = (L.filter fun b => 3 ≤ b.card).image (Finset.map e.toEmbedding) := by
    ext B; simp only [J, L', Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨⟨a, haL, rfl⟩, h3⟩; exact ⟨a, ⟨haL, by simpa using h3⟩, rfl⟩
    · rintro ⟨a, ⟨haL, h3⟩, rfl⟩; exact ⟨⟨a, haL, rfl⟩, by simpa using h3⟩
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_max : ∀ b ∈ J, b.card ≤ 5 := fun b hb => hL'_le5 b (Finset.mem_filter.mp hb).1
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 10 := by
    intro b hb x hx; rw [hJ_eq] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨x₀, hx₀, rfl⟩ := Finset.mem_map.mp hx
    exact he_dom x₀ (Finset.mem_biUnion.mpr ⟨b₀, hb₀, hx₀⟩)
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hL'_lin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_ex : ∑ b ∈ J, (b.card.choose 2 - 1) ≤ 30 := by
    rw [hJ_eq, Finset.sum_image (fun a _ b _ h => Finset.map_injective e.toEmbedding h)]
    have hcongr : ∑ a ∈ L.filter (fun b => 3 ≤ b.card), ((a.map e.toEmbedding).card.choose 2 - 1) =
        ∑ a ∈ L.filter (fun b => 3 ≤ b.card), (a.card.choose 2 - 1) :=
      Finset.sum_congr rfl (fun a _ => by rw [Finset.card_map])
    rw [hcongr]; exact sum_ex_le_30 L hsize hlin hcov hLcard
  have hJ_deg : 10 ≤ degCap ∨ ∀ v : Fin 12, (J.filter fun U => v ∈ U).card ≤ degCap := by
    rcases hdeg with h10 | hd
    · exact Or.inl h10
    · right; intro v
      have heq_f : J.filter (fun U => v ∈ U) =
          ((L.filter fun b => 3 ≤ b.card).filter fun a => e.symm v ∈ a).image (Finset.map e.toEmbedding) := by
        ext U; rw [hJ_eq]; simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩, hv⟩
          obtain ⟨x, hxa, hxe⟩ := Finset.mem_map.mp hv
          have hx : x = e.symm v := by rw [← hxe]; simp
          exact ⟨a, ⟨ha, hx ▸ hxa⟩, rfl⟩
        · rintro ⟨a, ⟨ha, hxa⟩, rfl⟩
          exact ⟨⟨a, ha, rfl⟩, Finset.mem_map.mpr ⟨e.symm v, hxa, by simp⟩⟩
      rw [heq_f, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
      exact hd (e.symm v)
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed hinit_lt hinit_get hall J (stateOf12 seedBlocks)
      hseed_sub rfl hseed_ge hJ_large hJ_max hallow hJ_dom hJ_lin hJ_ex hJ_deg
  have hrow_card : 4 ≤ (stateOf12 row.blocks).card := by
    rw [hstate, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding),
      hJ_eq, Finset.card_image_of_injective _ (Finset.map_injective e.toEmbedding)]
    exact hm4
  have hrow_w10 : ((stateOf12 row.blocks).biUnion id).card = 10 := by
    have hbi_map : ∀ (S : Finset (Finset (Fin 12))) (φ : Fin 12 ≃ Fin 12),
        (S.image (Finset.map φ.toEmbedding)).biUnion id = (S.biUnion id).map φ.toEmbedding := by
      intro S φ; ext y; simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_map, id_eq]
      constructor
      · rintro ⟨_, ⟨A, hA, rfl⟩, hy⟩
        obtain ⟨x, hxA, rfl⟩ := Finset.mem_map.mp hy
        exact ⟨x, ⟨A, hA, hxA⟩, rfl⟩
      · rintro ⟨x, ⟨A, hA, hxA⟩, rfl⟩
        exact ⟨A.map φ.toEmbedding, ⟨A, hA, rfl⟩, Finset.mem_map.mpr ⟨x, hxA, rfl⟩⟩
    rw [hstate, hbi_map, Finset.card_map, hJ_eq, hbi_map, Finset.card_map]
    exact hw10
  obtain ⟨c, hc⟩ := row_colored hall hidx hget hrow_w10 hrow_card
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hL'_size A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin A.val A.property V hVL' hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hL'_size B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL' : V ∈ L' := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hL'_lin B.val B.property V hVL' hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map



private def rowsCount : Nat := 935

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15],0,[0x19876543210,0x19875643210,0x19857643210,0x19587643210,0x15987643210,0x19875463210,0x19857463210,0x19587463210,0x15987463210,0x19854763210,0x19584763210,0x15984763210,0x19548763210,0x15948763210,0x15498763210,0x19876543201,0x19875643201,0x19857643201,0x19587643201,0x15987643201,0x19875463201,0x19857463201,0x19587463201,0x15987463201,0x19854763201,0x19584763201,0x15984763201,0x19548763201,0x15948763201,0x15498763201,0x19876543021,0x19875643021,0x19857643021,0x19587643021,0x15987643021,0x19875463021,0x19857463021,0x19587463021,0x15987463021,0x19854763021,0x19584763021,0x15984763021,0x19548763021,0x15948763021,0x15498763021,0x19876540321,0x19875640321,0x19857640321,0x19587640321,0x15987640321,0x19875460321,0x19857460321,0x19587460321,0x15987460321,0x19854760321,0x19584760321,0x15984760321,0x19548760321,0x15948760321,0x15498760321,0x29876543210,0x29867543210,0x29687543210,0x26987543210,0x29865743210,0x29685743210,0x26985743210,0x29658743210,0x26958743210,0x26598743210,0x29865473210,0x29685473210,0x26985473210,0x29658473210,0x26958473210,0x26598473210,0x29654873210,0x26954873210,0x26594873210,0x26549873210]⟩) (.leaf ⟨[15,82,97,148,304,385,552],0x21a393a819b469855b7826754b7653476524365430012201,[0x31c8947653201,0x3469487563210,0x2ba9584763120,0x31a7984653021,0x3018479652031,0x2949854761320,0x29a9584761320,0x3519864753210,0x3539786453210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,324],0,[0x2379876543210,0x2389876543210,0x2399876543210,0x23a9876543210]⟩) (.leaf ⟨[15,52,161,194,280,321,530,608],0x561a8b47029a3798658143653726547254651403321210,[0x3749547863120,0x38e5947683012,0x39b6598743012,0x3925948671302,0x39f9856743210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,276,552],0x4a90a3824991283582725671375643076546715047654011032,[0x10a9876543210,0x1209786543201,0x12b7986452301,0x12b9768543201,0x1207968452301,0x1647698543201,0x13a9876543120,0x1667896543120,0x18c7968453120,0x13a8967451320,0x18c9786541320,0x1668769451320,0x19a9876543210,0x19a8967452310,0x19b8796543210,0x19b7869452310]⟩) (.leaf ⟨[15,49,84,146,193,290,552,832],0x3a79a19592840747861347652873655643651202142130,[0x3689857643120,0x36b8957643120,0x37b9748652301]⟩)) (.node (.leaf ⟨[15,50,81,100,152,289,704],0x142b9a23ba68957978063754248376576214531650411230,[0x2739876543210,0x2779786453210,0x27c9876543120,0x27e9786453120,0x3079786541320]⟩) (.leaf ⟨[15,81,98,148,161,274,296,580,896],0x3bbaa219479187865837654275456246543102003321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,148,352],0,[0x7a9865743210,0x887985643210,0x8a9857643120,0x8b8957643120,0xad9786543210,0x7a9867543201,0x887986543201,0x8a9856743102,0x8b8956743102,0xad9785643201,0x898976543021,0x898975643012,0xae9786543021,0xd29867542130,0xd68976543210,0xd29865742103,0xd68975643201,0xd79857643021,0xd88957643021,0xdb9786543210,0xdd9876543210,0xdd9875643201,0xde9876543210]⟩) (.leaf ⟨[15,52,81,98,146,161,448,776],0x342ba5993761878a045924364823161756726510432150,[]⟩)) (.node (.leaf ⟨[15,50,97,148,194,273,800],0xb1a7403954083276a85791287654327654564165340221130,[0x2a49784653210,0x2a79875643201,0x2b49784652310,0x2b89875643201,0x2af9658743201,0x2b19857643201]⟩) (.leaf ⟨[15,82,97,176,292,392,529,704],0x2ab3039a85946167728654417635871653654243120120,[0x3995496873201]⟩))) (.node (.node (.leaf ⟨[15,50,97,208,276,641],0x102a093a8497b94b76b858b3126547645132765436543120210,[0x16f9784653201,0x1527984653201,0x1c49658743201,0x1c57698543201,0x16a8957463021,0x16c6987453120,0x1747984653120,0x1b08957461320,0x1ee9687452310,0x1b26987452310,0x1fd9784652310,0x1cf7984652310,0x20e9658742130,0x20f7698543210,0x2109867453210,0x2119786453210,0x2139875643210]⟩) (.leaf ⟨[15,84,97,145,168,274,546,772],0x5ba09915323874386673484126512757065460542102103,[0x3769684752031,0x3725894670132,0x3949865743210,0x3958965473210]⟩)) (.leaf ⟨[15,49,82,164,193,352,400],0,[0x2fb9875643210,0x2fb9857463120,0x3339876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,321],0,[0x649867543201,0x649685743210,0x657986543210,0x669875463210,0x679687453210,0x688976453201,0x679864753201,0x688794653210,0x699876543210,0x6a9876543201,0x6a9785643210,0x649867542301,0x649685742310,0x657986542310,0x669875462310,0x679687452310,0x688976452301,0x679864752301,0x688794652310,0x699876542310,0x6a9876542301,0x6a9785642310,0x6b9876543210,0x6c9876543201,0x6c9785643210,0x6d9875463210,0x6e9786453210,0x6e9874653201,0x6f9876543210]⟩) (.leaf ⟨[15,49,82,148,352,672,776],0x3ab4598a1869867052375641276458563147652431203210,[0x3099865743210,0x3316895743210,0x3318659743120,0x3329658743102,0x3326985743012,0x34e9865740213]⟩)) (.node (.leaf ⟨[15,49,82,148,193,290,552],0x3b1a2360989b254a262947746315087435876516500141032,[0x2589875643210,0x25d8975643120,0x26b9876543201,0x2719784652301,0x27a9857642310,0x27f9876543210,0x2809867543210]⟩) (.leaf ⟨[15,81,148,162,289,328,530,608],0x1bba49287a957358062176548751243654653402321310,[0x3855496873120,0x39b6948751302,0x3a39876543210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,352,656],0x3b257a0168467451203768b529a9a42b3766b394a195890ab80,[0x1149875643210,0x1567985643210,0x1569758463210,0x1799876543210,0x1c19875643210,0x1d38976543210,0x1d39867453210,0x1dd9876543210,0x1c19875642310,0x1d38976542310,0x1d39867452310,0x1dd9876542310]⟩) (.leaf ⟨[15,52,82,97,145,290,392,704],0x433a9a4276918759708264531827657653651401223140,[0x36b9687453201]⟩)) (.node (.leaf ⟨[15,50,81,100,152,385,800],0x3ba2ba491570863796513846557136428765465240122310,[0x26e9865742301,0x2729784653201,0x2df8974653201,0x30b8957642301,0x3149857642130,0x2499784650231,0x2958975640321,0x3259865741320]⟩) (.leaf ⟨[15,50,81,161,324,400,608,648,770],0x6a86ab137342582b2765145169791482745b900a8ba0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,162,193,276],0,[0x1009875463210,0x1079876543201,0x1079875643210,0x1089857643210,0x1039875462310,0x1099687543201,0x10a9876543201,0x1099685743210,0x10a9875643210,0x10b9857643210,0x10c9857643210,0x10d9876543210,0x10e9876543210,0x10f9876543210,0x1109876543201,0x1109875643210,0x1119857643210]⟩) (.leaf ⟨[15,52,82,97,145,290,644,832],0x24ba837356517079649281476548526735165301224130,[0x36b9867543210]⟩)) (.node (.leaf ⟨[15,50,84,97,145,392,770],0x13a29b4908672a28539624734165407651876565031014302,[0x23c9867543120,0x25d9687453021,0x25e7986453021,0x26b8956743021,0x2be7986452310,0x2e18975642310,0x2e49867543210,0x2e59865743210]⟩) (.leaf ⟨[15,49,82,162,193,276,296,580,648],0x14ab98a80924847537642065735106356521103232104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,400,672],0x42ab94a33698295262780134765085674713564176054011032,[0x1859874653210,0x1869784653210,0x1867984563120,0x1fb8796543210,0x1fc8796543201,0x1fc7896453021,0x21b9874653102,0x21c9784653102,0x21c7984563012,0x2218796543210,0x2229876543210]⟩) (.leaf ⟨[15,52,82,97,145,168,448,770],0x3b13b489a4a95828076274358716257653416520132140,[]⟩)) (.leaf ⟨[15,50,97,145,336,704,800],0x4a0ba93458098763129876453187625427635465412102310,[0x2dc9758643210,0x3419857643210,0x3419857642310]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,100],0,[0x229874653210,0x229784653210,0x227984653210,0x2d9876543210,0x2d8976543210,0x2d8796543210,0x229876453201,0x229786453201,0x227986453201,0x2d9875643201,0x2d8975643201,0x2d8795643201,0x229876543021,0x229786543021,0x227986543021,0x2d9875463021,0x2d8975463021,0x2d8795463021,0x3c9876543210,0x3c9786543210,0x3c7986543210,0x3c9876453120,0x3c9786453120,0x3c7986453120,0x3c9874653102,0x3c9784653102,0x3c7984653102,0x429876543210,0x428976543210,0x428796543210,0x439876543210,0x438976543210,0x438796543210,0x439876453120,0x438976453120,0x438796453120,0x439874653102,0x438974653102,0x438794653102,0x449876543210]⟩) (.leaf ⟨[15,50,145,224,292,336,577],0xb21b4a5689a5377902187346568315487564236541320210,[0x2fb9758643201,0x2da8947563201,0x3378597643201,0x3038947563120,0x34f9758642310,0x33f8947562310,0x3598597643210,0x35a9876543210]⟩)) (.node (.leaf ⟨[15,50,81,161,194,276,800],0x213a4059790856a7794687263145387265516346520141320,[0x2449875643201,0x2488947653210,0x2499685743201,0x24a9875643201,0x24d9748652310,0x24f8947652310]⟩) (.leaf ⟨[15,52,88,98,145,289,448,642],0x3a129b4897a85696082167545716347354654220311320,[0x3839786453120,0x3a19786452310]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,196,784],0x4a2210b49ba8360785796931726453865248736541654013210,[0x1409874653201,0x1408974653201,0x1429847653210,0x1428947653210,0x1419867453120,0x1418967453120,0x17c9875461320,0x1a39867452310,0x1a38967452310,0x1a49864753120,0x1a48964753120,0x1a59846753120,0x1a58946753120,0x1c29875463210,0x1c28975463210]⟩) (.leaf ⟨[15,49,146,193,290,324,532,608],0x4b5a32198a983718659287635437546524765410200321,[0x3829547863201,0x3836958743210,0x3856498573012,0x3869768543210]⟩)) (.node (.leaf ⟨[15,52,97,145,322,392,530],0x4308a9294a813938575736726504057264615416542100213,[0x2459854763120,0x2a57985643021,0x2676859743021,0x2bf6579843012,0x30f6978542310,0x28e6894752301,0x31b7968543210,0x31c9687543210,0x31d9865743210]⟩) (.leaf ⟨[15,56,97,146,164,273,322,580,896],0x319a54287a9858760127465731565244653043221130,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,146,324,608],0x145032a0983a789b698b75b27618542b654367154376843201210,[0x9b9854763210,0x9c9648753210,0x9e7958643210,0xc35497683120,0x989587463201,0xc45496783102,0xad5987643021,0xb29857463021,0xc16948753012,0xd69875640321,0xd99587640231,0xdb6987541320,0xdf9867451320,0xe49587460231,0xe69854760312,0xe79648751302,0xe97958642301,0xf16495781032,0xf58597643120,0xf69768453210,0xf79867543210]⟩) (.leaf ⟨[15,49,82,148,224,290,321,648],0x3a130867a2859798462487654765137154652314202310,[0x3669786543210]⟩)) (.node (.leaf ⟨[15,82,100,145,289,386,560],0x124a9a485970693578681327465376514265465430312210,[0x2909748653210,0x2c39478563210,0x27c9854762301,0x2b09584672301,0x2d17984653210,0x29d9748653210,0x2cb9478653210,0x2d59865743201,0x2d69685473210]⟩) (.leaf ⟨[15,49,82,164,200,352,656,769],0xa29027b8386504953b731964356a784752a1642a07511b0,[]⟩))) (.node (.node (.leaf ⟨[15,81,161,352,400,560],0x30bb696052a7481a87431965219248536921873654765430210,[0x1df9854763210,0x2177984563210,0x2177948653210,0x2199687543210,0x1df9854763120,0x2177984563120,0x2177948653120,0x2199687543120,0x1df9854761320,0x2177984561320,0x2177948651320,0x2199687541320,0x21a8975643210]⟩) (.leaf ⟨[15,50,97,148,322,416,529,704],0x2a0ba439085769657815276341376547425651413032210,[0x3966897543201,0x3977896542310]⟩)) (.leaf ⟨[15,50,81,196,289,648,784],0x3b29a38ba949180657682754318765476415365240132120,[0x2519684753210,0x2c76974853201,0x2d29548763201,0x31e6798453120,0x2df9875461320,0x2f09584761320,0x3407985463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,164,769],0x41aa39082295b782b64582760b713654b64503716453654301102,[0x729875643201,0x6a8694753201,0x6a6894753201,0x919758463201,0x917958463201,0x718597643021,0x715897643021,0x738694753120,0x736894753120,0xaa9867542310,0x858597641320,0x855897641320,0xb09876452310,0xb89678452310,0xb86978452310,0xb49875642310,0x958694751320,0x956894751320,0xbe9758463120,0xbe7958463120,0xbf9768543210,0xbf7968543210,0xc09786453210,0xc07986453210,0xc19876543210,0xc18976543210]⟩) (.leaf ⟨[15,49,98,148,336,704,800],0x24054a389a097658812763541876547651433762543102210,[0x3419768543120,0x3579867543201,0x35c9867543120]⟩)) (.node (.leaf ⟨[15,49,82,148,290,577,896],0x2b7a431948b1867a87592387654376254564265391000321,[0x2869876543210,0x28a6897453120,0x28a8694753102,0x2918795462310,0x2959867543201,0x2996897452310,0x2958965743210,0x2998694752301,0x29e9876543210]⟩) (.leaf ⟨[15,50,84,145,289,448,584,672],0x3a498b4a89168750237654127654764135652401231320,[0x3987698543201,0x3a38596743021]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,152,769],0x23bb1a0485a8726972395268364050815741753647654011302,[0x15e9874653201,0x11f9784653201,0x11f7984653201,0x19c9876543201,0x19c8976543201,0x15e9876453021,0x11f9786453021,0x11f7986453021,0x19c9875643021,0x19c8975643021,0x1659786450321,0x1657986450321,0x1659784650231,0x1657984650231,0x1f89876543210,0x1f88976543210,0x1f89875643120,0x1f88975643120]⟩) (.leaf ⟨[15,52,88,98,145,289,386,704],0x3a189b4927a98657602176548614357354652402311320,[0x37e9678453210,0x3829687452310]⟩)) (.leaf ⟨[15,50,84,145,224,289,584],0xa044038921589978659823765431765472654316541203210,[0x2509857643210,0x29a8956743201,0x2cc9876543210,0x2ba9857643021,0x2ef8956743021,0x31e9876543120,0x2f99857641320,0x32f9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,770],0xb5221053919a48a498168178346720546732537657065043021,[0x1019867543120,0x1179786453021,0x1177986453021,0x1199875643120,0x1198975643120,0x15c9876453210,0x15d9786453210,0x15d7986453210,0x15e9875643210,0x15f9784653210,0x15f7984653210,0x1609876543210,0x1608976543210,0x1619876543210,0x1618976543210,0x1629875643210,0x1628975643210]⟩) (.leaf ⟨[15,50,81,104,148,289,386,580],0xba192309458738357378614706546516524206501422103,[0x3728975643120,0x36d9786452310]⟩)) (.node (.leaf ⟨[15,49,193,274,324,546,644],0x13b0a8b23a949357678653801765425714654026540221103,[0x2e99685743210,0x2ec9857643210,0x2e15789643201,0x2ec8975463210,0x2e96958473210,0x2e17598463201,0x2e15764893021,0x2e17546983021,0x2f85497863102,0x2fd5896743210,0x2fd8569473210]⟩) (.leaf ⟨[15,52,81,146,161,296,322,580,896],0x4ab821a4739809765137654824576256513031243210,[]⟩))) (.node (.node (.leaf ⟨[15,97,162,208,276,536],0x10340a3a9ba98298b78b5673154267543b51634726543210210,[0x1cf9648753120,0x1cf6948751320,0x1fa6598742130,0x1cf9684753102,0x1cf6984751302,0x1fa6589742103,0x1c86987451032,0x1d16984751032,0x1d16948751023,0x1c89687450132,0x1d19684750132,0x1d19648750123,0x2319876453210,0x2329875642130,0x2329857642103]⟩) (.leaf ⟨[15,50,81,161,196,280,608,770],0x134ba2908a798679852176543765245643654120313210,[0x3958946571320]⟩)) (.leaf ⟨[15,50,84,161,321,400,552],0x20145aab9ba83906589718246537681476235463543012210,[0x2b69854763201,0x3167894563201,0x2e47958462301,0x31d7598462301,0x3437958463021,0x3008697453021,0x2c49854761230,0x34b9876453210]⟩))))))

private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49],0,[0x39876543210,0x39786543210,0x37986543210,0x39768543210,0x37968543210,0x37698543210,0x49876543210,0x49867543210,0x49687543210,0x46987543210,0x49876453210,0x49867453210,0x49687453210,0x46987453210,0x59876543210,0x59786543210,0x57986543210,0x59768543210,0x57968543210,0x57698543210,0x49876543120,0x49867543120,0x49687543120,0x46987543120,0x49876453120,0x49867453120,0x49687453120,0x46987453120,0x59876543120,0x59786543120,0x57986543120,0x59768543120,0x57968543120,0x57698543120,0x49876541320,0x49867541320,0x49687541320,0x46987541320,0x49876451320,0x49867451320,0x49687451320,0x46987451320,0x59876541320,0x59786541320,0x57986541320,0x59768541320,0x57968541320,0x57698541320,0x69876543210,0x69786543210,0x67986543210,0x69768543210,0x67968543210,0x67698543210,0x69876453210,0x69786453210,0x67986453210,0x69768453210,0x67968453210,0x67698453210,0x79876543210,0x78976543210,0x78796543210,0x78769543210]⟩) (.leaf ⟨[15,50,84,161,321,648,784],0x2a39a3b18b7917645b6827654b7645376524365431002201,[0x2999854763201,0x31b6794853201,0x29d9548763201,0x2bb9587463021,0x3196978453021,0x2ca9547863021,0x2959875461320,0x29b9587461320,0x3527985463210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,772],0x312497a92678510841a157953802765634807624630543021,[0x23b9876543210,0x23c9876543210,0x23c8976543210,0x23c9867453210,0x23c8967453210,0x23d9876543210,0x23d8976543210]⟩) (.leaf ⟨[15,112,146,161,273,324,552,578],0x1b2a4b138596a379578265343864526754765420032011,[0x3885948673102,0x3779548761320,0x3a09658743210]⟩))) (.node (.node (.leaf ⟨[15,49,82,104,148,385],0,[0x11a9867543201,0x11b9786452301,0x15d8976542301,0x1879857643210,0x18f9857643210,0x1099876543021,0x12a8976543021,0x1399875643021,0x1658975643021,0x1459857643120,0x18c9857641230,0x19c9876541320,0x19d9867543120,0x19e9876542310,0x19f9865743210,0x1a09875642310]⟩) (.leaf ⟨[15,50,81,148,161,322,608,776],0x4a593180a5694782762374657823156735165410224310,[]⟩)) (.node (.leaf ⟨[15,50,84,97,145,296,896],0x12339540a928a087857667425398176576543142650113420,[0x23f9874653210,0x26e9784563201,0x2917984653210,0x2799874651230,0x2e78795461320]⟩) (.leaf ⟨[15,81,98,148,161,274,392,548,584],0xb43289a6a96343758362754815476546524100112203,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,148,800],0x41229b0410ba396387a5689187265476541287356438765403210,[0x7c9865743210,0x8c9785643210,0x8c7985643210,0x8c9758643120,0x8c7958643120,0x7b9867543201,0x8d9758643102,0x8d7958643102,0x7b9876543021,0x8d9785643012,0x8d7985643012,0xd39876542310,0xd39867542130,0xd49865743102,0xd99785642301,0xd97985642301,0xd99758642031,0xd97958642031,0xdc9876543210,0xde9865743102,0xde8965743102]⟩) (.leaf ⟨[15,50,81,161,194,276,296,580],0x1433a9a9809275873876304276575142615605401242103,[0x3609876543201,0x3619876543210]⟩)) (.node (.leaf ⟨[15,52,81,161,194,274,800],0x123bba94a985736975081673254287654563465410212310,[0x2599685743012,0x28a9875643120,0x2a49758643021,0x2a78947653120,0x2739685742301,0x2999875643210,0x2b59748653210,0x2b99857643210]⟩) (.leaf ⟨[15,49,82,193,292,400,672,832],0x240ba540998675881637452137654672514365413022310,[]⟩))) (.node (.node (.leaf ⟨[15,50,81,164,448,769],0x3a13a2b895984b65b076b17632542765437614536543201120,[0x1536894753201,0x1c55849673201,0x16b9587643021,0x16d5897643120,0x1755894763120,0x1ee9857641320,0x1b19587641320,0x1b35897641320,0x1f89875461320,0x2069578461320,0x2076978452310,0x1d05894761320,0x20f5849671230,0x2127958643210,0x2137985463210]⟩) (.leaf ⟨[15,52,81,146,224,289,578,772],0x3a194278a8694687052187635473545642654121303210,[0x3929768543120,0x3947965843102]⟩)) (.leaf ⟨[15,49,82,164,193,352,656],0x6839b0041751304287a195682412b4654763585a28aab9910,[0x2fc9875643210,0x2fc8957463120,0x3349876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,770],0x412598ba421539a07183768193860745083726547654654203021,[0x709867543210,0x719687543201,0x716987543201,0x709876453210,0x719678453201,0x716978453201,0x729876543210,0x739785643210,0x737985643210,0x739758463210,0x737958463210,0x709867542310,0x719687542301,0x716987542301,0x709876452310,0x719678452301,0x716978452301,0x729876542310,0x739785642310,0x737985642310,0x739758462310,0x737958462310,0x749768543210,0x747968543210,0x749786453210,0x747986453210,0x759876543210,0x758976543210]⟩) (.leaf ⟨[15,49,82,100,392,656,800],0x3bb4431a908a876579246532175648716547653242013210,[0x3089864753210,0x3089684573120,0x3097984653210,0x34a7984650213]⟩)) (.node (.leaf ⟨[15,50,81,148,161,322,776],0xb13349582a920529862847876415407653765301650141302,[0x2399876543120,0x2589678453012,0x25e8967543120,0x2639875643102,0x25b9875462310,0x2789854762310,0x2819876543210,0x2829865743210]⟩) (.leaf ⟨[15,52,97,145,322,416,530,704],0x1405a8a4092869765827316547521646354365431022130,[0x3965798643102,0x3a36895743201]⟩))) (.node (.node (.leaf ⟨[15,50,97,208,273,672],0x40220aba9a59489698313782645318762546743517654110320,[0x1159784653210,0x1587984563201,0x1579768543201,0x1598697543210,0x1c29785643210,0x1d87984563210,0x1d49768543210,0x1d78697543210,0x1c29785642310,0x1d87984562310,0x1d49768542310,0x1d78697542310,0x1e09786543210]⟩) (.leaf ⟨[15,52,82,97,145,290,448,648],0xa33a954294918767058246531827657563465110223140,[0x36c9786453201]⟩)) (.node (.leaf ⟨[15,50,81,161,196,280,352],0,[0x2b39748652310,0x2b79876543210,0x2ef9786542310,0x2f99785643120,0x3159876541320,0x3279876543210]⟩) (.leaf ⟨[15,56,82,100,145,289,448,644,770],0x244ab3a8359869265817645753467543654102011032,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,162,193,772],0xb172952913058a6871913488423075648762505467365043201,[0x1019857643210,0x1019875463210,0x1049857642310,0x10d9876542310,0x10d8976542310,0x1049875462310,0x10d9867452310,0x10d8967452310,0x10d9854762310,0x10d8954762310,0x10d9845672310,0x10d8945672310,0x1129857643210,0x1128957643210,0x1129875463210,0x1128975463210]⟩) (.leaf ⟨[15,50,81,148,161,296,322,580],0x514a933a909858723638402764541657651206502142103,[0x36d9867543210,0x36e9876543210]⟩)) (.node (.leaf ⟨[15,50,84,97,145,416,770],0x320a55490a387694718692741635186325876546521031420,[0x26d8967543120,0x2e09875643210,0x2e29784653210,0x2e37985643210,0x2e48967543210,0x2e69876543210]⟩) (.leaf ⟨[15,50,81,161,194,276,296,580,896],0x43a4129a669808567517634285437257651012343210,[]⟩))) (.node (.node (.leaf ⟨[15,81,98,148,168,304],0,[0x1ab9847652130,0x1ac8947652130,0x1fd9876543210,0x1ab9847561203,0x1ac8947561203,0x1fd9876452301,0x1ab9874653021,0x1ac8974653021,0x1fd9867541032,0x1ab9874560312,0x1ac8974560312,0x1fd9867450123,0x2239874653210,0x2249874653210,0x2259876543210,0x2259867541032]⟩) (.leaf ⟨[15,56,82,97,145,292,644,770],0x25b3a198a84034367953681742674520765601520142103,[0x35f8965741230,0x3699784560321,0x36a7894650321,0x3739758460231,0x39b9876543210]⟩)) (.leaf ⟨[15,81,161,274,324,546,644],0xb49a569435138830732876081726451754605426540221103,[0x30a9786543210,0x3129856743210,0x3125698743201,0x3128965473210,0x3126589473201,0x30a9754863120,0x3125674983021,0x3126547893021,0x30a5497863102]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,164],0,[0x249876543210,0x259785643210,0x257985643210,0x259758463120,0x257958463120,0x2e9876543210,0x239678453201,0x236978453201,0x2f9867453201,0x2f8967453201,0x309876543201,0x239687543021,0x236987543021,0x2f9876543021,0x2f8976543021,0x309867453021,0x3c9867541230,0x3d9786542310,0x3d7986542310,0x3c9876451320,0x3d9768452130,0x3d7968452130,0x459876543210,0x469876543210,0x468976543210,0x469867453120,0x468967453120,0x479876543210,0x489867543120,0x488967543120,0x499876543210,0x489876453210,0x488976453210,0x499867453120,0x4a9876543210,0x4a8976543210,0x4b9876543210,0x4b9867453120]⟩) (.leaf ⟨[15,50,81,164,352,656,769],0x7044a26ba935359502126897b38b2917b375429876180ab10,[0x2fc9875643201,0x2d96894753201,0x3369758463201,0x3026984753120,0x3509875642310,0x33e6894751320,0x3589758463120]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,800],0x4a23b1983984068a76592175634847652752616350143120,[0x23a9854763210,0x2448974653201,0x2448947653210,0x23f9854762310,0x2499684752301,0x24a8974652301,0x2499648752310,0x24a8947652310,0x2529865743210,0x2539865743210]⟩) (.leaf ⟨[15,52,82,104,161,273,642,832],0x1b42b389a7a97658602157648731543654654202313120,[0x3659768543120,0x3829867451320]⟩))) (.node (.node (.leaf ⟨[15,52,81,161,322,642],0x4210b9ba3a93298426728568367450110765467543654011032,[0x1079854763120,0x1436984753021,0x1439648573021,0x1707698543021,0x17d8957642310,0x19c9685742310,0x1a66978543210,0x17d9875462310,0x1a69687453210,0x19c6958472310,0x1889854762310,0x1915964872310,0x1919546782310,0x1c39754863210,0x1c49857643210,0x1c59875643210,0x1c48975463210,0x1c58957463210]⟩) (.leaf ⟨[15,52,81,98,146,289,584,896],0x342ba189056598706742473658763527531615401224310,[]⟩)) (.node (.leaf ⟨[15,52,98,145,321,392,530],0x2305baa914893938468735017654746052167465422210013,[0x2719854763021,0x2466985743102,0x26a6859743021,0x28e6579843021,0x2e16987451302,0x2c06894752301,0x31e7968543201,0x31f9687543210,0x3209865743210]⟩) (.leaf ⟨[15,50,81,104,148,289,448,642,772],0xba529413789657604213765486237656541120334210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,224,400],0,[0x9f9785643210,0xa18974653210,0xc58957643210,0xc79876543210,0x9f9786543201,0xa18976453201,0xc58956743201,0xc79875643201,0xea9786543210,0xec8976453210,0xea9785643201,0xec8974653201,0xf28957643210,0xf49876543210,0xea9786542310,0xec8976452310,0xea9785642301,0xec8974652301,0xf28957642310,0xf49876542310,0xf89876543210,0xf89875643201]⟩) (.leaf ⟨[15,49,82,162,193,276,608,776],0x34a95a9021573697868237454871651654652310242310,[0x3668945673210]⟩)) (.node (.leaf ⟨[15,49,82,162,321,644,776],0x2b4ab383984a173696375826054176542745065411022103,[0x26a8596743120,0x25e9875463201,0x2a99587463120,0x26a8957641302,0x25e9784562310,0x2a99854761302,0x2d79658743210,0x2d86985473210]⟩) (.leaf ⟨[15,50,100,145,321,416,592,648],0xa26715089064906341537685b3679b7892184739bba18a0,[0x3a69568743210,0x3a07594683021]⟩))) (.node (.node (.leaf ⟨[15,97,145,304,592,896],0x2b0ab5a09488793761378426531827654982765416543130210,[0x1e09857463210,0x2186987453210,0x1e08954763210,0x2189684753210,0x1e09857463120,0x2186987453120,0x1e08954763120,0x2189684753120,0x1e09857461320,0x2186987451320,0x1e08954761320,0x2189684751320]⟩) (.leaf ⟨[15,50,84,152,224,289,577,770],0xa21bba4839758697052176548654137524635431203210,[0x3859768543012,0x3957965843012]⟩)) (.leaf ⟨[15,81,98,148,304,392,545],0x540942ba90983681578623746536175417563462543102210,[0x2d37948653201,0x2d77598462310,0x2ef9684753021,0x2827984653120,0x3357698543120,0x2e57984561320,0x33e8974653210,0x3409786453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,161,274,548],0x31aa9590b2283b682475b276b6703154716453076543654301102,[0x688975463210,0x6a9854763210,0x735894763201,0xa56948573210,0x689857643120,0x6a8945673120,0xa59684753120,0x738549673021,0x809876541320,0x869857641320,0xab5897641230,0x868975461230,0xab8579461320,0x949854761320,0xb19685742310,0xb55984671230,0xb59548761320,0xb16958472130,0xbe5498761320,0xc27968543120,0xc29786453210,0xc39765843210,0xc37956483120,0xc47695843210,0xc46759483120]⟩) (.leaf ⟨[15,81,146,224,292,552,784],0x918abb4387564874123629172a469562953453297a0b10ab0,[0x33e9548763210,0x33e5948762310,0x33e9584763201,0x33e5984762301,0x33e4895671032,0x33e4859671023,0x33e8495670132,0x33e8459670123]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,392],0,[0x2379874653102,0x2379784563120,0x2859876543210,0x25d9867543201,0x25d9687453210,0x28b9876542310,0x2a09876543201,0x2a09786453210]⟩) (.leaf ⟨[15,50,97,145,328,416,532,704],0x1b04b8a40a9278956736154283654672154365731022130,[0x39d7698543201]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,385,648],0xa31b2a945820765972298368346151076540765347654013102,[0x1209857463201,0x1219687453201,0x1607986453201,0x1e39587643210,0x1209857643021,0x1219687543021,0x1607986543021,0x1e39587463120,0x1459587641320,0x1459587461230,0x1719584761320,0x1f99876543210,0x1f99876453120,0x1fa9874653210]⟩) (.leaf ⟨[15,52,81,161,194,274,552,832],0x231bba84a9987556708265343765147154654201323120,[0x3899748653120,0x37b8947563120,0x38d9847652310]⟩)) (.leaf ⟨[15,50,84,145,328,416,545],0x4194329aba95836580772865435761467524316542013210,[0x27d9865743201,0x2b17985643201,0x2517958643210,0x2cd7698543201,0x2bb7958643120,0x31f7698543021,0x2fa7958641320,0x3308976543210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,84,146,290,577],0x40a213a27959839846285261387065437645176546054101032,[0x1179867543012,0x1077986543021,0x1389758643102,0x1387965843021,0x1437895643120,0x1639876543210,0x15d9867542301,0x1647986543210,0x1658965743210,0x1669785643210,0x1679768543201,0x1687965843210,0x1698796543210,0x16a9876543210,0x16b8976543210,0x16c9875643201,0x16d9876543201]⟩) (.leaf ⟨[15,49,98,148,193,274,296,580],0x123ba9a9808436573384702176547525064765104221103,[0x3739875643210,0x37b9876543210]⟩)) (.node (.leaf ⟨[15,50,84,152,193,289,770],0xb40a994138537639723865018465527064175426542102103,[0x2789867453021,0x26b6798453012,0x27a9647853021,0x2e17946853021,0x2789876450321,0x26b6789450312,0x27a9674850321,0x2e17964850321,0x2fe9876543210,0x2fe9867542310]⟩) (.leaf ⟨[15,56,81,98,148,161,324,386,776],0x4bba318a356297398348254642517657615021400213,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,388,776],0x45a33a7198b82b798065b186542b6543671543769423210210,[0x1c79574863210,0x1d06794852310,0x1f95649872130,0x1c79578463201,0x1d06798452301,0x1f95648972103,0x1c95698743021,0x1d25789462031,0x1d25784962013,0x1c69857640321,0x2327659843021]⟩) (.leaf ⟨[15,52,82,145,224,289,328,642],0x2ab38197a8594687053176547216545642654332102130,[0x3929786543120]⟩)) (.leaf ⟨[15,50,84,168,321,400,545],0x40bba2194a783906568783146531657472536426543012210,[0x3159864753201,0x2b97894563201,0x2e57958462301,0x2cb7598463201,0x3447958462031,0x2d37698453120,0x2c67985461320,0x2ce7598461320,0x34c9876453210]⟩))))))

private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,112],0,[0x69857643210,0x69587643210,0x65987643210,0x69857463210,0x69587463210,0x65987463210,0x69854763210,0x69584763210,0x65984763210,0x79548763210,0x75948763210,0x75498763210,0x69857643201,0x69587643201,0x65987643201,0x69857463201,0x69587463201,0x65987463201,0x69854763201,0x69584763201,0x65984763201,0x79548763201,0x75948763201,0x75498763201,0x69857643021,0x69587643021,0x65987643021,0x69857463021,0x69587463021,0x65987463021,0x69854763021,0x69584763021,0x65984763021,0x79548763021,0x75948763021,0x75498763021,0x69857640321,0x69587640321,0x65987640321,0x69857460321,0x69587460321,0x65987460321,0x69854760321,0x69584760321,0x65984760321,0x79548760321,0x75948760321,0x75498760321,0x89876543210,0x88976543210,0x88796543210,0x89876453210,0x88976453210,0x88796453210,0x89874653210,0x88974653210,0x88794653210,0x99876543210]⟩) (.leaf ⟨[15,49,146,224,292,336,577],0x214baa5968a5371969287346538526467325476540301021,[0x3488597643210,0x3488957463120,0x34f9768543210,0x3538957462310,0x3538597642130,0x3549876543210]⟩)) (.node (.leaf ⟨[15,49,82,100,152,162,193],0,[0x23b9875463210,0x23b9857642310]⟩) (.leaf ⟨[15,49,82,164,352,386,577,656],0x36145b57964819a3629b14755b2684a37981720a80a1b0,[0x39e9765843201,0x3a07985643210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,196,280],0,[0x11b9685742301,0x12b8974653210,0x13b9748652310,0x13c8947653210,0x1679876542310,0x1399678453120,0x13a8967453120,0x16e9875643120,0x11a9875461320,0x1889876541320,0x1649875641320,0x18d8947651320,0x1a19876543210,0x1a29876543210,0x1a39876542310,0x1a49875643210,0x1a59857643210]⟩) (.leaf ⟨[15,49,84,146,193,290,608,776],0x34ba2190a9593847868273451874657651652310243210,[0x3689647853021,0x36c8956743120]⟩)) (.node (.leaf ⟨[15,50,81,148,161,328,608],0x32b023a019486ba8798564725391675287465316540134210,[0x2a09857643210,0x2a18957643210,0x2e49876543210,0x2e59876543120,0x3068957641230,0x3089876543210]⟩) (.leaf ⟨[15,56,81,146,164,289,322,580,896],0x3a29b4176a1659857827654735456246543103020231,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,100,392],0,[0x789874653210,0x789784653210,0x797984653210,0xb18976543210,0xb18796543210,0x789876453201,0x789786453201,0x797986453201,0xb18975643201,0xb18795643201,0x789876543021,0x789786543021,0x797986543021,0xb18975463021,0xb18795463021,0xaa7986540321,0xaa7986450231,0xaa7984650213,0xdf9876543210,0xdf9786543210,0xdf9876453120,0xdf9786453120,0xdf9874653102,0xdf9784653102]⟩) (.leaf ⟨[15,82,97,145,162,276,296,580],0x3409a3a1958463728597328165467051562065420142103,[0x3629865743201,0x3639876543210]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,800],0x123bba95a984073975681673254287654563465410221130,[0x2599684753102,0x28a8974653210,0x2799854762310,0x2729684752301,0x2989874653210,0x2b09648753210,0x2b29857643210,0x2bc9865743210,0x2bd9865743210]⟩) (.leaf ⟨[15,50,145,224,289,336,580,896],0x3a59a38514798021874653428765674153765221430120,[]⟩))) (.node (.node (.leaf ⟨[15,97,162,208,273,532],0x103a083ab5892b98745b6b26713542764537651436547120210,[0x1529684753210,0x1746984753201,0x1e56598743210,0x14b9687453120,0x1549684753120,0x1769648753120,0x1b79687451320,0x1f26987451230,0x1cd9684751320,0x1fe6984751230,0x2009648751320,0x20e6948751230,0x1f96598742130,0x2149786453210,0x2159875643120,0x2169857643210]⟩) (.leaf ⟨[15,49,162,193,274,324,532,608],0xba49514809283678652138765437545614654202133210,[0x3909547863201,0x3936948573210,0x3916598743012,0x3969678543210]⟩)) (.leaf ⟨[15,82,97,145,164,304,832],0xa104993a50485868732198764532765476534265412012310,[0x2bc9847653210,0x2bd8947653210,0x3279847563120,0x3288947563120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145],0,[0x5f9865743210,0x669784653210,0x667984653210,0x649876543210,0x648976543210,0x709876543210,0x5f9867543120,0x669786453120,0x667986453120,0x649875643120,0x648975643120,0x709875643120,0x769876453210,0x779876543210,0x778976543210,0x769874653120,0x779875643120,0x778975643120,0x789876543210,0x788976543210,0x799876543210,0x7a9876543210,0x7a8976543210,0x7b9876543210,0x7a9875643120,0x7a8975643120,0x7b9875643120,0x7c9876543210]⟩) (.leaf ⟨[15,49,82,100,400,672,832],0xb39a498563853638102847650751647265042176540122103,[]⟩)) (.node (.leaf ⟨[15,50,81,148,161,322,608],0x21b0a2b038a96984865774832561317625634547650114320,[0x26c9876543210,0x27b9857643210,0x27d8957643210,0x2819876543210,0x2839876543210]⟩) (.leaf ⟨[15,52,97,146,322,416,529,704],0x125a9b4a99878605218763543761547354654203321120,[0x3865798643120,0x3a26895743210]⟩))) (.node (.node (.leaf ⟨[15,82,97,145,304,672],0x52032a4b90a486a9768937125641867a3528736546154103210,[0x1579857643210,0x17a9786543210,0x1859864753210,0x1b99784653210,0x1bb8974653210,0x1d59857643210,0x1de9786543210,0x1859864752310,0x1b99784652310,0x1bb8974652310,0x1d59857642310,0x1de9786542310,0x1df9865743210,0x1e09875643210]⟩) (.leaf ⟨[15,52,82,97,145,290,648,832],0x4b3ab38294a17097658246531827657635645101223140,[0x3689867543210]⟩)) (.node (.leaf ⟨[15,50,81,161,196,280,608],0x24ba01ba98947893086513765437265476354261540212310,[0x2b49847653210,0x2b68946573210,0x2f09876543210,0x2fa9875643120,0x3158945671230,0x3289876543210]⟩) (.leaf ⟨[15,81,148,161,290,328,530,608,896],0x5a4924167a1985632765487265473546543130020321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,81,98,146,161,304],0,[0x1059854763210,0x10e9874653210,0x10f8974653210,0x10e9847563210,0x10f8947563210,0x1129876543210,0x1059854762310,0x10e9874652310,0x10f8974652310,0x10e9847562310,0x10f8947562310,0x1129876542310,0x1139865743210,0x1148965743210,0x1159876543210,0x1159867453210]⟩) (.leaf ⟨[15,52,81,146,161,296,322,580],0xb0a958a9133488237437627406516457165605220142103,[0x36f8957643210,0x3709876543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,416,770],0x320ba59301948748a57692451763486325876516521043210,[0x23d9865743120,0x25f9784653021,0x2607984653021,0x26c8967543120,0x2dd9874653210,0x2de9784653210,0x2df7985643210,0x2e58967543210,0x2e68975643210]⟩) (.leaf ⟨[15,49,82,162,193,276,392,548,584],0xab9a4328813537649372845176564157652021040213,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,200,784],0x423a10a98598b90476856b273546b1543176453765243012210,[0x1ad9874652310,0x1ad8974652310,0x1af9847652130,0x1af8947652130,0x1ad9876453201,0x1ad8976453201,0x1af9846751203,0x1af8946751203,0x1ae9864752013,0x1ae8964752013,0x1ae9867450231,0x1ae8967450231,0x2259875463210,0x2258975463210]⟩) (.leaf ⟨[15,52,81,98,152,289,448,642],0xa33255a794917646081487352861458765652310422130,[0x3779786453120,0x39b9786452310]⟩)) (.leaf ⟨[15,50,84,97,152,385,770],0x420ba93438967a98318635176405057264725461541022103,[0x2689867453021,0x2629687453021,0x2677986453012,0x3126847953021,0x2879678450321,0x28d7986450312,0x28c9684750321,0x30f7984650321,0x3439867542310,0x3449865743210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,388],0,[0x259864753210,0x259684753210,0x267985643210,0x317958643210,0x317598643210,0x259867453201,0x259687453201,0x267986543201,0x317956843201,0x317596843201,0x2c5987643021,0x2d9875463021,0x306987453021,0x306984753012,0x3d9857640321,0x3d9587640321,0x3e7986542310,0x429876542310,0x469867451320,0x469687451320,0x477986542310,0x469864751302,0x469684751302,0x477985642301,0x4c9857643210,0x4c9587643210,0x4d9857643210,0x4d9587643210,0x4e9876543210,0x4e9786543210,0x4f7986543210,0x509867543210,0x509687543210,0x509865743201,0x509685743201]⟩) (.leaf ⟨[15,82,100,176,273,641,800],0x1b4ab95a4086923872187436576523487691563543210120,[0x2db9658743201,0x3049648753021,0x3559864752310,0x34e9684752310,0x3566894752310,0x3409648751320,0x35a9765843210]⟩)) (.node (.leaf ⟨[15,81,98,146,161,304,772],0x320ba91a504738596784a2987615476532165465321043210,[0x23d9854763210,0x2409854762310,0x2509784652310,0x2518974652310,0x2509748562310,0x2518947562310,0x2549865743210,0x2558965743210]⟩) (.leaf ⟨[15,56,81,161,274,324,548,642],0xa4ba741329389356386785216462541754765401022103,[0x3649875641320,0x3817985460231,0x3819758640321,0x37d5498760213]⟩))) (.node (.node (.leaf ⟨[15,49,98,148,280,577],0xb3442021a99a735928785620386547653411876546054110032,[0x1719768543201,0x14d8967543210,0x14d8697542310,0x15d9687452031,0x1206987453120,0x18e9785643120,0x1916598742130,0x15d9867450231,0x1206897451320,0x18e9875641320,0x1916958741230,0x1c69768542130,0x1c78976453210,0x1c78796452310,0x1c89875643210,0x1c99876542130]⟩) (.leaf ⟨[15,52,97,145,194,274,296,580],0x321a9a9434869385576321765484527654651400210213,[0x3819865743210,0x3879876543210]⟩)) (.node (.leaf ⟨[15,52,81,146,224,289,770],0x3b49ba961278a36980521873654872354765465411202310,[0x2479785643120,0x28f8975643120,0x2a69758643021,0x2c18957643021,0x3159786543210,0x31b9876543210,0x3179768543210,0x31e9867543210]⟩) (.leaf ⟨[15,50,84,161,200,273,352,642,772],0x12ba914a395988576286534375464257654031302201,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,224,784],0x9587346563ba52a678aba397482497b1536a12487168297109b0,[0xa09785643210,0xa07985643210,0xc69876543210,0xc68976543210,0xa09786543201,0xa07986543201,0xc69875643201,0xc68975643201,0xeb9786543210,0xeb7986543210,0xeb9785643201,0xeb7985643201,0xf39876543210,0xf38976543210,0xeb9786542310,0xeb7986542310,0xeb9785642301,0xeb7985642301,0xf39876542310,0xf38976542310]⟩) (.leaf ⟨[15,49,82,162,193,276,352,896],0x4ba3ba9267486905812735643876151754263510242310,[]⟩)) (.node (.leaf ⟨[15,82,97,145,304,386,548],0x1204a3a490985797658783671452726534365465411203210,[0x25f9854763210,0x2ac9684753201,0x2a19854762310,0x2ba9684752310,0x2c77984652310,0x2cd8947652310,0x2d79578642310,0x2d99865743210,0x2da9786543210]⟩) (.leaf ⟨[15,82,100,176,273,392,545,704],0x124b98a517396a58237654986543675324765430021201,[0x38a6497853210,0x3975498673120]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,152,416],0,[0x17b9875643210,0x17e9784653210,0x1808975643210,0x19d8967541320,0x1ec9876543210,0x19f8967542301,0x1ed9876543201,0x1f68967542031,0x1f89876543021,0x1979875640312,0x1988975640312,0x1ee9876540321,0x21b9876543210,0x21c9876543210]⟩) (.leaf ⟨[15,49,162,193,276,322,536,608],0x1ba38ba409289578562176545761433654652403123210,[0x3846948573120,0x3799547862301,0x3999876543210]⟩)) (.leaf ⟨[15,49,82,164,385,584,784],0x3b54a18ba302978675692745318265487615463540123210,[0x2819578463210,0x2f06987452301,0x3206948753201,0x2d17584963120,0x2e49578461230,0x33f9785463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,146,289,560],0x3a12a3908409587b82657b12b763548b765143762543654301120,[0x6d9876543210,0x6e9685743210,0x746985743201,0xa77598643210,0x999786453120,0xbb9867543210,0xb29865743210,0x9b9685743120,0xb66985743120,0xbc9658743210,0xbf6958743210,0xc27598643120,0x999786451320,0xbb9867542310,0xb29865742310,0x9b9685741320,0xb66985741320,0xbc9658742310,0xbf6958742310,0xc27598641320,0xc59876543210,0xc69765843210,0xc77965843210,0xc88796543210,0xc98769543210]⟩) (.leaf ⟨[15,97,176,200,274,532,800],0x1ab45698a903937568157642861456273543765422312010,[0x33f9648752310,0x33f6948752130,0x3385894763102,0x3406958742103,0x3388594763012,0x3409658742013]⟩)) (.node (.leaf ⟨[15,52,82,97,145,290,648],0x341b238a909285a8922786147635657431506476500114302,[0x2389874653120,0x2399784563102,0x2857984653120,0x2589867543120,0x25e9786453201,0x2659784562301,0x2a19876543210,0x2a29876543210]⟩) (.leaf ⟨[15,50,97,148,273,448,584,672],0xba1299884a985706317654237654761543654232031120,[0x38a7598642310,0x39d8596743120]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,385,656],0x21b042a9b5a9750786983638742157165248736543654013120,[0x1229867453201,0x1239786453201,0x1617986453201,0x1e49587643210,0x1e59786543120,0x19d9867451230,0x19e9786453120,0x1ec7986453120,0x1f69864752310,0x1f79784653210,0x1f87984653210,0x1f99786543210,0x1fb9876543210,0x1fc9875643210]⟩) (.leaf ⟨[15,52,97,145,194,274,552,832],0x12abba8439865098762176545763147354654203123120,[0x3689758643012,0x3808947563120,0x3749748652301]⟩)) (.leaf ⟨[15,50,84,145,321,416,552],0x3b4271a8b947a36680591635427186585634276542012310,[0x2a19865743201,0x30c7985643201,0x2f07958642301,0x3208597643201,0x29b7958643021,0x2ce8597643021,0x2e29865741230,0x3309875643120]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,161,196,770],0x1b220ab495a8395782793628307164538651467540654103102,[0x1389875643120,0x1388975643120,0x1389857463120,0x1388957463120,0x15e9857642310,0x1679876542310,0x1678976542310,0x15e9875462310,0x1679867452310,0x1678967452310,0x16e9864753210,0x16e8964753210,0x16e9846573210,0x16e8946573210,0x16f9857643210,0x16f8957643210,0x16f9875463210,0x16f8975463210]⟩) (.leaf ⟨[15,50,84,97,145,296,386,704],0x5a394a5287948681601374657216356725463501221430,[0x3749687543210]⟩)) (.node (.leaf ⟨[15,52,88,161,321,386,530],0x4315a9a949073238768536680425726154175406542021103,[0x2669754863021,0x2e16895743012,0x2ab6849753012,0x2bf6487953102,0x2669578460321,0x2e16987540312,0x2bf6849751302,0x2ab6487950312,0x2ff7986543210,0x3009678543210,0x3009765842310]⟩) (.leaf ⟨[15,49,84,104,146,290,392,577,644],0x1a20a7495846946537468015265373506521033122104,[]⟩))) (.node (.node (.leaf ⟨[15,81,146,224,292,560],0x20bb0253186a47a589691847265387654176534765342310210,[0x1d49748653210,0x1dc8957643210,0x2167698543120,0x1d49784653201,0x1dc8975643201,0x2167689543102,0x2107984653021,0x2107948653012,0x2279784651230,0x22c8975642310,0x2279748651203,0x22c8957642301,0x2327698543021,0x2339876543210,0x2339867543201]⟩) (.leaf ⟨[15,52,82,161,200,273,608,770],0x2a54b189a9893718758236543762456534765401302201,[0x3639658743021,0x3938946573021]⟩)) (.leaf ⟨[15,82,100,145,280,416,545],0x4b2199a6a958373580612746565372487165436542031120,[0x2ca7958643210,0x31c7598642301,0x2d27958643120,0x3007598642031,0x2e29864750321,0x3147894650321,0x2cd7958641320,0x34b8975643210,0x34c8795643210]⟩))))))

private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,193],0,[0xa9875643210,0xa9857643210,0xb9687543210,0xb6987543210,0xa9875463210,0xa9857463210,0xb9687453210,0xb6987453210,0xb9654873210,0xb6954873210,0xb9645873210,0xb6945873210,0xc9876543210,0xa9875643120,0xa9857643120,0xb9687543120,0xb6987543120,0xa9875463120,0xa9857463120,0xb9687453120,0xb6987453120,0xb9654873120,0xb6954873120,0xb9645873120,0xb6945873120,0xc9876543120,0xa9875641320,0xa9857641320,0xb9687541320,0xb6987541320,0xa9875461320,0xa9857461320,0xb9687451320,0xb6987451320,0xb9654871320,0xb6954871320,0xb9645871320,0xb6945871320,0xc9876541320,0xd9875643210,0xd8975643210,0xd9857643210,0xd8957643210,0xe9876543210,0xd9875463210,0xd8975463210,0xd9857463210,0xd8957463210,0xe9876453210,0xe9854763210,0xe9845763210]⟩) (.leaf ⟨[15,49,82,164,352,656,769],0x2b605347504b48279887a95234a386726b52a79a8610a91b0,[0x3479758463210,0x3477985643120,0x3509876543210,0x3516895742310,0x3518659472130]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,328],0,[0x2379867453210,0x2388967453210,0x23c9876543210,0x23e9876542310,0x23f9876543210]⟩) (.leaf ⟨[15,81,100,176,274,385,546,704],0x421409aa98587658817645327365142754365431230210,[0x3965498763012,0x39d7498652301]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,289,584],0x31b2a3b2805987a846295277163540675438764516054011302,[0x11c8965743201,0x10a9785643201,0x13d9768543201,0x1687956843201,0x1468697542310,0x1299876543120,0x1897986543120,0x12b9685743120,0x1908697543120,0x18b9867541320,0x1a69768541320,0x1a79876543210,0x1a88976543210,0x1a99875643210,0x1aa9876543210]⟩) (.leaf ⟨[15,50,81,148,161,322,608,896],0xb53a79546a372860912437658276154735164510224310,[]⟩)) (.node (.leaf ⟨[15,50,84,97,145,392,800],0x3a2392451980a97758684765218576367245346150132410,[0x23f9865743210,0x2a09784653201,0x2a28975643210,0x27f8957643210,0x2808957643120,0x3078974651230,0x3089865743120]⟩) (.leaf ⟨[15,50,84,104,145,289,448,642,772],0x134a24a9891677856827564375456346542201033021,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,100,400],0,[0x7a9874653210,0x7a9784653210,0x7b7984653210,0xb28976543210,0xb28796543210,0x7a9876453201,0x7a9786453201,0x7b7986453201,0xb28975643201,0xb28795643201,0xb38976543021,0xb38796543021,0xd29876453120,0xd29786453120,0xd37986453120,0xd29874653102,0xd29784653102,0xd37984653102,0xdf8976543210,0xdf8796543210,0xe09876543210,0xe09786543210,0xe09875643201,0xe09785643201]⟩) (.leaf ⟨[15,52,81,161,196,274,546,776],0x32aa1597390678543483674126512566705064501242103,[]⟩)) (.node (.leaf ⟨[15,50,81,161,324,386,532],0x20b4a3b96389413867a653971206548154754260572102103,[0x2759875463210,0x27a9578463201,0x2936978543210,0x2ae9754863210,0x2be6895743021,0x2bf7958643210,0x2c07596843012,0x2c17986543120,0x2c29678543201,0x2c39865743210]⟩) (.leaf ⟨[15,50,84,152,161,321,608,770],0x2bba9148537a9318568274653765247654653401203021,[0x3829648753021,0x3a17948653021]⟩))) (.node (.node (.leaf ⟨[15,49,146,224,321,772],0x32531a98a87946b8b06521b76354b754237654136543120210,[0x1499587463210,0x1756789453201,0x1e47694853210,0x1489875643120,0x1b49875641320,0x19a9587641320,0x1f35689741320,0x1b59587461320,0x1ff6798451230,0x1f96594871230,0x1f09547861320,0x20f6749852310,0x2157695843210]⟩) (.leaf ⟨[15,49,146,193,292,322,532,608],0x1bba6a9459283678052183765457143654652403123210,[0x37c9547863201,0x3886958743210,0x3956498573012,0x3969857643201]⟩)) (.leaf ⟨[15,81,146,289,324,546,648],0x3bba45971583a36798632710645871054625426542021103,[0x2439786543210,0x2be5967843102,0x2be6759483102,0x2437968542301,0x2be9576841320,0x2be7695481320,0x3356598743210,0x3359865473210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,289],0,[0x649865743201,0x609785643210,0x658975643210,0x679768543201,0x719867543201,0x689687543210,0x669876543120,0x7d9876543120,0x679785643120,0x718975643120,0x7e9687543120,0x779786452310,0x7f9867543210,0x809786543210,0x819865743120,0x829786542310,0x839876543210,0x849768543210,0x859867543210,0x869687543210,0x879876543210,0x889786543210,0x899867543210,0x8a9876543210,0x8b9876543210,0x8c9786543210,0x8d9768543210]⟩) (.leaf ⟨[15,49,82,164,200,352,400],0,[0x34f9876543210,0x34f9875642301,0x34f9857462031,0x34f9854760213]⟩)) (.node (.leaf ⟨[15,50,84,97,145,386,800],0x233bb9a5a980745817692148765176523654346520131420,[0x2649857643210,0x2799865743210,0x27c9784653210,0x27e8975643210,0x27f9857643210,0x2849865743210]⟩) (.leaf ⟨[15,49,84,152,162,321,608,770],0xa4425a9819693778502176458735143654652410323210,[0x3909658743021,0x39c8957643021]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,336,896],0x4022aa957489085686313987645387651247563426154102310,[0x1159865743210,0x15a7984653210,0x1869867453210,0x1ba9687453210,0x1bc8976453210,0x1c29864753120,0x1da8975643210,0x1869867452310,0x1ba9687452310,0x1bc8976452310,0x1c29864751320,0x1da8975642310]⟩) (.leaf ⟨[15,81,98,146,164,276,289,448],0,[]⟩)) (.node (.leaf ⟨[15,50,81,161,200,276,800],0x481bba9829a7a36975082365431765476235465140212310,[0x2729685743201,0x2988975642310,0x2b49758643201,0x2b88947652310,0x2e89875643120,0x3169857643120]⟩) (.leaf ⟨[15,81,148,162,289,328,530,608,896],0x4ab9a264795380621764583652117457635102323410,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,162,193,784],0xb42a10592531960748986263817541983762574563765043210,[0x1069875463210,0x1109867453201,0x1108967453201,0x1109864753210,0x1108964753210,0x1119846753210,0x1118946753210,0x1069875462310,0x1109867452301,0x1108967452301,0x1109864752310,0x1108964752310,0x1119846752310,0x1118946752310,0x1159875463210,0x1158975463210]⟩) (.leaf ⟨[15,52,81,146,196,289,546,776],0x32aa1895790835837473674126512650645654001242103,[]⟩)) (.node (.leaf ⟨[15,49,84,104,146,290,577],0x51aa953092237892647824840675417365673506154011032,[0x2a89876543102,0x2708975643120,0x2757894563120,0x2a89786451302,0x2757984651320,0x2708795461320,0x2e79876543210]⟩) (.leaf ⟨[15,82,97,145,162,276,296,580,896],0x241ba5890463980756837254761565231465031243210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,328,400],0,[0x1a19864753210,0x1b69785642310,0x1d19857643120,0x1fe9586742310,0x1a19687452301,0x1b69876543201,0x1fe9857643201,0x1d19586741302,0x1f19785643012,0x20e9586742013,0x1f19876540321,0x20e9857640231,0x2269876543210,0x2279687542310,0x2279865743201]⟩) (.leaf ⟨[15,52,82,97,168,273,642,832],0x23b1ab07a94947608658345624712657635615302412130,[0x3749867543120]⟩)) (.leaf ⟨[15,81,146,196,289,546,776],0x3ab453781587a96398632710645871054625426542012103,[0x2639876543210,0x26b9576843120,0x26b5967843102,0x2637698452310,0x26b7695481320,0x26b6759481302]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,400],0,[0x279865743210,0x279685743210,0x287985643210,0x328957643210,0x328597643210,0x279867543201,0x279687543201,0x287986543201,0x328956743201,0x328596743201,0x439876543210,0x489867543120,0x489687543120,0x497986543210,0x489865743102,0x489685743102,0x497985643201,0x4d8957643210,0x4d8597643210,0x439876542310,0x489867541320,0x489687541320,0x497986542310,0x489865741302,0x489685741302,0x497985642301,0x4d8957642310,0x4d8597642310,0x519876543210,0x519786543210,0x527986543210,0x539867543210,0x539687543210,0x539865743201,0x539685743201]⟩) (.leaf ⟨[15,82,97,176,276,641,800],0x14924385a067a97852187635436754287651465433210120,[0x3379648753201,0x2f68954763120,0x2f75894763120,0x32f8954761320,0x34a9684752310,0x3305984761320,0x3599648751230,0x35a9864753210]⟩)) (.node (.leaf ⟨[15,49,82,162,193,352,400],0,[0x2549876543210,0x2549876542310]⟩) (.leaf ⟨[15,52,97,168,194,273,530,832],0x3b12ba98a4986757062176548654137354652401323120,[0x3829857463021,0x3908947563012]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,324,392],0,[0x1099654873210,0x1479784653210,0x1479748562310,0x1729465873210,0x11b9857643120,0x1699785643120,0x1909876453120,0x1919546782130,0x1909867541320,0x11b9875461320,0x1699758461320,0x1919564871230,0x1ca9857642310,0x1cb9586743120,0x1ca9875463210,0x1cb9568471320,0x1cc9654872130]⟩) (.leaf ⟨[15,50,84,104,161,273,642,772],0x324b1a8a96379386785321756487545624654110020213,[0x37d9758462310,0x3889786543210]⟩)) (.node (.leaf ⟨[15,52,81,161,322,400,546],0x20b5a9b41a837906583671832645357264675416542013210,[0x2479864753120,0x2a77985463021,0x26c7958463021,0x2c37698453012,0x3159854762310,0x3187985463210,0x3197968453210,0x31f8697453201,0x3219876453210]⟩) (.leaf ⟨[15,50,88,161,196,273,352,642,772],0x1b42b16a389a48975286543375476856524031320021,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,146,336,608],0x4023a4503829b986765881b726541b726543b7654376514310120,[0xa29865743210,0xa39658743210,0xa47958643210,0xc87598643210,0xa19687543201,0xc97598643201,0xe09867543210,0xec9687543120,0xed9865743102,0xee9658743201,0xef7958643201,0xf57598643120,0xe09867542310,0xec9687541320,0xed9865741302,0xee9658742301,0xef7958642301,0xf57598641320,0xf89768543210,0xf99867543210]⟩) (.leaf ⟨[15,49,82,162,193,276,608,896],0x34b0ab0a269476975812375647863151754263510242310,[]⟩)) (.node (.leaf ⟨[15,50,81,161,322,644,784],0x324ab9814a0a396798521873654873542765465410122310,[0x2609875463210,0x2ad9587463201,0x2a29875462310,0x2bb9687452301,0x2c86978452310,0x2b19854762310,0x2cc6794852301,0x2d39548762310,0x2db7985463210]⟩) (.leaf ⟨[15,81,98,176,292,385,536,704],0x124a854917a95763236754387645876524654330021021,[0x3a26495783201]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,152,800],0x21493a0324ba895980687657423385674712564876145011320,[0x17c9874653210,0x17f9784653210,0x17f7984653210,0x19e9876543210,0x19e8976543210,0x1a09876543201,0x1a08976543201,0x1f79876543021,0x1f78976543021,0x1989784650213,0x1987984650213,0x21c9875643201,0x21c8975643201]⟩) (.leaf ⟨[15,52,145,194,290,321,536,608],0x4b1a65978a293678052174658725343654651403321210,[0x3689547863210,0x3916947853021,0x3946498573021,0x36b9547862310,0x3999657843210]⟩)) (.leaf ⟨[15,50,81,161,324,400,608],0x5b11a46327b4296478325ba64984a576963782a895009b1a0,[0x2d98967453210,0x3028795643210,0x3369876543120,0x33c9876543210,0x33e9785643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,224,385],0,[0x6b9687453210,0x748976453201,0xa79847653210,0xa89876543210,0x879857643120,0x8a9587643120,0xad8976543210,0x969578463120,0xb68976453210,0xb99684753210,0xc08974653210,0xc29847653210,0xc39867543210,0x879857641320,0x8a9587641320,0xad8976542310,0x969578461320,0xb68976452310,0xb99684752310,0xc08974652310,0xc29847652310,0xc39867542310,0xc59857643210,0xc69876543210,0xca9867453210,0xcb9874653210]⟩) (.leaf ⟨[15,81,146,224,292,560,832],0x140ba6397a485096928413652875647613543765422310210,[0x3419547863210,0x3428957643210,0x35a7948653012,0x35c9647851302,0x35d8957642301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,448],0,[0x25f9876543201,0x25f9786453210,0x2a19876543201,0x2a19786453210]⟩) (.leaf ⟨[15,49,82,164,193,352,400,776],0x3a23587a15946670826453198765754613462514032210,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,385,656],0x21b043b985a9650982a87938241653176546725347654013210,[0x1249864753201,0x1259784653201,0x1627984653201,0x1e58796543201,0x1249867453021,0x1259786453021,0x1627986453021,0x1e58795643021,0x19f9867452310,0x1a09786453210,0x1ed7986453210,0x19f9864752130,0x1a09784653120,0x1ed7984653120,0x1fa9786543210,0x1fc9786453210,0x1fc9784653120]⟩) (.leaf ⟨[15,81,98,146,164,280,289,448],0,[]⟩)) (.leaf ⟨[15,50,84,145,289,584,896],0x39b4235a79a1780986582675417536476215465430121230,[0x27e8965743201,0x2b29685743201,0x2a29867543021,0x30c6897453021,0x2e39867451320,0x32f9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,164,321,642],0x21b042ba9876553982a83729081346535760476546154031102,[0x1199586743120,0x1385978643012,0x1435974863102,0x1707965843201,0x1658957642301,0x1609685742310,0x1685978642301,0x15f9875462310,0x16e9687452310,0x1717968453201,0x1669854762301,0x1696984752301,0x1729648573210,0x1739785643210,0x1749857643210,0x1759875643210,0x1768975463201,0x1778967453210]⟩) (.leaf ⟨[15,50,81,100,152,289,386,704],0x433295aa95718698701467358716452654652301422130,[0x36e9687453210,0x37b9678542301]⟩)) (.node (.leaf ⟨[15,50,81,161,324,648,770],0x432b1a8b982a276598236817645376514654376541003102,[0x2678957643120,0x2975796843102,0x2935769483102,0x2937596841302,0x2679875461320,0x2977569481302,0x3019658743210,0x3016985472310]⟩) (.leaf ⟨[15,81,98,148,161,274,328,548,648],0xb219a8794487584063471265075250633651033221104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,388,784],0xb619a0253682207147614a59b6289473a532478a837490ba1b0,[0x1d39684753210,0x1dd7985643210,0x2147958643210,0x1d39687453201,0x1dd7986543201,0x2147956843201,0x2116897453021,0x2116894753012,0x2269687451320,0x22d7986542310,0x2269684751302,0x22d7985642301,0x2319857643210]⟩) (.leaf ⟨[15,49,84,146,224,290,577,776],0x2aa9418694783778053276541763545641654213203210,[0x38e9857643102,0x38e8965743021]⟩)) (.leaf ⟨[15,50,104,145,276,577,896],0xba21a4759393687695052376418426587165436540231120,[0x2b88964752301,0x3169685743201,0x2e39867543021,0x3136897543021,0x2c59865743120]⟩))))))

private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82],0,[0xa9875643210,0xa9785643210,0xa7985643210,0xb9876543210,0xb8976543210,0xb8796543210,0xa9876543201,0xa9786543201,0xa7986543201,0xb9875643201,0xb8975643201,0xb8795643201,0xf9876543210,0xf9786543210,0xf7986543210,0x109876543210,0x119876543210,0x119786543210,0x117986543210,0x119875643201,0x119785643201,0x117985643201,0x129876543210,0x128976543210,0x128796543210,0xf9876542310,0xf9786542310,0xf7986542310,0x109876542310,0x119876542310,0x119786542310,0x117986542310,0x119875642301,0x119785642301,0x117985642301,0x129876542310,0x128976542310,0x128796542310,0x139876543210,0x138976543210,0x138796543210,0x149876543210,0x149786543210,0x147986543210,0x159876543210,0x158976543210,0x158796543210,0x159875643201,0x158975643201,0x158795643201,0x169876543210]⟩) (.leaf ⟨[15,81,98,176,276,641,800],0x133aa96517b4b89b582b7365427653476452365432001021,[0x3489648753201,0x29e9864753120,0x29f6894753120,0x32b8954761320,0x3499684751230,0x32c5984761320,0x3529658742130,0x3549864753210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,776],0xa349369125198012847651257463472536806708760543201,[0x2369865743210,0x2399876543210,0x2398976543210,0x2399867453210,0x2398967453210,0x23b9854762310,0x2409876543210,0x2408976543210]⟩) (.leaf ⟨[15,81,98,176,292,385,530,704],0x129305aa98756874218736453876524651645343210210,[0x39f8495763201]⟩))) (.node (.node (.leaf ⟨[15,50,84,161,200,273],0,[0x11e9685743201,0x1669875643201,0x10b9658743210,0x1448947652310,0x12c9876543210,0x1319687543120,0x1898967453120,0x13b9657842130,0x18e8947653120,0x1689876543120,0x11e9678451320,0x1668967451320,0x1a69876541320,0x1ab9876543210,0x1ac9876543210,0x1ad9867543210,0x1ae9875643120,0x1af9857643210]⟩) (.leaf ⟨[15,52,81,146,161,322,608,896],0x24a3954a839368735608174520127657560165401221043,[]⟩)) (.node (.leaf ⟨[15,50,84,97,145,416,776],0x3b042ab20a381798965784765218765327634561451032410,[0x2409865743210,0x2a19784653201,0x2a27984653201,0x2818967543210,0x2828957643120,0x2e09864751230,0x3099876543210]⟩) (.leaf ⟨[15,52,82,161,200,273,352,642,772],0x1442a179a53987865837654574326546524031320021,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,100,896],0x42ab1ab5098187529063781384276598657475136432765403210,[0x7c9874653210,0x7c9784653210,0x7c7984653210,0x7c9876453201,0x7c9786453201,0x7c7986453201,0x7c9876543021,0x7c9786543021,0x7c7986543021,0xd49876542310,0xd49786542310,0xd47986542310,0xd49876452130,0xd49786452130,0xd47986452130,0xd49874652103,0xd49784652103,0xd47984652103]⟩) (.leaf ⟨[15,50,81,161,194,276,548,832],0x24ab3a08179947608658176325437651625653401242130,[0x3639857643210,0x3618957463201]⟩)) (.node (.leaf ⟨[15,81,98,148,168,274,545],0x45aa012983387469388735126754750624064561542201103,[0x25d9784653102,0x2627984563120,0x2bf9876543201,0x2629784651302,0x25d7984561320,0x2bf8976452310,0x2c49865743201,0x2c48965472310,0x2c59876543210,0x2c69867543210]⟩) (.leaf ⟨[15,52,88,146,161,321,608,770],0x32ba5197a4689315866374259865432754765401203021,[0x3709648753021,0x3777948653012,0x37e9647850321,0x3837948650312]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,388,769],0x533aa98184792b68b056b17826542765437614536543210210,[0x14a9578463201,0x1535798463210,0x1e55648973201,0x14c5698743120,0x1555689473120,0x1775794863021,0x1ef9857641320,0x19b9587641320,0x1b85698741320,0x1b69578461230,0x1ce5798461320,0x1f19574861320,0x2015794861320,0x1fa6549872130,0x2167659843120]⟩) (.leaf ⟨[15,50,84,161,200,273,352,642],0x2a419b97a3898486053276541765437425651430312210,[0x3929876543210,0x3939876542310]⟩)) (.leaf ⟨[15,84,97,145,304,386,546],0x230ab5ba90974658391613874265871254765465432102130,[0x2c28947653120,0x2fd9687543021,0x3069854762310,0x3299684753210,0x3237984563210,0x3207948562310,0x3359678453210,0x3369865743210,0x3379786453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,164,193],0,[0x679867453210,0x678967453210,0x679845673210,0x678945673210,0x729875643210,0x679876543120,0x678976543120,0x679854763120,0x678954763120,0x729857463120,0x769846751320,0x829875643210,0x828975643210,0x769875461320,0x829857463120,0x828957463120,0x829864753210,0x828964753210,0x829846573120,0x828946573120,0x8e9876543210,0x8f9846753210,0x8f8946753210,0x909875643210,0x8f9875463210,0x8f8975463210,0x909857463120,0x909864753210,0x909846573120]⟩) (.leaf ⟨[15,49,82,164,200,352,656],0xb0352940b298a6287434b1957516a9984a37615723a0681b0,[0x3509876543210,0x3509875642301,0x3508957462031,0x3508954760213]⟩)) (.node (.leaf ⟨[15,52,81,146,161,322,608],0x21304990285a6a95864737821465487653756261530143210,[0x2599857643120,0x25f8957643120,0x26d9876543210,0x2729857643210,0x2768957643210,0x2829875643210,0x2849876543210]⟩) (.leaf ⟨[15,52,88,145,162,321,608,770],0x4a295198a4738697508314657265431654652430123210,[0x36e9648753021,0x37a7948653012,0x3619647850321,0x3887948650321]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,448,784],0xa322945a5499876287213086745018376547645316054101302,[0x1597985643201,0x15b7948653210,0x1869875463120,0x1bd9678453210,0x1be6978453210,0x1d97985643210,0x1db8947653210,0x1869875461320,0x1bd9678452310,0x1be6978452310,0x1d97985642310,0x1db8947652310,0x1e08976453210]⟩) (.leaf ⟨[15,81,98,148,161,274,292,704],0xb13209498a6594808768127635437647541625401332210,[0x3899678543102]⟩)) (.node (.leaf ⟨[15,49,82,164,193,280,800],0x3b1a4398b947a26765091763528635487265465140221130,[0x2b59758643210,0x2b98947653210,0x2b09685743120,0x2b28974653120,0x30c9875641320,0x3168947651230]⟩) (.leaf ⟨[15,81,146,224,289,324,546,648,784],0x18ba3b042a4075636859a1329584942875a9075716ab0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,386],0,[0x1009867543120,0x1169786453120,0x1178976543120,0x1189857643210,0x1199876543210,0x11a9867452310,0x11b9876543210,0x11c8976543210,0x11d9865743210,0x11e9875643210,0x11f8975643210,0x1209857643210,0x1219867543210,0x1229867543210,0x1239876543210,0x1249865743210,0x1259875643210]⟩) (.leaf ⟨[15,49,82,148,193,290,548,832],0x4bbaa18329640798568321765437457635126501242130,[0x3709857643210,0x36e8957643120]⟩)) (.node (.leaf ⟨[15,49,84,168,193,274,546],0x2b130a84799a2859277652183764476531036565044110032,[0x2aa9857643120,0x2ae7958463120,0x2a97698543201,0x2ae9785641320,0x2aa8975461320,0x2a96789452301,0x2e89876543210,0x2e88967452310]⟩) (.leaf ⟨[15,49,82,162,193,276,296,584,644],0x4aa46913327537685362954185467517625010242013,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,328,656],0x1230a839ba8b5904765b6827654671543b56413765243012210,[0x1a29864753210,0x1b57985643210,0x1ca9748653120,0x1ff8796542310,0x1a39687453201,0x1b46978453201,0x1cc9857643201,0x1d28795642301,0x1f07985643012,0x20f9786543021,0x1ef6978450231,0x2288976453210,0x2299876543210]⟩) (.leaf ⟨[15,50,81,148,161,328,608,770],0x3ab92180a4695478638247651376526753461520134210,[0x39b8957642310]⟩)) (.leaf ⟨[15,81,146,196,289,546,784],0x3ab41975a296930758621876543872154653476540123210,[0x3139875462310,0x3138957462301,0x3239674852310,0x3436974852301,0x3439647852310,0x3236947852301]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,224],0,[0x279784653210,0x277984653210,0x339876543210,0x338976543210,0x349876543210,0x279786453201,0x277986453201,0x339875643201,0x338975643201,0x349875643201,0x3f9876543210,0x409786543210,0x407986543210,0x489786453210,0x487986453210,0x489784653201,0x487984653201,0x4e9876543210,0x4e8976543210,0x4f9876543210,0x3f9876542310,0x409786542310,0x407986542310,0x489786452310,0x487986452310,0x489784652301,0x487984652301,0x4e9876542310,0x4e8976542310,0x4f9876542310,0x519876543210,0x518976543210,0x529876543210,0x549876453210,0x549874653201,0x559876543210]⟩) (.leaf ⟨[15,81,161,274,352,548,656],0x7b840529ba50632538964132578465121b24866179197aab0,[0x2d99854763210,0x3025984763201,0x2d98945673120,0x3029548673021,0x33c9854761320,0x3515984671230,0x3519548761320,0x3585498761320]⟩)) (.node (.leaf ⟨[15,49,82,162,193,352,656],0x623b805b1024345a0575b946a84a1265931973976497a8b10,[0x2559876543210,0x2559876542310]⟩) (.leaf ⟨[15,52,88,145,194,289,546,832],0x4a14a27883590698577163543726452654651403213210,[0x3659748653021,0x3877948653012,0x3749847650321,0x3798947650312]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,324,648],0x142a099437b825a726296578375413856040716546534011032,[0x10a9854763210,0x1467984652301,0x1469748563201,0x1739876543210,0x11c8957643120,0x1686978543120,0x18f7968453120,0x18f9786541320,0x11c9875461320,0x1689687451320,0x1cd9857643210,0x1ce9876543210,0x1cd8975462310,0x1ce8967452310]⟩) (.leaf ⟨[15,50,84,104,145,289,448,642],0x213bab4a89598617659376548652347245653401022031,[0x3839876543210,0x3889786452310]⟩)) (.node (.leaf ⟨[15,52,82,161,321,400,546],0x102b39ab49a83805659728176543376254654176543012210,[0x2a69864753021,0x2487894563102,0x26d7958463012,0x2907698453012,0x3179854762310,0x3167985463201,0x31a7968453201,0x31c8697453201,0x3229876453201]⟩) (.leaf ⟨[15,52,81,161,200,274,352,642,772],0x3b21ba7a959467804837625625317454615420313210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,98,208,784],0x403a03a8b8942985676bb273164521b7653476245317654310120,[0xa29784653210,0xa27984653210,0xca9867543210,0xca8967543210,0xcb9876543201,0xcb8976543201,0xdc9876453210,0xdd9786453210,0xdd7986453210,0xed9784653201,0xed7984653201,0xf69876543210,0xf68976543210,0xdc9876452310,0xdd9786452310,0xdd7986452310,0xed9784652301,0xed7984652301,0xf69876542310,0xf68976542310,0xf89876453210,0xf88976453210]⟩) (.leaf ⟨[15,49,82,162,193,352,400,772],0x3a43a18657296840982761535273461746765215043210,[]⟩)) (.node (.leaf ⟨[15,82,97,145,304,388,546],0x2105bab8909865a4796383726415376254753461542102310,[0x26c7984563201,0x27d9854762310,0x29a9684752310,0x2817984562301,0x2d28947652310,0x2d88697452310,0x2d98974653210,0x2db9786543210]⟩) (.leaf ⟨[15,49,146,224,292,336,577,896],0x1ab45967a3581692873465287654753624365420301021,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,104,148,896],0xb1249a450982963780586635274284365817564376154011320,[0x17c9865743210,0x1819784652310,0x1817984652310,0x17c9867543201,0x1819786452301,0x1817986452301,0x1999876543021,0x1998976543021,0x1999875643012,0x1998975643012]⟩) (.leaf ⟨[15,50,97,145,322,388,592,672],0x3250a3a9716508684921734654785238675146540122310,[0x3999485763201]⟩)) (.leaf ⟨[15,50,145,196,289,336,608],0x40a194a385589068732198764532765476524365142031210,[0x2529648753210,0x2d09847653201,0x2db9587643210,0x3379487653120,0x3279548761320,0x3389847653210,0x33d9587643210,0x3419758643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,224,769],0x40330a1985982874bb856712b736542b756413762453654310120,[0x6c8697453201,0x6c6897453201,0xa89875643201,0xa88975643201,0xac9876543210,0x8b8597643120,0x8b5897643120,0x988697453120,0x986897453120,0xba8694753210,0xba6894753210,0xc49876543210,0xc48976543210,0xac9876542310,0x8b8597641320,0x8b5897641320,0x988697451320,0x986897451320,0xba8694752310,0xba6894752310,0xc49876542310,0xc48976542310,0xc79876543210,0xc78976543210]⟩) (.leaf ⟨[15,145,224,290,336,560,580],0x1245aab79ba6991239847563862458763547653420320101,[0x3545498763210,0x3545948673201,0x3549546873021,0x35d9546870321,0x35d5948670231,0x35d5498760213,0x35e8759643210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,290,704],0x4332ab491a82976a65091872453781635876565240113240,[0x2599876543210,0x2609786453201,0x2a09876543210,0x2a29786453201]⟩) (.leaf ⟨[15,49,82,164,193,352,656,776],0x820456b19340a6743175632a952b63687495136b98a71b0,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,200,769],0x23a13a8b59b292476b85628b73547615431764536543010012,[0x12c9867453201,0x12c8967453201,0x1a69845672301,0x1a68945672301,0x12c9876543021,0x12c8976543021,0x1a69854762031,0x1a68954762031,0x1689875640321,0x1688975640321,0x1689857460231,0x1688957460231,0x1fd9857643120,0x1fd8957643120,0x1fd9875463210,0x1fd8975463210]⟩) (.leaf ⟨[15,81,98,148,161,274,296,704],0x13a205498a4797808758265347316545641652401332210,[0x38d9687543201]⟩)) (.leaf ⟨[15,50,81,148,224,289,776],0x3b49ba982187a37960572365418635487265465411202310,[0x24e9785643210,0x29c8975643210,0x2b69768543201,0x2f39867543201,0x2b69785643120,0x2f38975643120]⟩))) (.node (.node (.node (.leaf ⟨[15,50,97,208,273,642],0x10240a3b9ba92a9387856738625419871635467542654130120,[0x16a9867453201,0x1619687453210,0x16b6987453201,0x16f9785643210,0x1767984653201,0x1749658743210,0x1757698543210,0x16a9867452301,0x1619687452310,0x16b6987452301,0x16f9785642310,0x1767984652301,0x1749658742310,0x1757698542310,0x1789768543210,0x1798697543210,0x17a9875643210]⟩) (.leaf ⟨[15,56,81,98,148,161,324,642],0x123a099478a435863398602716547507652651402211043,[0x3759876543210]⟩)) (.node (.leaf ⟨[15,81,100,146,304,385,546],0x120ab9ba40985658796383721465376154754362541302210,[0x2c37948653102,0x2fd9578643201,0x2e29854762310,0x2f99684752310,0x2fe7984653201,0x2f47948652301,0x3019578643210,0x3028965743210,0x3039786543210]⟩) (.leaf ⟨[15,50,104,148,161,273,322,580,896],0x4bb1a39462a768950726514384567351625012342310,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,400,772],0xb022495719a65087683a1984765376524865314736524103210,[0x1d69685743210,0x1d76894753210,0x2156759843210,0x1d69687543201,0x1d76897453201,0x2156758943201,0x2289687541320,0x2296897451320,0x2289685741302,0x2296894751302,0x2326759840321]⟩) (.leaf ⟨[15,49,148,193,290,328,530,608],0xa12b9ba859389478063276541746525614653402132310,[0x38f5498673102,0x39c6958742310,0x39d9876543210]⟩)) (.leaf ⟨[15,49,82,148,352,672,769],0x344bb38a2979a89052187635478615467534216542102130,[0x3228659743201,0x3226895743021,0x34a9865743210,0x34b6895742310,0x34b8659742130]⟩))))))

private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,194],0,[0xb9564873210,0xb5964873210,0xb9546873210,0xb5946873210,0xc7698543210,0xb9587643201,0xb5987643201,0xb9587463201,0xb5987463201,0xc7654983201,0x119875643021,0x119857643021,0x129687543120,0x126987543120,0x119875463021,0x119857463021,0x129687453120,0x126987453120,0x129654873102,0x126954873102,0x129645873102,0x126945873102,0x179876543210,0x119875640321,0x119857640321,0x129687541320,0x126987541320,0x119875460321,0x119857460321,0x129687451320,0x126987451320,0x129654871302,0x126954871302,0x129645871302,0x126945871302,0x179876542310,0x189875643210,0x188975643210,0x189857643210,0x188957643210,0x199876543210,0x189875463210,0x188975463210,0x189857463210,0x188957463210,0x199876453210,0x199854763201,0x199845763201]⟩) (.leaf ⟨[15,50,84,152,224,289,577],0xa044038129578639958629714518576472654336541203210,[0x2f99867542301,0x3298956742301,0x2d19876543210,0x3299857642031,0x2f98965742031,0x2d18975643120,0x2ff9876541320,0x3559876543210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,448],0,[0x23d9876543210,0x2409876543210]⟩) (.leaf ⟨[15,50,145,224,289,336,578,896],0x3aa2955384678021486753198746256753465112430210,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,145,289,584],0x42b0a381a99285a982657621376543576047615436054013102,[0x11f8965743201,0x13a9785643201,0x10d9758643210,0x12c7956843201,0x1478697543201,0x1329867543021,0x1887986543021,0x13d9758643120,0x1677956843021,0x1918697543021,0x15f9867541320,0x16e9758641320,0x1b09876543210,0x1b18976543210,0x1b29875643120,0x1b39876543210]⟩) (.leaf ⟨[15,52,81,98,146,289,392,580],0x4ab299432187a962682583765435461753761501004312,[]⟩)) (.node (.leaf ⟨[15,50,84,97,145,416,704],0xb3a5392742894275628014576309763518476561500143102,[0x2e69876543210,0x2e68975643120,0x3099876543210]⟩) (.leaf ⟨[15,50,88,164,193,273,352,642,772],0x12a34179488a67956287654375456426543031202301,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,200],0,[0x849864752310,0x848964752310,0x849846572130,0x848946572130,0xb49876543210,0x849867453201,0x848967453201,0x849845671203,0x848945671203,0xb49875642301,0x849876543021,0x848976543021,0x849854761023,0x848954761023,0xb49857462031,0x849875640312,0x848975640312,0x849857460132,0x848957460132,0xb49854760213,0xe19857643120,0xe18957643120,0xe29876543210,0xe19875463210,0xe18975463210,0xe29867453120,0xe29864751302,0xe29846571032]⟩) (.leaf ⟨[15,50,97,145,194,276,296,580],0x132ba959809537863834704716547652615605402142103,[0x3649867543201,0x3659876543210]⟩)) (.node (.leaf ⟨[15,50,81,148,200,289,770],0x530b49ba38297a98136375182654716054275406541202103,[0x25b9876543021,0x2637698453120,0x2719685743120,0x2be8965743021,0x26b7698452310,0x2c79876543210,0x2c89867543210]⟩) (.leaf ⟨[15,112,145,162,276,322,548,577],0x23398a26b4859467b581b73654b7435643654310011022,[0x3a19548763201,0x3a15948673210,0x3a14596783021,0x3a56854973210]⟩))) (.node (.node (.leaf ⟨[15,81,146,224,289,560],0x20bb025a84195378a6793162745319876548765426543310120,[0x1579784653210,0x1788975643201,0x1eb7698543210,0x1d59784653120,0x2028975643210,0x2099748653210,0x2108957643210,0x2157698543210,0x1d59784651320,0x2028975642310,0x2099748652310,0x2108957642310,0x2157698542310,0x2179876543210,0x2189867543210]⟩) (.leaf ⟨[15,81,98,148,168,274,545,832],0x12ab90397486a0696858275343761547415652403312210,[]⟩)) (.leaf ⟨[15,49,84,193,290,642,784],0x94a34291a788930658721876453376154765465240123210,[0x2449857463120,0x2c16798453012,0x2c39547863021,0x3079875462310,0x30c9857462310,0x31e5789462301,0x32a9684753210,0x3245974862310,0x31f9548762310,0x3377985463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,324],0,[0x609864753210,0x687894653201,0x699758463210,0x6a8967453210,0x739785643210,0x649857643120,0x717895643120,0x7e8976453120,0x919876543120,0x789867542310,0x819685741320,0x837986542310,0x779875461320,0x849687452310,0x868976452310,0x829854761320,0x928794653210,0x939876543210,0x949876543210,0x959785643210,0x969876543210,0x979876543210,0x989785643210,0x999875463210,0x9a9786453210,0x9b9874653210,0x9c9876543210]⟩) (.leaf ⟨[15,81,98,148,168,304,832],0x2104bba46087a593989327656175438761547652343012210,[0x32d9847652130,0x32e8947652130,0x32d9847561203,0x32e8947561203]⟩)) (.node (.leaf ⟨[15,52,82,97,145,386,800],0x2b3ab5819640a47863792183765487625734561520143210,[0x23a9865743120,0x2599784653021,0x2608975643120,0x2648957643120,0x26e9864752310,0x2739784653210,0x2778975643210,0x2809857643210,0x2839865743210]⟩) (.leaf ⟨[15,49,82,148,168,321,608,896],0x4a29b8a469388650318754726415173654652410323210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,385,642],0x4210a498a795259827723868367401510765465343654013102,[0x1189857643021,0x1199786543021,0x1197985643012,0x1e19758643210,0x1879857642310,0x18f9587642310,0x18f5986742301,0x18c9857462310,0x19c9786453210,0x1e27986453201,0x18c8954762301,0x1e29784653210,0x19c7984653201,0x1e39857643210,0x1e49857643210,0x1e59876453210,0x1e58974653201]⟩) (.leaf ⟨[15,81,98,148,161,274,548,776],0xa21a398698734437573621765484526541765401220013,[0x3758945673210,0x38b9865743210,0x38b8956473120]⟩)) (.node (.leaf ⟨[15,82,97,145,164,280,800],0x3b2a4198b6470a3795692763518635487165465240123120,[0x2739648752301,0x2998947653210,0x2af9684753120,0x2b18974653120,0x26e9854761320,0x30c8974651320,0x2e88947651230,0x3279865743210,0x3289865743210]⟩) (.leaf ⟨[15,81,161,274,352,388,546,580,656],0x1866b049386900747251b96824835384a537a7b5a91b0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,148,290,577],0x2b1a3b192594783761a5189287365438562467457654000321,[0x1269876543210,0x1277986543210,0x1279785643201,0x1288796543210,0x1298795462310,0x12a9867543201,0x12b7896452310,0x12a8965743210,0x12b8794652301,0x12c9768543201,0x12c7965843210,0x12d8796542310,0x12e9876543210,0x12f8976543210,0x12f9875643201,0x1309876543210]⟩) (.leaf ⟨[15,50,81,104,148,161,322,772],0x142a35a9709839634387684650227657514605102211403,[0x3679876452310,0x3699876452310]⟩)) (.node (.leaf ⟨[15,52,82,104,145,289,642],0x14b20a943a839783763958061754572614725465800122103,[0x25a8965743012,0x2789785643021,0x2708975643012,0x2419768543120,0x2939786543120,0x2ae9867541320,0x2e99876542310,0x2ea9876543210,0x2eb9876543210]⟩) (.leaf ⟨[15,50,97,145,194,276,296,580,896],0x3ab412986a9488570216754436567257651013243210,[]⟩))) (.node (.node (.leaf ⟨[15,81,98,148,296,560],0x1230a9308ba94769855b6827954671534b56413765243012210,[0x1cb9876543210,0x1cf8976543210,0x2008796452310,0x1cb9786452301,0x2008976543201,0x1cf8796452301,0x19f9784563012,0x1b07984653021,0x20e8796453012,0x19f9874650321,0x1b07894560312,0x20e8976540321,0x2269874653210,0x2288975643210,0x2288795462301,0x22a9876543210]⟩) (.leaf ⟨[15,52,81,146,161,328,608,770],0x34ba8290795137a8749187654765132645652310243120,[0x36b9648753021,0x36c7948653021,0x3917948652310]⟩)) (.leaf ⟨[15,49,84,98,385,642,784],0x324bba1897559860a3691734625856134275476540123210,[0x2649857463021,0x26c9687453021,0x26d6987453012,0x30b9857462310,0x3199587462310,0x31a5987462301,0x3148954762301,0x3449684753210,0x3246984753201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,416],0,[0x299875643210,0x299785643210,0x2a7985643210,0x357968543210,0x357698543210,0x286987453201,0x368967543201,0x368697543201,0x409867543120,0x409687543120,0x417986543210,0x439876453120,0x496987453120,0x4a9875643201,0x4a9785643201,0x4b7985643201,0x508967543210,0x508697543210,0x409867541320,0x409687541320,0x417986542310,0x439876451320,0x496987451320,0x4a9875642301,0x4a9785642301,0x4b7985642301,0x508967542310,0x508697542310,0x538967543210,0x538697543210,0x547986453210,0x569876543210,0x569786543210]⟩) (.leaf ⟨[15,97,176,196,273,530,800],0x524b1a78a905967362187634538615487654265433122010,[0x2cf8594763210,0x3049658743210,0x3318594761230,0x34b5894761320,0x3539658741230,0x3596958742310]⟩)) (.node (.leaf ⟨[15,81,98,146,161,304,832],0x302ba9032a985876742487651341987625756416531041320,[0x2529847563210,0x2538947563210,0x2529847562310,0x2538947562310]⟩) (.leaf ⟨[15,52,81,161,200,274,352,642],0x3bba5a9492818657062176548621547354654310232130,[0x3949876543210,0x3959875642310]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,321,648],0x14220aab9ba8539782963728314657856040765346514031102,[0x10d9687453210,0x1456978453201,0x14d9547683201,0x1517594862310,0x1219587643120,0x1676978543021,0x1917984653021,0x1c39578463120,0x1609586741320,0x15d9875461320,0x1679587461230,0x1cf9857643120,0x1d09875643210,0x1d18975463210,0x1d29867453120]⟩) (.leaf ⟨[15,50,84,104,145,289,642,832],0x2ab8493a78516716579385643276547425653410022031,[0x37e9768543120,0x3879768451320]⟩)) (.node (.leaf ⟨[15,84,97,145,274,416,546],0x1b9a3b94a295783580621873654756214675436542012130,[0x2908957643120,0x2c27598643102,0x3069864753210,0x3109684753210,0x3137985643210,0x31d8967543210,0x3208697543201,0x3218975643210,0x3228795643210]⟩) (.leaf ⟨[15,49,88,164,193,274,352,642,772],0xa3125a76579468906715643381527454625410332210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,224,896],0x403308aa948982b6b857b276315421b7654317645376524310210,[0xa39784653210,0xa37984653210,0xa39786453201,0xa37986453201,0xdc9857643021,0xde9786543210,0xde7986543210,0xee9786453120,0xee7986453120,0xee9784653102,0xee7984653102,0xdc9857640321,0xde9786542310,0xde7986542310,0xee9786451320,0xee7986451320,0xee9784651302,0xee7984651302]⟩) (.leaf ⟨[15,49,82,162,193,352,656,772],0x73650b399a415aa8241b3a589691723825b2491806871b0,[]⟩)) (.node (.leaf ⟨[15,50,97,145,322,644,784],0x324a9361498a965058721875643873524765465410122310,[0x26d9587463201,0x27e8957462310,0x2829687452301,0x29b6978452310,0x2b29854762310,0x2ce6984752310,0x2d17649852301,0x2da9758463210]⟩) (.leaf ⟨[15,50,84,152,224,289,577,896],0x4aa9249873685706827415136574752364615413203210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,224,296],0,[0x1a19785642310,0x1a78975643210,0x1a19758642130,0x1a78957643120,0x1c69876543210,0x1ab9758643102,0x1b08957643102,0x1ef9876543201,0x1ab9785643012,0x1b08975643012,0x1ef9867543021,0x2059876540321,0x2059867540231,0x21d9876543210,0x21d9867543120]⟩) (.leaf ⟨[15,49,82,164,321,386,608,656],0x1bb249aa95586860218764353765147354652430132210,[0x3969465873210,0x3979475863201]⟩)) (.leaf ⟨[15,49,146,193,292,336,608],0x40bba39348a98057613182746528765417653462542011230,[0x3039587643210,0x3219847653120,0x32d9648752310,0x3319847652310,0x33f9587643120,0x3419867543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,193,274,608],0x4310a2a09889b9847b785612b763542b764513765243654301120,[0x6c9857463210,0xa86945783210,0x889875643120,0x8c9857643120,0xad6897543120,0x979857463120,0xb29687453120,0xbc9584763120,0xbd9658743210,0xc37945683120,0xc17598643210,0x889875641320,0x8c9857641320,0xad6897541320,0x979857461320,0xb29687451320,0xbc9584761320,0xbd9658742310,0xc37945681320,0xc17598642310,0xc88957643210,0xca9768453210,0xcc9876543210]⟩) (.leaf ⟨[15,49,194,336,416,608,656],0x30ab51a694608921983576128476537826454763524320110,[0x35b7698543210,0x35b7654983201,0x35e9876543210,0x35e9876542310]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,896],0xb132934052785097a74691842635487561865372650114320,[0x23a9874653102,0x23a9784563120,0x2867984653210,0x26e9875643201,0x26e9785463210,0x2919876543210]⟩) (.leaf ⟨[15,112,161,194,273,292,530,584],0x4a140a9689565277832174658725146354365431322100,[0x3915946783102,0x3919547681320,0x3a47659843210]⟩))) (.node (.node (.leaf ⟨[15,50,100,145,321,648],0x1aa933822b8742b7697265831654b674537165436543001102,[0x12b9854763201,0x1907984563201,0x12d9648753210,0x1e79568743210,0x13d9587643021,0x18f6978543021,0x1469546873120,0x1737594683021,0x12a9875641320,0x12c9587641320,0x1e29586471230,0x1fe8975643210,0x1ff9857643210,0x2009857463210,0x2019876453210]⟩) (.leaf ⟨[15,81,100,152,162,274,289,704],0x421a059a483778909851276543761545634654203213210,[0x3809687453210,0x3809678542301]⟩)) (.leaf ⟨[15,50,81,161,324,400,552],0x204539ba19587407679318643536725487625461542013210,[0x24e9864753210,0x2b87985462301,0x2817958462301,0x2f47698452301,0x3237958463120,0x2b79854761320,0x3319876452310]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,161,448,770],0xb32b1257a4a875697038819672453987651456436524103120,[0x1629857643210,0x16c9587643210,0x16d6987543210,0x1629875463210,0x16c9578463210,0x16d6978453210,0x1776894753210,0x1776849573210,0x1629857642310,0x16c9587642310,0x16d6987542310,0x1629875462310,0x16c9578462310,0x16d6978452310,0x1776894752310,0x1776849572310,0x17a7958643210,0x17a7985463210]⟩) (.leaf ⟨[15,56,82,97,145,292,386,580],0xb0a85352839479873136774160541652645605221041023,[0x36f8975642310,0x3768795462130]⟩)) (.node (.leaf ⟨[15,50,81,196,289,642,784],0x3b12b399a48a950678521876543876524564365140231210,[0x2c15789463201,0x2e39875462310,0x2ed9857462301,0x2f36798452301,0x2fa9684752310,0x2fe6974852301,0x3009548762310,0x3047985463201]⟩) (.leaf ⟨[15,56,81,98,148,161,324,642,776],0x24baa133986837598346254456117657652100422103,[]⟩))) (.node (.node (.leaf ⟨[15,81,162,304,448,532],0x9304318a90b858b6b56167b3524617534725643276543220110,[0x1da6987543120,0x1db6947853120,0x1de6598743120,0x1fc6974853201,0x2136598743102,0x1d89875463021,0x2289875460321,0x22a6987541032,0x2216985742130,0x22b6957841032,0x22e6598741032,0x2337986543120]⟩) (.leaf ⟨[15,52,145,194,289,328,530,608],0x2b1a9b358a894787053176547265435642651403231210,[0x3619548763120,0x36c6958743012,0x38f6498573021,0x37a6947851302,0x39d9658743210]⟩)) (.leaf ⟨[15,50,81,148,352,672,769],0x344b1a8b976a398052183756482671567524376541203210,[0x2e69865743201,0x2cf6895743201,0x3218659743201,0x2d06895743021,0x3499865742130,0x3386895741320,0x34c8659742130]⟩))))))

private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,208],0,[0xd9785643210,0xd7985643210,0xd9758643210,0xd7958643210,0xe7698543210,0x139687543210,0x136987543210,0x149876453210,0x149867453210,0x159687453210,0x156987453210,0x189785643210,0x187985643210,0x189758643210,0x187958643210,0x197698543210,0x139687543120,0x136987543120,0x149876453120,0x149867453120,0x159687453120,0x156987453120,0x189785643120,0x187985643120,0x189758643120,0x187958643120,0x197698543120,0x139687541320,0x136987541320,0x149876451320,0x149867451320,0x159687451320,0x156987451320,0x189785641320,0x187985641320,0x189758641320,0x187958641320,0x197698541320,0x1a9876543210,0x1b9876543210,0x1b8976543210,0x1b9867543210,0x1b8967543210,0x1c9876543210,0x1d9875643210,0x1d9857643210]⟩) (.leaf ⟨[15,50,84,152,321,416,545],0x3bba41295987a36980521764585136467524376542013210,[0x3069865743201,0x2b27894653201,0x2fa7968542301,0x2d27698543201,0x32a7958642031,0x2d38697543021,0x2ee7985640231,0x3007698541320,0x3568976543210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,832],0xb42218039596a498085793851762157624761337640542130,[0x23a9867453210,0x23a8967453210,0x23f9867453210,0x23f8967453210]⟩) (.leaf ⟨[15,52,88,97,145,290,448,642],0x4a39553287a46791061287658721457635653410221430,[0x3919786453120,0x39b9876541320]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,276,584],0x42a8235190b698a987275621367543076546715430854013102,[0x10c9865743210,0x13c9785643201,0x1219758643201,0x12d7958642310,0x1698697543201,0x1329867453120,0x1877986453120,0x13c9865743120,0x1697958643120,0x11f9867451320,0x1659687451320,0x19c9658741230,0x1b49768543210,0x1b58976452310,0x1b68796453210,0x1b79875643210,0x1b89876543210]⟩) (.leaf ⟨[15,49,82,100,148,290,577,896],0x23a49b128651738a463982476578656752463510004321,[]⟩)) (.node (.leaf ⟨[15,50,84,97,145,416,832],0xa233957998282465721458076340876576143501650143102,[0x2838967543210,0x2848967543120,0x3088967543210]⟩) (.leaf ⟨[15,49,82,162,321,388,532,704,800],0x4a59a824817176592873654735465243654310200321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,328],0,[0x829864753210,0x867894652310,0x939758463120,0x958967453120,0xb58695742310,0x829687452301,0x867986453201,0x939574861302,0xb58967543201,0x958694751302,0x819586743012,0x857986543021,0xab7894653012,0xbe9785643012,0x819857640321,0x857895640312,0xab7986450321,0xbe9876540321,0xe39876543210,0xe49876543210,0xe49785642301,0xe59875463210,0xe69786452310,0xe69874653201,0xe79876543210]⟩) (.leaf ⟨[15,81,98,146,161,276,548,776],0x5b1a739708a436238983704176546526054126520142103,[0x35f9854763210,0x3669865743210,0x3668956473210]⟩)) (.node (.leaf ⟨[15,50,97,145,322,388,536],0x410a233a98974538769853716504276514654206542011203,[0x28d6987453210,0x2bf7894653201,0x25c9857462310,0x2629587462301,0x2929854762310,0x2c97968542310,0x2ca9687543201,0x2cb9865743210]⟩) (.leaf ⟨[15,112,161,194,273,324,530,552],0x2339842b7a479858b6b763547165435643654310011022,[0x3835947683102,0x3839546781320,0x3a69847653210]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,385,784],0x27a8b413a4b62317569b8257a416b7254a49563783a60981b0,[0x1569687453210,0x1797986543201,0x1ea9857643210,0x1d39578463120,0x2037986543210,0x2089684753210,0x2117985643210,0x2149758643210,0x1d39578461320,0x2037986542310,0x2089684752310,0x2117985642310,0x2149758642310]⟩) (.leaf ⟨[15,84,104,145,162,274,545,832],0x14ab20984386a0796758316542765347425651403312210,[0x36b9748653102,0x3707948563120,0x3709748651302,0x36b7948561320]⟩)) (.leaf ⟨[15,49,82,148,224,296,769],0x31b493a82a97a95580672853416735487654265142102130,[0x3179758643201,0x31e8957643201,0x3179785643021,0x31e8975643021,0x2d19876540321,0x2d19867540231]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,772],0x5122b47890a9317461881376a3480725392654987654605403201,[0x619875643210,0x6a9785643201,0x6a7985643201,0x6a9758463201,0x6a7958463201,0x709857643120,0x709875463120,0x729854763120,0x799867542310,0x859687542310,0x856987542310,0x799876452310,0x859678452310,0x856978452310,0x8e9875642310,0x959785642310,0x957985642310,0x959758462310,0x957958462310,0x9d9768543210,0x9d7968543210,0x9d9786453210,0x9d7986453210,0x9e9876543210,0x9e8976543210]⟩) (.leaf ⟨[15,49,82,164,328,400,608],0x58963b26a1854a10243b74567462b5b1253897341208a97b0,[0x33e8967453120,0x3518695742310,0x3518967543201,0x33e8694751302,0x3589785643012,0x3589876540321]⟩)) (.node (.leaf ⟨[15,49,82,100,148,290,577],0x241bab397a15239718614928347656532785647650004321,[0x2859876543102,0x2858975643120,0x2858795463210,0x2869876543210]⟩) (.leaf ⟨[15,50,84,145,168,321,608,896],0x24a39b4a069870785812654167425736154653401231320,[]⟩))) (.node (.node (.leaf ⟨[15,52,81,162,322,641],0x133a8a92285792b74b72658b71365471654356436543001102,[0x1279854763021,0x1286984753120,0x1289648573102,0x1e67854963210,0x18b8957642310,0x1e29685742301,0x1a65978642310,0x18b9875462301,0x1a69587462301,0x1e26958472310,0x1899854762310,0x1905964872310,0x1909546782301,0x1e76945783210,0x1e89857643201,0x1e99875643210,0x1e88975463210,0x1e98957463201]⟩) (.leaf ⟨[15,52,81,161,194,274,352,644],0x13a299a459748687052187635436547452654120313210,[0x38b9875643210]⟩)) (.node (.leaf ⟨[15,52,88,161,194,273,770],0x1209aa4933975438765836865410076254725465411002213,[0x2759685743021,0x2ec7895643021,0x2429648753120,0x2bf8947653021,0x28b9687541320,0x30d9687541320,0x2889647850321,0x28e8946750321,0x3299786543210,0x32a9876543210]⟩) (.leaf ⟨[15,81,146,224,289,388,546,584,784],0x762a6b5a5032a31693814a1b96588472495307b4189b0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,52,81,98,146,289],0,[0x1009874653102,0x1009784563120,0x1267984653210,0x1169876543210,0x1179876543201,0x1179786453210,0x11a9875643201,0x11a9785463210,0x1299876543210,0x1319876543210,0x1329876543201,0x1329786453210,0x1339876543210,0x1349876543201,0x1349786453210,0x1359876543210]⟩) (.leaf ⟨[15,49,88,146,164,290,321,580],0xba29137a804935376376808475224656015165402412103,[0x3719748562301,0x3728957641302,0x3739587642310,0x3749876453201]⟩)) (.node (.leaf ⟨[15,52,81,168,194,274,545],0x2041b9ba833978a3759635576024851624715460542201103,[0x25d9785643012,0x2427984563021,0x2aa9758643012,0x27a7958463021,0x2977698543120,0x2699785641302,0x2aa7984561320,0x2ec7896542310,0x2ed9876543210,0x2ee8967453210]⟩) (.leaf ⟨[15,49,82,162,193,276,352,644,776],0x3aa45281978759807716345465265412365210343210,[]⟩))) (.node (.node (.leaf ⟨[15,49,98,196,280,656],0x1340a892ba974805765866b1354b52634769153276543021210,[0x1a59784652310,0x1b77984653210,0x1ca9658741230,0x1d08597641320,0x1cb9647851203,0x2018697542301,0x1a09687452031,0x1b27986453021,0x20f8597641032,0x19d9857460321,0x1b17986450321,0x1f27984650312,0x2279867453210,0x2299786452310,0x22b9785642310]⟩) (.leaf ⟨[15,50,84,97,145,416,704,770],0x4bba94a958377206213876453861256753165421032410,[]⟩)) (.leaf ⟨[15,81,161,274,388,546,580],0x432a6395a84272b69b27581b76534b743564365731001102,[0x30d9786543210,0x30f9657843210,0x30f5796843201,0x30f6975483210,0x30f7569483201,0x30d7954863120,0x30f7584963021,0x30f5748693021,0x30d5479863102,0x3455849763210,0x3458594673210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,896],0x5231a390418ba096276b8578273165498b76543b164537652430210,[0x2a9864753210,0x2a9684753210,0x2a6984753210,0x2a9867453201,0x2a9687453201,0x2a6987453201,0x419857643021,0x419587643021,0x415987643021,0x449876543210,0x4b9867453120,0x4b9687453120,0x4b6987453120,0x4b9864753102,0x4b9684753102,0x4b6984753102,0x419857640321,0x419587640321,0x415987640321,0x449876542310,0x4b9867451320,0x4b9687451320,0x4b6987451320,0x4b9864751302,0x4b9684751302,0x4b6984751302,0x559876543210,0x559786543210,0x557986543210]⟩) (.leaf ⟨[15,98,176,193,273,532,800],0x1a54b379a908926852187536437614585624376543212010,[0x2da9648753210,0x3036948753201,0x2d08594763120,0x2db9648753120,0x3329584761320,0x34c5894761230,0x33d9648751320,0x3526948751230]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,388],0,[0x2569875643201,0x2569785463210,0x2579876543210,0x2589867543102,0x2589687453120,0x2599876543201,0x2599786453210]⟩) (.leaf ⟨[15,84,97,145,168,274,546,832],0x15bb20a47a3690689757813543765142654652403123120,[0x3749758643021,0x3827948563120]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,324,400],0,[0x10e9864753210,0x14a9785643210,0x1549857643210,0x1749586743210,0x1939876543120,0x1c49857643120,0x17e9875461320,0x1ab9687452310,0x1b59876543210,0x1a19854761320,0x1c79785643210,0x1cd9857643210,0x1cf9586743120,0x1d39876543210,0x1d49687543210,0x1d59865743210]⟩) (.leaf ⟨[15,81,98,146,164,276,289,584],0x4ba182a73396593a783612765487545614652400210213,[0x3719548673021,0x3899876543210]⟩)) (.node (.leaf ⟨[15,52,97,145,274,578,896],0x329443a9581a967586021876354875124765465430121230,[0x2489865743120,0x2a78694753012,0x3079867543210,0x3119687543210,0x3146987453210,0x3168964752310,0x3188694752301]⟩) (.leaf ⟨[15,49,82,162,324,385,532,704,800],0xa293145a796850721876354485267153654403213210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,416,704],0x52339aa894262878b562b017365471b0654306745317654301102,[0xa49684753210,0xcc7698543210,0xa46987453201,0xcc6795843201,0xdd9857643021,0xde9687543120,0xde6985743102,0xe09875463021,0xef6987453120,0xef9684753102,0xf78796543210,0xdd9857640321,0xde9687541320,0xde6985741302,0xe09875460321,0xef6987451320,0xef9684751302,0xf78796542310,0xf98796543210]⟩) (.leaf ⟨[15,50,84,97,145,168,322,388],0,[0x3679876543210]⟩)) (.node (.leaf ⟨[15,49,82,162,321,400,608],0x9576b34aba82758106b187536a362a7b4584a5234809117b0,[0x2d99876543201,0x2d99785643210,0x2d99876542301,0x2d99785642310]⟩) (.leaf ⟨[15,50,84,152,289,448,577,672],0xa49a642598376750217465381574752364165403123210,[0x3996798543201,0x3997695843021,0x39f6598741320]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,296,608],0x52a023b019a4879768957639254168425387654716543013120,[0x1829875643210,0x1a29785642310,0x1a49768542130,0x1a98967543120,0x1c78697451320,0x1ae9768543201,0x1b28967543201,0x1f08697452301,0x1ac9785643012,0x1f18697452031,0x1f69875640312,0x2068967540231,0x21e9876543210,0x21f9876543210]⟩) (.leaf ⟨[15,52,81,162,322,385,608,656],0x1bba4a2597980865218746533761547354652403321120,[0x3869456783210,0x38a9456783210]⟩)) (.leaf ⟨[15,50,97,145,336,416,580],0x2036ba109b56a989848421735647326536725471651403210,[0x2d48967453210,0x3048795643201,0x3398976453210,0x3408795643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,145,321,608],0x3210a3508ba9498678b75612b76354b7621543765432654301210,[0x6e9854763201,0x6f9648753210,0x757958643201,0xa85496783201,0x899875643120,0x8d9587643120,0xae6987543210,0xb39867453210,0xba9587463120,0x9a9854763120,0x9c9547863120,0xb77958643210,0xc46495783120,0x899875641320,0x8d9587641320,0xae6987542310,0xb39867452310,0xba9587461320,0x9a9854761320,0x9c9547861320,0xb77958642310,0xc46495781320,0xc98597643210,0xcb9768453210,0xcc9657843210]⟩) (.leaf ⟨[15,49,82,100,148,162,193,776],0xb3a42081350411729715696274365988467237506543201,[]⟩)) (.node (.leaf ⟨[15,81,98,146,164,276,289],0,[0x26f9845763201,0x26f9485673210,0x2969876543210,0x26f9548673021,0x2969768543102,0x2969678453120,0x2a39876543210,0x2a49876453201,0x2a49786543210,0x2a49678543021]⟩) (.leaf ⟨[15,52,81,161,322,400,608,642],0x8a5b07733212464639a24b5815143271b7a67916089ab90,[0x39e7698543021,0x3a49754863210]⟩))) (.node (.node (.leaf ⟨[15,49,98,208,276,641],0x13a123a8598bb87649b582b796542765437645236543001021,[0x1e89658743201,0x1e97698543210,0x12e9867453120,0x12f6987453120,0x1e87984653120,0x1a78957461320,0x1ec9687451230,0x1a96987451320,0x1fd9785643210,0x2007984652310,0x1fe9658742130,0x1ff7689542130,0x2029867453210,0x2039786453210,0x2049875643210]⟩) (.leaf ⟨[15,49,84,162,193,274,352,648],0xba21949894583678063276541736545641652410332210,[0x38e9786543210]⟩)) (.leaf ⟨[15,50,81,164,328,400,545],0xb0584219aa893507696823764537165472635461543012210,[0x2b79864753201,0x24f7894562310,0x2827968453201,0x29d7698452301,0x2b97985463120,0x2f57698453120,0x3247958461230,0x3328976453210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,100,152,161],0,[0x1029875643210,0x11a9876453210,0x11a8976453210,0x11a9867542310,0x11a8967542310,0x15c9876543210,0x11d9867453120,0x11d8967453120,0x15e9876453120,0x11d9876541320,0x11d8976541320,0x15e9867541320,0x17b9876543210,0x17b8976543210,0x17c9876453210,0x17c9867542310]⟩) (.leaf ⟨[15,50,84,97,145,296,448,642],0x423a959a58987481061437652761357652635410221430,[0x3779876543210]⟩)) (.node (.leaf ⟨[15,82,97,148,304,385,546],0xb10a4283a0a93798557621876543357641625476543102210,[0x2ac9584763021,0x26d7984563102,0x2fd8697453210,0x2ea9854762310,0x2f19584762310,0x2e47984562301,0x3008947653201,0x3018697452301,0x3029874653201,0x3049786453210]⟩) (.leaf ⟨[15,49,84,104,146,290,388,577,648],0xa2358941a73537649368145285467157625041022013,[]⟩))) (.node (.node (.leaf ⟨[15,49,98,208,388,784],0x104433a8a96b80b7598b27691452b9534671543765823210210,[0x1d59584763210,0x1de8974653210,0x2158947653120,0x2168947653201,0x1f56897453021,0x2128974653012,0x21d9857460321,0x21e9587460321,0x2207986452310,0x2279584760312,0x22e8974652301,0x2329847652130,0x2339857463210]⟩) (.leaf ⟨[15,50,84,145,224,289,578,896],0xbaa2934978475806213876541764523654654112302310,[]⟩)) (.leaf ⟨[15,50,84,152,161,321,608],0x2bb431a98586a37958061724537165482654376540123210,[0x27c9857642301,0x2e28957642301,0x3439876543210,0x2b09857642031,0x3108957642031,0x2fe9875643120,0x3449876541320,0x34d9876543210]⟩))))))

private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,448],0,[0xe5984763210,0xe5948763210,0xe5498763210,0x159875643201,0x159857643201,0x159587643201,0x166987543210,0x159875463201,0x159857463201,0x159587463201,0x166987453210,0x195984763201,0x195948763201,0x195498763201,0x159875643021,0x159857643021,0x159587643021,0x166987543120,0x159875463021,0x159857463021,0x159587463021,0x166987453120,0x195984763021,0x195948763021,0x195498763021,0x159875640321,0x159857640321,0x159587640321,0x166987541320,0x159875460321,0x159857460321,0x159587460321,0x166987451320,0x195984760321,0x195948760321,0x195498760321,0x1d7985643210,0x1d7958643210,0x1d7598643210,0x1d7985463210,0x1d7958463210,0x1d7598463210]⟩) (.leaf ⟨[15,50,84,152,289,577,896],0x3a14b25987a3860856721764598531467254376540123210,[0x3078964753201,0x2b18694753201,0x3079867453021,0x2b16897453021,0x2e78795460321,0x2ed6897450321,0x2ed8694750231,0x3559876543210]⟩)) (.node (.leaf ⟨[15,50,81,161,194,276,548],0x14220a3a98b963a4727852937601548765061565340141032,[0x2419875643201,0x2428975463210,0x2429857643210,0x2418957463201,0x2439876543120,0x2449876543210,0x2448967453210]⟩) (.leaf ⟨[15,52,81,104,161,274,642,832],0x3425ba089a3817609877431651864256745265301242130,[0x37b9768543021,0x37c9867451320]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,224,289],0,[0x10e9785643210,0x12e8975643210,0x13e9768543201,0x16a9867543201,0x1489876543210,0x13e9785643120,0x16a8975643120,0x1929876543120,0x1a19786542310,0x1a79876543210,0x1ab9768543210,0x1b09867543210,0x1b49876543210,0x1b99876543210,0x1ba9867543210]⟩) (.leaf ⟨[15,52,81,161,194,274,296,580],0x3a196b297a439386785381765427545624651402010213,[0x37d8964753210,0x37e9876543210]⟩)) (.node (.leaf ⟨[15,52,81,146,200,289,546],0x2b4a109a38398743765873172654756412605406541202103,[0x2419785643021,0x2877985643012,0x2879758643021,0x2417958643012,0x2637698453210,0x30a9876542310,0x30b9876543210,0x30b8967543201]⟩) (.leaf ⟨[15,52,97,145,194,274,296,580,896],0x2bbaa319491655876823654375476546542100320321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,776],0x42331a09859b27827b4685721b3654b5460307645376154301102,[0x8e9876543210,0x949785643210,0x947985643210,0x949758463120,0x947958463120,0x839678453201,0x836978453201,0xb59748563102,0xb57948563102,0x839687543021,0x836987543021,0xb59784653012,0xb57984653012,0xa99857640231,0xa99875460321,0xb49854760213,0xe89768543120,0xe87968543120,0xe89786453210,0xe87986453210,0xe99876543210,0xe98976543210]⟩) (.leaf ⟨[15,49,82,162,193,276,352,644],0x435baa9621994878058271356437651654652310242310,[0x3669876543210]⟩)) (.node (.leaf ⟨[15,49,98,148,321,392,530],0x430ab1ba98943938626835217654726504074516542021103,[0x2619587463120,0x25e6987453102,0x2a57894653201,0x2c06579843021,0x2676987452301,0x2ab7894652301,0x2cc7968543201,0x2cd9687543210,0x2ce9865743210]⟩) (.leaf ⟨[15,52,81,162,322,400,608,641],0x2506b893072b853174923a568a54783863a7a421a097b90,[0x3a57854963210,0x3a66945783210]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,400,769],0x502241bab985a06798383764215319876546753247654103120,[0x1589687543201,0x1596897453201,0x1eb6758943201,0x1d89687543120,0x1d96897453120,0x20a9685743210,0x20b6895743210,0x2166759843120,0x1d89687541320,0x1d96897451320,0x20a9685742310,0x20b6895742310,0x2166759841320]⟩) (.leaf ⟨[15,50,81,148,200,289,608,770],0xa3192a9858747696503276548165427453651420313210,[]⟩)) (.leaf ⟨[15,49,82,164,321,400,552],0x2044318a9a987908657618735435764276352461542021130,[0x2fe7968453201,0x2d28697452310,0x3187894563120,0x3207598462130,0x3179864751320,0x3389876453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,97,145,336],0,[0x629865743210,0x6d7984653210,0x6b9758643210,0x6c8967543210,0x749786543210,0x7a9867453210,0x879786453210,0x888976453210,0x8f9874653210,0x998975643210,0x969867543210,0x978967543210,0x9d9786543210,0x7a9867452310,0x879786452310,0x888976452310,0x8f9874652310,0x998975642310,0x969867542310,0x978967542310,0x9d9786542310,0x9f9867543210,0xa08967543210,0xa19786543210,0xa29875643210,0xa39876543210]⟩) (.leaf ⟨[15,49,146,196,296,336,608],0x20a5913897b4a069561385646724538176547653423021210,[0x3279648752310,0x3328947653210,0x3409487651320,0x3529587642301,0x3599487651032,0x34c9847650312,0x35c9768542310]⟩)) (.node (.leaf ⟨[15,49,82,164,193,276,546],0x122b3a398ba7689425862918763543754765465410001132,[0x2879875643120,0x2888975463210,0x2889857643120,0x2878957463210,0x2899876543102,0x28a9876543210,0x28a8967453120]⟩) (.leaf ⟨[15,50,81,161,196,280,352,896],0x4aa3849285976507713654286514172654365410232130,[]⟩))) (.node (.node (.leaf ⟨[15,97,162,208,273,530],0x10a903485b8427a986b7572b516342b71654356436543120210,[0x1959687453210,0x1956978453201,0x1c49684753210,0x1e86984753201,0x1e89648753210,0x1c46948753201,0x1e47698543210,0x1959687452310,0x1956978452301,0x1c49684752310,0x1e86984752301,0x1e89648752310,0x1c46948752301,0x1e47698542310,0x1ea7698543210,0x1eb9875643210,0x1eb8957643201]⟩) (.leaf ⟨[15,81,98,148,161,274,548,832],0x23a190798b65a0458769127635483547451654201332210,[0x3879857643210,0x37b8957463120]⟩)) (.leaf ⟨[15,50,81,148,224,289,584],0x402b0359a19a8a89678523765431765475643216541202310,[0x2ba9867543210,0x2f18956743201,0x2c99876543210,0x31b9876543120,0x3299867541320,0x32b9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,84,162,193,274],0,[0x1169687543102,0x1278967453210,0x1369758643210,0x1379857643210,0x1389876543210,0x11d9875462310,0x11b9678452301,0x12b9867543210,0x1399685743210,0x13a9875643210,0x13b9758642310,0x13c9857643210,0x13d9876543210,0x13e9876543210,0x13f9876543210,0x1409867543201,0x1419875643210,0x1429857643210]⟩) (.leaf ⟨[15,50,84,97,145,296,642,772],0xab429a8592718472283613476537656534716510043012,[0x3759874652310,0x3767894561230,0x3779876543210]⟩)) (.node (.leaf ⟨[15,50,81,161,200,276,770],0x130abba948923538769853267514076154725465401202103,[0x25b9876453120,0x2437698543021,0x2a97695843021,0x2c09857643120,0x2a89678451320,0x2a98967452310,0x2ef9786543210,0x2f09876542310]⟩) (.leaf ⟨[15,50,84,97,145,168,322,388,776],0xa10958494985387472466305273551620651203132104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,328,896],0x233aa159879846085b76b273541b6543671453765243012210,[0x1a49854763210,0x1b87894652310,0x1a49587462301,0x1b87986453201,0x19e9586742013,0x1b37986543021,0x1f37894652013,0x19e9857640231,0x1b37895640312,0x1f37986450231,0x22a9875463210]⟩) (.leaf ⟨[15,49,84,104,146,290,577,896],0x2a14a938057597604681837453726547653652104122130,[]⟩)) (.leaf ⟨[15,81,146,289,388,546,584],0x3a29548ba4b292768b275b76534716543564365431001102,[0x2898679453210,0x28d5976843102,0x28d6795483120,0x2897986542310,0x28d9567841320,0x28d7659481302,0x3466598742310,0x3469865473210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,194,772],0x1443328b29a181ba46986715ab769354ba54236795327652a80001,[0x2e7564983210,0x2e5764983210,0x2e7546983210,0x2e5746983210,0x2e7598643201,0x2e5798643201,0x2e7598463201,0x2e5798463201,0x2e9875643021,0x2e9857643021,0x2e9875463021,0x2e9857463021,0x479875640321,0x479857640321,0x477598640231,0x475798640231,0x479875460321,0x479857460321,0x477598460231,0x475798460231,0x477564980213,0x475764980213,0x477546980213,0x475746980213,0x579685743210,0x576985743210,0x579658743210,0x576958743210,0x579685473210,0x576985473210,0x579658473210,0x576958473210]⟩) (.leaf ⟨[15,81,146,224,289,560,832],0x3200a587661a5748198725469213476587653246534310120,[0x3579647853210,0x35a8957643210,0x3579647852310,0x35a8957642310]⟩)) (.node (.leaf ⟨[15,52,82,97,145,290,644],0x4a329a952138758729726841736051645756463500114032,[0x25a9875643210,0x25b9786453201,0x25c8975643120,0x25d9867543210,0x25e9876543210,0x25f9876543210,0x2609876543210]⟩) (.leaf ⟨[15,52,82,161,200,273,352,642],0x4b1299a8a9583778053167545716432654652430321120,[0x3849876543210,0x3859875642310]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,324,656],0x421023ab9ba9590486697738614253872548765431654013210,[0x10f9864753210,0x1497985643201,0x14f9748653210,0x1759786543210,0x1927968453120,0x17f9875461320,0x1ad9786452310,0x1b47968452310,0x1a29854761320,0x1c77985642310,0x1ca9857642310,0x1d09786543210,0x1d68976453210,0x1d79876543210]⟩) (.leaf ⟨[15,50,84,161,194,273,552,772],0x3bb21a98a4739356785321765487545624654110002213,[0x3769685743012,0x37f8759462310]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,448],0,[0x2949876543210,0x2949786452310,0x2ea9876543120,0x3109786453120,0x3109876541320,0x2ea9786451320]⟩) (.leaf ⟨[15,50,97,145,322,388,536,704,800],0xba495114837985732765427365476546542120033021,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,112,145,290,580],0x13328214b69a798b65ba78a765234b75843a5634276543200011,[0xb65896473120,0xb68594673210,0xb75497683210,0xb65986743102,0xb68954763201,0xb75947863201,0xb69587643012,0xb69857463021,0xb79548763021,0xe89587640312,0xe85986740132,0xe89857460321,0xe85896470123,0xe88954760231,0xe88594670213,0xe99548760321,0xe95947860231,0xe95497680213,0xfa8697543102,0xfa8967453120,0xfa9864753210,0xfb9758643210]⟩) (.leaf ⟨[15,52,81,98,146,289,388,584],0x14aa3909832675863973424761586257510605401224103,[]⟩)) (.node (.leaf ⟨[15,49,146,193,290,336,608],0x20a496a493987088751328765431876542563465411022130,[0x2bc9648753201,0x2cf9847653210,0x2da9587643201,0x2bc9648752301,0x2cf9847652310,0x2da9587642301,0x2dc9768543210]⟩) (.leaf ⟨[15,50,84,161,321,400,704,800],0x3021ab4a970665891672534287365871654465343021120,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,296,448],0,[0x1a89875643210,0x1a89857643120,0x1c89587641320,0x17e9867543201,0x19b9876543201,0x1b19857643102,0x1f29587642301,0x17e9876543021,0x19b9867543021,0x1b19875643012,0x1f29578642031,0x2069875640312,0x2069857640132,0x21e9876543210,0x21e9867543120]⟩) (.leaf ⟨[15,112,145,162,274,321,548,584],0xb21b09a74a957365862176548753426541365431232100,[0x36c9548763201,0x36c9457862310,0x39a9658743210]⟩)) (.leaf ⟨[15,50,81,161,324,656,800],0x13bb05a80954a878739287164523765476452365142013210,[0x2539864753210,0x2cf7984653201,0x2d49748563201,0x3289854761320,0x3387984652310,0x33a9748562310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,112,145,289,578],0x309513a0b48a9298577628127b64352b673514b76543654312100,[0x749587643210,0x749857463210,0x759548763210,0x9d9587643120,0xbf5986743120,0x9d9857463120,0xbf5896473120,0xc08954763120,0xc08594673120,0x9e9548763120,0xc15947863120,0xc15497683120,0x9d9587641320,0xbf5986741320,0x9d9857461320,0xbf5896471320,0xc08954761320,0xc08594671320,0x9e9548761320,0xc15947861320,0xc15497681320,0xcd8697543210,0xcd8967453210,0xce9864753210,0xcf9758643210]⟩) (.leaf ⟨[15,52,81,98,146,161,324,392],0,[]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,548],0xb1a0699463392854375736208176548254754061540221103,[0x2748945673210,0x2719875643210,0x2928975463120,0x2929857643210,0x2718957463120,0x2a59876543210,0x2a69856743210,0x2a68965473120,0x2a79876543210,0x2a78967453120]⟩) (.leaf ⟨[15,81,100,176,289,386,530,704],0x5a42094a98186865218764533716547354654232130210,[0x3966497583120,0x3a37498652310]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,448,769],0x21a334ab98984b71b76582b796545762437654236573010021,[0x12f9578463201,0x1306978453210,0x1e95849673201,0x12f9587643021,0x1306987543120,0x1e95894763021,0x1ed9857641230,0x1a89587641320,0x1aa5897641320,0x1ed9875461320,0x1a89578461230,0x1aa5879461230,0x2016894752310,0x2016849572130,0x2047958643120,0x2047985463210]⟩) (.leaf ⟨[15,50,81,161,196,280,352,642],0x931284a7a9458686052176543756247453651420313210,[0x38f9876543210]⟩)) (.leaf ⟨[15,82,97,145,276,416,552],0x3aa454199286789580613765427634576125465432012130,[0x29d8957642310,0x2f58597643201,0x2a19864753120,0x30b7984653120,0x2f48957643120,0x27d9864751320,0x2ea9684751320,0x3318975643210,0x3329785643210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,296],0,[0x1039874653210,0x11a9784563201,0x1297984653210,0x11b9876543210,0x11c9876543210,0x15d9786453210,0x11e9876543120,0x11f9876543120,0x15f9786453120,0x11d9874651230,0x1638795461320,0x17d9876541320,0x17e9876543210,0x17f9876543210,0x1809786453210,0x1819876543210]⟩) (.leaf ⟨[15,50,84,97,145,296,642,832],0x5aa8925398746081761347654731652645652301241230,[0x3709867543120]⟩)) (.node (.leaf ⟨[15,49,84,162,322,641,784],0x12b4a9653a08a93798521874653376514765465240312210,[0x2ad9687453012,0x26c5978463120,0x2c29547863012,0x2eb9875462301,0x2f29587462301,0x2e55978462310,0x2ee9854762301,0x2ff6794853210,0x2f59548762301,0x3037985463210]⟩) (.leaf ⟨[15,50,84,97,145,296,448,642,772],0x4174925a8a9571836837625365465342765201043021,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,388,672,832],0x433aa914b68b79756081b236542b7543b61453726543021210,[0x1d99754863210,0x1d99578463201,0x1f45987643021,0x1fb9875463021,0x21f9857640321,0x21f9586740312,0x2205987640321,0x2219875460321,0x2299578460231,0x2299754860213]⟩) (.leaf ⟨[15,50,84,145,322,416,545,704],0x42ba793598477805218376541764523654651413022310,[0x3968795643012,0x39d8697543201]⟩)) (.leaf ⟨[15,50,84,97,152,385,800],0x3ba2ba451970893958613746528156467235476540122310,[0x2799864753201,0x27b9784653201,0x2e38974653201,0x3138947652301,0x3148957642031,0x2af9784650231,0x3118974650231,0x34d9865742130]⟩))))))

private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,112,400],0,[0x1a5987643210,0x1b9857463210,0x1b9587463210,0x1d6987453210,0x1b9854763210,0x1b9584763210,0x1d6984753210,0x1d6749853210,0x1d6479853210,0x1a5987643201,0x1b9857463201,0x1b9587463201,0x1d6987453201,0x1b9854763201,0x1b9584763201,0x1d6984753201,0x1d6749853201,0x1d6479853201,0x1a5987643021,0x1b9857463021,0x1b9587463021,0x1d6987453021,0x1b9854763021,0x1b9584763021,0x1d6984753021,0x1d6749853021,0x1d6479853021,0x1a5987640321,0x1b9857460321,0x1b9587460321,0x1d6987450321,0x1b9854760321,0x1b9584760321,0x1d6984750321,0x1d6749850321,0x1d6479850321,0x1e9867543210,0x1e9687543210,0x1e9865743210,0x1e9685743210]⟩) (.leaf ⟨[15,50,84,161,321,400,608],0x42173a1039b257602638b4a69565924aba7598865a081b710,[0x3029867453201,0x3478694753210,0x3478967453120,0x3029684753021,0x3519876453210,0x3519784653120]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,548],0xb4390252182a9477638572618703543465085617650143102,[0x23e9854763210,0x2459875643201,0x2458975463210,0x2459857643210,0x2458957463201,0x2469876543210,0x2479865743210,0x2478956473210,0x2489876543210,0x2488967453210]⟩) (.leaf ⟨[15,50,81,148,161,328,608,896],0xbaa6934985472860813765327561172465654310224130,[]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,276,608],0x21b0a3b0285947a367856918736543675248765416542011320,[0x10f9875643210,0x1229785643201,0x1409768543210,0x1498967453210,0x16b8697543201,0x13f9875643120,0x1938967453120,0x1a29876542310,0x19d9785643210,0x1ad9768543210,0x1b58967452310,0x1b18697543210,0x1bb9876543210,0x1bc9876543210]⟩) (.leaf ⟨[15,81,98,148,161,274,296,580],0x342a991834367a96785382765417545614652401002213,[0x37f8974653210,0x3809876543210]⟩)) (.node (.leaf ⟨[15,52,81,161,200,274,546],0xb24a097183395843765836827154176542065465041202103,[0x2619785643021,0x2887985463021,0x2889758643021,0x2617958463021,0x2437698543201,0x2f89786542310,0x30c9876543210,0x30c8967453210]⟩) (.leaf ⟨[15,50,84,104,145,289,448,644,770],0x1a2443a9791677856523764875436546542021300321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,98,148,336],0,[0x8f9875643210,0x997984653210,0x969758643120,0x988967543120,0xb69786543210,0xb99867543201,0xba8967543201,0xc09786543201,0x879687453021,0x897986453021,0xbb8975643021,0xbf9786543021,0xd29867451230,0xd59786452310,0xd67986452310,0xe19875643210,0xe58975643210,0xe39867543120,0xe48967543120,0xe89786543210,0xea9876453210,0xeb9876453210,0xec9786543210,0xed9875643210,0xee9876543120]⟩) (.leaf ⟨[15,81,98,146,161,276,548,832],0x34aa9208157695808678123746574531654623501243210,[0x3659857643210,0x3658957463201]⟩)) (.node (.leaf ⟨[15,50,81,148,224,289,770],0x324a13985976a84970521876354856341645276541202130,[0x2a69786543120,0x2c19876543120,0x2b79786542310,0x2c99876543210,0x2c49768543210,0x2cc9867543210]⟩) (.leaf ⟨[15,81,100,176,290,385,530,704],0x124baa4517895983239876453765247654654330021021,[0x3866497583102,0x3a27498652301]⟩))) (.node (.node (.leaf ⟨[15,81,161,304,448,530],0x2705124b9085a4679371a482635398761548765426534130120,[0x1589875463210,0x1d69875463120,0x20c6987543210,0x1fb6985743210,0x20d6957843210,0x2126598743210,0x1d69875461320,0x20c6987542310,0x1fb6985742310,0x20d6957842310,0x2126598742310,0x2177986543210]⟩) (.leaf ⟨[15,50,84,145,200,289,608,770],0x2a18b984a3757696508265343176547425651430213210,[0x37b9658743120,0x3918956743021]⟩)) (.leaf ⟨[15,81,98,148,280,416,545],0xb1ab43a59286789580613764527635476352465142021130,[0x2d38957643210,0x2d38597642310,0x2de9684752031,0x2807984653120,0x31f7598642130,0x2de9864750231,0x2807894651320,0x31f7958641230,0x3388975643210,0x3388795642310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,784],0x4122bb049019386a857a969371264538671524873654765403210,[0x639875643210,0x6c9785643201,0x6c7985643201,0x6e9768543201,0x6e7968543201,0x7b9876453210,0x899678453210,0x896978453210,0x909876543210,0x989785643210,0x987985643210,0x9a9768543210,0x9a7968543210,0x7b9876452310,0x899678452310,0x896978452310,0x909876542310,0x989785642310,0x987985642310,0x9a9768542310,0x9a7968542310,0xa19786453210,0xa17986453210,0xa49876543210,0xa48976543210]⟩) (.leaf ⟨[15,49,98,148,336,416,584],0x1029a4a598465086934327653671547856142765431302210,[0x33a8967453120,0x3538795642310,0x33b8967453201,0x33f8794652301,0x3598795643021]⟩)) (.node (.leaf ⟨[15,49,82,162,321,388,532],0x322b95a6b914a37627852918376548754165465430100312,[0x28b9875463210,0x28c9578463210,0x28d6987543201,0x28c9754863201,0x28d6895743210,0x28e7958643102,0x28e7596843120,0x28f7986543210,0x2909687543210,0x2909865743201]⟩) (.leaf ⟨[15,50,81,161,196,280,608,896],0xa4930849285870657137654276514712654653410232130,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,385,770],0x3aa31979854826b7b05621b73654b726514356436543120210,[0x1929857643210,0x18a9587643210,0x1965697843201,0x1939578463210,0x1e96798453210,0x1949574863210,0x1c56794853201,0x1e56549873210,0x1929857642310,0x18a9587642310,0x1965697842301,0x1939578462310,0x1e96798452310,0x1949574862310,0x1c56794852301,0x1e56549872310,0x1eb7659843210]⟩) (.leaf ⟨[15,52,82,104,145,289,386,580],0x210539ba839758463983401764575216725465040122103,[0x3769876543021,0x3729786452031]⟩)) (.leaf ⟨[15,50,81,148,328,416,545],0x312b9ba5a947936580672835416735487654265412012310,[0x2769865743201,0x24a7985643201,0x2bb7968543201,0x2ca7698542301,0x2997985643120,0x31c7698543120,0x32a7968541320,0x32c8976543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,97,145,276,578],0x40a213b29a58939b28685721387065437654160547654101032,[0x1179867453120,0x1187986453201,0x1378974653210,0x1438967543210,0x11c9867452310,0x12a9687452310,0x1207986452301,0x13c8974652310,0x1448794652310,0x1459768543210,0x1468976542310,0x1478796543201,0x1489768543210,0x1498976453210,0x14a8796453201,0x14b9875643210,0x14c9876543210]⟩) (.leaf ⟨[15,52,81,104,146,161,322,772],0x302ba189549835763963481760524657541605210422103,[0x3719867452310,0x3758967452310]⟩)) (.node (.leaf ⟨[15,52,82,161,200,273,770],0x430ba29a48395918367853027654571064165465422110023,[0x25c9685743021,0x2977695843012,0x2429658743021,0x2bf9857643120,0x2759678451320,0x2ec9678542310,0x2f19786543210,0x2f29876543210]⟩) (.leaf ⟨[15,52,81,146,161,290,324,584,896],0x4aa92198653708764328765742516546531013243210,[]⟩))) (.node (.node (.leaf ⟨[15,49,98,208,276,648],0x10a30923b4b87a8b4795682a654b45613674153762543120210,[0x1bf9785643210,0x1cd7984652310,0x1cd9658743120,0x1ce7598643120,0x2009658743102,0x2017598643102,0x1a79867453021,0x1a86987453021,0x1fe7984653012,0x1ed9687450231,0x1fd9684750123,0x22c9867453210,0x22d9786453210,0x22e9875643210]⟩) (.leaf ⟨[15,49,84,168,193,274,546,832],0x3a25b10789a896508462137654763527534645101224130,[0x38d9857643120,0x3907948563120]⟩)) (.leaf ⟨[15,84,97,146,304,385,546],0x213a9a98187b59467b682b73654b75243564365430012201,[0x2907948653102,0x3458479653210,0x3109854762310,0x3299584762310,0x3437984563201,0x31d7948562301,0x3469578463210,0x3478974653210,0x3489786453210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,81,162,304],0,[0x326978453210,0x339548673210,0x367948563210,0x378597643210,0x326987543201,0x339584763201,0x367984653201,0x378579463201,0x489857643012,0x4d7986543120,0x489875463021,0x4d7968453102,0x4a9854763021,0x4e9684753120,0x507984653120,0x4e9648573102,0x507948563102,0x579687543210,0x489857640312,0x4d7986541320,0x489875460321,0x4d7968451302,0x4a9854760321,0x4e9684751320,0x507984651320,0x4e9648571302,0x507948561302,0x579687542310,0x589867543201,0x589876453210,0x599875643210,0x5a9875643210,0x5b9786543210,0x5b9768453201]⟩) (.leaf ⟨[15,82,145,224,289,560,832],0xa409453187569086129763452183765487654236542310210,[0x2dc9647853210,0x3058957643201,0x3419648753120,0x3548957643210,0x3419648751320,0x3548957642310]⟩)) (.node (.leaf ⟨[15,49,82,148,193,290,548],0x1a520993783a2654277264894701654835673506150141032,[0x2619875643210,0x2628975643120,0x2629857643210,0x2618957643120,0x2639876543102,0x2649876543210,0x2648967543120]⟩) (.leaf ⟨[15,84,97,146,168,273,546,832],0x13b290a98b74a0798758216547361545643654202331120,[0x3799758643021,0x37c7948563102]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,321,656],0x2b4012a399b87509868a7791462353876546735241654031120,[0x1109687453201,0x1486978453201,0x1509857643201,0x1558695743210,0x1947985643021,0x1c59786543120,0x1809875461320,0x1a49687451320,0x1c67968452130,0x1ac9864752310,0x1b67985642310,0x1cb9857643120,0x1ce9785643210,0x1d88976453210,0x1d99876543210]⟩) (.leaf ⟨[15,49,82,164,193,290,536,832],0x2a49a38794815717567235643876545634654210002231,[0x3829758462310]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,704],0x4ba298139a85987756018356463275427164536540122130,[0x2499876543210,0x2959786452310,0x2af9876543120,0x3119786543120,0x2b09876541320,0x2eb9786451320]⟩) (.leaf ⟨[15,49,98,193,276,392,530,672,832],0xa59302805647976416273583416571654265103423210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,97,146,304,592],0x304413a0899a8589b268127b36452b176354b7654376524320110,[0xcb9658743210,0xcb6957843210,0xce8796543210,0xc56987453201,0xc59684753201,0xcd6598743201,0xed9867453012,0xf27986453120,0xed8964753012,0xf29784653120,0xf69658743102,0xf66957843102,0xfa8796543120,0xed9867450312,0xf27986451320,0xed8964750312,0xf29784651320,0xf69658741302,0xf66957841302,0xfa8796541320,0xfc8976453210,0xfc9874653210,0xfd9876543201]⟩) (.leaf ⟨[15,50,81,148,161,292,322,584],0xb129343a904865783653781652404757651206502142103,[0x3679758463021,0x3689876543120]⟩)) (.node (.leaf ⟨[15,50,97,145,336,416,578],0x5033a9a062958177841427865392817465675346521401320,[0x2d48976543210,0x2db8794653201,0x2d48976542310,0x2db8794652301]⟩) (.leaf ⟨[15,50,84,168,321,400,608,641],0x76b3a8b0589239a4386427941256a159b249275a0711b80,[0x3a05476983210,0x39a6485973120,0x39a4658791320]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,296,704],0x2b423148a97ba9738650638254716925987564371654013120,[0x1a39785643210,0x1a39758643120,0x1c99687543210,0x17f9867543201,0x19a7986543201,0x1ad9658743102,0x1f39687543201,0x17f9876543021,0x19a7968543021,0x1ad9685743012,0x1f39678543021]⟩) (.leaf ⟨[15,112,145,162,274,324,545,584],0x4b5a0a9549371868273176452763547415652423132100,[0x37a5948673210,0x37a9548762301,0x39a8749653210]⟩)) (.leaf ⟨[15,49,98,148,336,416,577],0x10a598b39348a069758213765428765476345265142201130,[0x2d58976453210,0x2da8794653210,0x3378795643120,0x33a8976543210,0x33d8794652310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,97,145,304,592],0x20a142405ab698796387a37815463186742598176254654330210,[0xa29867453210,0xc57986453210,0xa28964753210,0xc59784653210,0xca9758643210,0xca7956843210,0xcd8796543210,0xa29867453120,0xc57986453120,0xa28964753120,0xc59784653120,0xca9758643120,0xca7956843120,0xcd8796543120,0xa29867451320,0xc57986451320,0xa28964751320,0xc59784651320,0xca9758641320,0xca7956841320,0xcd8796541320,0xd08967543210,0xd09865743210,0xd19876543210]⟩) (.leaf ⟨[15,52,81,98,146,161,324,648],0xb124a394805923982275683761456737065614001514302,[]⟩)) (.node (.leaf ⟨[15,49,84,162,193,274,772],0x321ba965ba93937647853218706548742564065140221103,[0x2789875643210,0x2709687543201,0x2979876543201,0x2a89685743210,0x2a99875643120,0x2aa9658743201,0x2ab9857643210,0x2ac9786543210,0x2ad9875643210]⟩) (.leaf ⟨[15,49,98,148,321,416,536,704],0x2b0ab45a093869756812645137654765134652413032210,[0x3998697542310,0x3a37598642130]⟩))) (.node (.node (.leaf ⟨[15,50,84,152,289,577],0xa29043b1a952879382685726017453856041765437654013102,[0x17d8965743201,0x13a8694753201,0x16e9768542301,0x1a67956842301,0x14d8796543201,0x17d9867543021,0x13a6897453021,0x1a69758642031,0x16e7965842031,0x14d7895643021,0x1638795460321,0x1666897450321,0x1668694750231,0x1728796541320,0x2059876543210,0x2068976543210,0x2069875643120,0x2079876543210]⟩) (.leaf ⟨[15,81,98,148,161,274,552,832],0x123490a98b84a0796758265343761547451654201332210,[0x3909758642310]⟩)) (.leaf ⟨[15,50,97,145,276,584,896],0x4b5923ba39a1978756082675418365467215436540121230,[0x24f9865743210,0x2b99685743201,0x2a29867453120,0x30b6897453021,0x2b89865743120,0x27e9867451320,0x2eb9687451320]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,392],0,[0x1039865743210,0x1319784653210,0x1328975643210,0x1208957643210,0x1609876543210,0x1039867543120,0x1319786453120,0x1328976543120,0x1208956743120,0x1609875643120,0x17d8976541320,0x17d8975641230,0x1829867543210,0x1839876543210,0x1829865743120,0x1839875643120]⟩) (.leaf ⟨[15,52,81,104,161,194,274,772],0x120a35a9739848536984364701547257651026512042103,[0x3679864571320,0x3698964571320]⟩)) (.node (.leaf ⟨[15,50,145,224,289,336,578],0x321b09a42b9685a792178534643876215865374651430120,[0x2fb9768543210,0x3048957463201,0x3048597643201,0x2fb9768542310,0x3048957462301,0x3048597642301,0x3059876543210]⟩) (.leaf ⟨[15,49,82,164,200,276,296,577,642],0x14bba0296a84947583647215075360523615323201104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,400,800],0xb22b596a54983980318742651a987654673524765413130120,[0x1df9785643210,0x1e07984653210,0x2178957643210,0x2188957643201,0x22f9785643201,0x2307984653201,0x2338957643210,0x22f9785642301,0x2307984652301,0x2338957642310]⟩) (.leaf ⟨[15,56,81,146,289,324,546,644],0x35a198083a2769573873474261521656054460541022103,[0x36d9865740321,0x37f7986540321,0x37f8679450321,0x36d6598470321]⟩)) (.leaf ⟨[15,50,84,97,152,416,769],0x3ba2ba419587938580681746527651476235465341022310,[0x2e09874653201,0x27d9784653201,0x27e7984653201,0x3238967542301,0x3248967543021,0x2ea9784650231,0x2eb7984650231,0x34e9876543210]⟩))))))

private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,112,896],0,[0x1c9857643210,0x1c9587643210,0x1c5987643210,0x1c9857463210,0x1c9587463210,0x1c5987463210,0x1c9854763210,0x1c9584763210,0x1c5984763210,0x1c9857643201,0x1c9587643201,0x1c5987643201,0x1c9857463201,0x1c9587463201,0x1c5987463201,0x1c9854763201,0x1c9584763201,0x1c5984763201,0x1c9857643021,0x1c9587643021,0x1c5987643021,0x1c9857463021,0x1c9587463021,0x1c5987463021,0x1c9854763021,0x1c9584763021,0x1c5984763021,0x1c9857640321,0x1c9587640321,0x1c5987640321,0x1c9857460321,0x1c9587460321,0x1c5987460321,0x1c9854760321,0x1c9584760321,0x1c5984760321]⟩) (.leaf ⟨[15,50,148,193,289,336,608],0x1025b4ba96a98059782817346563715475634236543021210,[0x2bc9548763201,0x3229847653201,0x3049487653210,0x3489487653120,0x32d9548761230,0x34b9847653120,0x3539487653210,0x3579768543210]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,386],0,[0x2419768543210,0x2459678543210,0x2459768452310,0x2419678452310,0x2499876543210,0x2499786452310]⟩) (.leaf ⟨[15,50,84,97,145,416,704,776],0x3aa4598579867106237645127365674513465212031420,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,145,289,608],0x124023b08aab959865a98836712543576246715437654013120,[0x1249875643201,0x13f9786543201,0x1109768543210,0x12f8967543201,0x14a8697453201,0x1419768543120,0x16c8967543021,0x1948697453021,0x19f9875643120,0x1ac9786543210,0x1a39768543210,0x1a88967543210,0x1b68697453210,0x1bd9876543210,0x1be9876543210]⟩) (.leaf ⟨[15,52,81,162,196,274,545,776],0x2aa9946331854367783582765457421654654110002213,[]⟩)) (.node (.leaf ⟨[15,52,81,162,200,274,545],0x5149a0a983329843768735287154716425065460542201103,[0x2629785643012,0x2427985463120,0x2429758643102,0x2627958463021,0x2896789453210,0x30d8796542310,0x30e9876543210,0x30e8967453201]⟩) (.leaf ⟨[15,81,98,146,164,276,289,584,896],0x4b2aa319657189876327654875456246534100320321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,784],0x4133aa0970982b684b795682713654275643b6245371654301120,[0x909875643210,0x979785643210,0x977985643210,0x9b9768543120,0x9b7968543120,0x889687453201,0x886987453201,0xbc9768543201,0xbc7968543201,0xba9785643012,0xba7985643012,0xd39876451320,0xd69678451230,0xd66978451230,0xe29876543210,0xe49785642301,0xe47985642301,0xe69768542130,0xe67968542130,0xec9786453210,0xec7986453210,0xef9876543210,0xef8976543210]⟩) (.leaf ⟨[15,50,84,104,145,289,386,704],0x425193a897a58698707436251763542615635404211230,[0x3659678543210,0x3619678452310]⟩)) (.node (.leaf ⟨[15,50,81,161,322,400,548],0x40a193538a874905627681267345327654654176541022130,[0x2a69854763210,0x2b69864752310,0x2c57894562310,0x2c77968453210,0x2cd8697453201,0x2cf9876453210]⟩) (.leaf ⟨[15,49,82,100,152,416,704,769],0x4b3aa48979285806217465176524753164635421033210,[]⟩))) (.node (.node (.leaf ⟨[15,82,161,304,448,529],0x1309364a804b8957587b27156342b1765437645326543220110,[0x15a6987543210,0x15b6957843210,0x17a6598743201,0x20a9875463120,0x1da6978453120,0x1fc6985743210,0x1db6958743120,0x2046598743120,0x20a9875461320,0x1da6978451320,0x1fc6985742310,0x1db6958741320,0x2046598741320,0x2187986543210]⟩) (.leaf ⟨[15,50,81,148,224,289,584,770],0x3a41b259a9884778062376541765425643654121303210,[0x3939768542310]⟩)) (.leaf ⟨[15,49,104,146,276,577,896],0xb21b43a9385a987765081756438654127365465420121230,[0x2df9687543201,0x27f6987452310,0x3189685743201,0x2df9867543021,0x27f6897452130,0x3189865743021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,448],0,[0x6e8974653210,0x6e8947563210,0x759876543210,0x7a9857643120,0x8a9786543210,0x8c8976543210,0x7a9875463120,0x8a9768453210,0x8c8967453210,0x9b8974653210,0x9b8947563210,0x9e9876543210,0x7a9857641320,0x8a9786542310,0x8c8976542310,0x7a9875461320,0x8a9768452310,0x8c8967452310,0x9b8974652310,0x9b8947562310,0x9e9876542310,0xa28957643210,0xa49876543210,0xa28975463210,0xa49867453210]⟩) (.leaf ⟨[15,49,82,164,328,656,800],0x254401b80a76b95387a324659165348716547682343012210,[0x3289864753210,0x3317984652310,0x3399758463120,0x33b9748563102,0x34b7984653012]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,584],0xb4123a3a90958252877826147635876451063560540114302,[0x2579876543210,0x25c8975643102,0x25c8795463120,0x28b9876542310,0x2919876543210]⟩) (.leaf ⟨[15,52,88,145,224,289,322,642],0x3b2a8b94a7591658071276548615347354654221301320,[0x3939786543120,0x3859785641320]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,152,769],0x41a39a042269789258758268374500765347531646154011032,[0x15c9876543201,0x11c9786453201,0x11c7986453201,0x18f9856742301,0x18f8956742301,0x1e29876543021,0x1e28976543021,0x12a9786450231,0x12a7986450231,0x18b9784650321,0x18b7984650321,0x1ec9876543210,0x1ec8976543210,0x1ed9875643210,0x1ed8975643210]⟩) (.leaf ⟨[15,50,81,161,196,276,552,770],0xb20983491a9838364653772065441751652076541202103,[0x3728596743012,0x38c8759462310]⟩)) (.leaf ⟨[15,49,82,148,321,416,552],0x3a419b48a973926760523765418634587265465411022130,[0x2f27958643201,0x2cb8597642310,0x30e7985643120,0x31d8597643120,0x3109865741320,0x32c9875643210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,162,321,388],0,[0x1289876543210,0x1169875463210,0x1439867453201,0x1439684753210,0x11e9857642301,0x11e9586742310,0x12d9876543210,0x1319875462310,0x1399568472310,0x1469876453201,0x1399654872301,0x1469784653210,0x14d9648573201,0x14d9465873210,0x14e9857643201,0x14e9586743210,0x14f9875463210,0x1509568473210,0x1509654873201]⟩) (.leaf ⟨[15,52,88,145,162,289,322,580],0x1039b5ba93a947283384684720546152765601520412103,[0x3679648572310,0x3768957641230,0x3788495672301,0x3799876453210]⟩)) (.node (.leaf ⟨[15,49,84,162,321,392,530],0x2309b1ba9a943538767835817524076524654016542021103,[0x2419587463120,0x25e6987543012,0x2ab6958743102,0x2ab7596843021,0x2709875461320,0x26a6978452301,0x2e96895742310,0x2f37986543210,0x2f49687543210,0x2f59865743210]⟩) (.leaf ⟨[15,50,84,97,145,168,322,644,776],0x3a91a944875546782467305275316526510203132104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,448,776],0x233aa9851b684b7970658236541b7543b56413765243102210,[0x1ce6894752310,0x1ce6849572130,0x1a99578463201,0x1aa6978453201,0x1ff5948673102,0x1a99587643021,0x1aa6987543021,0x1ff5984763012,0x1ec9857640231,0x1ec9875460321,0x22e7958643120,0x22e7985463210]⟩) (.leaf ⟨[15,56,82,100,145,289,642,772],0x2b13b9a5a97038364483614276507157625605440122103,[0x3698965740312,0x3698695470132,0x36d7984650213,0x3609768540321,0x39c9876543210]⟩)) (.leaf ⟨[15,49,84,194,290,641,784],0x233aa8b1985917647b582b73654b75243564365431002021,[0x28a9857463021,0x28f6798453120,0x2909547863012,0x3119875462301,0x30e9857462310,0x31b5789462310,0x32a9584762301,0x3445974862310,0x31c9548762301,0x3487985463210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,194,784],0x1332498b28ba94a7068b65a1762354ba6154236745327654390110,[0x359584763210,0x355984763210,0x359548763210,0x355948763210,0x347598463201,0x345798463201,0x499875643021,0x499857643021,0x4b9875463021,0x4b9857463021,0x4f7698453120,0x4f6798453120,0x509574863012,0x505974863012,0x509547863012,0x505947863012,0x499875640321,0x499857640321,0x4b9875460321,0x4b9857460321,0x4f7698451320,0x4f6798451320,0x509574860312,0x505974860312,0x509547860312,0x505947860312,0x5b9785463210,0x5b7985463210,0x5b9758463210,0x5b7958463210]⟩) (.leaf ⟨[15,145,224,289,336,560,578],0x2b1a09458b96378a19524763284761587635246351432010,[0x3059546873210,0x3429546873120,0x35a5948673120,0x35a5498763120,0x3429546871320,0x35a5948671320,0x35a5498761320,0x35b8759643210]⟩)) (.node (.leaf ⟨[15,50,84,97,145,386,772],0x13a23a4850287956727246897406154853675306150134102,[0x2659867543210,0x2669687453201,0x2678976543210,0x2689865743210,0x2699684753210,0x26a8975643120,0x26b9857643201,0x26c9867543210,0x26d9865743210]⟩) (.leaf ⟨[15,52,81,146,200,289,608,770],0x432aa98594718657603176548654137254652410323120,[0x3879658743021,0x3888956743012]⟩))) (.node (.node (.leaf ⟨[15,82,97,145,292,560],0x12402b40a9ba387a96985738614523672548763546514013210,[0x14e9876543210,0x1528976543210,0x1768796453201,0x1249874653120,0x16a7894563120,0x1c48976543120,0x1829874652310,0x19d9784562310,0x1a77984652310,0x1ca9876543210,0x1cd8976542310,0x1d18796453210,0x1d39874653210,0x1d68975643210,0x1d88795463210,0x1da9876543210]⟩) (.leaf ⟨[15,49,84,162,193,274,552,832],0x2bbaa38497815619577236543876545634654210002231,[0x3899758643210,0x3878947563120,0x3809748652301]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,896],0x13ab4a2809735967058623756498135467214576540211230,[0x2799875643201,0x2799785462301,0x2e79876543201]⟩) (.leaf ⟨[15,49,162,193,276,322,536,608,896],0x15aa09529863086472615443176537656425403123210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,194,336,416],0,[0xc99864753210,0xc99846573210,0xcd9487653210,0xc99875643201,0xc99857463201,0xcd9465873201,0xea9857643021,0xf59875643210,0xea9875463021,0xf59857463210,0xf59864753201,0xf59846573201,0xfa9487653210,0xea9857640321,0xf59875642310,0xea9875460321,0xf59857462310,0xf59864752301,0xf59846572301,0xfa9487652310,0xfc9857643210,0xfc9875463210]⟩) (.leaf ⟨[15,52,82,97,145,290,388,704],0x4b3a8b32961875a7609214736584257654613501224130,[0x3689687453201]⟩)) (.node (.leaf ⟨[15,50,81,161,322,656,800],0x23b405a90984a879651328765481763542745165431022130,[0x2bd9864753210,0x2d07984653201,0x2d59758463210,0x2bd9864752310,0x2d07984652301,0x2d59758462310]⟩) (.leaf ⟨[15,82,100,176,296,385,529,704],0x4bba0a2847197985215764671453736245365432130210,[0x3985497862301,0x39d5496782031]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,280,704],0x432201b9a5a993a860895167425658734875624716534031120,[0x1839685742310,0x1a59658741230,0x1aa8597641320,0x1819687542301,0x19a6987453201,0x1af9658741302,0x1b38597641302,0x1f79685742013,0x2079687542031,0x1809876450321,0x19b6978450231,0x21d9786542310,0x21f9687541320]⟩) (.leaf ⟨[15,50,81,161,322,400,608,644],0x207b14841067b23866ab9184249623756299385590aab10,[0x39a9785642310]⟩)) (.leaf ⟨[15,49,82,164,321,656,800],0x341ba38ba905967862187634592735487645265140221130,[0x2d69758463210,0x3227984653120,0x32e9864752310,0x3327894652310,0x33b9658472130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,193,336,416],0,[0x9f9857643210,0xc89875643210,0x9f9875463210,0xc89857463210,0xc89864753210,0xc89846573210,0xce9487653210,0x9f9857643120,0xc89875643120,0x9f9875463120,0xc89857463120,0xc89864753120,0xc89846573120,0xce9487653120,0x9f9857641320,0xc89875641320,0x9f9875461320,0xc89857461320,0xc89864751320,0xc89846571320,0xce9487651320,0xd09857643210,0xd09875463210]⟩) (.leaf ⟨[15,52,81,98,146,161,324,776],0x4a1932a4882507932672535761456830876106401514302,[]⟩)) (.node (.leaf ⟨[15,52,82,104,145,289,386],0,[0x2569865743012,0x26f9684573021,0x2a89876543210,0x2879768543210,0x2929678543210,0x28c9867542310,0x2ae9687452310,0x2af9876543210,0x2b09786453210]⟩) (.leaf ⟨[15,50,81,161,324,392,608,656],0x3a596a5687917820732456147365271465465340122130,[0x39f9487653210]⟩))) (.node (.node (.leaf ⟨[15,50,84,161,321,400],0,[0x13e9854763201,0x1949785643210,0x1769857643210,0x1e89586743210,0x13e9587463021,0x1949876543120,0x1e89857643120,0x1769586743120,0x1979875461320,0x1ab9587461320,0x1f09876543210,0x1ab9854761230,0x1f09785643120,0x2009857643210,0x2009586743120,0x2089876543210,0x2099687543210,0x2099865743120]⟩) (.leaf ⟨[15,84,97,145,162,274,552,832],0x24b930a18a9480778651726543176545683652403123120,[0x3689748653102,0x37e8947563120,0x36e9748652301]⟩)) (.leaf ⟨[15,50,81,148,224,289,832],0x324aa9589473958062187365416735487654265411202310,[0x2bc9768543201,0x2f69867543210,0x32d9768543210,0x32f9867543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,776],0x532ba2195097181684783167436254763059847656052043201,[0x1049865743210,0x1329784653201,0x1327984653201,0x1219867543210,0x1218967543210,0x1049867543120,0x1329786453021,0x1327986453021,0x1219865743120,0x1218965743120,0x15e9867451320,0x15e9864751230,0x1849876543210,0x1848976543210,0x1849875643120,0x1848975643120]⟩) (.leaf ⟨[15,52,81,104,146,161,322,896],0xa3193544097876509277286352871656543165402211340,[]⟩)) (.node (.leaf ⟨[15,50,81,161,352,656,770],0xa75b8096524720331087a4365243b5216a6b58962318a1b90,[0x2fc9876543210,0x3027895643210,0x3028759463210,0x2fc9876542310,0x3027895642310,0x3028759462310]⟩) (.leaf ⟨[15,52,104,146,161,273,322,580,896],0x2b3ab1984a9868750147563462573456215031432210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,400,672,832],0x430a58309b98675b8b273165421b76543176453765243120210,[0x1e09865743210,0x1e09687543201,0x2229876543210,0x2309687543120,0x2309865743102,0x2229876542310,0x2309687541320,0x2309865741302]⟩) (.leaf ⟨[15,49,84,152,224,290,321,642],0x52ab9ba419893678052176458731543654654213203210,[0x38f9785643120,0x3959786541320]⟩)) (.leaf ⟨[15,49,82,100,385,648,784],0x39baa451a982875093642376517265485613476540123210,[0x27f9857463201,0x2819687453201,0x2e46987453201,0x2c79587461230,0x2fe9584761320]⟩))))))

private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,161],0,[0x1f9875643210,0x209785643210,0x207985643210,0x209758463210,0x207958463210,0x219876543210,0x229867543210,0x239786543210,0x237986543210,0x229876453210,0x239768453210,0x237968453210,0x249875643210,0x259876543210,0x258976543210,0x259867453210,0x258967453210,0x269876543210,0x229867542310,0x239786542310,0x237986542310,0x229876452310,0x239768452310,0x237968452310,0x249875642310,0x259876542310,0x258976542310,0x259867452310,0x258967452310,0x269876542310,0x279867543210,0x278967543210,0x289876543210,0x279876453210,0x278976453210,0x289867453210,0x299876543210,0x298976543210,0x2a9876543210,0x2a9867453210]⟩) (.leaf ⟨[15,50,100,145,336,416,577],0x102ab4ba99565086938372146538615427564376541302210,[0x2d58967543201,0x3488795643201,0x2d68967543120,0x3038794653021,0x33b8976543210,0x3528794653120]⟩)) (.node (.leaf ⟨[15,50,81,161,194,276,552],0x1422093a685983a4728752736514987065061565340141032,[0x2428974563201,0x2458947563201,0x2459874652301,0x2429847652301,0x24a9876543210,0x24a8967452310]⟩) (.leaf ⟨[15,56,81,146,196,289,546,772],0x35b0aa17829634837943786215412657065650441202103,[0x3609785641320,0x37d7986540321,0x37d8679450321,0x3607958641302]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,289,448],0,[0x12f9875643210,0x16c9857643210,0x14b9587643210,0x1339876543120,0x18a9876543120,0x16b9875643120,0x1959587643120,0x17e9786452310,0x1979867543210,0x19a9786543210,0x1a99875643210,0x1b29857643120,0x1b79587643210,0x1bb9786543210,0x1bd9867543210]⟩) (.leaf ⟨[15,49,82,164,193,276,546,832],0x2b7ab386a9814718659238765437545634654210002231,[0x3809857643120,0x37e8957463210]⟩)) (.node (.leaf ⟨[15,52,81,146,289,448,546],0x3a196539b27a476980521876354872415653476541022130,[0x28a7986543021,0x2447968543102,0x2647698453021,0x30e7986543210,0x30c7968543201,0x30b7698453210]⟩) (.leaf ⟨[15,49,82,162,321,388,536,704,800],0x4a59a724917187572635483765465243654310200321,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,448],0,[0x9a8974653210,0x9a8947563120,0xb79876543210,0x8a9678453201,0x8d8967453201,0xbc8947563102,0xc19876543201,0x8a9687543021,0x8d8976543021,0xbc8974653012,0xc19867453021,0xd29857640231,0xd79786542310,0xd98976543210,0xd29875460321,0xd79768452130,0xd98967453120,0xe68974653201,0xe68947563021,0xe99876543210,0xed8957643120,0xef9876543210,0xed8975463210,0xef9867453120]⟩) (.leaf ⟨[15,50,81,161,194,276,552,832],0x24ab13098a9957604678346256831541725765301242130,[0x3658947563201,0x3639847652301]⟩)) (.node (.leaf ⟨[15,49,82,164,321,400,546],0x2041a3a395987407698581762354376542764565142021130,[0x2a77894563201,0x2c28697453210,0x2c49864752310,0x2b87894562301,0x2c87968453201,0x2ca8697452310,0x2d09876453201]⟩) (.leaf ⟨[15,50,84,104,145,416,704,769],0x4a14b8a983789507237654816245761534625432011320,[]⟩))) (.node (.node (.leaf ⟨[15,49,162,208,321,784],0x201b45ba7a59906878973862451187236456725343654310120,[0x1eb9874653210,0x1b99875463120,0x1bb9587463120,0x1f47968453210,0x2159874653120,0x2099548763120,0x2138947653210,0x1b99875461320,0x1bb9587461320,0x1f47968452310,0x2159874651320,0x2099548761320,0x2138947652310,0x2179875463210]⟩) (.leaf ⟨[15,49,162,193,274,324,536,608],0xba49514809283778563167542736545614654202133210,[0x3926948573210,0x3879548762301,0x3979768543201]⟩)) (.leaf ⟨[15,82,97,145,292,392,560],0x3b4a5a489260759381773246518765427165465430122130,[0x2cd9847652310,0x3009487563210,0x2729854763120,0x2f37894563120,0x3209748562130,0x31b7984651320,0x3399874653210,0x33a9785463210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,832],0x4122ab049a5861987093769386124538712654876354765403120,[0x639864753210,0x6f9758463210,0x6f7958463210,0x7c9867543210,0x8b9786543210,0x8b7986543210,0x7b9875463120,0x8d9687453210,0x8d6987453210,0x909854763120,0x9c9867453210,0x9c8967453210,0x7c9867542310,0x8b9786542310,0x8b7986542310,0x7b9875461320,0x8d9687452310,0x8d6987452310,0x909854761320,0x9c9867452310,0x9c8967452310,0xa39867543210,0xa38967543210]⟩) (.leaf ⟨[15,81,98,148,296,560,896],0x2bb4a15a9089376578256341876457615433762543012210,[0x3269784563012,0x32f7984653021,0x3269874650321,0x32f7894560312]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,642],0x3a219b48a927395625286837564681354174576540011032,[0x2879768543120,0x28d9876543210,0x2929768451320,0x2939876452310,0x2949876543210,0x2959876543210]⟩) (.leaf ⟨[15,52,88,161,194,273,608,770],0x3a24b189598a3718759256348765437654652401320021,[0x3639648753120,0x3928946573021,0x3809647850321,0x3848945670321]⟩))) (.node (.node (.leaf ⟨[15,50,84,104,145,769],0xb3441a3922a8909258756278075640816541763456543011302,[0x15e9865743201,0x17d9784653201,0x17d7984653201,0x1459857643201,0x1458957643201,0x15e9867543021,0x17d9786453021,0x17d7986453021,0x1459856743021,0x1458956743021,0x1719857640321,0x1718957640321,0x1ee9876543210,0x1ee8976543210,0x1ee9875643120,0x1ee8975643120]⟩) (.leaf ⟨[15,81,104,146,161,276,290,580],0x502ba134978935938683420746517057652416540221103,[0x3679548671302,0x37f8947562310,0x38c8794651230,0x38d9876543210]⟩)) (.leaf ⟨[15,50,81,148,289,584,896],0x2b315ab947a3860975882735418765476354265410122310,[0x2778965743201,0x24a8694752301,0x2919876543120,0x30e6897453021,0x2989684753120,0x3119867451320,0x32b9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,161,322,644],0x215b38944a92a8726926851387605437654174536540011302,[0x1199685743201,0x1179875463210,0x1389687453201,0x11f8957642310,0x1219785642301,0x12c6978542310,0x1329875462310,0x13d9687452301,0x1457968452310,0x13a9854762310,0x1477984652310,0x14d9648572310,0x1519785642310,0x1529857643210,0x1539876543210,0x1548975463210,0x1559876453210]⟩) (.leaf ⟨[15,50,84,97,145,296,644,770],0x34bba197a85039736826304726526457154601520142103,[0x3698964752130,0x3727894561230,0x37a9876543120]⟩)) (.node (.leaf ⟨[15,49,84,146,224,290,577],0x10ba09ba43897728987523187654376254563465412102130,[0x2ac9857643102,0x2ac8965743021,0x2c18975643210,0x2ef9867543201,0x2f18965743210,0x2f39876543210,0x2f69876543201]⟩) (.leaf ⟨[15,52,82,97,145,328,388,546,648],0x1403a8a95874946582647315275365200615231032104,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,352,400],0,[0x1c09876543210,0x1d89876453210,0x1d89867543120,0x2029687543210,0x20a9867543201,0x2109687543201,0x20a9876453021,0x2109678453021,0x2239876543210,0x2289876453210,0x2289867543120,0x22c9687543210,0x22f9876543210]⟩) (.leaf ⟨[15,52,82,104,145,289,448,642],0x2bba419a38587697058163547216456524365430122130,[0x3889876543120,0x39c9876542310]⟩)) (.leaf ⟨[15,81,146,224,289,546,784],0x3442b6a98a97651977b1546329376258a271358630ba18b0,[0x3369584763210,0x3475984763210,0x3478459673210,0x3365948763201,0x3369584762310,0x3475984762310,0x3478459672310,0x3365948762301]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,208,784],0x403311a896948a05b27968274316528b765347b165243b765432010,[0x389685743210,0x386985743210,0x389658743210,0x386958743210,0x549876543210,0x549867543210,0x547698543210,0x546798543210,0x589685743201,0x586985743201,0x589658743201,0x586958743201,0x549876543120,0x549867543120,0x547698543120,0x546798543120,0x589685743021,0x586985743021,0x589658743021,0x586958743021,0x549876541320,0x549867541320,0x547698541320,0x546798541320,0x589685740321,0x586985740321,0x589658740321,0x586958740321,0x5c9786543210,0x5c7986543210,0x5c9768543210,0x5c7968543210]⟩) (.leaf ⟨[15,49,193,336,416,608,656],0x1026b7ba568049a4816372231548679832715635645430210,[0x35b9876543210,0x35b9876543120,0x35b9876541320]⟩)) (.node (.leaf ⟨[15,50,84,97,145,168,322],0,[0x2569876543210,0x25a9876543210,0x25b9875643210,0x2659876452310,0x26e9876543210]⟩) (.leaf ⟨[15,52,82,145,200,289,608,770],0x244ba187ba393619758236543869256754765401203201,[0x3659658743021,0x3838956743021]⟩))) (.node (.node (.leaf ⟨[15,50,97,196,273,656],0x23b012a95ba4960983576831765429876547564231654031210,[0x1119784653210,0x14b7984653201,0x14e9658743201,0x1538697543210,0x1259687453120,0x16c7986453021,0x1c58597643120,0x19f9857461320,0x1839687452310,0x1a87986452310,0x1a59684751320,0x1c88974653210,0x1cb9658741320,0x1ce8697542310,0x1d49867453210,0x1d79786453210,0x1db9784653210]⟩) (.leaf ⟨[15,50,84,145,224,289,328,642],0x31ab44279a578919858376542763545683652402013021,[0x3849786543120]⟩)) (.node (.leaf ⟨[15,50,81,161,276,448,552],0xb3ab79142a88957750652376418635467215436541022130,[0x2987986542301,0x27f7968452301,0x2e87698543201,0x2ed7896543120,0x3137968543120]⟩) (.leaf ⟨[15,49,82,162,321,400,608,644,776],0x948a61b725837562953141354694237a684ba00991b0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,194,336,672],0x962058ba2360789a8740439a682524b7853a5ba362a15647119b0,[0xc65964783210,0xc69546873210,0xcf7698543210,0xc65978643201,0xc69587463201,0xcf7654983201,0xeb8957643021,0xf36978543120,0xeb9875463021,0xf39687453120,0xf36954783102,0xf39645873102,0xfb9876543210,0xeb8957640321,0xf36978541320,0xeb9875460321,0xf39687451320,0xf36954781302,0xf39645871302,0xfb9876542310]⟩) (.leaf ⟨[15,50,84,97,145,168,322,644],0x329a1a9458937583834724760546521765615002124103,[0x3699876543210]⟩)) (.node (.leaf ⟨[15,81,98,146,289,560,896],0x3bbaa3924085976852187564387236514156476541022310,[0x2839874653201,0x2839784563210,0x29e7984653210,0x2839874652301,0x2839784562310,0x29e7984652310]⟩) (.leaf ⟨[15,50,145,224,292,336,577,896],0x13b2ab8a74569021873465376254987651465342310120,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,224,776],0x10220ab495983ba989567832654675412763514387654103210,[0x1b49875643210,0x1b48975643210,0x1b49857643120,0x1b48957643120,0x1b49876543201,0x1b48976543201,0x1b49856743102,0x1b48956743102,0x1b49867543021,0x1b48967543021,0x1b49865743012,0x1b48965743012]⟩) (.leaf ⟨[15,82,97,176,273,386,548,704],0xb21a094a98865586218765343765427354654131230210,[0x3988496752310]⟩)) (.leaf ⟨[15,82,97,145,292,560,896],0x3a49a4527089378652187365478564117265465431022130,[0x2849874653120,0x2f67894563021,0x3089874652310,0x3259784562310,0x32b7984652310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,193,336,672],0x13a47083a084253650676472958b9b862341a2b54173765819ba0,[0xa08957643210,0xc66978543210,0xa09875463210,0xc69687453210,0xc66954783210,0xc69645873210,0xcf9876543210,0xa08957643120,0xc66978543120,0xa09875463120,0xc69687453120,0xc66954783120,0xc69645873120,0xcf9876543120,0xa08957641320,0xc66978541320,0xa09875461320,0xc69687451320,0xc66954781320,0xc69645871320,0xcf9876541320]⟩) (.leaf ⟨[15,52,81,98,146,161,324,896],0x2153b4ab092a93607848427351658767365614201514320,[]⟩)) (.node (.leaf ⟨[15,52,81,161,194,274,552],0x40aa199843392853767635270654827514156460541202103,[0x2589785643021,0x2888974563120,0x2969748653120,0x2718947563120,0x2a99876543120,0x2669785642310,0x2aa9847652310,0x2b19876543210,0x2b29867543210]⟩) (.leaf ⟨[15,49,98,148,321,392,592,672],0x5b2a4b9186a70965827453316754731654652430132210,[0x3989485672310,0x3a39476852130]⟩))) (.node (.node (.leaf ⟨[15,50,84,161,321,656],0x3210a398ba985b07648b512b736545764137652436543012210,[0x13f9854763201,0x1937985643201,0x14e9748653201,0x1e99786543201,0x1419687453021,0x1926978453021,0x1509748653021,0x1779785643021,0x1989875461320,0x1ae9687452310,0x1ef7968452310,0x1ac9854761230,0x1f17985643120,0x1cb9748652310,0x2019785643120,0x20a8976453210,0x20b9876453210]⟩) (.leaf ⟨[15,50,84,145,224,289,322,648],0x3ab18a9448792686052376541726547453654112302310,[0x38b9786543201]⟩)) (.leaf ⟨[15,50,84,145,224,289,832],0x344ab289a983758062198765475631467254316541203210,[0x2529758643210,0x29e8957643210,0x2bc9758643120,0x2f68957643021,0x3279768542310,0x32b9867543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,416],0,[0x1059865743210,0x1339784653210,0x1348975643210,0x1228967543210,0x1619876543210,0x1248967543120,0x1629876543120,0x17b9874653120,0x17e9875643120,0x17f8975643120,0x1828967543210,0x1849876543210,0x1859876543210,0x1869876543210]⟩) (.leaf ⟨[15,56,81,146,161,292,322,580],0xb0a59895133478236437628640517657045615221042013,[0x3679748560321,0x36a9857641320,0x3788594763201,0x37c9876543210]⟩)) (.node (.leaf ⟨[15,82,97,176,273,642,800],0x3bb25a8a9046938752187356418764352765465411230210,[0x2f69864753210,0x2e69684753210,0x2f76984753210,0x3039658743210,0x2f69864752310,0x2e69684752310,0x2f76984752310,0x3039658742310,0x3059765843210]⟩) (.leaf ⟨[15,52,82,97,145,296,448,642,772],0x4ab932187a4879605816543276573456521310243210,[]⟩))) (.node (.node (.leaf ⟨[15,97,176,336,386,532],0x5143934a1a86a975b882b794652b6534672534764823002101,[0x2046849753120,0x2046487953120,0x2046978453102,0x2046794853102,0x2029587463021,0x2029854763021,0x22c9587460321,0x22e6978450132,0x22c9854760321,0x22e6794850132,0x22e6849750123,0x22e6487950123,0x2349587463210,0x2349854763210]⟩) (.leaf ⟨[15,49,84,162,193,280,608,770],0x5ba2ba4019793678652176458735143654652410332210,[0x38d9647853021,0x38e7945683120,0x3948946571320]⟩)) (.leaf ⟨[15,50,84,97,385,648,784],0x34b9431a958a276058791465375136487625426540213210,[0x2809854763201,0x2829584763201,0x2e56984753201,0x2809857463021,0x2829587463021,0x2e56987453021,0x2c89587461320,0x2c89584761230]⟩))))))

private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,385],0,[0x209867453210,0x209687453210,0x217986543201,0x2b9857643210,0x2b9587643210,0x239857643120,0x239587643120,0x2c7986543210,0x2d9876543210,0x259758463120,0x259578463120,0x2e7986543210,0x2f9864753210,0x2f9684753210,0x307985643210,0x319758643210,0x319578643210,0x239857641320,0x239587641320,0x2c7986542310,0x2d9876542310,0x259758461320,0x259578461320,0x2e7986542310,0x2f9864752310,0x2f9684752310,0x307985642310,0x319758642310,0x319578642310,0x329857643210,0x329587643210,0x339876543210,0x339786543210,0x347986543210,0x359768543210,0x359678543210,0x369865743210,0x369685743210]⟩) (.leaf ⟨[15,50,100,145,321,672,784],0x21440b980a95537a869182346535761467254376543012210,[0x2bd9854673201,0x3217984563201,0x2d49658743201,0x2d59648753120,0x32e9854671230,0x34c7984563120,0x33a9658741320]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,296],0,[0x2379854763210,0x2429876543201,0x2429867543210,0x2379845672310,0x2429876452310,0x2429867452301,0x24b9876543210,0x24c9876543210,0x24d9786543210,0x24d9768452310]⟩) (.leaf ⟨[15,52,81,146,200,289,546,832],0x4312ba98a9740658673176548754132654652401323120,[0x37e9758643021,0x3617958643012]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,289,704],0x122b3b385a7a94766590918623543875428764517654011230,[0x1109785643201,0x1419758643201,0x14c9687543210,0x1349876543021,0x18a8967543021,0x1409685743021,0x1969687543120,0x1809876542310,0x1989867543210,0x19b8976543210,0x1a49785642310,0x1ae9758643120,0x1b89687543210]⟩) (.leaf ⟨[15,56,81,98,146,289,388,580],0xb42a931a983565083386404765227657501615410224013,[0x36a8976542301,0x36a8796452310]⟩)) (.node (.leaf ⟨[15,52,88,98,145,289,642],0x1b2409a439a38783763957086154571624265465400211203,[0x2748964753021,0x2689785463021,0x2757984653012,0x2459768453120,0x28d9786453120,0x28c9867541320,0x30f9786452310,0x3109876543210,0x3119876453210]⟩) (.leaf ⟨[15,49,84,162,193,274,352,644,776],0x132a417a485979865826534375465427654021330021,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,164,832],0x41aa3908259b684b705b7682713654275643b6245371654301120,[0x909864753210,0x9c9758463120,0x9c7958463120,0x8c9687453201,0x8c6987453201,0xbd9857643201,0xbd8957643201,0x8b9687543021,0x8b6987543021,0xd49867541320,0xd89786542310,0xd87986542310,0xd39875460321,0xd99687451320,0xd96987451320,0xe29864751302,0xe79867453120,0xe78967453120,0xee9867543210,0xee8967543210]⟩) (.leaf ⟨[15,81,98,146,161,276,296,448],0,[]⟩)) (.node (.leaf ⟨[15,82,97,145,276,416,546],0x1ab23a895978493850621873654376524645176542012130,[0x25f9864753120,0x2647984653201,0x2c38957643210,0x2769864752310,0x2949684752310,0x27f7984652301,0x2cb8967542310,0x2ce8697543201,0x2cf8975643210,0x2d08795643210]⟩) (.leaf ⟨[15,50,100,145,321,416,536,704],0xb21b45aa99868705217645357624761543635403321120,[0x3a27598642301,0x39f8695743021]⟩))) (.node (.node (.leaf ⟨[15,50,97,208,385,784],0x10aa3489548b90b5687b21736452b7651347654236543210210,[0x1579584763201,0x17a8974653201,0x1eb8947653201,0x1ba9857463120,0x1bd9587463120,0x1f57986453210,0x1d49584763120,0x2048974653210,0x2169847653210,0x1ba9857461320,0x1bd9587461320,0x1f57986452310,0x1d49584761320,0x2048974652310,0x2169847652310,0x2189857463210]⟩) (.leaf ⟨[15,81,146,161,290,324,536,608],0x1bb389a75a948278062176543761545643652403213210,[0x3836948753210,0x3709548762301,0x3979857643210]⟩)) (.leaf ⟨[15,81,98,148,296,385,560],0x4b528a197a50893736729364518643587165465240312210,[0x31c9847653210,0x31f9487562310,0x2499584673120,0x2cc7984653021,0x2ce9478652130,0x2739854761230,0x31e7894560321,0x2f59748651230,0x33a9864753120,0x33b9684572310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,146,289,546],0x43aa95209891b2482b7b7265187056340b1765435643654301102,[0x7d9876543210,0x7e9587643210,0x7e5978643201,0x7e8795463210,0x7e7859463201,0xa59865743210,0x919584763210,0xa65984763210,0xa68459673210,0x915948763201,0xa56598473210,0x7d9876542310,0x7e9587642310,0x7e5978642301,0x7e8795462310,0x7e7859462301,0xa59865742310,0x919584762310,0xa65984762310,0xa68459672310,0x915948762301,0xa56598472310,0xa77698543210,0xa79876453210,0xa89765843210,0xa87956843201,0xa86597483210,0xa85679483201]⟩) (.leaf ⟨[15,81,98,148,296,672,784],0x24ab418ba507938966283451674357815643762543012210,[0x33a9458762130,0x33a9548671203,0x3259584763021,0x3307984653021,0x3259854670312,0x3307894560312,0x35c9874653210]⟩)) (.node (.leaf ⟨[15,49,98,148,193,274,552],0x122934a98a48796525762831564387654754361540001132,[0x2969785643210,0x2928974563120,0x2979867543201,0x2889784652301,0x28c9758642310,0x2989876453210,0x2999867543210]⟩) (.leaf ⟨[15,50,81,148,224,289,584,896],0x5aa2499388477605317654286451173654654212303120,[]⟩))) (.node (.node (.leaf ⟨[15,50,100,145,280,577],0x21bba4a02859739382785620174653850646731547654031102,[0x13c8964753201,0x18d9785643201,0x1609658742301,0x1466958743201,0x1906598742301,0x1e29658742031,0x14d7958643120,0x1728697543021,0x15f9867450321,0x18c6897450321,0x1449865741320,0x1476958741320,0x1ef9768542310,0x1f08976453210,0x1f18796453210,0x1f29875643210,0x1f39876542310]⟩) (.leaf ⟨[15,81,98,148,161,274,552,772],0xa2158398095734836673414762502657065465140221103,[0x3698954671320,0x36d9684752301,0x3729648752031,0x38e9765843210,0x38f8965473210]⟩)) (.leaf ⟨[15,50,84,161,200,273,352],0,[0x24b9658743210,0x2c49876543210,0x29a9786543210,0x2b39657842130,0x3179876543120,0x2f19786543120,0x3299786541320,0x32d9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,162,321,400],0,[0x1339875463210,0x13e9687453210,0x1499876543201,0x13e9864753201,0x1499785643210,0x1529857643201,0x1529586743210,0x1339875462310,0x13e9687452310,0x1499876542301,0x13e9864752301,0x1499785642310,0x1529857642301,0x1529586742310,0x1569876543210,0x1579687543210,0x1579865743201]⟩) (.leaf ⟨[15,50,81,148,194,289,552,772],0x24bba3981a0738356983404762561541725765001242103,[0x3739784562310,0x3788579462310]⟩)) (.node (.leaf ⟨[15,49,84,146,321,416,546],0x1bb23a389a75894780621987654376541564365422011230,[0x2ad7968543102,0x2c38697543120,0x2ea9865743210,0x2ed7985643210,0x2f07968542301,0x2f48697543210,0x2f79876543201]⟩) (.leaf ⟨[15,52,81,146,161,290,328,580,896],0x24ba9189553707864328765475216546513031243210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,352,656],0x82b13a464a5b39757a73a829562b643896458a1897560011b0,[0x1c19876543210,0x1d37985643210,0x1d39758463120,0x2039876543210,0x2089867453201,0x2119876543201,0x2088976543021,0x2118967453021,0x2249876543210,0x2268976543210,0x2269867453120,0x22d9876543210]⟩) (.leaf ⟨[15,52,82,104,145,289,642,832],0x13b2ab48a6798098572176543765145634654202133120,[0x3619768543120,0x3909867451320]⟩)) (.leaf ⟨[15,97,176,194,273,530,800],0xb21b9a58a904578362187436538761524765465433122010,[0x3218594763210,0x3225894763201,0x3489658743210,0x3376958743201,0x3218594762310,0x3225894762301,0x3489658742310,0x3376958742301]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,208,352],0,[0x387984653210,0x399768543210,0x3b8957643210,0x3b8597463210,0x519687543210,0x537986543210,0x519867453210,0x537896453210,0x587984653210,0x599768543210,0x5b8957643210,0x5b8597463210,0x519687543120,0x537986543120,0x519867453120,0x537896453120,0x587984653120,0x599768543120,0x5b8957643120,0x5b8597463120,0x519687541320,0x537986541320,0x519867451320,0x537896451320,0x587984651320,0x599768541320,0x5b8957641320,0x5b8597461320,0x5c9786543210,0x5c9876453210,0x5d9876543210]⟩) (.leaf ⟨[15,49,82,100,152,416,704],0x524ba9433878639b837014656150740275641762540122103,[0x3499876543210,0x3498975643201,0x34e9876543021,0x34a9876540321]⟩)) (.node (.leaf ⟨[15,50,84,97,145,296,386],0,[0x2619867543210,0x2669687453201,0x26f9874652310,0x2709786452310,0x2719768452301,0x2729876543210,0x2739786453210]⟩) (.leaf ⟨[15,52,81,146,224,289,584,770],0xb3a24a7894619678053176548754132654654212303120,[0x38b9768543021,0x3927956843012,0x3859758642310]⟩))) (.node (.node (.leaf ⟨[15,49,98,193,276,656],0x21b092b435a98a0857786936724153756248176546534011320,[0x1509647853210,0x1778697543210,0x1229857463120,0x16b7986453120,0x1958974653120,0x1829857461320,0x19e9687451230,0x1a97986452310,0x1af9784652310,0x1b78974652310,0x1cc9658742130,0x1d29687543120,0x1d59867453210,0x1d99786453210,0x1db9875643210]⟩) (.leaf ⟨[15,50,84,161,200,273,608,770],0x3b24b1a9a9898717858376547265345643652401320021,[0x3809658743120,0x3858946573021]⟩)) (.node (.leaf ⟨[15,50,81,148,296,448,545],0xb32b8a179a45967850672536418635467145236542012130,[0x24a7986543210,0x2997968543201,0x2807698452301,0x2b17986543120,0x3147698453120,0x2b27896451320,0x2ee7968541320]⟩) (.leaf ⟨[15,56,82,97,145,292,448,644,770],0x8a5914a8493787206316275463527656514320132140,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,81,176,290,704],0x1044033a858b298795b6821796546b751342b7654376524321010,[0xc86987453210,0xca9548763210,0xcc5496873210,0xc75976843201,0xee9587643021,0xf46975843120,0xec9875463021,0xf56987453021,0xef9584763021,0xf69548673012,0xf76498573102,0xee9587640321,0xf46975841320,0xec9875460321,0xf56987450321,0xef9584760321,0xf69548670312,0xf76498571302,0xfd9687543210]⟩) (.leaf ⟨[15,52,82,97,145,200,290,772],0x42ba819393855936386424761575426705165012024103,[]⟩)) (.node (.leaf ⟨[15,81,98,146,289,672,784],0x2ba4659398354833760128764510876254745065411022103,[0x2849854673201,0x2849584763210,0x29f7984653210,0x2d69458673210,0x2849854672301,0x2849584762310,0x29f7984652310,0x2d69458672310,0x2dc9874653210]⟩) (.leaf ⟨[15,49,193,336,416,608,656,770],0x490a61a6305298235417651298763786524376415430210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,276,648],0xb0220a349a9816a989567837654517642173654765423130210,[0x1849685743210,0x1b56984752310,0x1b79658743120,0x1b86598743120,0x1849687543201,0x1b56987452301,0x1b79657843102,0x1b86597843102,0x1b66987453021,0x1b66984753012,0x1f89687540231,0x1f89685740213,0x2209786543210,0x2209785643201]⟩) (.leaf ⟨[15,82,97,176,273,388,546,704],0x3ab90a2965176487218437568362457536641542120310,[0x3998497652310]⟩)) (.leaf ⟨[15,81,98,161,276,656,800],0x3bbaa3492608895762186745318765476251465431022310,[0x2d59548673201,0x2839854763120,0x2f77984653021,0x3089854761320,0x3269584671320,0x32c7984562310,0x33b9548761230,0x3419874653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,176,289,704],0x403302978894a897b685726b435121b756341b762543654311020,[0xa39587643210,0xc76975843210,0xa19875463210,0xc96987453210,0xa49584763210,0xcb9548673210,0xcc8497563210,0xa39587643120,0xc76975843120,0xa19875463120,0xc96987453120,0xa49584763120,0xcb9548673120,0xcc8497563120,0xa39587641320,0xc76975841320,0xa19875461320,0xc96987451320,0xa49584761320,0xcb9548671320,0xcc8497561320,0xd19687543210]⟩) (.leaf ⟨[15,52,81,98,146,161,200,772],0xa0339912828946247865245861357361075746010543102,[]⟩)) (.node (.leaf ⟨[15,81,98,146,164,280,289],0,[0x2569584673120,0x2889876453201,0x2aa9687453210,0x2569854761302,0x2889786542310,0x2aa9867542301,0x2b39876543210,0x2b49876453201,0x2b49786542310,0x2b59678452310]⟩) (.leaf ⟨[15,50,100,145,321,392,592,672],0xb21a894a97587860217645376524731654654303321120,[0x3a29476852310,0x39d9475862130]⟩))) (.node (.node (.leaf ⟨[15,82,100,145,289,560],0x321093a098487b5b468b512b736545764137652436543012210,[0x1509876543210,0x1748976543201,0x1e88796453201,0x1509786453120,0x1e88976543021,0x1748796453021,0x1f69874653210,0x1f69784563120,0x2057984653210,0x1cc9876543210,0x1fe8976543210,0x1fe8796453120,0x2089874653210,0x20a8975643210,0x20a8795463120,0x20c9876543210]⟩) (.leaf ⟨[15,49,84,162,193,274,608,776],0x269a4180a9483758763276541736547451654210332210,[0x3899657843102,0x38b8945673120]⟩)) (.leaf ⟨[15,50,81,161,276,448,608],0x23a509b98a493607658127365418765476534265140122310,[0x2cf8967543210,0x2f78697543210,0x3218967543120,0x3318967543210,0x3309687543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,800],0x213b150920a498397a567948531624876158724657653042310,[0x1069874653210,0x1349784653201,0x1347984653201,0x1239876543210,0x1238976543210,0x1259876543120,0x1258976543120,0x17c9875643120,0x1809784653120,0x1807984653120,0x1839876543210,0x1838976543210,0x1869875643120,0x1868975643120]⟩) (.leaf ⟨[15,52,82,97,145,296,386,704],0x433b9a1ba4978529708264351827657653641502132140,[0x3799687543210]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,448],0,[0x2dd9876543210,0x2e09876453120,0x2e09867541320]⟩) (.leaf ⟨[15,49,98,148,193,274,296,580,896],0xa21a5449593766840213765376585617652014332210,[]⟩))) (.node (.node (.leaf ⟨[15,49,194,336,672,772],0x17827b696314a3795628b5a342732198a54a193a92675b008b0,[0x2035764893210,0x2037546983210,0x2035789643201,0x2037598463201,0x2038957643021,0x2039875463021,0x22d8957640321,0x22d5789640231,0x22d9875460321,0x22d7598460231,0x22d5764890213,0x22d7546980213]⟩) (.leaf ⟨[15,50,81,161,196,352,400,770],0x133ab29a94956870218765434876257653645124013210,[]⟩)) (.leaf ⟨[15,49,82,100,385,656,800],0x344ab3a67501979862187436575136487625462540212130,[0x34d9864752310,0x34d9684572130,0x34e7984653210]⟩))))))

private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,193,770],0x413593081a8649152b7862b7102b743652b765034b7654365430201,[0x219875643210,0x219857643210,0x219875463210,0x219857463210,0x269875643120,0x269857643120,0x307598643120,0x305798643120,0x269875463120,0x269857463120,0x307598463120,0x305798463120,0x307564983120,0x305764983120,0x307546983120,0x305746983120,0x269875641320,0x269857641320,0x307598641320,0x305798641320,0x269875461320,0x269857461320,0x307598461320,0x305798461320,0x307564981320,0x305764981320,0x307546981320,0x305746981320,0x379685743210,0x376985743210,0x379658743210,0x376958743210,0x379685473210,0x376985473210,0x379658473210,0x376958473210]⟩) (.leaf ⟨[15,82,100,145,289,560,896],0x12b4a95a9076759362187634538752485614376543021120,[0x34d9874653210,0x34d9784563120,0x3557984653210]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,552],0xa319025286249877956742837165487053056416530143102,[0x2389854763210,0x2418974563210,0x2418947563201,0x2388945672310,0x2419874652301,0x2419847652310,0x24e9865743210,0x24e8956472310,0x24f9876543210,0x24f8967452310]⟩) (.leaf ⟨[15,52,81,161,200,274,546,832],0xa3124a6859947678503176548745132654652401323120,[0x3809758643021,0x36e7958463021]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,276,704],0x412203b395a8a94760596918623543875428765417654011230,[0x1239685743201,0x1429758643201,0x16d9687543210,0x1349876453120,0x18a7968453120,0x17f9876452310,0x1999687543210,0x19a8967452310,0x19e9685742130,0x1af9758643210,0x1b39687543210,0x1b99786543210,0x1be9687543210]⟩) (.leaf ⟨[15,56,81,146,164,289,322,580],0x3bb142a87a939365875318765472545614652402010123,[0x3719648570321,0x3769867540321,0x3819586742310,0x3829876543210]⟩)) (.node (.leaf ⟨[15,52,81,152,194,289,546],0x40ba149a83392883565637176054257614725460541202103,[0x2459784653021,0x2927984653012,0x28c9857643021,0x2ae8957643012,0x26b7698453120,0x2669875641320,0x2698975640312,0x3128697452310,0x3139876453210,0x3149867543210]⟩) (.leaf ⟨[15,49,82,164,200,276,386,552,577],0xb10358537a94287384360165476076256214540221103,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,81,146,292,552],0x32aa1390828274b5976685b20b7354b6451375063417654310102,[0x928759463210,0x959548763210,0x955948762310,0xb15498672130,0x928795463201,0x959584763201,0x955984762301,0xb15489672103,0x925987641032,0xb19854763021,0x954895671032,0x954859671023,0x929587640132,0xb18954760321,0x958495670132,0x958459670123,0xf07698541032,0xf09876453210,0xf19765843210,0xf17965842310,0xf16597481032,0xf16579481023]⟩) (.leaf ⟨[15,81,98,146,161,276,296,704],0x1340a9527894a0898562376544761357615652301243210,[]⟩)) (.node (.leaf ⟨[15,50,97,145,276,578,896],0x321bb39a57a9764785021876354876541564265430121230,[0x2609867453120,0x2646897453102,0x2a79865743120,0x2779867452310,0x2959687452310,0x2806987452301,0x2b98964752310,0x2c68694752310]⟩) (.leaf ⟨[15,50,100,152,321,416,529,704],0x1b428b49aa976805816735735614372564265403312210,[0x3975698743201,0x3995796843120,0x3985697841320]⟩))) (.node (.node (.leaf ⟨[15,49,193,274,608,896],0xa38409384b278b0b75612b67354b12765437654136543102210,[0x1599857463210,0x1bc9875643120,0x1be9658743120,0x1f55798643120,0x1d79857463120,0x1fc9587463120,0x20b9574863120,0x1bc9875641320,0x1be9658741320,0x1f55798641320,0x1d79857461320,0x1fc9587461320,0x20b9574861320]⟩) (.leaf ⟨[15,50,84,145,224,289,584,770],0x2b1ab984a3856795078265343765147425615431203210,[0x38b9758643120,0x3947956843012,0x38f9768542310]⟩)) (.leaf ⟨[15,82,100,145,289,392,560],0x3a419298a450793658712765476254387165465430321120,[0x2f49748652310,0x31d9478652310,0x31d9748562130,0x2f49478562130,0x2ff7984651320,0x33b9875643210,0x33b9785463120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,769],0x342b1ab942817b17863a91583270654986450675324765903021,[0x709867543201,0x689687543201,0x686987543201,0x7e9657843201,0x7e6957843201,0x709876543021,0x689678543021,0x686978543021,0x7e9675843021,0x7e6975843021,0xa99876542310,0xa99867542130,0x929687541320,0x926987541320,0xaa9865743210,0xab9685742310,0xab6985742310,0xab9658742130,0xab6958742130,0xac9876543210,0xad9786543210,0xad7986543210,0xad9768543120,0xad7968543120,0xae9765843210,0xae7965843210]⟩) (.leaf ⟨[15,49,146,224,292,336,584],0x344b6b189a29a58902376451875646791537625341320210,[0x3339768543210,0x33d8947562310,0x33d8497652130,0x3528497653102,0x3528947563012,0x34f9548760213,0x35d9876543210]⟩)) (.node (.leaf ⟨[15,50,84,161,200,273,770],0x32214ba9ba98a98727852837654176534567365140310012,[0x2859687543120,0x2897698543120,0x2889658743120,0x28e9857643120,0x25c9678451320,0x2976789452310,0x29a9786543210,0x29b9876543210]⟩) (.leaf ⟨[15,50,81,148,289,448,584,672],0x5a298b4a39868705317654127654763154654212033120,[0x3978697542310,0x3a28596743120]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,224,769],0x1022045a99b83ba98a957837612547864516735243674103120,[0x1489876543201,0x1488976543201,0x1929856743201,0x1928956743201,0x1489867543021,0x1488967543021,0x1929865743021,0x1928965743021,0x1c69876543210,0x1c68976543210,0x1ef9875643210,0x1ef8975643210,0x1ef9857643120,0x1ef8957643120]⟩) (.leaf ⟨[15,49,84,146,224,290,321,644],0x321a9a9446798657062187653483547451654213203210,[0x38e9876543210]⟩)) (.leaf ⟨[15,50,84,161,200,273,608],0x234a014ba9598987078583265461753475628316540312210,[0x24d9847652310,0x2c48946572301,0x29b9876543210,0x2b59847653120,0x3178945672031,0x2f29876543120,0x32a9876541320,0x32e9876543210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,81,161,322,656],0x321023ab9ba9590486597678524311876325485647654011320,[0x1349875463210,0x1409786453210,0x1487968453210,0x13f9864753210,0x14a7985643210,0x14e9857643210,0x1539785643201,0x1349875462310,0x1409786452310,0x1487968452310,0x13f9864752310,0x14a7985642310,0x14e9857642310,0x1539785642301,0x1588976453210,0x1599876543210]⟩) (.leaf ⟨[15,50,81,148,161,322,608,772],0x4ab93180856273a8749328716576456435126510242310,[0x3799658743210,0x37a8957643210]⟩)) (.node (.leaf ⟨[15,52,82,145,321,416,546],0x1bba3a945298837980521873654376254654176542012310,[0x25f9865743021,0x2447985643012,0x2ad7958643012,0x2c27698543012,0x2de9865742310,0x2e87985643201,0x2f27968543201,0x2f58697543201,0x2f78975643210]⟩) (.leaf ⟨[15,52,82,97,145,290,448,644,776],0x43ba8491829766805327654574375611652120334210,[]⟩))) (.node (.node (.leaf ⟨[15,49,98,208,276,672],0x10420a4975a98b85376a3142765952634827654765314310120,[0x1c29784653210,0x1d67984563210,0x1d59768543120,0x1d98697543120,0x2099768543201,0x20b8697453201,0x20a7984563012,0x2259785643210,0x2287984562301,0x2279768542130,0x2298697543120,0x2309786543210]⟩) (.leaf ⟨[15,56,81,161,274,388,548,578],0x321b8ba4a9368375986321765457246514765401022103,[0x3629875641320,0x36a9685740312,0x36a6958470132,0x37f5489760213]⟩)) (.leaf ⟨[15,49,82,100,152,416,769],0x3bb2a345a987197950671643568531487256426541022130,[0x31a8957642301,0x3438967542031,0x3109784650321,0x3117985640321,0x3499876543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,208,800],0x670054ba7a4235208b94898b435623a5689b723819b76873b2691a0,[0x3a9786543210,0x3a7986543210,0x3a9768543210,0x3a7968543210,0x527698543210,0x526798543210,0x529876453210,0x529867453210,0x5a9786543210,0x5a7986543210,0x5a9768543210,0x5a7968543210,0x527698543120,0x526798543120,0x529876453120,0x529867453120,0x5a9786543120,0x5a7986543120,0x5a9768543120,0x5a7968543120,0x527698541320,0x526798541320,0x529876451320,0x529867451320,0x5a9786541320,0x5a7986541320,0x5a9768541320,0x5a7968541320]⟩) (.leaf ⟨[15,49,82,100,152,416,832],0x4329aa9458363986530184657516042075641762540122103,[0x3258967541320,0x3268967542301,0x34d8967542031]⟩)) (.node (.leaf ⟨[15,50,84,97,145,296,642],0x31a209594a238798428526746350018765675146530110432,[0x2629867543120,0x2679876543210,0x2749874652310,0x2758975642310,0x2769876543210,0x2779876543210]⟩) (.leaf ⟨[15,52,161,194,273,328,530,608],0x3b2a45178b9a3718659263548756437654652410032021,[0x3659548763120,0x38b5948673012,0x3776598743021,0x3845948672301,0x3a29658743210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,324,896],0x2482435a9879560a1876981376453675241765246534011230,[0x1109854763210,0x14c7894653201,0x1239857643120,0x16d7895643021,0x1968976453120,0x1839857641320,0x1a09586741230,0x1aa7986542310,0x1819875461320,0x1ae9587461320,0x1b88976452310,0x1a39854761230,0x1c98794652130,0x1da9875463210]⟩) (.leaf ⟨[15,49,82,148,224,290,577,776],0x1bb95a98a2498371568376542763546542365420010321,[]⟩)) (.node (.leaf ⟨[15,49,84,98,152,385,770],0x4bb2a393a867913768953781405276504165465240122103,[0x2659867453021,0x2619687453021,0x26a7986453021,0x30a9857643120,0x2419678450321,0x2938976450321,0x2ae9684750321,0x2e98975640321,0x3239867542310,0x3249865743210]⟩) (.leaf ⟨[15,56,82,100,145,289,448,642,772],0x12538aa4879659807217645371565244653430122130,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,224,336,656],0x201504b496baa6989a73812546196783258723615438765432010,[0xd07985643210,0xd09758643210,0xd16598743210,0xf89687453210,0xf86978453210,0xfc7985643210,0xfc9758643210,0xfd6598743210,0xf89687453120,0xf86978453120,0xfc7985643120,0xfc9758643120,0xfd6598743120,0xf89687451320,0xf86978451320,0xfc7985641320,0xfc9758641320,0xfd6598741320,0xfe9786543210]⟩) (.leaf ⟨[15,52,82,97,145,296,386,580],0x3102a4a4989369783583762750445617652016520124103,[0x36a9875643120]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,770],0xb3a2150894978292578426734560086435176565130411032,[0x2689867453120,0x2688967453120,0x2689876541320,0x2688976541320,0x2dd9876543210,0x2dd8976543210]⟩) (.leaf ⟨[15,49,82,164,328,400,704,800],0x2055b1ab8a0639893254641763587146574623534012210,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,224,800],0x40220ab49ba9383695891872564167425783654376514103120,[0x1b99875643210,0x1b98975643210,0x1b99857643120,0x1b98957643120,0x1ba9857643102,0x1ba8957643102,0x1ba9875643012,0x1ba8975643012,0x21d9875643201,0x21d8975643201,0x21d9857643021,0x21d8957643021]⟩) (.leaf ⟨[15,49,82,162,321,400,704,800],0x3a09a490886757612876543213876547451654221033210,[]⟩)) (.leaf ⟨[15,50,145,224,289,336,580],0x23510b4a89b6a98974287135676234538465217651430210,[0x2549758643210,0x2db8947563201,0x2db8497653201,0x2fb9548763120,0x3339758642310,0x3408957462310,0x3408597642310,0x3429876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,100,152],0,[0x769875643210,0x779784653210,0x777984653210,0x819876542310,0x818976542310,0xa99876543210,0x769876543201,0x779786453201,0x777986453201,0x819875642301,0x818975642301,0xa99875643201,0xaf9876543021,0xaf8976543021,0xb09876543021,0x7f9876540321,0x7f8976540321,0x7f9875640312,0x7f8975640312,0xaa9876540321,0xd29876543210,0xd28976543210,0xd39876543210,0xd29875643201,0xd28975643201,0xd39875643201,0xd49876542310]⟩) (.leaf ⟨[15,52,81,98,146,161,328,772],0xa4273903854921682295685714338766105076410543102,[0x35f9876542310]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,552],0x14ba053a68297348379835721564072654568065140221103,[0x2589784653201,0x2878974563120,0x2ab9876543210,0x25a8954671320,0x2619784652301,0x2ae9748652310,0x2b69865743210,0x2b78965473210,0x2b89876543210,0x2b99867543210]⟩) (.leaf ⟨[15,50,81,161,324,400,608,648],0x91203b85a80708240b613a841a6b56b85345a3976a71b90,[0x3a09876543210]⟩))) (.node (.node (.leaf ⟨[15,50,100,193,273,656],0x321093985b498407b68b512b736545761437654236543021210,[0x1429684753201,0x1957984653201,0x14f9658743210,0x1758597643201,0x14e9647853120,0x1e98597643120,0x1f69857461320,0x1f79687452310,0x2067986453210,0x1af9684751230,0x1f28974653120,0x1ca9647851320,0x1ff9587643210,0x2099867453210,0x20b9786543210,0x20d9785643210]⟩) (.leaf ⟨[15,49,84,162,193,274,352,896],0x329aa94898765607218765341376547451654210332210,[]⟩)) (.leaf ⟨[15,50,81,161,276,608,896],0x24ab0a4785993709688136725435761467235416541022310,[0x2539875643210,0x2839785643201,0x2bd9875643120,0x3289876542310,0x3259785643210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,97,145,896],0xb132a98a029501a878746349127654987657564316253014320,[0x1069865743210,0x1359784653210,0x1357984653210,0x1069867543120,0x1359786453120,0x1357986453120,0x17c9867452310,0x1819876543210,0x1818976543210,0x17c9864752130,0x1819875643120,0x1818975643120]⟩) (.leaf ⟨[15,52,81,98,152,289,386,704],0xa33255a498718694701647352816458765652301422130,[0x3709687453210,0x37c9687452310]⟩)) (.node (.leaf ⟨[15,50,84,97,145,168,832],0xb12295083487a698057674356237642581476563510142130,[0x26e9867452310,0x26e8967452310,0x2799867543120,0x2798967543120]⟩) (.leaf ⟨[15,56,81,146,161,292,322,580,896],0xba495194727603876123765834576156542023132140,[]⟩))) (.node (.node (.leaf ⟨[15,81,162,352,400,560],0x240b41639ab75860a9127835619837645785624376542320110,[0x2187948653210,0x2198597643210,0x2187984563201,0x2198579463201,0x22f9854763021,0x2337984563120,0x2337948653102,0x2349687543210,0x22f9854760321,0x2337984561320,0x2337948651302,0x2349687542310,0x2358975643210]⟩) (.leaf ⟨[15,50,81,161,196,352,656,770],0x1539bb7a70104a460a8b165326245b3853a2a9478691b90,[]⟩)) (.leaf ⟨[15,50,81,100,385,656,800],0x4bb4a31a9069573872183476582165467352476542013210,[0x2839864753201,0x2849684573201,0x2e67984653201,0x3259864751230,0x3269684572130,0x3497984653120]⟩))))))

private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,81,161,304],0,[0x279857643210,0x327986543210,0x279875463210,0x327968453210,0x299854763210,0x339684753210,0x358974653210,0x339648573210,0x358947563210,0x379687543210,0x279857643120,0x327986543120,0x279875463120,0x327968453120,0x299854763120,0x339684753120,0x358974653120,0x339648573120,0x358947563120,0x379687543120,0x279857641320,0x327986541320,0x279875461320,0x327968451320,0x299854761320,0x339684751320,0x358974651320,0x339648571320,0x358947561320,0x379687541320,0x389867543210,0x389876453210,0x399875643210,0x3a9875643210,0x3b9786543210,0x3b9768453210]⟩) (.leaf ⟨[15,82,100,145,289,672,784],0x12abba479506539872187346536752487615465433021120,[0x2d49458763210,0x2d49548673120,0x34d9854671230,0x34d9584761320,0x3567984653210,0x3399548761320,0x3579874653210]⟩)) (.node (.leaf ⟨[15,49,82,162,193,276,776],0xb319203987a26298756742847165487503506416530141302,[0x2399875463210,0x2439876543102,0x2439875643120,0x2469857643210,0x23c9875462310,0x2509786543210,0x2519876543210]⟩) (.leaf ⟨[15,56,81,146,289,388,546,580],0xa49273a519384376583687642526547154651402100213,[0x36f8965740321,0x3629786540321,0x3627968540312,0x36f6589470321]⟩))) (.node (.node (.leaf ⟨[15,50,84,161,273,704],0x4322018a9594a39870675918726547856341765436542031120,[0x1259685743201,0x1119658743210,0x1308597643210,0x1359687543120,0x18a6978453021,0x1429658743120,0x16d8597643021,0x1989876452310,0x1819678452310,0x19b7968452310,0x1a09685742130,0x1a59758642310,0x1aa9687543210,0x1ba9786543210,0x1bc9678543210]⟩) (.leaf ⟨[15,50,84,104,145,289,642,772],0x2a4814339678a357973681756472545624654110022013,[0x3818749562310,0x3839876543210]⟩)) (.node (.leaf ⟨[15,81,100,152,161,274,546],0x4a19023a48598368377835057614176504265462540112203,[0x28c9748653120,0x2667948563120,0x2c08976453210,0x2669784651320,0x28c7984561320,0x2c09867542310,0x3159856742310,0x3158965473210,0x3168976453210,0x3169867542310]⟩) (.leaf ⟨[15,81,104,146,161,276,290,580,896],0xa13529880757490986317645271546536524041332210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,81,146,292,560],0x13823a50690a98ba476957b27613548b245367154376543201210,[0x999867543210,0x9a9658743210,0x9d6958743210,0xc26598743120,0x999876543201,0x9a9685743201,0x9d6985743201,0xc26589743102,0xb39865743021,0xc06985743021,0xc06958743012,0xe59876541320,0xe59867541302,0xdf9865742310,0xe69685741230,0xe86985741320,0xe69658741203,0xe86958741302,0xf07598641032,0xf29876543210,0xf39765843210,0xf47965843210,0xf58796543120,0xf58769543102]⟩) (.leaf ⟨[15,81,98,148,168,274,289,704],0x14302aba798580979862476353761455614652304312210,[0x3639687543210,0x3639687452301]⟩)) (.node (.leaf ⟨[15,49,84,162,322,385,536],0xa30941b9a5893738628735017465627504256416542201103,[0x2589578463120,0x2be6978453021,0x28e7849653120,0x2c07486953021,0x2a89875462301,0x25d9578462310,0x2699754862301,0x2d17986543201,0x2d29678543210,0x2d39865743210]⟩) (.leaf ⟨[15,50,84,152,161,321,608,896],0x12a49a45079870576824165376524761354635403213120,[]⟩))) (.node (.node (.leaf ⟨[15,97,176,336,386,529],0x210b4a4b50a93a9636893762541318764258726547658312010,[0x17a6978453210,0x17a6794853210,0x2109587463120,0x1de6978453120,0x2109854763120,0x1de6794853120,0x2136849753120,0x2136487953120,0x2109587461320,0x1de6978451320,0x2109854761320,0x1de6794851320,0x2136849751320,0x2136487951320,0x2197698543210,0x2197965843210]⟩) (.leaf ⟨[15,49,162,193,276,328,530,608],0xb1a389b402a79658768275343761541654652403123210,[0x38b6948573201,0x38e6947582301,0x3989867543210]⟩)) (.leaf ⟨[15,82,97,145,304,388,552],0x2304bab4909857a3698171634586725417625465432102130,[0x2ca8947652310,0x3019687543210,0x3197984653120,0x2769854761320,0x2f19684751320,0x33c9865743210,0x33d9786543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,100,385],0,[0x649876453201,0x649786453201,0x707986453201,0xa59876543210,0xa59786543210,0x649876543021,0x649786543021,0x707986543021,0xa59876453120,0xa59786453120,0x819876542310,0x819786542310,0xa97986543210,0x819876452130,0x819786452130,0xa97986453120,0xaf9874653210,0xaf9784653210,0xb07984653210,0xb19876543210,0xb19786543210,0xb29876543210,0xb29786543210,0xb29876453120,0xb29786453120,0xb39874653210,0xb39784653210]⟩) (.leaf ⟨[15,49,82,164,352,656,776],0x6b94895325b731a76416895254869b89a455a8217700a1b0,[0x3349876543210,0x33c7985643210,0x33c9758463120,0x3519748563102,0x3517984653012,0x3508954760213]⟩)) (.node (.leaf ⟨[15,49,82,162,321,388,536],0x322b9ba5a184796328752137654987654561465430100312,[0x2579875463210,0x2936987453201,0x2936894753210,0x2859875462310,0x2879587462310,0x2879854762301,0x29c7986542310,0x29d9687543210,0x29d9865743201]⟩) (.leaf ⟨[15,50,84,161,200,273,352,896],0xba41947958275607136754382564271654654330221130,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,224,276,641],0x204102b9a4ba9a3989875618732548764517536243657130120,[0x1619687543201,0x1496987453201,0x1959657843201,0x1966597843201,0x14a6987453120,0x1946984753120,0x1ec9687542130,0x1c76987451320,0x1ee9685743210,0x1f06984752310,0x1f29658742130,0x1f36598743120,0x1f49786543210,0x1f59785643210]⟩) (.leaf ⟨[15,52,81,161,194,274,608,772],0x139a4290a9587458672187635436547452654120313210,[0x38d9657843201,0x38f8945673210]⟩)) (.leaf ⟨[15,50,97,148,200,273,800],0x421ba09a5a097936578682365438715475623416540312210,[0x24c9685743210,0x2c58974652310,0x27b9658743201,0x2ed9857643201,0x2b49685743120,0x3189875643120]⟩))) (.node (.node (.node (.leaf ⟨[15,81,98,146,289,560],0x436025208919a87ba5a8691b736458713652475246374011320,[0x1229874653201,0x1229784563210,0x12e7984653210,0x14f9876543210,0x1548976543201,0x1548796453210,0x1229874652301,0x1229784562310,0x12e7984652310,0x14f9876542310,0x1548976542301,0x1548796452310,0x1569874653210,0x1588975643201,0x1588795463210,0x15a9876543210]⟩) (.leaf ⟨[15,52,81,146,161,322,608,772],0x34ba2180596735a8749218736567544562165320143210,[0x3749658743210,0x3778957643210]⟩)) (.node (.leaf ⟨[15,50,84,145,289,578,896],0x321ba3ba6589470987521876354576341654276540121230,[0x2609867543021,0x2446897453012,0x2e79876543201,0x2df9867452310,0x2e86897452301,0x2eb8965743201,0x2ee8694753201,0x2f69876543210]⟩) (.leaf ⟨[15,50,84,97,145,296,386,584,644],0xba9854510874346747262065723563151650032132104,[]⟩))) (.node (.node (.leaf ⟨[15,81,98,148,304,672],0x3209a3a96054b7b85b881b23654675134167453726543102210,[0x1d49857643120,0x2049786543210,0x2099857643102,0x2139786543201,0x1ba9784653021,0x1bd7984653021,0x2129786543021,0x21b9864751230,0x21d9784652310,0x21e7984652310,0x2279857643021,0x22e9786543210,0x22f9874653210,0x2309875643210]⟩) (.leaf ⟨[15,52,81,168,194,274,545,832],0x2a14b398a9987587507265343176545614652403321120,[0x38d9758643012,0x37c7958463021]⟩)) (.leaf ⟨[15,50,81,100,152,416,769],0x3b42b941a987a36950681796578531467253426541022310,[0x2dd9875643201,0x2769784653201,0x2777984653201,0x3198957642301,0x3448967543021,0x2949784650231,0x2957984650231,0x3498975643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,81,176,800],0x93322948580b78b665bab1a763541a765243a76514327654321010,[0x3b9648753210,0x3b6948753210,0x539587643201,0x535987643201,0x549875463201,0x559864753210,0x569684753210,0x566984753210,0x5b9648753201,0x5b6948753201,0x539587643021,0x535987643021,0x549875463021,0x559864753120,0x569684753120,0x566984753120,0x5b9648753021,0x5b6948753021,0x539587640321,0x535987640321,0x549875460321,0x559864751320,0x569684751320,0x566984751320,0x5b9648750321,0x5b6948750321,0x5d9865743210,0x5d8965743210]⟩) (.leaf ⟨[15,49,82,148,224,296,832],0x3bba294758638a5069156341274658765147623541203210,[0x3279758642130,0x32b8957643120,0x32d9758643102,0x32f8957643102,0x3559867540231]⟩)) (.node (.leaf ⟨[15,52,81,104,146,161,322],0,[0x2569867543120,0x25a8967543120,0x2689876543210,0x26f9867452310,0x2748967452310,0x2789874562310,0x2799876543210]⟩) (.leaf ⟨[15,81,148,161,290,328,530,608],0x3b4a92158a477318569276548726545643654310020321,[0x3935496873102,0x3a16957842310,0x3a29876543210]⟩))) (.node (.node (.leaf ⟨[15,50,97,208,273,644],0x204102b9a5a89a7983956837651423876547635246154130210,[0x1129685743210,0x1547984653201,0x1529658743201,0x1537598643201,0x1629687453120,0x16f9684753120,0x1b09867452310,0x1849687452310,0x1b16987452310,0x1bf9784652310,0x1d17984652310,0x1cf9658741320,0x1d07698542310,0x1dc9768543210,0x1dd8697543210,0x1de9875643210]⟩) (.leaf ⟨[15,49,146,193,290,324,536,608],0x4b5a32198a793719758265343876546524765410200321,[0x3886947853210,0x37e9548762301,0x38a9768543210]⟩)) (.node (.leaf ⟨[15,49,82,148,168,321,608],0x3b514ba89a93728957023675468134587265416540212130,[0x2af9857643201,0x2ea8957643201,0x2c79875643210,0x3199875643120,0x3239876541320,0x3259876543210]⟩) (.leaf ⟨[15,49,148,193,290,328,530,608,896],0x5aa29639845470621376518765275416345102432310,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,208,352,896],0x40335a99865097b728128b346521b765348b76514376542312010,[0xd17984653210,0xf89587643201,0xf96987543210,0xf89857463201,0xf96897453210,0xfd7984653201,0xf89587643021,0xf96987543120,0xf89857463021,0xf96897453120,0xfd7984653021,0xf89587640321,0xf96987541320,0xf89857460321,0xf96897451320,0xfd7984650321]⟩) (.leaf ⟨[15,52,81,146,161,290,328,580],0x2319a4a0938467583537619652448516705065220142103,[0x36a8967543210,0x36b9876543210]⟩)) (.node (.leaf ⟨[15,50,81,100,152,289,642],0x532901748ba97229658742438650087365615416530411032,[0x2699867543120,0x26a9786453210,0x2789786541320,0x2a88975640312,0x2be9876542310,0x2de9876543210,0x2df9876453210]⟩) (.leaf ⟨[15,49,146,224,292,336,584,896],0x1b4ab469a3591682736527865476352438765420301021,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,352,672],0x43bb29a349a5229752650187364084365817564176054011032,[0x1859865743210,0x1bb7985643210,0x1bb9758643120,0x1f49876543210,0x1bd9857643102,0x1f59876543201,0x1bd8975643012,0x1f58967543021,0x21b9865742103,0x21e8975643201,0x21e9857643021,0x2209876543210]⟩) (.leaf ⟨[15,50,81,100,152,161,448,770],0x425aa39395187687049187657463152654653210422130,[]⟩)) (.leaf ⟨[15,50,81,161,352,656,772],0x7218345a356293569978b2453ba97426b948285a76001ba0,[0x2559875643210,0x2d97985643201,0x2d99758463201,0x2fc8954763120,0x3349875642310,0x33e7985642310,0x33e9758462310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,296],0,[0x789865743210,0x829785642310,0x838975643210,0x829758642130,0x838957643120,0x929687541320,0x779867543201,0x807986543201,0x849758643102,0x858957643102,0xab9687542301,0x779876543021,0x807968543021,0x849785643012,0x858975643012,0xab9678542031,0xaf9865740213,0xb89876540321,0xb89867540231,0xd59876543210,0xd69876543210,0xd69867543120,0xd79876543210,0xd89876543210,0xd99786542310,0xd99768542130]⟩) (.leaf ⟨[15,52,81,98,146,161,448,772],0xba43218a95846798055238741675361726364210543120,[]⟩)) (.node (.leaf ⟨[15,49,84,162,193,274,776],0x329ab9a44893138675763217654861504745065420112203,[0x2579687543102,0x2898967453102,0x2969657843102,0x2a59857643210,0x2689875462310,0x2ba9786543201,0x2bb9876543210]⟩) (.leaf ⟨[15,82,97,176,273,388,552,704],0x5a42084a98985167317645276534731654654232130120,[0x3977496852301]⟩))) (.node (.node (.leaf ⟨[15,82,100,145,289,896],0x129a398408b584b70b756b21736545764237651436543021120,[0x1409857463210,0x1967895463201,0x1409587643120,0x1967985643021,0x1999876541320,0x1ad9587641320,0x1f38975642310,0x1ad9857461230,0x1f38795462130,0x1f79854761320,0x1f79584671230,0x2077984653210,0x20c9876543210]⟩) (.leaf ⟨[15,49,84,162,193,274,608,896],0x2a6904a5948370876312876541736547451654210332210,[]⟩)) (.leaf ⟨[15,50,84,145,289,448,608],0x15b4a9a433893687632018765402765476421565042012103,[0x29f8957643210,0x2d08697543210,0x2f79857643021,0x3228697543120,0x32c9867543210,0x3329687543210]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,146,289,546],0x93b08ab259a1928246787251387065470164556346543011032,[0x1189876543021,0x1079786543120,0x1277986543021,0x1278679453021,0x1077968543102,0x1187698453021,0x1879876543210,0x1889786543210,0x1897986543210,0x1898679453210,0x1887968543201,0x1877698453210,0x18a9876543210,0x18a8967543201,0x18a7698453210,0x18a6789453201]⟩) (.leaf ⟨[15,52,82,97,145,296,448,642],0x4339aa1ba9968527068264351872657543641520132140,[0x37a9876543210]⟩)) (.node (.leaf ⟨[15,52,88,97,145,290,642],0x3b1a238b40a28694822975106735784651675346500113402,[0x23e8965743120,0x2659785463021,0x28b7984653120,0x2719768453021,0x2be9786453120,0x27a9867541320,0x2e19876541320,0x3069876543210,0x3079876453210]⟩) (.leaf ⟨[15,49,82,164,193,276,328,546,648],0xa19288a3397537478362765146565414625401002213,[]⟩))) (.node (.node (.leaf ⟨[15,98,145,304,592,896],0x240b1a40a983597691384276587156423987654765234320110,[0x2176987453210,0x2179684753210,0x2309857463021,0x2336987453012,0x2308954763021,0x2339684753012,0x2309857460321,0x2336987450312,0x2308954760321,0x2339684750312]⟩) (.leaf ⟨[15,112,145,162,274,324,548,577],0xa442093788a51967852187635457426514365423132100,[0x39b9548763201,0x39c5948673210,0x39b4596783021,0x39e7856943210]⟩)) (.leaf ⟨[15,81,98,148,168,304,769],0x21a33a971984658b9758b7654b2653476425365430120021,[0x3299748562301,0x32a8947562301,0x29a9784653021,0x29b8974653021,0x2f19784560321,0x2f28974560321,0x34f9874653210,0x3509874653210]⟩))))))

private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,193,784],0x4361aa19809849052b78b76721b436528b76534b726514365430210,[0x289875643210,0x289857643210,0x2a9875463210,0x2a9857463210,0x347698453210,0x346798453210,0x369574863210,0x365974863210,0x369547863210,0x365947863210,0x289875643120,0x289857643120,0x2a9875463120,0x2a9857463120,0x347698453120,0x346798453120,0x369574863120,0x365974863120,0x369547863120,0x365947863120,0x289875641320,0x289857641320,0x2a9875461320,0x2a9857461320,0x347698451320,0x346798451320,0x369574861320,0x365974861320,0x369547861320,0x365947861320,0x3b9785463210,0x3b7985463210,0x3b9758463210,0x3b7958463210]⟩) (.leaf ⟨[15,82,100,152,304,385,545],0x510b4289a0a936a8597863574131764572653426543102210,[0x2f57948652301,0x3017489562310,0x2ce7948562031,0x2d87598463120,0x2f99584760321,0x3247984560231,0x2d78479651320,0x3588974653210,0x3599786453120]⟩)) (.node (.leaf ⟨[15,49,82,162,193,276,352],0,[0x2479876543210,0x24b9857643210,0x24e9876543210,0x2509786543210,0x2529876543210]⟩) (.leaf ⟨[15,52,81,162,200,274,545,832],0x124ba3879a798658603176548741532654652403321120,[0x3639758643102,0x3707958463021]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,193,776],0x32214a89a49859672987621376458753047645036514031102,[0x13d9867453210,0x13d8967453210,0x13d9845673210,0x13d8945673210,0x13d9876543120,0x13d8976543120,0x13d9854763120,0x13d8954763120,0x15c9846751320,0x15c9875461320,0x1bf9846753210,0x1bf8946753210,0x1bf9875463210,0x1bf8975463210]⟩) (.leaf ⟨[15,84,97,146,168,273,546,772],0x241bba8339684a37973581765472545642659101220013,[0x36a9584762130,0x3765894670132,0x3849865743210,0x3858965473201]⟩)) (.node (.leaf ⟨[15,81,100,152,162,274,545],0x2041b9ba8339785a379635576024805624751461542201103,[0x27a9748653102,0x2697948563021,0x28e8976453210,0x2699784650312,0x27a7984561320,0x28e9867542301,0x3179856742301,0x3178965473210,0x3188976453210,0x3189867542301]⟩) (.leaf ⟨[15,49,84,146,224,290,321,644,776],0x321a948a985878706217635635475614652413203210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,224,388],0,[0x969684753210,0x9d8974653210,0xc28947653210,0xc49876543210,0x969687453201,0x9d8976453201,0xc28946753201,0xc49875643201,0xae8976543021,0xbf8976453021,0xbf8974653012,0xd59857640321,0xd79587640321,0xdb8976542310,0xe39687451320,0xe88976452310,0xe39684751302,0xe88974652301,0xf09847653210,0xf19876543210,0xf29857643210,0xf39876543210,0xf69876453210,0xf69874653201]⟩) (.leaf ⟨[15,49,82,162,193,276,352,648],0x43ba9a9521858784063247651763547651652310242310,[]⟩)) (.node (.leaf ⟨[15,82,97,145,292,386,560],0x3bba8914a970653828682137465672534756416540213210,[0x2599854763210,0x2c17984653120,0x2c29847653210,0x2a09854762310,0x2af9584672301,0x2c97984652310,0x2ca9847653210,0x2d39478563201,0x2d49864753210,0x2d59784563210]⟩) (.leaf ⟨[15,50,84,97,152,416,704,769],0x4a19a45873769506237465815264761534625432011320,[]⟩))) (.node (.node (.leaf ⟨[15,97,176,336,385,530],0x430514ba2059773896912784653986714258765342654132010,[0x1789587463210,0x1789854763210,0x1dc9587463120,0x2126978453120,0x1dc9854763120,0x2126794853120,0x2126849753120,0x2126487953120,0x1dc9587461320,0x2126978451320,0x1dc9854761320,0x2126794851320,0x2126849751320,0x2126487951320,0x2199587463210,0x2199854763210]⟩) (.leaf ⟨[15,84,145,162,289,328,530,608],0x4b1a5a9879368258067163543726542645651403231210,[0x36e9548763120,0x36c6948753102,0x3955496873021,0x3776948752301,0x3989758643210]⟩)) (.leaf ⟨[15,50,81,161,324,648,784],0x3bb72a55940a186798782364513765476514365240123120,[0x24a9854763210,0x2c96794853201,0x2cb9648753201,0x31a6978453120,0x2779875461320,0x2f29687451320,0x33d7985462310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,164,769],0x14433a78b9821ab917915b682b79654276543762953654300021,[0x659678453210,0x656978453210,0xa69758463210,0xa67958463210,0x659687543120,0x656987543120,0xa69785643120,0xa67985643120,0xa99867541230,0x838597641320,0x835897641320,0xa99876451320,0x838579461230,0x835879461230,0xb49876543210,0xb58695742310,0xb56895742310,0xb58659472130,0xb56859472130,0xb69768543120,0xb67968543120,0xb69786453210,0xb67986453210,0xb79876543210,0xb78976543210]⟩) (.leaf ⟨[15,81,98,176,276,648,800],0x1a39a36514b79865b8276542b7534765423b765432001021,[0x33d9658743120,0x3539648753102,0x32b9864753021,0x32c6894753021,0x3498594760231,0x35d9864753210]⟩)) (.node (.leaf ⟨[15,49,82,148,224,290,577],0x1b2135a79b84836a95892873654372654654276540010321,[0x28f9876543210,0x29a9867543201,0x29a8965743210,0x29c9876543210,0x29e9876543210]⟩) (.leaf ⟨[15,50,84,161,200,273,608,896],0x14a29b4a089870756836154327654761435652403321120,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,224,273,641],0x40220a3a9b178a9649856138726547641538736456542130210,[0x1629685743201,0x1936984753201,0x14b9658743201,0x14c6598743201,0x1629687543021,0x1936987453021,0x14b9657843021,0x14c6597843021,0x1ed9687542310,0x1f16987452310,0x1ed9685742130,0x1f16984752130,0x1c89658741320,0x1c96598743210,0x1f58697543210,0x1f58695743120]⟩) (.leaf ⟨[15,56,81,148,162,289,322,580],0x30a578a5132979873863474206510654265615441202013,[0x3679658470312,0x3729867540231,0x37d8496572310,0x3909876453210]⟩)) (.leaf ⟨[15,50,84,168,193,273,800],0x4b143a892978b36a56091375482164567235476540212310,[0x2a09685743201,0x30e9875643201,0x2b49648752301,0x3188947652301,0x24d9658743120,0x2c68947652130,0x27c9685741230,0x2ee9875641230]⟩))) (.node (.node (.node (.leaf ⟨[15,49,98,193,274,656],0x2140b2b385a9490856a978137264538765214765465a3011320,[0x1249857463210,0x1239687453201,0x12f7986453210,0x1429784653201,0x14b8974653210,0x1509658743210,0x1559786543201,0x1249857462310,0x1239687452301,0x12f7986452310,0x1429784652301,0x14b8974652310,0x1509658742310,0x1559786542301,0x1579867453210,0x1599786453201,0x15b9785643210]⟩) (.leaf ⟨[15,50,84,97,145,168,322,896],0xb31a2935097895707461684354875612465652301214230,[]⟩)) (.node (.leaf ⟨[15,49,84,162,193,280,770],0x43159ba949083832767853176045027654265465410221103,[0x2709678453021,0x2978967453021,0x2aa9647853021,0x2ab8946753120,0x2659875461320,0x2a96789450321,0x2f89785641320,0x2c08947651320,0x2f99786543210,0x2fa9876543210]⟩) (.leaf ⟨[15,50,81,148,161,296,322,580,896],0x245a19a8593808764317645426576526531013243210,[]⟩))) (.node (.node (.leaf ⟨[15,49,100,146,336,896],0xa0923985b87407b685612b73654b14653675413762543102210,[0x1c29865743210,0x1da7984653120,0x1b99687453201,0x1be7986453201,0x20c8975643201,0x21c9867451320,0x21d9687451230,0x21f7986452130,0x2259865741302,0x22a8975643120]⟩) (.leaf ⟨[15,52,88,161,194,273,546,832],0x2a14b398a9987587503176547265435624651403312210,[0x3639748653021,0x36b7958463012,0x38d9748651320,0x3797948561302]⟩)) (.leaf ⟨[15,50,84,104,145,416,769],0x3b42b941a976a38950681753428691567235476541022310,[0x2e09865743201,0x3069784653201,0x3077985643201,0x2c78957643201,0x2c88957643021,0x2fe8957640321,0x34a9876543210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,176,336,608],0x504403a1583a796b789b217345629864b1587b526341b7265432100,[0x5c5987643210,0x5c9587463210,0x5c9854763210,0x5d9548763210,0x5d5948673210,0x5d5496873210,0x5c5987643201,0x5c9587463201,0x5c9854763201,0x5d9548763201,0x5d5948673201,0x5d5496873201,0x5c5987643021,0x5c9587463021,0x5c9854763021,0x5d9548763021,0x5d5948673021,0x5d5496873021,0x5c5987640321,0x5c9587460321,0x5c9854760321,0x5d9548760321,0x5d5948670321,0x5d5496870321,0x5e9867543210]⟩) (.leaf ⟨[15,49,82,148,296,448,608],0x3bba829458a3895606157341274658715647623540123210,[0x32c8957643120,0x3388697541320,0x3308957643102,0x34b8697542301,0x34c8697542031,0x3569867540231]⟩)) (.node (.leaf ⟨[15,52,82,97,145,296,386],0,[0x2379865743120,0x2569784563021,0x25c9876543210,0x2629867543210,0x2699687453210,0x2569864752310,0x2759876542310,0x27a9867542310,0x27b9876543210,0x27c9786453210]⟩) (.leaf ⟨[15,52,82,145,224,289,584,770],0x1bb29a48a9683778053176545764136524265432103120,[0x3669758643120,0x3847956843012,0x3959758642310]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,448,772],0xb22a439a481968797065813765423876547654126543102130,[0x1557984653201,0x1557948563201,0x1619857643120,0x1619875463120,0x1849857641320,0x1b29587641320,0x1b36987542310,0x1849875461320,0x1b29578461320,0x1b36978452310,0x1d26984751320,0x1d26948571320,0x1de7958643210,0x1de7985463210]⟩) (.leaf ⟨[15,49,82,148,224,290,577,896],0x1bbaa95848377156923876543765242645653420010321,[]⟩)) (.node (.leaf ⟨[15,49,82,100,152,385,800],0x3ba2ba459870816985613746576135427653465240122130,[0x30b9857642310,0x3139847652130,0x2b09784650321,0x2eb8975640321,0x3269865742310]⟩) (.leaf ⟨[15,49,193,274,324,416,546,592,644],0xb3905421587a283042617395945aa6341753b71869ab0,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,112,400,672,832],0x240049b6a8b69a971387645231985746781642358762351432100,[0xfe5987643210,0xfe9587463210,0xfe9854763210,0xfe5987643201,0xfe9587463201,0xfe9854763201,0xfe5987643021,0xfe9587463021,0xfe9854763021,0xfe5987640321,0xfe9587460321,0xfe9854760321]⟩) (.leaf ⟨[15,52,82,97,145,290,644,776],0x1427aa83398509375873624761565425064065101224103,[0x3699875643210,0x36c9876543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,168,770],0xba33152892948098266572045763761435476510650143102,[0x23b9865743120,0x25b9875643120,0x25b8975643120,0x2659867543120,0x2658967543120,0x2789874651320,0x2788974651320,0x2e09876543210,0x2e08976543210]⟩) (.leaf ⟨[15,49,194,336,416,608,656,772],0x12a5ba6981982394857676345247836534765204321001,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,352,896],0x23b49a4ba929327685280173564768a05017564176354011302,[0x1869865743210,0x1bc7985643210,0x1869867543201,0x1bc7986543201,0x1be8976543021,0x1be8975643012,0x21c9867542130,0x21f8976543210,0x21c9865742103,0x21f8975643201]⟩) (.leaf ⟨[15,50,81,100,152,289,448,642],0x433295aa95718698071476358761452654652310422130,[0x37a9786453120,0x3919876542310]⟩)) (.leaf ⟨[15,82,97,176,273,644,800],0x3b4ab98a8056931672187346572635487615465422130120,[0x2da9658743201,0x2e68594763120,0x32f9864752310,0x3099684752310,0x3306894752310,0x33f9658741320,0x3429765843210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,776],0x5324b10a99a816219783a91583756467420508765476532403201,[0x799865743210,0x869685743210,0x866985743210,0x869658743120,0x866958743120,0x799867543201,0x869687543201,0x866987543201,0x869657843102,0x866957843102,0x799876543021,0x869678543021,0x866978543021,0x869675843012,0x866975843012,0xb09876540321,0xb09867540231,0xb09865740213,0xda9876543210,0xdb9786543210,0xdb7986543210,0xdb9768543120,0xdb7968543120,0xdb9765843102,0xdb7965843102]⟩) (.leaf ⟨[15,56,81,98,146,161,324,644],0xa2339495868920172428780163454637650176501413052,[0x35f9876543210]⟩)) (.node (.leaf ⟨[15,49,84,162,193,274,352],0,[0x2a39758643210,0x2a69875643210,0x2ac9786543210,0x2b39758642310,0x2b69876543210,0x2ba9786543201,0x2bc9876543210]⟩) (.leaf ⟨[15,49,82,164,321,400,608,648],0x1723aba45060568314b93252765b9b94278685289011ab0,[0x39a7594862310,0x3a49578463120]⟩))) (.node (.node (.leaf ⟨[15,50,84,168,321,641],0x2104529a88ba5b8972a98320376453769047651436154301102,[0x1649854763201,0x1695974863201,0x1699547682301,0x1735476983210,0x16e9587463021,0x19c5968472031,0x1479546782031,0x1516485973120,0x19c9586740231,0x16e5978640321,0x1475964870231,0x1514658791320,0x20e9857642310,0x20f9875643120,0x20e8975463210,0x20f8957461320]⟩) (.leaf ⟨[15,50,81,104,148,289,642,772],0x24b1ab93a37603865973401276584517652605401224103,[0x3789768543102,0x3919876543210]⟩)) (.leaf ⟨[15,50,84,145,289,608,896],0x29a4834a93883757361087265401756476215465400121203,[0x2849875643201,0x2bd9786543201,0x3269875643120,0x32e9786543210]⟩))) (.node (.node (.node (.leaf ⟨[15,52,97,145,274,578],0xa29023b1a954879876275621387065487154336546054013102,[0x1089865743120,0x1379785643021,0x1199658743021,0x1287958643120,0x1437598643012,0x17d9867453210,0x18b9687453210,0x18c7986453210,0x18d8974653210,0x18e8794653210,0x18f9768543210,0x1908976543210,0x1918796543201,0x1929768543210,0x1938976453210,0x1948796453201,0x1959875643210,0x1969876543210]⟩) (.leaf ⟨[15,52,82,97,145,296,642,832],0x3ab9a15437946027868243651872657645651302142130,[0x36e9867543120]⟩)) (.node (.leaf ⟨[15,50,84,97,145,296,448],0,[0x2769876543210,0x2de9786453210,0x27d9876543120,0x2e29786453120,0x3069876541320]⟩) (.leaf ⟨[15,52,81,161,194,274,296,580,896],0x2bbaa319491567865827654375456346542103020321,[]⟩))) (.node (.node (.leaf ⟨[15,49,208,352,672,784],0x15003659b69847a4286157338712456a9287165276543432010,[0x21a7986543210,0x21a9768543210,0x2357986543210,0x2359768543210,0x2357986543120,0x2359768543120,0x2357986541320,0x2359768541320]⟩) (.leaf ⟨[15,50,84,152,193,289,608,770],0x124bba98397a8596802176545761437524635430213210,[0x37c9647853021,0x39b7946853021]⟩)) (.leaf ⟨[15,82,100,145,304,392,545],0x21397a3818b579465b6823654b7465376524365430012201,[0x29d7948653210,0x3467689542310,0x2cb7948563120,0x3017598463021,0x3447984561230,0x3518975643210,0x3529786543210]⟩))))))

private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148],0,[0x229865743210,0x239875643210,0x238975643210,0x239857643120,0x238957643120,0x2c9876543210,0x229867543201,0x239876543201,0x238976543201,0x239856743102,0x238956743102,0x2c9875643201,0x229876543021,0x239867543021,0x238967543021,0x239865743012,0x238965743012,0x2c9857643021,0x3c9876542310,0x3c9867542130,0x3d9876543210,0x3d8976543210,0x3c9865742103,0x3d9875643201,0x3d8975643201,0x3d9857643021,0x3d8957643021,0x3e9876543210,0x3f9876543210,0x409876543210,0x408976543210,0x409867543120,0x408967543120,0x419876543210,0x409865743102,0x408965743102,0x419875643201,0x419857643021]⟩) (.leaf ⟨[15,50,84,200,289,641,784],0x3bb4a281a979380658621765487615476234565430123210,[0x2fa9584763201,0x3235974863201,0x2cd9548762301,0x2e89857463021,0x2f35789463021,0x2f49547862031,0x2cc5789461320,0x3597985463210]⟩)) (.node (.leaf ⟨[15,49,82,162,193,276,608],0x391023b0592a8584a98684273165467253754617650141320,[0x2478945673210,0x24c9857643210,0x24e8945672310,0x2519876543210,0x2539876543210]⟩) (.leaf ⟨[15,56,82,100,145,289,644,770],0x9ba14237a3988367395658276427541654654101200213,[0x3758964750231,0x3758694570321,0x36f7984650213,0x3649768540321,0x3a19876543210]⟩))) (.node (.node (.leaf ⟨[15,81,98,148,161,304],0,[0x13e9847563210,0x13f8947563210,0x16f9876453210,0x13e9874653120,0x13f8974653120,0x16f9867543120,0x17b9845671320,0x1a19874563210,0x1a28974563210,0x1a19847653120,0x1a28947653120,0x1bf9876543210,0x1c09856473210,0x1c18956473210,0x1c29876453210,0x1c29867543120]⟩) (.leaf ⟨[15,49,82,148,224,290,577,772],0x1bbaa95628483771659238765437545642653420010321,[0x3849768543102,0x3847965843120]⟩)) (.node (.leaf ⟨[15,52,81,146,200,289,770],0x13b42ba939847a98038375071654706851265465240121023,[0x2459685743021,0x28d8965743021,0x2929658743021,0x2937956843012,0x3129786542310,0x3199876543210,0x31a9867543210]⟩) (.leaf ⟨[15,50,81,161,196,280,352,642,772],0x13a25a79588467904217645382567534651420313210,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,49,82,224,772],0x40330a1989a4b892768b57b27631542b654317645376524310210,[0x978694753210,0x976894753210,0xc39867543210,0xc38967543210,0x978697453201,0x976897453201,0xc39865743201,0xc38965743201,0xac9857643021,0xda9876542310,0xd88597640321,0xd85897640321,0xe48697451320,0xe46897451320,0xe48694751302,0xe46894751302,0xf19876542310,0xf18976542310,0xf49876543210,0xf48976543210]⟩) (.leaf ⟨[15,81,98,146,161,276,552,832],0x342b1a0876b59a309768462357861451754263501243210,[0x3618947563201,0x3619847652310]⟩)) (.node (.leaf ⟨[15,81,98,146,289,388,560],0x3ba96ba95280418796323186745872654715465430122310,[0x28f7984653210,0x27b9854762301,0x27b9584672310,0x29c7984652310,0x2d29847653201,0x2d29487563210,0x2d49875643201,0x2d49785463210]⟩) (.leaf ⟨[15,49,82,164,200,352,400,769],0x215bba9894a85176938465327654763254654303120021,[]⟩))) (.node (.node (.leaf ⟨[15,49,193,336,672,770],0x4760321bb23602815875b1834a6a8b645328951439751a99ab0,[0x1798957643210,0x1799875463210,0x1dd8957643120,0x2115789643120,0x1dd9875463120,0x2117598463120,0x2115764893120,0x2117546983120,0x1dd8957641320,0x2115789641320,0x1dd9875461320,0x2117598461320,0x2115764891320,0x2117546981320]⟩) (.leaf ⟨[15,50,97,145,322,416,532,704],0x230ba849085769657817256341376547452654112033210,[0x3988796543201]⟩)) (.leaf ⟨[15,81,98,148,304,385,552],0x120ab9ba40936898757883265436714575641362541302210,[0x31f8947653201,0x3359487653210,0x2509684753120,0x2c87984653021,0x2d88479652130,0x2de9854761230,0x2ef9584761320,0x33e9865743120,0x33f9786543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,321],0,[0x679854763201,0x7e7894653201,0x699648573210,0x738967453201,0xa68694753210,0x679587463021,0x7e7986453021,0x699465873120,0xa68967453120,0x738694753021,0xaf9867542310,0xaf9685742130,0xb87986543210,0x7f9875461320,0x849587461320,0xab8976453210,0x849854761230,0xab8794653120,0x939547681320,0xb59876453210,0xb59784653120,0xb99876543210,0xba9876543210,0xba9785643120,0xbb9875463210,0xbc9786453210,0xbc9874653120,0xbd9875463210]⟩) (.leaf ⟨[15,49,82,164,352,400,704],0x325b49ab9a59680218764351376548761547652431302210,[0x3549687543210,0x35a9687543201,0x35a9678453021,0x35d9687543210]⟩)) (.node (.leaf ⟨[15,49,82,148,321,416,546],0x21453ab9ba42837197692873654386254678576540100321,[0x28a7985643201,0x2908697543210,0x2949865743210,0x2987895642301,0x29b7968543201,0x29d8697542310,0x29f8976543210]⟩) (.leaf ⟨[15,50,84,145,224,289,584,896],0x384aa45989168705237654127654765134654221301320,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,152,385],0,[0x11d9864753201,0x11e9784653201,0x15f8975643201,0x18c8957642301,0x1e29876543210,0x11d9867453021,0x11e9786453021,0x15f8976543021,0x18c8956742031,0x1e29875643120,0x1399786450321,0x18b8976540321,0x1399784650231,0x18b8975640231,0x1719857641320,0x1f69867542310,0x1f79876543210,0x1f69865742130,0x1f79875643120]⟩) (.leaf ⟨[15,52,82,104,145,289,386,704],0xa3428149a7896778503175642716545624654303122130,[0x3879678543210,0x3909687542310]⟩)) (.leaf ⟨[15,82,97,148,168,273,800],0x3b51ba84a278089985613675476234527165465430221130,[0x27c9648753201,0x2ee8947653201,0x2a09684753120,0x30e8974653120,0x27b9684751320,0x2ed8974651320,0x32d9865743210,0x32e9865743210]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,162,321,896],0x214ab9a4977368097865823765411873265465423654011320,[0x1259857643201,0x1259586743210,0x1307986543210,0x1359875463210,0x1419587463210,0x14c8976453201,0x1419854763201,0x14c8794653210,0x1259857642301,0x1259586742310,0x1307986542310,0x1359875462310,0x1419587462310,0x14c8976452301,0x1419854762301,0x14c8794652310,0x15a9875463210]⟩) (.leaf ⟨[15,56,81,98,148,161,324,386],0,[0x3719876543210]⟩)) (.node (.leaf ⟨[15,82,97,145,164,304,770],0x2104bba9609837a3798581372654376542765465412013210,[0x2ac9784563120,0x2ad8974653120,0x2e09854762310,0x2ef9784652310,0x2f08974653210,0x2f99748653210,0x2fa8947653210,0x2fb9865743210,0x2fc8965743210]⟩) (.leaf ⟨[15,50,84,97,145,296,388,584,642],0x5b2a439a275847298267365463565341765100143102,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,164,448,784],0x429a30b858b604b795681723654175643b61453726543012210,[0x1d77985643210,0x1db7958643120,0x1bb9687453201,0x1bc6987453201,0x20d8957643201,0x20b7984653012,0x21c9875460321,0x21e9678451230,0x21f6978451230,0x2297985642301,0x22b8957643120,0x2308976453210]⟩) (.leaf ⟨[15,50,81,148,224,289,328,642],0x4b2a8197a8396a57063276548164527354651421303210,[0x3949786543120]⟩)) (.leaf ⟨[15,50,81,148,224,296,769],0x2b4a1947b893a38950681765472681567352436541203210,[0x2b79785642301,0x2c98975643201,0x3159758643201,0x31b8957643201,0x2c49785643021,0x2cc8975643021,0x2d18975640321,0x2ff9867540321]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,193],0,[0x5f9857643210,0x609876543210,0x608976543210,0x5f9875463210,0x609867453210,0x608967453210,0x609854763210,0x608954763210,0x609845673210,0x608945673210,0x619876543210,0x5f9857642310,0x609876542310,0x608976542310,0x5f9875462310,0x609867452310,0x608967452310,0x609854762310,0x608954762310,0x609845672310,0x608945672310,0x619876542310,0x629857643210,0x628957643210,0x639876543210,0x629875463210,0x628975463210,0x639867453210,0x639854763210,0x639845673210]⟩) (.leaf ⟨[15,49,82,148,296,608,896],0x2b4ab4a93893786507186546278151836543765241023210,[0x3089875643210,0x3289785642310,0x32e9785643012,0x34d9875640312]⟩)) (.node (.leaf ⟨[15,52,82,97,145,296,642],0x3bb24a189a25689722387746305681354476516500143102,[0x2388965743120,0x25b9784653021,0x2577984653120,0x2619867543120,0x26a9876543120,0x25a8964752310,0x2707984652310,0x27d9876543210,0x27e9876543210]⟩) (.leaf ⟨[15,52,162,193,273,328,530,608],0x1b5a8b940a293678562176548724356514365403321210,[0x37b9548763021,0x3666948573102,0x37a6598743012,0x3945948672301,0x3a39658743210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,352,400],0,[0x1139875643210,0x1589876453210,0x1589867543210,0x1789687543210,0x1c09875643210,0x1d69876453210,0x1d69867543210,0x1dc9687543210,0x1c09875642310,0x1d69876452310,0x1d69867542310,0x1dc9687542310,0x1df9876543210]⟩) (.leaf ⟨[15,49,82,148,290,448,577,672],0x3a594a3489738653219876541276547415652420100213,[0x3868796543210,0x38a8796542310]⟩)) (.node (.leaf ⟨[15,50,84,145,168,321,608],0x2ab931895a47937568081765437146575624362540123210,[0x2739857642301,0x2de8957642301,0x31a9875643210,0x2499857643021,0x2948957643021,0x2c89875643120,0x3249876541320,0x3269876543210]⟩) (.leaf ⟨[15,98,148,161,280,321,530,704,800],0x25aa01769539084784352641726563547615402312310,[]⟩)))) (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161],0,[0xff9865743210,0x1009876543210,0x1008976543210,0x1009867453210,0x1008967453210,0x1019876543210,0x1029874653210,0x1039876543210,0x1038976543210,0x1039867453210,0x1038967453210,0x1049876543210,0x1059876543210,0x1058976543210,0x1069876543210,0x1069867453210]⟩) (.leaf ⟨[15,52,82,97,145,290,448,644],0x23b94a45a9918675068271365448523765165310224130,[0x36c9876543210]⟩)) (.node (.leaf ⟨[15,52,81,98,152,289,642],0x1b32093b8a24769a524926847503786145673506150411302,[0x25a9874653021,0x23c9784563120,0x25c7984653012,0x2669867543021,0x2679786453120,0x2689784561320,0x2a87984650312,0x2e19786452310,0x2e29876543210,0x2e39876453210]⟩) (.leaf ⟨[15,56,81,98,146,161,324,644,776],0x4a39a2076953374158738164756216050264210542103,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,392,656],0xb3902aa41569850782986234765815764671534762354013210,[0x1829864753210,0x1839784653210,0x1847984653210,0x1f98796543210,0x1829867453201,0x1839786453201,0x1847986453201,0x1f98795643201,0x1fa8796543021,0x1ee7986450231,0x1ee7984650213,0x2219876543210,0x2219875643201]⟩) (.leaf ⟨[15,50,84,97,168,273,642,832],0x342a19085a7798608568475311763456524263501421230,[0x3799867543120]⟩)) (.leaf ⟨[15,50,81,161,352,400,704],0xb33a259958477802187645312a9876567452346511403210,[0x3059687543210,0x3429687543210,0x3429687542310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224],0,[0x879875643210,0x878975643210,0x879857643120,0x878957643120,0xac9876543210,0x879876543201,0x878976543201,0x879856743102,0x878956743102,0xac9875643201,0x879867543021,0x878967543021,0x879865743012,0x878965743012,0xac9857643021,0xd59876543210,0xd58976543210,0xd59875643201,0xd58975643201,0xd59857643021,0xd58957643021,0xda9876543210,0xdc9876543210,0xdc9875643201,0xdc9857643021]⟩) (.leaf ⟨[15,52,81,98,146,161,328,896],0xb3a25834057a19804767245631987266724561301413250,[]⟩)) (.node (.leaf ⟨[15,49,84,162,193,274,608],0x842b01a3895937460a7521987654376542653416540221130,[0x2a49857643210,0x2a68946573120,0x2ad9875643210,0x2b49857643210,0x2b78946573210,0x2bb9876543210,0x2bd9876543210]⟩) (.leaf ⟨[15,81,98,176,276,385,552,704],0x5aa4041897985267326745172654736154654331230210,[0x3a36495873201]⟩))) (.node (.node (.leaf ⟨[15,50,100,208,273,641],0x20a308a3b59b1984768751b792654b164537625436543120210,[0x16f9685743201,0x1c47984653201,0x1549658743201,0x1556589743201,0x1769658743021,0x1777598643120,0x2059867452310,0x1f89687452310,0x2066987452310,0x1fd9685741320,0x20e7984653120,0x1d19658741320,0x1d27589642310,0x2109768543210,0x2118697543210,0x2129875643210]⟩) (.leaf ⟨[15,82,97,148,168,273,546,772],0x1a58b29339846a37973521765485246415765402201103,[0x36f9684752310,0x36a6894571302,0x3929865743210,0x3938965473201]⟩)) (.leaf ⟨[15,81,98,148,161,304,776],0x1b0a29b460a37559838723764576534187651465241032210,[0x2ba9748563201,0x2bb8947563210,0x2ba9784653021,0x2bb8974653120,0x2dd9845671320,0x3339856473210,0x3348956473210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,84,104,145,289],0,[0x11d9875643201,0x11d9785462301,0x1639876543201,0x1099876543210,0x12a9876543210,0x12a9786452310,0x1399876543120,0x1659876543120,0x18b9786453120,0x1399786451320,0x18b9876541320,0x1659786451320,0x1979876543210,0x1989876543210,0x1989786452310,0x1999876543210]⟩) (.leaf ⟨[15,49,82,148,193,290,552,832],0x4a39b168a5970428768243751327657635645101224130,[0x37c9857642310]⟩)) (.node (.leaf ⟨[15,50,84,97,145,296,704],0x132a4598357a796826094826548763576251461530142130,[0x2729876543210,0x2df9786543210,0x27b9876543120,0x2e39786543120]⟩) (.leaf ⟨[15,49,82,164,193,276,392,546,584],0xa29573a6813534769342865471514657652401002213,[]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,148,162,193],0,[0x2369876543210]⟩) (.leaf ⟨[15,52,88,146,224,289,577,770],0x4ab4a29819783798057163453726542654651413203210,[0x38f9758643012,0x3937956843012,0x3939758640312,0x38f7956840312]⟩)) (.leaf ⟨[15,49,82,196,385,552,784],0x233aa9b187451b769b5826354b7654376524365431002021,[0x2989857463201,0x29c7698452310,0x31d6947853201,0x2c97589462130,0x3439574861320,0x3539785463210]⟩))))))

private def rowsTree : BTree Row :=
  (.node (.node (.node (.node subTree_0 subTree_8) (.node subTree_4 subTree_12)) (.node (.node subTree_2 subTree_10) (.node subTree_6 subTree_14))) (.node (.node (.node subTree_1 subTree_9) (.node subTree_5 subTree_13)) (.node (.node subTree_3 subTree_11) (.node subTree_7 subTree_15))))

set_option maxHeartbeats 256000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx [3] 3 rowsCount rowsTree idx = true) := PLift.up (by
  have c0 : checkRange [3] 3 935 rowsTree 0 16 = true := by decide +kernel
  have c1 : checkRange [3] 3 935 rowsTree 16 16 = true := by decide +kernel
  have c2 : checkRange [3] 3 935 rowsTree 32 16 = true := by decide +kernel
  have c3 : checkRange [3] 3 935 rowsTree 48 16 = true := by decide +kernel
  have c4 : checkRange [3] 3 935 rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange [3] 3 935 rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange [3] 3 935 rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange [3] 3 935 rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange [3] 3 935 rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange [3] 3 935 rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange [3] 3 935 rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange [3] 3 935 rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange [3] 3 935 rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange [3] 3 935 rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange [3] 3 935 rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange [3] 3 935 rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange [3] 3 935 rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange [3] 3 935 rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange [3] 3 935 rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange [3] 3 935 rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange [3] 3 935 rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange [3] 3 935 rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange [3] 3 935 rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange [3] 3 935 rowsTree 368 16 = true := by decide +kernel
  have c24 : checkRange [3] 3 935 rowsTree 384 16 = true := by decide +kernel
  have c25 : checkRange [3] 3 935 rowsTree 400 16 = true := by decide +kernel
  have c26 : checkRange [3] 3 935 rowsTree 416 16 = true := by decide +kernel
  have c27 : checkRange [3] 3 935 rowsTree 432 16 = true := by decide +kernel
  have c28 : checkRange [3] 3 935 rowsTree 448 16 = true := by decide +kernel
  have c29 : checkRange [3] 3 935 rowsTree 464 16 = true := by decide +kernel
  have c30 : checkRange [3] 3 935 rowsTree 480 16 = true := by decide +kernel
  have c31 : checkRange [3] 3 935 rowsTree 496 16 = true := by decide +kernel
  have c32 : checkRange [3] 3 935 rowsTree 512 16 = true := by decide +kernel
  have c33 : checkRange [3] 3 935 rowsTree 528 16 = true := by decide +kernel
  have c34 : checkRange [3] 3 935 rowsTree 544 16 = true := by decide +kernel
  have c35 : checkRange [3] 3 935 rowsTree 560 16 = true := by decide +kernel
  have c36 : checkRange [3] 3 935 rowsTree 576 16 = true := by decide +kernel
  have c37 : checkRange [3] 3 935 rowsTree 592 16 = true := by decide +kernel
  have c38 : checkRange [3] 3 935 rowsTree 608 16 = true := by decide +kernel
  have c39 : checkRange [3] 3 935 rowsTree 624 16 = true := by decide +kernel
  have c40 : checkRange [3] 3 935 rowsTree 640 16 = true := by decide +kernel
  have c41 : checkRange [3] 3 935 rowsTree 656 16 = true := by decide +kernel
  have c42 : checkRange [3] 3 935 rowsTree 672 16 = true := by decide +kernel
  have c43 : checkRange [3] 3 935 rowsTree 688 16 = true := by decide +kernel
  have c44 : checkRange [3] 3 935 rowsTree 704 16 = true := by decide +kernel
  have c45 : checkRange [3] 3 935 rowsTree 720 16 = true := by decide +kernel
  have c46 : checkRange [3] 3 935 rowsTree 736 16 = true := by decide +kernel
  have c47 : checkRange [3] 3 935 rowsTree 752 16 = true := by decide +kernel
  have c48 : checkRange [3] 3 935 rowsTree 768 16 = true := by decide +kernel
  have c49 : checkRange [3] 3 935 rowsTree 784 16 = true := by decide +kernel
  have c50 : checkRange [3] 3 935 rowsTree 800 16 = true := by decide +kernel
  have c51 : checkRange [3] 3 935 rowsTree 816 16 = true := by decide +kernel
  have c52 : checkRange [3] 3 935 rowsTree 832 16 = true := by decide +kernel
  have c53 : checkRange [3] 3 935 rowsTree 848 16 = true := by decide +kernel
  have c54 : checkRange [3] 3 935 rowsTree 864 16 = true := by decide +kernel
  have c55 : checkRange [3] 3 935 rowsTree 880 16 = true := by decide +kernel
  have c56 : checkRange [3] 3 935 rowsTree 896 16 = true := by decide +kernel
  have c57 : checkRange [3] 3 935 rowsTree 912 16 = true := by decide +kernel
  have c58 : checkRange [3] 3 935 rowsTree 928 7 = true := by decide +kernel
  have m0_0 := checkRange_add rfl rfl c0 c1
  have m0_1 := checkRange_add rfl rfl c2 c3
  have m0_2 := checkRange_add rfl rfl c4 c5
  have m0_3 := checkRange_add rfl rfl c6 c7
  have m0_4 := checkRange_add rfl rfl c8 c9
  have m0_5 := checkRange_add rfl rfl c10 c11
  have m0_6 := checkRange_add rfl rfl c12 c13
  have m0_7 := checkRange_add rfl rfl c14 c15
  have m0_8 := checkRange_add rfl rfl c16 c17
  have m0_9 := checkRange_add rfl rfl c18 c19
  have m0_10 := checkRange_add rfl rfl c20 c21
  have m0_11 := checkRange_add rfl rfl c22 c23
  have m0_12 := checkRange_add rfl rfl c24 c25
  have m0_13 := checkRange_add rfl rfl c26 c27
  have m0_14 := checkRange_add rfl rfl c28 c29
  have m0_15 := checkRange_add rfl rfl c30 c31
  have m0_16 := checkRange_add rfl rfl c32 c33
  have m0_17 := checkRange_add rfl rfl c34 c35
  have m0_18 := checkRange_add rfl rfl c36 c37
  have m0_19 := checkRange_add rfl rfl c38 c39
  have m0_20 := checkRange_add rfl rfl c40 c41
  have m0_21 := checkRange_add rfl rfl c42 c43
  have m0_22 := checkRange_add rfl rfl c44 c45
  have m0_23 := checkRange_add rfl rfl c46 c47
  have m0_24 := checkRange_add rfl rfl c48 c49
  have m0_25 := checkRange_add rfl rfl c50 c51
  have m0_26 := checkRange_add rfl rfl c52 c53
  have m0_27 := checkRange_add rfl rfl c54 c55
  have m0_28 := checkRange_add rfl rfl c56 c57
  have m1_0 := checkRange_add rfl rfl m0_0 m0_1
  have m1_1 := checkRange_add rfl rfl m0_2 m0_3
  have m1_2 := checkRange_add rfl rfl m0_4 m0_5
  have m1_3 := checkRange_add rfl rfl m0_6 m0_7
  have m1_4 := checkRange_add rfl rfl m0_8 m0_9
  have m1_5 := checkRange_add rfl rfl m0_10 m0_11
  have m1_6 := checkRange_add rfl rfl m0_12 m0_13
  have m1_7 := checkRange_add rfl rfl m0_14 m0_15
  have m1_8 := checkRange_add rfl rfl m0_16 m0_17
  have m1_9 := checkRange_add rfl rfl m0_18 m0_19
  have m1_10 := checkRange_add rfl rfl m0_20 m0_21
  have m1_11 := checkRange_add rfl rfl m0_22 m0_23
  have m1_12 := checkRange_add rfl rfl m0_24 m0_25
  have m1_13 := checkRange_add rfl rfl m0_26 m0_27
  have m1_14 := checkRange_add rfl rfl m0_28 c58
  have m2_0 := checkRange_add rfl rfl m1_0 m1_1
  have m2_1 := checkRange_add rfl rfl m1_2 m1_3
  have m2_2 := checkRange_add rfl rfl m1_4 m1_5
  have m2_3 := checkRange_add rfl rfl m1_6 m1_7
  have m2_4 := checkRange_add rfl rfl m1_8 m1_9
  have m2_5 := checkRange_add rfl rfl m1_10 m1_11
  have m2_6 := checkRange_add rfl rfl m1_12 m1_13
  have m3_0 := checkRange_add rfl rfl m2_0 m2_1
  have m3_1 := checkRange_add rfl rfl m2_2 m2_3
  have m3_2 := checkRange_add rfl rfl m2_4 m2_5
  have m3_3 := checkRange_add rfl rfl m2_6 m1_14
  have m4_0 := checkRange_add rfl rfl m3_0 m3_1
  have m4_1 := checkRange_add rfl rfl m3_2 m3_3
  have m5_0 := checkRange_add rfl rfl m4_0 m4_1
  intro idx hidx
  exact checkRange_mem m5_0 (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx [3] 3 rowsCount rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_0 : (rowsTree.get? 0).map Row.blocks = some [15] := by decide

private theorem solve : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
  intro L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_1 hdeg3
  let L3 := L.filter fun b => 3 ≤ b.card
  let W := L3.biUnion id
  obtain ⟨B, hB4⟩ := Finset.card_eq_one.mp hm4_1
  have hBmem : B ∈ L.filter (fun b => b.card = 4) := hB4 ▸ Finset.mem_singleton_self B
  have hBL : B ∈ L := (Finset.mem_filter.mp hBmem).1
  have hBcard : B.card = 4 := (Finset.mem_filter.mp hBmem).2
  have hBL3 : B ∈ L3 := Finset.mem_filter.mpr ⟨hBL, by omega⟩
  have hother3 : ∀ A ∈ L3, A ≠ B → A.card = 3 := by
    intro A hAL3 hne
    have hAL := (Finset.mem_filter.mp hAL3).1
    have hA3 := (Finset.mem_filter.mp hAL3).2
    have hA5 := hle5 A hAL
    have hne5 : A.card ≠ 5 := by
      intro h5
      have hpos : 0 < (L.filter fun x => x.card = 5).card :=
        Finset.card_pos.mpr ⟨A, Finset.mem_filter.mpr ⟨hAL, h5⟩⟩
      omega
    have hne4 : A.card ≠ 4 := by
      intro h4
      have hmem : A ∈ L.filter (fun x => x.card = 4) := Finset.mem_filter.mpr ⟨hAL, h4⟩
      rw [hB4, Finset.mem_singleton] at hmem
      exact hne hmem
    omega
  obtain ⟨a0, a1, a2, a3, h01, h02, h03, h12, h13, h23, hBeq⟩ := card_eq_four hBcard
  have haW : ∀ x ∈ ([a0, a1, a2, a3] : List (Fin 12)), x ∈ W := by
    intro x hx
    refine Finset.mem_biUnion.mpr ⟨B, hBL3, ?_⟩
    rw [hBeq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp
  have hnd : ([a0, a1, a2, a3] : List (Fin 12)).Nodup := by simp [h01, h02, h03, h12, h13, h23]
  obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [a0, a1, a2, a3] hnd haW
  have hBmap : B.map e.toEmbedding = decode12 15 := by
    rw [hBeq]
    exact map_quad_eq_decode12 e a0 a1 a2 a3 0 1 2 3 15
      (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (he_idx 3 (by simp)) (by decide)
  refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
    (by decide : 0 < rowsCount) init_row_0 ?_ ?_ ?_ (Or.inr ?_)
  · intro X hX
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
      Finset.mem_singleton] at hX
    subst hX; rw [← hBmap]
    exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
  · intro X hX U hU
    obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hAB : A ≠ B := by
      intro h; subst h; apply hXnot
      simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
        Finset.mem_singleton]; exact hBmap
    have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
    simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
      Finset.mem_singleton] at hU
    subst hU
    rw [Finset.card_map, hA3, ← hBmap, Finset.card_map, hBcard]; omega
  · intro X hX
    obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
    obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
    obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
    have hAB : A ≠ B := by
      intro h; subst h; apply hXnot
      simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.image_singleton,
        Finset.mem_singleton]; exact hBmap
    have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
    rw [Finset.card_map, hA3]; simp
  · intro v
    have heq : (L.filter fun b => 3 ≤ b.card).filter (fun U => v ∈ U) = L.filter fun b => 3 ≤ b.card ∧ v ∈ b := by
      ext b; simp [and_assoc]
    rw [heq]; exact hdeg3 v

end E19Leaf_H3_H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := E19Leaf_H3_H3.solve
