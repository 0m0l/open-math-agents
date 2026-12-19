import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1

namespace E19Leaf_H2_H2

open Finset E19H21Shared_H2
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



private def rowsCount : Nat := 1165

private def subTree_0 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,193,769],0x406b591543a1020b73889260773a1846518726543a2987654573210,[0x39875643210,0x39857643210,0x37598643210,0x35798643210,0x39875463210,0x39857463210,0x37598463210,0x35798463210,0x37564983210,0x35764983210,0x37546983210,0x35746983210,0x39875643120,0x39857643120,0x37598643120,0x35798643120,0x39875463120,0x39857463120,0x37598463120,0x35798463120,0x37564983120,0x35764983120,0x37546983120,0x35746983120,0x39875641320,0x39857641320,0x37598641320,0x35798641320,0x39875461320,0x39857461320,0x37598461320,0x35798461320,0x37564981320,0x35764981320,0x37546981320,0x35746981320,0x49685743210,0x46985743210,0x49658743210,0x46958743210,0x49685473210,0x46985473210,0x49658473210,0x46958473210]⟩) (.leaf ⟨[15,49,82,148,193,290,392,548,584,784],0xa4953a612751764983452845672576531032040321,[0x4716947853102,0x4719674853012]⟩)) (.leaf ⟨[15,52,88,97,145,162,274,580,800],0x2143aa087094697587815643652173654625031231240,[0x3899867543021,0x3cb9867542310,0x3cd8976542130,0x3d09875643210]⟩)) (.node (.leaf ⟨[15,49,82,162,193,276,352,656],0xb4512987564a3065aa63425172316b4982b718a0789a1b0,[0x2a89785643210,0x2a89786543201,0x2c19876543201,0x2c19875643210,0x2ca9876543201,0x2ca9875643210,0x2c39857643210,0x2cc9786543210]⟩) (.leaf ⟨[15,50,88,161,196,273,292,578,656],0x241508a370a6897598746153372565241654034312210,[0x3ed9748653201,0x3e47986450312,0x3f79658741230,0x4388597642310]⟩))) (.node (.node (.node (.leaf ⟨[15,49,82,100,152,162,193,276],0,[0x1b19865743210,0x1b19867543201,0x1a09857643021,0x1d99876543201,0x1df9876543201,0x1d99875643210,0x1df9875643210,0x1e59857643210,0x1eb9876543201,0x1eb9875643210,0x1ec9857643210]⟩) (.leaf ⟨[15,49,82,164,193,276,352,392,546,584,656],0xba4982568173396285456927541a96031b017aab0,[0x48a7896542310]⟩)) (.leaf ⟨[15,52,82,97,145,290,448,648,784],0x20a59a498610758773426531276565434651310223140,[0x3f57984653120]⟩)) (.node (.leaf ⟨[15,52,81,161,194,274,608,769],0x2a49b198a8773616759283765437654265345401202301,[0x2629684753120,0x34e9657843210,0x3507945683120,0x1d09857642310,0x1ce5897642310,0x2b29687453210,0x2669684752310,0x3519647852310,0x3537945682310,0x2b18957643210]⟩) (.leaf ⟨[15,49,82,100,148,162,193,280,552,769],0xa899813407435623365457250642716012016521043,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,82,97,145,164,280,560],0x24ba015a89093879868513764576235437652461540213210,[0xf79876542310,0x1069786452310,0xe09857643210,0x1128957643210,0x11c9876542310,0x12a9875643120,0x12f8975643120,0x1359867543120,0xd69865741320,0x1218975641320,0x1188957641230,0x1369865743210,0x1378976543210,0x1389876542310,0x1399867543120]⟩) (.leaf ⟨[15,49,82,162,196,280,385,552,577,772],0x3a23497b86a5739763625481657625544100121023,[0x47a4857963120,0x47a8475693120]⟩)) (.leaf ⟨[15,52,88,97,146,290,388,529,704],0x2aa14589473986850137645721567534652033211240,[0x3b89867450213,0x3c06987541320,0x3e59687543201]⟩)) (.node (.leaf ⟨[15,50,84,145,200,289,608,784],0x4b142a89a9897056827354316754732645651403213210,[0x2e99685743201,0x2c99658743201,0x2f48956743201,0x2799867453021,0x2e59658743120,0x3018956743021]⟩) (.leaf ⟨[15,56,81,98,146,324,385,545,644],0x2aa49933964813778351287654752564165102002143,[0x4466457983210,0x3939854762310,0x38b6984571320,0x44a5798461320,0x3f38957643210]⟩))) (.node (.node (.leaf ⟨[15,82,97,145,164,280,290,532],0x301ba389265894394875310746562512765465041201203,[0x1cc7598643210,0x1b97859643102,0x1bb9685743012,0x2538796452310,0x2199865741320,0x2337895642310,0x21e7958642031,0x2549876543210,0x2559876543120,0x2569786543201,0x2579768543102]⟩) (.leaf ⟨[15,52,97,162,208,273,324,530,648],0x4a210a98938847658327654753267511654124303210,[0x3c19687453120,0x42c8697543210]⟩)) (.node (.leaf ⟨[15,52,82,97,162,280,385,529,704],0x2410a9a43969085786837541176325562465031232140,[0x3927598642310,0x3739685743120,0x3998697543120,0x39e6987452310,0x3a49687543210]⟩) (.leaf ⟨[15,56,81,98,146,161,276,448,548,776],0xba9512449683658021757463675136243102532140,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,88,97,145,274,546],0x32b0a3b178a94269842625148735471605865370650141032,[0x778796543210,0x719875642301,0x819875643120,0x8c9785643021,0x977986543021,0x9e9876543120,0xa48976543120,0xaa8796543102,0x7f9867541320,0x8b9786540321,0x9f9876541320,0xa58976541320,0xab8796541302,0xb19876543210,0xb29875642310,0xb38976543210,0xb48796543201,0xb59876543210]⟩) (.leaf ⟨[15,49,82,162,193,276,352,552,656,769],0x16350ba2825a5264975637b1649987337a08b894a10,[0x47b5984763120,0x47b9548671320]⟩)) (.leaf ⟨[15,52,82,97,152,290,388,529,704],0x4a29734a859167570831645625375261645031322140,[0x3d16987541320,0x3da9785640213,0x3dc8697543201]⟩)) (.node (.leaf ⟨[15,52,145,194,289,336,530,608],0x4b1a9a3057998787218763543276455624651423031210,[0x2c29658743021,0x2776958743012,0x2df6598743021,0x2949867543210,0x2ff9658743210,0x3016958743201,0x3097598643210,0x30a9758643210]⟩) (.leaf ⟨[15,52,82,97,145,162,324,392,769],0xa14599837392368407638276156054210645201510423,[0x3909847563021,0x3849876543210,0x38b9867453210,0x3989874653210,0x3ed9854763210]⟩))) (.node (.node (.leaf ⟨[15,49,82,148,162,280,321,608],0x43ba9a9603279178751483562874655613652401221430,[0x1c79857643210,0x1c79586742301,0x1fb9687543120,0x22f9586743210,0x1fb9865741302,0x22f9857642301,0x2319876543210]⟩) (.leaf ⟨[15,52,98,146,193,289,336,529,896],0x20aa99315780564831827645671354762554430121320,[0x40c8974653210,0x37e9867453210,0x3b37986453210,0x4148975643210]⟩)) (.node (.leaf ⟨[15,56,82,100,148,162,193,273,545],0x2a490881377a536343971865245601072645120542103,[0x35a9876543210,0x35a9867543120,0x3639875643120,0x3638975463210,0x3639857643210,0x3638957463120,0x3649876543210,0x3659876543210,0x3658967453210]⟩) (.leaf ⟨[15,56,82,97,162,196,276,385,529,800],0x2aa991574863887013746546356512520431241320,[0x45e9684751230,0x4698975642310,0x4708947652310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,392,769],0x13a23a9868572524870726947165806513760453451030412,[0x1519864753210,0x16a9684753210,0x16b7984653210,0x1747958643210,0x1519867453120,0x16a9687453120,0x16b7986453120,0x1747956843120,0x785987641320,0x1837986451320,0x1837984651230,0x18e9867543210,0x18e9865743120]⟩) (.leaf ⟨[15,50,84,97,152,194,273,292,552,641,832],0x9a12537a94806758462214676133502354411320,[]⟩)) (.leaf ⟨[15,50,81,100,161,194,280,656,800],0xb9a307480236598715437628571661244365102524130,[0x3ec9847653201,0x3c28974652301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,641,770],0x2ba39984674830385713684710265102765564501221043,[0x31f8965743210,0x31f8695473201,0x32c7984653210,0x32d9578463210,0x19f9687543201,0x1b66987543210,0x19f9867453210,0x1b65798462310,0x32e9874653210,0x32e9784563201,0x32f7984653210,0x3309578463210,0x3319876543210]⟩) (.leaf ⟨[15,56,82,97,148,162,273,324,641,770],0x3a19a3442979465784218765872156650132200134,[0x44e8976453120,0x44c9865742310,0x4569685743210,0x4509658742301]⟩))) (.node (.node (.leaf ⟨[15,49,100,146,193,280,290,592],0x3a139a9505479286877143652876456523461504221130,[0x2669687542310,0x2869758643201,0x2879867543210,0x2889687543201,0x1dc9867452310,0x21f9786451302,0x2829857642310,0x2899867453210,0x28a9876542310]⟩) (.leaf ⟨[15,81,98,146,164,280,289,448,560],0x47a36b015983b9a36783542b194882651524078169ab0,[0x4139847563210,0x4139487652301,0x4319874563201,0x4359487563210,0x4319784652310,0x4359847652301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,324,392,536],0x213ba9894508398733757461465265040162201512403,[0x38b9867543210,0x3849876543201,0x3938957643021,0x3bd9876543210,0x3be9865743210]⟩) (.leaf ⟨[15,49,84,146,193,280,290,548,584,896],0xba1928a36947087532654651714565230132443210,[0x4609867540321]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,321,641],0xb12a93438954280627279563180765408765341765454011032,[0x559786543210,0x568957643210,0x579685743210,0x585978643210,0x569875463210,0x589587463210,0x576958473210,0x599854763210,0x5a6984753210,0x5a9648573210,0x5b9876543210,0x568957642310,0x579685742310,0x585978642310,0x569875462310,0x589587462310,0x576958472310,0x599854762310,0x5a6984752310,0x5a9648572310,0x5b9876542310,0x5c9857643210,0x5d9875643210,0x5c8975463210,0x5d8957463210]⟩) (.leaf ⟨[15,52,82,145,200,290,321,545,644,784],0x1aa392789678054721763556416425350342141320,[]⟩)) (.leaf ⟨[15,52,81,98,152,161,274,448,800],0x32ab9a784879485410376572651361050652103322104,[0x37e9857642301,0x3c89875643210,0x3d09857643210,0x3d39875642310]⟩)) (.node (.leaf ⟨[15,84,97,145,162,274,560,832],0x124aa49089798656218765343765247354654130213210,[0x2d19786543021,0x2729758643102,0x2d78957643120,0x2e29786453210,0x2939865743210,0x2e59857643210,0x2e88957643210]⟩) (.leaf ⟨[15,52,98,145,200,289,336,530,896],0x12a49a79541865823765487625436546543301002231,[0x4147985643210,0x42b7985643102,0x3e77986452301]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,152,161,274,704],0x19230a4a9584a9380672347658716527563645102211340,[0x1d09867543210,0x1dc9875643210,0x1fc9857643120,0x2069876543210,0x2089876542310,0x2098976451320,0x1fb9875642310,0x20f9867542310,0x2119876543210]⟩) (.leaf ⟨[15,52,81,168,194,274,289,608,656],0x5410a2907a95788764813532765423651654303412210,[0x3ec9784563021,0x3f99758643021,0x3fc9687543120,0x3f99784562310,0x4039687542310]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,577,896],0x12aa8439078698705768253643761547615245403211230,[0x1ab8974653210,0x1ab8794562310,0x1ab9876453120,0x1ab7895462130,0x1ab9786541320,0x1ab7985641230]⟩) (.leaf ⟨[15,52,82,97,162,196,280,385,529,770],0x34aa992781640457584750136602327161302532014,[0x4526798542301,0x4687984653210,0x46c6857942310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,104,146,276,592,896],0x4a24a8598793806856157341274657635143726541032210,[0x1389865743210,0x1389685743120,0xee9687543201,0x1336987543201,0x13d9685743102,0xee9867543021,0x1336897543021,0x13d9865743012]⟩) (.leaf ⟨[15,56,82,100,148,161,273,328,386,546,577],0xa32479b68a449658472536725361501013213204,[0x4849685743120,0x4848967452310]⟩)) (.leaf ⟨[15,49,82,162,193,276,352,536,896],0x30a59a092678487524671541765316536524130232410,[0x3e87986543102,0x3e87985643120]⟩)) (.node (.leaf ⟨[15,49,82,100,152,162,193,769],0xa1339029826854826975285743050473674616104511032,[0x1b19865743210,0x1b18965743210,0x1b19847563210,0x1b18947563210,0x1b19856472310,0x1b18956472310,0x1b19874652310,0x1b18974652310]⟩) (.leaf ⟨[15,52,81,146,224,289,322,641,772],0x13ba2948754877165928763543654654254200313201,[0x3ee7698453210,0x39e9587643210,0x3b25679843120,0x3f36789453120,0x4236584973210,0x3b19547863210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,146,161,448,784],0xb43a9829752648227105834765873163605016410541302,[0x25e8974653201,0x25e8947653210,0x1f09867453210,0x1f18967453210,0x2608974653201,0x2608947653210]⟩) (.leaf ⟨[15,81,98,146,164,276,289,448,560],0xb265a8691473b4aa153b6282768784253840019a19b0,[0x40b9847653210,0x40b9487563201,0x40b9784653021,0x42e9874653210,0x42e9748653102,0x42e9478563120]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,274,704,769],0x2310a895a849087765147625476315654253201341320,[0x37a9785643120,0x3a69758643210,0x3799678542310,0x39e8967451320,0x3a89758642310]⟩) (.leaf ⟨[15,56,84,97,145,194,274,416,548,832],0x2baa309748908757124653562641516350412342130,[0x4748967541230]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,784],0x12496a9251380a6877893451726257346875634610534210,[0xcc9865743210,0xcd9876543201,0xcd8976543201,0xcd9867543210,0xcd8967543210,0x829867453210,0x828967453210,0xce9876543210,0xcf9876543201,0xcf8976543201,0xcf9867543210,0xcf8967543210,0xd09876543210,0xd08976543210]⟩) (.leaf ⟨[15,81,100,146,161,304,322,392,532,552],0x315a8a961574924883652745762564534020103321,[0x47a8579461320,0x4808965743210]⟩)) (.leaf ⟨[15,56,82,97,148,273,386,548,704],0x14a02859387a064975247165835476256531013422130,[0x36f9685743021,0x3ba9685740321,0x3e09587642310]⟩)) (.node (.leaf ⟨[15,52,98,152,193,289,336,530],0x40a1823987a745076958316547264536154265430312210,[0x2b49867543201,0x2bd7984653012,0x2fb9768543021,0x28f8967543102,0x2f28697543102,0x2257986451302,0x2d87984651302,0x3029786542301,0x3039876453201,0x3179876543210]⟩) (.leaf ⟨[15,49,84,168,194,274,321,546,641],0x6aa93984174846542862170657605213553122103304,[0x3909587463201,0x3909546873210,0x4467485963210,0x3905978642301,0x3905964782310,0x4464758692310]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,152,273,642,800],0x32a15a8498609478577345162863456725165301422310,[0x2029865743021,0x1e89685743120,0x2217985643021,0x22f9658743021,0x2069685741320,0x2417985640321,0x2479865742310]⟩) (.leaf ⟨[15,52,81,146,224,289,322,641,784],0x860b4052912274a27b5684134371b859ab36897a61b90,[0x4089876543210,0x4229865743210,0x40b9647853210,0x4267968543210,0x4279765843210,0x4139547862310]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,276,548,769],0x12aa48937985306353744576125046026176012254103,[0x35a9876543021,0x37f9876542310,0x3829786541320,0x36d7986451320,0x36d9768541320,0x3827968451320,0x38d9867543210,0x38d8976453210]⟩) (.leaf ⟨[15,49,88,98,148,193,274,416,548,769],0x23ba497a8638772591876536456543540121100432,[0x45b8957643201,0x4599785643120,0x4718957642130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,145,224,289,336,560,577],0xba6707463298198421857633521864713452876563542010,[0x19d9546873210,0x19d5948673210,0x19d5498763210,0x19d9546873120,0x19d5948673120,0x19d5498763120,0x19d9546871320,0x19d5948671320,0x19d5498761320,0x19e8759643210]⟩) (.leaf ⟨[15,82,100,152,162,193,276,289,529,552,832],0x2aa3597694811856245475276353510420043321,[0x4858947563120]⟩)) (.leaf ⟨[15,49,84,162,193,274,292,584,656],0x3a29064a1047597685285634613517457652014332210,[0x3ef9587643120,0x3f79748653201]⟩)) (.node (.leaf ⟨[15,50,81,100,152,289,641,770],0x24b3a918a98037365873404765110276556426510224103,[0x32e9875643210,0x1ad9687543120,0x1c46978543120,0x3449758643210,0x1c45897462310,0x3479784562310,0x3277984561320,0x3489876543210]⟩) (.leaf ⟨[15,56,84,98,146,161,273,292,577,648],0x3aa289144976845784265317656521530130230214,[0x4559687543210,0x44c9786451230,0x4619876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,416,704,784],0xb4aa8379538436312908765207465715624061520142103,[0x2819784653210,0x2817986453120,0x2968976453210,0x2969874653120]⟩) (.leaf ⟨[15,49,82,162,196,292,321,400,536],0x12ab9ba3894918667732654587425643654010320321,[0x40d9846753210,0x40d9487653201,0x3c39875463210,0x42e9876543210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,280,448,800],0x4253aa939748653960815418752671060264102542103,[0x3bf9875643201,0x3bf9857643210,0x3c29875642301,0x3c29857642310]⟩) (.leaf ⟨[15,49,82,100,148,290,385,577,672,784],0x4aa994186527813298746565247653533102003241,[0x4649854673120,0x4649584763210]⟩)))))))

private def subTree_1 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,280],0,[0x59865743210,0x59685742310,0x69875643210,0x59658742130,0x69857643120,0x69587641320,0x59867543201,0x59687542301,0x69876543201,0x59657842103,0x69856743102,0x69586741302,0x59876543021,0x59678542031,0x69867543021,0x59675842013,0x69865743012,0x69568741032,0x59786540321,0x59768540231,0x69687540321,0x59765840213,0x69685740312,0x69658740132,0x79876543210,0x79786542310,0x89876543210,0x79768542130,0x89867543120,0x89687541320,0x79765842103,0x89865743102,0x89685741302,0x89658741032]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292,560,832],0x12aa908759350873217654635756164520413432210,[0x4669847653201]⟩)) (.leaf ⟨[15,56,84,97,145,194,274,416,548],0x213a4489a98796850547623721563541765302132410,[0x3a19876543210,0x3c39784651320,0x3b88974651230,0x3ce8957641230,0x3cf9876543210,0x3d09876543210]⟩)) (.node (.leaf ⟨[15,81,98,146,161,304,448,532],0x340a791a209795876823164752847366452516315043120,[0x2a99867543210,0x2a99876543201,0x2c48976543210,0x2c88965743201,0x2c88956743210,0x2cd9876543210]⟩) (.leaf ⟨[15,50,81,104,148,289,448,642,784],0x4ba29a83759607421376518546237656514021334210,[0x3e86987453021,0x43a7985643021]⟩))) (.node (.node (.node (.leaf ⟨[15,56,82,97,145,162,276,580],0x123ba990864952347262575431658360614876001541302,[0x1b29875643210,0x1b39876543201,0x1d69865741320,0x1da9785640321,0x1db9867542301,0x1e08967542310,0x1e69876543210,0x1ed9876543210,0x1ee9875643210,0x1ef9876543210]⟩) (.leaf ⟨[15,49,82,164,200,276,352,386,552,577,656],0x1b2a37297b679856148a154538348a09a60b84a10,[]⟩)) (.leaf ⟨[15,52,81,98,146,289,448,672,784],0x3ba458998454762108736517362560510265210332104,[0x3f67984653210,0x3fe9876543210]⟩)) (.node (.leaf ⟨[15,52,82,162,193,273,545,776],0x3bba924819834367856321765467125476545402101203,[0x3389785643120,0x34d7984653120,0x34d9748563120,0x3387958463120,0x1a49857642310,0x1a48975462310,0x29e7968543210,0x29e9786453210]⟩) (.leaf ⟨[15,49,82,100,148,162,280,321,641,770],0x1ba5998443708246645702561073126350123325104,[0x4679876543201,0x44c9864753210,0x4689785643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,82,97,148,168,273,560],0x234401ab890a9835879573265461754387625416540312210,[0xf58957642130,0xfb9687543210,0xe49758643201,0x11a8957643201,0x1149876543210,0x1069678542130,0xd99785643120,0x1228975643021,0x11d9876543120,0x1269785641320,0x1308975640321,0x13a9876541320,0x13b9865743210,0x13c8976543210,0x13d9876543210,0x13e9867542130]⟩) (.leaf ⟨[15,49,82,162,193,276,328,548,648,769],0x9aa962448384561547312627057601532510313204,[]⟩)) (.leaf ⟨[15,52,88,98,161,273,388,530,704],0x2410a8b9a473076985836425172565147653033212140,[0x3b99687450231,0x3c07986451302,0x3e17598641302,0x3e89687543210]⟩)) (.node (.leaf ⟨[15,50,81,148,224,289,584,784],0x805b1204996063b5a4b5621a2347517a3b2341778a18b90,[0x2ba8956743120,0x2ca9785643201,0x2ed9867543210,0x3088956743201,0x30f7986543120,0x2e79685743120,0x31a9867541320]⟩) (.leaf ⟨[15,52,82,145,162,289,328,577,896],0x2ab9a498671508376324765176325561445031231240,[0x3959854763210,0x3997985642310,0x3a38976452310]⟩))) (.node (.node (.leaf ⟨[15,49,84,162,193,274,352,536],0x30ab91a0949788427651273562873656534416540221130,[0x1cd8596743210,0x1d17985643201,0x2377986543012,0x2519758643210,0x2558956743210,0x2458596743012,0x2549758642301,0x2589876543210]⟩) (.leaf ⟨[15,50,81,161,194,276,352,548,656],0x3745b8b678a625a947a921b59237615a182301069ab80,[0x4117698543120,0x4189786543201,0x42a8976543210,0x42a9867453210,0x42c9876543120]⟩)) (.node (.leaf ⟨[15,49,84,98,146,164,280,321,641],0xb51893427a89337807360476511624604525012512043,[0x35c9785643201,0x3819876543120,0x3a59876543120,0x3639864753210,0x3939875643210,0x3a69876543210]⟩) (.leaf ⟨[15,50,88,97,145,194,276,416,548,776],0x4aa532891768469073655814273416521203543210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,88,97,145,274,642],0x1b332aa940a79294286256801753784615673546500131402,[0x789587643210,0x819865743021,0x8d9785643021,0x988975643120,0x949658743021,0xac9768543120,0x819867540321,0x8d9786540321,0x988976541320,0x949657840321,0xac9765841320,0xb69867543210,0xb79876543210,0xb69865742310,0xb79875642310]⟩) (.leaf ⟨[15,49,82,148,200,290,385,548,577,784],0xb73aa9528742769681965473546534542100131032,[0x45b6947853210,0x45b9674853120]⟩)) (.leaf ⟨[15,52,81,98,161,280,388,530,704],0xb1a034287989067875347651625351644625031232140,[0x3ac7698543210,0x3d17986452301,0x3dd9687543210]⟩)) (.node (.leaf ⟨[15,52,97,145,200,290,336,530],0xb018452a979384076587236543762451654654120313210,[0x29e8697543210,0x2d27985643021,0x2d39768543021,0x2828967543120,0x2c08697543201,0x2427986452310,0x30b9786542310,0x30c8967543210,0x30d9876543210]⟩) (.leaf ⟨[15,52,82,97,145,162,324,648,769],0x24a89a839532631437501458765064017676201510423,[0x36e9785643120,0x3889786453120]⟩))) (.node (.node (.leaf ⟨[15,49,84,146,193,280,290,608],0xa33a451909468277851763542987656523461501224130,[0x1c89587642310,0x1dd9867543021,0x1fd9657843021,0x2179856743210,0x2309587643201,0x1dc9867541320,0x22c9856742310,0x2329768542310]⟩) (.leaf ⟨[15,49,98,164,208,274,321,532,641],0x2aa90946786837517318472654615654352133202140,[0x38f9687453210,0x38f6978453120,0x4166984753120,0x4169648753210,0x4177698543210,0x4187698543210]⟩)) (.node (.leaf ⟨[15,56,82,100,145,162,276,321,545],0x2031a9a98448759468747625135160605235103322104,[0x35f9786543210,0x35b9867543120,0x3639874651320,0x3668794653210,0x3679876543210,0x3689876453210,0x3699786543120,0x36a9876453210,0x36b9876543210]⟩) (.leaf ⟨[15,56,84,97,145,194,274,416,548,769],0x21a39a859768418572645367523645450312032401,[0x4619685741320,0x46e7985641230,0x4718967541230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,416,769],0x3a052479013869458a2729841765187653764325651032410,[0x1529865743210,0x16c9784653210,0x16d7985643210,0x1758967543210,0xd17986453120,0x1768967543120,0x799687542310,0x7a7986543210,0xf67986452310,0x18b9874653120,0x18c9784653120,0x18d7985643120,0x18e8967543210,0x18f9876543210]⟩) (.leaf ⟨[15,56,84,98,146,161,273,292,448,577,648],0x412a8a3899871657254376565235403140240231,[0x4869687543210]⟩)) (.leaf ⟨[15,50,81,100,161,194,276,656,769],0xa49039481826805756218537643761723465102524310,[0x36f9786453120,0x3858976453210,0x3899784653120,0x38c8974653210,0x3ed9857643210]⟩)) (.node (.leaf ⟨[15,52,81,146,289,322,546,641],0x3a194a8692838347675321987654762514455401022103,[0x32c9865743210,0x3327985643210,0x3328579463210,0x32c6598473210,0x19f9587642301,0x19f5978642310,0x19f8795462301,0x19f7859462310,0x32f9865742310,0x3337985643210,0x3338579463210,0x32f6598472310,0x2977698543210,0x2979876453210]⟩) (.leaf ⟨[15,52,88,98,146,193,289,388,529,770],0xba49385a2369347873218765762565540112021403,[0x4588964753210,0x44d9857462310,0x4516987542310,0x4536957842310,0x45b9867543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,296,642,784],0x4139a488a9609287582376541764357651653202114230,[0x2659785643201,0x1e19867453120,0x21a6987453021,0x2839758643021,0x28b8965742310,0x28c7985642310,0x28d9876543210]⟩) (.leaf ⟨[15,81,98,148,161,274,296,560,704],0x123408ba7096985732765486153475616452401332210,[0x4149687452310,0x3f89786543201,0x4369687543201]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,580,800],0xa38294018035764965754362514612768763021521430,[0x3a69867543012,0x3bc8974653210,0x3bd8976543201,0x3bf9875643210]⟩) (.leaf ⟨[15,52,88,145,162,274,321,552,580,896],0xba2319586947087571543265651346250431423210,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,769],0xb42a10952163988497157167385406220637538746565032401,[0x529865743210,0x569784653210,0x567984653210,0x579876543210,0x578976543210,0x529867543120,0x569786453120,0x567986453120,0x579875643120,0x578975643120,0x199786543210,0x197986543210,0x5e9876453210,0x5f9786453210,0x5f7986453210,0x5e9874653120,0x5f9784653120,0x5f7984653120,0x609876543210,0x608976543210,0x619876543210,0x618976543210,0x619875643120,0x618975643120]⟩) (.leaf ⟨[15,52,82,162,193,273,352,545,656,772],0x71ba176392822b96b5843a659a4352a480971ba840,[0x47b7895643210,0x47b8759463210]⟩)) (.leaf ⟨[15,52,81,98,152,161,274,704,800],0x3a25a4979848475410763567321501652650103322104,[0x3bb9786543102,0x3cc9768543120,0x3cc9875642301]⟩)) (.node (.leaf ⟨[15,49,82,100,162,321,400,536],0x3029a4189a9878076562473654763527531615410221430,[0x2ae8976543210,0x2ae8795643201,0x2ef8976543201,0x2ef8795643210,0x20c9786452310,0x20c9874652301,0x27d9786453210,0x27d9874653201]⟩) (.leaf ⟨[15,52,97,145,162,280,322,592,896],0x4a59a395781607814762537165462352654201341320,[0x3ec9864753120,0x3e79876451320,0x3f89864751320]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,152,162,273,832],0x3219aa09454779860568273656851321745463502211340,[0x1ab9867543210,0x1eb9875643012,0x1fd9867543201,0x2029867543201,0x2089786452310,0x20a9876542301]⟩) (.leaf ⟨[15,52,104,146,161,273,322,592,896],0x2a15a9540784760968432537514673651625032431120,[0x3a49876453201,0x3f89865743012]⟩)) (.node (.leaf ⟨[15,50,84,168,193,273,545,832],0x129aa39649857678506183542671543765425403212310,[0x3519748652310,0x3417958462310,0x1c09687453120,0x32a9758643120,0x3497948562130,0x1bf6987541320,0x2b88967543210]⟩) (.leaf ⟨[15,56,82,97,162,196,276,385,529,770],0x42a39a889541476584716523371526650312032104,[0x44e7896543102,0x4509574863210,0x4676895742310,0x46d9648753210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,352,672,784],0x3bbaa3459809865215873641743658275647621540122130,[0xf09865743210,0x1476985743210,0x1479658743120,0x1489658743102,0x1486985743012,0x14a9865743102,0x14d6985742301,0x14d9658742031]⟩) (.leaf ⟨[15,56,81,100,148,162,274,385,545,578,776],0x2a34b95a87447696485237165635210302132104,[0x4839875642310]⟩)) (.leaf ⟨[15,81,98,146,164,276,289,448,536],0x3209a1589a98847076716325426516546534402312310,[0x3ae9748653120,0x3ae9487653201,0x3ae9874653012]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,328,769],0x2a35a398496421027856278506301736547166401513042,[0x1ac9864753210,0x1c38974653120,0x3209867453210,0x3218967453210,0x1b28975642310,0x1b38976452310,0x3228967542310,0x2a39874653210]⟩) (.leaf ⟨[15,84,98,146,161,273,296,577,896],0x4a29a316749187865327654873654652454100320321,[0x39d7895463120,0x3b27985642310,0x3739854762310,0x4149876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,146,289,641,784],0x2a79a43518608357689241876537645216354501224310,[0x25b8965743210,0x2619786543120,0x2627985643120,0x2639758643120,0x1a99867453210,0x1be6987453210,0x2649875643210,0x2659786543210,0x2667985643210,0x2679758643210,0x2689876543210]⟩) (.leaf ⟨[15,81,98,148,161,274,292,560,704],0x12a907a95036546832148765473585617652401332210,[0x40c9687543210,0x4019786453201,0x4019768543021,0x42f9678543102]⟩)) (.node (.leaf ⟨[15,52,82,152,161,290,321,529,608],0x2aa94318058794675127635835264761545031324210,[0x3627968543201,0x37c9875643120,0x39f9768543210,0x38e7968543120,0x3ae8697453210,0x3b18697452310,0x3b39876543210]⟩) (.leaf ⟨[15,56,81,98,148,161,274,448,548,776],0x312ab48a9798517682534365654276540213300241,[0x45f7968453102]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,161,274,656],0x31a203b4909287a5867891472635467531876562540114320,[0xd19786543210,0xd29875643120,0xcd9785643102,0xd37985643120,0xd49867543120,0xd59786543201,0x8e9786453201,0x998976453210,0xd69876543210,0xd79786543201,0xd88976543210,0xd99867543210,0xda9786543201,0xdb9786543210,0xdc9876543210,0xdd9876543201]⟩) (.leaf ⟨[15,49,82,164,193,290,328,400,532,608],0x58776423b0ba032b4a1576a84185649311903987ab0,[0x47c9584763210,0x4798957463201,0x4808976543210]⟩)) (.leaf ⟨[15,49,82,148,162,280,321,608,896],0x24aa08953798607574651231746516256534102332410,[0x3cc9687543021,0x3cc9865740312]⟩)) (.node (.leaf ⟨[15,52,81,152,194,289,546,784],0x4a14a29889379806572176547362543654651402313210,[0x2b57968543210,0x2c79785643120,0x2f17985643021,0x2e69768543021,0x2fc7968543012,0x2239876450321,0x2e49785641320,0x3007985640321]⟩) (.leaf ⟨[15,52,81,98,146,289,448,641,770],0xba976439418758206213487657362155645120332140,[0x3ee5984763210,0x3629587642301,0x3926987543210,0x3629857462310,0x3925798462310,0x4075984762310]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,274,416,546],0x2305b4a190a836946951872354716528645736820121430,[0x1d18697543210,0x1aa9876543201,0x1ee9876543120,0x20c9786543021,0x2227986543210,0x2378967543210,0x23f8697543201,0x23a8967542310,0x2428697542301,0x2499876543210,0x24a9786543210]⟩) (.leaf ⟨[15,84,97,145,162,304,448,530,769],0xa12a6971869435732985764864325736545024103201,[0x40c6978543210,0x3f06957843210,0x4146978452310,0x4246985743210,0x3f46958742310]⟩)) (.node (.leaf ⟨[15,50,88,97,145,164,194,276,769],0xa29a8136784339855361574064750641226015241203,[0x35a9865743021,0x36c9867542130,0x3839867543210,0x3869857643210,0x38a9857643210]⟩) (.leaf ⟨[15,56,82,162,193,289,324,400,529,548],0x12a399a54987168728764536256534544010230231,[0x4577698453201,0x4707985461320,0x4657958461320,0x46b7698451230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,88,98,146,161,273,577],0x342019ba588973948378326740557162410656502142103,[0x19f9876543210,0x1a09865743210,0x1a19785643120,0x1a29867543210,0x1a38976543210,0x1a49876543210,0x1a59876452310,0x1a18976452310,0x1a69867542310,0x1a78976542310,0x1a89875642310,0x1a99876543210,0x1aa9875642310,0x1ab9876543210]⟩) (.leaf ⟨[15,50,81,148,161,200,292,322,536,608,769],0x452a3976b8a79256345816576355402113014302,[0x4867956842310]⟩)) (.leaf ⟨[15,49,82,164,193,276,290,608,656],0x14a097a06984258732184765546376256351303221140,[0x3f09678453210,0x3f89785463201,0x3f89758643021,0x3fa9678453102]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,322,769],0x3209aa59419838653473674651008726561455210204213,[0x19f8976543201,0x1b19854763120,0x1c68974653120,0x3379857463120,0x33c8967453120,0x1c29785461320,0x1cb8976451320,0x3459854672310,0x3478967542310,0x2ab9874652310]⟩) (.leaf ⟨[15,50,88,97,148,194,273,292,552,641],0x3a218a344967946584126587517625651030022314,[0x4569687543210,0x4508974653021,0x4549758641230,0x4629876542310]⟩))) (.node (.node (.leaf ⟨[15,52,98,146,193,289,336,529],0x10329aba98a859074768217635437652465415420313210,[0x2978697543210,0x2988974653210,0x2999857643210,0x2638967543210,0x29a9786543210,0x1aa9867453210,0x1d17986453210,0x29b8975643210,0x29c9867543210,0x29d8967543210,0x29e9786543210,0x29f8967543210,0x2a09876543210]⟩) (.leaf ⟨[15,50,81,161,196,280,292,578,656],0x2bba6a37194917658723654875436546542103020321,[0x4238697543210,0x3f19748653201,0x3c59875461320,0x3e27986452310]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,280,704,800],0xa52499833678375307415661852410762460102542103,[0x3bb9875643201,0x3bb9857643210]⟩) (.leaf ⟨[15,82,97,145,168,196,276,290,560,769],0xa294817513874a7928365437655642650132403201,[0x4579847563201,0x45e9584763210,0x4719874653210]⟩)))))))

private def subTree_2 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,784],0x43bb9124a08a1990278356a192756427846575136483765403210,[0x99865743210,0xa9685743210,0xa6985743210,0xa9658743120,0xa6958743120,0x99867543201,0xa9687543201,0xa6987543201,0xa9657843102,0xa6957843102,0x99876543021,0xa9678543021,0xa6978543021,0xa9675843012,0xa6975843012,0xb9876542310,0xb9867542130,0xc9687541320,0xc6987541320,0xb9865742103,0xc9685741302,0xc6985741302,0xc9658741032,0xc6958741032,0xd9876543210,0xe9786543210,0xe7986543210,0xe9768543120,0xe7968543120,0xe9765843102,0xe7965843102]⟩) (.leaf ⟨[15,50,81,104,161,276,386,580,656,800],0xa35a19980587743176254265265365412014334210,[]⟩)) (.leaf ⟨[15,52,88,97,145,162,274,580,896],0x3a21a4890465987056843651275361457652013213240,[0x3c49786451320,0x3b98976451230]⟩)) (.node (.leaf ⟨[15,82,97,145,162,276,560,832],0x349a7190a9558787231487656573421265465320142130,[0x25e9865743210,0x2c28957643201,0x2c59786452310,0x2609865742310,0x2c99857643201,0x2cb8957642301]⟩) (.leaf ⟨[15,56,97,162,208,276,322,529,644],0x1bb38a279a4815659286453375465247654030213201,[0x4169758643210,0x4297984651320,0x4309648750213,0x3fb5689740231,0x43c7986453210]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,280,800],0x21693a92a7850945878347264537167653126401541320,[0x1d79876543210,0x1dc9786543012,0x1e19876543201,0x1dc9768543021,0x1e19867543210,0x1ec9876542310,0x1ed9876542301,0x1ed9867542310,0x1f09876543210,0x1f19876543210]⟩) (.leaf ⟨[15,49,84,104,152,164,194,274,321,546,641,772],0x4aa95162569458356821377612031420243105,[]⟩)) (.leaf ⟨[15,50,81,161,200,276,322,548,656],0x2410a8596387a05694836245174565327651024313210,[0x3f28597643210,0x3da9687452310,0x3ff9786543201]⟩)) (.node (.leaf ⟨[15,52,82,162,193,273,545,832],0x3912ba4998478686502187635473651465245401323120,[0x34e9847653210,0x33a7958463120,0x1ab9857642310,0x1d26987543210,0x1a98975462310,0x1d39687453210,0x3519857643210,0x3468957463210,0x2a08967543210]⟩) (.leaf ⟨[15,50,81,100,152,194,276,289,552,641],0x42a097a819764854364736010366152520135322104,[0x4679786543210,0x44c9785640231,0x4699876453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,200,289,784],0x3441a9582a97938065882765417635476253465140212310,[0xf68956743120,0xfd9685743201,0x1138965743201,0x10a9658743201,0x11b8956743201,0xd79876543021,0x1239876543120,0x1089685743021,0x1198965743021,0x1319876541320,0x13f9876543210,0x1409867543210]⟩) (.leaf ⟨[15,49,82,162,193,276,392,548,584,769],0x4aa998514683472764326571355612653021020314,[0x47d6958743210,0x47d9685473210]⟩)) (.leaf ⟨[15,56,81,148,162,289,324,530,608],0xa32a8195098784576327465462571536514041323210,[0x3777968543210,0x3ce9876540231,0x3da9768541230,0x3c17968541302,0x3e27698541320,0x3e99876543210]⟩)) (.node (.leaf ⟨[15,50,145,200,289,336,532,608],0x4b1a8a3058998757327654217654765243651423031210,[0x2cb9658742301,0x28d6958743201,0x2ee7598643201,0x27c8967543120,0x2e89658743120,0x31b7598641320,0x31c9768543210]⟩) (.leaf ⟨[15,52,81,98,146,289,448,641,776],0x4a59a428691757306327465872315165465130223140,[0x3ef7984563120,0x37d9857462310]⟩))) (.node (.node (.leaf ⟨[15,49,84,162,193,280,352,530],0x1029a3a0975986478567314653864522753465140221130,[0x1ce8596742310,0x21a7986543012,0x2549856743120,0x2528956743210,0x2468795643021,0x21f7986541302,0x2427985641320,0x2568957642310,0x2599876543210]⟩) (.leaf ⟨[15,50,97,145,194,292,336,532,896],0x204ba9389750677831876245475165231654130242310,[0x3c29867453210,0x3e87986453120,0x42b8975643210]⟩)) (.node (.leaf ⟨[15,49,88,98,146,164,276,321,641],0x32ba9894987371636351487654715564225010210243,[0x3609785643201,0x35f9875643021,0x3869786541320,0x3a79867543210,0x3679658742130,0x3969875643210,0x3a89876543210]⟩) (.leaf ⟨[15,50,88,97,145,194,276,416,548,832],0x4aa932698548702185767514632416531302542310,[0x4728957642310]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,280,416],0,[0x799687542310,0x839865743210,0x8f9785643201,0x9a9876543210,0xa69867543210,0xad9687542310,0x999876543120,0xa89867543120,0xaf9687543120,0xb19876541320,0x8f9865741230,0xb29876541320,0xb69867541320,0xb89876543210,0xb99786543210]⟩) (.leaf ⟨[15,49,82,148,224,290,385,548,577,784],0x26075349a96561a4ba37826839bb84297817a1057b0,[0x4777968543210,0x4779786543120,0x47c8594763210,0x47c5849763120]⟩)) (.leaf ⟨[15,52,88,97,162,196,273,530,800],0xb4251a098897473085643715156237652654013321240,[0x39f8976543210,0x36a9785643201,0x3d79876542130,0x3da8976542103]⟩)) (.node (.leaf ⟨[15,52,98,145,200,289,336,530],0x20aa4139875864076957326548742531654615430312210,[0x29b7985643210,0x29c9768543201,0x2bd7985643102,0x2be9768543120,0x2838967543102,0x2d58697543201,0x23a7986452301,0x30e9687542310,0x30f8967543210,0x3109876543210]⟩) (.leaf ⟨[15,56,81,98,146,161,324,644,769],0x2344aa959783087313678016245642715065201142053,[0x37f9854762310,0x3988974562310,0x3989847652310]⟩))) (.node (.node (.leaf ⟨[15,52,88,145,162,274,321,608],0xb332991405a7a978751485632876546513462501423210,[0x1fc9865743021,0x1de9658743012,0x2189857643201,0x22d9586743210,0x1fc9687540312,0x1de9567840321,0x22d9857642301,0x2189586742310,0x2319658743210]⟩) (.leaf ⟨[15,84,104,145,162,274,289,560,577],0x4aa15927084765938732645176354261565302431120,[0x3ed9678543210,0x4168976453120,0x40f8796543120,0x3ed9768452310,0x40f8976451320,0x4168796541320,0x4199874653210,0x41a9876543210]⟩)) (.node (.leaf ⟨[15,52,82,97,152,162,273,324,641],0x321ba4956809379835836470251264075146052211403,[0x35c9876543210,0x36c9786452310,0x3688967542310,0x36d9875643210,0x36e9876543210,0x36f9876543210]⟩) (.leaf ⟨[15,56,84,162,193,289,322,400,529,548],0x120a39ba80979858774651336256215454304123120,[0x46f7984562130,0x4637958461230,0x46a7698451230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,104,145,289,577],0xba89244013738969383567165074072564217654540122103,[0x718974653210,0x718794562310,0x1569876543210,0x17a8975643210,0x17a8795462310,0x719876453120,0x717895462130,0x17a9876543120,0x1568975643120,0x17a7894562130,0x719786541320,0x717985641230,0x17a9786451320,0x17a7984651230,0x1568795461320,0xf48796543210,0xf48976452310,0xf49874652130,0x1909876543210]⟩) (.leaf ⟨[15,50,84,97,152,194,273,296,548,641,832],0x4a29a47935161853765823576256513040022431,[0x4859758642130]⟩)) (.leaf ⟨[15,49,82,100,162,276,385,577,656],0x4a193a49875217687329876545623735465102004231,[0x3ee9587643210,0x3a89687453120,0x3ad7986453210,0x3749854763210,0x3739684753120,0x3ef9785643120,0x3f09786543210]⟩)) (.node (.leaf ⟨[15,112,145,162,274,321,545,578],0xba19093586748657262186734538276514455413232100,[0x2975987643210,0x2978596473210,0x2979854763210,0x3319548763210,0x3314957683210,0x3315496873210,0x2975987642310,0x2978596472310,0x2979854762310,0x3319548762310,0x3314957682310,0x3315496872310,0x3349657843210]⟩) (.leaf ⟨[15,52,88,98,146,193,273,416,545,770],0x219aa9483767418532876547632556650312032401,[0x4599685743210,0x45a7985643210,0x45b8967543210,0x4578967542310]⟩))) (.node (.node (.leaf ⟨[15,49,84,104,146,193,290,784],0x3a235198a9569470861764354827657543621501422130,[0x1a98974653201,0x1eb9867453021,0x2228976453012,0x26e9856743120,0x2738965743120,0x2869867542310,0x28b9875642310,0x28e9876452310]⟩) (.leaf ⟨[15,81,100,152,162,274,289,560,704],0x231a089a6095485617246583715475636452403213210,[0x3f99768453102,0x4329687453210,0x3f99786541320,0x4329678542301]⟩)) (.node (.leaf ⟨[15,50,84,97,145,194,280,416,548],0x342a54199387a9860657324183672165764201521430,[0x3859876543210,0x38c9876543201,0x3b58974653210,0x3be8967543201,0x3bf9876543210]⟩) (.leaf ⟨[15,50,97,148,194,273,328,416,536,548],0x213a8497b86a417593658254653476520412003321,[0x4657968543120,0x4717598642301]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,145,289,577],0x41b0926a94a2388362727589187065430765476351458013102,[0x568965743210,0x599785643210,0x539768543210,0x587965843210,0x5a8796543210,0x569867543120,0x597986543120,0x589768543120,0x537965843120,0x5a7895643120,0x199687542310,0x196985742130,0x629876543210,0x5f9867542310,0x637986543210,0x5f8965742130,0x639785643120,0x649768543210,0x647965843120,0x658796543210,0x378796543210,0x669876543210,0x678976543210,0x679875643120,0x689876543210]⟩) (.leaf ⟨[15,88,98,146,161,304,321,388,529,548],0x2a435b98a264789781765436546537541001231032,[0x4768579463210,0x4717948652310,0x47a8497651320,0x47c8965743210]⟩)) (.leaf ⟨[15,49,82,100,162,193,276,392,536],0xb92a98314087357346377526405616052461102521403,[0x3989875643210,0x3989876543201,0x3949857643021,0x3d49876543102,0x3d49875643120]⟩)) (.node (.leaf ⟨[15,49,100,146,193,290,336,536],0x124b99a43a988167577326543876546534265701002231,[0x2af9687543210,0x29b8974653201,0x2f09768543210,0x2f18957643210,0x2f29786543201,0x1f69867452310,0x2d39758642301,0x2e79867453210,0x2f39876543210]⟩) (.leaf ⟨[15,52,81,98,152,289,448,642,784],0x4a39b4a6818609521764587316572546325012433120,[0x3fc7984653021,0x3e96987450321,0x43a8974650321]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,162,274,832],0x2419350973a6a9840578426357861256754163502142130,[0x1ec9865743120,0x1de9758643102,0x1f79867543210,0x2089786540321,0x20a8976451320,0x1fd9758641302,0x20d9867542310]⟩) (.leaf ⟨[15,52,82,97,145,296,448,642,784],0x104ba5928990868772634543761536456512320143120,[0x3fa7984653120,0x4028974652310]⟩)) (.node (.leaf ⟨[15,50,81,148,224,289,328,641],0x314ba957a9268917562386548673547265345400212301,[0x2af8974653210,0x29c9648753210,0x3539876543210,0x29e8967453120,0x2a78964753120,0x3559876543120,0x1ce8957641230,0x2ad8967451320,0x2ba9876543210]⟩) (.leaf ⟨[15,52,88,145,162,274,321,545,578,896],0xba3994827186067521476576312545530124231340,[0x45a9864753201,0x45a9687452310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,769],0xb12347a925089165718147935807262865430736460354201,[0x14e9865743210,0x14f9876453210,0x14f8976453210,0x14f9867543210,0x14f8967543210,0x729867543210,0x728967543210,0x729876453210,0x728976453210,0x1509874653210,0x1519876453210,0x1518976453210,0x1519867543210,0x1518967543210,0x1529876543210,0x1528976543210]⟩) (.leaf ⟨[15,56,82,100,148,193,273,290,545,642,776],0x3aa1294457684598472635712166350230130214,[]⟩)) (.leaf ⟨[15,84,97,145,162,274,292,536,704],0x2310a8a94985407876137625546365247651042312310,[0x3af8597643120,0x3da9685743120,0x3d99658743201]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,448,769],0xa4238576a5928619075138247678641337254610341250,[0x2618974563210,0x2618947653210,0x1b49867543210,0x1b58967543210,0x1b49876453210,0x1b58976453210,0x2a38974563210,0x2a38947653210]⟩) (.leaf ⟨[15,49,84,146,224,290,321,641,776],0x1bba9244958377165387654273654654254203013021,[0x4077694853210,0x4217689453210,0x3ae9548763210]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,162,193,276,656],0xb150923842697a086479238715653727465614301514320,[0x2619875643210,0x2619876543201,0x1dd9876453201,0x1e28976453201,0x1dd9874653210,0x1e28974653210,0x2699857643210,0x26a9876543210,0x25e9876543201,0x25e9875643210]⟩) (.leaf ⟨[15,81,98,148,161,274,296,560,580],0x3bba621581947a897837654725456246543012003321,[0x4128697453210,0x40d8967543201,0x3ce9874652310,0x4308976543120,0x4319874653210,0x4329876543210]⟩)) (.node (.leaf ⟨[15,52,88,97,146,290,385,529,704],0xba195483289467860213765571426734565023211430,[0x3a09785643120,0x3af9678543210,0x36a9867541320,0x38d7986541320,0x3b29687542310]⟩) (.leaf ⟨[15,50,88,97,148,194,273,416,548,776],0x4a39a2781679857073541465653226511204433210,[0x4658957643210,0x4619785643021]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,161,322,784],0x12b39ba54890a98678624387615376425754361520141320,[0xd18957643201,0xcd9876543021,0xd49678543012,0xd58967543120,0xde9875643102,0xdf9876542310,0xe09687542301,0xe18967543210,0xe29865743210,0xe39875643201,0xe49658743210,0xe58957643210,0xe69876543210,0xe79865743210]⟩) (.leaf ⟨[15,81,98,148,161,274,296,560,580,896],0x3ab9211867a5479376458254762564534012003321,[0x4749874562310]⟩)) (.leaf ⟨[15,49,82,148,162,280,321,704,800],0x24bbaa948398474507615231706560251635102332104,[0x3bb9875643012,0x3bb9786540321]⟩)) (.node (.leaf ⟨[15,50,81,161,276,352,552,656],0x1a2904456035ab68974b39538b7126a72b45761087a9b10,[0x2b77698543210,0x2ca9876543210,0x2e77986452301,0x2e79768543201,0x2fe7698543201,0x2eb9876543120,0x3037896543120,0x2eb8967451320,0x3038769451320]⟩) (.leaf ⟨[15,49,84,164,194,274,385,546,577],0xbaa25394983836467352198765476244554100121023,[0x4489687543210,0x35e9857643210,0x3616985743201,0x35e8975463210,0x3619658473201,0x3619674853210,0x3616947583210,0x4499876543210,0x4058957643210,0x4059875463210]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,274,416,578],0xbaa3421859769476508251763826544735163510242310,[0x1d28795642310,0x1e99865743120,0x2099685743021,0x23b8975643120,0x2438795643210,0x2237986540321,0x2388975641320,0x2408795642310]⟩) (.leaf ⟨[15,52,88,98,161,273,386,577,656],0x3a294481786a15796837654726534652454100323201,[0x3749864753120,0x37b9784653120,0x4238796543120,0x37a9687451320,0x3777986451320,0x41b8795641320,0x4249786453210]⟩)) (.node (.leaf ⟨[15,50,88,97,145,194,276,548,769],0x9a43a918283684533761257065640714265021521403,[0x37f9867541320,0x3688697541230,0x3889765841320,0x38b8975642310,0x38e9876543210]⟩) (.leaf ⟨[15,56,98,148,161,274,321,529,580,896],0xba9429184317657682376546257345651023003241,[0x45a9687543120,0x4708964751230]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,82,97,145,162,280,769],0xb1359a29430827246768287506376431501764501531402,[0x1ac9875643210,0x1a29785643120,0x1ad9876543210,0x1ae9758643120,0x1af9867543210,0x1b09867542310,0x1b19875642310,0x1b29875642310,0x1b39867542310,0x1b49876543210,0x1b59876543210]⟩) (.leaf ⟨[15,49,82,148,162,193,292,328,536,608,896],0x5aa9928438750216547611635632410432543210,[]⟩)) (.leaf ⟨[15,52,97,145,162,274,324,592,896],0xa39a7984552706831248765456327511645102342310,[0x3cc9687453102,0x3d89876453210,0x3f99865743210]⟩)) (.node (.leaf ⟨[15,52,88,145,162,289,322,577],0xb4029318a7973a395368484652001765472156520140123,[0x1b68976543210,0x1bb9854763120,0x3209648573120,0x33d8967543120,0x3448694753210,0x1cc8976451320,0x3379548672310,0x3278967541320,0x33e8694751320,0x2b59785642310,0x3499876453210]⟩) (.leaf ⟨[15,52,88,98,146,161,321,388,529,776],0x2aa941794658346784176562535612353001230214,[0x4528975643120,0x4639865743210]⟩))) (.node (.node (.leaf ⟨[15,82,97,145,162,276,560,769],0x2aa4197898506537768143276537654162354510243210,[0x2619865743210,0x29a6895743120,0x2a17958643210,0x2a29678543210,0x2a39865742310,0x2a49685743210,0x2a56895742310,0x2a69658743210,0x2a77958642310,0x2a89765843210,0x2a98976543210]⟩) (.leaf ⟨[15,50,100,161,208,273,322,536,644],0x132a9b98a47916758726354875436546542200310321,[0x40e7985643120,0x3c79687452310,0x4309658742310,0x4399876453210]⟩)) (.node (.leaf ⟨[15,56,81,98,146,164,276,289,584],0x213a4a49789639385837215657417654652002102143,[0x3709867453210,0x3709687543201,0x3869678540132,0x3c39876543210,0x3c49876543210]⟩) (.leaf ⟨[15,52,82,145,162,289,324,577,648,784],0x9aa983714621757832476567455623451032042031,[0x45f9875463210]⟩)))))))

private def subTree_3 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,769],0x4122aa0b4b1a37896157638103972645378560249876545b03201,[0xf9875643210,0x109785643210,0x107985643210,0x109758463210,0x107958463210,0x119867543210,0x129687543210,0x126987543210,0x119876453210,0x129678453210,0x126978453210,0x139875643210,0x149785643210,0x147985643210,0x149758463210,0x147958463210,0x119867542310,0x129687542310,0x126987542310,0x119876452310,0x129678452310,0x126978452310,0x139875642310,0x149785642310,0x147985642310,0x149758462310,0x147958462310,0x159768543210,0x157968543210,0x159786453210,0x157986453210,0x169876543210,0x168976543210]⟩) (.leaf ⟨[15,56,82,97,145,292,386,580,672,784],0x4ab9281467a5619264358365375476253100243201,[0x4729854670321,0x4749684750312]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,548,776],0xa21394786a4733965832165475285617654012200143,[0x3697968453102,0x3699786543012,0x38a9876540321,0x3d19876543210,0x3d18967453120]⟩)) (.node (.leaf ⟨[15,81,98,146,164,276,289,560],0x321a94978a860594872187635473545614654203213210,[0x2989867543210,0x2989687453201,0x2989786543021,0x2ce9876453201,0x2ce9786543210,0x2cf9876543210,0x2ce9678543021,0x2cf9768543102,0x2cf9678453120,0x2d09876543210,0x2d19876453201,0x2d19786543210,0x2d19678543021]⟩) (.leaf ⟨[15,52,81,168,194,274,352,545,656],0xb84a285b917746256a8432b37653758a3929601a1ba0,[0x4199867453210,0x42a7985643021,0x4359768453012,0x4398697543120,0x4357985641320,0x43c7896542310]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,280,448],0,[0x1b49867543210,0x1b49876543201,0x1e29875643201,0x1e29857643210,0x1e79876543210,0x1e99876542310,0x1ee9875642301,0x1ee9857642310,0x1f09876543210]⟩) (.leaf ⟨[15,49,84,104,152,164,194,274,385,546,577,772],0x5b4a394b83a359732176857664021120254103,[]⟩)) (.leaf ⟨[15,50,84,161,200,273,322,548,656],0x2410a9a86398905674837245561465231765034312210,[0x39c8975643120,0x3f19657843021,0x3d79687452310,0x4009687543201]⟩)) (.node (.leaf ⟨[15,52,81,104,146,289,641,770],0x14a32958a95638370683420176507654176255402114023,[0x33b8965743120,0x3228695473120,0x3407984563120,0x3398649753120,0x1b29587641320,0x1b85978641320,0x33e8649752310,0x3549876543210]⟩) (.leaf ⟨[15,50,81,100,152,161,194,276,552,769],0x3aa391744267845794256018506721560125233104,[0x44c8947563021,0x44c9874650321]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,324,400,536],0x40b3a9b81a287907868513765427635476325461542012310,[0xf76597841320,0xfe9865743201,0xe16895742301,0x10c7958642301,0x11d6597842301,0x12b6987543120,0x13a7958643120,0xd89876541320,0x1229687541320,0x1099865741320,0x1417986542310,0x1429687542310,0x1439865742310]⟩) (.leaf ⟨[15,49,82,162,276,321,392,548,584,641],0x4aa362914798468754563231657215653021200314,[0x4675476982310,0x4677654982130]⟩)) (.leaf ⟨[15,56,84,97,146,290,388,529,704],0x312a959a849486850127645472576536351043122130,[0x38d6987543021,0x3d99785640123,0x3e39687542301]⟩)) (.node (.leaf ⟨[15,49,146,193,296,336,532,608],0x1bba39354a971856328754287645876534654220100231,[0x2bb6598742130,0x3096598743201,0x27d8967543120,0x3109658743120,0x3146958741320,0x31c9857643210]⟩) (.leaf ⟨[15,56,82,162,193,273,324,545,644],0xba9670854284148743767621350265306551133202104,[0x4477654983210,0x3ab5964782310,0x3ab9546872310,0x43f9854762310]⟩))) (.node (.node (.leaf ⟨[15,50,84,161,194,273,536,800],0x2a13a096450988479851327654756317625653404112230,[0x1d26985743210,0x2529758643120,0x2577958643021,0x2228976540321,0x2439685740312,0x2559758641320]⟩) (.leaf ⟨[15,81,98,146,161,276,296,448,560],0xa40631b68782510297a23825346884b7395470b9a19b0,[0x4199487653210,0x4199478653201,0x42a9874653201,0x42a9847653210,0x42a9874562310,0x42a9847562301]⟩)) (.node (.leaf ⟨[15,52,81,98,161,196,274,536,769],0x4a2938a41603739565737650242164087615012521403,[0x3908976543201,0x3688697452310,0x3879784653210,0x3989876543120]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289,448,584],0x21ba49438968915853267654427537650103203241,[0x4619867453210,0x4619687543201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,280,672],0x31a203b8909287a7465894726586571371465342650131420,[0x7a9786543210,0x849865743210,0x919785643210,0x9b8975643210,0xa09758642310,0xae9786543210,0x8e9786543021,0xa19857643120,0xb09786543120,0x909865741230,0xb38975641230,0xb89875643120,0xba9876543210]⟩) (.leaf ⟨[15,50,88,100,145,321,386,545,644,784],0xb73a492857a2769683965471546534542011033102,[0x4576984753210,0x4628957461320,0x4659687451320]⟩)) (.leaf ⟨[15,56,81,98,161,196,274,532,800],0x24a19b0783867a7065943625834571546512023132410,[0x3a08976543201,0x3b59784651302,0x3c57984650321,0x3d69876542310,0x3d98976541230]⟩)) (.node (.leaf ⟨[15,52,81,146,200,289,546,784],0x3b12ba68a9879406572376548654237154651402313210,[0x29d7968543210,0x29d9786543201,0x2bf9786543120,0x2d47986543012,0x2d49768543021,0x2bf7968543102]⟩) (.leaf ⟨[15,52,81,104,146,322,385,545,644],0xb48092a71674948573648017353265615025031322014,[0x3889586741320,0x36e5978642130,0x43f5978463120,0x4108957643120]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,642,772],0x1a25a983398408347675304756146252765605101242103,[0x1bc9685743102,0x1ad9867543021,0x1f49867540321,0x2336987540312,0x2049865740321,0x2346895740132,0x2359768543210,0x2369765843120]⟩) (.leaf ⟨[15,50,81,100,161,194,280,656,769],0x43a081352987a06497654713812364725656102425310,[0x3ed9846753210,0x38e8976452310,0x38f8974652310]⟩)) (.node (.leaf ⟨[15,52,88,98,146,161,321,388,529],0x3b2a9a15984383645731487654625721565001240213,[0x35d9876543210,0x35f8975643120,0x3679876452310,0x3708976542310,0x3718957642310,0x3729876543210,0x3739876543210,0x3749865743210]⟩) (.leaf ⟨[15,56,98,146,161,276,321,529,580,896],0x321a94a96786587021765356126354450412332140,[0x46f8965742310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,168,193,273,545],0xb0a429a843371893768536268054107654716524542101203,[0x16a9785643210,0x17d7984563210,0x17d9748652310,0x16a7958462310,0x1579876543210,0x739678453120,0x15a9758643120,0x1727958462130,0x17b9876543120,0x736987541320,0x1729785641230,0x15a7985461320,0x17b8967451320,0xf58967542310,0xf59876453210,0x1919876543210,0x1918967452310]⟩) (.leaf ⟨[15,56,82,148,162,193,289,324,529,608,776],0xba293157a8941768365623576254541003204321,[]⟩)) (.leaf ⟨[15,52,82,162,193,273,324,545,656],0x1ba029945397706548231876458732564165024313210,[0x3ee8697543210,0x36a9875463210,0x39f9687453210,0x39c7985643210,0x3f19756843210,0x3f29785643120]⟩)) (.node (.leaf ⟨[15,49,82,100,148,162,321,641],0xa2509398437828612724541983506506713766401514032,[0x31f9876543210,0x31f8967543120,0x1c19876543120,0x1c18967543210,0x1c19876453210,0x1c18967453120,0x1a09854763210,0x1b78974653210,0x1b79847563210,0x3359876543210,0x25b9876543210,0x25b8967453210]⟩) (.leaf ⟨[15,52,88,98,146,161,196,273,296,577],0x1a390842768a4546794285067210615350325132104,[0x44d9876543210,0x44c9876543120,0x44f9857461230,0x45c9876543210]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,194,289,552,784],0x23ab90197a0539487877346254871651625654301242130,[0x2677968543210,0x2139876453021,0x2709785643120,0x2767985643012,0x2879785642310,0x28f9768542310]⟩) (.leaf ⟨[15,49,88,100,162,193,274,656,772],0x12a08937a985706487347615426556416532103423210,[0x3778974653201,0x3ca9786450312,0x3d28976450321,0x42d9857642310]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,580,896],0x25aa34960739741087143756865271263564012512430,[0x3b68976453201,0x3bc9865742310]⟩) (.leaf ⟨[15,52,97,152,162,273,328,530,580,896],0x235aa9184917685674653745623546521042003321,[0x4696987540123]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,164,193,769],0x1b219584ba698375168371a298746537265476532454030021,[0x589857463210,0x588957463210,0x589846573210,0x588946573210,0x589875643120,0x588975643120,0x589864753120,0x588964753120,0x5e9846751320,0x649875642310,0x648975642310,0x5e9875461320,0x649857462130,0x648957462130,0x649864752310,0x648964752310,0x649846572130,0x648946572130,0x699846753210,0x698946753210,0x699875463210,0x698975463210]⟩) (.leaf ⟨[15,52,82,162,193,289,328,400,529,608],0x3674b2a85841605591324ba35469243210a679b7180,[0x4789587463210,0x4798967453210,0x47b8795643210,0x47c8976542310]⟩)) (.leaf ⟨[15,52,81,98,161,196,274,536,800],0x4a33a9071826775096285436612456431756012521430,[0x3958976543201,0x3b89784653102,0x3d49876543210]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,642,784],0x2ab8a94176388157569385643276547425653410022031,[0x2ac7985643210,0x2ab9785643201,0x1f59867453021,0x2376987453021,0x2d49758643120,0x2f19768542310,0x2f49876543210]⟩) (.leaf ⟨[15,52,97,145,194,280,290,592,896],0x2b1a0938470a675917265438765165344652401321320,[0x3f99684753012,0x3cc9758461320,0x3e99786451320]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,162,193,276,536],0x41a394a0829328625727685631458740635716001510432,[0x1c39875643120,0x1c39876543102,0x1b78976543021,0x1da9786453012,0x1da9784653021,0x2129876543210,0x2139876543102,0x2139875643120,0x2149876543210]⟩) (.leaf ⟨[15,52,81,104,161,194,274,656,800],0x3b1a09b40a75894816372572465327656451203134210,[0x3cc9874653021,0x3d38974653120,0x4019847653120,0x3f99847651320]⟩)) (.node (.leaf ⟨[15,50,81,161,196,280,608,769],0x25baa19789468317659386543276547635425401202301,[0x2ae9684752310,0x3519658742310,0x3527946583210,0x1cd5897643120,0x2ac9687453120,0x3557945681230,0x2bb8957643210]⟩) (.leaf ⟨[15,52,81,98,146,196,280,289,552,641],0x49a508217a934784874356013260651620132532104,[0x4527698452301,0x4689786543120,0x46e9876453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,194,276,769],0x31a29a7358026529477642948701650876536153450141302,[0x14f9875463210,0x1537698543120,0x1549785643210,0x1559856743210,0x729857642310,0x787698543210,0x1519875462310,0x1569687543210,0x1577698543210,0x1589685743210,0x1599875643210,0x15a9657843210,0x15b9856743210,0xf29857643210,0x15c9786543210,0x15d9876543210]⟩) (.leaf ⟨[15,50,81,100,148,161,280,386,552,578,769],0x4a39b26a85393787376422176655421001154023,[0x4839876541302]⟩)) (.leaf ⟨[15,81,98,146,164,276,296,536,545],0xa39680931725834478630157542670651246542102103,[0x39a8769453120,0x39a6789541302,0x39a7896543021,0x39a9876450312,0x3eb9768542103,0x3eb8976543210,0x3eb6798451230,0x3eb7689541032]⟩)) (.node (.leaf ⟨[15,52,82,162,193,273,545,772],0x612ab953a3863874943682704165172576054542101203,[0x1a89867543210,0x1b26798543120,0x1a88976453210,0x1b27689453120,0x3238695743120,0x3247985643210,0x3249758463210,0x3236859473120,0x29a7968543210,0x29a9786453210]⟩) (.leaf ⟨[15,50,81,148,224,289,328,641,770],0x134a287a989647156327654876542654354200313201,[0x3f25789463210,0x41b5684973120,0x3af5689742310,0x3ef5698472310]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,162,321,400,532],0x1aa2394689255187782394876535626745465301004321,[0x2628976543210,0x2628795643201,0x1f69786453210,0x1f57986453012,0x1f69874653201,0x1f57894653021,0x26b8976543102,0x26b8795643120,0x26c8796543210,0x26c8975643201]⟩) (.leaf ⟨[15,49,82,164,193,290,328,400,532],0x12a9394a7a9418658837654275465423654012003321,[0x4129486753210,0x40a9847653201,0x3e29876453201,0x4309857643210,0x4319876543210]⟩)) (.node (.leaf ⟨[15,52,88,97,162,274,385,529,704],0x2310a9a48969084785137265476512564365023121430,[0x37b9685743120,0x3aa8597643120,0x36b9687451320,0x38d6987451320,0x3ac8597641320,0x3b39687543210]⟩) (.leaf ⟨[15,49,88,98,148,193,274,416,548,832],0x4aa293789785702167541465365165231304422310,[0x4668957643201,0x4748957642130]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,168,784],0x122b9a45b3980a9864864732537642581376576510134120,[0xce9865743210,0xd79875643210,0xd78975643210,0xdf9867542310,0xdf8967542310,0x8e9876453120,0x8e8976453120,0xe29857643120,0xe28957643120,0xe89876541320,0xe88976541320,0xe99876543210,0xe98976543210]⟩) (.leaf ⟨[15,52,81,162,196,274,352,545,656,776],0x396055b7802a978b28a754a78648127941056a93b10,[0x4799768453210,0x4797986543201]⟩)) (.leaf ⟨[15,50,97,152,164,276,322,529,584],0x3a128b973a8493478537465216567254651100402213,[0x3769758643120,0x39b6958741302,0x3829687450213,0x3e28796543210,0x3e38976543120]⟩)) (.node (.leaf ⟨[15,50,97,168,208,273,532,832],0x3a49a29884980657217564137654765243654112303210,[0x2b87968543210,0x2f39768542301,0x2ff7968543201,0x2289687453120,0x3049768543120]⟩) (.leaf ⟨[15,49,84,168,194,274,385,546,577],0x6bb283a4a93935678362197548726544554011020123,[0x35d9568473201,0x35d5947683210,0x4495784963210,0x35d5986742301,0x35d9574862310,0x4497548692310,0x4068957642310,0x4069875463210]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,290,448,530],0x3408291a5987a9870752437657164255634651320142130,[0x1d38796543210,0x20b7985643021,0x22c8976543120,0x2418796543201,0x1e99876451320,0x20a7986540321,0x22f8976541320,0x2448796542301,0x2498976543210]⟩) (.leaf ⟨[15,50,84,104,193,273,416,545,656],0x250a183a0965849813746547162576235465430212310,[0x37e9784562310,0x37e7984653210,0x41c8796543210,0x4247896543120,0x4248796451320,0x4288796543210]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,276,580,769],0x45bba9173836079323562814650746604512021521403,[0x3809865742310,0x3879785641320,0x36e9758641320,0x3848967542310,0x38f9875643210]⟩) (.leaf ⟨[15,52,82,152,161,290,321,529,608,896],0x1ab9a23807690853217654751627635540423214130,[0x4669875643120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,82,97,152,290,385,529],0xa4013992889573783436524760557146201656520211403,[0x1b67958642310,0x1a39865743120,0x1b79785643210,0x1ad7985643120,0x1b88967543120,0x1b99687543210,0x1ba7896452310,0x1bb9785642310,0x1bc7985642310,0x1bd9687542310,0x1be9867543210,0x1bf9876543210,0x1c09786543210]⟩) (.leaf ⟨[15,49,82,100,148,168,280,321,386,704,800],0x321a08a9874098654116724736526350143243210,[]⟩)) (.leaf ⟨[15,50,84,97,145,168,322,644,784],0x3aa29475180895678137465475326456521013234210,[0x36f9876453021,0x3d98974652130]⟩)) (.node (.leaf ⟨[15,52,82,97,168,273,641,770],0xb1982a03935783846563764752007645121654502110423,[0x33b9874563120,0x3218694753120,0x3386894753120,0x3439758463120,0x1c55897641320,0x33c8694752310,0x3237984651320,0x34a9876543210]⟩) (.leaf ⟨[15,52,88,98,146,161,321,388,529,800],0x4234a181a659789758762473542635651002340321,[0x45a8974653120,0x4628957643210,0x4649865743210]⟩))) (.node (.node (.leaf ⟨[15,84,97,145,162,274,560,769],0x2ab991841873583676a298765437652465345401203201,[0x2977985643210,0x2989678543210,0x2629658743210,0x2aa7859643210,0x29b9678452310,0x2ab9865743210,0x2ac9685743210,0x2ad6895743210,0x2ae9658742310,0x2af7859642310,0x2b09765843210,0x2b18976543210]⟩) (.leaf ⟨[15,49,100,146,193,290,336,536,896],0x13ba4994881675772365428765465423654201003321,[0x4148974653201,0x3c89867452310]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,274,324,552],0x231a4b497a9835733878265651276544165002102143,[0x3719786543120,0x3667894562301,0x3a79867543021,0x3679867540321,0x3c59876542130,0x3c69876543210]⟩) (.leaf ⟨[15,50,88,145,194,292,321,545,644,784],0x4aa493812881767928765437545623651030242301,[0x46e8957462310,0x46b9547861320]⟩)))))))

private def subTree_4 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,112,145,289,577],0x20635ab024ab9861977ab89371645219873645871652345432100,[0x159587643210,0x155986743210,0x159857463210,0x155896473210,0x158954763210,0x158594673210,0x169548763210,0x165947863210,0x165497683210,0x159587643120,0x155986743120,0x159857463120,0x155896473120,0x158954763120,0x158594673120,0x169548763120,0x165947863120,0x165497683120,0x159587641320,0x155986741320,0x159857461320,0x155896471320,0x158954761320,0x158594671320,0x169548761320,0x165947861320,0x165497681320,0x178697543210,0x178967453210,0x179864753210,0x189857643210]⟩) (.leaf ⟨[15,49,84,104,193,274,416,546,656,832],0x35aa085099874672415417635126526351042343210,[]⟩)) (.leaf ⟨[15,56,82,97,148,162,273,580,776],0x13a24a970978448678547253536106256051103322104,[0x3768967543210,0x3709786543021,0x3839875640312,0x3d29875643210]⟩)) (.node (.leaf ⟨[15,49,100,146,193,290,336,532],0x12a469a838954176782398765437545634654201002231,[0x2aa9687543210,0x2988975643201,0x2999867543021,0x20c9867453210,0x2377986453012,0x2d28975643120,0x2d39867543210,0x2d48967543120,0x2d59786543102,0x2d68967543210,0x2d79876543210]⟩) (.leaf ⟨[15,52,104,145,194,289,336,530,896],0x10aa23998680577423876547165356146524430321120,[0x41a8975643210,0x4367985643012]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,280,704],0x341b0a6a294572930852574365987168726163401531240,[0x1b59867543210,0x1b59876543201,0x1dd9875643201,0x1dd9857643210,0x1e89876543210,0x1e98967452310,0x1f19876543210]⟩) (.leaf ⟨[15,52,81,104,152,162,274,324,385,545,578,644],0xb9230b5a634075248a17618794635a89a6981b0,[0x48c9685743210]⟩)) (.leaf ⟨[15,50,81,100,152,161,322,388,784],0x329aa968190748658137465475326456512013322410,[0x3a09847653201,0x3c99678451302,0x3cd9876453210,0x3d79874653201,0x3f99854763210]⟩)) (.node (.leaf ⟨[15,81,100,152,161,274,546,769],0x45193a94a2836837983521765467251476545401220013,[0x32e8945673201,0x1b95789643210,0x34f8549763120,0x33d5948673120,0x1b97598462310,0x33d9584761320,0x34f5894671320,0x3559756842310,0x3557965483210]⟩) (.leaf ⟨[15,52,82,97,145,162,324,392,536,769],0x4aa593689142476584725037526103162310503214,[0x4687958643021,0x46a9865743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,328,400,529],0x40bb929a138a7a09768523865416735472643561543012210,[0x10b9865743201,0xe56895743201,0xff6958743210,0x1146597843201,0x1219687543021,0xda6987543021,0x10c6958743120,0x11c6597843021,0x1276987541320,0x1356958741320,0x1447986543210,0x1459687543210,0x1469865743120]⟩) (.leaf ⟨[15,49,82,162,276,328,385,548,577,648],0x3bb372aa9698534763816572546524544100211023,[0x4535467982310,0x4536754982130]⟩)) (.leaf ⟨[15,56,84,98,161,273,388,530,704],0xb1a09834a269074657813564436527157625042313120,[0x38d7986453012,0x3cd9685740132,0x3e07698540312,0x3e99687543210]⟩)) (.node (.leaf ⟨[15,50,84,145,224,289,584,784],0x9033782a9160b84a04a652375243651786a64951ba7b890,[0x2eb9785643201,0x2cc9857643210,0x2f58956743201,0x30c7986543021,0x2ed9857643021,0x3068956743021,0x3189857641320]⟩) (.leaf ⟨[15,56,82,164,193,273,324,545,642],0xba9910584874648243762617350265306515233201104,[0x3919687453210,0x3916978543120,0x3a95964782310,0x3a99546872130,0x4437854963210]⟩))) (.node (.node (.leaf ⟨[15,52,81,161,194,274,536,800],0x2b13a04789067a948567315264826356735165404212310,[0x21b9685743012,0x2386985743021,0x2529658743021,0x2567958643021,0x2238976541320,0x2209685740312,0x2579658741320]⟩) (.leaf ⟨[15,81,98,146,161,276,296,560,704],0x3ba407128093956884276557164371462635501243210,[0x41a9687543210,0x41a9678543201]⟩)) (.node (.leaf ⟨[15,52,82,152,193,273,290,545,580],0x3a149a85649892478742170657651650253213203104,[0x3917956843210,0x3609657843021,0x3668974652310,0x3829685742310,0x3a97698543210,0x3aa9876543210]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289,584,896],0x3aa284194651798523654765762565431003203241,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,273,672],0x132509ba20986497865784532648176576413523650411320,[0x909875643201,0x859785643210,0x9c8975643201,0xa19768542301,0xa79786543210,0x829687543120,0xa29758642130,0xa99786543120,0x8e9687541320,0x929785641230,0xb48975640231,0xb79786541320,0xb99875643120,0xba9785643120]⟩) (.leaf ⟨[15,52,82,104,161,273,386,577,656,800],0x2ab9a3185691648276453762547635454100323201,[0x4669864753120,0x4649684573120]⟩)) (.leaf ⟨[15,49,88,98,164,193,274,532,896],0x24a19b7a0783867065943625834571546512023312140,[0x36b9784653012,0x3b69786450312,0x3c67986450132]⟩)) (.node (.leaf ⟨[15,52,81,146,224,289,546,784],0x8632bb486a9734775912a54b65ab932327516490980ab10,[0x29f7968543210,0x29f9786543201,0x2c19786543120,0x2d67986543021,0x2d68679453021,0x2c17968543102,0x30c9786543210,0x30f7986543210,0x30f8679453210,0x30c7968543201]⟩) (.leaf ⟨[15,50,84,168,193,289,322,529,644],0x125483a7a93937468352761548165765245400210213,[0x3729586742310,0x38b5974862130,0x4409587463210,0x40f9857643210,0x40e8975463120]⟩))) (.node (.node (.leaf ⟨[15,50,88,97,145,292,386,532],0xb0a394248a5387971353680726516546250416521002143,[0x1ca7698543120,0x1cb7985643201,0x1a79875643021,0x1d89867451320,0x2037986540231,0x22b8957642310,0x2339687543012,0x2379867543120,0x2389876543210,0x2399786543120]⟩) (.leaf ⟨[15,50,84,104,161,273,386,577,656],0x14a028a39476705659286514873154362565014323210,[0x36f9687453120,0x37d7986453120,0x4179587643210,0x41b9786542310,0x41c9786543210]⟩)) (.node (.leaf ⟨[15,52,88,98,146,161,273,577,772],0x423aa157896393847832471655624176565012042013,[0x35a9875643120,0x3709786451320,0x3697986451320,0x3759867542310,0x3768976542310,0x3779875643210]⟩) (.leaf ⟨[15,52,88,146,161,290,321,529,608,896],0x1a39b2a806790856274354761523615540423214130,[0x4649875643120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,200,276,769],0x3225b9a41a98a38726852917654876354761354540101302,[0x1699685743210,0x17c7895643210,0x17d9658743210,0x17e8947652310,0x1689876453120,0x1817698543120,0x1597695843120,0x1848947653120,0x755698741230,0x17a9678451320,0x17b6789451320,0xf79857643210,0x1929786543210,0x1939876542310]⟩) (.leaf ⟨[15,56,82,148,162,193,289,324,529,608,896],0xba29381691576837465723564254514003204321,[]⟩)) (.leaf ⟨[15,49,84,98,146,168,321,641,784],0x4aa29457950186763317645871365562425031213240,[0x3899876453210,0x3a88967453210,0x39f9847653120,0x3a08974652310]⟩)) (.node (.leaf ⟨[15,49,82,100,148,290,385,577],0x43a289a629531872842631948765571376546501004132,[0x32c9876543210,0x32c9786453120,0x1c29687543210,0x1c97985643120,0x1c29867453120,0x1c97895463210,0x1a39864753120,0x1a39684573210,0x3369875643120,0x3369785463210,0x2629786543210,0x2629876453120]⟩) (.leaf ⟨[15,56,82,100,148,162,193,273,545,776],0x2ba0998418754437546152661057026363120532104,[]⟩))) (.node (.node (.leaf ⟨[15,52,104,146,161,273,322,592],0x32a94b1a09468a96651785344872537365261501342210,[0x1be9876453201,0x26d9865743012,0x25c9658743021,0x2759867543210,0x2839587643201,0x2849658742310,0x28c9867542310,0x28f9587642301,0x2909687543210,0x2919876543210]⟩) (.leaf ⟨[15,49,88,162,193,274,292,580,656],0xa42908591085873664317645236515647652014332210,[0x4258596743210,0x3e28976450321,0x42d9748652301,0x4379687542310]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,276,548,776],0x3baa98410984532735630176456270561264201521043,[0x3649876543021,0x3809876540321,0x3c09876543210,0x3c08967453210]⟩) (.leaf ⟨[15,50,97,145,194,276,328,416,536,548],0x1a09a62950378478632654715562365143401243210,[0x4637698542130,0x46a7598642103]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,164,321,641],0xb02a139a439a285926275866387541018765470653454100132,[0x539587463210,0x575968473210,0x5a9547683210,0x5b7594863210,0x579586743120,0x535978643120,0x5a5974863120,0x5b5749683120,0x5f8957641230,0x609685742310,0x645978641320,0x5f9875461320,0x649587461230,0x606958472130,0x639854761320,0x656984752310,0x659648572130,0x6a9785643210,0x6b9857643120,0x6c9875643210,0x6b8975463210,0x6c8957463120]⟩) (.leaf ⟨[15,84,98,146,161,273,296,560,577,896],0xa32a91197565483276458756347625544010320321,[0x4649874652310]⟩)) (.leaf ⟨[15,49,82,100,162,193,276,536,896],0xb933a4160278945086254736547317567261012521430,[0x3b99786453012,0x3b99784653021]⟩)) (.node (.leaf ⟨[15,82,97,148,168,273,560,770],0x3b24b1891a983a87579376548265437654652401320021,[0x2ad7958643210,0x2d29687543120,0x26b9685743120,0x2d56895743120,0x2ef9685742310,0x2f26895742310,0x2f59765843210,0x2f68976543210]⟩) (.leaf ⟨[15,52,88,98,145,289,448,642,784],0x2ab4a819851769572365487624536546354103022031,[0x4248974652310,0x4037984653012,0x3d39857460321,0x3e76987450321]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,386,548],0xa4073989298317576335814756062542165065410212043,[0x1b89687543210,0x1c37985643201,0x1da9867541320,0x1fa9865741320,0x2157986542130,0x2169758642310,0x2179876543210,0x2189786543210]⟩) (.leaf ⟨[15,52,81,104,194,289,400,530,672],0x3401a8a40956985721756482635476256513230413210,[0x3c29784653021,0x3d07984563012,0x4028796543120,0x4038796451320,0x4048795643210]⟩)) (.node (.leaf ⟨[15,50,84,145,224,289,577,776],0x4aa9239898461785063276541763547625415413201230,[0x29d8694753210,0x32b9867543210,0x3528956743210,0x29d6897453120,0x3529857643120,0x32b8965743120]⟩) (.leaf ⟨[15,82,100,148,162,193,273,296,536,545],0xba49087164432759684150607532615320321532104,[0x46c8697542310,0x46c8679542130,0x46f9876543210,0x46f8967453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,98,146,161,304,769],0x3205ab1a20894564797682476351198376257638451034120,[0xf28967543210,0xf28976453210,0x1529854763210,0x15c9784563210,0x15d8974563210,0x15c9748653210,0x15d8947653210,0xf28967542310,0xf28976452310,0x1529854762310,0x15c9784562310,0x15d8974562310,0x15c9748652310,0x15d8947652310,0x15e9865743210,0x15f8965743210]⟩) (.leaf ⟨[15,52,88,145,162,196,274,296,321,545,578],0x23ba8a9744894567481627653523501201130324,[0x4848496753120,0x4848947651302,0x4859876543210]⟩)) (.leaf ⟨[15,82,97,145,164,280,290,448,532],0xa90518693482847056721465236537651654402312310,[0x3b19487653210,0x39c9748653201,0x3eb9786452310,0x3e29785642310,0x3db9857643210]⟩)) (.node (.leaf ⟨[15,49,82,148,290,321,548,641],0x34ab98a2391740863763584107652604527651502211043,[0x1b39587643210,0x1b35978643120,0x1b38795463210,0x1b37859463120,0x3259865743210,0x3265894763210,0x3269458673210,0x3256598473210,0x2a17698543210,0x2a19876453210]⟩) (.leaf ⟨[15,52,81,104,146,289,448,641,770],0x4aa95432818679706217365862415736565130224130,[0x3f35894673120,0x38e9587641320,0x3995978641320]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,164,276,322,592],0x4a3951380a479276588127635427657615653402142130,[0x2639587643210,0x2629867543201,0x1fb9687453102,0x21a9876453120,0x26d9875643210,0x26e9768543021,0x26f9867543120,0x2709687543201,0x2719786453201,0x2729876543120]⟩) (.leaf ⟨[15,49,84,162,193,274,328,548,656],0x3bba6a27195914678837654275456246543102003321,[0x4219687543210,0x3ae8975643201,0x4099756843021]⟩)) (.node (.leaf ⟨[15,50,84,145,224,280,321,545,642],0x1aa40927834596685217564476513762535321304210,[0x37d9687543120,0x38f9657843120,0x3a36597843120,0x3a26984752310]⟩) (.leaf ⟨[15,52,81,98,161,196,274,392,536,800],0x5aa942731878498073652634174665120213532410,[0x46f8947653201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,168,273,656],0xb322015390a784a8976584652349867571436516520413120,[0xd69875643201,0xcf9785643210,0xd87985643201,0xe09768542301,0xe19786543210,0x829786453120,0x997986453021,0xe49867543120,0xe59786543120,0xe89785641230,0xea8976540321,0xeb9786541320,0xec9786453210,0xed9876543210,0xee9876543210]⟩) (.leaf ⟨[15,81,100,152,162,304,322,385,532,552],0xa308919580874476221461356762554635423013210,[0x4818965741230]⟩)) (.leaf ⟨[15,50,97,152,164,273,322,532,584],0x12a957a94048783645463265071576156053033221104,[0x3727958642130,0x3846958742103,0x3939687450321,0x3e48796543210,0x3e59876543120]⟩)) (.node (.leaf ⟨[15,50,100,161,208,273,536,832],0x4aa4927883590675217564386514672345165413203210,[0x2cb9768543210,0x2e87968542301,0x3169768543120,0x3177968543021,0x2299687451320,0x2ec9768541320]⟩) (.leaf ⟨[15,49,82,193,290,400,608,642,769],0x18924ab60b520073b5169234364175a27348a67891ab0,[0x4085897643210,0x4089758463210,0x4088564973210,0x4085897642310,0x4089758462310,0x4088564972310]⟩))) (.node (.node (.leaf ⟨[15,52,88,98,145,289,448,530],0x210a493a579898740758362754127655631653440122130,[0x1a97985642310,0x1ed7985643102,0x22d8976543102,0x2398796543201,0x2099876450321,0x1ea7896451302,0x2308976541302,0x23c8796542301,0x24a8976543201]⟩) (.leaf ⟨[15,52,88,161,194,290,321,400,529],0x20a159a94985308687437625761354612554302431120,[0x3a29875643210,0x4169856743210,0x40e9587643210,0x3a29786542310,0x40e9856742310,0x4169587642310,0x4199876543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,448,769],0x534aa293941786950816453287516762364102532140,[0x3859875643210,0x38c9857643210,0x38d9876542310,0x38e9875642310,0x38f9857642310]⟩) (.leaf ⟨[15,52,81,98,146,161,196,280,552,832],0xa493610285398407575348271613524670126542130,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,280,385,545],0xb209138a939875684373614760547562106455210212403,[0x1b69687543210,0x1c19865743120,0x1c29685743120,0x1c37986543210,0x1c49768543210,0x1c59678543120,0x1a19867542310,0x1ae9865742310,0x1c67986542310,0x1b89758642310,0x1c79876543210,0x1c89786543210]⟩) (.leaf ⟨[15,50,81,148,161,200,292,322,536,608,896],0x5aa2391891856734527656435462514003204321,[]⟩)) (.leaf ⟨[15,52,81,98,161,200,274,656,772],0x2310aa845987907587734625465315626451203134210,[0x3cb9786452301,0x3cf8976451320]⟩)) (.node (.leaf ⟨[15,49,82,162,276,321,552,641],0x3410a3947a9828653576370654118765062542502121043,[0x3307698543210,0x1c39785463210,0x3399854763210,0x33e5894763120,0x1c37958642310,0x3398945672310,0x33e8549671320]⟩) (.leaf ⟨[15,56,82,148,162,193,289,324,529,608],0xba3169258847917528476563255634451002304231,[0x4579876543210,0x45e9847652310,0x4618957642310,0x4639876543210,0x4649876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,104,161,321,400,529],0x20b4a8134a9689056876512743175647623545430123210,[0x1aa9874653210,0x1a97894653210,0x2a48976543210,0x2ac8795643210,0x1aa9786453120,0x1a97986453120,0x2ac8976543120,0x2a48795643120,0x2b28976541320,0x2b28795641230,0x2b38796543210,0x2b38975643120]⟩) (.leaf ⟨[15,50,84,104,145,289,448,642,784],0x3aa94817681575692856423765474356524102033021,[0x4247985643210,0x3c89857463021,0x3e66987453021]⟩)) (.node (.leaf ⟨[15,52,82,97,152,162,273,580,776],0x2aa99483315783465834765624515627651100022413,[0x3728967543210,0x3969857643012,0x3c79875643210]⟩) (.leaf ⟨[15,49,82,100,162,280,385,577,656,800],0x4aa591194528673274658427657653531302003241,[0x4669854762310]⟩)))))))

private def subTree_5 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,280],0,[0x199786543210,0x1a9865743210,0x1b9785643201,0x1c9875643210,0x1d9758642310,0x1e9876543210,0x1f9786543210,0x1a9867543120,0x1b9786543021,0x1c9876543120,0x1d9756842130,0x1e9875643120,0x1f9785643120,0x1b9867541320,0x209876541320,0x1b9865741230,0x209875641230,0x219876541320,0x229876543210,0x239876543210,0x249786543210,0x229875643120,0x239875643120,0x249785643120,0x259876543210]⟩) (.leaf ⟨[15,81,100,148,162,304,322,385,530,545],0x2b3a9b86a274877691387654635445541001231032,[0x4758597643210,0x4599854763210,0x45b7984563201,0x45b7948653210,0x4769687543210,0x4778965743210]⟩)) (.leaf ⟨[15,52,81,98,152,161,274,448,772],0x42a38499a81967580217645375276516534102233140,[0x3779857643201,0x3c39678541302,0x3d19876542310,0x3d29875642301]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,560,772],0x3bb29a75a9604186872187635473545641652410332210,[0x29a7958643201,0x2d89687543201,0x2d99856743210,0x2da9685743201,0x2db7985643201,0x2dc9658743210,0x2dd7958643120,0x2de9765843210,0x2df8967543210]⟩) (.leaf ⟨[15,52,82,104,145,289,448,642,784],0x2a5918a7894708631647542176573256534043122130,[0x41c8975643210,0x4027985643012]⟩))) (.node (.node (.node (.leaf ⟨[15,52,82,97,145,162,280,832],0x412b3a0979a679840858572362765143146563201541230,[0x1d79865743120,0x1de9867543201,0x1e39867543201,0x1ea8976452310,0x1eb9865742310,0x1ef9867542301]⟩) (.leaf ⟨[15,52,88,145,162,196,274,296,321,545,578,896],0x3ab54928a75926814576536453201401130342,[]⟩)) (.leaf ⟨[15,50,81,100,152,161,322,644,784],0x3a92a978150748658137465475326456521013322410,[0x3ca9876451320,0x3cb8967451230,0x3da8974650231]⟩)) (.node (.leaf ⟨[15,50,84,145,224,289,577,770],0xab1a438692789478052138765467541236545421302310,[0x2636897453120,0x3509867543120,0x3298965743120,0x1bf8597642310,0x1d25896742310,0x2676897452310,0x2b58694753210,0x3539867543210,0x3558965743210]⟩) (.leaf ⟨[15,50,84,97,145,194,280,416,548,769],0xba4992413878558031576427517623641302532410,[0x4697985643120,0x46a8967543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,224,289,784],0x52037b6494a70095a28314a62964ab939b362571958a81b70,[0xf89867543210,0x1009785643210,0x1158975643210,0x10d9768543201,0x11e9867543201,0x1249876543120,0x10d9785643120,0x11e8975643120,0x1329786543210,0x1369786542310,0x1419876543210,0x13b9768543210,0x1449867543210]⟩) (.leaf ⟨[15,49,82,100,148,321,386,546,641,772],0x413aa2896474566754987651231653252301003214,[0x44e8476953120,0x44e4879653102,0x44e6958473102,0x44e7486593210,0x44e9654873120,0x44e5694783210]⟩)) (.leaf ⟨[15,50,81,148,224,280,289,580,642],0x3a120a98587946865217635476273546541213403210,[0x38e9685743201,0x3db6978542103]⟩)) (.node (.leaf ⟨[15,50,148,200,289,336,529,608],0x215b93a06a993764728465487135876352164543021210,[0x2ec9658743201,0x2926958743201,0x2cd6598743210,0x2ee6598743120,0x3196598741320,0x31d9768543210]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292,769],0x4a54a173293638593641287658725761565012420013,[0x3619846753201,0x3619864573021,0x36c9876543210,0x3ab9856743210,0x3ab9865473120,0x4099876543210]⟩))) (.node (.node (.leaf ⟨[15,81,98,148,161,274,536,800],0x2a58b984a1670938571237563716456435465204112230,[0x1d36958743201,0x21c9685743102,0x2396985743012,0x2248965741320,0x2219685741302,0x2449658741320,0x2589865743210,0x2598965743210]⟩) (.leaf ⟨[15,81,98,148,168,274,289,560,704],0x14a205a98087569432764587615375146325304312210,[0x3ec9786543201,0x42b9687543210,0x3ec9786452310,0x42b9687452301]⟩)) (.node (.leaf ⟨[15,50,88,148,193,273,292,545,578],0x9aa95842638441766547360151705263552132103204,[0x35c9657843201,0x3699867541230,0x3889658742130,0x3977965841320,0x3ab7698541320,0x3ac9876543120]⟩) (.leaf ⟨[15,50,84,97,145,168,280,322,548,704],0x4a218937a958617584653654723565241003203241,[0x4629786543210,0x45e9867542031]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,280,896],0x3122aa9503870894665894736587651271465246530121430,[0x859865743201,0x929685743201,0x9d9875643210,0x859867543021,0x929687543021,0x9d9876543120,0x919867540321,0xb59876541320,0x919865740231,0xb59875641230]⟩) (.leaf ⟨[15,50,88,145,164,289,324,577,642,784],0x42a39571a681757968543237652654541032042031,[0x4655978462310,0x4719548761230]⟩)) (.leaf ⟨[15,56,81,146,161,290,324,532,608],0x2aa34918059684657327654482517537615031234210,[0x3a27698453120,0x3be9876540321,0x3d49768542301,0x3c77968541320,0x3db7698540123,0x3de9876543210]⟩)) (.node (.leaf ⟨[15,52,97,162,208,273,530,832],0x3bbaa25889980457218763547362451654654112303210,[0x2a07968543210,0x2d79768543021,0x2c27968543102,0x2499687453210,0x24a6987453201,0x3109768543210,0x30d7968543201]⟩) (.leaf ⟨[15,50,84,104,145,289,386,577,644],0x245ba0899814748537641376256053062551133200214,[0x36e9687541320,0x36e6985741230,0x4419758643210,0x4179857643210]⟩))) (.node (.node (.leaf ⟨[15,56,82,97,145,292,386,532],0xa4023991879643583635714762587506254061520142103,[0x1cc8697543120,0x1ba7986543201,0x1a39875643021,0x1e09865741320,0x2199785640321,0x2047985641230,0x22a7958641230,0x2348697541032,0x23a9867543120,0x23b9876543210,0x23c9786543120]⟩) (.leaf ⟨[15,50,100,161,208,280,321,529,642],0x12ba0935895748668317645276415563245431202310,[0x4169658743120,0x41d7698543210,0x3856978452310,0x4167984652310,0x41e9786453210]⟩)) (.node (.leaf ⟨[15,56,82,100,145,162,276,289,577],0x231ba9948089464876541726537061065253013322104,[0x35e9687453210,0x35e9867543120,0x3639876452310,0x3639786542130,0x36c9768543210,0x3709876453210,0x3709786543120,0x3789876543210,0x3799876543210]⟩) (.leaf ⟨[15,49,82,100,148,162,280,321,552,641],0x3a598a179843823635246547617624150120520143,[0x4679876543201,0x4539867543021,0x44f9876541320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,321,392,529],0x3b4a9138b847a26739536810654271654765042542210013,[0x16f9854763210,0x16b6895743210,0x15b6958743210,0x17e6597843210,0x16f9587463120,0x16b6987543120,0x17e6958743120,0x15b6597843120,0x1569875461320,0x1736987451320,0x1736894751230,0x1947986543210,0x1959687543210,0x1959865743120]⟩) (.leaf ⟨[15,52,82,152,162,193,289,324,529,608,776],0x4a29b376a5988253165673576545402113014302,[0x4868946753120]⟩)) (.leaf ⟨[15,52,81,98,161,200,274,656,769],0x4a19387b296a18594237465872345763565012024301,[0x3a69784653120,0x3ad8974653120,0x3f19857643120,0x37a9786452310,0x3a18976451320]⟩)) (.node (.leaf ⟨[15,52,82,145,162,289,324,577],0xb147a950833862735937481207465465102656502142103,[0x32d9587463210,0x32c8957643120,0x1a69587643120,0x1c47986543210,0x1a19785463120,0x1b98976453210,0x1bb9864753210,0x3379768453210,0x3389876543210,0x3399785643120,0x2639785643120,0x33a9876543210]⟩) (.leaf ⟨[15,56,82,100,148,162,193,273,545,832],0x234ba09815890685717652471536324460123542130,[0x45c9857643210,0x45c8957463120]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,296,642,784],0x34ba928819707965471384652873655643652101234210,[0x25d8965743021,0x2749785643021,0x26f7985643021,0x2829758643021,0x2858965742310,0x2887985642310,0x2929876543210]⟩) (.leaf ⟨[15,49,98,148,193,274,296,592,896],0x342a09a58609858427361561754215647653104223310,[0x3e69786453102,0x4019685743102]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,196,276,776],0xa20953197794343868736425587116500264120542103,[0x3649876543021]⟩) (.leaf ⟨[15,52,97,152,162,273,324,530,584,896],0x2aa194836597675038546235172546510144332210,[0x46e9687540231]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,97,208,273,641],0x208b029541ba8a39766758176354239b1765476352454130210,[0x549685743210,0x5c7984653210,0x5c9658743210,0x5d7698543210,0x376987543210,0x669867453210,0x619687453210,0x676987453210,0x699784653210,0x6b7984653210,0x6b9658743120,0x6c7698543210,0x376987542310,0x669867452310,0x619687452310,0x676987452310,0x699784652310,0x6b7984652310,0x6b9658741320,0x6c7698542310,0x6d9768543210,0x6e8697543210,0x6f9875643210]⟩) (.leaf ⟨[15,52,82,162,193,273,352,545,656,776],0x657b015848202238437b59b41767ab23160a59b9180,[0x4797985643120,0x4799758463120]⟩)) (.leaf ⟨[15,56,82,97,162,196,273,532,776],0x23a04a178496798465748523735160521605123032104,[0x3978975643210,0x3689786543021]⟩)) (.node (.leaf ⟨[15,49,82,148,224,290,577,784],0x89221a018694058431b69354a74b581563b37650aa791b0,[0x2b09857643210,0x2b08956743201,0x2d67986543210,0x2d69785643201,0x2e77896452310,0x2e78794652301,0x2f59867543201,0x2f58965743210]⟩) (.leaf ⟨[15,50,84,104,145,289,448,672,784],0x253a0950a884693176454812657625341765401322310,[0x4289876543210,0x4047986543201]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,290,388,536],0xa1028734949837963553681465072516542076520112043,[0x1b98697543210,0x1c47968543201,0x1c97985643021,0x1f39867453210,0x1fe9875643210,0x2199786543201,0x21a9867543210,0x21b9876543210,0x21c9786543201]⟩) (.leaf ⟨[15,52,88,97,145,290,448,642,784],0x10a4958257a0469682163573654137656452320113420,[0x3fd7984653120,0x3c29857461320,0x3de6987450321]⟩)) (.node (.leaf ⟨[15,50,148,193,289,328,529,608],0x129a8a9454863785062176543761547654325403321210,[0x3469548763210,0x3426958743210,0x32b5497682310,0x3535497682130,0x2a49857461320,0x34a6948751230,0x3589768543210]⟩) (.leaf ⟨[15,52,82,97,162,196,280,385,529,800],0xa59482613877a59038146527436125460312532410,[0x46e8975643120,0x46f9847653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,193,290,642,769],0x12bba7933850a364797356028716548076541245541022103,[0x1607946853210,0x1608597643210,0x1615897643210,0x1609785463210,0x1619758463210,0x1604679583210,0x1618564973210,0x1605864973210,0x1606458793210,0x1607946852310,0x1608597642310,0x1615897642310,0x1609785462310,0x1619758462310,0x1604679582310,0x1618564972310,0x1605864972310,0x1606458792310,0x1629568743210,0x1626895473210]⟩) (.leaf ⟨[15,56,81,100,148,162,274,289,578,641,776],0x3ab92844756a4695481537652635201231031024,[0x4829875642310,0x4869876543210]⟩)) (.leaf ⟨[15,84,97,145,162,280,292,530,704],0x2a10389a6847407596182365375476526541032412310,[0x3b27598643120,0x39f9685743201,0x3eb7968542310]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,548,769],0x14b3aa05879643937283682706145672506155420114203,[0x31f9854763021,0x1b09876543210,0x1bd5789643120,0x1bd7598463120,0x3229854763210,0x3279584763210,0x3286984573210,0x3289648753210,0x3275948673210,0x3299756843210,0x3297965483210]⟩) (.leaf ⟨[15,52,81,146,224,289,328,641,770],0x13ba4579842988165327654675423765454200313201,[0x4235694873120,0x39c9547863120,0x39d5679842310,0x4255789461320]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,290,644,784],0x24b9a343a9708176759281765448526735165301224130,[0x2619785643012,0x2009867453210,0x21f6987453210,0x2739875643210,0x2749786543201,0x2757985643120,0x2769768543201,0x2779876543210]⟩) (.leaf ⟨[15,52,98,161,208,273,324,530,648],0x1aa28396485916457837654743526546542200310321,[0x40a7985643210,0x40d9758643201,0x3d29687453120,0x4338697543210]⟩)) (.node (.leaf ⟨[15,50,84,152,161,273,352,577,896],0x4a19a887634965091852623764576135452230413120,[0x37e9865743210,0x3b38976543120,0x3a48976541320]⟩) (.leaf ⟨[15,49,82,148,162,280,321,548,584,896],0x4a29a1985836057632651654753164520123443210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,392,784],0xa2243a751986958707983476548165267534216350124310,[0xcf9865743201,0xd99685743201,0xda8975643210,0xe38957643201,0xcf9867543021,0xd99687543021,0xda8976543120,0xe38956743021,0xeb8976541320,0xeb8975641230,0xef9867543210,0xef9865743120]⟩) (.leaf ⟨[15,49,88,162,193,292,322,400,532,608],0x5977041326a4602b93a8221b88b5438120a5399a7b0,[0x47b8495673210,0x4808945672310,0x4818796541230]⟩)) (.leaf ⟨[15,50,81,152,224,276,289,578,644],0x1a218a96587943865734526376565344265200410321,[0x3a19658743201,0x3e26987540312,0x3d29685740321,0x3e56589740231]⟩)) (.node (.leaf ⟨[15,81,98,148,161,280,560,770],0x4ba21a9889307986572176547365413654652410332210,[0x2d89678453021,0x2889685743021,0x2f27985643021,0x2789865741320,0x2fd6895740321,0x30b7958641320,0x3189765843210,0x3198976543210]⟩) (.leaf ⟨[15,49,82,100,148,162,321,641,776],0x4ba916373950823678432547161065072456012524103,[0x3649854763210]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,274,546,896],0x34bb12a09837a0749651826357264518765643501212430,[0x1ab9875642301,0x1ef9875643120,0x20d9785643021,0x2247986543021,0x1ea9867541320,0x20a8697450312]⟩) (.leaf ⟨[15,52,88,162,193,273,322,545,656],0x14a098376287b056a4926154862345731565034212310,[0x3b17985643120,0x3f19647853120,0x41d9786543120,0x3a09687451320,0x3ed9647851320,0x4259785641320]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,704,769],0x23a09148a859073856534761715623672446102532140,[0x36f9785643120,0x3899758643120,0x38d8967452310]⟩) (.leaf ⟨[15,52,81,98,146,161,280,324,552,704],0xa520949818430776863451572416527360132532140,[0x4699786453120,0x4609786543102]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,273,641,770],0x342ba197789039763465304865180726526545110422103,[0x19f9865743210,0x1a49867543120,0x1af9687543120,0x1b96987543120,0x1c67658943120,0x1c99687541320,0x1ca6978541320,0x1cb9685741320,0x1cc6985741320,0x1cd9768542310,0x1ce9765843210]⟩) (.leaf ⟨[15,112,145,162,196,274,292,321,532,545,578],0x3bba6a3548998672198765476455402110221033,[0x4879548763210,0x4874957683210,0x4875496873210,0x4887658943210]⟩)) (.leaf ⟨[15,52,82,97,168,273,386,580,656],0x2410a8395876a07594836415752467531625031324210,[0x3857986453102,0x3cd9684752310,0x3fb8795643210,0x3fc9786543120]⟩)) (.node (.leaf ⟨[15,50,81,148,161,322,608,769],0x4b3a1980b56a3427689127346582761576355410224310,[0x3317948653210,0x2639587463210,0x1c79586742310,0x1cd6987542310,0x29d9587462310,0x2ab9854762310,0x3499658743210,0x34a7958643210]⟩) (.leaf ⟨[15,56,82,97,148,162,273,324,641,776],0xba3992461478476485136557127635252001133204,[0x4518976453120,0x44d9865741320]⟩))) (.node (.node (.leaf ⟨[15,50,100,152,193,289,336,529],0xb0a1793984a269057658316542175647623545430212310,[0x29b7984653210,0x29c9758642310,0x2678967542310,0x2a59786543210,0x2b49768543120,0x2b58967543120,0x2b69786543120,0x1be7986451320,0x2a27985641320,0x2ad9786541320,0x2b79876453210,0x2b89876542310]⟩) (.leaf ⟨[15,50,84,145,224,289,328,642,784],0xab065120479841597138943b42752618932a85b76b1a0,[0x4269785643210,0x4337968543120,0x4319648753120,0x4396789452310]⟩)) (.node (.leaf ⟨[15,52,81,98,152,161,274,580,800],0x2ab4a183938759175387654425676456532100022431,[0x3738967543201,0x3a89867543021,0x3c59785643201,0x3c89875643210]⟩) (.leaf ⟨[15,52,81,98,146,289,392,580,672,784],0xbaa948128654719387653745264565233102003421,[]⟩)))))))

private def subTree_6 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,280,545],0x31aa02823995814648175160657232973657845604765040321,[0x199658742130,0x1e9865743201,0x1e9685742301,0x267985643210,0x219658743201,0x277968543201,0x277698542301,0x1c9876543021,0x209678543021,0x1f9685742031,0x277985643120,0x287698543120,0x1c9786540321,0x209768540321,0x1f9865740231,0x277895641320,0x287968541320,0x299876543210,0x299786542310,0x2a9768543210,0x2b9765842130,0x2c8976543210,0x2c8796542310,0x2d8769543210]⟩) (.leaf ⟨[15,81,100,152,162,304,322,385,530,545],0x2a384b98a264977661375483765445540110230132,[0x4577948653210,0x4767598463210,0x4577984562301,0x4768479652310,0x4789874653210]⟩)) (.leaf ⟨[15,52,81,98,152,161,274,704,772],0x1230a897a849085576347651725365414652103322140,[0x3c49678541302,0x3d18967451320,0x3ca9785641302]⟩)) (.node (.leaf ⟨[15,81,98,146,164,280,289,560],0x3bb192a58a940798871376547265345614652403213210,[0x29b9867453210,0x29b9687542301,0x26d9786453210,0x2d29876453201,0x2d89687453210,0x26d9876542301,0x2d29786542310,0x2d89867542301,0x2e09876543210,0x2e19876453201,0x2e19786542310,0x2e29678452310]⟩) (.leaf ⟨[15,50,81,148,224,289,328,642,784],0x68073b269561470831a7645b41282a474725918a0a1b0,[0x42c7968543021,0x43b8965743021,0x43b7698452310]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,98,152,161,274,580],0x139a4a2972853698257284736541657564365100011432,[0x1c99876543210,0x1a38967543201,0x1c29867543021,0x1f29786542310,0x1f38976451230,0x1f39785641302,0x1f49876543201,0x1f59876543210,0x1f69875643210,0x1f79876543210]⟩) (.leaf ⟨[15,56,81,100,148,162,274,289,448,578,641,776],0x1436495798070b2b21aa618375a5b809a67b140,[]⟩)) (.leaf ⟨[15,49,82,152,164,193,290,324,784],0x1ba290876a35406797821465743565413625013423210,[0x37b9847653201,0x3b79875461320,0x3da9867453201,0x3d99864753210,0x4019875463210]⟩)) (.node (.leaf ⟨[15,50,161,194,276,321,529,608],0x1aa9598404273686572183765437615465245403123210,[0x3316598743210,0x3505947683210,0x1d19785642310,0x1c09857642310,0x2ac9587462310,0x3499547862310,0x3526947582310,0x3546598743210,0x3569876543210]⟩) (.leaf ⟨[15,49,82,100,152,162,193,276,296,769],0x219a3496a983837583654247617654120125200143,[0x44c9867543021,0x44c9876450321]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,97,145,336,416,532],0x1025b3a099a85397678341726528764574681346521403120,[0xf97698543210,0x1019865743210,0x10f7985643210,0xe67958643201,0x11f7698543201,0x10e9865743120,0x12c6978543210,0x1379875642310,0x13d7985643210,0x13f7968543210,0x1457698543210,0x1478976543210]⟩) (.leaf ⟨[15,49,82,100,148,290,385,577,642,776],0x4aa993146582547864218765672156353102003214,[0x4529857463201,0x4528954763210]⟩)) (.leaf ⟨[15,49,82,152,224,276,385,546,580],0x429301a8a95847586217645375265147653132403210,[0x3c19678540321,0x3cf9675840231,0x3dc6579840231]⟩)) (.node (.leaf ⟨[15,50,148,193,296,336,529,608],0x1bba45208a998785317654276145765342635432021310,[0x30d9658743201,0x2806958743201,0x3076598742301,0x2f66598743021,0x3126958741230,0x31d9857643120]⟩) (.leaf ⟨[15,50,84,161,194,273,296,577,896],0x2a31b9487a5609746127365835642761554034221130,[0x3af7896453120,0x36f9857642310,0x3ac7896541320]⟩))) (.node (.node (.leaf ⟨[15,52,88,161,194,273,352,530],0x10259a9034ba97486578371653862542763461540312210,[0x1be7985642310,0x2257985643012,0x24d9658743120,0x2578957643201,0x2358597643021,0x23a7986540321,0x2549657840321,0x24f8956742301,0x2368596740321,0x25a9876543210]⟩) (.leaf ⟨[15,49,82,100,162,193,280,656,772],0xb3a039281947805678457163543661252764102542310,[0x3c18976452301,0x3c18974652310]⟩)) (.node (.leaf ⟨[15,56,81,98,161,196,274,532,769],0x3aa99184627343675838421652765764515012021403,[0x3918976543201,0x35b8796543120,0x3a58695742310,0x3a77895641320,0x3a99876542310,0x3ab8976542130]⟩) (.leaf ⟨[15,52,88,97,145,162,274,324,552,896],0x3a29a4187651695683457253674546251003203241,[0x45d7894562301]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,193,276,536],0x540a12728363989a762295847605386451173506541010432,[0x787695843210,0x787698543201,0x939876543210,0xaa6987543201,0xaa6985743210,0xbb8957643210,0x938976542310,0xaa9687542301,0xaa9685742310,0xbb9857642310,0xbc9876543210,0xbc8976542310,0xbd9876543201,0xbd9875643210,0xbe9857643210]⟩) (.leaf ⟨[15,52,82,168,193,273,352,545,656,770],0x327684237040bb9158264861b93a413515691ab7850,[0x4796894753120,0x47c8759463120,0x47b6984752310]⟩)) (.leaf ⟨[15,56,82,97,145,290,388,532,704],0x2a39458a479186850127635472563547615031223140,[0x3a38697543210,0x3d49785640321,0x3dc9687542301]⟩)) (.node (.leaf ⟨[15,52,97,145,162,280,322,592],0x329b4b1908a5a986781476356753242365461501243210,[0x2b59587642310,0x2699874653120,0x2849758643021,0x2ef9867543120,0x3009687543120,0x23a9876451320,0x26d9864751320,0x2f99867542310,0x2909786453210,0x3119876543210]⟩) (.leaf ⟨[15,56,82,164,193,273,386,545,580],0x24a910a97384847657647316256053065215233201104,[0x3849574862310,0x3845947682130,0x4428754963210,0x4168957643120,0x4169875463210]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,161,280,352,578],0x1025a49037a968497586374514863252765365110221430,[0x1cd9687542310,0x1cf9658743201,0x21a8976543120,0x2359786543210,0x2378976541320,0x20c9865741320,0x23b8957642310,0x23d9876543210]⟩) (.leaf ⟨[15,49,84,104,162,274,385,577,656],0x21a094a54876905683647125376542763551023213140,[0x3899687453120,0x38f7986453120,0x4108596743120,0x41d8596742310,0x41f9786543210]⟩)) (.node (.leaf ⟨[15,56,82,97,148,162,273,324,641],0x1ba098934824774654852017656720563135032211034,[0x3609876543210,0x35b8976453120,0x3639865741320,0x3719875643210,0x3679758641320,0x3759876543210,0x37a9876543210]⟩) (.leaf ⟨[15,49,84,98,146,164,280,321,641,800],0xba4982798601367571345634265641250132532140,[0x45c9864753210,0x46e9874653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,145,224,289,577],0xb0aa044921358936865721837654187564723654541203210,[0xf19784653210,0x15c9867543210,0x17f8965743210,0x1859876543210,0xf17986453120,0x17f9867543120,0x15c8965743120,0x1858975643120,0x799786543210,0x797985643120,0xf57986453210,0xf59784653120,0x1929867543210,0x1928965743120,0x1949876543210,0xf89876543210,0x1969876543210]⟩) (.leaf ⟨[15,52,82,152,162,193,289,324,529,608,896],0x932aa91871875328765465365245414003204321,[]⟩)) (.leaf ⟨[15,49,84,98,168,274,385,577,656],0x5a13894a957216776382465874635623545102004231,[0x3a69687453210,0x38c7986453120,0x3f28695743210,0x37b9684752310,0x3f38596742310,0x3f49786453210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,641,772],0x24b3aa97985031375743680241765564201656510224103,[0x31f9875643120,0x1bc9687543120,0x1c56978543120,0x1a49867453210,0x1b86897453120,0x33b9875643210,0x33c9785463210,0x33d7984563210,0x33e9758643210,0x33f9876543210]⟩) (.leaf ⟨[15,50,84,104,145,164,280,321,545,578],0x4aa389217894784546215617353625650210033214,[0x4509785642310,0x4507894563120,0x4508976451230,0x45d9876543210]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,161,322,608,784],0x3a59a38075614797821473654876252645615320121430,[0x2688957643201,0x2719786543201,0x2899786452301,0x28e9864752310,0x2919658743210,0x2928957643210]⟩) (.leaf ⟨[15,49,88,162,193,274,324,548,656],0x3bba8294186a16597827564735456246543102003321,[0x4239586743210,0x3b18975643201,0x3d69687450312,0x42d9756840321,0x4389685740312]⟩)) (.node (.leaf ⟨[15,56,82,97,145,162,276,580,776],0x235ba1980986386435377425476160240165102542103,[0x37f9875640321,0x3c19875643210]⟩) (.leaf ⟨[15,52,81,152,161,290,324,530,608,896],0xa3ba91497841853287657543675226542100304321,[0x4669876543201]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,448,769],0x32251a4498b867597036a19876458376512476542354103210,[0x5d5894763210,0x5d5849673210,0x619857643120,0x679587643120,0x686987543210,0x619875463120,0x679578463120,0x686978453210,0x6c5894763120,0x6c5849673120,0x619857641320,0x679587641320,0x686987542310,0x619875461320,0x679578461320,0x686978452310,0x6c5894761320,0x6c5849671320,0x6f7958643210,0x6f7985463210]⟩) (.leaf ⟨[15,88,98,148,161,304,321,386,529,548],0x3a09218a70965485774263561541653253443012210,[0x46a7948652130,0x47d9578463210,0x47e9874653210]⟩)) (.leaf ⟨[15,49,82,148,162,280,321,548,584],0x24a917a96083458467456512306507251635012332104,[0x3987958643120,0x3987596841302,0x3d59876543210]⟩)) (.node (.leaf ⟨[15,49,146,193,290,336,532,608],0x1bba6a3543971887928376542876545634654220100231,[0x2b16598743210,0x26c8967543210,0x2d79658743201,0x27d9867452310,0x2f39658742301,0x2f46958743210,0x2f67598643201,0x2f79768543210]⟩) (.leaf ⟨[15,52,97,145,194,290,336,536,896],0x1023aa995850764827651486153473656452430121320,[0x4328974653120,0x3d09867452310]⟩))) (.node (.node (.leaf ⟨[15,50,81,100,152,289,386,532],0xa4013992889673583637524765006457152651420211043,[0x1c57968543210,0x1af7985643102,0x2037896452031,0x21d9786541320,0x1ff7985642031,0x21e9687543210,0x21f9867543120,0x2209876543021,0x2219786543120]⟩) (.leaf ⟨[15,50,81,100,161,280,448,656,800],0xba9489582474673071652106751327650653130223104,[0x3fe7984563210,0x4049875641320]⟩)) (.node (.leaf ⟨[15,50,84,145,224,289,577,896],0x13002ba6859574968238714657653248716535442103120,[0x2a09784653210,0x2a07986453120,0x1d59786543210,0x1d57985643120,0x2b87986452310,0x2b89784652130]⟩) (.leaf ⟨[15,56,81,98,146,196,276,289,641,776],0xbaa291439468465485736557311625251030230124,[0x4529876543021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,289,641],0x91a203a495298638527624814730654376510765650114302,[0x1609876543210,0x1638965743210,0x14f9785463120,0x1647984653210,0x1659867543210,0x1669876543210,0x769687543210,0x748976543210,0x719867453210,0x737986453210,0x1679874653210,0x1689786453210,0x1698975643210,0x16a9867543210,0x16b9876543210,0xd19876543210,0x16c9876543210,0x16d9876453210]⟩) (.leaf ⟨[15,50,81,100,152,161,276,386,552,578,769],0x3ab9a47427698487421657652655321001133024,[0x4847958463102,0x4849785641302]⟩)) (.leaf ⟨[15,81,98,152,161,274,292,532,704],0x13b028a47ba4906895731654285367514625041332210,[0x39d7589643120,0x3eb7968451230,0x3d69685741302,0x3dc7589641023]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,386,577],0x132ba9098a4379843736587502440716526156504211203,[0x1a29867453120,0x1a87896453120,0x3259876543210,0x3289786453210,0x1a29687541320,0x1a87986541320,0x3289876542310,0x3259786452310,0x2a49786543210,0x2a49876452310]⟩) (.leaf ⟨[15,50,161,194,276,321,529,608,896],0x362a09a17856097471832645287653461554403213120,[0x3b39785642310,0x3a49658742310,0x4249587462310]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,161,200,274,656],0x3a20134b95a988057982476357645321765651402124310,[0x2659876543210,0x1dc9874653120,0x1f68974653120,0x26d9857643120,0x2749876543210,0x1fc9876452310,0x2018976451320,0x2789875642310,0x2799876543210,0x27a9875643210]⟩) (.leaf ⟨[15,49,82,164,193,276,352,546,656],0x98a183b6723651a267b495834b5774b8351a09094a1b0,[0x4228796543210,0x40b9867453201,0x40b8976543021,0x4318976543210,0x4319867453120,0x4339876543102]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,196,280,552],0x46aa38201759329248627534017538501746016541032,[0x37f9876543210,0x37f9867543201,0x3809876543021,0x3b49876543210,0x3b48967453210]⟩) (.leaf ⟨[15,52,81,98,161,200,274,388,536,800],0xba1983798472756042653465712565130324143210,[0x4709847653201,0x4628974653021]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,416,784],0x63ab5529a3628742289048176541763517046509531041032,[0xd09865743210,0xdc9785643201,0xdd7985643210,0xe68967543210,0xdb7986453120,0xe78957643120,0xec8976453210,0xe99875643120,0xed9785643120,0xee7985643120,0xef8967543210,0xf09876543210]⟩) (.leaf ⟨[15,81,104,146,161,276,290,560,580,896],0x1a59a5380792872137654615736564524201332410,[]⟩)) (.leaf ⟨[15,50,81,152,224,276,289,580,642],0x3a120498587a46975217645835276536541213403210,[0x3859685743201,0x3e46978540312,0x3c79685740231,0x3e36589740231]⟩)) (.node (.leaf ⟨[15,50,81,161,196,280,352,656],0x80b10a259962329634a3785716349597863a45287bab1a0,[0x2ba9786542310,0x2e78974653210,0x2e09748652310,0x3069786542310,0x2eb8967453120,0x3189785643120,0x30c9876541320,0x2fe9875641320]⟩) (.leaf ⟨[15,52,81,98,146,324,385,545,648],0x4a397a89235815373642487651754562165102004123,[0x4469784653210,0x3969586743120,0x3729685473120,0x3ef9876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,152,161,274,352,578],0x3029a41098847a985862173654736526534765110224310,[0x1d49587643210,0x1ee9865743021,0x20e9758643021,0x2268957643120,0x2459786543120,0x2258976541320,0x2469685742310,0x24b9876543210]⟩) (.leaf ⟨[15,52,98,161,208,280,321,529,642],0x1aa94483726915765837654372654265454030212301,[0x40d7984653120,0x4129658743120,0x3f37698543120,0x3a16978452310,0x40f7984652310,0x4269786453210]⟩)) (.node (.leaf ⟨[15,52,88,145,162,274,321,545,578],0x13aa08927449684656847625100763512553012130324,[0x35f9865743201,0x3819658743210,0x3907968543201,0x3917695843210,0x35f9687542310,0x3819567842301,0x3917968542301,0x3907695842310,0x3929876543210]⟩) (.leaf ⟨[15,52,82,97,145,162,280,324,552,896],0x1a3459280746a709574652861372656410132532140,[0x45c9875640321]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,88,97,145,162,274,769],0x14b2aa98337680937685304176576241560545201241203,[0x19f9876543201,0x1b19876543120,0x1a69785643120,0x1bc9876543120,0x1c19758643210,0x1c99867543210,0x1a59678542310,0x1ba9867542310,0x1c29758642310,0x1cb9867542310,0x1cf9876543210,0x1d09876543210]⟩) (.leaf ⟨[15,112,145,164,194,276,290,321,530,545,584],0x3bba6a3748998672176547654455401220112033,[0x4869548763210,0x4898659743210]⟩)) (.leaf ⟨[15,52,82,161,200,273,290,580,656],0x24aa01947095387685732654672551631654034312210,[0x3ed9658743021,0x3db7986451023,0x3fb9687543102]⟩)) (.node (.leaf ⟨[15,52,81,146,161,322,608,769],0x4a39b280785a4791768314726517653426356520114320,[0x2619854763120,0x33a9648753120,0x33f7948653120,0x1c89586742310,0x1ce6987543210,0x2b59587462310,0x2659854762310,0x3469647852310,0x3487948653210]⟩) (.leaf ⟨[15,56,84,98,146,161,321,388,529,776],0x3ab9285a7439374653816542657625540112041023,[0x4558967453120,0x44c9854761320,0x4659865743210]⟩))) (.node (.node (.leaf ⟨[15,50,81,104,148,289,641,784],0x3bba594218709367641276357841658723654501224310,[0x2648965743210,0x2a39786542310,0x2ae7985642310,0x29d9758643210,0x1d16987453120,0x2ab9786543120,0x2a67985643120,0x2b59758641230,0x2b99876543210]⟩) (.leaf ⟨[15,82,97,148,168,304,448,529,770],0x12b4a199a87955883765427654336546524033120021,[0x4326987543120,0x3f56975843120,0x3fc6984752310]⟩)) (.node (.leaf ⟨[15,49,84,98,152,193,274,416,548],0x219a3b89a98574176837465326565434652010022431,[0x3ad9876543210,0x3748957643201,0x3c39785642310,0x3c58974653120,0x3c79876543201,0x3c89876543210]⟩) (.leaf ⟨[15,49,82,100,148,290,448,577,672,784],0x4aa998857467219837651652531632653201003214,[]⟩)))))))

private def subTree_7 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224,280],0,[0x229685742310,0x299875643210,0x229658742130,0x299857643120,0x2b9876543210,0x229687542301,0x299876543201,0x229657842103,0x299856743102,0x2b9875643201,0x229678542031,0x299867543021,0x229675842013,0x299865743012,0x2b9857643021,0x2a9876540321,0x2a9875640312,0x2a9857640132,0x2e9876543210,0x2e9875643201,0x2e9857643021]⟩) (.leaf ⟨[15,52,81,146,200,289,322,546,641,784],0x4a29a8613691578732876576342565541020343201,[0x45b5974863201,0x45b9547863210]⟩)) (.leaf ⟨[15,56,81,98,146,164,276,289,448],0,[0x3789867543210,0x3789687453201,0x3789786543021,0x3c39876543210,0x3c39768543102,0x3c39678453120]⟩)) (.node (.leaf ⟨[15,49,84,104,162,193,274,656],0x31a093548a8652076978621354287657543615402214130,[0x2ab9875643210,0x1aa8974653201,0x1fb9876453120,0x20c8976453120,0x2ce9857643210,0x2d99875643210,0x26d9847652310,0x2e39876542310,0x28e9876543210,0x2939875643210]⟩) (.leaf ⟨[15,82,97,145,164,304,448,536,770],0x140a39a80978265824176537562465347615234012310,[0x43a6974853210]⟩))) (.node (.node (.node (.leaf ⟨[15,50,88,97,145,164,276,322],0,[0x1a69785643210,0x1c29876543201,0x1a19785643012,0x1d99786540312,0x1f39876543120,0x1f89758643210,0x1f99876543120,0x1fa9785643201,0x1fb9786543201,0x1fc9875643210,0x1fd9876543120]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289,448,580,641,770],0x3bba94a9836785218765475665012321021043,[]⟩)) (.leaf ⟨[15,49,82,164,193,280,290,580,656],0xb42109a48097983657217645635435617652014332210,[0x3f38695743210,0x3b89875462310,0x3db8976453120]⟩)) (.node (.leaf ⟨[15,52,146,193,289,322,529,608],0x4a195a8749283676052187365437265465145403321210,[0x33a9547863210,0x33f6958743120,0x3295497683120,0x1be9875642310,0x1d39587642310,0x2b29857462310,0x3419547862310,0x3486958742310,0x3555497682310,0x3569657843210]⟩) (.leaf ⟨[15,49,82,100,152,162,276,321,552,641],0xa299818545476460734605207633156120332211054,[0x4689876543201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,97,148,336,416,529],0x10a493b39a487906758217635428765467415236542201130,[0x10e9875643201,0x1027985643210,0xe77968543201,0x1167698543201,0xdb6978543120,0x1107985643120,0x1207698543120,0xec6987542310,0x13c9875643210,0x1387985643210,0x1407968543210,0x1427698543210,0x1488976543210]⟩) (.leaf ⟨[15,49,84,164,194,274,321,546,641,776],0x1a39a2448794658546765132276563510322101304,[0x4519857643210,0x4518975463210]⟩)) (.leaf ⟨[15,50,84,152,161,273,352,578,896],0x3aa99258784675021736517456263454651120234310,[0x3e88976543021,0x3dd8976540321]⟩)) (.node (.leaf ⟨[15,50,97,145,276,448,592,672],0x23a096b8a49077581732564138765672453461540123210,[0x2bc8697543210,0x30a7698543201,0x3159678543210,0x31d8697543210]⟩) (.leaf ⟨[15,56,81,98,148,161,324,642,769],0x2aa19433947837678351287654751564265012200143,[0x3609876543201,0x3608967453021,0x3838945671320,0x3a98974561320,0x3a99847651230]⟩))) (.node (.node (.leaf ⟨[15,52,88,161,194,273,530,800],0x3b1520a74a0689437562951364837528765164502312410,[0x1bf6985742310,0x23b9685743021,0x2266985743012,0x24e9658743120,0x2556958743021,0x2569658741320,0x24f6958740321]⟩) (.leaf ⟨[15,49,82,162,193,280,292,580,656],0x13ab04a26098486795247165875476516325012343210,[0x41d8695743210,0x41b9687543201,0x3b59875462310,0x3e48976452301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,280,385,545,704],0x14a098a39277064685246715873165562435012313420,[0x3929687543210,0x3a89685743120,0x3ac9678543210,0x36a9867452310]⟩) (.leaf ⟨[15,50,84,97,152,194,273,416,548,776],0xa13a49682759817574652365563465422010033421,[0x4638957643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,84,162,193,274,536],0x302ba35897298494127652170356817645765340654110032,[0x756597842310,0x776985743201,0x959687543012,0xa46987543021,0xbf9758643210,0xc08956743120,0xac8596743012,0x978976541320,0x969687542301,0xab9685742310,0xc09758642301,0xc19876543210,0xc28976543210,0xc39876543201,0xc49875643210,0xc59857643210]⟩) (.leaf ⟨[15,49,82,162,276,352,385,552,577,656],0xb72b3a38526a56745968386b47125a490a110947b0,[0x4787698543210,0x4799854763210,0x4798945672310]⟩)) (.leaf ⟨[15,56,81,98,161,274,388,532,704],0x2430a8b9a841067975317625843565147652021332140,[0x3997598643210,0x3bd9785640312,0x3d57598641203,0x3de9687543201]⟩)) (.node (.leaf ⟨[15,52,81,98,152,289,642,784],0x3b21b489a570a963487346158275646735162501422310,[0x2859875643021,0x2c69785643120,0x2ef7985643021,0x2e49768543021,0x2426987450321,0x2e39785641320,0x2f87985640321,0x3129876543210]⟩) (.leaf ⟨[15,56,81,100,146,322,385,545,644],0x21a048a94376987487467061253652653051023211034,[0x3819576843021,0x3829854761320,0x3846984571230,0x4435976482130,0x41d8957643210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,642,800],0x425aa98786309178751385463476252645653101242130,[0x1d09685743201,0x1e19867543021,0x22d9658743021,0x1f59867541320,0x20d9865741320,0x23c7985641320,0x23e9865743210]⟩) (.leaf ⟨[15,49,98,164,208,274,321,536,641],0x2a180a45498937676817625376451654352133202140,[0x40f6984753120,0x41b6598743210,0x38c9687452310,0x40e9648752310,0x4209786453210]⟩)) (.node (.leaf ⟨[15,56,84,98,146,161,321,388,529],0x4aa38895982414765747160353615620525321013024,[0x3619875643210,0x35e8967453120,0x3639854762310,0x3698975642310,0x36d8957642310,0x3769876543210,0x37b9876543210,0x37c9865743210]⟩) (.leaf ⟨[15,49,82,100,152,162,276,385,552,577],0xba392487a743937653816574652645521001122043,[0x4569876543201,0x4507958462031,0x4509785640231]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,145,321,416,545],0x1a493a289845637850621987654376514765243542013210,[0x16c9865743210,0x1827985643210,0x15d7968543210,0x1867698543210,0x1807968543120,0x1878697543120,0x799587641320,0x7a6987542310,0xf49876452310,0x18c9865742130,0x1917985643120,0x1937968542310,0x1958697543210,0xf98697543210,0x1978976543210]⟩) (.leaf ⟨[15,50,81,100,148,161,280,322,552,642,769],0xa5493196802578565747060261213603142243105,[0x4829876541302]⟩)) (.leaf ⟨[15,50,84,168,193,273,322,545,656],0x3910a7a95285406786174365726145652354034212310,[0x3959687453120,0x3ed9756843120,0x3ef8695743210,0x3a27985641320,0x3f39786542310]⟩)) (.node (.leaf ⟨[15,49,82,100,152,162,321,641],0x312a099474a838953673571645008765156422501122043,[0x32e9876543210,0x1ae9876543210,0x1c28967543210,0x1bb9847563210,0x33b9876453210,0x1c29876452310,0x1ae8967452310,0x1bb8974652310,0x33b8967542310,0x2648967542310,0x2649876453210]⟩) (.leaf ⟨[15,56,82,100,145,162,276,321,392,545],0x32ba99144986784847265317656512530013322014,[0x4549678542310,0x4509867543021,0x4509785641230,0x45e9876543210]⟩))) (.node (.node (.leaf ⟨[15,49,84,146,193,290,608,784],0x4bba913759685064231487653872547653126502142130,[0x25e9867453021,0x2729657843021,0x2778956743120,0x27a9867452310,0x2909785643210,0x28a9658743201,0x28d8956743210]⟩) (.leaf ⟨[15,49,98,148,193,274,416,552,592],0x472a9b204b360895618a541b528356383784091796ab0,[0x4279687543210,0x4138957643201,0x42e9786453210,0x4399768543201,0x4319785462301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,280,448,772],0x43ba2193588974980765341527617656423102542130,[0x3c09876542310,0x3c19875642301,0x3c19857642310]⟩) (.leaf ⟨[15,56,81,148,161,290,324,530,608,896],0x4aa931587941568375642735765262542100304321,[0x4649876543201,0x4729875641230]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,97,176,336,385,529],0x32051a4650a987968a794761352821735461843762565324010,[0x6d9587463210,0x6f6978453210,0x6d9854763210,0x6f6794853210,0x6f6849753210,0x6f6487953210,0x6d9587463120,0x6f6978453120,0x6d9854763120,0x6f6794853120,0x6f6849753120,0x6f6487953120,0x6d9587461320,0x6f6978451320,0x6d9854761320,0x6f6794851320,0x6f6849751320,0x6f6487951320,0x707698543210,0x707965843210]⟩) (.leaf ⟨[15,49,82,148,200,290,321,548,641,784],0x5a19a2698637054684326571546315250423413210,[]⟩)) (.leaf ⟨[15,50,84,97,145,280,386,548,704],0x3a10a6499825076875247561754362351645021323140,[0x3999687543210,0x3b89867541320]⟩)) (.node (.leaf ⟨[15,49,84,104,162,321,400,530],0x103529ba579869047468471352863453765651220412130,[0x2a68976543210,0x1ee9786453021,0x2007986453012,0x2dc8976543102,0x2da8795643120,0x2f88976542301,0x2f98795641320,0x2fa8796543210,0x2949875643210]⟩) (.leaf ⟨[15,52,98,152,193,289,336,530,896],0x10a92a938640865783174524763576156524430312210,[0x42b7984653012,0x3de7986451302,0x4367984651302]⟩))) (.node (.node (.leaf ⟨[15,49,88,98,164,193,274,532],0x342a0914879a36897358371546226540765650112201043,[0x1c69875643210,0x1bb8976543201,0x1a19784653012,0x1d89786450312,0x1f37986450132,0x2199875642310,0x21d8975642130,0x2159875643201,0x2229876543102,0x2239875643210,0x2249876543210]⟩) (.leaf ⟨[15,52,97,162,208,273,322,530,641],0x132a9b98a85617476928763543765244554020313201,[0x4057984653210,0x4059658743210,0x3ee7698543210,0x3629687453201,0x3626978453210,0x4067984653210,0x4069658742310,0x4077698543210,0x4087698543210]⟩)) (.node (.leaf ⟨[15,50,84,145,289,448,577,672],0x1a693a2589377604219874653472658765134542013120,[0x3566798543210,0x3567695843120,0x1d59586741230,0x1d55987641320,0x2b39875461320,0x3588796543210,0x2bc8796543210]⟩) (.leaf ⟨[15,50,88,97,164,194,276,385,529,776],0x490317a2a9748547684026353602716165302312104,[0x4528974653021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,386,769],0xb1629a8590382829475726348507610173656345450131402,[0x1607984653210,0x14f9867453120,0x1659687453120,0x1667986453120,0x16e9857643210,0x749568742310,0x757986543210,0x1689857462310,0x16f9678452310,0x1707986453210,0x1719864753210,0x1729684753210,0x1737985643210,0x1749758643210,0x1759867543210,0x1769865743210]⟩) (.leaf ⟨[15,56,82,148,162,193,289,324,529,608,770],0x4a293857b7a69258374657135655412003104312,[0x4859647853210,0x4866958742310]⟩)) (.leaf ⟨[15,84,98,152,161,273,292,530,704],0xb18029398a47407956814635275476156325033412210,[0x3a09658743201,0x3eb6978541302,0x3d79685740132,0x3e37598641032]⟩)) (.node (.leaf ⟨[15,50,84,168,193,273,545,770],0x1a0928a5339856374783624706507164556214542101203,[0x1ad7589463210,0x3268759463210,0x3276859473210,0x1ad5798642310,0x3278695742310,0x3267895642310,0x2a57968542310,0x2a59786453210]⟩) (.leaf ⟨[15,49,82,162,321,400,608,641,772],0xb208912635a5704b46817a2397b8323162585a96b8710,[0x4119854763210,0x4265796842310,0x4267569482310,0x4159854762310]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,200,290,784],0x41ba94a389277890562386543274651765653102124310,[0x2649875643201,0x1dd9784653012,0x1f58974653120,0x26e9876543210,0x2739875643210,0x2239876452310,0x2799876453210]⟩) (.leaf ⟨[15,49,100,146,193,290,336,532,896],0x13ba8974941765892837654275465423654201003321,[0x40c8975643201,0x3d39867453210,0x3e67986453012,0x4328975643120]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,196,280,800],0xa92640138205748756398246571383751642016541320,[0x3b48974653102,0x3b48947653120]⟩) (.leaf ⟨[15,50,84,97,168,194,273,388,536,800],0x4a29a3781679857014653654752362150314423210,[0x4708957642310,0x45e9784650321]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,321,400,529],0x1082a9b34a958807636592187654376514762354543012210,[0xf19865743210,0xd16895743210,0xf27958643210,0xf37596843210,0xf19687543120,0xd16987543120,0xf37958643120,0xf27596843120,0xf49876543210,0xf59687542310,0xf66987543210,0xf59865742130,0xf66895743120,0xf77958643210,0xf77596843120,0xf87986543210,0xf99687543210,0xf99865743120]⟩) (.leaf ⟨[15,49,82,104,148,290,385,580,648,784],0xa2139a897558607421654752365165340412433210,[]⟩)) (.leaf ⟨[15,52,81,152,161,290,324,530,608],0x4b13a2196397a4785928765872556346534100204231,[0x3ae7698453210,0x37c9876543201,0x3b07968543021,0x3e28697543102,0x3e69876543210]⟩)) (.node (.leaf ⟨[15,82,97,145,164,304,448,536],0x1305b99280a5a9647861534287365734265641724013210,[0x2bb9876543210,0x2e18976453210,0x2898946753210,0x3079876543210,0x2e98964753120,0x3199867543120]⟩) (.leaf ⟨[15,52,82,97,145,200,290,388,769],0xba599342836345781631274654725761565012021403,[0x3919845763201,0x35d9864753021,0x3679578643120,0x39b9875643210,0x3a99876453210,0x3f19857463120]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,274,642,800],0x3a59284a17609378651287564723657435654101232410,[0x1ef9865743021,0x20f9685743021,0x2277985643021,0x2179658743021,0x1ed9867540321,0x2189658740321,0x24b9865742310]⟩) (.leaf ⟨[15,50,84,168,193,273,352,545,656],0x6374b983358824629a548a7584bb142575a0109b71a0,[0x4137985643210,0x4139758462310,0x41e9876543210,0x4199768453120,0x4269876543120,0x4197986541320,0x4268967451320]⟩)) (.node (.leaf ⟨[15,50,84,97,164,194,280,385,529],0x30aa48196823698535732574067015614246201521403,[0x3909875643210,0x3909876543120,0x3938976453120,0x3938974653210,0x3948957643210,0x3959876543120,0x3959875643210]⟩) (.leaf ⟨[15,50,81,100,152,161,194,276,296,832],0x1ba2908749350687574366541321646250135322140,[0x45c9867543021]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,88,97,146,290,385,529],0x103ba959492837846338520716567142576504520211403,[0x19f7985642301,0x1a79865743120,0x1bb9786543120,0x1b27986543120,0x1c48957643120,0x1ca9678543210,0x1a19867451320,0x1b06987541320,0x1c58957642310,0x1cc9687542310,0x1d19867543210,0x1d29876543210,0x1d39786543210]⟩) (.leaf ⟨[15,49,84,164,194,274,352,385,546,577,656],0x6b014387034a5298a65734792b3125918a5726ab0,[0x4889687543210,0x4899876543210]⟩)) (.leaf ⟨[15,52,82,97,145,290,448,644,784],0x439a84a9828705632187654754317656152021334210,[0x3d09857463210,0x3dd6987453210,0x3fc8975643210]⟩)) (.node (.leaf ⟨[15,49,82,148,290,385,548,577],0xb62a4395983242678726a1987654735465345410011032,[0x3327968543210,0x3329786543120,0x1cb9578643210,0x1cb5987643120,0x1cb7895463210,0x1cb8759463120,0x34b8965743210,0x34c8594763210,0x34c5849763120,0x34b6589473210,0x2aa7698543210,0x2aa9876453210]⟩) (.leaf ⟨[15,56,84,98,146,193,273,416,545,772],0x219a538a9748418632476547257653650312042301,[0x4619784651320,0x45f7984651320,0x4658967542310]⟩))) (.node (.node (.leaf ⟨[15,82,97,145,168,276,560,769],0x3bba219819846a37956273547864358726545401203201,[0x29b9687543210,0x2669658743210,0x2af6958742310,0x2659865743120,0x29e6895743120,0x2a76859742130,0x2b29685741320,0x2b66895741320,0x2ba9765843210,0x2bb8976542310]⟩) (.leaf ⟨[15,49,82,162,321,400,532,704,800],0x1a49a894817563298765427635475426354320100321,[0x3f67986543210,0x3fe9875462310]⟩)) (.node (.leaf ⟨[15,52,81,98,152,161,274,580,896],0x2ab9a318379164875348765425676456532100022431,[0x3c49786542310,0x3c68976451230,0x3c69785641302]⟩) (.leaf ⟨[15,81,98,152,161,196,274,292,560,776],0x5ba291763a80847913652835671546254013432210,[0x4639847653201]⟩)))))))

private def subTree_8 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,280,608],0x243012b0193b87a4767a5689512198645967543876325043210,[0x239865743210,0x239685742310,0x259658742130,0x2c8957643120,0x2c8597641320,0x239867543201,0x239687542301,0x259657842103,0x2c8956743102,0x2c8596741302,0x249687542031,0x249685742013,0x2d8597641032,0x249867540231,0x249865740213,0x2d8957640132,0x2e9768542130,0x2e9765842103,0x2f9876543210]⟩) (.leaf ⟨[15,52,81,146,224,289,322,546,641,784],0x863165b4a799ab9312a75b645a9127224784b50a180,[0x4777985643210,0x4778579463210,0x4787985643210,0x4788579463210]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,292,704],0x1230a9a45894908587321765476365417652013322140,[0x3799687543210,0x3b79786451302,0x3b79768541032,0x3c49678543102]⟩)) (.node (.leaf ⟨[15,50,97,148,194,273,296,592],0xa33185a409572967481276358726457615645304221130,[0x29d9857643210,0x2ae9687542301,0x2379786453120,0x2ce9784653210,0x2da9687543210,0x2e49867542301,0x2899876543201,0x2e59876543201]⟩) (.leaf ⟨[15,52,82,145,224,289,328,642,784],0x1a0b56294798a37336b8542b4a355426982a871701b90,[0x41e9785643210,0x4398965743012,0x42a9648753021,0x43c9768542310]⟩))) (.node (.node (.node (.leaf ⟨[15,52,88,97,145,162,274,580],0x103a299a848973587335674165260512745465021021043,[0x1bc9876543120,0x1ae9867543021,0x1f29786451320,0x1da8976451230,0x1fa9867542310,0x1fe8976542130,0x1ff9876543120,0x2009876543210,0x2019875643210,0x2029876543210]⟩) (.leaf ⟨[15,49,82,148,224,292,321,386,546,580,641,784],0x1a026b50b4773897563a494385291264a19a1b0,[]⟩)) (.leaf ⟨[15,50,88,97,164,273,386,580,656],0x13a028a99476807658736145475326456521013423210,[0x3ba9687451320,0x3cf7986450132,0x3ff9587642310,0x4029786453210]⟩)) (.node (.leaf ⟨[15,112,145,162,274,321,545,580],0x2ab109384a976877568275631437654216545413232100,[0x29a9587463210,0x33f9548763210,0x2ad5896742310,0x29e9587462310,0x2b68954672310,0x3429548762310,0x34a5947682310,0x3545496872310,0x3579658743210]⟩) (.leaf ⟨[15,50,81,100,152,194,276,289,641,776],0xa399885424716740465716310260265530123325014,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,82,97,145,276,416,560],0x3bba7a245960893852185736478164567235416540123210,[0xf98597643120,0x1168957643210,0x1208597643201,0xdc9865743120,0x1257985643120,0x11f8957643120,0x1289865742310,0x12d9685743210,0x1337985643210,0x1438957643210,0x1468597643120,0x1479875643210,0x1489785643210]⟩) (.leaf ⟨[15,49,82,148,292,321,386,546,580,641],0x286790b80564a393052572b418a1b63941475a698b0,[0x4589476853210,0x4585987643210,0x4587895463210,0x4586749583210,0x4588654973210,0x4584568793210,0x4755698743210,0x4758965473210]⟩)) (.leaf ⟨[15,52,88,146,161,273,352,578,896],0xb43a89480729805651742632176567351654021231340,[0x3d09865743021,0x3e98976540321]⟩)) (.node (.leaf ⟨[15,50,97,148,273,448,592,672],0x4ba259a897805621786354136754372654651430132210,[0x2f77598643210,0x2819678543120,0x30a8597643120,0x2969687542310,0x31c8697543210]⟩) (.leaf ⟨[15,50,81,100,152,289,448,641,770],0x2a59a493518766704314765826315765245130224130,[0x3859587643120,0x3aa6978543120,0x3aa5897462310,0x41d5894671320]⟩))) (.node (.node (.leaf ⟨[15,84,97,152,162,273,530,800],0x37ba295791640435871285768412657635654302114230,[0x1c06958742310,0x1c09685743201,0x23c9658743012,0x2276958743102,0x2279685741320,0x23c6985740321,0x25a9865743210,0x25a8956742301]⟩) (.leaf ⟨[15,50,81,161,194,276,296,608,656],0x43a094107b2358a695236487165421767365501242130,[0x41c9687543210,0x41f9687543201]⟩)) (.node (.leaf ⟨[15,52,81,98,152,274,385,545,704],0x12a09434a879067657836514475263761552031322410,[0x3a69685743120,0x3aa9678543210,0x36b9687542310,0x3899685742310,0x3999578642310]⟩) (.leaf ⟨[15,49,84,98,152,193,274,416,548,832],0x3aa998647845642187651365725165231020033214,[0x4648957643201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,88,161,194,273,530],0x30b1a948726287b7243256a43056961534816570654301102,[0x736985742310,0x739687543201,0xa59685743021,0x986985743012,0xbb9658743120,0xc06958743012,0xa36598743021,0x989687540321,0xa56987540312,0xc09657840321,0xbb6957841302,0xa35697840312,0xc69876543210,0xc68975642301,0xc79876543210,0xc78975642301,0xc89857643210]⟩) (.leaf ⟨[15,50,84,104,145,289,448,577,672,784],0x2a0319a756908837426461735172654545430211230,[]⟩)) (.leaf ⟨[15,52,82,97,145,280,416,546,704],0x2baa96489348465430176571236507521650031232104,[0x3a48697543210,0x3c89786543021,0x3dd8697543201]⟩)) (.node (.leaf ⟨[15,50,81,100,161,280,448,656],0x32b0a3a4798507648916753821765674532165401224310,[0x2b99786542310,0x27d8974653210,0x3019786542310,0x3129786543120,0x2498976451320,0x2fa9875641320,0x2969876543210]⟩) (.leaf ⟨[15,50,88,100,145,289,386,577,644],0x1aa38293467487397358241655624716565024011023,[0x35c9687543120,0x36d9857461320,0x3727985461230,0x4445974682130,0x41b9876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,146,161,280,352,578],0x102ba380965979486577341653864522753465110224310,[0x1ce9687543210,0x1e29865743021,0x2059758643021,0x21b8957643120,0x2369786543120,0x23a8976541320,0x1f69865741320,0x2388957642310,0x23e9876543210]⟩) (.leaf ⟨[15,50,81,148,224,289,322,641,784],0x860b15a232a053a79b278413437698241676895a71b90,[0x4117968543120,0x4189875643210,0x41e7968543210,0x4209785643210,0x4199647853210]⟩)) (.node (.leaf ⟨[15,52,88,98,146,193,273,545,772],0x2a09a4187836474565946810531725065235321031204,[0x3649867542310,0x3689786451320,0x36e9865742310,0x3728975642310,0x37d9876543210]⟩) (.leaf ⟨[15,49,88,98,146,164,276,321,641,800],0x4a39a1518649287524876576256534531020320341,[0x45a9874653021,0x45e9658742130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,145,289,577,896],0x1ab942a53883760985621987654376254763514540213120,[0x16d8964753210,0x1828694753210,0x16d9867453120,0x1826897453120,0x7a9587641320,0x7a5986741230,0x1909876543210,0x18d9867452310,0x1916897452310,0x18d8964752130,0x1918694752130,0x1969876543210]⟩) (.leaf ⟨[15,50,81,100,152,161,276,322,552,642,769],0x3aa5947892551678562101760264301442233105,[]⟩)) (.leaf ⟨[15,52,81,98,146,289,448,641,784],0xb09a29418670856781743265431765264535320113420,[0x3f07984653210,0x37e9857462310,0x3a46987453210,0x3f48974653210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,200,290,769],0xb1392a09439876853476381460504756176252501214023,[0x32e9874653201,0x1c19784563120,0x1c98974653120,0x3379876543210,0x33c9875643210,0x1a69786542310,0x1bc8975642310,0x1c69876452310,0x2659876453210]⟩) (.leaf ⟨[15,56,84,98,146,161,292,321,529,648],0x13ba84925846947864721327606105355203132104,[0x4529786453210]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,162,322,784],0x521ba309504878964987346154273656735165201243210,[0x1ec9874653120,0x2238974653120,0x2849867543120,0x2858967543120,0x1fc9786450321,0x20b8976451320,0x2869856741320,0x28b8967541320,0x2939874652310]⟩) (.leaf ⟨[15,49,98,148,193,296,336,530,896],0x1ba3ba69491655872365485762427543654201003321,[0x3d87986453102,0x42f7985643210,0x4327984652301]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,280,704,772],0x4320aa178359084695754361562418762763102542130,[0x3c08967452310]⟩) (.leaf ⟨[15,52,81,152,162,289,324,530,608,896],0xba7293897645802176353526475116451034324210,[]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,208,321,641,800],0x8b2a05689360a7239762734b15875893b641b52948a641a70b0,[0x6e8597643210,0x6e5879643210,0x6e9785463210,0x6e7958463210,0x6e5674893210,0x6e6547893210,0x6e8597643120,0x6e5879643120,0x6e9785463120,0x6e7958463120,0x6e5674893120,0x6e6547893120,0x6e8597641320,0x6e5879641320,0x6e9785461320,0x6e7958461320,0x6e5674891320,0x6e6547891320]⟩) (.leaf ⟨[15,49,82,148,224,290,321,548,641,784],0x41926504a73950381b572493a89b849727a6ba8b510,[0x47e5894763210,0x47e9458673210]⟩)) (.leaf ⟨[15,50,84,97,152,273,386,548,704],0xa41092349878067758637541524626531765031322140,[0x3b99687541320,0x3cb9685741320,0x3d59578642310]⟩)) (.node (.leaf ⟨[15,49,100,152,193,290,336,530],0x30a591a0389587864278427654273651653615440221130,[0x2a78697543210,0x2fb9867543120,0x2fc8967543120,0x2fd8697543201,0x21f7986450312,0x2d88975641320,0x2dd8697542301,0x2fe9876453210,0x2ff9876542310]⟩) (.leaf ⟨[15,49,84,152,224,290,321,642,784],0x62775b2048080603341857ab54629a78598194619a1b0,[0x4397698453021,0x4359547863021,0x43b6789450321,0x43d9875641320]⟩))) (.node (.node (.leaf ⟨[15,56,82,97,145,290,388,532],0x541b3a2a909863983437514726586157205605420112403,[0x1bd8697543210,0x1b87958643201,0x1e09875640321,0x2129785641302,0x1f47985641320,0x2167958641230,0x21e8697541302,0x2259867543210,0x2269876543210,0x2279786543201]⟩) (.leaf ⟨[15,82,100,145,162,276,289,560,577],0x23ba7a19619544887928376546542365454012003321,[0x4058697453210,0x4058967543120,0x37c9874563210,0x37c9784653120,0x4099768543210,0x40a8976453210,0x40a8796543120,0x40b9874653210,0x40c9876543210]⟩)) (.node (.leaf ⟨[15,49,82,164,193,352,400,769],0x215aa96985843178329854764372657643256504130021,[0x2b19865473210,0x2b19847653210,0x2b19856743120,0x2b19874563120,0x2bb9856743210,0x2bb9865473120,0x2bb9874563210,0x2bb9847653120]⟩) (.leaf ⟨[15,50,81,100,161,194,276,392,536,769],0x14aa593784267064594621508512703361302523014,[0x46c9756843120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,81,161,194,274,769],0x122ab9a8a894837627652918376543765416534540101302,[0x1619786543210,0x1649685743210,0x1779685743210,0x1789657843210,0x1799856743210,0x769857642310,0x756598742310,0x1719875462310,0x17a9687543210,0x17b7698543210,0x1699674852310,0x17c9675843210,0x17d9647852310,0x17e9856743210,0xf39857643210,0x17f9786543210,0x1809876543210]⟩) (.leaf ⟨[15,56,81,98,146,164,276,289,580,641,770],0x4b3ab45a94393578321876587566501221021043,[0x4839865743120,0x4839685473102,0x4839568473210,0x4879876543210]⟩)) (.leaf ⟨[15,49,84,162,193,274,352,536,896],0x20a3940a4797658713765281265476516534140223310,[0x3b37985643201,0x3e67986543012]⟩)) (.node (.leaf ⟨[15,49,84,104,146,290,385,577],0xb1a47392436878093736504865228716565045120211043,[0x1ae9867453120,0x1b37895463120,0x3239875643210,0x3279785463210,0x1ae9687541320,0x1b37985641320,0x3279875642310,0x3239785462310,0x2a69786543210,0x2a69876452310]⟩) (.leaf ⟨[15,50,84,161,321,392,529,704,800],0x621aa759937840621846538762576154345403321120,[0x41c9875461320]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,161,328,400,530],0xa0392489175965087682473653756421635416520124310,[0x2668795643210,0x1e29874653021,0x1e17894653012,0x26f8976543210,0x2758795643102,0x20b7986452301,0x27b8976542310,0x27c8796543210,0x27d8975643210]⟩) (.leaf ⟨[15,81,104,146,161,276,290,560,580],0x215a9a58039678498137465721567354652401332210,[0x40e8697453120,0x3f79768542301,0x4308967451320,0x4348697541023,0x4359874653210,0x4369876543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,324,552],0x3148a5b890a9832737636245507141260564021521043,[0x36d9786543120,0x3829786543102,0x3a59876543012,0x3639875640321,0x3b59876543201,0x3b69876543210]⟩) (.leaf ⟨[15,52,81,146,161,290,324,536,608,896],0x329aa9847685702176534572765113651043243210,[0x4749876543120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,81,98,146,161,276,560],0x31b20a529809467a539784271365487652765461350143120,[0xf29867543210,0xf29876543201,0xd29865743210,0xfa8975643201,0xfa8957643210,0xfb9876543210,0xfc9865742310,0xfd9875643201,0xfe8975642301,0xfd9857643210,0xfe8957642310,0xff9876543210,0x1009865743210,0x1018976543210,0x1029876543201,0x1029867543210]⟩) (.leaf ⟨[15,49,82,104,148,292,386,577,648,784],0x3ab4a9127691746528544725836576351042033021,[0x46b6987452301]⟩)) (.leaf ⟨[15,50,88,97,145,292,386,532,704],0x4a395a41879286570817635265473156524032113240,[0x3af7698543120,0x3b59867450321,0x3d17986540231,0x3e38697543021]⟩)) (.node (.leaf ⟨[15,82,97,145,168,276,560,832],0x4ba12a8089798556326754175643732654651430213210,[0x2e19786543201,0x28a9857643210,0x2f38957642310,0x2799865743120,0x2ff8957643120]⟩) (.leaf ⟨[15,52,82,145,162,289,324,577,648],0x4b3a9238a86915376341274658765651254021041023,[0x4479587463210,0x3759587643120,0x3699875463210,0x3f29876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,416,704],0x24aa9853983347653801756072465716524165001242103,[0x1d59687542310,0x2109785643201,0x2479687542310,0x2289876543120,0x2489687543120,0x2499876541320]⟩) (.leaf ⟨[15,50,104,148,193,289,336,529,896],0x102ba9379540876528156436714587635254430212310,[0x4147984652310,0x3a47986453120,0x41a7985643120]⟩)) (.node (.leaf ⟨[15,50,88,148,161,273,322,548,577],0x2ba945497081638747540736156025162553013123204,[0x3907958643210,0x3939687541320,0x3969657841320,0x3977958642130,0x3987695841320,0x3999876543210]⟩) (.leaf ⟨[15,52,81,98,152,161,274,324,552,704],0x23a018a947490768545631326876156420153322140,[0x46e9786453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,152,193,273,545,770],0x340a96a9198638473257371805602764516542521402103,[0x1a89867543120,0x1c37698543120,0x1b39657843120,0x1bd6957843120,0x1a89876541320,0x1c37689541320,0x1b39675841320,0x1bd6975841320,0x1d49786543210,0x1d49768542310]⟩) (.leaf ⟨[15,49,84,168,194,274,352,385,546,577,656],0xb3687965a9937058b649145b922a42817a05316b0,[0x4895784963210,0x4897548692310]⟩)) (.leaf ⟨[15,49,88,98,164,193,274,656,772],0x2430aa949187507665846513385417257652103324210,[0x3ba9786450312,0x3c78976450321,0x3f79846751320]⟩)) (.node (.leaf ⟨[15,82,100,145,162,276,289,577],0x127a9a9633854437873691827654654126545401002213,[0x3329586473210,0x3329856743120,0x1a59876543210,0x1ca8795643120,0x1ca8975463210,0x1a79854673210,0x1a79584763120,0x3459768543210,0x34d9875463210,0x34d9785643120,0x2989876543210,0x2999874653210,0x34e9876543210]⟩) (.leaf ⟨[15,56,82,100,145,162,276,289,448,577],0x4a926138a978587021756436156523543014422130,[0x4599687453210,0x4599867543120,0x4619876453210,0x4619786543120]⟩))) (.node (.node (.leaf ⟨[15,50,84,145,224,289,577,784],0xb7514b29852348689367a4b512583a261b8a7a09601b90,[0x29f9785643210,0x2a89867543210,0x2b08965743210,0x29f7986543120,0x2b09867543120,0x2a88965743120,0x2b77986543210,0x2b79785643120,0x2ba9867543210,0x2ba8965743120]⟩) (.leaf ⟨[15,50,88,100,161,273,388,578,656],0x2310a8b9a875906487137645462575236451041323210,[0x3cb9687450231,0x3c17986450312,0x4378795640312,0x43a9786453210]⟩)) (.node (.leaf ⟨[15,49,82,100,148,168,280,321,386],0,[0x3679658741320,0x3679867542103,0x3679576843012,0x3679785640231,0x3c99678541230,0x3c99865743102]⟩) (.leaf ⟨[15,82,97,145,168,196,276,290,560,832],0x3a15a09269570872874351635426564510432413210,[0x4649847563201]⟩)))))))

private def subTree_9 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,784],0x152b52493a918a876067943716254683758324657165034210,[0x309865743210,0x319785643201,0x317985643201,0x329867543210,0x328967543210,0x309867543120,0x319786543021,0x317986543021,0x329865743120,0x328965743120,0x339876543210,0x349786543210,0x347986543210,0x339875643120,0x349785643120,0x347985643120,0x359876543210,0x358976543210,0x369876543210,0x368976543210,0x369875643120,0x368975643120]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292,560,769],0x32ba91761965847823876547535642650123430021,[0x45b9847653201,0x45b9874563021]⟩)) (.leaf ⟨[15,56,84,97,145,162,274,448,548],0x213a9a48894985570637125426575631654302132140,[0x39e9876543210,0x36a8976543201,0x3b88976452130,0x3c58967451320,0x3d19867543210]⟩)) (.node (.leaf ⟨[15,49,98,148,193,296,336,530],0x1ba234a979745186857325643876546453265401002231,[0x2af8796542310,0x29c9857643201,0x21a7986453102,0x2cf7985643210,0x2db9786543201,0x2d27984652301,0x2e68967542310,0x2e78976543210,0x2e89876543210]⟩) (.leaf ⟨[15,84,97,146,168,304,448,529,770],0x12b4a199a88955823765437625465437654033102201,[0x42b6987543021,0x3fc6957843012,0x4036984751320]⟩))) (.node (.node (.node (.leaf ⟨[15,52,81,98,152,161,274,772],0xb21a9809393847387665374651012650745465201122043,[0x1a49867543201,0x1b19865743021,0x1f29678541302,0x2039876542310,0x1f99785641302,0x2049876542301,0x2059876543210,0x2069876543210]⟩) (.leaf ⟨[15,49,84,164,194,274,352,385,546,577,656,776],0xa2b099840326416a9525386877570a4b8a67b10,[]⟩)) (.leaf ⟨[15,49,98,148,193,274,296,592,672],0x241a089a4097588714276536754275636351033221140,[0x3f49687542310,0x4019784653201,0x4029687543201]⟩)) (.node (.leaf ⟨[15,49,82,162,321,400,608,641],0x284b37a69293a85ab24597633671b4525469a7100881b0,[0x3349786543210,0x2b05987643210,0x2b09578463210,0x29f9854763210,0x3579876543210,0x2b05987642310,0x2b09578462310,0x29f9854762310,0x3579876542310]⟩) (.leaf ⟨[15,49,82,100,152,162,276,321,641,800],0x4a21a9693706558684376117547624320153322140,[0x4699874653210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,97,145,276,592,896],0x94a942ba3973608582138765435761487265416541023210,[0x1029865743201,0x1109685743201,0xdd9867543021,0x1256897543021,0x10f9865743021,0x1299867542310,0x12e9687543210,0x1346987542310,0x1399865741320,0x13e9685742130]⟩) (.leaf ⟨[15,49,84,164,194,274,385,546,577,776],0xabba39498383646735217654765445540122101203,[0x4559857643210,0x4558975463210,0x4766958743210,0x4769685473210]⟩)) (.leaf ⟨[15,52,88,97,145,274,416,546,704],0x429a6a98376458021836535742617457651130232410,[0x3b38697543210,0x3d39786543021,0x3e88697543201,0x3e98697542301]⟩)) (.node (.leaf ⟨[15,50,84,152,161,321,608,784],0x1ba2ba4759098685217465376514762354635403123210,[0x2939864753201,0x3119658742301,0x3128957642301,0x2e99786453021,0x3139657842031,0x3148957642031,0x2909687450321]⟩) (.leaf ⟨[15,52,104,146,161,273,322,577,896],0x4aa58298439866170136475271365762554031213240,[0x3928976453210,0x39f9854673210,0x3b28976541320]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,224,280,545,832],0x2400aa97658943856735126318765673254165412402310,[0x1d59758643120,0x24b9758643201,0x2587968543201,0x24a9687543021,0x25a7968541320]⟩) (.leaf ⟨[15,50,97,145,194,276,296,592,896],0x24aa09359605876884361571652437251654102342310,[0x3bb9867453210,0x3e89786453120]⟩)) (.node (.leaf ⟨[15,52,81,98,152,161,274,580,769],0x2ab9a893315773648731487654625654152100022413,[0x35d8967543201,0x3609758643120,0x3709687452310,0x3717986452130,0x3a78794653210,0x3ad9875643210]⟩) (.leaf ⟨[15,49,82,148,162,200,280,292,321,608],0x4aa182970589385672351754361564250324143210,[0x45e9856742310,0x45e9587643201,0x4739678541230]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,224,280,545],0x1029032948ba9584775653871638762567513446251401320,[0x799758643120,0xa69785642301,0xbc7985643210,0xb69758643201,0xc17968543201,0xc37698542310,0xb19678543021,0xad9785643021,0xc17985643120,0xc77698543120,0xc27985641320,0xc67968541320,0xc99876543210,0xca9867543210]⟩) (.leaf ⟨[15,81,98,146,161,304,324,392,532,552],0x415a83971865a29783452465652476530320140321,[0x47d9687543210,0x47a9687453201,0x47f8965743210]⟩)) (.leaf ⟨[15,52,82,97,152,273,416,546,704],0x32aa95849844756461703572163505261065031322104,[0x3bf9786543120,0x3d88697543210,0x3d09786541320,0x3de8697542310]⟩)) (.node (.leaf ⟨[15,50,81,100,161,280,656,832],0xb420a538a97809678673145148365367425216510242310,[0x2609875643201,0x2e59768542301,0x3119867543120,0x24a7986451320,0x28e9875641320]⟩) (.leaf ⟨[15,50,81,148,224,289,322,641,772],0x4a93a958261857406218743653754562165134202130,[0x38d9587643210,0x3a35679843120,0x41d6789453210,0x41b6594873210,0x3a29547863210]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,280,642,800],0x423ab98a18709438651375467864252765653101242310,[0x1e39865743021,0x2069785643021,0x21c7985643021,0x22c9658743021,0x20b9867541320,0x1f79865741320,0x2397985641320,0x23d9865743210]⟩) (.leaf ⟨[15,82,97,145,162,304,448,532,769],0x230a31a80949567884762315514763675246125043210,[0x41a6978543210,0x41c6975843210,0x41f6957843210]⟩)) (.node (.leaf ⟨[15,52,88,98,146,161,273,577,800],0x3a29150870a4649785247615874325163565012342310,[0x3658974653210,0x36a9784653120,0x36f9867543210,0x3738976543210,0x37a9867542310,0x37b8976542310,0x37e9875642310]⟩) (.leaf ⟨[15,52,81,98,161,200,274,388,536,769],0x4aa993724878164584126537257615650312023104,[0x46d7849653210,0x4567895643021,0x4509687451320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,98,148,161,304,769],0x219ab9a413876857683a2987465376254765324540130021,[0xf38967543210,0x17f9748653210,0x1808947653210,0xf38976453120,0x17f9784563120,0x1808974563120,0xf78967542130,0xf78976452310,0x18b9845671320,0x1929784562310,0x1938974563210,0x1929748652130,0x1938947653120,0x1989856473210,0x1998956473210]⟩) (.leaf ⟨[15,50,84,97,168,194,273,292,536,641,832],0x5a23917a94866708462124676313502154431320,[]⟩)) (.leaf ⟨[15,81,98,146,161,196,276,296,560],0x324903a1970a848958657234176346157256012543210,[0x3ed9867543210,0x3ed9876543201,0x3be9874653210,0x3be9847653201,0x3ec9876543201,0x3ec9867543210]⟩)) (.node (.leaf ⟨[15,49,84,98,146,296,385,577],0xa4029384198736397358672564006745217655120120143,[0x32f9786453210,0x1c19867453210,0x1af7895463120,0x3388965743210,0x33d9785463210,0x1cb7985642310,0x1a79864752310,0x3409875642310,0x2669786543210,0x2ae9876453210]⟩) (.leaf ⟨[15,56,84,98,146,193,273,292,545,648],0x3aa182944876946854725367151652530230130214,[0x4519687543210,0x44d9784651230,0x45f9876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,168,448,784],0x1abba935893746338207465420765674125061520142103,[0x2798974653210,0x27a8947652310,0x2109876453120,0x2118976453120,0x28e8947652130,0x2938974651230]⟩) (.leaf ⟨[15,52,97,145,194,274,296,592,672],0x2b10b79053a6a98418624573246567354651403213210,[0x4249687543210,0x4019785643021,0x3f89748563021,0x43a9687543120]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,276,448,548],0x453a9218a93946580827164763517656324102542130,[0x38d9867543210,0x38d9876543201,0x3b58976452301,0x3b58967452310,0x3c09876543210]⟩) (.leaf ⟨[15,56,81,148,162,289,324,530,608,896],0x932aa9586846507256431725365141651044323210,[0x4749875640231]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,273,641],0x1432093a898256a9842527846705071653765143650311402,[0x719865743210,0x729785643210,0x738975643210,0x749658742310,0x759876543210,0x719867543120,0x729786543120,0x738976543120,0x749657842130,0x759875643120,0x769786541320,0x778976541320,0x769785641230,0x778975641230,0x789857641320,0x799867542310,0x7a9876543210,0x799865742130,0x7a9875643120]⟩) (.leaf ⟨[15,52,88,161,194,290,321,400,529,608],0x137508682b3490b92b64385ab922495a65179a1ba60,[0x47e9864753210,0x47b9687453120,0x47b9864751320,0x47e9687452310]⟩)) (.leaf ⟨[15,52,81,98,161,200,274,388,536],0x41ba9928893454766543851236517057650213032104,[0x3a99876543210,0x39a8947653201,0x3718974652031,0x3679786450312,0x3d69876543210,0x3d79875643201]⟩)) (.node (.leaf ⟨[15,50,81,104,148,289,642,784],0x32a3948897501a97782187654761355642654301224130,[0x2a39785642301,0x23f6987453021,0x2d99786543120,0x2dc7985643012,0x3009768542310,0x3019876543210]⟩) (.leaf ⟨[15,81,98,148,161,304,448,536,770],0x1203aa980859475682716547653173546542134032210,[0x4366978453021,0x4026974853021]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,280,416,546],0xb10a239840a987877562483654176523651635420121430,[0x1be8697543210,0x1e29876543120,0x1f69786543021,0x2137986543201,0x21a8967543210,0x21f8697543201,0x2019876541320,0x2237986542301,0x2258967542310,0x2289876543210,0x2299786543210]⟩) (.leaf ⟨[15,50,84,161,194,292,321,400,529],0x123a7498a85916487239876547642653454012003321,[0x4059486753210,0x4059847653120,0x3789875463210,0x3ae9786543120,0x3ae9875643210,0x40d9856743210,0x40d9587643120,0x40b9876543210]⟩)) (.node (.leaf ⟨[15,49,82,164,193,352,656,769],0x218375b664b7328a4b9518a46a1382545723a96a00199b0,[0x2b07958463210,0x2b09746583210,0x2b09785643120,0x2b07964853120,0x2ba9785642310,0x2ba7958462130,0x2ba7964852310,0x2ba9746582130]⟩) (.leaf ⟨[15,50,88,148,161,273,322,548,577,896],0x3aa492196785087521765346256541530213143420,[0x46e9687451320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,82,162,193,273,545],0x42b90aa193358773646835820176541765420654591202103,[0x1618697543210,0x1659785643120,0x1788974563210,0x1789847653210,0x1657958463120,0x1539876543210,0x719857642310,0x776987543210,0x718975462310,0x779678453210,0x16f9875643210,0x17d8975463210,0x17d9857643210,0x16f8957463210,0x1819876543210,0xf18967543210,0xf19876453210,0x1829876543210,0x1828967453210]⟩) (.leaf ⟨[15,56,81,100,148,162,274,289,448,578,641],0x23ba4a9879877263187654653655401210310342,[0x4879678453210,0x4869876543210]⟩)) (.leaf ⟨[15,49,84,162,193,280,352,530,896],0x20bbaa049634798517245681346563517652140332210,[0x3d87986543012,0x3dd7986541302,0x3e97985641320]⟩)) (.node (.leaf ⟨[15,49,82,162,193,276,552,769],0x31aa9905378648753263804671542765065425102121043,[0x1af8975463210,0x3245894763120,0x3286958473210,0x1af9857642310,0x3289685742310,0x3248549671320,0x2a77968542310,0x2a79786453210]⟩) (.leaf ⟨[15,50,81,161,324,400,608,648,769],0x9a065044a5b30275827341764b535b24183819689ab90,[0x41e7654983210,0x41e5978643120,0x41e9587461320]⟩))) (.node (.node (.leaf ⟨[15,52,97,145,162,274,328,592],0x34a3921805a77965489276358726541653651401243210,[0x2679587643210,0x2699865743120,0x25c9758643102,0x26b9867543210,0x2769687543210,0x2259876452310,0x27b9867542310,0x27e9786453210,0x27f9876543210]⟩) (.leaf ⟨[15,52,81,104,161,194,274,656,772],0x2310aa845987906587137625465375426451203134210,[0x37d8976453201,0x3f79856742310]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,194,276,296],0,[0x36c9876542130,0x3869876543201,0x3639867543021,0x3639876450321,0x3b79876543210,0x3b79867452310]⟩) (.leaf ⟨[15,50,81,104,161,196,276,386,536,800],0xa2149378a677958021654752653436150423143210,[0x4608974652301]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,81,98,148,161,274,560],0x932a014ba90a4858366721873654587324756816540221130,[0xf39867543210,0xf18957643201,0x1039786543210,0xd49785643201,0x1048975643120,0x1059876543210,0x1069786542310,0x1079865743210,0x1089875643201,0x1098975643210,0x10a9857643210,0x10b8957643210,0x10c9876543210,0x10d9865743210,0x10e8976543210,0x10f9876543201,0x1109867543210]⟩) (.leaf ⟨[15,50,84,145,224,289,322,552,644,784],0x1a7b04838a0760253921624a19b57359416b685b9a0,[0x47b7986543210,0x4808579462310]⟩)) (.leaf ⟨[15,52,88,97,162,273,388,530,704],0x3a21949b83a468165934765725487656523100420231,[0x37b9785643201,0x3b69687451230,0x3d16987450312,0x3e08597641230,0x3e69687543210]⟩)) (.node (.leaf ⟨[15,81,98,148,161,280,560,832],0x3a19b490287a3695816354428765672354761540221130,[0x3139857643210,0x3168957643210,0x2e29786543120,0x27a9865741230,0x30d8957641230]⟩) (.leaf ⟨[15,52,82,162,193,273,324,545,648],0xba196947624834548762107655721760535313202104,[0x4468596743210,0x3689875463210,0x3979687453120]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,152,273,416,704],0x24aa9593683348563817056072645751264106501422103,[0x1f09685743210,0x23d9687543210,0x2299876543120,0x23e9687543120,0x24a9876541320,0x2109685741230,0x24b9687541320]⟩) (.leaf ⟨[15,50,81,104,148,289,448,641,784],0x20aa94591860477614726538642587163553320113420,[0x3f47985642310,0x3b36987453120,0x41f8975643120]⟩)) (.node (.leaf ⟨[15,52,98,146,161,280,321,529,580],0xb49128a80493784575640176523761603525210332104,[0x3916597843201,0x35d9658743120,0x3716987453120,0x39a9874653210,0x39b7958643210,0x39c8796453120,0x39d9876543210]⟩) (.leaf ⟨[15,52,81,98,152,161,274,324,552,896],0x23aa194408779608565431326876156420153322140,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,152,161,273,352,577],0x203a1480965a39487951827654675133762546510324210,[0x1aa9865743210,0x1b49758642310,0x1bf8957642310,0x1cd9786543210,0x1d18976543120,0x1cf9758642130,0x1d28957642130,0x1d49785643120,0x1be8976541320,0x1ce9786541320,0x1d59876543210]⟩) (.leaf ⟨[15,52,82,162,193,289,324,400,529,608,648],0x7b6209a39259851b34874a8268453450141ab7a30,[0x4899587463210]⟩)) (.leaf ⟨[15,52,81,98,161,200,274,656,800],0x3ba099848546544712376571625360512605123032104,[0x3bb9784563012,0x3c88974653120,0x3f89857643120]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,548,769],0xa21a396598534437873621987654764265415401220013,[0x32c6948573210,0x32c9684753120,0x1ba9876543210,0x1cc5789643120,0x1cc7598463210,0x3478945673210,0x3409584763210,0x34f6984573210,0x34f9648753120,0x3405948673120,0x3509756843210,0x3507965483120]⟩) (.leaf ⟨[15,56,82,100,145,162,276,289,577,896],0x124baa3905659808782165437627651450324411230,[0x45c9876452310,0x45c9786542130]⟩))) (.node (.node (.leaf ⟨[15,50,148,193,289,336,529,608],0x12a769a055983764218437653871657653424543021210,[0x2a09658743210,0x2686958743210,0x2a97598643210,0x2b17598643120,0x2b38967543210,0x2b89658743120,0x2b96958743120,0x2bb7598642310,0x2bc9768543210]⟩) (.leaf ⟨[15,56,81,98,161,276,386,580,656],0xb1409823a847907565813765475152643652021343120,[0x41d9587643120,0x3be9854760321,0x3cd9784650321,0x4388795641230,0x4039876453210]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,274,324,648],0x3aa18947497582647842365175356206510023123104,[0x3759785643120,0x3699875643201,0x36c9786540321,0x3ca9876543210]⟩) (.leaf ⟨[15,81,104,148,161,194,274,292,560,832],0x15ba20a763980987364154735261564250413432210,[0x4739746582310,0x4749847653120]⟩)))))))

private def subTree_10 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,97,145,276,592],0x12b02350a9b487a987695837612543862546715437654013120,[0x378697543210,0x389865743210,0x399785643201,0x329758643201,0x3a7958643210,0x3b8697543201,0x319867543120,0x3c7986543120,0x399865743120,0x3b7958643120,0x3d9867542310,0x3e9687543210,0x3f7986542310,0x409875642310,0x419785643210,0x429768543210,0x438967542310,0x448697543210,0x459768543210,0x468976543210,0x478796543210,0x489875643210,0x499876543210]⟩) (.leaf ⟨[15,84,98,146,161,304,321,392,529,548],0x2a397b86a245479581365476546354541001231032,[0x4767698543210,0x4657984563120,0x4798974653210]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,548,832],0x3421ab098a94875087213765564375616452013322140,[0x36b8967453201,0x3bc9876541320,0x3c69867542310,0x3b98967452130]⟩)) (.node (.leaf ⟨[15,52,97,145,194,274,296,592],0x321a94980a469865572176548645237354651403213210,[0x2ac9687543210,0x1d19786453201,0x2ce9785643021,0x26e9658743012,0x2d49857643210,0x2dc9687543210,0x2e69857642310,0x2e99876543210,0x2ea9876543210]⟩) (.leaf ⟨[15,49,84,193,290,400,530,672,832],0x250ba9304897753182765418645267154635142032310,[0x4048976543210]⟩))) (.node (.node (.node (.leaf ⟨[15,56,81,98,146,164,276,289],0,[0x1a59867543210,0x1a59687453201,0x1a59786543021,0x1d99876451302,0x1d99786541320,0x1f29876543210,0x1d99678541032,0x1f29768543102,0x1f29678453120,0x2079876543210,0x2089876453201,0x2089786543210,0x2089678543021]⟩) (.leaf ⟨[15,49,82,162,196,280,352,385,552,577,656,772],0x90a4267352850b32a7463ab76868914a71b18b0,[]⟩)) (.leaf ⟨[15,49,104,146,193,276,290,592,896],0xa92805478509386713467521764535614652104332210,[0x3bb9758463102,0x3dd9786453102]⟩)) (.node (.leaf ⟨[15,82,97,176,290,385,529,704],0x1a530b2a98946876218736543874621576354542120310,[0x2a09587643210,0x2b16987453210,0x2689584673210,0x3568497563210,0x2a09587642310,0x2b16987452310,0x2689584672310,0x3568497562310]⟩) (.leaf ⟨[15,49,82,100,152,162,193,276,552,769],0x2aa189349873735356647246515746120125200143,[0x44d8947563021,0x44d9874650321]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,385,784],0x4b923a851987a93608513746528156467235476540122310,[0xe89865743201,0x1269685743201,0x1278975643201,0x1318957642301,0xe89867543021,0x1269687543021,0x1278976543021,0x1318956742031,0x12a9678540321,0x12b8976540321,0x12a9675840231,0x12b8975640231,0x1499867542310,0x1499865742130]⟩) (.leaf ⟨[15,49,82,162,276,321,392,552,580,641],0x1a24749a6398645746825161527365352030131204,[0x4685476983210]⟩)) (.leaf ⟨[15,52,88,97,146,273,416,546,704],0x4a32998a987457021764583276565141653130422310,[0x37e9786543201,0x3c29786543120,0x3e68697543210,0x3e78697542310]⟩)) (.node (.leaf ⟨[15,49,82,104,148,416,704,784],0xb4a39049876085621657412746585316473265401233210,[0x2969785642310,0x2967986542301,0x3158976543021,0x3159875643012]⟩) (.leaf ⟨[15,52,82,97,168,273,448,641,770],0x6aa95427493861807317465862315726545130221340,[0x3f26894753120,0x3ac5897642310,0x4105894762310]⟩))) (.node (.node (.leaf ⟨[15,50,84,145,224,280,545,832],0x3b00a294867a47956825136187365763254416512403210,[0x23d9758642301,0x2507958643210,0x2499687543021,0x2479758643021,0x2587958643120,0x2597958641320]⟩) (.leaf ⟨[15,50,81,161,194,276,352,552,656],0x5678a125938a7844b36176a2745b93435710909a8b10,[0x41e7698543210,0x4209876543201,0x42a8975643201,0x42a9857462301]⟩)) (.node (.leaf ⟨[15,52,98,146,193,280,289,529,580],0x13ba6925389534767832187656724564145020410213,[0x3617698543201,0x3619658743120,0x3699867452310,0x36d6897452130,0x3ab6957843120,0x3ae8976453210,0x3af9876543210]⟩) (.leaf ⟨[15,52,88,97,145,162,274,324,648,800],0x3a92a9581707458643652753164565210143243210,[0x45f9875643201]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,152,224,273,545],0xb0a10259864239a4785791587628634537451663251403120,[0xa89785643201,0xc27986543201,0xa89758642301,0xc27968542301,0xbd7698543210,0x999687543021,0xaf9758642031,0xc67958642031,0xc47698543120,0x999678540321,0xaf9785640231,0xc67985640231,0xc47689541320,0xcb9876543210,0xcb9867542310]⟩) (.leaf ⟨[15,50,81,161,194,292,328,400,532,608],0x6975b2235057042b4a853a94118b981674816379ba0,[0x47b9587463120,0x47e9584763201,0x47f8976543201]⟩)) (.leaf ⟨[15,49,82,148,162,280,321,552,580],0x1ba947495038727645640265831570256531012332104,[0x3a97958643210,0x3a97596842301,0x3719687543021,0x3719865740312,0x3df9876543210]⟩)) (.node (.leaf ⟨[15,52,97,145,194,280,290,592],0x3b1a8b240a959867877156342376545624651403213210,[0x2b29687543210,0x26d9784653021,0x2869768543021,0x2f19867543120,0x2f89687543120,0x1fc9867451320,0x2429786451320,0x2fc9857642310,0x2e99867453210,0x3139876543210]⟩) (.leaf ⟨[15,84,104,145,162,274,289,577,896],0x14ab3928064a980875742563376154261565032431120,[0x3a37985463120,0x3a37895641320,0x41a9876543210]⟩))) (.node (.node (.leaf ⟨[15,50,88,100,145,289,386,532],0x435a9a8139864926385324706561451705765222100143,[0x1a87986543120,0x1b37985643102,0x1da9867450321,0x1e46987541032,0x22e7958643210,0x2349687543210,0x23f9867543120,0x2409876543021,0x2419786543120]⟩) (.leaf ⟨[15,49,98,164,208,274,385,532,577],0x2a497b35983726a87a19876543654653454100121032,[0x4057958643210,0x4059785643120,0x3b09678453210,0x3b06987453120,0x4129684753210,0x4126948753120,0x4217698543210,0x4227698543210]⟩)) (.node (.leaf ⟨[15,52,88,98,146,193,273,416,545],0x213a9498a85694570837125726453164565302132410,[0x3629876543210,0x3789874653210,0x36a8975643210,0x37c8967543210,0x37d9876543210,0x3748967542310,0x3779876542310,0x37e9876543210]⟩) (.leaf ⟨[15,52,82,152,193,273,290,545,580,896],0x4aa293895186076521736537656521540134124320,[0x45d8974652310,0x4699684752310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,324,648,769],0x3ab5a9482939386518736217645675204761054542011023,[0x1577654983210,0x1704675983210,0x1706457892310,0x1707948653120,0x1575978643120,0x1705869472130,0x1708596741230,0x1709784561320,0x1579587461320,0x19a8649752310,0x19a6894573210]⟩) (.leaf ⟨[15,50,81,148,161,194,292,328,536,608,769],0x5aa9128743859807164372664132640321534120,[]⟩)) (.leaf ⟨[15,49,82,100,162,193,276,656,776],0xa35094879126608387243756537116457264102524310,[]⟩)) (.node (.leaf ⟨[15,52,82,145,162,289,328,577],0xb04a297a533961835638480726557160421654521041023,[0x3309587463210,0x1b79864753210,0x3209758463120,0x3368967543210,0x33e9785643210,0x1b87985642310,0x1bd8976452310,0x3408967542310,0x2679785643210,0x3419876543210]⟩) (.leaf ⟨[15,56,84,98,146,161,292,321,529,704],0x4a218937a978587012765465323615540234142130,[0x45a9786543210,0x45e9876453210,0x45f9786453120]⟩))) (.node (.node (.leaf ⟨[15,52,88,98,161,321,400,530],0x10a283a4959879067857314653726546251465340123210,[0x2019874653021,0x1ed7894653012,0x2888976543102,0x28c8795643102,0x2019786450321,0x1ed7986450312,0x28c8976541302,0x2888795641302,0x2948796453201,0x2948974652301]⟩) (.leaf ⟨[15,52,97,145,194,274,296,592,896],0x123a09a58609858432764547652165147653401231230,[0x3b39786453201,0x4019684753012]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,276,548,832],0x432ba6081957796085817426573413652643012542130,[0x3659876543021,0x3b49876542310,0x3b69867542310,0x3b68967452301]⟩) (.leaf ⟨[15,81,98,146,161,276,296,448,536,548],0x10aa959263478078523564715561465233401243210,[0x46f7698542130,0x46f7689542103]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,280],0,[0x729867543210,0x729876543201,0x7b9865743210,0x7c9876543201,0x7d9876543201,0x7c9867543210,0x7d9867543210,0x7e9876543210,0x7f9876542310,0x809865742310,0x819876542301,0x819867542310,0x829876543210,0x839876543210,0x849876543210,0x859876543201,0x859867543210]⟩) (.leaf ⟨[15,84,104,145,162,274,289,560,577,896],0x421aa9980485633486255173642715765302431120,[]⟩)) (.leaf ⟨[15,52,81,146,161,290,324,536,608],0x4aa36148059782985217645371576536524032132140,[0x39c7698453120,0x3ad7968543021,0x3ce9875643120,0x3d69768543201,0x3d89876543210]⟩)) (.node (.leaf ⟨[15,52,104,145,194,289,336,530],0x20bb413a97a869086571376548625437524615430312210,[0x2a28975643210,0x2d87985643012,0x2be9758643021,0x2768957643102,0x2db8697543120,0x2fb9758641320,0x3008957642301,0x3028697541320,0x3038967543210,0x3049876543210]⟩) (.leaf ⟨[15,52,88,145,224,289,322,642,784],0x458134ab9168a7657b6132b896513289a2609457ba10,[0x4268694752310,0x43c7985643021,0x42a9548763120,0x43e9867541320,0x4319547860321]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,416,578],0x4b3a9a1598672485708273567312651654653420121430,[0x1bf8795643210,0x2137986543021,0x21b8975643210,0x2208795643210,0x2227986541320,0x2099875641320,0x2268975642310]⟩) (.leaf ⟨[15,52,98,161,208,274,321,529,644],0x12a309a6896587464218734653752765145431202310,[0x37d9687453210,0x38e6978453120,0x40e7984653120,0x40f9658743210,0x4107698543210,0x4118697543210]⟩)) (.node (.leaf ⟨[15,112,145,162,276,321,545,584],0x9b6a0a3584978152863274651726547681345413232100,[0x2a55896742310,0x3485496872310,0x2a58954673120,0x3484957683120,0x2a59587461230,0x3489548761230,0x3597849563210]⟩) (.leaf ⟨[15,82,100,152,162,193,273,296,532,545],0x4aa289164347689584173563157625251003032214,[0x46d6978453210,0x4549847563120,0x4548974651320,0x4708976543210,0x4709867452310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,321,386,529],0xb0a193a643875938728563201876547265046154542201103,[0x1606895743210,0x1659578463210,0x1666987543120,0x1797849653210,0x1556597843120,0x739857642310,0x779586742310,0x17a9875462310,0x16a9578462310,0x1706987542310,0x1729754862310,0x1836895743210,0x17e7849652310,0x1847486953210,0x1857986543210,0x1869678543210,0x1879865743210]⟩) (.leaf ⟨[15,56,84,98,164,193,274,289,529,642,832],0x4a39287a69151768276547532635410204342031,[0x4859768452310]⟩)) (.leaf ⟨[15,52,88,161,194,273,352,530,896],0x30aa49059618785627154671365462354652240113320,[0x3a47985642310,0x3de7985643012,0x3e77986540321]⟩)) (.node (.leaf ⟨[15,84,104,145,162,274,289,577],0x43329ba179463598785381754227605416056521420013,[0x1bd7985463120,0x3209458763210,0x3269865473210,0x3248695743120,0x1bd7895641320,0x3209548672310,0x3248965471320,0x3269685742310,0x2a29876543210,0x2b49874653210,0x32a9876543210]⟩) (.leaf ⟨[15,56,82,100,148,162,193,273,545,770],0xa5ba91342973385436824165172676540120254103,[0x44c9875643210,0x44d8975463210,0x44d9857643210,0x44c8957463210]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,290,648,784],0x423aa48918508973562376547854621765653101224310,[0x25d9875643120,0x26a9785643102,0x26b7985643021,0x2709768543012,0x2789785642301,0x2809876543210]⟩) (.leaf ⟨[15,50,81,104,161,276,386,580,656],0x1320a489a875908547237615564275636451012334210,[0x4109587643210,0x4379786543201,0x4029876543210]⟩)) (.node (.leaf ⟨[15,52,81,98,152,161,274,324,552],0x241ba9938089347833756542102606755461052211043,[0x3939786543210,0x3688967542301,0x3879876543021,0x3b89876543210,0x3b99876543210]⟩) (.leaf ⟨[15,50,84,104,161,194,273,388,536,800],0xba2493781677958012656534372546150413423210,[0x45f8974652310]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,321,400,532],0x12ba349b84a2918675823987654372654765465430100321,[0xf36958743210,0xf36597843201,0xd39876543210,0x1049687543210,0x1049865743201,0x1119876542310,0x1129687542310,0x1136987543201,0x1129865742301,0x1136895743210,0x1147958643201,0x1147596843210,0x1157986543210,0x1169687543210,0x1169865743201]⟩) (.leaf ⟨[15,50,84,104,161,273,388,578,656,800],0x12a5938a0679682176544735362454614051323210,[]⟩)) (.leaf ⟨[15,56,81,148,161,290,324,530,608],0x4ab392180a9774586827563372516546514031234210,[0x3b17698453210,0x3749876543201,0x3be9875641230,0x3d79768541230,0x3d27968541320,0x3e47698541302,0x3e79876543210]⟩)) (.node (.leaf ⟨[15,84,97,152,162,273,560,770],0xb3ab7a9419806927582176458713543654654220113320,[0x2b67958642310,0x2bd9687453120,0x28c9658743021,0x3026859743012,0x2d29678450321,0x27b9685741320,0x30e7895641320,0x31a9765843210,0x31b8976543210]⟩) (.leaf ⟨[15,52,82,145,162,289,324,577,896],0x245aa398519808674321874654762715365031241230,[0x37a9587643120,0x3aa7986543210,0x36b9785463120,0x39d8976453210,0x3a09854763210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,145,280,672,832],0x24a39a85863938753517046042765176425605101242103,[0x1f19865743210,0x2319758642310,0x2119786543021,0x2329756842130,0x2119865741230]⟩) (.leaf ⟨[15,50,81,148,224,289,328,641,784],0x817b3025609260a1593b86745a3b4a2931358a7149b70,[0x4277985643210,0x4139648753210,0x4157968543120,0x4207965843120,0x4266879451320]⟩)) (.node (.leaf ⟨[15,56,81,98,148,161,274,548,769],0xa3914a87827467465946823152750165035012233104,[0x35f7968453201,0x35f9786543021,0x3839876541320,0x3939786542310,0x3717986451230,0x3719768541320,0x3937968452130,0x39e9867543210,0x39e8976453120]⟩) (.leaf ⟨[15,52,82,97,145,162,280,324,648,800],0x3aa529491607887564534276132656410132532410,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,273,641,800],0x3a52a98918608436751347562871657624534501322410,[0x1ab9865743210,0x1b59785643210,0x1c07985643210,0x1c79658742310,0x1a99867543120,0x1c89658742130,0x1d09785641230,0x1d37985641230,0x1d59865742130]⟩) (.leaf ⟨[15,112,145,162,196,274,289,328,536,548,577],0xa23b72a469489586354765317654530101413022,[0x48a5864793120]⟩)) (.leaf ⟨[15,49,84,98,168,193,274,656,800],0x34aa20478065599871364515746367252651013321240,[0x3f99857643210,0x3cc9784562310,0x3d08974651320]⟩)) (.node (.leaf ⟨[15,52,82,104,145,289,386,577],0x3a428194a8739367765381756427165465245400122103,[0x19f7895462310,0x1a39874653120,0x1a79784563120,0x34b8975643210,0x34f9786453120,0x1a69687541320,0x1a47985641320,0x34f8975642310,0x3288795461320,0x2ac9786543210,0x2b29876453210]⟩) (.leaf ⟨[15,56,82,97,148,162,273,324,641,800],0x4aa291413878958624376537547625651003322401,[0x45c9865741320,0x4629875642310,0x45e9758641320]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,194,292,336,532],0x203a9490517a96487588173625446351526376510242130,[0x29a8697543120,0x2a19786543201,0x1ee9867453210,0x23f7986453120,0x2bd8975643210,0x2be9867543210,0x2bf8967543210,0x2c09786543120,0x2c18967543210,0x2c29876543210]⟩) (.leaf ⟨[15,49,84,104,193,274,416,546,656],0x3baa04240967987581567347236516546215031232140,[0x41f8796543210,0x43a7896543201,0x43a8796452301,0x4049876543210]⟩)) (.node (.leaf ⟨[15,56,81,98,148,161,274,324,648],0x3201a9a84498594768747253653151600652103322104,[0x3969786543210,0x3689876453021,0x3cb9876543210]⟩) (.leaf ⟨[15,52,81,98,146,289,388,584,672,784],0xba9159840625784273656345172536513012443210,[]⟩)))))))

private def subTree_11 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,100,152,784],0x192ab2435ba98a637095637425385674712564876154011320,[0x339865742310,0x3d9785643210,0x3d7985643210,0x429857641320,0x428957641320,0x339867542301,0x3d9786543201,0x3d7986543201,0x429856741302,0x428956741302,0x4a9876543021,0x4a8976543021,0x3e9786540321,0x3e7986540321,0x3e9785640312,0x3e7985640312,0x4b9876542310,0x4b8976542310,0x4b9875642301,0x4b8975642301]⟩) (.leaf ⟨[15,50,84,161,194,292,321,400,529,608],0x10874ba3642902556492b73ba91372189510a69b8a0,[0x4779584763210,0x4779857463120,0x4799875643210,0x4799786543120]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,580,800],0x14aa29084036789586243765375476516521013322410,[0x37b8967543201,0x3bc9875640321,0x3b59785640312,0x3ca9867542310,0x3cd8967541230,0x3d39875643210]⟩)) (.node (.leaf ⟨[15,52,97,145,194,296,336,530],0x20b1a8b947a835076958612543762547354615420313210,[0x2ad8697543210,0x2cf7984653120,0x2d39857643120,0x2708957643210,0x2dd9786543120,0x2d88974652310,0x2e48957642310,0x2eb8967543210,0x2ec9876543210]⟩) (.leaf ⟨[15,56,97,162,208,273,324,530,644],0x1aa20596386958747863524236571456451421303210,[0x4307985640312,0x4309758640321,0x3ff7698540321,0x43d7698543210]⟩))) (.node (.node (.node (.leaf ⟨[15,56,81,98,148,161,274,548],0x3120a9a4878946398357320716546527560615402211043,[0x1ba9876543210,0x1a18967453201,0x1a19876543021,0x1df9876541320,0x1da9876542310,0x1f38976452130,0x1f39867542310,0x1da8967452130,0x2039876543210,0x2099867543210,0x2098976453120,0x20a9876543210,0x20a8967453120]⟩) (.leaf ⟨[15,49,82,162,193,276,352,392,548,584,656,769],0xa0394253b40b6897a5219671a78b92a367ab810,[]⟩)) (.leaf ⟨[15,56,81,100,146,161,322,644,784],0x3a21538a940956784127465486567517625013422130,[0x37a8967453201,0x3bc9854761320,0x3d78974650231,0x3d69847651320]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,448,769],0x32a35a6149895767049185634876157642352510422310,[0x2658974563210,0x2658947652310,0x1cf9867543120,0x1d08967543120,0x2ab8947652130,0x1cf9876451320,0x1d08976451320,0x2ab8974561230]⟩) (.leaf ⟨[15,52,82,97,145,162,328,388,536,769],0x42aa938691747046874651203561603521320503214,[0x4526794852130,0x46b9865743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,104,148,416,784],0xa2944385a370896653156741743652875647612540122130,[0xe99865743210,0x1289785642310,0x1297985642310,0x13f8957643120,0xec7986542301,0x1408957643102,0x12c8976543021,0x12d9785643012,0x12e7985643012,0x1498967540231,0x14a9876543210]⟩) (.leaf ⟨[15,49,98,146,276,321,392,552,580,641],0x650342b703445838a76ab93726a293a98a8651917b0,[0x4565476983210,0x4567958463120,0x4569785641320]⟩)) (.leaf ⟨[15,52,81,152,161,274,352,578,896],0x4aa99352784675021736518256467513654130224130,[0x3c29865743021,0x3de8976541320]⟩)) (.node (.leaf ⟨[15,50,84,152,224,289,577,784],0x48b50a50826962401b753489312b51a263b78937ab16890,[0x2eb8694753201,0x3189867542301,0x31a8956742301,0x2eb6897453021,0x31a9857642031,0x3188965742031,0x3036897450321,0x3038694750231]⟩) (.leaf ⟨[15,50,84,104,145,289,388,577,642],0x2ab34493876a76396358176547254652454100122103,[0x3619784653210,0x3617986453120,0x3759687541230,0x3756985741320,0x4447958643210,0x4218957643210]⟩))) (.node (.node (.leaf ⟨[15,50,84,152,224,273,545,832],0xb4aa1395793843753102876627405286514076501224103,[0x23e9758642301,0x2597968542301,0x2289687543021,0x2489758642031,0x25a7958642031,0x2299687540321]⟩) (.leaf ⟨[15,50,97,145,194,292,336,536,896],0x30ab9a852890478724761541736565231654130242310,[0x42b8974653201,0x3bf9867452310]⟩)) (.node (.leaf ⟨[15,56,81,98,148,161,274,580,769],0x4b3aa981728393765738427652645615415012200413,[0x3618957643201,0x35e9786543120,0x38a9875641320,0x3a59785641320,0x3759758641320,0x39b8967541230,0x3b09875643210]⟩) (.leaf ⟨[15,56,81,98,148,161,274,324,648,800],0x342a916a9808758773544652126565130214433210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224,280,769],0xb40031a299238a49765889576171624528765336451403120,[0x9a9687542301,0xc37698542301,0xb29657843201,0xc77658943201,0x9a9678542031,0xc37689542031,0xb29675843021,0xc77685943021,0xbd7698540321,0xc47695840321,0xc47659840231]⟩) (.leaf ⟨[15,82,97,145,162,276,296,560,580,896],0x34baa1197685986273454752736526542010340321,[0x4729874562310]⟩)) (.leaf ⟨[15,49,82,148,193,280,292,546,584],0xa91597846072443766542815073530651652021332104,[0x3ab7598642310,0x3759568743102,0x36d9867540231,0x3e09876543120]⟩)) (.node (.leaf ⟨[15,52,88,98,145,289,642,784],0x3b12ba4a97869850862167545726347354654101322310,[0x2b27985642310,0x28b9875643021,0x2e39786543021,0x2f97985643012,0x2c79768543021,0x20b9867450321,0x23a6987450321,0x2e69758641320,0x3149876543210]⟩) (.leaf ⟨[15,50,81,148,224,289,322,641,776],0x4aa99462388177805327654176354562165134202130,[0x4106789453120,0x4177694853210]⟩))) (.node (.node (.leaf ⟨[15,56,82,100,145,289,386,532],0x2105a9a8339846937485374621501656725465040122103,[0x1a47985643120,0x1b07986543102,0x1fe9865740312,0x21d9785640321,0x1e67985641032,0x22b7968540231,0x2338697541230,0x2429867543120,0x2439876543021,0x2449786543120]⟩) (.leaf ⟨[15,52,81,104,161,194,274,656,769],0x4a19354a278916768238675872365763554012024301,[0x3628976453201,0x3a89784653120,0x3b08974653120,0x4099856743210,0x3f19846752310]⟩)) (.node (.leaf ⟨[15,52,88,98,146,161,273,577,896],0x23aa19470466975085836751172635564245013213240,[0x3659865743210,0x36b9785643120,0x3799876452310,0x36b8976452310]⟩) (.leaf ⟨[15,52,81,104,161,194,274,388,536,769],0x4aa293884757164694186557322615350213023104,[0x4517896542310,0x4537895642031]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,98,148,304,385,545],0x2304a5b9a089b695361713874265761354876254542102130,[0xf26987543210,0x1877948653210,0x1887598463210,0x15c9584763120,0x1767984563120,0x1888479653120,0xf76987541230,0xf59857461230,0x18c9854761230,0x1929584761320,0x18e7984562310,0x1957948652130,0x19a9687543210,0x19b8974653210,0x19c9786453210]⟩) (.leaf ⟨[15,50,81,148,161,194,296,324,536,608,769],0xa25a917639847806524135647132640321534120,[]⟩)) (.leaf ⟨[15,52,81,98,161,274,392,580,656],0xba136945286815779384765475326356524102004321,[0x3ef8796543210,0x3c77986453120,0x3f59786543210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,641,776],0x5b8a2394961387350873614726501476520654a02114023,[0x3358965743210,0x3219785463120,0x3367984563120,0x3399758643120,0x1a89857462310,0x33b8964752310,0x3429876543210]⟩) (.leaf ⟨[15,56,82,100,145,162,276,321,545,896],0x14a39a2807698507673165426536521540324411320,[0x45c9874651320,0x45d8794653210]⟩))) (.node (.node (.leaf ⟨[15,52,88,97,145,290,642,784],0x4a39a45217808367981287655724367654653101224310,[0x25f8965743120,0x2789786543021,0x27b7985643021,0x2879768543021,0x1ed9867451320,0x2256987450321,0x28f9758640321,0x2959876543210]⟩) (.leaf ⟨[15,52,81,161,194,274,352,552,656],0x716a3428b612350a8261474b896a59a694359b087ab10,[0x4267698543210,0x4318975643120,0x42e9758463120,0x43b9786543120,0x4359857462310]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,194,276,800],0x241a30a94903789785358624567364211765025211430,[0x3658947653021,0x3b79875643201,0x3bc9875643201]⟩) (.leaf ⟨[15,81,98,146,164,280,289,448,532,552],0xb09a819723488076515466235417523653404213210,[0x4707968453120,0x4707698541302]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,152,161,274],0,[0x769867543210,0x719867543201,0x809875643120,0x7c9785643102,0x869876543210,0x879867543120,0x889867543210,0x899876543210,0x8a9786542310,0x8b9876542310,0x879785642301,0x8c9876542310,0x8d9876542310,0x8e9876543210,0x8f9876543210,0x909876543210,0x919876543201,0x929867543210]⟩) (.leaf ⟨[15,50,88,100,145,289,386,577,644,784],0xba2993146881676832476557347625451034022031,[0x4609857461320,0x4636987451230]⟩)) (.leaf ⟨[15,52,82,97,145,290,388,536,704],0x4aa38942968167580127645372576536514031223140,[0x39d8697543210,0x3c59867452130,0x3d79785643210]⟩)) (.node (.leaf ⟨[15,52,82,104,145,289,642,784],0x321bba4a98769850872176547365245634654101233210,[0x2a47985643210,0x2738965743012,0x2d99785643021,0x2da7985643012,0x2bf9758643021,0x2fc9758641320,0x3059876543210]⟩) (.leaf ⟨[15,84,97,152,162,304,448,529,770],0x12b4a199a88955627654338765473546524033120021,[0x42b6987453120,0x4036957843021,0x4326978450321,0x3fd6975841320]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,290,448,536],0x340b195a8942a9360758243652876151564765310221340,[0x1c08796543210,0x1c78976543201,0x1f57985643021,0x2178976543120,0x2218796543201,0x2099867452310,0x2288976543210]⟩) (.leaf ⟨[15,84,98,146,161,273,296,560,577],0x234a8a15719649876327654876524654354010230231,[0x4068697542310,0x3f19768543210,0x40d8976543210,0x40e8796453120,0x3749874652310,0x4128976542310,0x4139874653210,0x4149876543210]⟩)) (.node (.leaf ⟨[15,49,82,164,321,400,608,641],0x80b2a596401519134a983b675b71452726134657a0889b0,[0x2a89578463210,0x3577594863210,0x2a85987643120,0x3575749683120,0x2ba5987641320,0x2ba9578461230,0x2b79854761320,0x3599785643210]⟩) (.leaf ⟨[15,50,84,97,145,168,322,388,536,769],0x2a93a9448651476854615237157653520321013024,[0x4677958642301,0x4557968542130,0x4719865743120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,321,641,772],0x2a9ba35948308365767138108276457165240654540211203,[0x1668957643210,0x1669875463210,0x1539854763210,0x16b8957642310,0x1737596842310,0x17b5796842310,0x16b9875462310,0x17b7569482310,0x1735769482310,0x1819854762310,0x1835684972310,0x1836548792310,0x1889658743210,0x1886985473210]⟩) (.leaf ⟨[15,52,82,152,162,193,289,324,529,608,770],0x4a29b376a8978253187657635655402113014302,[0x4878946753210]⟩)) (.leaf ⟨[15,49,82,100,148,162,321,641,784],0x2aa53485980917678834176251753623446012524130,[0x3a69876453210,0x3a68967453120,0x3659854763210,0x3958974653120,0x3959847653210]⟩)) (.node (.leaf ⟨[15,81,98,146,161,276,552,769],0xb4aa6398097135834723614726520764501656520114203,[0x3219845763210,0x3256984573210,0x3235948673210,0x3218954672310,0x3239584762310,0x3259648752310,0x32b9756843210,0x32b7965482310]⟩) (.leaf ⟨[15,56,81,100,148,162,274,385,545,578],0x123489a7a974486674865123716553250302132104,[0x44e9876543210,0x44f9865743210,0x4509876543201,0x4508967453210,0x4519876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,146,289,672,784],0x2ab8a943693485338418072651027650745765110221043,[0x25e9876453102,0x25e9786543120,0x26c7986543021,0x2719678453021,0x2799876453201,0x2799786543210,0x27c7986543210,0x27e9678453210,0x2819876543210]⟩) (.leaf ⟨[15,50,97,168,208,276,322,529,644],0x1a498a37247915658723564875436456524200310321,[0x40f9758643210,0x4307984651320,0x4386598743021,0x4397698543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,324,648],0x132ba9894078398737356451564220164560012512403,[0x36e9785643120,0x3889786543102,0x3ba9876543210]⟩) (.leaf ⟨[15,49,100,146,193,280,322,416,532,552],0xb30a928510487867521461356467352645401332210,[0x46b7598641230]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,84,162,321,400,530],0x20b1a3b398957a06847891872654374652564365142021130,[0xf26958743210,0xfa9687543021,0xd56987543012,0x1056958743102,0x1057596843021,0x1179876543210,0x1189687542310,0x1196987543201,0x11a9865743210,0x11b6895743210,0x11c7958643201,0x11d7596843210,0x11e7986543210,0x11f9687543210,0x1209865743210]⟩) (.leaf ⟨[15,50,81,148,224,289,324,552,642,784],0x5715493762633294758621978b49b84a86ba90b1a0,[0x4818579462310]⟩)) (.leaf ⟨[15,56,82,97,145,292,386,532,704],0x2aa34915978476750185634465237656215032143120,[0x3b28697543120,0x39e6987543201,0x3d69785640321,0x3e58697542031]⟩)) (.node (.leaf ⟨[15,50,84,161,200,273,352,656],0x29b81469306aa0345ba56287865a9537b49341507a1bb10,[0x2b79875643120,0x3039875643201,0x2c39658743210,0x2f59786543210,0x30f8967453120,0x2e09657842130,0x3089786543120,0x3038967451320,0x31a9786541320]⟩) (.leaf ⟨[15,49,84,98,146,168,321,641,772],0x3a19a4678470596428460732657253605115023132104,[0x3969875642310,0x3888957642310,0x3978974562310]⟩))) (.node (.node (.leaf ⟨[15,81,98,146,161,280,292,532],0x20aa9497135837673835684702516546052416520124103,[0x1bd7589643120,0x1bd7598643102,0x1b79865743021,0x24c8976543210,0x2129865742310,0x2347985642301,0x2347958642310,0x24d9876543210,0x24e9876543210,0x24f9786543102,0x24f9768543120]⟩) (.leaf ⟨[15,82,97,145,164,304,448,536,769],0xb13a925167a967463875428463587326545024103201,[0x4146987542310,0x3f46947852310,0x4246974853120]⟩)) (.node (.leaf ⟨[15,50,88,97,164,194,276,385,529],0xa20984819498534766540713657360165252301321204,[0x3919875643210,0x35f8974653021,0x3679687451230,0x3828976452310,0x39a8957643210,0x3979876543210,0x39f9876543120,0x3a09875643210]⟩) (.leaf ⟨[15,50,84,97,145,194,280,292,672,832],0xa938572464495841076352760312606510132532104,[]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,100,148,162,193,280],0,[0x1ac9865743210,0x1ac9867543201,0x1ac9876543021,0x1d69876543102,0x1d69875643120,0x1d69857643210,0x1d79876543102,0x1d79875643120,0x1d79857643210]⟩) (.leaf ⟨[15,50,84,168,193,273,352,388,545,578,656],0x57490b031869b24b2861a1833647275a167aba980,[0x48a5987463210]⟩)) (.leaf ⟨[15,56,81,98,161,274,388,580,656],0x2480a9a43987107657913465835465127652021334120,[0x3f39587643210,0x3be9864751320,0x3bd9784651302,0x3fb9786541302,0x3fd9786543210]⟩)) (.node (.leaf ⟨[15,52,82,168,193,273,545,770],0x3b2ab8641983a376975382765476152461545402101203,[0x3368695743120,0x34d6895743120,0x34c8759463120,0x3406859473120,0x1bc5798641320,0x33d8695742310,0x3246894752310,0x2ad7968543210,0x2b69786453210]⟩) (.leaf ⟨[15,56,84,98,146,161,321,388,529,800],0xba9231519478457628746546357325651003240231,[0x45c9854762310,0x45f8975642310,0x4608957642310,0x4669865743210]⟩))) (.node (.node (.leaf ⟨[15,81,98,146,161,276,296,560],0xb35a62198a940578478276353417651654652301243210,[0x2a29687543210,0x2a29678543201,0x2699876543210,0x2bd9876543201,0x2bd9867543210,0x2699867452310,0x2bd9876452310,0x2bd9867452301,0x2c39876543210,0x2c49876543210,0x2c59786543210,0x2c59768452310]⟩) (.leaf ⟨[15,49,88,162,193,292,322,400,532],0xb02549158a97806473381645216567354652401332210,[0x40f9486753210,0x3db9876452310,0x4309846752310,0x4349587643210,0x4359876543210]⟩)) (.node (.leaf ⟨[15,49,88,98,148,193,274,292,672],0xb31a049280a9778578147653436526546521023311240,[0x3a89786543210,0x36a9874653021,0x3c99768543120,0x3ca9786543102,0x3cc9876543201]⟩) (.leaf ⟨[15,50,84,97,145,292,392,584,642,784],0x3a49a1987682705773541465265365210412334210,[0x46a9684753102]⟩)))))))

private def subTree_12 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,98,148,280,592],0x23b014b0295a87a387685196425675234987654761534031120,[0x409865743120,0x409685741320,0x359658742130,0x437958643120,0x437598641320,0x4a9658742103,0x4c8967543201,0x4c8697542301,0x349687542031,0x3f6987543021,0x419685741032,0x447598641032,0x349867540231,0x3f6897540321,0x419865740132,0x447958640132,0x4d9768542130,0x4e8976543120,0x4e8796541320,0x4f9875642130,0x509876542130]⟩) (.leaf ⟨[15,82,100,145,162,276,289,560,577,896],0x2aa931185654879238746543657652654013002231,[0x4669874563210,0x4669784653120]⟩)) (.leaf ⟨[15,49,88,98,148,193,274,416,548],0x319a4829a98778570647153436525641652203311240,[0x3b09876543210,0x37c8957643201,0x3789875643021,0x3ce8967542130,0x3d29876543201,0x3d39876543210]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,560,776],0x4ba39a6529704817783276541726545681653410223310,[0x29e7958643201,0x2cf9678543102,0x26f9685743102,0x2d57985643012,0x2e39865742310,0x2ed9765843201,0x2ee8976543210]⟩) (.leaf ⟨[15,52,81,161,200,274,352,546,656],0xa734561280ba2697389a5489215351926453089b7b1a0,[0x4157698543210,0x4317986543021,0x4319768453021,0x42c7698543201,0x43d9786542310]⟩))) (.node (.node (.node (.leaf ⟨[15,56,81,98,148,161,274,580],0x12ba939849356487356384615227657540615002211403,[0x1cb9876543210,0x1a78967543201,0x1a59876543021,0x1df9875640321,0x1d89785641302,0x1f99867542310,0x1fe8967541230,0x2049876543201,0x20b9876543210,0x20c9875643210,0x20d9876543210]⟩) (.leaf ⟨[15,49,82,100,148,168,280,321,386,546,584,641,772],0x5b8609304b82a319a7197b264a61218567ab0,[]⟩)) (.leaf ⟨[15,56,82,97,164,273,386,580,656],0x4a129345987a15698237564873565347625100423201,[0x3a17986453102,0x3ce9854760312,0x3bd9684750321,0x4009586742310,0x4039786543210]⟩)) (.node (.leaf ⟨[15,50,81,100,152,289,448,641],0x533a9b4128a96576042845639172658716354520114320,[0x2668974653210,0x3489876543210,0x1b49687543120,0x1c88976543120,0x34a9876453120,0x1d38976451320,0x2a68974651230,0x3549876541320,0x2b99876542310]⟩) (.leaf ⟨[15,49,84,98,146,193,280,416,548,769],0x923a418a9768558074563167421645231302532140,[0x4607984653120,0x46b8957643210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,84,161,321,400,536],0x2014baa395a87907638519246538651467235476543012210,[0x12f9865743201,0xeb6895743201,0x1357958642301,0x13a6597842301,0x12f9687543021,0xeb6987543021,0x13a6958742031,0x1357596842031,0xea9876541320,0x1309687541320,0x1309865741230,0x14b7986543210,0x14c9687543210,0x14c9865743120]⟩) (.leaf ⟨[15,50,88,100,148,161,194,273,296,577,770],0xa29a197448554637481527631256301323052014,[0x4829857461320]⟩)) (.leaf ⟨[15,81,98,146,161,276,296,536,548],0x1ba796950483427644855216306507532615230132104,[0x3947698542130,0x3947689542103,0x3949876543021,0x3948976540321,0x3ea9876543210,0x3ea8967453210,0x3ea7698541032,0x3ea6789451032]⟩)) (.node (.leaf ⟨[15,50,148,193,289,336,536,608],0x1bba4a3058998757217645367154756243625423031210,[0x3169658743201,0x2956958743201,0x3197598642301,0x31b6598742031,0x2948967450321,0x3179658741230,0x31e9768543210]⟩) (.leaf ⟨[15,56,82,162,193,273,388,545,580],0xb62a5394a83437697368176547254652454100121023,[0x4496754983210,0x39b9574861320,0x39b5947681320,0x4408954762310,0x4128957643210,0x4129875463210]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,148,162,193,784],0xb12a3094197352098688564213751764687345206534210,[0x1d79867453102,0x1d78967453102,0x1d79864753120,0x1d78964753120,0x1d79846753210,0x1d78946753210]⟩) (.leaf ⟨[15,49,82,148,224,290,321,648,784],0x9315b63424b4878a127395b79653a65775480aa1019b0,[0x42c9786543102,0x42c9785643120]⟩)) (.node (.leaf ⟨[15,56,98,148,161,274,321,529,580],0x3aa95218364793645838741651265762545012004123,[0x35d7958643201,0x35f9687453120,0x39a8975641320,0x3769658741320,0x38b7958641230,0x3a96597841320,0x3b18796453210,0x3b29876543210]⟩) (.leaf ⟨[15,50,88,97,148,194,273,292,672,832],0x23a90a9508478577426156145536216531034422310,[0x4739578643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,148,289,448,536],0x301a232499a56087459618736546753275246187654011230,[0x7a6958742130,0xa76985742301,0xb76958743201,0xc57598642301,0x9b9876543021,0xb56978543021,0xae6985742031,0xc87598643120,0x9c9876541320,0xb49867541320,0xc97986542310,0xcb7968543210]⟩) (.leaf ⟨[15,52,81,161,196,274,352,546,656,776],0x760039b2192a528b21a653a8b8457465a7ab8967b10,[]⟩)) (.leaf ⟨[15,50,88,97,145,276,386,548,704],0x14a09834a852067975837165725456316524012313240,[0x3aa9587643210,0x3b59867541320,0x3c69687540321,0x3e09678543201]⟩)) (.node (.leaf ⟨[15,50,84,104,145,289,672,784],0x5231a589a8068479236745187635671524463540211230,[0x2b37986543210,0x28e9876452301,0x28e9786543201,0x2fa7986543201,0x2c89768543210,0x2e99678543120,0x2e99768451320,0x3159876543210]⟩) (.leaf ⟨[15,49,82,100,148,290,385,577,642],0xa43a8798163237567349821476512655645102004213,[0x4458976543210,0x3609578643201,0x3605976843210,0x35f9857463201,0x35d6985473201,0x35f8954763210,0x35d9684573210,0x4469876543210,0x3ee9857643210]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,280,289,580,642],0x14a398a4092738357658307265165142654706510242103,[0x1b29685743201,0x1e69786540231,0x1ff9768540312,0x21e6789540312,0x2157865940123,0x2459876543210,0x2469765843120]⟩) (.leaf ⟨[15,52,82,104,161,273,386,577,656],0x28ba4431987915676827564376254653454100323201,[0x3627986453210,0x37c9864753120,0x3739784653120,0x4219586743210,0x4239785642310,0x4249876543210]⟩)) (.node (.leaf ⟨[15,50,84,97,145,164,194,280,769],0xb54a91294208383626827630540176371545016531402,[0x37f9867543120,0x37f9865743210,0x3809857643210]⟩) (.leaf ⟨[15,52,88,146,193,273,290,545,580,896],0x4a29a1937786087532765165341625540134123420,[0x45f9867541320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,196,289,641,784],0x35baa9492a56390718621873645876254761354540211320,[0x15d9584763210,0x1755974863210,0x1869548763210,0x1855789463120,0xf68956741320,0x18d9875461320,0x1919857461320,0x1946798452310,0x1939584761320,0x18e5974861230,0x1959547861230,0x19c7985463210]⟩) (.leaf ⟨[15,81,100,146,168,276,289,322,536,546,641],0x5a946a9515278348571063710622640331221405,[]⟩)) (.leaf ⟨[15,49,82,100,193,276,416,546,656],0x3aa94849863536721987465451672651652201002143,[0x3f08796543210,0x3c89784563021,0x3c87984653201,0x3f58796543102,0x3f68796543210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,289,448,641],0x4aa3994296875371063281746518276556346510221340,[0x3319876543210,0x2628974653210,0x33f9876543210,0x1cf9687543210,0x1c78976543210,0x1aa9857462310,0x1c08976453210,0x2ae8974653210,0x3429876543210,0x2689876543210]⟩) (.leaf ⟨[15,56,81,98,148,161,200,274,292,769],0xba5391742947456845123678206710360125233104,[0x44d9867542301,0x44d9876452031]⟩))) (.node (.node (.leaf ⟨[15,50,81,100,161,280,656,800],0x345ba382a9078998716435128765672415465310224130,[0x2609876543210,0x27a9786453201,0x27d7986453201,0x2899768542301,0x2909768453120,0x2939876541320,0x2947986541320,0x2969876543210]⟩) (.leaf ⟨[15,52,97,145,194,296,336,530,896],0x20b3ab9a1780659873264547163516546452430121320,[0x42f7984653120,0x4368974652310]⟩)) (.node (.leaf ⟨[15,56,81,98,146,161,196,276,800],0xa31930296704549685258736547387611624021542310,[0x3b79874652301,0x3bc8974652301,0x3b79847652310,0x3bc8947652310]⟩) (.leaf ⟨[15,82,97,145,162,196,276,296,560,832],0x24ba91804985677352641873326556143012543210,[0x4729847653210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,52,82,97,145,280,546],0x34aa199082295378274562147365780561076565341010432,[0x738796543210,0x749876543201,0x7d9875643120,0x869785643021,0x937985643102,0x949876543120,0x958976543210,0x968796543102,0x8b8976452310,0x889875641320,0x977985642301,0x988976542310,0x999876543210,0x9a9875643210,0x9b8976543210,0x9c8796543201,0x9d9876543210]⟩) (.leaf ⟨[15,50,84,104,145,289,386,577,672,784],0x4312ba940575698167342876143726565014322310,[]⟩)) (.leaf ⟨[15,52,81,98,161,274,388,536,704],0x14a098a23845076956835461273576156452021332140,[0x3aa7698543210,0x3c69687453201,0x3cd9785643201,0x3d89687543201]⟩)) (.node (.leaf ⟨[15,82,97,145,168,276,560,770],0x4ab1a43829607985563276541756427354651420312310,[0x2749865743120,0x2c06895743021,0x2dd6859743021,0x2f89685742310,0x2fd7985642310,0x3069765843210,0x3078976542310]⟩) (.leaf ⟨[15,50,81,161,328,400,532,704,800],0x1a49a498716563287542376548765246543230100231,[0x3fe7986543120]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,152,289,448,530],0xb30139a2479898570672476538715626543416520211340,[0x1c88976543210,0x1e17985643102,0x2188976543102,0x21c8796543210,0x20a7896452301,0x2007985641302,0x2278796542310,0x2298976543201]⟩) (.leaf ⟨[15,52,82,162,193,289,328,400,529],0x123a9498a75914686736254287654653454010230231,[0x4069487653210,0x39c9785643210,0x40a9857643210,0x40f9586743210,0x3b19876542310,0x4129857642310,0x4139876543210]⟩)) (.node (.leaf ⟨[15,82,97,176,292,385,529,704],0xba39053928176846218765434817657634256542120310,[0x2a96987453210,0x3565496873210,0x2b89587641320,0x2bb6987451320,0x2b99584671320,0x3586497582130]⟩) (.leaf ⟨[15,50,84,168,193,289,322,400,529,548],0x12ba53969488157823746567255634454010320321,[0x4577958463210,0x4707894563120,0x4717698453210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,98,146,304,385,545],0x2104a3b9a0895467395683765241318276547658542102130,[0x1629687543210,0xf36987543210,0xf19857463210,0x16c9854763210,0x17f9584763210,0x1757984563210,0x1868947653210,0x1889687543210,0xf36987542310,0xf19857462310,0x16c9854762310,0x17f9584762310,0x1757984562310,0x1868947652310,0x1889687542310,0x1899865743210,0x18a9786453210]⟩) (.leaf ⟨[15,52,88,98,146,161,196,273,296,577,896],0x14a29a38079870656532371672615402435143120,[]⟩)) (.leaf ⟨[15,52,82,97,145,162,324,392,784],0xba547839170296847832576365412466513012524310,[0x3959847653012,0x3bd9876453210,0x3d49874653120,0x3ec9854763210]⟩)) (.node (.leaf ⟨[15,50,81,148,224,289,322,641],0xba13039762575448769128476587651326355414202310,[0x29a8967453120,0x2a19874653210,0x3299876543210,0x1b49587642310,0x1d48967543210,0x2a58967453210,0x2a79874653210,0x2b49647853210,0x32b9876543210,0x2a89876543210]⟩) (.leaf ⟨[15,52,82,97,152,162,273,324,641,770],0xa918359474626840475027615103636252051133024,[0x44d9687453201,0x4527968452310,0x4539685743210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,161,274,448,656],0x24aa9693853748338102847655174626705065110221403,[0x2689786543210,0x26c8974653210,0x2779786543201,0x2109786453201,0x2288976453210,0x27d9875643210,0x2809786543201,0x2819786543210]⟩) (.leaf ⟨[15,52,82,104,161,273,386,580,656],0x3210b8baa965907448176245825376356451041323210,[0x38e7986453102,0x4389786543012,0x43a9876543120]⟩)) (.node (.leaf ⟨[15,49,84,98,152,193,274,292,672],0x321903a970a9648875658432127676435461052211430,[0x3a69786543210,0x3b79784653102,0x3b89875643210,0x3ba9786543102,0x3bb9785643102]⟩) (.leaf ⟨[15,52,97,145,162,274,328,536,580,896],0x3a29a1486975656083527543126564150241342310,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,52,97,162,208,273,530],0x40ab0383612985a8475791287654127654654336541202130,[0xf17968543210,0xf19786543201,0xfa9786543120,0x1047986543012,0x1049768543021,0xfa7968543102,0xde7698543210,0xb19687453210,0xb16978453201,0x1219786543210,0x1227986543201,0x1229768543210,0x1217968543201,0x1237698543210,0x1247698543210,0x1259876543210,0x1258967543201]⟩) (.leaf ⟨[15,56,81,161,274,352,388,548,578,656],0x14a687a2035b084569b72976a7b6335210853a99b10,[0x47e7698543210,0x47f9875641320,0x4805489760213]⟩)) (.leaf ⟨[15,56,84,97,162,273,388,530,704],0x2a10384a9475076856794135385467521625032413120,[0x3739785643201,0x39e7986453012,0x3bd9685741230,0x3df7598641320,0x3e79687543210]⟩)) (.node (.leaf ⟨[15,82,97,148,168,304,448,529],0x2a04189a604789575532764381654674253165433012210,[0x2c58976452310,0x2908956743201,0x2f69876543210,0x2e28976453120,0x27e8974653120,0x3099876543120,0x2908974651320,0x31b9876541320]⟩) (.leaf ⟨[15,50,84,97,145,168,322,644,769],0xb1903a844762945856472176507251603535201310324,[0x35c9876453021,0x3759785642310,0x3967968541230,0x3ab8974651230]⟩))) (.node (.node (.leaf ⟨[15,49,82,162,193,276,352,536],0x50aa2390848916747651473653876522356416520121430,[0x1d48695743210,0x1d48697543201,0x23f7986543102,0x23f7985643120,0x24e8957643210,0x24d9857642310,0x2509876543210]⟩) (.leaf ⟨[15,50,84,161,321,400,529,704,800],0x3601a9205a97762817364547235681746354543021120,[0x4287986543210]⟩)) (.node (.leaf ⟨[15,50,88,97,145,164,276,578,769],0x31a29a84497584767841765022650653153021321304,[0x3819758643210,0x3709687541230,0x3937986451320,0x3969768542130,0x39b8976542310,0x3a19875643120]⟩) (.leaf ⟨[15,50,81,100,152,161,194,276,552,832],0x3ba2109489850787565437461123646250135322140,[0x45c8947563012]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,82,97,145,162,280,324],0,[0x1a29785643120,0x1ae9785643102,0x1c19876543021,0x1d89876543210,0x1d99874653210,0x1da9785643021,0x1db9876543210,0x1dc9786543021,0x1dd9875643210,0x1de9876543210]⟩) (.leaf ⟨[15,56,82,162,193,273,352,388,545,580,656],0x9516858a289714b32792a68342b6707194aba650,[0x4896754983210,0x48a8954762310]⟩)) (.leaf ⟨[15,52,81,98,200,274,416,545,656],0x34aa90976874548612876571623505162065231302104,[0x3bf9784563012,0x3bf7984653021,0x3fa8796543210,0x3fd8796542310,0x3fe8796543210]⟩)) (.node (.leaf ⟨[15,49,82,162,276,385,552,577],0x2a426b38a9349752765281756438765465385410011032,[0x3337698543210,0x1c97985463210,0x34d9845763210,0x34f6859473210,0x1c99758642310,0x34d8954672310,0x34f8695742310,0x2af7968542310,0x2af9786453210]⟩) (.leaf ⟨[15,52,82,152,162,193,289,324,529,608],0x32a149a76598418523876547637652651003204321,[0x45b9876543210,0x4598946753120,0x4659876543210,0x4669876543210]⟩))) (.node (.node (.leaf ⟨[15,49,82,100,162,193,280,656],0x3b40295a721684073a98523761836246754761501415320,[0x2a39875643210,0x2a39876543201,0x2699846753210,0x2c69876543210,0x1ee8976452301,0x1ee8974652310,0x2609876543201,0x2609875643210]⟩) (.leaf ⟨[15,49,88,162,193,276,322,548,656],0x31a082a47498905657817653721565342654041332210,[0x41b8596743120,0x3d99687450321,0x3f79756840321,0x4378596741032]⟩)) (.node (.leaf ⟨[15,56,82,97,145,196,276,290,672],0x321a049a7089684598627543473515627651032132410,[0x37a9786543210,0x3b79785640312,0x3c59875642310,0x3c99758641230,0x3cb9786543201,0x3cc9785643210]⟩) (.leaf ⟨[15,50,84,97,145,296,388,578,672,784],0x2a94a9180557864173657354356262153041243210,[0x4749854671230]⟩)))))))

private def subTree_13 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224,784],0x4b0988a235167698a072ba46958365b81729614137254109ab0,[0x459875643210,0x458975643210,0x459857643120,0x458957643120,0x459876543201,0x458976543201,0x459856743102,0x458956743102,0x459867543021,0x458967543021,0x459865743012,0x458965743012,0x4d9876543210,0x4d8976543210,0x4d9875643201,0x4d8975643201,0x4d9857643021,0x4d8957643021]⟩) (.leaf ⟨[15,84,98,146,161,304,321,388,529,552],0x2a398487b269a79683765471546534541001231032,[0x4769487653210,0x4619854763210,0x4799865743210]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,580,896],0x2a15a4930879876076843165734565421652023311420,[0x3799876543021,0x3bc8964750231,0x3b69785641302]⟩)) (.node (.leaf ⟨[15,49,84,162,193,274,352,656],0x1a7831b470643a5426824537959b6249b32758209aa11b0,[0x2b09785643210,0x29f9875643201,0x2d68967453210,0x2d09758643210,0x2de9786543210,0x2e79867543210,0x2eb9875643210,0x2e09758642310,0x2ed9786543201]⟩) (.leaf ⟨[15,52,97,145,200,290,336,530,896],0x10a23a995650768738174574563162544625430121320,[0x4327985643021,0x3e97986452310]⟩))) (.node (.node (.leaf ⟨[15,56,81,98,148,161,274,772],0x142a95a9393860783435624716587256054061502211403,[0x1a89857643201,0x1e59856741320,0x1db9785641302,0x1f49876542301,0x1fa9758640321,0x1ff9867541320,0x20e9876543210,0x20f9867543210]⟩) (.leaf ⟨[15,50,84,97,145,296,448,642,784],0x2aa95498583604731476512746576526513031224310,[0x3bf9857463120,0x3d86987453021,0x4038975642310]⟩)) (.node (.leaf ⟨[15,50,84,97,168,273,641,832],0x1ba35408927894608762387656712357634515402113420,[0x2649874563210,0x3469768452310,0x1b59687453120,0x1c77986453120,0x3499867543120,0x1d27986541320]⟩) (.leaf ⟨[15,56,82,97,145,162,276,448,548,769],0x4aa531829594668082147657431362763201521430,[0x4697986541320,0x4607968451320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224,296,784],0xb2953605a748b0634517b8263a1658914732a861290919ab0,[0x1369785642310,0x1418975643210,0x1369758642130,0x1418957643120,0x1327986543201,0x13b9758643102,0x1448957643102,0x1327968543021,0x13b9785643012,0x1448975643012,0x14b9876540321,0x14b9867540231]⟩) (.leaf ⟨[15,52,88,98,146,161,196,273,296,577,770],0xa35291744a784569415627816273602315031024,[0x4839856471320]⟩)) (.leaf ⟨[15,81,98,146,161,280,292,448,532],0x340ba9812598987076741635625415632654301234210,[0x3a29478653210,0x3a29487653201,0x3ea9867453210,0x3e49875642301,0x3e49857642310]⟩)) (.node (.leaf ⟨[15,49,100,146,280,448,592,672],0x4ba288a599806521746513576476153437265430132210,[0x31c7598641320,0x2969678452301,0x31d7598641302,0x31e8697542031]⟩) (.leaf ⟨[15,52,98,146,193,273,324,545,648],0xba926a93384438687352176547654652454011021023,[0x4499587643210,0x3709875643210,0x3769586473120,0x40a8975643210,0x40d9857463210]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,162,324,784],0x3142590840926ba98788637251457634176625301514320,[0x25b8967543021,0x1dc9786453012,0x1e18976453201,0x1eb9874653210,0x2139874653120,0x25c9876543210,0x25d9876543210,0x25e9874653210]⟩) (.leaf ⟨[15,81,98,146,161,304,448,532,776],0x2a0349a60978156873246545716317465632125043210,[]⟩)) (.node (.leaf ⟨[15,50,84,145,224,280,289,577,642],0x1a213548a97834675928756387625765345020413021,[0x3629685743210,0x3ae6987453120,0x3b09658743120,0x3b26598743120,0x39c6987452310]⟩) (.leaf ⟨[15,50,84,97,145,168,322,388,536,800],0x2aa359791604887514653645725365120314243210,[0x4698947652301,0x4749865743120]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,152,289,448,529],0x10332aba9492a084776584176527645398761565234013120,[0xa96985743201,0xa96958742301,0xbe6598743210,0xb39867543021,0x9d6987543021,0xb06958742031,0xc56598743120,0xb39876540321,0x9d6978540321,0xb06985740231,0xc56589741320,0xca7986543210,0xca7968542310]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292,560,776],0x328aa1861975549823654763654276540123430021,[0x4659847653201,0x4659874563021]⟩)) (.leaf ⟨[15,50,88,97,148,273,386,548,704],0x3a21958a989476176832645453662457653100422031,[0x37a9685743021,0x3c59867540213,0x3b69687540321,0x3df9578643210]⟩)) (.node (.leaf ⟨[15,50,84,104,161,273,448,656],0x4ba28938a6795058217564163754372645651401323210,[0x2b39875643120,0x2948975643201,0x2f49786543210,0x2109687453021,0x24a8976453021,0x3059786543120,0x3149786541320,0x3159786543210]⟩) (.leaf ⟨[15,49,84,164,194,274,321,546,641],0xba9410578924746538748027361503651625133202104,[0x4457495863210,0x35b9857643210,0x3915978643201,0x35b8975463210,0x3919587463201,0x3915964783210,0x3919546873210,0x4479876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,152,161,273,352,578],0xb03591a0939868247562187563476251745465320214130,[0x1b49658742301,0x23f8976543021,0x20e9658743120,0x2438957643120,0x2459687543210,0x21f8976540321,0x2369687542310,0x2479876543210]⟩) (.leaf ⟨[15,52,104,161,208,274,321,529,642],0x124a8a93964815775287654376542635454030212301,[0x4127984653120,0x40a9658743120,0x3ef6589743120,0x40e9658741320,0x4257598642310,0x4268697543210]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,580,769],0x13a98a986805324737355240766541071246021521403,[0x3819867543021,0x3827986453120,0x3838974653210,0x3848976543210,0x3859875643210]⟩) (.leaf ⟨[15,49,84,98,152,193,274,416,548,769],0x31ba74689742817592876546356542532010033241,[0x4578957643201,0x4619684752310,0x4627984653120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,145,224,289,336,577],0x3a280195653a479768127465342918765764532651430210,[0x15e9758643210,0x18a8957463210,0x18a8597643210,0xf97896543210,0xf97986453210,0x1989758643210,0x19c8957463210,0x19c8597643210,0xf97896542310,0xf97986452310,0x1989758642310,0x19c8957462310,0x19c8597642310,0x19d9876543210]⟩) (.leaf ⟨[15,81,100,146,168,276,290,385,536,545,578],0x24437ab69a648958472533752166503112003124,[0x4844958673210,0x4848594762310]⟩)) (.leaf ⟨[15,82,97,145,168,196,276,290,560],0xb3190aa29609858448762435137527656541032413210,[0x3f19876543210,0x3749847563201,0x3c99784562310,0x3ce9874563210,0x3f79876453210,0x3f89876543210,0x3f99867543120]⟩)) (.node (.leaf ⟨[15,52,82,97,162,273,641,832],0x24b3aa08965195708768321476571653265345401223140,[0x25b9874563210,0x33a9867453210,0x1ab9867543210,0x1bf7986543210,0x1d09687453210,0x1c87986453210,0x2648964572310,0x3419867453210]⟩) (.leaf ⟨[15,50,84,97,152,194,273,292,552,641],0x4ba0912879754634864356010367162520253311204,[0x4539687543210,0x44d9785640231,0x4609876543210]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,168,273,448,656],0x14a598b3a53946338807265720645275164061520412103,[0x27c8974653210,0x28d9786543210,0x1f09786453120,0x2298976453021,0x2929786543120,0x2949874651230,0x2959786541320,0x2969786453210]⟩) (.leaf ⟨[15,50,84,145,224,289,322,648,784],0xa806352045307228b157843b429579b3947a9a816b1a0,[0x4159785643210,0x4338697453120,0x42e9647853120]⟩)) (.node (.leaf ⟨[15,56,82,97,145,162,276,580,800],0xba3399021054746786827536546321471756012542310,[0x3b48974651320,0x3b89785640321,0x3ba9867542301,0x3bd8967542310,0x3c29875643210]⟩) (.leaf ⟨[15,82,97,145,162,196,276,296,560,769],0x5a4931872860a59783164572431625643021542130,[0x46a9874653210,0x46b9847563210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,162,280,321],0,[0x749857643210,0x749586742301,0x7c9876543012,0x879678543021,0x949867543201,0x9e9685743210,0x9f9586743210,0x7c9785640321,0x9e9867542301,0x879765840312,0x949685742310,0x9f9857642301,0xa09876543210,0xa19687542310,0xa19865743201,0xa29658743210]⟩) (.leaf ⟨[15,50,88,145,196,292,321,545,642,784],0x1aa952798584063721736546257351650432131420,[0x4698957461320,0x46a9547861230]⟩)) (.leaf ⟨[15,52,81,104,161,194,274,388,536],0xb403a9982578484167546105265313750265312032104,[0x3ab9876543210,0x3698976452301,0x36d8974652031,0x3d99876543120,0x3da9875643201]⟩)) (.node (.leaf ⟨[15,84,97,146,168,273,560,770],0x1249ba9594806837783176542761455624654330221130,[0x2a57958642310,0x2bd9687543021,0x2759658743021,0x2db6859743012,0x2f99685741320,0x3027985641320,0x3089765843210,0x3098976543210]⟩) (.leaf ⟨[15,50,84,161,328,400,529,704,800],0x3a0975a09187862437654276157163456524421013320,[]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,280,546,896],0x34aa1290875360745761437659524618265765301212430,[0x1e39875643120,0x1f79785643021,0x2147985643102,0x20a9867541320,0x2029875641320,0x2247985642301]⟩) (.leaf ⟨[15,52,82,162,193,273,328,545,656],0x12a098a86936405787327165763145654254014323120,[0x4078697543210,0x3ae7985643120,0x4099746853210,0x4109786543210]⟩)) (.node (.leaf ⟨[15,50,145,224,289,336,577,896],0x3a12a99574668021486753438716258726435651430210,[0x2bc6798543210,0x2bc6978453210,0x2bc6798542310,0x2bc6978452310]⟩) (.leaf ⟨[15,52,98,146,161,280,321,529,580,896],0x4a13a2897985767021765354617625350312443120,[0x4626987452130,0x4709865742310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,194,289,641,784],0x3a19458a8459360762721873645872361547654540122310,[0xd18956743210,0x16d9875463210,0x1829857463210,0x1856798453210,0x1809584763210,0x1765974863210,0x1879547863210,0xd18956742310,0x16d9875462310,0x1829857462310,0x1856798452310,0x1809584762310,0x1765974862310,0x1879547862310,0x18a7985463210]⟩) (.leaf ⟨[15,50,84,104,145,164,280,321,545,578,896],0xa49a231978157863256572446356510320044321,[]⟩)) (.leaf ⟨[15,52,82,97,145,162,324,648,784],0x23ba7945180687397845726465312463561012524310,[0x3ba9876453201]⟩)) (.node (.leaf ⟨[15,50,81,161,194,276,608,769],0x453a1980628b37a8769124376587651426355410242310,[0x3297945683210,0x1b59857642310,0x1d46897542310,0x2a49687452310,0x2a69684752310,0x32a9657843210,0x32b7945682310,0x2a98957643210]⟩) (.leaf ⟨[15,52,88,98,146,161,321,388,529,770],0x3aa974542869147874187625631556252001310324,[0x44e6985743210,0x4549678453210,0x4556987542310,0x4567849653210,0x4579865743210]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,162,273,656,832],0x24aa9783536973536142807658174520561605401221403,[0x25e9875643012,0x2729867543201,0x2119786453210,0x2297986453201,0x27a9875643201,0x27f9867543201]⟩) (.leaf ⟨[15,50,97,168,208,273,324,532,642],0x13ba0926548896578217465375465234651421303210,[0x4347985641302,0x4376598743120,0x43b7698543210]⟩)) (.node (.leaf ⟨[15,50,84,97,145,194,280,292,672],0x1245093a70386a9985763425857162144763021521430,[0x36f9786543120,0x3899786543102,0x3b59875643201,0x3bb9876543210]⟩) (.leaf ⟨[15,52,88,145,162,289,324,530,608,896],0x2a93a9846785704167523654126565311042432310,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,81,100,161,280,656],0x14230a5b20a987a9369463742528176587653176540114320,[0xf69786542310,0xfc9875643210,0xdf9785643201,0x1117985643210,0x1089768542310,0x1199786542310,0x1269867543120,0x1279786543120,0xb18976451320,0x1079875641320,0x1177985641320,0xec9876543210,0x1289876543210,0x1299876543210]⟩) (.leaf ⟨[15,56,81,146,224,289,324,546,644,784],0xb769aa0304947826127532964158653a40b35b871a0,[0x4807986540321,0x4808679450321]⟩)) (.leaf ⟨[15,50,81,148,161,280,352,578,896],0x4a59a438792685021765467341573651652120332410,[0x3d88976543120,0x3e68976541320,0x3d39865741320]⟩)) (.node (.leaf ⟨[15,82,97,148,168,273,560,832],0x3a21a36058794885725634198765672543461540312210,[0x2b88957643120,0x2c49687543210,0x2919758643201,0x3048957643201,0x2e19687543120]⟩) (.leaf ⟨[15,50,81,100,152,322,385,545,644],0xa19042374876968485477356106153206552031322014,[0x3819685743120,0x3769685472310,0x39b6984572130,0x44a5976483120,0x4258967543210]⟩))) (.node (.node (.leaf ⟨[15,50,81,161,194,276,536,800],0x1493a0489a0789267858376152763545614653202121430,[0x2139876543120,0x2406985743012,0x24f7958643120,0x2138976541320,0x2409685740312,0x24f9758641320]⟩) (.leaf ⟨[15,82,97,145,162,276,296,560,580],0x4a9872150a9488356326754176575236415301243210,[0x40f8697543120,0x4168697453102,0x3be9874562310,0x4298976543201,0x42a9874653210,0x42b9876543210]⟩)) (.node (.leaf ⟨[15,56,98,146,161,276,321,529,580],0x43ba9918489664725847260531705361525201332014,[0x3906597843201,0x3948965742310,0x3729658741320,0x3847958641320,0x3986597842130,0x3a28796453120,0x3a39876543210]⟩) (.leaf ⟨[15,52,81,98,146,161,324,392,536,800],0x534aa2891708978564532564174636120213532410,[0x46e8947653021,0x4729865743210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,82,97,145,162,280,580],0x3b1a9a4282357987262585436156407106476310510432,[0x1ad9876543210,0x1af9876543201,0x1c19867543012,0x1d88976453201,0x1df8974653210,0x1e08976543201,0x1e19876543210,0x1e29875643210,0x1e39876543210]⟩) (.leaf ⟨[15,112,145,162,196,274,289,328,532,552,577],0x1a4953167a892877354246556236540323004211,[0x48b8659743210]⟩)) (.leaf ⟨[15,49,84,98,193,274,416,552,656],0xa40928540975836831674517346575622651120331240,[0x3f48796453210,0x3fc8796543201,0x3d39784562301,0x3fe9785643210]⟩)) (.node (.leaf ⟨[15,84,98,146,161,273,296,577],0x4aa2519833874936763521765487165465245400120123,[0x3339586743210,0x1b97895463120,0x3379648753120,0x34d8964753210,0x3249784563210,0x1cc7985642310,0x1a39854762310,0x34c9865742310,0x29b9876543210,0x29c9874653210,0x3519876543210]⟩) (.leaf ⟨[15,52,88,98,146,193,273,416,545,772],0xa21a89593866458021736537257615454302132410,[0x4638967542310]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,194,276,296,592],0x4a398b150a279467581376548723652615653402142130,[0x2a49687543210,0x2a69687543201,0x1dd9867453210,0x23f9786453120,0x2bf9857643201,0x2c79867542301,0x2c89867543210,0x2c99876543210]⟩) (.leaf ⟨[15,50,97,164,208,273,324,536,642],0x13ba0725598987487317645246565234651421303210,[0x3cf9687452130,0x4349658742130,0x43b9876453210]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,274,324,896],0x14a38249067a986075827561732556146534012312340,[0x36b9785643102,0x3b79687450123,0x3c69876543210]⟩) (.leaf ⟨[15,56,81,98,146,289,388,580,672,784],0x4aa998127654718376453765265465233102003421,[0x4729864571302,0x4729684751320]⟩)))))))

private def subTree_14 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,224,276,656],0x42b02393ab6a9a0987561872534396425871564187654011320,[0x369685743210,0x466985743210,0x489658743120,0x496598743120,0x369687543201,0x466987543201,0x489657843102,0x496597843102,0x476987543021,0x476985743012,0x4b9687543120,0x4e6987542310,0x4b9685743102,0x4e6985742301,0x4f9658743021,0x506598743021,0x519786543210,0x519785643201]⟩) (.leaf ⟨[15,84,98,152,161,304,321,386,529,548],0xa12a59381946854832765467357625540340120321,[0x4637984562130,0x47a9487563210,0x47b9874653120]⟩)) (.leaf ⟨[15,56,81,98,148,161,274,448,772],0x324ab49a981867570217653834565417652103322140,[0x37d9857643201,0x3c79875642301,0x3cf9857642310]⟩)) (.node (.leaf ⟨[15,81,98,148,161,304,448,530],0x310523ba909898475617832542467538765465124021130,[0x2b19867543210,0x2d18976543210,0x2718974653210,0x2df9867543210,0x2e18976543210,0x2898975643210,0x2e98957643210,0x2ee9876543210]⟩) (.leaf ⟨[15,56,97,162,208,273,388,530,580],0x1ba38ba5927814659786435375426546524032010321,[0x4127958643210,0x4129785643201,0x4299785640321,0x4297958640312,0x4007698540321,0x43e7698543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,152,161,274,800],0x3213ba9459780988652487354716526543716502211430,[0x1a99867543201,0x1eb9876543120,0x1dd9786543102,0x1f59876543210,0x1fb9768543021,0x2009867543210,0x1fc9786542301,0x20b9876542310,0x2109876543210,0x2119876543210]⟩) (.leaf ⟨[15,49,84,104,162,193,274,656,800],0x2a1908a40978785614875337462543656521302312140,[0x37e8974653201,0x4019857643210,0x3f89847652310]⟩)) (.node (.leaf ⟨[15,50,81,148,161,328,608,769],0x34b92a90576a3481679283651876257613544520114320,[0x2a39854763210,0x3419648753210,0x3427948653210,0x2679587463120,0x1d45987641320,0x3547948651230]⟩) (.leaf ⟨[15,50,88,97,145,194,276,416,548,769],0x4aa512639768498021537657416324761302532410,[0x46b8967542310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,49,100,146,336,416,536],0xa01943b9a5893708651384653257648675242761542201130,[0x1379865743210,0x1397985642130,0xef7958642310,0x1437698541320,0xec6978452301,0x13e7985643201,0x1467698542301,0x1497958643012,0x14c7698542031,0x13c9865740312,0x14d8976543210]⟩) (.leaf ⟨[15,56,81,100,148,162,274,385,545,578,772],0x2a34b95a67448695487652371635201312032014,[0x4829865743210,0x4849685743102,0x4846958473120]⟩)) (.leaf ⟨[15,81,98,146,161,280,292,532,704],0x13b0a4b27a46907895286154475363157652021334210,[0x3a37589643120,0x3a37598643102,0x3ea8976543210]⟩)) (.node (.leaf ⟨[15,49,82,100,148,162,193,769],0xba593724128161035617446280573076239875403654021,[0x1ac9865743210,0x1ac8965743210,0x1ac9856473210,0x1ac8956473210,0x1ac9874653210,0x1ac8974653210,0x1ac9847563210,0x1ac8947563210]⟩) (.leaf ⟨[15,82,100,145,162,276,289,577,896],0x2a79831745418a876923876543654654254103002231,[0x3799876543210,0x3af8795643120,0x3af8975463210,0x37b9854673210,0x37b9584763120,0x40c9876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,146,161,200,784],0xb124308925a896078948537262765437156364101534210,[0x1eb9874653201,0x1eb8974653201,0x1eb9847653210,0x1eb8947653210,0x1ec9867452310,0x1ec8967452310]⟩) (.leaf ⟨[15,81,98,148,161,200,274,292,560],0x19a208a96503767448321765873556416524013432210,[0x4099876543210,0x37c9847653201,0x37c9874563021,0x42d9876543210,0x4019876543210,0x4019867453120]⟩)) (.node (.leaf ⟨[15,52,88,145,224,274,289,577,642],0x1a513a28897948675734256387645263545020413021,[0x3779685743120,0x38c9658743120,0x39d6598743120,0x3b16987451320,0x3ad9658741320,0x3af6597841320]⟩) (.leaf ⟨[15,49,82,148,168,193,290,324,536,608],0x3a428a167899857015632654741563250413423210,[0x4719875643210,0x4618947652301,0x4749875643210]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,224,280,800],0xba33958279642822566450371085764716350174650114032,[0xb89685742310,0xc99875643210,0xb89658742130,0xc99857643120,0xb99658742103,0xca9857643102,0xb99685742013,0xca9875643012,0xcb9875640312,0xcb9857640132]⟩) (.leaf ⟨[15,49,82,162,196,292,321,400,536,608],0x148849a7b7b5923ba752465a9962332740606b38510,[0x4799845673210,0x4799486573201]⟩)) (.leaf ⟨[15,49,82,148,168,280,324,546,577],0x14a927a90685473465460852371560532615320312104,[0x36e9567842130,0x36e9658741203,0x3e19876541032]⟩)) (.node (.leaf ⟨[15,50,84,104,161,273,656,832],0xa4429388a6597075216754683514372645165410323210,[0x2939875643201,0x2c99768543210,0x2119687453021,0x2497986453021,0x2ea9768543120,0x3139768541320]⟩) (.leaf ⟨[15,49,82,100,152,162,321,641,770],0x3aa99484785816428471276057621056553012233104,[0x3819785643201,0x3607958643201,0x3919847653210,0x3609785462301,0x3817958462301,0x3918974562310]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,152,273,642,800],0x43325b91a980a749578164356827a12465765301122430,[0x1b59685743201,0x2009867543021,0x2309658743021,0x20f9785641320,0x2447985640321,0x2489865743210]⟩) (.leaf ⟨[15,49,82,100,162,280,385,577,656],0x4a13539a785217684726435982765563465102004231,[0x4079587642310,0x4258695743210,0x3b07986452310,0x37c9854762310,0x3f49876543210]⟩)) (.node (.leaf ⟨[15,49,82,100,152,162,276,321,641],0xb1a398a74962305375378240764065645121052211043,[0x3819785643201,0x3869786453120,0x3879876543210,0x3829875643210,0x3889875643210,0x3899876543210]⟩) (.leaf ⟨[15,52,82,162,193,289,324,400,529,552],0x132a9946a978157832876547535624654010320321,[0x45b7698453201,0x45b7958463120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,161,352,656,769],0x60729ba78320724506946a57323ba54987153486418119ba0,[0x15f9875643210,0x1897985643210,0x1899758463210,0xf89687543210,0xf86978453210,0x1999875643210,0x19b7985643210,0x19b9758463210,0xf89687542310,0xf86978452310,0x1999875642310,0x19b7985642310,0x19b9758462310]⟩) (.leaf ⟨[15,52,82,97,162,196,273,296,536,641,832],0x4a29317a89568607462173662515302134541320,[]⟩)) (.leaf ⟨[15,52,82,97,145,200,290,388,784],0x4a14597a387926075382654873561542615023134210,[0x39f9846753102,0x3739864753021,0x3d69876453210,0x3f89857463120]⟩)) (.node (.leaf ⟨[15,49,82,148,193,290,548,769],0x34b2a5976a1830837963584170652704562541502121043,[0x32d7968543210,0x32d9786543120,0x1c67598643210,0x1c65789643120,0x1c69875463210,0x1c68957463120,0x3439584763210,0x3445984763210,0x3448459673210,0x3435948763120]⟩) (.leaf ⟨[15,52,82,97,152,162,273,324,641,776],0xa907359484716842456270502363156161250033214,[]⟩))) (.node (.node (.leaf ⟨[15,50,84,97,168,273,656,832],0xb4915a83936643837208745827605716245061502412103,[0x2799875643201,0x28a9768543201,0x1f19786453120,0x2287986453021,0x2919867543120]⟩) (.leaf ⟨[15,81,98,148,161,304,448,530,776],0x1209aa950388475832765447635176516542134032210,[0x42f6978543102,0x3fa6975843102]⟩)) (.node (.leaf ⟨[15,50,88,97,145,194,276,416,548],0xba398416283754970821576753616426354201521430,[0x38e9876543210,0x38f9876543201,0x3be8957642310,0x3c19876543210,0x3c29876543210]⟩) (.leaf ⟨[15,52,81,146,196,289,322,546,641,784],0x4aa729518391758632948765735265541020343201,[0x45a9875463201,0x45a8957463210,0x4575974863201,0x4579547863210]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,145,280,642],0x2b3a4a188932797862527746350481765165463500141032,[0x759786543210,0x769685743201,0x7d9867543021,0x899786543021,0x958976543120,0x9e9657843021,0xa39876543210,0x869867541320,0xa48976542310,0x8c9865741320,0xa58975642310,0xa69867543210,0xa79876543210,0xa89865743210,0xa99875643210]⟩) (.leaf ⟨[15,50,84,168,193,273,352,545,656,770],0x164923578017bb95a8327279814a3474850a61b9a80,[0x47e8759463210,0x47e7895642310]⟩)) (.leaf ⟨[15,50,97,145,164,280,322,532,584],0xa42918847039678545746512206516350365012332104,[0x3976597841320,0x38b6958743102,0x3db8796541302,0x3dc8976543120]⟩)) (.node (.leaf ⟨[15,49,84,146,224,290,577,784],0x376290a8b8b340954b7156a2812b6356842a17405a719b0,[0x2a89857643210,0x2c17986543021,0x2de9857643102,0x2de8965743021,0x2fe7986543210,0x3039785643210,0x3069867543201,0x3088965743210]⟩) (.leaf ⟨[15,50,84,161,321,400,536,704,800],0x250ba9509837671427563871457625344165413032210,[0x4047985460321]⟩))) (.node (.node (.leaf ⟨[15,50,88,97,145,276,386,548],0xb41a3959898307827336504761527461065652402101243,[0x1c49587643210,0x1c67985643201,0x1a69865743021,0x1d89867540321,0x1f39687540321,0x22a9758643210,0x22b9678543102,0x22c9876543210,0x22d9786543210]⟩) (.leaf ⟨[15,52,98,161,208,274,321,529,648],0x129a8a93487814665237654376452765454030212301,[0x40a7984653120,0x40d9658743120,0x3f27598643120,0x3779687452310,0x4158697543210]⟩)) (.node (.leaf ⟨[15,49,193,336,416,608,656,769],0x1702a95a906388246173553217684648531724736540210,[]⟩) (.leaf ⟨[15,56,84,97,145,162,274,448,548,769],0x14b2a389a689658021746537517652453201421430,[0x45a7986543201,0x46e7986542130,0x4627968451320]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,100,152,161,769],0xb1339a25827a4065277642049563408635987165510411302,[0x1509875643210,0x1689875463210,0x1688975463210,0x1689857642310,0x1688957642310,0x769867543120,0x768967543120,0x1719867543120,0x1718967543120,0x769876451320,0x768976451320,0x1719876451320,0x1718976451320,0x18b9876543210,0x18b8976543210]⟩) (.leaf ⟨[15,56,82,100,145,162,276,321,392,545,704],0xba92783745161952845673536254510034422031,[0x4859678542310]⟩)) (.leaf ⟨[15,50,81,100,161,194,276,656,800],0x24a59a839437633780714256765001261564012521043,[0x3bb9874653201,0x3bf8974653201,0x3ec9857643210]⟩)) (.node (.leaf ⟨[15,49,82,162,193,352,400,769],0x54a31a2697986870219764533284751676324515034120,[0x2a99856743210,0x2a99865473210,0x2a99874563210,0x2a99847653210,0x2a99856742310,0x2a99865472310,0x2a99874562310,0x2a99847652310]⟩) (.leaf ⟨[15,56,81,100,148,162,274,289,578,641],0x13ba87244956947584876153615236250230130124,[0x4589678453210,0x44f9875642310,0x44d9786452301,0x44d9768542310,0x4559876543210,0x4599876543210]⟩))) (.node (.node (.leaf ⟨[15,52,81,146,196,289,546,784],0x34bba0981a0239467851238765421656745765301242130,[0x2637968543210,0x2639786543201,0x2229876453210,0x2228967453201,0x2829786543120,0x2837986543102,0x2839768543120,0x2827968543102]⟩) (.leaf ⟨[15,49,84,146,224,290,321,644,784],0x5886124ab72597369a372154123b4183a650b170a9b0,[0x4119785643201,0x4399876543201,0x43b9875643120,0x4359648753201]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,280,324,896],0x2143a98a0936984057835461576271264635012512430,[0x3b69876543210,0x3b79865742310,0x3b99785643021]⟩) (.leaf ⟨[15,56,81,146,161,290,324,532,608,896],0x2aa759487938503274651625745161351043243210,[0x4729876540321]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,104,161,273,656],0x4120a3978b9a7650968563815428753471642536540212130,[0xf48976543210,0x1079876543201,0xe29786543201,0x1178976543201,0xfd9768543210,0x1139786543210,0x8e9687453021,0xb17986453021,0x10a9768543120,0x11b9786543120,0x12a9768541320,0x12b9786541320,0x12c9786543210,0x12d9876543210,0x12e9876543210]⟩) (.leaf ⟨[15,56,81,146,224,289,388,546,580,784],0xab62968435640738b2351148a978a5132095ba71b90,[0x47c7968543210,0x47c9786543201,0x47f9786540321,0x47f7968540312]⟩)) (.leaf ⟨[15,52,81,146,161,280,352,578,896],0x2934aa985468454601726570165337501652021331024,[0x3bf9865743021,0x3e78976541320,0x3c89865741320]⟩)) (.node (.leaf ⟨[15,82,100,152,161,273,560,832],0x1ab49280a9658785217654736154672543365430213210,[0x2e19687453201,0x27f9758642310,0x3108957642301,0x3119758642130,0x3178957642031,0x2c59687541320]⟩) (.leaf ⟨[15,50,84,168,193,273,322,545,644],0x19aa90647824734648750761532065562135313202104,[0x3909687453120,0x3975978641230,0x3985964781230,0x44a7854963120]⟩))) (.node (.node (.leaf ⟨[15,81,98,146,161,276,536,800],0x4b3aa19672850948971375462873655632651402124130,[0x2149865743210,0x2416985743102,0x2416958743120,0x2148965742310,0x2419685741302,0x2419658741320,0x2509865743210,0x2508965742310]⟩) (.leaf ⟨[15,50,81,161,194,292,328,400,532],0xb09a87251938804746342765176552636154301243210,[0x40e9487653210,0x4169486753201,0x3e49876453210,0x4299857643201,0x42a9876543210]⟩)) (.node (.leaf ⟨[15,52,88,146,161,290,321,529,608],0x4aa29318094779586137564872453261565031324210,[0x3749875643120,0x3959768543210,0x3857968543120,0x39c8697453120,0x3a09768542310,0x3a17968541320,0x3a28697451320,0x3a49876543210]⟩) (.leaf ⟨[15,49,82,148,162,193,292,328,536,608],0x4aa952187349558082641376671476230312534210,[0x46b9875643210,0x46a9876543201,0x4729876543210]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,52,81,98,146,161,280,772],0xba174623823957098258287504645163076164301541032,[0x1ac9865743021,0x1e49876542310,0x1e59876542310,0x1e69876542301,0x1e69867542310,0x1e79876543210,0x1e89876543210]⟩) (.leaf ⟨[15,56,82,164,193,273,352,386,545,580,656],0xb30639028aa82915a849462b54819757b70a13670,[0x48b8754963210]⟩)) (.leaf ⟨[15,52,81,162,200,274,289,608,656],0x24b0a1906a95746783276538725451631654303412210,[0x3ec9785463120,0x3ec9758643102,0x3f59678453210,0x3fd9678452310]⟩)) (.node (.leaf ⟨[15,81,98,148,161,274,552,769],0xa9413a6928734938763582756417265465415401220013,[0x32f6948572310,0x1ca8597463210,0x3369584763210,0x34b6984573210,0x33c8954671320,0x3388594672310,0x3288549761320,0x3529765843210,0x3537965482310]⟩) (.leaf ⟨[15,52,88,98,146,193,273,416,545,832],0x1aa293889786702167543476155623454301241320,[0x4668967543210,0x4648967542310]⟩))) (.node (.node (.leaf ⟨[15,50,97,145,194,292,336,536],0xb0a31450389724987652476358671541256736510242130,[0x2a58697543210,0x2a79786543201,0x2bd8974653201,0x2c78957643210,0x1e29867452310,0x2be9857642301,0x2ca9876453210,0x2cb9876543210]⟩) (.leaf ⟨[15,49,84,168,193,274,352,546,656],0x43541b723b8a29668ab5421b35475921927069861ab0,[0x4207698543210,0x4359867453120,0x43b8697543201,0x4358976541320,0x43b6879452301]⟩)) (.node (.leaf ⟨[15,50,84,97,145,168,322,388,536],0x140a399a8897474265842750326565130651302123104,[0x39b9876543210,0x3828957642301,0x3708967452031,0x3cd9876543210,0x3ce9856743120]⟩) (.leaf ⟨[15,52,81,98,146,289,448,584,672,784],0x3a95a9475486218765187625635172652103002134,[]⟩)))))))

private def subTree_15 : BTree Row :=
  (.node (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,162,193,769],0x3bb32a91a91491587184678472063542876503762565034021,[0x529857643210,0x539875643210,0x538975643210,0x529875463210,0x539857463210,0x538957463210,0x539864753210,0x538964753210,0x539846573210,0x538946573210,0x529857642310,0x539875642310,0x538975642310,0x529875462310,0x539857462310,0x538957462310,0x539864752310,0x538964752310,0x539846572310,0x538946572310,0x549857643210,0x548957643210,0x549875463210,0x548975463210]⟩) (.leaf ⟨[15,82,104,148,161,304,321,386,529,548],0x21a589a51964834832746567257635544003123021,[0x46b7948652130,0x47a8679453120,0x47b8965743210]⟩)) (.leaf ⟨[15,56,84,97,145,162,274,704,772],0x3a10a9458942076586123765473565427651203123140,[0x3cb9785640321,0x3ba9758641302]⟩)) (.node (.leaf ⟨[15,82,97,148,162,273,560,832],0x321a9480a9583658219876547563246715465340221130,[0x2a08957643210,0x2d19786453210,0x2e19786452310,0x28e9865743201,0x2ea9857643201,0x2ec8957643201]⟩) (.leaf ⟨[15,52,81,162,200,274,352,545,656],0x2547108a2a393b08158b42476891b6386954176975ba0,[0x4139768453210,0x4137986543201,0x42a7986543120,0x42a9768453102,0x4336789453210,0x43e8796542310]⟩))) (.node (.node (.leaf ⟨[15,52,81,98,152,161,274,448],0,[0x1cf9867543210,0x1aa9857642301,0x1f69875643210,0x2019857643210,0x2059876543210,0x2079786542310,0x2099867542310,0x20c9875642310,0x20e9876542310,0x2109876543210]⟩) (.leaf ⟨[15,50,88,161,196,273,322,548,656],0x5a10a2947837705669386154426527531645034312210,[0x3a28975643120,0x3d49687450321,0x3f79647850321,0x3fb8596742301]⟩)) (.node (.leaf ⟨[15,50,84,97,145,416,704,769],0x4a3953b84a267605218796439471658736251521043210,[0x2689784653210,0x2687986453120,0x1d59687542310,0x1d56985742130,0x2b97986452310,0x2b99784652130]⟩) (.leaf ⟨[15,49,88,98,146,193,276,416,548,769],0x5a49a1698762583032174674526743162301321540,[0x46a8957642310]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,81,104,146,276,416,560],0x5b2a4b98a860393657135641274568617453726540132210,[0x1428957643210,0x1428597643120,0xed9685743201,0x1347985642301,0x1458597643102,0xed9865743021,0x1347895642031,0x1458957643012,0x14c8957640312,0x14c8597640132,0x14d9875642310,0x14d9785642130]⟩) (.leaf ⟨[15,49,84,104,152,164,194,274,321,546,641],0x1aa5794249683458462517136372602301530214,[0x4829876543210,0x4839867542310]⟩)) (.leaf ⟨[15,84,97,152,162,273,292,530,704],0x2410a8b47396a07985736154872565241653033412210,[0x3959685743201,0x3ea7968451302,0x3d49685741230,0x3e57598641032]⟩)) (.node (.leaf ⟨[15,52,82,97,145,162,324,769],0xb1539a24720969682782583740516476301365401513402,[0x31f8967543021,0x1a29785643120,0x1ad8976543210,0x1ae9785463120,0x1af8976453210,0x1b19864753210,0x1c39874653120,0x3209876543210,0x3219876543210,0x2619874653210]⟩) (.leaf ⟨[15,50,88,100,145,289,388,577,642],0x2ab34493876a76396358276547154652454100122103,[0x35d9784563210,0x3606985743120,0x3719857461230,0x3767985461320,0x44b7849653210,0x4238976543210]⟩))) (.node (.node (.leaf ⟨[15,52,82,97,145,162,328,784],0xa4389301205989287682457635723641674716501543210,[0x1d79874653120,0x2138974653120,0x25c9867543201,0x25d8967543201,0x1ed8976452301,0x25f8967542310,0x2609874653210]⟩) (.leaf ⟨[15,81,98,146,164,276,289,560,584],0x3b2a9b1781875a496826354576475246354010320321,[0x40a8967453210,0x40a8697543201,0x42d9678543021,0x42e9874653210,0x42f9876543210]⟩)) (.node (.leaf ⟨[15,52,88,97,145,162,274,448,769],0x43ba1298969486580217465671354765235201341320,[0x3629875642301,0x3a19875643210,0x3ad9857643210,0x3789678542310,0x39e9876542310,0x3b09857642310]⟩) (.leaf ⟨[15,56,84,97,145,194,274,416,548,776],0x3a41a2789679857073541563645226152403143210,[]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,49,82,148,280,608,896],0x34a59a2962724836521036577853060176458761540141302,[0xba9865743210,0xba9685742310,0xba9867543201,0xba9687542301,0xba9578641032,0xba9576841023,0xba9758640132,0xba9756840123]⟩) (.leaf ⟨[15,81,98,146,164,276,289,560,584,896],0xa32a91196584583276547564672546534010320321,[]⟩)) (.leaf ⟨[15,56,82,97,145,276,386,548,704],0x14a09838a247065975837516246556346521012343120,[0x3ac9587643210,0x3ca9685740321,0x3e19578643210]⟩)) (.node (.leaf ⟨[15,52,97,145,194,290,336,536],0x40189a2a94a839087561376543762547254654120313210,[0x2b68697543210,0x2d28974653120,0x2f09758643120,0x2878957643120,0x2fd9786543120,0x2019867452310,0x2fb9857642310,0x2eb9876453210,0x3169876543210]⟩) (.leaf ⟨[15,49,82,100,152,290,385,577,642],0xba398489153236776341247658721656554102004213,[0x35c9578643201,0x35c5976843210,0x4475794683210,0x3615986472301,0x3619584672310,0x4466549872310,0x4079857642310]⟩))) (.node (.node (.leaf ⟨[15,52,88,146,161,273,352,578],0x2031a9b087a949846578453164726537625316510423210,[0x2019865743021,0x1e79658743120,0x2208957643120,0x2359687543120,0x2428976540321,0x2059658741320,0x2408957641320,0x2469586741320,0x2489876543210]⟩) (.leaf ⟨[15,49,98,164,208,274,385,536,577],0x2ab94a38473926576817564387654653454100121032,[0x4067958643210,0x40d9684753210,0x4236598743210,0x3ad9678452310,0x40a9684752310,0x4279786453210]⟩)) (.node (.leaf ⟨[15,52,81,98,146,161,280,580,769],0xb3a294817705397636358470625146054612021521403,[0x35c9758643120,0x36d7986453120,0x38a8974653210,0x38b8967543210,0x38c9875643210]⟩) (.leaf ⟨[15,52,98,146,193,280,289,529,580,896],0x4a23a9147816498532876557627635651020430231,[0x45f9867452310,0x4606897452130]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,82,97,176,273,641,800],0x265ab37a9065917491289437638712465873265454130210,[0x18a9648753210,0xf95987643120,0x1969864753210,0x18f9684753210,0x1976894753210,0x19c9648753120,0xf95987641320,0x1969864752310,0x18f9684752310,0x1976894752310,0x19c9648751320,0x19d9765843210]⟩) (.leaf ⟨[15,82,100,148,162,193,273,296,536,545,832],0x1a59a027689703862715463163255401432345210,[]⟩)) (.leaf ⟨[15,52,81,98,161,274,388,584,656],0x1a20a7543967906548734625873526516541012334210,[0x3f29687543210,0x3ca9687453201,0x3fa9786543210]⟩)) (.node (.leaf ⟨[15,50,84,161,194,273,296,577],0x1a33a795804952863674302176580264576515404221103,[0x32f8597642310,0x1ca7896453120,0x3459748653210,0x3398964753210,0x3238697543120,0x1a29857642310,0x1c57896542310,0x3439875642310,0x29d9875643210,0x3469876543210]⟩) (.leaf ⟨[15,52,82,97,152,162,273,324,641,800],0x3aa259718709467581463523647621450153322410,[0x4609875643210]⟩))) (.node (.node (.leaf ⟨[15,50,81,148,161,328,608,784],0x5aa9316095884778234765127365673452461520124310,[0x2609864753201,0x27f9658743201,0x2808957643210,0x27e9786543120,0x2958957641230]⟩) (.leaf ⟨[15,50,81,100,161,280,388,578,656],0x2910384aa975704658347615875365421625031232410,[0x4259687543210,0x3d27986452310,0x3ce9864751230,0x3fc9876453210]⟩)) (.node (.leaf ⟨[15,56,82,97,145,162,276,580,896],0x24aa33990541876056813726546367217654012512340,[0x3b49865741320,0x3b99785640321]⟩) (.leaf ⟨[15,52,81,98,146,324,385,545,648,784],0x4a94a9137521868738765472545632651203004231,[0x4639587463120]⟩)))))) (.node (.node (.node (.node (.node (.node (.leaf ⟨[15,50,84,97,152,273,642],0x24a019398b8672a4826752937650871345165460350411032,[0x729685743201,0x889867543021,0x7e9687543120,0x968976543012,0x9f9657843021,0xa39785643120,0x899687541320,0xaa8976540312,0x8d9685741320,0xab8975640312,0xac9678542310,0xad9867542310,0xae9876543210,0xaf9865743210,0xb09875643210]⟩) (.leaf ⟨[15,49,84,104,146,290,385,577,672,784],0x421aa4890575389187265374616734265013213240,[]⟩)) (.leaf ⟨[15,52,88,145,162,289,324,530,608],0x4aa16548039728975832765165372456514032312140,[0x38c7968543012,0x3d99768542130,0x3cf7968541302,0x3db8697541032,0x3dd9876543210]⟩)) (.node (.leaf ⟨[15,49,148,193,290,336,530,608],0x5a193a3079278587219487653476516543462541021230,[0x2a96598743210,0x2df7598643102,0x2fa8967543210,0x3049658743210,0x3056958743210,0x3077598642301,0x30a9867543210]⟩) (.leaf ⟨[15,49,82,100,148,162,321,641,770],0x2459aa936830138537648071456201267654012254103,[0x3819876543210,0x35c7958643201,0x35c9785463201,0x3818967453210,0x35a9854763210,0x3908974563210,0x3909847653210]⟩))) (.node (.node (.leaf ⟨[15,56,82,97,145,276,386,548],0xb40a3912889347586335774216567502654016510242103,[0x1c59587643120,0x1a29865743021,0x1db9865740321,0x1f99685740321,0x2157985641230,0x22b9857641320,0x22e9578641032,0x22f9876543210,0x2309786543210]⟩) (.leaf ⟨[15,52,82,162,193,273,352,545,656],0x3700432899a16bb1a2b65389175ba649a586697ab1840,[0x4088697543210,0x40b8975643210,0x40b9857463210,0x4119876543210,0x4138976543210,0x4139867453210,0x4159876543210]⟩)) (.node (.leaf ⟨[15,52,88,98,146,161,273,577,770],0xa98314908624784567640765211037655325210310324,[0x35a9865743210,0x35b9685743210,0x35c9867543210,0x35d8976543210,0x35e9687542310,0x35f7986452310,0x3609867542310,0x3618975642310,0x3629875642310]⟩) (.leaf ⟨[15,52,88,97,162,196,274,385,529,800],0x3aa892519867487021746565234615530412432310,[0x45a8975643201,0x4709857643120]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,50,81,100,152,289,641],0x14a209b38a287589629824347605071365763541650114302,[0x1679875643210,0x1519785463210,0x1697984653210,0x16f9768542310,0x1709876543210,0x729687543120,0x747986543120,0x1729867543120,0x1739876453120,0x777986451320,0x1719785461230,0x1588975641320,0x1839876541320,0xf69876542310,0x18c9876543210,0x18d9876453210]⟩) (.leaf ⟨[15,56,84,98,146,193,273,292,545,648,832],0x4a29a37988161753654726565235410340240321,[]⟩)) (.leaf ⟨[15,56,81,98,146,161,324,644,784],0x5aa99438630128648274165357671656324012524130,[0x3b49854762310,0x3d48974651302,0x3d49847651320]⟩)) (.node (.leaf ⟨[15,49,82,162,193,352,656,769],0x7188a025b57503a40612734a536a98247496393b96a7810,[0x2a89785643210,0x2a87958463210,0x2a87964853210,0x2a89746583210,0x2a89785642310,0x2a87958462310,0x2a87964852310,0x2a89746582310]⟩) (.leaf ⟨[15,56,82,100,148,193,273,290,545,642],0xba9288143946645475183765762125530130230124,[0x44e9687543120,0x44c9784652310,0x4507984562310,0x4549768542310,0x4529876543210,0x45a9876453210]⟩))) (.node (.node (.leaf ⟨[15,50,81,100,152,161,322,784],0x14aa3709509538476289287653724655614653102211430,[0x2648967542301,0x2849876543210,0x2859876543210,0x1fb9786452301,0x2008976451320,0x2229874651302,0x27a9874653210]⟩) (.leaf ⟨[15,84,97,145,162,304,448,530,772],0x210a39a80975864731487625853476526451234012310,[0x4366978543201,0x43a6985743120,0x4026958743201]⟩)) (.node (.leaf ⟨[15,50,81,100,152,161,194,276,552],0x2ba901893478435383656452476001271576025211043,[0x3839876543210,0x38a9876543201,0x3638947563012,0x3639874650312,0x3bc9876543210,0x3bc8967452310]⟩) (.leaf ⟨[15,49,82,148,162,280,321,552,580,896],0x7aa219487937087531652465563165420123443210,[0x4629687542031,0x4629865740213]⟩))))) (.node (.node (.node (.node (.node (.leaf ⟨[15,50,97,164,208,273,536],0x40ab03a184792898575623576437615412765465431202130,[0xf57968543210,0xfe9786543210,0x1097986542301,0x1129768543201,0x1187968543201,0xe37698542310,0x12f9786543120,0x1307986543021,0x1317698543120,0x999687451320,0x10b9786541320,0x11a9768541320,0x1329786453210,0x1339876542310,0x1349867543210]⟩) (.leaf ⟨[15,49,82,162,196,280,321,552,641,772],0x4ba2096489365747841025631261706535211303204,[]⟩)) (.leaf ⟨[15,52,81,152,162,289,324,530,608],0x4ab19a48029683985127645651237457635023213140,[0x37d7968543210,0x38f7968543012,0x3e48697543120,0x3e89876543210]⟩)) (.node (.leaf ⟨[15,50,81,148,200,289,608,784],0x2a513480b57a3769927645186345873962461540212310,[0x2b98956743120,0x2c89785643201,0x2ea9658743201,0x3058956743201,0x2899685743120]⟩) (.leaf ⟨[15,52,81,98,146,289,448,641,772],0x24ba9183959767804328746154752165365130224130,[0x3a19587643210,0x3ac6978543210,0x3779857463210,0x3996897453120,0x4256894573210]⟩))) (.node (.node (.leaf ⟨[15,81,98,146,164,276,289,536],0x201a399a363984584758310726547617650652441201203,[0x1ca8759643120,0x1ca8597643201,0x1ca8975643012,0x21d9865743102,0x21d9586743210,0x21d9658743021,0x2519876543210,0x2529876543102,0x2529687543210,0x2529768543021]⟩) (.leaf ⟨[15,50,81,161,194,276,328,548,656],0x2410a9a86398904657837254761565321465021343210,[0x4108697543120,0x4179786543201]⟩)) (.node (.leaf ⟨[15,52,82,97,152,290,385,529,704],0x4b2a938a459186870137465721653562465031322140,[0x3959785643120,0x39d9687543210,0x39e7986541320,0x39f9785641320,0x3a39687542310]⟩) (.leaf ⟨[15,50,84,97,145,194,280,416,548,832],0x35a49a2798846747016352560162301650312532104,[0x4728967543201]⟩)))) (.node (.node (.node (.node (.leaf ⟨[15,56,81,98,146,161,276,548],0x45a309a1722938692485267150476350867134601541032,[0x1b09876543210,0x1b09867543201,0x1a09876543021,0x1d69876542310,0x1d89876542301,0x1d88976452310,0x1d89867542310,0x1d88967452301,0x1e49876543210,0x1e99876543210,0x1e98967453210,0x1ea9876543210,0x1ea8967453210]⟩) (.leaf ⟨[15,49,82,162,193,276,352,392,548,584,656],0xb20783028547366a829473598a13799b5561a17b0,[0x48b9876543210,0x48a5489763102]⟩)) (.leaf ⟨[15,52,97,145,162,274,328,592,896],0x269aa948651708432876517462575136354301241230,[0x3ec9865743021,0x3de9876452310]⟩)) (.node (.leaf ⟨[15,52,81,146,224,289,322,641],0x214a3b98a8463915769287365437654276545400212301,[0x2979876453210,0x2aa9864753210,0x2999647853210,0x3509876543210,0x1cf9587642310,0x1cd8957643210,0x2b68967453210,0x2af9864753210,0x29c9547862310,0x3529875643210,0x2b09876543210]⟩) (.leaf ⟨[15,52,81,98,146,161,196,280,552,769],0xa954901732835637346764052411026870126254103,[]⟩))) (.node (.node (.leaf ⟨[15,81,98,146,161,276,560,776],0x39ba21a9a7408935748273654876511654652310243210,[0x26a9865743210,0x2c07985643102,0x2c07958643120,0x2c69865742310,0x2cc9765843210,0x2cd8976543210]⟩) (.leaf ⟨[15,49,104,148,193,290,336,530,896],0x30ab4a829890658712736571465365414625130232410,[0x3dd7986453012,0x4368975643120]⟩)) (.node (.leaf ⟨[15,50,88,97,145,164,276,578,776],0xb921a4087894568437462365375051620615032132104,[0x3889857643201,0x3cf9875643120]⟩) (.leaf ⟨[15,49,82,148,193,290,328,548,648,784],0xba4991738727065683541265741565320241343210,[]⟩)))))))

private def rowsTree : BTree Row :=
  (.node (.node (.node (.node subTree_0 subTree_8) (.node subTree_4 subTree_12)) (.node (.node subTree_2 subTree_10) (.node subTree_6 subTree_14))) (.node (.node (.node subTree_1 subTree_9) (.node subTree_5 subTree_13)) (.node (.node subTree_3 subTree_11) (.node subTree_7 subTree_15))))

set_option maxHeartbeats 256000000 in
private def all_rows_checked_wrap : PLift (∀ idx < rowsCount, checkIdx [3] 10 rowsCount rowsTree idx = true) := PLift.up (by
  have c0 : checkRange [3] 10 1165 rowsTree 0 16 = true := by decide +kernel
  have c1 : checkRange [3] 10 1165 rowsTree 16 16 = true := by decide +kernel
  have c2 : checkRange [3] 10 1165 rowsTree 32 16 = true := by decide +kernel
  have c3 : checkRange [3] 10 1165 rowsTree 48 16 = true := by decide +kernel
  have c4 : checkRange [3] 10 1165 rowsTree 64 16 = true := by decide +kernel
  have c5 : checkRange [3] 10 1165 rowsTree 80 16 = true := by decide +kernel
  have c6 : checkRange [3] 10 1165 rowsTree 96 16 = true := by decide +kernel
  have c7 : checkRange [3] 10 1165 rowsTree 112 16 = true := by decide +kernel
  have c8 : checkRange [3] 10 1165 rowsTree 128 16 = true := by decide +kernel
  have c9 : checkRange [3] 10 1165 rowsTree 144 16 = true := by decide +kernel
  have c10 : checkRange [3] 10 1165 rowsTree 160 16 = true := by decide +kernel
  have c11 : checkRange [3] 10 1165 rowsTree 176 16 = true := by decide +kernel
  have c12 : checkRange [3] 10 1165 rowsTree 192 16 = true := by decide +kernel
  have c13 : checkRange [3] 10 1165 rowsTree 208 16 = true := by decide +kernel
  have c14 : checkRange [3] 10 1165 rowsTree 224 16 = true := by decide +kernel
  have c15 : checkRange [3] 10 1165 rowsTree 240 16 = true := by decide +kernel
  have c16 : checkRange [3] 10 1165 rowsTree 256 16 = true := by decide +kernel
  have c17 : checkRange [3] 10 1165 rowsTree 272 16 = true := by decide +kernel
  have c18 : checkRange [3] 10 1165 rowsTree 288 16 = true := by decide +kernel
  have c19 : checkRange [3] 10 1165 rowsTree 304 16 = true := by decide +kernel
  have c20 : checkRange [3] 10 1165 rowsTree 320 16 = true := by decide +kernel
  have c21 : checkRange [3] 10 1165 rowsTree 336 16 = true := by decide +kernel
  have c22 : checkRange [3] 10 1165 rowsTree 352 16 = true := by decide +kernel
  have c23 : checkRange [3] 10 1165 rowsTree 368 16 = true := by decide +kernel
  have c24 : checkRange [3] 10 1165 rowsTree 384 16 = true := by decide +kernel
  have c25 : checkRange [3] 10 1165 rowsTree 400 16 = true := by decide +kernel
  have c26 : checkRange [3] 10 1165 rowsTree 416 16 = true := by decide +kernel
  have c27 : checkRange [3] 10 1165 rowsTree 432 16 = true := by decide +kernel
  have c28 : checkRange [3] 10 1165 rowsTree 448 16 = true := by decide +kernel
  have c29 : checkRange [3] 10 1165 rowsTree 464 16 = true := by decide +kernel
  have c30 : checkRange [3] 10 1165 rowsTree 480 16 = true := by decide +kernel
  have c31 : checkRange [3] 10 1165 rowsTree 496 16 = true := by decide +kernel
  have c32 : checkRange [3] 10 1165 rowsTree 512 16 = true := by decide +kernel
  have c33 : checkRange [3] 10 1165 rowsTree 528 16 = true := by decide +kernel
  have c34 : checkRange [3] 10 1165 rowsTree 544 16 = true := by decide +kernel
  have c35 : checkRange [3] 10 1165 rowsTree 560 16 = true := by decide +kernel
  have c36 : checkRange [3] 10 1165 rowsTree 576 16 = true := by decide +kernel
  have c37 : checkRange [3] 10 1165 rowsTree 592 16 = true := by decide +kernel
  have c38 : checkRange [3] 10 1165 rowsTree 608 16 = true := by decide +kernel
  have c39 : checkRange [3] 10 1165 rowsTree 624 16 = true := by decide +kernel
  have c40 : checkRange [3] 10 1165 rowsTree 640 16 = true := by decide +kernel
  have c41 : checkRange [3] 10 1165 rowsTree 656 16 = true := by decide +kernel
  have c42 : checkRange [3] 10 1165 rowsTree 672 16 = true := by decide +kernel
  have c43 : checkRange [3] 10 1165 rowsTree 688 16 = true := by decide +kernel
  have c44 : checkRange [3] 10 1165 rowsTree 704 16 = true := by decide +kernel
  have c45 : checkRange [3] 10 1165 rowsTree 720 16 = true := by decide +kernel
  have c46 : checkRange [3] 10 1165 rowsTree 736 16 = true := by decide +kernel
  have c47 : checkRange [3] 10 1165 rowsTree 752 16 = true := by decide +kernel
  have c48 : checkRange [3] 10 1165 rowsTree 768 16 = true := by decide +kernel
  have c49 : checkRange [3] 10 1165 rowsTree 784 16 = true := by decide +kernel
  have c50 : checkRange [3] 10 1165 rowsTree 800 16 = true := by decide +kernel
  have c51 : checkRange [3] 10 1165 rowsTree 816 16 = true := by decide +kernel
  have c52 : checkRange [3] 10 1165 rowsTree 832 16 = true := by decide +kernel
  have c53 : checkRange [3] 10 1165 rowsTree 848 16 = true := by decide +kernel
  have c54 : checkRange [3] 10 1165 rowsTree 864 16 = true := by decide +kernel
  have c55 : checkRange [3] 10 1165 rowsTree 880 16 = true := by decide +kernel
  have c56 : checkRange [3] 10 1165 rowsTree 896 16 = true := by decide +kernel
  have c57 : checkRange [3] 10 1165 rowsTree 912 16 = true := by decide +kernel
  have c58 : checkRange [3] 10 1165 rowsTree 928 16 = true := by decide +kernel
  have c59 : checkRange [3] 10 1165 rowsTree 944 16 = true := by decide +kernel
  have c60 : checkRange [3] 10 1165 rowsTree 960 16 = true := by decide +kernel
  have c61 : checkRange [3] 10 1165 rowsTree 976 16 = true := by decide +kernel
  have c62 : checkRange [3] 10 1165 rowsTree 992 16 = true := by decide +kernel
  have c63 : checkRange [3] 10 1165 rowsTree 1008 16 = true := by decide +kernel
  have c64 : checkRange [3] 10 1165 rowsTree 1024 16 = true := by decide +kernel
  have c65 : checkRange [3] 10 1165 rowsTree 1040 16 = true := by decide +kernel
  have c66 : checkRange [3] 10 1165 rowsTree 1056 16 = true := by decide +kernel
  have c67 : checkRange [3] 10 1165 rowsTree 1072 16 = true := by decide +kernel
  have c68 : checkRange [3] 10 1165 rowsTree 1088 16 = true := by decide +kernel
  have c69 : checkRange [3] 10 1165 rowsTree 1104 16 = true := by decide +kernel
  have c70 : checkRange [3] 10 1165 rowsTree 1120 16 = true := by decide +kernel
  have c71 : checkRange [3] 10 1165 rowsTree 1136 16 = true := by decide +kernel
  have c72 : checkRange [3] 10 1165 rowsTree 1152 13 = true := by decide +kernel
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
  have m0_29 := checkRange_add rfl rfl c58 c59
  have m0_30 := checkRange_add rfl rfl c60 c61
  have m0_31 := checkRange_add rfl rfl c62 c63
  have m0_32 := checkRange_add rfl rfl c64 c65
  have m0_33 := checkRange_add rfl rfl c66 c67
  have m0_34 := checkRange_add rfl rfl c68 c69
  have m0_35 := checkRange_add rfl rfl c70 c71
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
  have m1_14 := checkRange_add rfl rfl m0_28 m0_29
  have m1_15 := checkRange_add rfl rfl m0_30 m0_31
  have m1_16 := checkRange_add rfl rfl m0_32 m0_33
  have m1_17 := checkRange_add rfl rfl m0_34 m0_35
  have m2_0 := checkRange_add rfl rfl m1_0 m1_1
  have m2_1 := checkRange_add rfl rfl m1_2 m1_3
  have m2_2 := checkRange_add rfl rfl m1_4 m1_5
  have m2_3 := checkRange_add rfl rfl m1_6 m1_7
  have m2_4 := checkRange_add rfl rfl m1_8 m1_9
  have m2_5 := checkRange_add rfl rfl m1_10 m1_11
  have m2_6 := checkRange_add rfl rfl m1_12 m1_13
  have m2_7 := checkRange_add rfl rfl m1_14 m1_15
  have m2_8 := checkRange_add rfl rfl m1_16 m1_17
  have m3_0 := checkRange_add rfl rfl m2_0 m2_1
  have m3_1 := checkRange_add rfl rfl m2_2 m2_3
  have m3_2 := checkRange_add rfl rfl m2_4 m2_5
  have m3_3 := checkRange_add rfl rfl m2_6 m2_7
  have m3_4 := checkRange_add rfl rfl m2_8 c72
  have m4_0 := checkRange_add rfl rfl m3_0 m3_1
  have m4_1 := checkRange_add rfl rfl m3_2 m3_3
  have m5_0 := checkRange_add rfl rfl m4_0 m4_1
  have m6_0 := checkRange_add rfl rfl m5_0 m3_4
  intro idx hidx
  exact checkRange_mem m6_0 (Nat.zero_le _) hidx)

private theorem all_rows_checked : ∀ idx < rowsCount, checkIdx [3] 10 rowsCount rowsTree idx = true :=
  all_rows_checked_wrap.down

private theorem init_row_0 : (rowsTree.get? 0).map Row.blocks = some [15,49,193,769] := by decide
private theorem init_row_1 : (rowsTree.get? 1).map Row.blocks = some [15,49,82,148,280] := by decide
private theorem init_row_2 : (rowsTree.get? 2).map Row.blocks = some [15,49,82,148,784] := by decide

set_option maxHeartbeats 800000 in
private theorem solve : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro L hsize hlin hcov hle5 hLcard hm4 hw10 hm5_0 hm4_1 hdeg4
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
  obtain ⟨v, hv4⟩ := hdeg4
  let Bv := L.filter fun b => 3 ≤ b.card ∧ v ∈ b
  have hBv_disj : ∀ T1 ∈ Bv, ∀ T2 ∈ Bv, T1 ≠ T2 → Disjoint (T1.erase v) (T2.erase v) := by
    intro T1 h1 T2 h2 hne
    rw [Finset.disjoint_left]; intro z hz1 hz2
    have hzv : z ≠ v := (Finset.mem_erase.mp hz1).1
    have hsub : ({v, z} : Finset (Fin 12)) ⊆ T1 ∩ T2 := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp h1).2.2, (Finset.mem_filter.mp h2).2.2⟩
      · exact Finset.mem_inter.mpr ⟨(Finset.mem_erase.mp hz1).2, (Finset.mem_erase.mp hz2).2⟩
    have := Finset.card_le_card hsub; rw [Finset.card_pair hzv.symm] at this
    have := hlin T1 (Finset.mem_filter.mp h1).1 T2 (Finset.mem_filter.mp h2).1 hne
    omega
  by_cases hvB : v ∈ B
  · -- Subcase 2a: v in B -> seed 0: [15, 49, 193, 769]
    have hB_Bv : B ∈ Bv := Finset.mem_filter.mpr ⟨hBL, by omega, hvB⟩
    have her3 : (Bv.erase B).card = 3 := by rw [Finset.card_erase_of_mem hB_Bv, hv4]
    obtain ⟨T1, T2, T3, h12, h13, h23, hBver⟩ := Finset.card_eq_three.mp her3
    have hT1_er : T1 ∈ Bv.erase B := hBver ▸ by simp
    have hT2_er : T2 ∈ Bv.erase B := hBver ▸ by simp
    have hT3_er : T3 ∈ Bv.erase B := hBver ▸ by simp
    have hT1_neB : T1 ≠ B := (Finset.mem_erase.mp hT1_er).1
    have hT2_neB : T2 ≠ B := (Finset.mem_erase.mp hT2_er).1
    have hT3_neB : T3 ≠ B := (Finset.mem_erase.mp hT3_er).1
    have hT1_Bv : T1 ∈ Bv := (Finset.mem_erase.mp hT1_er).2
    have hT2_Bv : T2 ∈ Bv := (Finset.mem_erase.mp hT2_er).2
    have hT3_Bv : T3 ∈ Bv := (Finset.mem_erase.mp hT3_er).2
    have hT1L : T1 ∈ L := (Finset.mem_filter.mp hT1_Bv).1
    have hT2L : T2 ∈ L := (Finset.mem_filter.mp hT2_Bv).1
    have hT3L : T3 ∈ L := (Finset.mem_filter.mp hT3_Bv).1
    have hT1L3 : T1 ∈ L3 := Finset.mem_filter.mpr ⟨hT1L, (Finset.mem_filter.mp hT1_Bv).2.1⟩
    have hT2L3 : T2 ∈ L3 := Finset.mem_filter.mpr ⟨hT2L, (Finset.mem_filter.mp hT2_Bv).2.1⟩
    have hT3L3 : T3 ∈ L3 := Finset.mem_filter.mpr ⟨hT3L, (Finset.mem_filter.mp hT3_Bv).2.1⟩
    have hT1c : T1.card = 3 := hother3 T1 hT1L3 hT1_neB
    have hT2c : T2.card = 3 := hother3 T2 hT2L3 hT2_neB
    have hT3c : T3.card = 3 := hother3 T3 hT3L3 hT3_neB
    have hvT1 : v ∈ T1 := (Finset.mem_filter.mp hT1_Bv).2.2
    have hvT2 : v ∈ T2 := (Finset.mem_filter.mp hT2_Bv).2.2
    have hvT3 : v ∈ T3 := (Finset.mem_filter.mp hT3_Bv).2.2
    obtain ⟨b1, b2, b3, hb12, hb13, hb23, hBer⟩ := Finset.card_eq_three.mp (by rw [Finset.card_erase_of_mem hvB, hBcard])
    obtain ⟨x1, y1, hxy1, hT1er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT1, hT1c])
    obtain ⟨x2, y2, hxy2, hT2er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT2, hT2c])
    obtain ⟨x3, y3, hxy3, hT3er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT3, hT3c])
    have hBeq : B = {v, b1, b2, b3} := by rw [← Finset.insert_erase hvB, hBer]
    have hT1eq : T1 = {v, x1, y1} := by rw [← Finset.insert_erase hvT1, hT1er]
    have hT2eq : T2 = {v, x2, y2} := by rw [← Finset.insert_erase hvT2, hT2er]
    have hT3eq : T3 = {v, x3, y3} := by rw [← Finset.insert_erase hvT3, hT3er]
    have hne_er : ∀ {X Y : Finset (Fin 12)}, X ∈ Bv → Y ∈ Bv → X ≠ Y → ∀ a ∈ X.erase v, ∀ b ∈ Y.erase v, a ≠ b :=
      fun hX hY hXY a ha b hb hab => Finset.disjoint_left.mp (hBv_disj _ hX _ hY hXY) ha (hab ▸ hb)
    have hnd : ([v, b1, b2, b3, x1, y1, x2, y2, x3, y3] : List (Fin 12)).Nodup := by
      have hb1_er : b1 ∈ B.erase v := by rw [hBer]; simp
      have hb2_er : b2 ∈ B.erase v := by rw [hBer]; simp
      have hb3_er : b3 ∈ B.erase v := by rw [hBer]; simp
      have hx1_er : x1 ∈ T1.erase v := by rw [hT1er]; simp
      have hy1_er : y1 ∈ T1.erase v := by rw [hT1er]; simp
      have hx2_er : x2 ∈ T2.erase v := by rw [hT2er]; simp
      have hy2_er : y2 ∈ T2.erase v := by rw [hT2er]; simp
      have hx3_er : x3 ∈ T3.erase v := by rw [hT3er]; simp
      have hy3_er : y3 ∈ T3.erase v := by rw [hT3er]; simp
      have hnb1 : b1 ≠ v := (Finset.mem_erase.mp hb1_er).1
      have hnb2 : b2 ≠ v := (Finset.mem_erase.mp hb2_er).1
      have hnb3 : b3 ≠ v := (Finset.mem_erase.mp hb3_er).1
      have hnx1 : x1 ≠ v := (Finset.mem_erase.mp hx1_er).1
      have hny1 : y1 ≠ v := (Finset.mem_erase.mp hy1_er).1
      have hnx2 : x2 ≠ v := (Finset.mem_erase.mp hx2_er).1
      have hny2 : y2 ≠ v := (Finset.mem_erase.mp hy2_er).1
      have hnx3 : x3 ≠ v := (Finset.mem_erase.mp hx3_er).1
      have hny3 : y3 ≠ v := (Finset.mem_erase.mp hy3_er).1
      have hBT1 := hne_er hB_Bv hT1_Bv hT1_neB.symm
      have hBT2 := hne_er hB_Bv hT2_Bv hT2_neB.symm
      have hBT3 := hne_er hB_Bv hT3_Bv hT3_neB.symm
      have h12d := hne_er hT1_Bv hT2_Bv h12
      have h13d := hne_er hT1_Bv hT3_Bv h13
      have h23d := hne_er hT2_Bv hT3_Bv h23
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hnb1.symm, hnb2.symm, hnb3.symm, hnx1.symm, hny1.symm, hnx2.symm, hny2.symm, hnx3.symm, hny3.symm⟩,
        ⟨hb12, hb13, hBT1 _ hb1_er _ hx1_er, hBT1 _ hb1_er _ hy1_er,
          hBT2 _ hb1_er _ hx2_er, hBT2 _ hb1_er _ hy2_er,
          hBT3 _ hb1_er _ hx3_er, hBT3 _ hb1_er _ hy3_er⟩,
        ⟨hb23, hBT1 _ hb2_er _ hx1_er, hBT1 _ hb2_er _ hy1_er,
          hBT2 _ hb2_er _ hx2_er, hBT2 _ hb2_er _ hy2_er,
          hBT3 _ hb2_er _ hx3_er, hBT3 _ hb2_er _ hy3_er⟩,
        ⟨hBT1 _ hb3_er _ hx1_er, hBT1 _ hb3_er _ hy1_er,
          hBT2 _ hb3_er _ hx2_er, hBT2 _ hb3_er _ hy2_er,
          hBT3 _ hb3_er _ hx3_er, hBT3 _ hb3_er _ hy3_er⟩,
        ⟨hxy1, h12d _ hx1_er _ hx2_er, h12d _ hx1_er _ hy2_er,
          h13d _ hx1_er _ hx3_er, h13d _ hx1_er _ hy3_er⟩,
        ⟨h12d _ hy1_er _ hx2_er, h12d _ hy1_er _ hy2_er,
          h13d _ hy1_er _ hx3_er, h13d _ hy1_er _ hy3_er⟩,
        ⟨hxy2, h23d _ hx2_er _ hx3_er, h23d _ hx2_er _ hy3_er⟩,
        ⟨h23d _ hy2_er _ hx3_er, h23d _ hy2_er _ hy3_er⟩,
        hxy3⟩
    have hxsW : ∀ x ∈ ([v, b1, b2, b3, x1, y1, x2, y2, x3, y3] : List (Fin 12)), x ∈ W := by
      intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hBeq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hBeq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hBeq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨B, hBL3, hBeq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
      · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
    obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [v, b1, b2, b3, x1, y1, x2, y2, x3, y3] hnd hxsW
    have hBmap : B.map e.toEmbedding = decode12 15 := by
      rw [hBeq]; exact map_quad_eq_decode12 e v b1 b2 b3 0 1 2 3 15
        (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (he_idx 3 (by simp)) (by decide)
    have hT1map : T1.map e.toEmbedding = decode12 49 := by
      rw [hT1eq]; exact map_triple_eq_decode12 e v x1 y1 0 4 5 49
        (he_idx 0 (by simp)) (he_idx 4 (by simp)) (he_idx 5 (by simp)) (by decide) (by decide)
    have hT2map : T2.map e.toEmbedding = decode12 193 := by
      rw [hT2eq]; exact map_triple_eq_decode12 e v x2 y2 0 6 7 193
        (he_idx 0 (by simp)) (he_idx 6 (by simp)) (he_idx 7 (by simp)) (by decide) (by decide)
    have hT3map : T3.map e.toEmbedding = decode12 769 := by
      rw [hT3eq]; exact map_triple_eq_decode12 e v x3 y3 0 8 9 769
        (he_idx 0 (by simp)) (he_idx 8 (by simp)) (he_idx 9 (by simp)) (by decide) (by decide)
    refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
      (by decide : 0 < rowsCount) init_row_0 ?_ ?_ ?_ (Or.inl (by decide))
    · intro X hX
      simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl | rfl | rfl
      · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
      · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT1L, by rw [Finset.card_map, hT1c]⟩
      · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT2L, by rw [Finset.card_map, hT2c]⟩
      · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT3L, by rw [Finset.card_map, hT3c]⟩
    · intro X hX U hU
      obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
      obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
      have hAB : A ≠ B := by
        intro h; subst h; apply hXnot
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hBmap
      have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
      simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
        Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hU
      rcases hU with rfl | rfl | rfl | rfl
      · rw [Finset.card_map, hA3, ← hBmap, Finset.card_map, hBcard]; omega
      · rw [Finset.card_map, hA3, ← hT1map, Finset.card_map, hT1c]
      · rw [Finset.card_map, hA3, ← hT2map, Finset.card_map, hT2c]
      · rw [Finset.card_map, hA3, ← hT3map, Finset.card_map, hT3c]
    · intro X hX
      obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
      obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
      obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
      have hAB : A ≠ B := by
        intro h; subst h; apply hXnot
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inl hBmap
      have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
      rw [Finset.card_map, hA3]; simp
  · -- Subcase 2b: v not in B -> 4 triples through v, meeting B in 4 or 3 vertices!
    have hBv_neB : ∀ T ∈ Bv, T ≠ B := fun T hT h => hvB (h ▸ (Finset.mem_filter.mp hT).2.2)
    have hBv_c3 : ∀ T ∈ Bv, T.card = 3 := fun T hT =>
      hother3 T (Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩) (hBv_neB T hT)
    let U : Finset (Fin 12) := Bv.biUnion fun T => T.erase v
    have hU_card : U.card = 8 := by
      rw [Finset.card_biUnion hBv_disj]
      calc ∑ T ∈ Bv, (T.erase v).card = ∑ _ ∈ Bv, 2 := by
            apply Finset.sum_congr rfl; intro T hT
            rw [Finset.card_erase_of_mem (Finset.mem_filter.mp hT).2.2, hBv_c3 T hT]
        _ = 8 := by rw [Finset.sum_const, smul_eq_mul, hv4]
    have hv_notU : v ∉ U := by
      intro hvU; obtain ⟨T, _, hvt⟩ := Finset.mem_biUnion.mp hvU; exact (Finset.mem_erase.mp hvt).1 rfl
    have hU_subW : insert v U ⊆ W := by
      have hBvpos : 0 < Bv.card := by change 0 < (L.filter fun b => 3 ≤ b.card ∧ v ∈ b).card; omega
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxU
      · obtain ⟨T, hT⟩ := Finset.card_pos.mp hBvpos
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩, (Finset.mem_filter.mp hT).2.2⟩
      · obtain ⟨T, hT, hxT⟩ := Finset.mem_biUnion.mp hxU
        exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hT).1, (Finset.mem_filter.mp hT).2.1⟩, (Finset.mem_erase.mp hxT).2⟩
    have hB_subW : B ⊆ W := fun x hx => Finset.mem_biUnion.mpr ⟨B, hBL3, hx⟩
    have hBsdiff_sub : B \ U ⊆ W \ insert v U := by
      intro x hx
      obtain ⟨hxB, hxnotU⟩ := Finset.mem_sdiff.mp hx
      refine Finset.mem_sdiff.mpr ⟨hB_subW hxB, ?_⟩
      intro hxi; rcases Finset.mem_insert.mp hxi with rfl | hxU
      · exact hvB hxB
      · exact hxnotU hxU
    have hWsd_card : (W \ insert v U).card = 1 := by
      rw [Finset.card_sdiff_of_subset hU_subW, Finset.card_insert_of_notMem hv_notU, hw10, hU_card]
    have hBsd_le1 : (B \ U).card ≤ 1 := (Finset.card_le_card hBsdiff_sub).trans (by omega)
    have hBU_ge3 : 3 ≤ (B ∩ U).card := by
      have hp := Finset.card_sdiff_add_card_inter B U
      omega
    -- Partition Bv into BvHit (meeting B) and BvMiss (disjoint from B)
    let BvHit := Bv.filter fun T => (T ∩ B).Nonempty
    have hHit_eq : (B ∩ U).card = BvHit.card := by
      have hBU_eq : B ∩ U = Bv.biUnion fun T => B ∩ T.erase v := by
        ext x; simp only [U, Finset.mem_inter, Finset.mem_biUnion]
        constructor
        · rintro ⟨hxB, T, hT, hxT⟩; exact ⟨T, hT, hxB, hxT⟩
        · rintro ⟨T, hT, hxB, hxT⟩; exact ⟨hxB, T, hT, hxT⟩
      have hdisj_BT : ∀ T1 ∈ Bv, ∀ T2 ∈ Bv, T1 ≠ T2 → Disjoint (B ∩ T1.erase v) (B ∩ T2.erase v) :=
        fun T1 h1 T2 h2 hne => (hBv_disj T1 h1 T2 h2 hne).mono Finset.inter_subset_right Finset.inter_subset_right
      rw [hBU_eq, Finset.card_biUnion hdisj_BT]
      have hterm : ∀ T ∈ Bv, (B ∩ T.erase v).card = if (T ∩ B).Nonempty then 1 else 0 := by
        intro T hT
        have heq_inter : B ∩ T.erase v = T ∩ B := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          constructor
          · rintro ⟨hxB, _, hxT⟩; exact ⟨hxT, hxB⟩
          · rintro ⟨hxT, hxB⟩; exact ⟨hxB, fun h => hvB (h ▸ hxB), hxT⟩
        rw [heq_inter]
        by_cases hne : (T ∩ B).Nonempty
        · rw [if_pos hne]
          have hle1 := hlin T (Finset.mem_filter.mp hT).1 B hBL (hBv_neB T hT)
          have hpos := Finset.card_pos.mpr hne
          omega
        · rw [if_neg hne, Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
      rw [Finset.sum_congr rfl hterm, ← Finset.card_filter]
    have hHit_ge3 : 3 ≤ BvHit.card := by omega
    have hHit_le4 : BvHit.card ≤ 4 := (Finset.card_le_card (Finset.filter_subset _ Bv)).trans (le_of_eq hv4)
    have hne_er : ∀ {X Y : Finset (Fin 12)}, X ∈ Bv → Y ∈ Bv → X ≠ Y → ∀ a ∈ X.erase v, ∀ b ∈ Y.erase v, a ≠ b :=
      fun hX hY hXY a ha b hb hab => Finset.disjoint_left.mp (hBv_disj _ hX _ hY hXY) ha (hab ▸ hb)
    have hex_hit : ∀ T ∈ BvHit, ∃ a x, a ∈ B ∧ a ≠ v ∧ x ≠ v ∧ x ≠ a ∧ x ∉ B ∧ T = {a, v, x} := by
      intro T hTH
      have hTBv := (Finset.mem_filter.mp hTH).1
      have hne := (Finset.mem_filter.mp hTH).2
      have hle1 := hlin T (Finset.mem_filter.mp hTBv).1 B hBL (hBv_neB T hTBv)
      have hc1 : (T ∩ B).card = 1 := by have := Finset.card_pos.mpr hne; omega
      obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hc1
      have haTB : a ∈ T ∩ B := ha_eq ▸ Finset.mem_singleton_self a
      have haT : a ∈ T := (Finset.mem_inter.mp haTB).1
      have haB : a ∈ B := (Finset.mem_inter.mp haTB).2
      have hvT : v ∈ T := (Finset.mem_filter.mp hTBv).2.2
      have hav : a ≠ v := fun h => hvB (h ▸ haB)
      have hTc : T.card = 3 := hBv_c3 T hTBv
      have ha_er : a ∈ T.erase v := Finset.mem_erase.mpr ⟨hav, haT⟩
      have her1 : ((T.erase v).erase a).card = 1 := by
        rw [Finset.card_erase_of_mem ha_er, Finset.card_erase_of_mem hvT, hTc]
      obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp her1
      have hx_mem : x ∈ (T.erase v).erase a := hx_eq ▸ Finset.mem_singleton_self x
      have hxa : x ≠ a := (Finset.mem_erase.mp hx_mem).1
      have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).1
      have hxT : x ∈ T := (Finset.mem_erase.mp (Finset.mem_erase.mp hx_mem).2).2
      have hxnotB : x ∉ B := by
        intro hxB
        have hm : x ∈ T ∩ B := Finset.mem_inter.mpr ⟨hxT, hxB⟩
        rw [ha_eq, Finset.mem_singleton] at hm; exact hxa hm
      refine ⟨a, x, haB, hav, hxv, hxa, hxnotB, ?_⟩
      have h1 : T.erase v = {a, x} := by rw [← Finset.insert_erase ha_er, hx_eq]
      have h2 : T = insert v {a, x} := by rw [← h1, Finset.insert_erase hvT]
      rw [h2]; ext z; simp [or_left_comm]
    by_cases hHit4 : BvHit.card = 4
    · -- Seed 1: [15, 49, 82, 148, 280]
      obtain ⟨T1, T2, T3, T4, h12, h13, h14, h23, h24, h34, hHiteq⟩ := card_eq_four hHit4
      have hT1H : T1 ∈ BvHit := hHiteq ▸ by simp
      have hT2H : T2 ∈ BvHit := hHiteq ▸ by simp
      have hT3H : T3 ∈ BvHit := hHiteq ▸ by simp
      have hT4H : T4 ∈ BvHit := hHiteq ▸ by simp
      have hT1Bv : T1 ∈ Bv := (Finset.mem_filter.mp hT1H).1
      have hT2Bv : T2 ∈ Bv := (Finset.mem_filter.mp hT2H).1
      have hT3Bv : T3 ∈ Bv := (Finset.mem_filter.mp hT3H).1
      have hT4Bv : T4 ∈ Bv := (Finset.mem_filter.mp hT4H).1
      obtain ⟨a0, x1, ha0B, ha0v, hx1v, hx1a0, _, hT1eq⟩ := hex_hit T1 hT1H
      obtain ⟨a1, x2, ha1B, ha1v, hx2v, hx2a1, _, hT2eq⟩ := hex_hit T2 hT2H
      obtain ⟨a2, x3, ha2B, ha2v, hx3v, hx3a2, _, hT3eq⟩ := hex_hit T3 hT3H
      obtain ⟨a3, x4, ha3B, ha3v, hx4v, hx4a3, _, hT4eq⟩ := hex_hit T4 hT4H
      have ha0_er : a0 ∈ T1.erase v := Finset.mem_erase.mpr ⟨ha0v, hT1eq ▸ by simp⟩
      have hx1_er : x1 ∈ T1.erase v := Finset.mem_erase.mpr ⟨hx1v, hT1eq ▸ by simp⟩
      have ha1_er : a1 ∈ T2.erase v := Finset.mem_erase.mpr ⟨ha1v, hT2eq ▸ by simp⟩
      have hx2_er : x2 ∈ T2.erase v := Finset.mem_erase.mpr ⟨hx2v, hT2eq ▸ by simp⟩
      have ha2_er : a2 ∈ T3.erase v := Finset.mem_erase.mpr ⟨ha2v, hT3eq ▸ by simp⟩
      have hx3_er : x3 ∈ T3.erase v := Finset.mem_erase.mpr ⟨hx3v, hT3eq ▸ by simp⟩
      have ha3_er : a3 ∈ T4.erase v := Finset.mem_erase.mpr ⟨ha3v, hT4eq ▸ by simp⟩
      have hx4_er : x4 ∈ T4.erase v := Finset.mem_erase.mpr ⟨hx4v, hT4eq ▸ by simp⟩
      have d12 := hne_er hT1Bv hT2Bv h12
      have d13 := hne_er hT1Bv hT3Bv h13
      have d14 := hne_er hT1Bv hT4Bv h14
      have d23 := hne_er hT2Bv hT3Bv h23
      have d24 := hne_er hT2Bv hT4Bv h24
      have d34 := hne_er hT3Bv hT4Bv h34
      have hBeq : B = {a0, a1, a2, a3} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;> assumption
        · rw [hBcard]
          have h01 := d12 a0 ha0_er a1 ha1_er; have h02 := d13 a0 ha0_er a2 ha2_er; have h03 := d14 a0 ha0_er a3 ha3_er
          have h12' := d23 a1 ha1_er a2 ha2_er; have h13' := d24 a1 ha1_er a3 ha3_er; have h23' := d34 a2 ha2_er a3 ha3_er
          simp [Finset.card_insert_of_notMem, h01, h02, h03, h12', h13', h23']
      have hnd : ([a0, a1, a2, a3, v, x1, x2, x3, x4] : List (Fin 12)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨d12 _ ha0_er _ ha1_er, d13 _ ha0_er _ ha2_er, d14 _ ha0_er _ ha3_er, ha0v, hx1a0.symm,
            d12 _ ha0_er _ hx2_er, d13 _ ha0_er _ hx3_er, d14 _ ha0_er _ hx4_er⟩,
          ⟨d23 _ ha1_er _ ha2_er, d24 _ ha1_er _ ha3_er, ha1v, (d12 _ hx1_er _ ha1_er).symm,
            hx2a1.symm, d23 _ ha1_er _ hx3_er, d24 _ ha1_er _ hx4_er⟩,
          ⟨d34 _ ha2_er _ ha3_er, ha2v, (d13 _ hx1_er _ ha2_er).symm, (d23 _ hx2_er _ ha2_er).symm,
            hx3a2.symm, d34 _ ha2_er _ hx4_er⟩,
          ⟨ha3v, (d14 _ hx1_er _ ha3_er).symm, (d24 _ hx2_er _ ha3_er).symm, (d34 _ hx3_er _ ha3_er).symm, hx4a3.symm⟩,
          ⟨hx1v.symm, hx2v.symm, hx3v.symm, hx4v.symm⟩,
          ⟨d12 _ hx1_er _ hx2_er, d13 _ hx1_er _ hx3_er, d14 _ hx1_er _ hx4_er⟩,
          ⟨d23 _ hx2_er _ hx3_er, d24 _ hx2_er _ hx4_er⟩,
          d34 _ hx3_er _ hx4_er⟩
      have hT1L := (Finset.mem_filter.mp hT1Bv).1
      have hT2L := (Finset.mem_filter.mp hT2Bv).1
      have hT3L := (Finset.mem_filter.mp hT3Bv).1
      have hT4L := (Finset.mem_filter.mp hT4Bv).1
      have hT1L3 : T1 ∈ L3 := Finset.mem_filter.mpr ⟨hT1L, (Finset.mem_filter.mp hT1Bv).2.1⟩
      have hT2L3 : T2 ∈ L3 := Finset.mem_filter.mpr ⟨hT2L, (Finset.mem_filter.mp hT2Bv).2.1⟩
      have hT3L3 : T3 ∈ L3 := Finset.mem_filter.mpr ⟨hT3L, (Finset.mem_filter.mp hT3Bv).2.1⟩
      have hT4L3 : T4 ∈ L3 := Finset.mem_filter.mpr ⟨hT4L, (Finset.mem_filter.mp hT4Bv).2.1⟩
      have hxsW : ∀ x ∈ ([a0, a1, a2, a3, v, x1, x2, x3, x4] : List (Fin 12)), x ∈ W := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha0B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha1B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha2B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha3B⟩
        · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T4, hT4L3, hT4eq ▸ by simp⟩
      obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [a0, a1, a2, a3, v, x1, x2, x3, x4] hnd hxsW
      have hBmap : B.map e.toEmbedding = decode12 15 := by
        rw [hBeq]; exact map_quad_eq_decode12 e a0 a1 a2 a3 0 1 2 3 15
          (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (he_idx 3 (by simp)) (by decide)
      have hT1map : T1.map e.toEmbedding = decode12 49 := by
        rw [hT1eq]; exact map_triple_eq_decode12 e a0 v x1 0 4 5 49
          (he_idx 0 (by simp)) (he_idx 4 (by simp)) (he_idx 5 (by simp)) (by decide) (by decide)
      have hT2map : T2.map e.toEmbedding = decode12 82 := by
        rw [hT2eq]; exact map_triple_eq_decode12 e a1 v x2 1 4 6 82
          (he_idx 1 (by simp)) (he_idx 4 (by simp)) (he_idx 6 (by simp)) (by decide) (by decide)
      have hT3map : T3.map e.toEmbedding = decode12 148 := by
        rw [hT3eq]; exact map_triple_eq_decode12 e a2 v x3 2 4 7 148
          (he_idx 2 (by simp)) (he_idx 4 (by simp)) (he_idx 7 (by simp)) (by decide) (by decide)
      have hT4map : T4.map e.toEmbedding = decode12 280 := by
        rw [hT4eq]; exact map_triple_eq_decode12 e a3 v x4 3 4 8 280
          (he_idx 3 (by simp)) (he_idx 4 (by simp)) (he_idx 8 (by simp)) (by decide) (by decide)
      refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
        (by decide : 1 < rowsCount) init_row_1 ?_ ?_ ?_ (Or.inl (by decide))
      · intro X hX
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
        · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT1L, by rw [Finset.card_map, hBv_c3 T1 hT1Bv]⟩
        · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT2L, by rw [Finset.card_map, hBv_c3 T2 hT2Bv]⟩
        · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT3L, by rw [Finset.card_map, hBv_c3 T3 hT3Bv]⟩
        · rw [← hT4map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT4L, by rw [Finset.card_map, hBv_c3 T4 hT4Bv]⟩
      · intro X hX U' hU'
        obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
        obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
        obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
        have hAB : A ≠ B := by
          intro h; subst h; apply hXnot
          simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hBmap
        have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hU'
        rcases hU' with rfl | rfl | rfl | rfl | rfl
        · rw [Finset.card_map, hA3, ← hBmap, Finset.card_map, hBcard]; omega
        · rw [Finset.card_map, hA3, ← hT1map, Finset.card_map, hBv_c3 T1 hT1Bv]
        · rw [Finset.card_map, hA3, ← hT2map, Finset.card_map, hBv_c3 T2 hT2Bv]
        · rw [Finset.card_map, hA3, ← hT3map, Finset.card_map, hBv_c3 T3 hT3Bv]
        · rw [Finset.card_map, hA3, ← hT4map, Finset.card_map, hBv_c3 T4 hT4Bv]
      · intro X hX
        obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
        obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
        obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
        have hAB : A ≠ B := by
          intro h; subst h; apply hXnot
          simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hBmap
        have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
        rw [Finset.card_map, hA3]; simp
    · -- Seed 2: [15, 49, 82, 148, 784] (BvHit.card = 3, 1 triple disjoint from B!)
      have hHit3 : BvHit.card = 3 := by omega
      have hMiss1 : (Bv \ BvHit).card = 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ Bv), hv4, hHit3]
      obtain ⟨T1, T2, T3, h12, h13, h23, hHiteq⟩ := Finset.card_eq_three.mp hHit3
      obtain ⟨T4, hMisseq⟩ := Finset.card_eq_one.mp hMiss1
      have hT1H : T1 ∈ BvHit := hHiteq ▸ by simp
      have hT2H : T2 ∈ BvHit := hHiteq ▸ by simp
      have hT3H : T3 ∈ BvHit := hHiteq ▸ by simp
      have hT4M : T4 ∈ Bv \ BvHit := hMisseq ▸ Finset.mem_singleton_self T4
      have hT1Bv : T1 ∈ Bv := (Finset.mem_filter.mp hT1H).1
      have hT2Bv : T2 ∈ Bv := (Finset.mem_filter.mp hT2H).1
      have hT3Bv : T3 ∈ Bv := (Finset.mem_filter.mp hT3H).1
      have hT4Bv : T4 ∈ Bv := (Finset.mem_sdiff.mp hT4M).1
      have hT4notH : T4 ∉ BvHit := (Finset.mem_sdiff.mp hT4M).2
      have h14 : T1 ≠ T4 := fun h => hT4notH (h ▸ hT1H)
      have h24 : T2 ≠ T4 := fun h => hT4notH (h ▸ hT2H)
      have h34 : T3 ≠ T4 := fun h => hT4notH (h ▸ hT3H)
      have hT4_disjB : Disjoint T4 B := by
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.not_nonempty_iff_eq_empty]
        intro hne; exact hT4notH (Finset.mem_filter.mpr ⟨hT4Bv, hne⟩)
      obtain ⟨a0, x1, ha0B, ha0v, hx1v, hx1a0, _, hT1eq⟩ := hex_hit T1 hT1H
      obtain ⟨a1, x2, ha1B, ha1v, hx2v, hx2a1, _, hT2eq⟩ := hex_hit T2 hT2H
      obtain ⟨a2, x3, ha2B, ha2v, hx3v, hx3a2, _, hT3eq⟩ := hex_hit T3 hT3H
      have hvT4 : v ∈ T4 := (Finset.mem_filter.mp hT4Bv).2.2
      obtain ⟨y1, y2, hy12, hT4er⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem hvT4, hBv_c3 T4 hT4Bv])
      have hT4eq : T4 = {v, y1, y2} := by rw [← Finset.insert_erase hvT4, hT4er]
      have ha0_er : a0 ∈ T1.erase v := Finset.mem_erase.mpr ⟨ha0v, hT1eq ▸ by simp⟩
      have hx1_er : x1 ∈ T1.erase v := Finset.mem_erase.mpr ⟨hx1v, hT1eq ▸ by simp⟩
      have ha1_er : a1 ∈ T2.erase v := Finset.mem_erase.mpr ⟨ha1v, hT2eq ▸ by simp⟩
      have hx2_er : x2 ∈ T2.erase v := Finset.mem_erase.mpr ⟨hx2v, hT2eq ▸ by simp⟩
      have ha2_er : a2 ∈ T3.erase v := Finset.mem_erase.mpr ⟨ha2v, hT3eq ▸ by simp⟩
      have hx3_er : x3 ∈ T3.erase v := Finset.mem_erase.mpr ⟨hx3v, hT3eq ▸ by simp⟩
      have hy1_er : y1 ∈ T4.erase v := hT4er ▸ by simp
      have hy2_er : y2 ∈ T4.erase v := hT4er ▸ by simp
      have d12 := hne_er hT1Bv hT2Bv h12
      have d13 := hne_er hT1Bv hT3Bv h13
      have d14 := hne_er hT1Bv hT4Bv h14
      have d23 := hne_er hT2Bv hT3Bv h23
      have d24 := hne_er hT2Bv hT4Bv h24
      have d34 := hne_er hT3Bv hT4Bv h34
      have hsub3 : ({a0, a1, a2} : Finset (Fin 12)) ⊆ B := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hc3 : ({a0, a1, a2} : Finset (Fin 12)).card = 3 := by
        have h01 := d12 a0 ha0_er a1 ha1_er; have h02 := d13 a0 ha0_er a2 ha2_er; have h12' := d23 a1 ha1_er a2 ha2_er
        simp [Finset.card_insert_of_notMem, h01, h02, h12']
      have hBrem1 : (B \ {a0, a1, a2}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hsub3, hBcard, hc3]
      obtain ⟨a3, ha3eq⟩ := Finset.card_eq_one.mp hBrem1
      have ha3_sd : a3 ∈ B \ {a0, a1, a2} := ha3eq ▸ Finset.mem_singleton_self a3
      have ha3B : a3 ∈ B := (Finset.mem_sdiff.mp ha3_sd).1
      have ha3_not3 : a3 ∉ ({a0, a1, a2} : Finset (Fin 12)) := (Finset.mem_sdiff.mp ha3_sd).2
      have hBeq : B = {a0, a1, a2, a3} := by
        have hu := Finset.sdiff_union_of_subset hsub3
        rw [ha3eq] at hu; rw [← hu]; ext z
        simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
      have ha3v : a3 ≠ v := fun h => hvB (h ▸ ha3B)
      have ha3_notU : a3 ∉ U := by
        -- B ∩ U has card 3 and contains {a0, a1, a2}, so B ∩ U = {a0, a1, a2}!
        have hsub_BU : ({a0, a1, a2} : Finset (Fin 12)) ⊆ B ∩ U := by
          intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨ha0B, Finset.mem_biUnion.mpr ⟨T1, hT1Bv, ha0_er⟩⟩
          · exact Finset.mem_inter.mpr ⟨ha1B, Finset.mem_biUnion.mpr ⟨T2, hT2Bv, ha1_er⟩⟩
          · exact Finset.mem_inter.mpr ⟨ha2B, Finset.mem_biUnion.mpr ⟨T3, hT3Bv, ha2_er⟩⟩
        have hBU_eq3 : B ∩ U = {a0, a1, a2} :=
          (Finset.eq_of_subset_of_card_le hsub_BU (by rw [hHit_eq, hHit3, hc3])).symm
        intro ha3U
        have hm : a3 ∈ B ∩ U := Finset.mem_inter.mpr ⟨ha3B, ha3U⟩
        rw [hBU_eq3] at hm; exact ha3_not3 hm
      have ha3_ne_er : ∀ {T : Finset (Fin 12)}, T ∈ Bv → ∀ z ∈ T.erase v, a3 ≠ z := by
        intro T hT z hz hEq; subst hEq
        exact ha3_notU (Finset.mem_biUnion.mpr ⟨T, hT, hz⟩)
      have hy1v : y1 ≠ v := (Finset.mem_erase.mp hy1_er).1
      have hy2v : y2 ≠ v := (Finset.mem_erase.mp hy2_er).1
      have hnd : ([a0, a1, a2, a3, v, x1, x2, x3, y1, y2] : List (Fin 12)).Nodup := by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨d12 _ ha0_er _ ha1_er, d13 _ ha0_er _ ha2_er, (ha3_ne_er hT1Bv _ ha0_er).symm, ha0v, hx1a0.symm,
            d12 _ ha0_er _ hx2_er, d13 _ ha0_er _ hx3_er, d14 _ ha0_er _ hy1_er, d14 _ ha0_er _ hy2_er⟩,
          ⟨d23 _ ha1_er _ ha2_er, (ha3_ne_er hT2Bv _ ha1_er).symm, ha1v, (d12 _ hx1_er _ ha1_er).symm,
            hx2a1.symm, d23 _ ha1_er _ hx3_er, d24 _ ha1_er _ hy1_er, d24 _ ha1_er _ hy2_er⟩,
          ⟨(ha3_ne_er hT3Bv _ ha2_er).symm, ha2v, (d13 _ hx1_er _ ha2_er).symm, (d23 _ hx2_er _ ha2_er).symm,
            hx3a2.symm, d34 _ ha2_er _ hy1_er, d34 _ ha2_er _ hy2_er⟩,
          ⟨ha3v, ha3_ne_er hT1Bv _ hx1_er, ha3_ne_er hT2Bv _ hx2_er, ha3_ne_er hT3Bv _ hx3_er,
            ha3_ne_er hT4Bv _ hy1_er, ha3_ne_er hT4Bv _ hy2_er⟩,
          ⟨hx1v.symm, hx2v.symm, hx3v.symm, hy1v.symm, hy2v.symm⟩,
          ⟨d12 _ hx1_er _ hx2_er, d13 _ hx1_er _ hx3_er, d14 _ hx1_er _ hy1_er, d14 _ hx1_er _ hy2_er⟩,
          ⟨d23 _ hx2_er _ hx3_er, d24 _ hx2_er _ hy1_er, d24 _ hx2_er _ hy2_er⟩,
          ⟨d34 _ hx3_er _ hy1_er, d34 _ hx3_er _ hy2_er⟩,
          hy12⟩
      have hT1L := (Finset.mem_filter.mp hT1Bv).1
      have hT2L := (Finset.mem_filter.mp hT2Bv).1
      have hT3L := (Finset.mem_filter.mp hT3Bv).1
      have hT4L := (Finset.mem_filter.mp hT4Bv).1
      have hT1L3 : T1 ∈ L3 := Finset.mem_filter.mpr ⟨hT1L, (Finset.mem_filter.mp hT1Bv).2.1⟩
      have hT2L3 : T2 ∈ L3 := Finset.mem_filter.mpr ⟨hT2L, (Finset.mem_filter.mp hT2Bv).2.1⟩
      have hT3L3 : T3 ∈ L3 := Finset.mem_filter.mpr ⟨hT3L, (Finset.mem_filter.mp hT3Bv).2.1⟩
      have hT4L3 : T4 ∈ L3 := Finset.mem_filter.mpr ⟨hT4L, (Finset.mem_filter.mp hT4Bv).2.1⟩
      have hxsW : ∀ x ∈ ([a0, a1, a2, a3, v, x1, x2, x3, y1, y2] : List (Fin 12)), x ∈ W := by
        intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha0B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha1B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha2B⟩
        · exact Finset.mem_biUnion.mpr ⟨B, hBL3, ha3B⟩
        · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T1, hT1L3, hT1eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T2, hT2L3, hT2eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T3, hT3L3, hT3eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T4, hT4L3, hT4eq ▸ by simp⟩
        · exact Finset.mem_biUnion.mpr ⟨T4, hT4L3, hT4eq ▸ by simp⟩
      obtain ⟨e, he_dom, he_idx⟩ := exists_equiv_of_list W hw10 [a0, a1, a2, a3, v, x1, x2, x3, y1, y2] hnd hxsW
      have hBmap : B.map e.toEmbedding = decode12 15 := by
        rw [hBeq]; exact map_quad_eq_decode12 e a0 a1 a2 a3 0 1 2 3 15
          (he_idx 0 (by simp)) (he_idx 1 (by simp)) (he_idx 2 (by simp)) (he_idx 3 (by simp)) (by decide)
      have hT1map : T1.map e.toEmbedding = decode12 49 := by
        rw [hT1eq]; exact map_triple_eq_decode12 e a0 v x1 0 4 5 49
          (he_idx 0 (by simp)) (he_idx 4 (by simp)) (he_idx 5 (by simp)) (by decide) (by decide)
      have hT2map : T2.map e.toEmbedding = decode12 82 := by
        rw [hT2eq]; exact map_triple_eq_decode12 e a1 v x2 1 4 6 82
          (he_idx 1 (by simp)) (he_idx 4 (by simp)) (he_idx 6 (by simp)) (by decide) (by decide)
      have hT3map : T3.map e.toEmbedding = decode12 148 := by
        rw [hT3eq]; exact map_triple_eq_decode12 e a2 v x3 2 4 7 148
          (he_idx 2 (by simp)) (he_idx 4 (by simp)) (he_idx 7 (by simp)) (by decide) (by decide)
      have hT4map : T4.map e.toEmbedding = decode12 784 := by
        rw [hT4eq]; exact map_triple_eq_decode12 e v y1 y2 4 8 9 784
          (he_idx 4 (by simp)) (he_idx 8 (by simp)) (he_idx 9 (by simp)) (by decide) (by decide)
      refine close_of_seed all_rows_checked L hsize hlin hcov hle5 hLcard hm4 hw10 e he_dom
        (by decide : 2 < rowsCount) init_row_2 ?_ ?_ ?_ (Or.inl (by decide))
      · intro X hX
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hX
        rcases hX with rfl | rfl | rfl | rfl | rfl
        · rw [← hBmap]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hBL, by rw [Finset.card_map, hBcard]; omega⟩
        · rw [← hT1map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT1L, by rw [Finset.card_map, hBv_c3 T1 hT1Bv]⟩
        · rw [← hT2map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT2L, by rw [Finset.card_map, hBv_c3 T2 hT2Bv]⟩
        · rw [← hT3map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT3L, by rw [Finset.card_map, hBv_c3 T3 hT3Bv]⟩
        · rw [← hT4map]; exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ hT4L, by rw [Finset.card_map, hBv_c3 T4 hT4Bv]⟩
      · intro X hX U' hU'
        obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
        obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
        obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
        have hAB : A ≠ B := by
          intro h; subst h; apply hXnot
          simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hBmap
        have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
        simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
          Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton] at hU'
        rcases hU' with rfl | rfl | rfl | rfl | rfl
        · rw [Finset.card_map, hA3, ← hBmap, Finset.card_map, hBcard]; omega
        · rw [Finset.card_map, hA3, ← hT1map, Finset.card_map, hBv_c3 T1 hT1Bv]
        · rw [Finset.card_map, hA3, ← hT2map, Finset.card_map, hBv_c3 T2 hT2Bv]
        · rw [Finset.card_map, hA3, ← hT3map, Finset.card_map, hBv_c3 T3 hT3Bv]
        · rw [Finset.card_map, hA3, ← hT4map, Finset.card_map, hBv_c3 T4 hT4Bv]
      · intro X hX
        obtain ⟨hXJ, hXnot⟩ := Finset.mem_sdiff.mp hX
        obtain ⟨hXL', hX3⟩ := Finset.mem_filter.mp hXJ
        obtain ⟨A, hAL, rfl⟩ := Finset.mem_image.mp hXL'
        have hAB : A ≠ B := by
          intro h; subst h; apply hXnot
          simp only [stateOf12, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
            Finset.image_insert, Finset.image_singleton, Finset.mem_insert, Finset.mem_singleton]
          exact Or.inl hBmap
        have hA3 : A.card = 3 := hother3 A (Finset.mem_filter.mpr ⟨hAL, by simpa using hX3⟩) hAB
        rw [Finset.card_map, hA3]; simp

end E19Leaf_H2_H2

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H2_R1.H2 := E19Leaf_H2_H2.solve
