import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
/-! Fano-1 certificate test -/
namespace E19Fano1Cert
open Finset
open scoped Classical
private def encode12 (A : Finset (Fin 12)) : Nat :=
  A.fold (· ||| ·) 0 (fun i => 2 ^ i.val)
private def decode12 (mask : Nat) : Finset (Fin 12) :=
  univ.filter (fun i => mask.testBit i.val)
private def count12 (mask : Nat) : Nat := mask.bitIndices.length
private theorem testBit_encode12_nat (A : Finset (Fin 12)) (j : Nat) :
    (encode12 A).testBit j = true ↔ ∃ i ∈ A, i.val = j := by
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha,
      Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq, ih]
    simp
private theorem testBit_encode12 (A : Finset (Fin 12)) (i : Fin 12) :
    (encode12 A).testBit i.val = true ↔ i ∈ A := by
  rw [testBit_encode12_nat]
  exact ⟨fun ⟨j, hj, e⟩ => (Fin.ext e : j = i) ▸ hj, fun hi => ⟨i, hi, rfl⟩⟩
private theorem encode12_lt_of_dom {A : Finset (Fin 12)} (hdom : ∀ x ∈ A, x.val < 11) :
    encode12 A < 2048 := by
  change encode12 A < 2 ^ 11
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    rw [show encode12 (insert a A) = 2 ^ a.val ||| encode12 A from fold_insert ha]
    exact Nat.or_lt_two_pow
      (Nat.pow_lt_pow_right (by decide : 1 < 2) (hdom a (mem_insert_self _ _)))
      (ih (fun x hx => hdom x (mem_insert_of_mem hx)))
private theorem decode12_dom {mask : Nat} (hlt : mask < 2048) :
    ∀ x ∈ decode12 mask, x.val < 11 := by
  intro x hx
  have ht : mask.testBit x.val = true := (mem_filter.mp hx).2
  by_contra hge
  have := Nat.testBit_lt_two_pow
    (hlt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ x.val)))
  rw [this] at ht; contradiction
private theorem decode12_encode12 (A : Finset (Fin 12)) : decode12 (encode12 A) = A := by
  ext i; simp [decode12, testBit_encode12]
private theorem encode12_injective : Function.Injective encode12 := by
  intro A B eq; simpa only [decode12_encode12] using congrArg decode12 eq
private theorem encode12_decode12 {mask : Nat} (lt : mask < 4096) : encode12 (decode12 mask) = mask := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr; rw [testBit_encode12_nat]
  by_cases hj : j < 12
  · constructor
    · rintro ⟨i, hi, rfl⟩; exact (mem_filter.mp hi).2
    · intro hb; exact ⟨⟨j, hj⟩, mem_filter.mpr ⟨mem_univ _, hb⟩, rfl⟩
  · have h := Nat.testBit_lt_two_pow (lt.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 12 ≤ j)))
    rw [h]; simp only [Bool.false_eq_true, iff_false, not_exists]
    rintro i ⟨_, he⟩; have := i.isLt; omega
private theorem encode12_inter (A B : Finset (Fin 12)) : encode12 (A ∩ B) = encode12 A &&& encode12 B := by
  apply Nat.eq_of_testBit_eq; intro j; apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_and, Bool.and_eq_true, testBit_encode12_nat, testBit_encode12_nat, testBit_encode12_nat]
  constructor
  · rintro ⟨i, hi, e⟩; exact ⟨⟨i, (mem_inter.mp hi).1, e⟩, ⟨i, (mem_inter.mp hi).2, e⟩⟩
  · rintro ⟨⟨i, hi, e⟩, ⟨k, hk, f⟩⟩; exact ⟨i, mem_inter.mpr ⟨hi, (Fin.ext (e.trans f.symm) : i = k) ▸ hk⟩, e⟩
private theorem count12_encode12 (A : Finset (Fin 12)) : count12 (encode12 A) = A.card := by
  have eq : (encode12 A).bitIndices.toFinset = A.image Fin.val := by
    ext j; simp only [List.mem_toFinset, Nat.mem_bitIndices, testBit_encode12_nat, mem_image]
  have h := congrArg Finset.card eq
  simpa only [count12, List.card_toFinset, List.dedup_eq_self.mpr Nat.bitIndices_nodup,
    card_image_of_injective _ Fin.val_injective] using h
private theorem encode12_eq_zero (A : Finset (Fin 12)) : encode12 A = 0 ↔ A = ∅ := by
  have zero : encode12 (∅ : Finset (Fin 12)) = 0 := rfl
  rw [← zero, encode12_injective.eq_iff]
private theorem inter12_nonzero_iff (A B : Finset (Fin 12)) :
    (encode12 A &&& encode12 B) ≠ 0 ↔ (A ∩ B).Nonempty := by
  rw [← encode12_inter, ne_eq, encode12_eq_zero, nonempty_iff_ne_empty]
private theorem encode12_pair (i j : Fin 12) (hne : i ≠ j) : encode12 {i, j} = 2 ^ i.val ||| 2 ^ j.val := by
  simp [encode12, fold_insert, hne]
private theorem pair12_mask_iff (A : Finset (Fin 12)) :
    A.card = 2 ↔ ∃ i j : Fin 12, i < j ∧ encode12 A = 2 ^ i.val ||| 2 ^ j.val := by
  constructor
  · intro h; obtain ⟨i, j, hn, rfl⟩ := card_eq_two.mp h
    rcases lt_or_gt_of_ne hn with lo | hi
    · exact ⟨i, j, lo, encode12_pair i j hn⟩
    · exact ⟨j, i, hi, (encode12_pair i j hn).trans (Nat.or_comm _ _)⟩
  · rintro ⟨i, j, lo, e⟩
    have eq : A = {i, j} := encode12_injective (e.trans (encode12_pair i j (ne_of_lt lo)).symm)
    rw [eq, card_pair (ne_of_lt lo)]
private def clearBit (x : Nat) : Nat := x &&& (x - 1)
private theorem count12_clear (x : Nat) : count12 (clearBit x) = count12 x - 1 := by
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
private theorem count12_zero_iff (x : Nat) : count12 x = 0 ↔ x = 0 := by
  constructor
  · intro h; have empty : x.bitIndices = [] := List.length_eq_zero_iff.mp h
    have s := Nat.sum_map_two_pow_bitIndices x
    simpa only [empty, List.map_nil, List.sum_nil] using s.symm
  · rintro rfl; simp [count12]
private theorem clearBit_zero_iff (x : Nat) : (clearBit x == 0) = true ↔ count12 x ≤ 1 := by
  rw [beq_iff_eq, ← count12_zero_iff, count12_clear]; omega
private def eligible12 (F : Finset (Finset (Fin 12))) (A : Finset (Fin 12)) : Prop :=
  A ∈ F ∨ (A.card = 2 ∧ ∀ U ∈ F, (A ∩ U).card ≤ 1)
private def stateOf12 (blocks : List Nat) : Finset (Finset (Fin 12)) :=
  blocks.toFinset.image decode12
private def quickFits (blocks : List Nat) (b : Nat) : Bool :=
  blocks.all (fun u => clearBit (u &&& b) == 0)
private def allPairs12 : List Nat := [3,5,9,17,33,65,129,257,513,1025,2049,6,10,18,34,66,130,258,514,1026,2050,12,20,36,68,132,260,516,1028,2052,24,40,72,136,264,520,1032,2056,48,80,144,272,528,1040,2064,96,160,288,544,1056,2080,192,320,576,1088,2112,384,640,1152,2176,768,1280,2304,1536,2560,3072]
private theorem mem_allPairs12 (i j : Fin 12) (hij : i < j) :
    2 ^ i.val ||| 2 ^ j.val ∈ allPairs12 := by
  fin_cases i <;> fin_cases j <;> simp_all <;> decide
private def candList : List Nat := [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,49,50,52,56,67,69,70,73,74,76,81,82,84,88,97,98,100,104,112,131,133,134,137,138,140,145,146,148,152,161,162,164,168,176,193,194,196,200,208,224,259,261,262,265,266,268,273,274,276,280,289,290,292,296,304,321,322,324,328,336,352,385,386,388,392,400,416,448,515,517,518,521,522,524,529,530,532,536,545,546,548,552,560,577,578,580,584,592,608,641,642,644,648,656,672,704,769,770,772,776,784,800,832,896,1027,1029,1030,1033,1034,1036,1041,1042,1044,1048,1057,1058,1060,1064,1072,1089,1090,1092,1096,1104,1120,1153,1154,1156,1160,1168,1184,1216,1281,1282,1284,1288,1296,1312,1344,1408,1537,1538,1540,1544,1552,1568,1600,1664,1792]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem mem_candList (x : Nat) (hlt : x < 2048) (h3 : 3 ≤ count12 x) (hmax : count12 x ≤ 3) :
    x ∈ candList := by
  have hall : (List.range 2048).all (fun y => !(3 ≤ count12 y && count12 y ≤ 3) || candList.contains y) = true := by
    decide +kernel
  have hmem := (List.all_eq_true.mp hall) x (List.mem_range.mpr hlt)
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not,
    List.contains_iff_mem] at hmem
  rcases hmem with (h | h) | h
  · exact (h h3).elim
  · exact (h hmax).elim
  · exact h
private theorem card_prefix_eq (k : Nat) (hk : k ≤ 12) :
    (Finset.univ.filter (fun i : Fin 12 => i.val < k)).card = k := by
  have heq : Finset.univ.filter (fun i : Fin 12 => i.val < k) =
      (Finset.range k).attach.image (fun x => (⟨x.1, by have := Finset.mem_range.mp x.2; omega⟩ : Fin 12)) := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach, Subtype.exists]
    constructor
    · intro hi; exact ⟨i.1, Finset.mem_range.mpr hi, Fin.ext rfl⟩
    · rintro ⟨a, ha, rfl⟩; exact Finset.mem_range.mp ha
  rw [heq, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congrArg Fin.val h)),
    Finset.card_attach, Finset.card_range]
private inductive BTree (α : Type) where
  | nil : BTree α
  | leaf : α → BTree α
  | node : BTree α → BTree α → BTree α
private def BTree.get? {α : Type} : BTree α → Nat → Option α
  | .nil, _ => none
  | .leaf a, 0 => some a
  | .leaf _, _ => none
  | .node l r, idx =>
      if (idx &&& 1) == 0 then l.get? (idx >>> 1) else r.get? (idx >>> 1)
private def posM (w i : Nat) : Nat := (w >>> (4 * i)) &&& 15
private def permuteM (pos : Nat → Nat) (mask : Nat) : Nat :=
  (decode12 mask).fold (· ||| ·) 0 (fun i => 2 ^ pos i.val)
private def permuteMBits (b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 x : Nat) : Nat :=
  (if (x &&& 1) != 0 then b0 else 0) |||
  (if (x &&& 2) != 0 then b1 else 0) |||
  (if (x &&& 4) != 0 then b2 else 0) |||
  (if (x &&& 8) != 0 then b3 else 0) |||
  (if (x &&& 16) != 0 then b4 else 0) |||
  (if (x &&& 32) != 0 then b5 else 0) |||
  (if (x &&& 64) != 0 then b6 else 0) |||
  (if (x &&& 128) != 0 then b7 else 0) |||
  (if (x &&& 256) != 0 then b8 else 0) |||
  (if (x &&& 512) != 0 then b9 else 0) |||
  (if (x &&& 1024) != 0 then b10 else 0)
private theorem and_two_pow_ne_zero (x i : Nat) :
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
private theorem ite_mask_testBit (x i k d j : Nat) (hk : k = 1 <<< i) :
    ((if (x &&& k) != 0 then 1 <<< d else 0)).testBit j = true ↔ x.testBit i = true ∧ d = j := by
  subst hk; rw [and_two_pow_ne_zero]
  cases x.testBit i <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow]
private theorem testBit_permuteM (pos : Nat → Nat) (x j : Nat) (hx : x < 2048) :
    (permuteM pos x).testBit j = true ↔ ∃ i < 11, x.testBit i = true ∧ pos i = j := by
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
    have hlt : i.val < 11 := by
      by_contra hge
      have := Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 11 ≤ i.val)))
      rw [this] at ht; contradiction
    exact ⟨i.val, hlt, ht, h2⟩
  · rintro ⟨i, hi, h1, h2⟩
    exact ⟨⟨i, by omega⟩, mem_filter.mpr ⟨mem_univ _, h1⟩, h2⟩
private theorem permuteMBits_eq (w x : Nat) (hx : x < 2048) :
    permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10) x = permuteM (posM w) x := by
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
    ite_mask_testBit x 9 512 _ j rfl,
    ite_mask_testBit x 10 1024 _ j rfl]
  constructor
  · intro h; rcases h with ((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h)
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
    · exact ⟨10, by decide, h⟩
  · rintro ⟨i, hi, h1, h2⟩; interval_cases i <;> simp [h1, h2]
private theorem witness_equiv12 (w : Nat)
    (h : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) = 2047) :
    ∃ e : Fin 12 ≃ Fin 12,
      (∀ i : Fin 12, i.val < 11 → (e i).val = posM w i.val) ∧
      (∀ i : Fin 12, i.val < 11 → (e i).val < 11) := by
  have hlt_m : ∀ k < 11, posM w k < 11 := by
    intro k hk; by_contra hge
    have hbit : (2047 : Nat).testBit (posM w k) = false :=
      Nat.testBit_lt_two_pow (by
        have h1 : 2 ^ 11 ≤ 2 ^ posM w k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        omega)
    have hbit2 : ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)).testBit (posM w k) = true := by
      simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
        Nat.testBit_two_pow, decide_eq_true_eq]
      interval_cases k <;> simp
    rw [h] at hbit2; rw [hbit] at hbit2; contradiction
  let f : Fin 11 → Fin 11 := fun i => ⟨posM w i.val, hlt_m i.val i.isLt⟩
  have hsurj : Function.Surjective f := by
    intro j
    have hj : (2047 : Nat).testBit j.val = true := by fin_cases j <;> rfl
    rw [← h] at hj
    simp only [Nat.testBit_or, Bool.or_eq_true, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, decide_eq_true_eq] at hj
    rcases hj with ((((((((((hk | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk) | hk)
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
    · exact ⟨⟨10, by decide⟩, Fin.ext hk⟩
  have hinj : Function.Injective f := Finite.injective_iff_surjective.mpr hsurj
  let g : Fin 12 → Fin 12 := fun i =>
    if hi : i.val < 11 then ⟨(f ⟨i.val, hi⟩).val, by have := (f ⟨i.val, hi⟩).isLt; omega⟩ else i
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases ha : a.val < 11 <;> by_cases hb : b.val < 11
    · simp only [g, dif_pos ha, dif_pos hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := hinj (Fin.ext hv)
      exact Fin.ext (congrArg (Fin.val (n := 11)) this)
    · simp only [g, dif_pos ha, dif_neg hb] at hab
      have hv : (f ⟨a.val, ha⟩).val = b.val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨a.val, ha⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_pos hb] at hab
      have hv : a.val = (f ⟨b.val, hb⟩).val := congrArg (Fin.val (n := 12)) hab
      have := (f ⟨b.val, hb⟩).isLt; omega
    · simp only [g, dif_neg ha, dif_neg hb] at hab; exact hab
  refine ⟨Equiv.ofBijective g ⟨hginj, Finite.injective_iff_surjective.mp hginj⟩, ?_, ?_⟩
  · intro i hi; change (g i).val = posM w i.val; simp [g, hi, f]
  · intro i hi; change (g i).val < 11; simp [g, hi, f]; exact hlt_m i.val hi
private theorem encode12_map_dom (A : Finset (Fin 12)) (e : Fin 12 ≃ Fin 12) (pos : Nat → Nat)
    (hdom : ∀ x ∈ A, x.val < 11) (he : ∀ x : Fin 12, x.val < 11 → (e x).val = pos x.val) :
    encode12 (A.map e.toEmbedding) = permuteM pos (encode12 A) := by
  rw [permuteM, decode12_encode12]
  induction A using Finset.induction_on with
  | empty => simp [encode12]
  | @insert a A ha ih =>
    have ha9 : a.val < 11 := hdom a (mem_insert_self _ _)
    have hA9 : ∀ x ∈ A, x.val < 11 := fun x hx => hdom x (mem_insert_of_mem hx)
    rw [Finset.map_insert, Equiv.coe_toEmbedding, show encode12 (insert (e a) (A.map e.toEmbedding)) =
        2 ^ (e a).val ||| encode12 (A.map e.toEmbedding) from fold_insert (by simpa using ha),
      fold_insert ha, he a ha9, ih hA9]
private def checkColorGo12 : List Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Nat → Bool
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
private def checkColor12 (blocks : List Nat) (col : Nat) : Bool :=
  checkColorGo12 (blocks ++ allPairs12.filter (quickFits blocks)) col 0 0 0 0 0 0 0 0 0 0 0 0
private def getAcc12 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat) (k : Fin 12) : Nat :=
  if k.val = 0 then c0 else if k.val = 1 then c1 else if k.val = 2 then c2 else if k.val = 3 then c3 else if k.val = 4 then c4 else if k.val = 5 then c5 else if k.val = 6 then c6 else if k.val = 7 then c7 else if k.val = 8 then c8 else if k.val = 9 then c9 else if k.val = 10 then c10 else c11
private theorem getAcc12_upd0 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 (c0 ||| x) c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨0, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨0, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd1 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 (c1 ||| x) c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨1, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨1, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd2 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 (c2 ||| x) c3 c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨2, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨2, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd3 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 (c3 ||| x) c4 c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨3, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨3, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd4 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 (c4 ||| x) c5 c6 c7 c8 c9 c10 c11 k =
      if k = ⟨4, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨4, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd5 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 (c5 ||| x) c6 c7 c8 c9 c10 c11 k =
      if k = ⟨5, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨5, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd6 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 (c6 ||| x) c7 c8 c9 c10 c11 k =
      if k = ⟨6, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨6, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd7 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 (c7 ||| x) c8 c9 c10 c11 k =
      if k = ⟨7, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨7, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd8 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 (c8 ||| x) c9 c10 c11 k =
      if k = ⟨8, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨8, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd9 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 (c9 ||| x) c10 c11 k =
      if k = ⟨9, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨9, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd10 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 (c10 ||| x) c11 k =
      if k = ⟨10, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨10, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private theorem getAcc12_upd11 (c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 x : Nat) (k : Fin 12) :
    getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 (c11 ||| x) k =
      if k = ⟨11, by decide⟩ then getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 ⟨11, by decide⟩ ||| x
      else getAcc12 c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 k := by fin_cases k <;> simp [getAcc12]
private def colorOf12 (code i : Nat) : Fin 12 :=
  ⟨min 11 ((code >>> (4 * i)) &&& 15), by omega⟩
private theorem colorOf12_succ (code i : Nat) :
    colorOf12 code (i + 1) = colorOf12 (code >>> 4) i := by
  apply Fin.ext; simp only [colorOf12]
  rw [show 4 * (i + 1) = 4 + 4 * i by omega, Nat.shiftRight_add]
private theorem land_or_zero_left {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (a &&& x) = 0 := by
  apply Nat.eq_of_testBit_eq; intro k
  have hk := congrArg (fun t => t.testBit k) h
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.zero_testBit] at hk ⊢
  cases ha : a.testBit k <;> cases hb : b.testBit k <;> cases hx : x.testBit k <;> simp_all
private theorem land_or_zero_right {a b x : Nat} (h : ((a ||| b) &&& x) = 0) : (b &&& x) = 0 := by
  rw [Nat.or_comm] at h; exact land_or_zero_left h
private theorem checkColorGo12_step {xs : List Nat} {x next c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat}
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
private theorem checkColorGo12_spec (xs : List Nat) (code c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : Nat)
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
private theorem coloring_of_checkColor12 (blocks : List Nat) (col : Nat)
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
private structure Row where
  blocks : List Nat
  col : Nat
  exts : List Nat
private def rowCands (blocks : List Nat) : List Nat :=
  if blocks.toFinset.card < 9 then candList.filter (quickFits blocks) else []
private def rowsCount : Nat := 101
private def checkOneExt (tree : BTree Row) (blocks : List Nat) (b code : Nat) : Bool :=
  let dest := code >>> 44
  if dest < rowsCount then
    match tree.get? dest with
    | none => false
    | some dst =>
        let w := code
        if ((1 <<< posM w 0) ||| (1 <<< posM w 1) ||| (1 <<< posM w 2) ||| (1 <<< posM w 3) ||| (1 <<< posM w 4) ||| (1 <<< posM w 5) ||| (1 <<< posM w 6) ||| (1 <<< posM w 7) ||| (1 <<< posM w 8) ||| (1 <<< posM w 9) ||| (1 <<< posM w 10)) == 2047 then
          let img := (b :: blocks).map (permuteMBits (1 <<< posM w 0) (1 <<< posM w 1) (1 <<< posM w 2) (1 <<< posM w 3) (1 <<< posM w 4) (1 <<< posM w 5) (1 <<< posM w 6) (1 <<< posM w 7) (1 <<< posM w 8) (1 <<< posM w 9) (1 <<< posM w 10))
          img.all (fun x => dst.blocks.contains x) && dst.blocks.all (fun x => img.contains x)
        else false
  else false
private def checkExts (tree : BTree Row) (blocks : List Nat) : List Nat → List Nat → Bool
  | [], [] => true
  | b :: bs, code :: cs => checkOneExt tree blocks b code && checkExts tree blocks bs cs
  | _, _ => false
private theorem checkExts_mem (tree : BTree Row) (blocks : List Nat) (bs cs : List Nat)
    (h : checkExts tree blocks bs cs = true) (b : Nat) (hb : b ∈ bs) :
    ∃ code, checkOneExt tree blocks b code = true := by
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
private def checkRow (tree : BTree Row) (r : Row) : Bool :=
  r.blocks.all (fun x => x < 2048) &&
  checkColor12 r.blocks r.col &&
  checkExts tree r.blocks (rowCands r.blocks) r.exts
private def checkIdx (tree : BTree Row) (idx : Nat) : Bool :=
  match tree.get? idx with
  | none => false
  | some r => checkRow tree r
private def checkRange (tree : BTree Row) : Nat → Nat → Bool
  | _, 0 => true
  | start, n + 1 => checkIdx tree start && checkRange tree (start + 1) n
private theorem checkRange_mem {tree : BTree Row} {start len idx : Nat}
    (h : checkRange tree start len = true) (hlo : start ≤ idx) (hhi : idx < start + len) :
    checkIdx tree idx = true := by
  induction len generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [checkRange, Bool.and_eq_true] at h
    by_cases heq : idx = start
    · subst heq; exact h.1
    · exact ih h.2 (by omega) (by omega)
private theorem get?_some_of_lt {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) : ∃ row, tree.get? idx = some row := by
  have h := hall idx hidx; unfold checkIdx at h
  cases hget : tree.get? idx with
  | none => simp [hget] at h
  | some r => exact ⟨r, rfl⟩
private theorem row_colored {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row) :
    ∃ c : Finset (Fin 12) → Fin 12, ∀ A B,
      eligible12 (stateOf12 row.blocks) A → eligible12 (stateOf12 row.blocks) B →
      A ≠ B → (A ∩ B).Nonempty → c A ≠ c B := by
  have h := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact coloring_of_checkColor12 row.blocks row.col
    (fun x hx => lt_trans (h.1.1 x hx) (by decide : 2048 < 4096)) h.1.2
private theorem step_of_checked {tree : BTree Row} (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    {idx : Nat} (hidx : idx < rowsCount) {row : Row} (hget : tree.get? idx = some row)
    (B : Finset (Fin 12)) (hB3 : 3 ≤ B.card) (hBmax : B.card ≤ 3)
    (hBdom : ∀ x ∈ B, x.val < 11)
    (hCard : (stateOf12 row.blocks).card < 9)
    (hBfit : ∀ U ∈ stateOf12 row.blocks, (B ∩ U).card ≤ 1) :
    ∃ (dest : Nat) (_ : dest < rowsCount) (dst : Row) (_ : tree.get? dest = some dst)
      (e : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 11 → (e x).val < 11) ∧
      stateOf12 dst.blocks = (insert B (stateOf12 row.blocks)).image (Finset.map e.toEmbedding) := by
  have hrow := hall idx hidx
  simp only [checkIdx, hget, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hrow
  have hblks_lt : ∀ x ∈ row.blocks, x < 2048 := hrow.1.1
  have hbm_lt : encode12 B < 2048 := encode12_lt_of_dom hBdom
  have hb_in_cand : encode12 B ∈ candList :=
    mem_candList (encode12 B) hbm_lt (by rw [count12_encode12]; exact hB3) (by rw [count12_encode12]; exact hBmax)
  have hb_qfits : quickFits row.blocks (encode12 B) = true := by
    rw [quickFits, List.all_eq_true]
    intro u hu
    have hu_lt := lt_trans (hblks_lt u hu) (by decide : 2048 < 4096)
    rw [clearBit_zero_iff, ← encode12_decode12 hu_lt, ← encode12_inter, count12_encode12]
    rw [Finset.inter_comm]
    exact hBfit (decode12 u) (Finset.mem_image.mpr ⟨u, List.mem_toFinset.mpr hu, rfl⟩)
  have hcard_eq : (stateOf12 row.blocks).card = row.blocks.toFinset.card := by
    unfold stateOf12
    apply Finset.card_image_of_injOn
    intro a ha b hb hab
    have ha' := hblks_lt a (List.mem_toFinset.mp ha)
    have hb' := hblks_lt b (List.mem_toFinset.mp hb)
    have heq := congrArg encode12 hab
    rwa [encode12_decode12 (by omega : a < 4096),
      encode12_decode12 (by omega : b < 4096)] at heq
  have hb_rc : encode12 B ∈ rowCands row.blocks := by
    rw [rowCands, if_pos (hcard_eq ▸ hCard)]
    exact List.mem_filter.mpr ⟨hb_in_cand, hb_qfits⟩
  obtain ⟨code, hcode⟩ := checkExts_mem tree row.blocks (rowCands row.blocks) row.exts hrow.2 (encode12 B) hb_rc
  unfold checkOneExt at hcode
  dsimp only at hcode
  split at hcode
  · rename_i hdest_lt
    cases hgd : tree.get? (code >>> 44) with
    | none => simp [hgd] at hcode
    | some dst =>
      simp only [hgd] at hcode
      split at hcode
      · rename_i hmask_eq
        rw [beq_iff_eq] at hmask_eq
        simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at hcode
        obtain ⟨e, he_pos, he_dom⟩ := witness_equiv12 code hmask_eq
        have hdst_row := hall (code >>> 44) hdest_lt
        simp only [checkIdx, hgd, checkRow, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hdst_row
        have hdst_lt : ∀ x ∈ dst.blocks, x < 2048 := hdst_row.1.1
        refine ⟨code >>> 44, hdest_lt, dst, hgd, e, he_dom, ?_⟩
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
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 4096))]
          · have hu_lt := hblks_lt u hu_row
            refine ⟨decode12 u, Or.inr ⟨u, hu_row, rfl⟩, ?_⟩
            apply encode12_injective
            rw [encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 2048 < 4096)),
              ← permuteMBits_eq code u hu_lt, huy,
              encode12_decode12 (lt_trans (hdst_lt y hy_dst) (by decide : 2048 < 4096))]
        · rintro ⟨A, hAB | ⟨u, hu_row, rfl⟩, rfl⟩
          · rw [hAB]
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_self ..))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 4096)),
              permuteMBits_eq code (encode12 B) hbm_lt,
              encode12_map_dom B e (posM code) hBdom he_pos]
          · have hu_lt := hblks_lt u hu_row
            have hm := hcode.1 _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hu_row))
            refine ⟨_, hm, ?_⟩
            apply encode12_injective
            rw [encode12_decode12 (lt_trans (hdst_lt _ hm) (by decide : 2048 < 4096)),
              permuteMBits_eq code u hu_lt,
              encode12_map_dom (decode12 u) e (posM code) (decode12_dom hu_lt) he_pos,
              encode12_decode12 (lt_trans hu_lt (by decide : 2048 < 4096))]
      · contradiction
  · contradiction
private theorem reaches_descending_from_seed {tree : BTree Row}
    {initIdx : Nat} (hinit_lt : initIdx < rowsCount)
    {seedBlocks : List Nat} (hinit_get : (tree.get? initIdx).map Row.blocks = some seedBlocks)
    (hall : ∀ idx < rowsCount, checkIdx tree idx = true)
    (J : Finset (Finset (Fin 12))) (J0 : Finset (Finset (Fin 12)))
    (hJ0_sub : J0 ⊆ J)
    (hseed_eq : stateOf12 seedBlocks = J0)
    (hcard : J.card ≤ 9)
    (hlarge : ∀ B ∈ J, 3 ≤ B.card)
    (hmax : ∀ B ∈ J \ J0, B.card ≤ 3)
    (hdom : ∀ B ∈ J, ∀ x ∈ B, x.val < 11)
    (hlin : ∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) :
    ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
      (g : Fin 12 ≃ Fin 12),
      (∀ x : Fin 12, x.val < 11 → (g x).val < 11) ∧
      stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) := by
  suffices h : ∀ k (J : Finset (Finset (Fin 12))),
      (J \ J0).card = k → J0 ⊆ J →
      J.card ≤ 9 →
      (∀ B ∈ J, 3 ≤ B.card) →
      (∀ B ∈ J \ J0, B.card ≤ 3) →
      (∀ B ∈ J, ∀ x ∈ B, x.val < 11) →
      (∀ A ∈ J, ∀ B ∈ J, A ≠ B → (A ∩ B).card ≤ 1) →
      ∃ (idx : Nat) (_ : idx < rowsCount) (row : Row) (_ : tree.get? idx = some row)
        (g : Fin 12 ≃ Fin 12),
        (∀ x : Fin 12, x.val < 11 → (g x).val < 11) ∧
        stateOf12 row.blocks = J.image (Finset.map g.toEmbedding) from
    h (J \ J0).card J rfl hJ0_sub hcard hlarge hmax hdom hlin
  intro k
  induction k with
  | zero =>
    intro J hk hsub _ _ _ _ _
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
    intro J hk hsub hcard hlarge hmax hdom hlin
    have hne : (J \ J0).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨B, hB_sd, hB_min_sd⟩ := Finset.exists_min_image (J \ J0) Finset.card hne
    have hBJ : B ∈ J := (Finset.mem_sdiff.mp hB_sd).1
    have hBJ0 : B ∉ J0 := (Finset.mem_sdiff.mp hB_sd).2
    let J' := J.erase B
    have hJ0_sub' : J0 ⊆ J' := fun x hx => Finset.mem_erase.mpr ⟨fun heq => hBJ0 (heq ▸ hx), hsub hx⟩
    have hsd_eq : J' \ J0 = (J \ J0).erase B := by
      ext x; simp only [J', Finset.mem_sdiff, Finset.mem_erase]; tauto
    have hk' : (J' \ J0).card = k := by rw [hsd_eq, Finset.card_erase_of_mem hB_sd, hk]; rfl
    have hJ'_sub : J' ⊆ J := Finset.erase_subset B J
    have hcard' : J'.card < 9 := by
      have h := Finset.card_erase_add_one hBJ
      change J'.card + 1 = J.card at h
      omega
    obtain ⟨idx, hidx, row, hget, g, hg_dom, hstate⟩ :=
      ih J' hk' hJ0_sub' (by omega)
        (fun X hX => hlarge X (hJ'_sub hX))
        (fun X hX => hmax X (by rw [hsd_eq] at hX; exact Finset.mem_of_mem_erase hX))
        (fun X hX => hdom X (hJ'_sub hX))
        (fun A hA C hC => hlin A (hJ'_sub hA) C (hJ'_sub hC))
    let Bg := B.map g.toEmbedding
    have hBg3 : 3 ≤ Bg.card := by simp only [Bg, Finset.card_map]; exact hlarge B hBJ
    have hBgmax : Bg.card ≤ 3 := by simp only [Bg, Finset.card_map]; exact hmax B hB_sd
    have hBgdom : ∀ x ∈ Bg, x.val < 11 := by
      intro x hx; obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx
      exact hg_dom a (hdom B hBJ a ha)
    have hrow_card : (stateOf12 row.blocks).card < 9 := by
      rw [hstate, Finset.card_image_of_injective _ (Finset.map_injective g.toEmbedding)]
      exact hcard'
    have hBgfit : ∀ U ∈ stateOf12 row.blocks, (Bg ∩ U).card ≤ 1 := by
      intro U hU; rw [hstate] at hU
      obtain ⟨A, hAJ', rfl⟩ := Finset.mem_image.mp hU
      have hneBA : B ≠ A := fun heq => (Finset.mem_erase.mp hAJ').1 heq.symm
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B hBJ A (hJ'_sub hAJ') hneBA
    obtain ⟨dest, hdest, dst, hdst, e, he_dom, hdst_state⟩ :=
      step_of_checked hall hidx hget Bg hBg3 hBgmax hBgdom hrow_card hBgfit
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
private theorem checkRange_add {tree : BTree Row} {s s2 a b c : Nat}
    (hs : s + a = s2) (hc : a + b = c)
    (ha : checkRange tree s a = true) (hb : checkRange tree s2 b = true) :
    checkRange tree s c = true := by
  subst hs; subst hc
  induction a generalizing s with
  | zero => rw [Nat.zero_add]; simpa using hb
  | succ a ih =>
    rw [Nat.succ_add]; simp only [checkRange, Bool.and_eq_true] at ha ⊢
    exact ⟨ha.1, ih ha.2 (by rwa [show s + 1 + a = s + (a + 1) by omega])⟩
private def row0 : Row := { blocks := [7,25,97,42,82,76], col := 0x45a1b2a89039b61908a77309560648287643122175665374543210, exts := [29242122580496,46834308624912,46834257322512,46834257106272,46830282093072,46830230790672,46830230574432,64426494669328,64426493686273,82018680713744,64426493478193,82018680575024,82018593760304,64426390873393,46701433074192,46701381771792,46701381555552,64362070159888,64362069176833,81954256204304,64362068968753,81954256065584,81954169250864,64361966363953,64354017096208,64354016113153,81946203140624,64354015905073,81946203001904,81946116187184,64353913300273,99610866758160,43609056621072,43609005318672,43609005102432,62300485857808,62300484874753,79892671902224,62300484666673,79892671763504,79892584948784,62300382061873,62292432794128,62292431811073,79884618838544,62292431602993,79884618699824,79884531885104,62292328998193,98580074607120,62099159265808,62099158282753,79691345310224,62099158074673,79691345171504,79691258356784,62099055469873,98451225588240,98439145992720] }
private def row1 : Row := { blocks := [7,25,97,42,82,76,52], col := 0x36aa89910589b671480a0523b407282731452176765436543210, exts := [117203052802576,117203051819521,134795238846992,117203051611441,134795238708272,134795151893552,117202949006641,117138628293136,117138627310081,134730814337552,117138627102001,134730814198832,134730727384112,117138524497201,117130575229456,117130574246401,134722761273872,117130574038321,134722761135152,134722674320432,117130471433521,152387424891408,115077043991056,115077043008001,132669230035472,115077042799921,132669229896752,132669143082032,115076940195121,115068990927376,115068989944321,132661176971792,115068989736241,132661176833072,132661090018352,115068887131441,151356632740368,114875717399056,114875716416001,132467903443472,114875716207921,132467903304752,132467816490032,114875613603121,151227783721488,151215704125968] }
private def row2 : Row := { blocks := [7,25,97,42,82,76,148], col := 0xa2840b09481b69387915350a692a676173476521543762543210, exts := [169979610935824,169979610797104,187571796980240,187571746660865,187571746505825,205163983024656,187571696186390,169915186426384,169915186287664,187507372470800,187507322151425,187507321996385,205099558515216,187507271676950,222756169069072,222756118749697,240348355113488,222756118594657,240348354974768,257940541157904,222756068275222,275532727202320,167853602124304,167853601985584,185445788168720,185445737849345,185445737694305,203037974213136,185445687374870,221725376918032,221725326598657,239317562962448,221725326443617,239317562823728,256909749006864,221725276124182,274501935051280,221596527899152,221596477579777,239188713943568,221596477424737,239188713804848,256780899987984,221596427105302,274373086032400,293124913246736] }
private def row3 : Row := { blocks := [7,25,97,42,82,76,385], col := 0xa7993a4120816a56809350b67204878764312125786435543210, exts := [117203052802576,187571796980240,187571745677840,187571745461600,187567770448400,187567719146000,187567718929760,222623293518352,222623242215952,222623241999712,310717099291152,328309285335568,310717099152432,328309285196848,328309198382128,310717012337712,310713072759312,328305258803728,310713072620592,328305258665008,328305171850288,310712985805872,219530917065232,219530865762832,219530865546592,309686307140112,327278493184528,309686307001392,327278493045808,327278406231088,309686220186672,309682280608272,327274466652688,309682280469552,327274466513968,327274379699248,309682193654832,345901471379984,363493657424400,381085843468816,363493657285680,381085843330096,381085756515376,363493570470960,398678029513232,398674002981392] }
private def row4 : Row := { blocks := [7,25,97,42,82,76,388], col := 0xa829015960137a485ab35a806240677641217928637543543210, exts := [134795238846992,205163931506016,205159904974176,240215479562768,240215428260368,257807614088544,328244860826128,328244859843073,328244776927843,416270215557648,416270164255248,328244759171683,328236807762448,328236806779393,328236723864163,416266189025808,416266137723408,328236706108003,237123103109648,237123051807248,254715237635424,326183276524048,326183275540993,326183192625763,415239423406608,415239372104208,326183174869603,326175223460368,326175222477313,326175139562083,415235396874768,415235345572368,326175121805923,378758508065296,378758507082241,433862401602064,378758424167011,451454587646480,451454536344080,378758406410851,469046773690896,469042747159056] }
private def row5 : Row := { blocks := [7,25,97,42,82,76,896], col := 0x4521aa83986190ab773985606492876431221756653740543210, exts := [152387424891408,275532727202320,275532675899920,275532675683680,275528700670480,275528649368080,275528649151840,275399851651600,275399800349200,275399800132960,289899661242896,289899609940496,289899609724256,396552020701712,396552019718657,466920764879376,396552019510577,466920764740656,466920677925936,396551916905777,396543967638032,396543966654977,466912711815696,396543966446897,466912711676976,466912624862256,396543863842097,396350694109712,396350693126657,466719438287376,396350692918577,466719438148656,466719351333936,396350590313777] }
private def row6 : Row := { blocks := [7,25,97,42,82,76,52,385], col := 0x3a85091960a3b79401a8752076284421782176565436543210, exts := [486638959735312,504231145779728,486638959596592,504231145641008,504231058826288,486638872781872,486634933203472,504227119247888,486634933064752,504227119109168,504227032294448,486634846250032,485608167584272,503200353628688,485608167445552,503200353489968,503200266675248,485608080630832,485604141052432,503196327096848,485604140913712,503196326958128,503196240143408,485604054098992,521823331824144,539415517868560,557007703912976,539415517729840,557007703774256,557007616959536,539415430915120,574599889957392,574595863425552] }
private def row7 : Row := { blocks := [7,25,97,42,82,76,52,388], col := 0x18aa909853068b4b970052376742a243761525374616543210, exts := [504166721270288,504166720287233,504166637372003,592192076001808,592192024699408,504166619615843,504158668206608,504158667223553,504158584308323,592188049469968,592187998167568,504158566552163,502105136968208,502105135985153,502105053069923,591161283850768,591161232548368,502105035313763,502097083904528,502097082921473,502097000006243,591157257318928,591157206016528,502096982250083,554680368509456,554680367526401,609784262046224,554680284611171,627376448090640,627376396788240,554680266855011,644968634135056,644964607603216] }
private def row8 : Row := { blocks := [7,25,97,42,82,76,52,896], col := 0x36b98a58a36114958097324082727a14521767654306543210, exts := [572473881145872,572473880162817,642842625323536,572473879954737,642842625184816,642842538370096,572473777349937,572465828082192,572465827099137,642834572259856,572465826891057,642834572121136,642834485306416,572465724286257,572272554553872,572272553570817,642641298731536,572272553362737,642641298592816,642641211778096,572272450757937] }
private def row9 : Row := { blocks := [7,25,97,42,82,76,148,292], col := 0x1a9b540a839816780753b08667204436765215437612543210, exts := [662560820179472,662556792664577,662560736281187,662556691993187,680153006223888,697745192268304,697745141948929,697745108370019,715337378312720,697745091596854,697741114434064,697741164753409,697741080855094,715333300478480,697741064082019,732929564357136,679122214072848,696714400117264,696714349797889,696714316218979,714306586161680,696714299445814,696710322283024,696710372602369,696710288704054,714302508327440,696710271930979,731898772206096,750521750401552,750517722886657,768113936445968,750521666503267,785706122490384,785702044656144,750517622215267,803298308534800,803294230700560] }
private def row10 : Row := { blocks := [7,25,97,42,82,76,148,385], col := 0xa924b108489a03178953507620687617347652154362543210, exts := [662560820179472,662560820040752,697680767758864,697680767620144,820890494579216,820890494440496,838482680623632,856074866668048,873667052712464,891259238756880,873667052573744,891259238618160,908851424801296,926443610845712,695619183456784,695619183318064,819859702428176,819859702289456,837451888472592,855044074517008,872636260561424,890228446605840,872636260422704,890228446467120,907820632650256,925412818694672,944035796890128,961627982934544,979220168978960,961627982795824,979220168840240,996812355023376,1014404541067792,1031996727112208,1049588913156624] }
private def row11 : Row := { blocks := [7,25,97,42,82,76,148,416], col := 0x2a99a485768013b18306570726443186765215437602543210, exts := [715272953803280,715272953664560,838418256114192,838418205794817,838418205639777,838418155320342,1067181099201040,1067181048881665,1084773285245456,1067181048726625,1084773285106736,1067180998407190,713211369501200,713211369362480,836356671812112,836356621492737,836356621337697,836356571018262,1066150307050000,1066150256730625,1083742493094416,1066150256575585,1083742492955696,1066150206256150,1102365471289872,1102365420970497,1119957657334288,1102365420815457,1119957657195568,1137549843378704,1102365370496022,1155142029423120,1172734215467536] }
private def row12 : Row := { blocks := [7,25,97,42,82,76,148,769], col := 0x8a24509481a803971a56307820697317647652154632543210, exts := [697741114434064,697741114217824,873667002393089,873667002238049,1067181099201040,926443510051862,697612265415184,697612265198944,873602577883649,873602577728609,1067116674691600,926379085542422,748395741590032,748395741451312,941909788078608,959501923803649,959501923648609,1100239462478352,1012278431462422,1190326401511952,1207918587556368,1190326401373232,1207918587417648,1225510773600784,1243102959645200,1260695145689616,1190261977002512,1207854163046928,1190261976863792,1207854162908208,1225446349091344,1243038535135760,1260630721180176] }
private def row13 : Row := { blocks := [7,25,97,42,82,76,148,772], col := 0xa928039a518690018476573927064436765215437612543210, exts := [715333300262240,891259238756880,891259188437505,891259154858595,1084773285245456,891259138085430,715204451243360,891194814247440,891194763928065,891194730349155,1084708860736016,891194713575990,765987927634448,783580113540144,977094160167440,977094109848065,977094076269155,1117831648522768,977094059495990,1206887795405328,1206887745085953,1206887711507043,1278287331734032,1295879517778448,1206887694733878,1313471703822864,1206758946386448,1206758896067073,1206758862488163,1278222907224592,1295815093269008,1206758845714998,1313407279313424] }
private def row14 : Row := { blocks := [7,25,97,42,82,76,148,800], col := 0xa289009481b963875350b6426a761734765215437612543210, exts := [908851424801296,908851374481921,908851374326881,908851324007446,908787000291856,908786949972481,908786949817441,908786899498006,782480819184144,782480818967904,994686346211856,994686295892481,994686295737441,1135423834567184,994686245418006,1224479981449744,1224479931130369,1294848725627408,1224479930975329,1294848725488688,1224479880655894,1331063889867280,1224351132430864,1224351082111489,1294719876608528,1224351081956449,1294719876469808,1224351031637014,1330999465357840] }
private def row15 : Row := { blocks := [7,25,97,42,82,76,148,896], col := 0xa2945389381710a85876390276461497765215437602543210, exts := [732929564357136,732929564218416,732865139847696,732865139708976,801172299723280,801172299584560,1029870718300688,1029870667981313,1029870667826273,1153016020611600,1029870617506838,1259664353538576,1259664303219201,1312440911671824,1259664303064161,1312440911533104,1330033097716240,1259664252744726,1259535504519696,1259535454200321,1312312062652944,1259535454045281,1312312062514224,1329904248697360,1259535403725846] }
private def row16 : Row := { blocks := [7,25,97,42,82,76,148,1792], col := 0x1293895b3167a5814096876274087436765215437602543210, exts := [803294230700560,803294230484320,1049588913156624,1049588862837249,1049588862682209,1172734215467536,1049588812362774,803165381681680,803165381465440,1049524488647184,1049524438327809,1049524438172769,1172669790958096,1049524387853334,800073005228560,800073005012320,1047462904345104,1047462854025729,1047462853870689,1170608206656016,1047462803551254] }
private def row17 : Row := { blocks := [7,25,97,42,82,76,385,642], col := 0xa7991a42138065807930587606428876431225664315543210, exts := [486638959735312,820890494579216,820890443276816,856074815149408,873663026180624,873662974878224,926439532795232,873534126842369,873534176178689,926310681810182,1348656075911696,1366248261956112,1383840448000528,1383840396698128,1366248210653712,1187101149508112,1187101098205712,1239877656122720,1401432634044944,1419024820089360,1436617006133776,1436616954831376,1419024768786960,1454209192178192,1471801378222608,1489393564267024,1506985750311440,1506985699009040,1489393512964624,1454144766685697,1471736952730113,1489329138774529,1506921275482625,1506921324818945,1489329089438209,1524577936355856] }
private def row18 : Row := { blocks := [7,25,97,42,82,76,385,644], col := 0x982a01480163b5a7863756902407a764121592763435543210, exts := [504231145779728,838482629104992,891255212225040,891255160922640,908847346750816,1067048172131680,1348652049379856,1383836421329968,1542170122400272,1542170071097872,1383836334515248,1204693335552528,1204693284250128,1222285470078304,1400401841893904,1435586213844016,1559762308444688,1559762257142288,1435586127029296,1470766559539728,1577354494489104,1505950931489840,1594946680533520,1594946629231120,1505950844675120,1612538866577936,1630131052622352,1647723238666768,1665315424711184,1665315373408784,1647723187364368,1682907610755600] }
private def row19 : Row := { blocks := [7,25,97,42,82,76,385,1537], col := 0x62a8991a108365407b35708602467876431279512435543210, exts := [521823331824144,944035796890128,944035745587728,944035745371488,944031770358288,944031719055888,944031718839648,941708461486608,941708410184208,941708409967968,1454144766685697,1612538866577936,1454144766477617,1612538866439216,1612538779624496,1454144663872817,1454136713622017,1612534840046096,1454136713413937,1612534839907376,1612534753092656,1454136610809137,940677669335568,940677618033168,940677617816928,1452083182383617,1611508074426896,1452083182175537,1611508074288176,1611507987473456,1452083079570737,1452075129319937,1611504047895056,1452075129111857,1611504047756336,1611503960941616,1452075026507057] }
private def row20 : Row := { blocks := [7,25,97,42,82,76,385,1538], col := 0x5a1a9982307b14908773560a06824876431227664315543210, exts := [539415517868560,961627982934544,961627931632144,1014404489549152,961623956402704,961623905100304,1014400463017312,959300597211649,959300646547969,1012077152179462,1630131052622352,1489329138566449,1647723238528048,1647723151713328,1489329035961649,1630127026090512,1489321085502769,1647719211996208,1647719125181488,1489320982897969,958269805060609,958269854396929,1011046360028422,1629100260471312,1487267554264369,1646692446377008,1646692359562288,1487267451659569,1629096233939472,1487259501200689,1646688419845168,1646688333030448,1487259398595889] }
private def row21 : Row := { blocks := [7,25,97,42,82,76,385,1540], col := 0x8a29191b106785408a35907602746764126785246533543210, exts := [557007703912976,979220168978960,979220117676560,996812303504736,979216142447120,979216091144720,996808276972896,1100038084367712,1471736952730113,1506921275327585,1665315424572464,1665315337757744,1506921222059105,1471728899666433,1506913222263905,1665311398040624,1665311311225904,1506913168995425,1099007292216672,1469675368428033,1504859691025505,1664284632421424,1664284545606704,1504859637757025,1469667315364353,1504851637961825,1664280605889584,1664280519074864,1504851584693345] }
private def row22 : Row := { blocks := [7,25,97,42,82,76,385,1664], col := 0x57932a1980b48a693658700247687643122a91864305543210, exts := [574599889957392,1031996727112208,1031996675809808,1031996675593568,1049584886624784,1049584835322384,1049584835106144,1260562270138896,1260562218836496,1260562218620256,1524573909824016,1682903584223760,1524573909685296,1682903584085040,1682903497270320,1524573822870576,1257469893685776,1257469842383376,1257469842167136,1523543117672976,1681872792072720,1523543117534256,1681872791934000,1681872705119280,1523543030719536] }
private def row23 : Row := { blocks := [7,25,97,42,82,76,388,656], col := 0x2918b61a083194580737566027476412a95265374803543210, exts := [592192076001808,1084769207194976,1084640358392336,1542097644827152,1542097594507777,1542033169843297,1700499796800016,1542033119523862,1275062079730192,1292654214472208,1292589789746528,1557636299633168,1557636249313793,1557571824649313,1718091982844432,1557571774329878,1663181362835984,1663181312516609,1663181278937699,1735684168888848,1753276354933264,1663181262164534,1662988089168944,1662988005303299,1735619744240688,1662988038833249,1753211930285104,1662987988513814,1770868540977680] }
private def row24 : Row := { blocks := [7,25,97,42,82,76,388,1540], col := 0xa929880113a07465b9083a5772046612517623765443543210, exts := [609784262046224,1137549791860064,1137545765328224,1135222456456544,1577290069979664,1577290068996609,1577289986081379,1735619744240688,1735619657425968,1577289968325219,1577282016915984,1577282015932929,1577281933017699,1735611691177008,1735611604362288,1577281915261539,1134191664305504,1575228485677584,1575228484694529,1575228401779299,1733558159938608,1733558073123888,1575228384023139,1575220432613904,1575220431630849,1575220348715619,1733550106874928,1733550020060208,1575220330959459] }
private def row25 : Row := { blocks := [7,25,97,42,82,76,388,1552], col := 0x19b912a8873014568036570427676412a27596354703543210, exts := [627376448090640,1119957605815648,1119953579283808,1117630270628368,1594882256024080,1594882205704705,1593718537847905,1753211843470384,1593718487528470,1594874202960400,1594874152641025,1593710484784225,1753203790406704,1593710434464790,1116599478477328,1592820671722000,1592820621402625,1591656953545825,1751150259168304,1591656903226390,1592812618658320,1592812568338945,1591648900482145,1751142206104624,1591648850162710] }
private def row26 : Row := { blocks := [7,25,97,42,82,76,388,1664], col := 0xa892150137a459a63758902460876412182676375403543210, exts := [644968634135056,1155141977904480,1172730137417056,1313338828272144,1313338776969744,1330930962797920,1682835133182480,1682835132199425,1682835049284195,1770864514445840,1770864463143440,1682835031528035,1310246451819024,1310246400516624,1327838586344800,1680773548880400,1680773547897345,1680773464982115,1769833722294800,1769833670992400,1680773447225955] }
private def row27 : Row := { blocks := [7,25,97,42,82,76,52,385,642], col := 0x37914a8aa689050187980520762442371216654536543210, exts := [] }
private def row28 : Row := { blocks := [7,25,97,42,82,76,52,385,644], col := 0x2a51b798713600a954398078064243267285564136543210, exts := [] }
private def row29 : Row := { blocks := [7,25,97,42,82,76,52,385,1537], col := 0x87a589606391a095412a3084026732174176255436543210, exts := [] }
private def row30 : Row := { blocks := [7,25,97,42,82,76,52,385,1538], col := 0x8a9054a81637959710370820462773241265654136543210, exts := [] }
private def row31 : Row := { blocks := [7,25,97,42,82,76,52,385,1540], col := 0x48986a020731979051537082694732412576654136543210, exts := [] }
private def row32 : Row := { blocks := [7,25,97,42,82,76,52,385,1664], col := 0x79548a136978951b02378462093812421765654036543210, exts := [] }
private def row33 : Row := { blocks := [7,25,97,42,82,76,52,388,656], col := 0xa58904b70967341a853528296424376152637a8016543210, exts := [] }
private def row34 : Row := { blocks := [7,25,97,42,82,76,52,388,1540], col := 0x98a3464a1890751089053722076837612547653216543210, exts := [] }
private def row35 : Row := { blocks := [7,25,97,42,82,76,52,388,1552], col := 0x18a909b5376804597a037604282437615253746216543210, exts := [] }
private def row36 : Row := { blocks := [7,25,97,42,82,76,52,388,1664], col := 0x854a931768991807a3275024682437615265734016543210, exts := [] }
private def row37 : Row := { blocks := [7,25,97,42,82,76,148,292,385], col := 0xa1290887a617390945350762894043676521543612543210, exts := [] }
private def row38 : Row := { blocks := [7,25,97,42,82,76,148,292,560], col := 0xa19384b0a79170367585a028644367652154396012543210, exts := [] }
private def row39 : Row := { blocks := [7,25,97,42,82,76,148,292,641], col := 0xa918046b519a370874350762789043676521546312543210, exts := [] }
private def row40 : Row := { blocks := [7,25,97,42,82,76,148,292,672], col := 0x1985b7b490a136a789305602484367652135467012543210, exts := [] }
private def row41 : Row := { blocks := [7,25,97,42,82,76,148,292,896], col := 0x198b53b6a187094580736a72644367652154376012543210, exts := [] }
private def row42 : Row := { blocks := [7,25,97,42,82,76,148,292,1537], col := 0x12a780879891b350466503792a0434676521465312543210, exts := [] }
private def row43 : Row := { blocks := [7,25,97,42,82,76,148,292,1540], col := 0xa938a148587109096a605782604745172675463312543210, exts := [] }
private def row44 : Row := { blocks := [7,25,97,42,82,76,148,292,1552], col := 0x193a8b576a71036940857042984367652158374012543210, exts := [] }
private def row45 : Row := { blocks := [7,25,97,42,82,76,148,292,1664], col := 0x193a8b4a7106697558390042784367652185463012543210, exts := [] }
private def row46 : Row := { blocks := [7,25,97,42,82,76,148,385,642], col := 0x2983a7a68109359410705860724814367652436152543210, exts := [] }
private def row47 : Row := { blocks := [7,25,97,42,82,76,148,385,672], col := 0xa211b9850387994550386627044763176521384062543210, exts := [] }
private def row48 : Row := { blocks := [7,25,97,42,82,76,148,385,704], col := 0x28aa81571969460a03b57602743194876521457032543210, exts := [] }
private def row49 : Row := { blocks := [7,25,97,42,82,76,148,385,770], col := 0x20aa9b647813951870305869470817364651436252543210, exts := [] }
private def row50 : Row := { blocks := [7,25,97,42,82,76,148,385,772], col := 0xa92853941783001798680752064743676521543162543210, exts := [] }
private def row51 : Row := { blocks := [7,25,97,42,82,76,148,385,800], col := 0x3a2894a99817015807659208476173476521543062543210, exts := [] }
private def row52 : Row := { blocks := [7,25,97,42,82,76,148,385,832], col := 0x129b8354a78908170a635627408317476521543062543210, exts := [] }
private def row53 : Row := { blocks := [7,25,97,42,82,76,148,385,1537], col := 0x2a198087906a357164650388420631479765214352543210, exts := [] }
private def row54 : Row := { blocks := [7,25,97,42,82,76,148,385,1538], col := 0x9871aa493809b05186537092064717364651465232543210, exts := [] }
private def row55 : Row := { blocks := [7,25,97,42,82,76,148,385,1540], col := 0x259894a18307a7016839756274036476521456132543210, exts := [] }
private def row56 : Row := { blocks := [7,25,97,42,82,76,148,385,1568], col := 0x92819583a713045763708024761486976521356042543210, exts := [] }
private def row57 : Row := { blocks := [7,25,97,42,82,76,148,385,1600], col := 0x42389857163a915097306024766a81476521536042543210, exts := [] }
private def row58 : Row := { blocks := [7,25,97,42,82,76,148,385,1664], col := 0xb2a518319069784569380026744376176521584032543210, exts := [] }
private def row59 : Row := { blocks := [7,25,97,42,82,76,148,385,1792], col := 0xb2a359981370a81487659627401347676521543062543210, exts := [] }
private def row60 : Row := { blocks := [7,25,97,42,82,76,148,416,769], col := 0x2a9970a48b61310863087482073176476521546352543210, exts := [] }
private def row61 : Row := { blocks := [7,25,97,42,82,76,148,416,772], col := 0x2a99a8576801341830657072641367652154376402543210, exts := [] }
private def row62 : Row := { blocks := [7,25,97,42,82,76,148,416,1537], col := 0x12a793849061759885036027466418776521465302543210, exts := [] }
private def row63 : Row := { blocks := [7,25,97,42,82,76,148,416,1540], col := 0x26938487b901315aa0356072463647652184975102543210, exts := [] }
private def row64 : Row := { blocks := [7,25,97,42,82,76,148,416,1568], col := 0xb2859583a381016970502476371687652194637042543210, exts := [] }
private def row65 : Row := { blocks := [7,25,97,42,82,76,148,416,1664], col := 0x42981a839061985736002674317467652165437052543210, exts := [] }
private def row66 : Row := { blocks := [7,25,97,42,82,76,148,416,1792], col := 0x29a8a7178936510365849260384177652154376042543210, exts := [] }
private def row67 : Row := { blocks := [7,25,97,42,82,76,148,769,1282], col := 0xa295346001879751a8870969048713764651465232543210, exts := [] }
private def row68 : Row := { blocks := [7,25,97,42,82,76,148,769,1284], col := 0xa92049851879387160630752048736476521546132543210, exts := [] }
private def row69 : Row := { blocks := [7,25,97,42,82,76,148,769,1312], col := 0x827b3948a391091505867620474167876521546032543210, exts := [] }
private def row70 : Row := { blocks := [7,25,97,42,82,76,148,769,1344], col := 0x327a89051634819a05976928646148776521546032543210, exts := [] }
private def row71 : Row := { blocks := [7,25,97,42,82,76,148,769,1408], col := 0x219987b8013a148535670072646384776521546032543210, exts := [] }
private def row72 : Row := { blocks := [7,25,97,42,82,76,148,772,1296], col := 0x82494598318601a057a36027466347652159673012543210, exts := [] }
private def row73 : Row := { blocks := [7,25,97,42,82,76,148,772,1312], col := 0x20898943a168717535968672404367652154376012543210, exts := [] }
private def row74 : Row := { blocks := [7,25,97,42,82,76,148,772,1408], col := 0xa2783891a371964568057029644387652154376012543210, exts := [] }
private def row75 : Row := { blocks := [7,25,97,42,82,76,148,800,1408], col := 0x29aa87196836153805907264438177652154376042543210, exts := [] }
private def row76 : Row := { blocks := [7,25,97,42,82,76,385,642,772], col := 0xa89923108a17475065076982468076412157634325543210, exts := [] }
private def row77 : Row := { blocks := [7,25,97,42,82,76,385,642,776], col := 0x2a31a9401876405675673087928764312652384015543210, exts := [] }
private def row78 : Row := { blocks := [7,25,97,42,82,76,385,642,784], col := 0x9581aa261380064787365402978764312256347015543210, exts := [] }
private def row79 : Row := { blocks := [7,25,97,42,82,76,385,642,1156], col := 0x829a179170385480a3058670246776412652463315543210, exts := [] }
private def row80 : Row := { blocks := [7,25,97,42,82,76,385,642,1160], col := 0xa79912418037504863650870878764312256643215543210, exts := [] }
private def row81 : Row := { blocks := [7,25,97,42,82,76,385,642,1168], col := 0x19ba982730160a5746738462078764312526384015543210, exts := [] }
private def row82 : Row := { blocks := [7,25,97,42,82,76,385,642,1282], col := 0x9a819763107a45780035a962046887643125643215543210, exts := [] }
private def row83 : Row := { blocks := [7,25,97,42,82,76,385,642,1284], col := 0xa291898810a3047963750a86047276412526463315543210, exts := [] }
private def row84 : Row := { blocks := [7,25,97,42,82,76,385,642,1288], col := 0x1397aa298016045685683072478764312652437015543210, exts := [] }
private def row85 : Row := { blocks := [7,25,97,42,82,76,385,642,1296], col := 0x1957829a3018684a03765042678764312529463015543210, exts := [] }
private def row86 : Row := { blocks := [7,25,97,42,82,76,385,642,1792], col := 0xa51b29138649867789305042788764312652364015543210, exts := [] }
private def row87 : Row := { blocks := [7,25,97,42,82,76,385,644,784], col := 0xa528991681300486737652047876412157a2436035543210, exts := [] }
private def row88 : Row := { blocks := [7,25,97,42,82,76,385,644,1168], col := 0xa15279981036486073765042a87641259812634035543210, exts := [] }
private def row89 : Row := { blocks := [7,25,97,42,82,76,385,644,1284], col := 0x928a147017398509a5397067062861212586364435543210, exts := [] }
private def row90 : Row := { blocks := [7,25,97,42,82,76,385,644,1296], col := 0xa15299281630480673765072847641259871634035543210, exts := [] }
private def row91 : Row := { blocks := [7,25,97,42,82,76,385,644,1537], col := 0x2b891a891036056746350784076276412578213435543210, exts := [] }
private def row92 : Row := { blocks := [7,25,97,42,82,76,385,644,1538], col := 0x98a19400a1365708a3857962460876412167634235543210, exts := [] }
private def row93 : Row := { blocks := [7,25,97,42,82,76,385,644,1544], col := 0x45a9881987100a67435a0782697641217926634035543210, exts := [] }
private def row94 : Row := { blocks := [7,25,97,42,82,76,385,644,1552], col := 0xa9891211783068409376504a277641252768436035543210, exts := [] }
private def row95 : Row := { blocks := [7,25,97,42,82,76,385,644,1792], col := 0x98a4201a3757986385790247607641215628634035543210, exts := [] }
private def row96 : Row := { blocks := [7,25,97,42,82,76,388,656,800], col := 0xa81902b69381048537648267764121762535746503543210, exts := [] }
private def row97 : Row := { blocks := [7,25,97,42,82,76,388,656,1184], col := 0xa19928b80317650356707246764122175843675403543210, exts := [] }
private def row98 : Row := { blocks := [7,25,97,42,82,76,388,656,1296], col := 0x912a98761380580743604629764122586143756053543210, exts := [] }
private def row99 : Row := { blocks := [7,25,97,42,82,76,388,656,1312], col := 0xb988121a37060595967602747641215a2737658403543210, exts := [] }
private def row100 : Row := { blocks := [7,25,97,42,82,76,388,656,1792], col := 0x9ab253079107648837568204764121256754386103543210, exts := [] }
private def rowsTree : BTree Row := (.node (.node (.node (.node (.node (.node (.node (.leaf row0) (.leaf row64)) (.node (.leaf row32) (.leaf row96))) (.node (.node (.leaf row16) (.leaf row80)) (.leaf row48))) (.node (.node (.node (.leaf row8) (.leaf row72)) (.leaf row40)) (.node (.node (.leaf row24) (.leaf row88)) (.leaf row56)))) (.node (.node (.node (.node (.leaf row4) (.leaf row68)) (.node (.leaf row36) (.leaf row100))) (.node (.node (.leaf row20) (.leaf row84)) (.leaf row52))) (.node (.node (.node (.leaf row12) (.leaf row76)) (.leaf row44)) (.node (.node (.leaf row28) (.leaf row92)) (.leaf row60))))) (.node (.node (.node (.node (.node (.leaf row2) (.leaf row66)) (.node (.leaf row34) (.leaf row98))) (.node (.node (.leaf row18) (.leaf row82)) (.leaf row50))) (.node (.node (.node (.leaf row10) (.leaf row74)) (.leaf row42)) (.node (.node (.leaf row26) (.leaf row90)) (.leaf row58)))) (.node (.node (.node (.node (.leaf row6) (.leaf row70)) (.leaf row38)) (.node (.node (.leaf row22) (.leaf row86)) (.leaf row54))) (.node (.node (.node (.leaf row14) (.leaf row78)) (.leaf row46)) (.node (.node (.leaf row30) (.leaf row94)) (.leaf row62)))))) (.node (.node (.node (.node (.node (.node (.leaf row1) (.leaf row65)) (.node (.leaf row33) (.leaf row97))) (.node (.node (.leaf row17) (.leaf row81)) (.leaf row49))) (.node (.node (.node (.leaf row9) (.leaf row73)) (.leaf row41)) (.node (.node (.leaf row25) (.leaf row89)) (.leaf row57)))) (.node (.node (.node (.node (.leaf row5) (.leaf row69)) (.leaf row37)) (.node (.node (.leaf row21) (.leaf row85)) (.leaf row53))) (.node (.node (.node (.leaf row13) (.leaf row77)) (.leaf row45)) (.node (.node (.leaf row29) (.leaf row93)) (.leaf row61))))) (.node (.node (.node (.node (.node (.leaf row3) (.leaf row67)) (.node (.leaf row35) (.leaf row99))) (.node (.node (.leaf row19) (.leaf row83)) (.leaf row51))) (.node (.node (.node (.leaf row11) (.leaf row75)) (.leaf row43)) (.node (.node (.leaf row27) (.leaf row91)) (.leaf row59)))) (.node (.node (.node (.node (.leaf row7) (.leaf row71)) (.leaf row39)) (.node (.node (.leaf row23) (.leaf row87)) (.leaf row55))) (.node (.node (.node (.leaf row15) (.leaf row79)) (.leaf row47)) (.node (.node (.leaf row31) (.leaf row95)) (.leaf row63)))))))
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_0_8 : checkRange rowsTree 0 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_8_8 : checkRange rowsTree 8 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_16_8 : checkRange rowsTree 16 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_24_8 : checkRange rowsTree 24 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_32_8 : checkRange rowsTree 32 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_40_8 : checkRange rowsTree 40 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_48_8 : checkRange rowsTree 48 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_56_8 : checkRange rowsTree 56 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_64_8 : checkRange rowsTree 64 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_72_8 : checkRange rowsTree 72 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_80_8 : checkRange rowsTree 80 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_88_8 : checkRange rowsTree 88 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem checked_96_5 : checkRange rowsTree 96 5 = true := by decide +kernel
private theorem checked0len101 : checkRange rowsTree 0 101 = true := by
  have h0 : checkRange rowsTree 0 101 = true :=
    checkRange_add rfl rfl checked_0_8 (checkRange_add rfl rfl checked_8_8 (checkRange_add rfl rfl checked_16_8 (checkRange_add rfl rfl checked_24_8 (checkRange_add rfl rfl checked_32_8 (checkRange_add rfl rfl checked_40_8 (checkRange_add rfl rfl checked_48_8 (checkRange_add rfl rfl checked_56_8 (checkRange_add rfl rfl checked_64_8 (checkRange_add rfl rfl checked_72_8 (checkRange_add rfl rfl checked_80_8 (checkRange_add rfl rfl checked_88_8 (checked_96_5))))))))))))
  exact h0
private theorem all_rows_checked (idx : Nat) (hidx : idx < rowsCount) :
    checkIdx rowsTree idx = true :=
  checkRange_mem checked0len101 (Nat.zero_le _) hidx
private def fano1Masks : List Nat := [7, 25, 97, 42, 82, 76]
private theorem init_row_fano1 : (rowsTree.get? 0).map Row.blocks = some fano1Masks := by decide
private theorem color_of_canonical_fano1 (L : Finset (Finset (Fin 12)))
    (hsize : ∀ a ∈ L, 2 ≤ a.card)
    (hlin : ∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1)
    (hle3 : ∀ b ∈ L, b.card ≤ 3)
    (hdom : ∀ b ∈ L, 3 ≤ b.card → ∀ x ∈ b, x.val < 11)
    (hsub : stateOf12 fano1Masks ⊆ L.filter (fun b => 3 ≤ b.card))
    (hm9 : (L.filter fun b => 3 ≤ b.card).card ≤ 9) :
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B := by
  let J := L.filter (fun b => 3 ≤ b.card)
  let J0 := stateOf12 fano1Masks
  have hJ_large : ∀ b ∈ J, 3 ≤ b.card := fun b hb => (Finset.mem_filter.mp hb).2
  have hJ_lin : ∀ a ∈ J, ∀ b ∈ J, a ≠ b → (a ∩ b).card ≤ 1 :=
    fun a ha b hb hne => hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have hJ_dom : ∀ b ∈ J, ∀ x ∈ b, x.val < 11 :=
    fun b hb => hdom b (Finset.mem_filter.mp hb).1 (Finset.mem_filter.mp hb).2
  have hJ_max : ∀ b ∈ J \ J0, b.card ≤ 3 :=
    fun b hb => hle3 b (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb).1).1
  obtain ⟨idx, hidx, row, hget, g, _, hstate⟩ :=
    reaches_descending_from_seed (by decide : 0 < rowsCount) init_row_fano1 all_rows_checked
      J J0 hsub rfl hm9 hJ_large hJ_max hJ_dom hJ_lin
  obtain ⟨c, hc⟩ := row_colored all_rows_checked hidx hget
  refine ⟨fun A => c (A.val.map g.toEmbedding), ?_⟩
  intro A B hne hmeet
  have hA_elig : eligible12 (stateOf12 row.blocks) (A.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hA3 : 3 ≤ A.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨A.val, Finset.mem_filter.mpr ⟨A.property, hA3⟩, rfl⟩)
    · have hA2 : A.val.card = 2 := by have := hsize A.val A.property; omega
      refine Or.inr ⟨by simpa using hA2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL : V ∈ L := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hAV : A.val ≠ V := fun h => by rw [h] at hA2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin A.val A.property V hVL hAV
  have hB_elig : eligible12 (stateOf12 row.blocks) (B.val.map g.toEmbedding) := by
    rw [hstate]
    by_cases hB3 : 3 ≤ B.val.card
    · exact Or.inl (Finset.mem_image.mpr ⟨B.val, Finset.mem_filter.mpr ⟨B.property, hB3⟩, rfl⟩)
    · have hB2 : B.val.card = 2 := by have := hsize B.val B.property; omega
      refine Or.inr ⟨by simpa using hB2, ?_⟩
      intro U hU
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hU
      have hVL : V ∈ L := (Finset.mem_filter.mp hV).1
      have hV3 : 3 ≤ V.card := (Finset.mem_filter.mp hV).2
      have hBV : B.val ≠ V := fun h => by rw [h] at hB2; omega
      rw [← Finset.map_inter, Finset.card_map]
      exact hlin B.val B.property V hVL hBV
  have hne_map : A.val.map g.toEmbedding ≠ B.val.map g.toEmbedding := fun h =>
    hne (Subtype.ext (Finset.map_injective g.toEmbedding h))
  have hmeet_map : (A.val.map g.toEmbedding ∩ B.val.map g.toEmbedding).Nonempty := by
    rw [← Finset.map_inter]; exact hmeet.map
  exact hc _ _ hA_elig hB_elig hne_map hmeet_map
end E19Fano1Cert
open Finset
open scoped Classical
open private Triples Colorable Setup
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1
namespace E19H2H4H1Part2
private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1
private abbrev ProperCol {k : ℕ} (T : Space) (c : ↑T → Fin k) : Prop :=
  ∀ A B : ↑T, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B
private abbrev IsClique (K : Space) : Prop :=
  ∀ a ∈ K, ∀ b ∈ K, (a ∩ b).Nonempty
private abbrev deg (K : Space) (v : Point) : ℕ := (K.filter fun t => v ∈ t).card
private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 : 2 ≤ (a ∩ b).card := by
    calc 2 = ({u, v} : Block).card := (card_pair huv).symm
      _ ≤ (a ∩ b).card := card_le_card hsub
  have := hlin a ha b hb hne
  omega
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
set_option maxHeartbeats 1200000 in
private lemma paired_coloring_of_no_violator (K : Space) (k : ℕ) (hK : K.card ≤ 2 * k)
    (hntv : ∀ H : Space, H ⊆ K → H.card + (disjGraph H).oddComponents.ncard ≤ 2 * k) :
    ∃ c3 : ↑K → Fin k,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
      (∀ γ : Fin k, (K.attach.filter fun A => c3 A = γ).card ≤ 2) := by
  let d := 2 * k - K.card
  let W := ↑K ⊕ Fin d
  let Gaux : SimpleGraph W :=
    { Adj := gauxAdj K d
      symm := ⟨fun u v h => by
        rcases u with A | i <;> rcases v with B | j <;> dsimp only [gauxAdj] at h ⊢
        all_goals first
          | (rw [disjGraph_adj] at h ⊢; exact ⟨h.1.symm, h.2.symm⟩)
          | exact h.symm⟩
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
      have hadj_all : ∀ w : ((⊤ : Gaux.Subgraph).deleteVerts U).verts, w ≠ w0 → GU.Adj w w0 := by
        intro w hne
        refine SimpleGraph.Subgraph.Adj.coe (SimpleGraph.Subgraph.deleteVerts_adj.mpr
          ⟨by simp, w.2.2, by simp, w0.2.2, ?_⟩)
        change gauxAdj K d w.1 (Sum.inr j0)
        cases hw : w.1 with
        | inl A => simp only [gauxAdj]
        | inr i =>
          simp only [gauxAdj]
          intro heq; apply hne; apply Subtype.ext; rw [hw, heq]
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
          refine ⟨k, by omega⟩
        have hnot_odd : ¬ Odd GU.oddComponents.ncard := fun ho =>
          Nat.not_odd_iff_even.mpr heven_verts ((SimpleGraph.odd_ncard_oddComponents (G := GU)).mp ho)
        rcases Nat.not_odd_iff_even.mp hnot_odd with ⟨m, hm⟩
        omega
      · exact hle1.trans (Nat.pos_of_ne_zero hU0)
    · push Not at hex_apex
      let S : Finset ↑K := Finset.univ.filter fun x => Sum.inl x ∈ U
      let H : Space := K \ S.image Subtype.val
      have hH_sub : H ⊆ K := Finset.sdiff_subset
      have hU_card : U.ncard = S.card + d := by
        have hU_eq : U = ((S.image Sum.inl ∪ Finset.univ.image Sum.inr : Finset W) : Set W) := by
          ext w
          simp only [Finset.mem_coe, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and]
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
            rcases x with ⟨w, hw⟩; rcases w with A | j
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
                  dsimp only [Gaux, gauxAdj]; rw [disjGraph_adj]
                  refine ⟨fun h => hne (Subtype.ext ?_), ?_⟩
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact congrArg Subtype.val h
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy] at hdisj; exact hdisj
                · intro hadj
                  have hsub_adj : ((⊤ : Gaux.Subgraph).deleteVerts U).Adj (Sum.inl A1) (Sum.inl A2) := hadj
                  have hgadj : Gaux.Adj (Sum.inl A1) (Sum.inl A2) :=
                    (SimpleGraph.Subgraph.deleteVerts_adj.mp hsub_adj).2.2.2.2
                  dsimp only [Gaux, gauxAdj] at hgadj; rw [disjGraph_adj] at hgadj
                  refine ⟨fun h => hgadj.1 (Subtype.ext ?_), ?_⟩
                  · have hval := congrArg Subtype.val h
                    rwa [heFun_inl A1 hx, heFun_inl A2 hy] at hval
                  · rw [heFun_inl A1 hx, heFun_inl A2 hy]; exact hgadj.2
              · exact False.elim (hV_notU ⟨Sum.inr j2, hy⟩ (hex_apex j2))
            · exact False.elim (hV_notU ⟨Sum.inr j1, hx⟩ (hex_apex j1)) }
      have hodd_eq : GU.oddComponents.ncard = (disjGraph H).oddComponents.ncard := by
        let f : GU.ConnectedComponent ≃ (disjGraph H).ConnectedComponent := iso.connectedComponentEquiv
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
      have hntvH := hntv H hH_sub
      rw [hodd_eq, hU_card]
      omega
  obtain ⟨M, hM⟩ := SimpleGraph.tutte.mpr hno_tutte
  have hM_ex : ∀ v : W, ∃! w : W, M.Adj v w := fun v => hM.1 (hM.2 v)
  let partner (v : W) : W := Classical.choose (hM_ex v).exists
  have hpart_adj : ∀ v : W, M.Adj v (partner v) := fun v => Classical.choose_spec (hM_ex v).exists
  have hpart_inv : ∀ v : W, partner (partner v) = v := fun v =>
    (hM_ex (partner v)).unique (hpart_adj (partner v)) (hpart_adj v).symm
  have hpart_ne : ∀ v : W, partner v ≠ v := fun v h => by
    have h' := hpart_adj v; rw [h] at h'; exact Gaux.loopless.irrefl v (M.adj_sub h')
  let eq2k : W ≃ Fin (2 * k) := Fintype.equivFinOfCardEq (by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]; omega)
  let reps : Finset W := Finset.univ.filter fun v => eq2k v < eq2k (partner v)
  let nonreps : Finset W := Finset.univ.filter fun v => eq2k (partner v) < eq2k v
  have hreps_disj : Disjoint reps nonreps := by
    rw [Finset.disjoint_left]; intro v h1 h2
    have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
  have hreps_union : reps ∪ nonreps = Finset.univ := by
    ext v; simp only [reps, nonreps, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro _; trivial
    · intro _
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hbij : reps.card = nonreps.card := by
    refine Finset.card_bij (fun v _ => partner v) ?_ ?_ ?_
    · intro v hv
      have hlt := (Finset.mem_filter.mp hv).2
      rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩; rw [hpart_inv]; exact hlt
    · intro v1 _ v2 _ h; have := congrArg partner h; rwa [hpart_inv, hpart_inv] at this
    · intro w hw
      have hlt := (Finset.mem_filter.mp hw).2
      refine ⟨partner w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hpart_inv]⟩, hpart_inv w⟩
  have hreps_k : reps.card = k := by
    have hsum := Finset.card_union_of_disjoint hreps_disj
    rw [hreps_union, Finset.card_univ, Fintype.card_sum, Fintype.card_coe, Fintype.card_fin] at hsum
    omega
  let eReps : reps ≃ Fin k := Finset.equivFinOfCardEq hreps_k
  let rep (v : W) : W := if eq2k v < eq2k (partner v) then v else partner v
  have hrep_mem : ∀ v : W, rep v ∈ reps := fun v => by
    dsimp [rep]; split_ifs with h
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [hpart_inv]
      have hne : eq2k v ≠ eq2k (partner v) := fun h => hpart_ne v (eq2k.injective h).symm
      omega
  have hrep_eq : ∀ u v : W, rep u = rep v → u = v ∨ partner u = v := fun u v heq => by
    dsimp [rep] at heq
    split_ifs at heq with hu hv
    · exact Or.inl heq
    · right; rw [heq, hpart_inv v]
    · right; exact heq
    · left; have := congrArg partner heq; rwa [hpart_inv, hpart_inv] at this
  let c3 : ↑K → Fin k := fun A => eReps ⟨rep (Sum.inl A), hrep_mem (Sum.inl A)⟩
  refine ⟨c3, ?_, ?_⟩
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
  · intro γ
    let r : W := (eReps.symm γ).1
    have hsub : (K.attach.filter fun A => c3 A = γ).image (fun A : ↑K => (Sum.inl A : W)) ⊆ {r, partner r} := by
      intro w hw
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hw
      have hc : c3 A = γ := (Finset.mem_filter.mp hA).2
      have hrep_r : rep (Sum.inl A) = r := by
        have := congrArg (fun x => x.1) (congrArg eReps.symm hc)
        simpa [c3, r] using this
      have hrep_rr : rep r = r := by
        dsimp [rep]
        have hr_mem : r ∈ reps := (eReps.symm γ).2
        rw [if_pos (Finset.mem_filter.mp hr_mem).2]
      rcases hrep_eq r (Sum.inl A) (hrep_rr.trans hrep_r.symm) with h | h
      · rw [← h]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h.symm)
    rw [← Finset.card_image_of_injective (K.attach.filter fun A => c3 A = γ)
      (Sum.inl_injective : Function.Injective (Sum.inl : ↑K → W))]
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
private lemma star_card_le_three_of_avoid {K : Space} (hlin : Linear K)
    (h3 : ∀ t ∈ K, t.card = 3) (hcl : IsClique K) {x : Point} {t₀ : Block}
    (ht₀ : t₀ ∈ K) (hx : x ∉ t₀) :
    deg K x ≤ 3 := by
  let S := K.filter fun t => x ∈ t
  have hinj : ∀ t ∈ S, ∃ y ∈ t₀, y ∈ t := fun t ht => by
    obtain ⟨y, hy⟩ := hcl t₀ ht₀ t (mem_filter.mp ht).1
    exact ⟨y, (mem_inter.mp hy).1, (mem_inter.mp hy).2⟩
  choose f hf1 hf2 using hinj
  have hfinj : Function.Injective (fun t : ↑S => f t.1 t.2) := by
    intro a b hab
    dsimp only at hab
    apply Subtype.ext
    have hxa : x ∈ a.1 := (mem_filter.mp a.2).2
    have hxb : x ∈ b.1 := (mem_filter.mp b.2).2
    have hfa : f a.1 a.2 ∈ a.1 := hf2 a.1 a.2
    have hfb : f a.1 a.2 ∈ b.1 := hab ▸ hf2 b.1 b.2
    have hne : x ≠ f a.1 a.2 := fun h => hx (h ▸ hf1 a.1 a.2)
    exact pair_eq_block hlin hne (mem_filter.mp a.2).1 (mem_filter.mp b.2).1 hxa hfa hxb hfb
  have hle : S.attach.card ≤ t₀.card := by
    calc S.attach.card = (S.attach.image fun t => f t.1 t.2).card :=
          (card_image_of_injective _ hfinj).symm
      _ ≤ t₀.card := card_le_card (fun y hy => by
          obtain ⟨t, _, rfl⟩ := mem_image.mp hy; exact hf1 t.1 t.2)
  rw [card_attach, h3 t₀ ht₀] at hle
  exact hle
private lemma star_supp_card {K : Space} (hlin : Linear K) (h3 : ∀ t ∈ K, t.card = 3)
    {x : Point} (hall : ∀ t ∈ K, x ∈ t) :
    (K.biUnion id).card = if K = ∅ then 0 else 1 + 2 * K.card := by
  split_ifs with hE
  · subst hE; simp
  · have hne : K.Nonempty := nonempty_iff_ne_empty.mpr hE
    have hx_in : x ∈ K.biUnion id := by
      obtain ⟨t, ht⟩ := hne
      exact mem_biUnion.mpr ⟨t, ht, hall t ht⟩
    have herase : (K.biUnion id).erase x = K.biUnion fun t => t.erase x := by
      ext y; simp only [mem_erase, mem_biUnion, id_eq]
      exact ⟨fun ⟨hne, t, ht, hy⟩ => ⟨t, ht, hne, hy⟩, fun ⟨t, ht, hne, hy⟩ => ⟨hne, t, ht, hy⟩⟩
    have hdisj : (K : Set Block).PairwiseDisjoint fun t => t.erase x := by
      intro a ha b hb hab
      change Disjoint (a.erase x) (b.erase x)
      rw [Finset.disjoint_left]
      intro y hya hyb
      have hne : x ≠ y := (mem_erase.mp hya).1.symm
      exact hab (pair_eq_block hlin hne ha hb (hall a ha) (mem_erase.mp hya).2
        (hall b hb) (mem_erase.mp hyb).2)
    have hcard_er : ((K.biUnion id).erase x).card = 2 * K.card := by
      rw [herase, card_biUnion hdisj]
      have hsum : ∑ t ∈ K, (t.erase x).card = ∑ _t ∈ K, 2 :=
        sum_congr rfl fun t ht => by rw [card_erase_of_mem (hall t ht), h3 t ht]
      rw [hsum, sum_const, smul_eq_mul]; omega
    have := card_erase_add_one hx_in
    omega
private lemma deg_le_five_of_linear {K : Space} (hlin : Linear K) (h3 : ∀ t ∈ K, t.card = 3)
    (x : Point) : deg K x ≤ 5 := by
  let S := K.filter fun t => x ∈ t
  have hsub : S ⊆ K := filter_subset _ _
  have hS := star_supp_card (fun a ha b hb => hlin a (hsub ha) b (hsub hb))
    (fun t ht => h3 t (hsub ht)) (fun t ht => (mem_filter.mp ht).2)
  have hle12 : (S.biUnion id).card ≤ 12 := by
    calc (S.biUnion id).card ≤ (univ : Block).card := card_le_card (subset_univ _)
      _ = 12 := by simp
  by_cases hE : S = ∅
  · change S.card ≤ 5; simp [hE]
  · rw [if_neg hE] at hS; change S.card ≤ 5; omega
private lemma clique_deg_le_three_of_six {F : Space} (hlin : Linear F)
    (h3 : ∀ t ∈ F, t.card = 3) (hcl : IsClique F) (hcard : F.card = 6) (x : Point) :
    deg F x ≤ 3 := by
  by_contra hgt
  push Not at hgt
  have hall : ∀ t ∈ F, x ∈ t := by
    intro t ht
    by_contra hx
    have := star_card_le_three_of_avoid hlin h3 hcl ht hx
    omega
  have hdeg6 : deg F x = 6 := by
    change (F.filter fun t => x ∈ t).card = 6
    rw [filter_true_of_mem hall, hcard]
  have := deg_le_five_of_linear hlin h3 x
  omega
private lemma sum_deg_sub_one_of_clique {K : Space} (hcl : IsClique K) {t₀ : Block} (ht₀ : t₀ ∈ K) :
    K.card - 1 ≤ ∑ u ∈ t₀, (deg K u - 1) := by
  have hsub : K.erase t₀ ⊆ t₀.biUnion fun u => (K.filter fun t => u ∈ t).erase t₀ := by
    intro t ht
    obtain ⟨hne, htK⟩ := mem_erase.mp ht
    obtain ⟨u, hu⟩ := hcl t₀ ht₀ t htK
    exact mem_biUnion.mpr ⟨u, (mem_inter.mp hu).1, mem_erase.mpr ⟨hne, mem_filter.mpr ⟨htK, (mem_inter.mp hu).2⟩⟩⟩
  calc K.card - 1 = (K.erase t₀).card := (card_erase_of_mem ht₀).symm
    _ ≤ (t₀.biUnion fun u => (K.filter fun t => u ∈ t).erase t₀).card := card_le_card hsub
    _ ≤ ∑ u ∈ t₀, ((K.filter fun t => u ∈ t).erase t₀).card := card_biUnion_le
    _ = ∑ u ∈ t₀, (deg K u - 1) := sum_congr rfl fun u hu =>
        card_erase_of_mem (mem_filter.mpr ⟨ht₀, hu⟩)
private lemma mem_triple_eq {t : Block} {a b c : Point} (ht : t.card = 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : a ∈ t) (hb : b ∈ t) (hc : c ∈ t) :
    t = {a, b, c} := by
  symm; apply eq_of_subset_of_card_le
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  · rw [ht, card_insert_of_notMem (by intro h; simp only [mem_insert, mem_singleton] at h; rcases h with h | h; exact hab h; exact hac h),
        card_pair hbc]
private lemma five_clique_structure {K : Space} (hlin : Linear K)
    (h3 : ∀ t ∈ K, t.card = 3) (hcl : IsClique K) (hcard : K.card = 5) :
    (∃ x : Point, ∀ t ∈ K, x ∈ t) ∨
    (∃ a b c d e f g : Point,
      ([a, b, c, d, e, f, g] : List Point).Nodup ∧
      K = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}}) := by
  by_cases hstar : ∃ x : Point, 4 ≤ deg K x
  · left
    obtain ⟨x, hx⟩ := hstar
    refine ⟨x, fun t ht => ?_⟩
    by_contra hxt
    have := star_card_le_three_of_avoid hlin h3 hcl ht hxt
    omega
  · right
    push Not at hstar
    have hdeg_le3 : ∀ x : Point, deg K x ≤ 3 := fun x => Nat.lt_succ_iff.mp (hstar x)
    obtain ⟨t₀, ht₀⟩ := card_pos.mp (by omega : 0 < K.card)
    have hsum := sum_deg_sub_one_of_clique hcl ht₀
    rw [hcard] at hsum
    obtain ⟨x, hxt₀, hx3⟩ : ∃ x ∈ t₀, deg K x = 3 := by
      by_contra hall; push Not at hall
      have hle : ∑ u ∈ t₀, (deg K u - 1) ≤ ∑ _u ∈ t₀, 1 := sum_le_sum fun u hu => by
        have := hdeg_le3 u; have := hall u hu; omega
      rw [sum_const, smul_eq_mul, h3 t₀ ht₀] at hle; omega
    let Sx := K.filter fun t => x ∈ t
    have hSx_card : Sx.card = 3 := hx3
    have ht₀Sx : t₀ ∈ Sx := mem_filter.mpr ⟨ht₀, hxt₀⟩
    have hSx_er : (Sx.erase t₀).card = 2 := by rw [card_erase_of_mem ht₀Sx, hSx_card]
    obtain ⟨t₁, t₂, ht12, hSx_eq⟩ := card_eq_two.mp hSx_er
    have ht₁Sx : t₁ ∈ Sx := mem_of_mem_erase (hSx_eq ▸ mem_insert_self t₁ {t₂})
    have ht₂Sx : t₂ ∈ Sx := mem_of_mem_erase (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t₂))
    have ht01 : t₀ ≠ t₁ := (mem_erase.mp (hSx_eq ▸ mem_insert_self t₁ {t₂})).1.symm
    have ht02 : t₀ ≠ t₂ := (mem_erase.mp (hSx_eq ▸ mem_insert_of_mem (mem_singleton_self t₂))).1.symm
    have ht₁K : t₁ ∈ K := (mem_filter.mp ht₁Sx).1
    have ht₂K : t₂ ∈ K := (mem_filter.mp ht₂Sx).1
    have hx₁ : x ∈ t₁ := (mem_filter.mp ht₁Sx).2
    have hx₂ : x ∈ t₂ := (mem_filter.mp ht₂Sx).2
    have hRem_card : (K \ Sx).card = 2 := by
      rw [card_sdiff_of_subset (filter_subset _ _), hcard, hSx_card]
    obtain ⟨t₃, t₄, ht34, hRem_eq⟩ := card_eq_two.mp hRem_card
    have ht₃R : t₃ ∈ K \ Sx := hRem_eq ▸ mem_insert_self t₃ {t₄}
    have ht₄R : t₄ ∈ K \ Sx := hRem_eq ▸ mem_insert_of_mem (mem_singleton_self t₄)
    have ht₃K : t₃ ∈ K := (mem_sdiff.mp ht₃R).1
    have ht₄K : t₄ ∈ K := (mem_sdiff.mp ht₄R).1
    have hx₃ : x ∉ t₃ := fun h => (mem_sdiff.mp ht₃R).2 (mem_filter.mpr ⟨ht₃K, h⟩)
    have hx₄ : x ∉ t₄ := fun h => (mem_sdiff.mp ht₄R).2 (mem_filter.mpr ⟨ht₄K, h⟩)
    obtain ⟨b0, hb0_0, hb0_3⟩ : ∃ u, u ∈ t₀ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₀ ht₀ t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨d0, hd0_1, hd0_3⟩ : ∃ u, u ∈ t₁ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₁ ht₁K t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨f0, hf0_2, hf0_3⟩ : ∃ u, u ∈ t₂ ∧ u ∈ t₃ := by
      obtain ⟨u, hu⟩ := hcl t₂ ht₂K t₃ ht₃K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    have hxb0 : x ≠ b0 := fun h => hx₃ (h ▸ hb0_3)
    have hxd0 : x ≠ d0 := fun h => hx₃ (h ▸ hd0_3)
    have hxf0 : x ≠ f0 := fun h => hx₃ (h ▸ hf0_3)
    have hbd0 : b0 ≠ d0 := fun h => ht01 (pair_eq_block hlin hxb0 ht₀ ht₁K hxt₀ hb0_0 hx₁ (h ▸ hd0_1))
    have hbf0 : b0 ≠ f0 := fun h => ht02 (pair_eq_block hlin hxb0 ht₀ ht₂K hxt₀ hb0_0 hx₂ (h ▸ hf0_2))
    have hdf0 : d0 ≠ f0 := fun h => ht12 (pair_eq_block hlin hxd0 ht₁K ht₂K hx₁ hd0_1 hx₂ (h ▸ hf0_2))
    have ht₃_eq : t₃ = {b0, d0, f0} := mem_triple_eq (h3 t₃ ht₃K) hbd0 hbf0 hdf0 hb0_3 hd0_3 hf0_3
    obtain ⟨b1, hb1_0, hb1_4⟩ : ∃ u, u ∈ t₀ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₀ ht₀ t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨d1, hd1_1, hd1_4⟩ : ∃ u, u ∈ t₁ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₁ ht₁K t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    obtain ⟨f1, hf1_2, hf1_4⟩ : ∃ u, u ∈ t₂ ∧ u ∈ t₄ := by
      obtain ⟨u, hu⟩ := hcl t₂ ht₂K t₄ ht₄K; exact ⟨u, (mem_inter.mp hu).1, (mem_inter.mp hu).2⟩
    have hxb1 : x ≠ b1 := fun h => hx₄ (h ▸ hb1_4)
    have hxd1 : x ≠ d1 := fun h => hx₄ (h ▸ hd1_4)
    have hxf1 : x ≠ f1 := fun h => hx₄ (h ▸ hf1_4)
    have hbd1 : b1 ≠ d1 := fun h => ht01 (pair_eq_block hlin hxb1 ht₀ ht₁K hxt₀ hb1_0 hx₁ (h ▸ hd1_1))
    have hbf1 : b1 ≠ f1 := fun h => ht02 (pair_eq_block hlin hxb1 ht₀ ht₂K hxt₀ hb1_0 hx₂ (h ▸ hf1_2))
    have hdf1 : d1 ≠ f1 := fun h => ht12 (pair_eq_block hlin hxd1 ht₁K ht₂K hx₁ hd1_1 hx₂ (h ▸ hf1_2))
    have ht₄_eq : t₄ = {b1, d1, f1} := mem_triple_eq (h3 t₄ ht₄K) hbd1 hbf1 hdf1 hb1_4 hd1_4 hf1_4
    have hne_petal : ∀ {u v : Point} {A B : Block}, A ∈ Sx → B ∈ Sx → A ≠ B →
        u ∈ A → v ∈ B → x ≠ u → u ≠ v := by
      intro u v A B hA hB hAB hu hv hxu huv
      exact hAB (pair_eq_block hlin hxu (mem_filter.mp hA).1 (mem_filter.mp hB).1
        (mem_filter.mp hA).2 hu (mem_filter.mp hB).2 (huv ▸ hv))
    obtain ⟨w, hw⟩ := hcl t₃ ht₃K t₄ ht₄K
    have hw3 : w ∈ ({b0, d0, f0} : Block) := ht₃_eq ▸ (mem_inter.mp hw).1
    have hw4 : w ∈ ({b1, d1, f1} : Block) := ht₄_eq ▸ (mem_inter.mp hw).2
    have finish : ∀ (A B C : Block) (pb pd1 pd2 pf1 pf2 : Point),
        A ∈ Sx → B ∈ Sx → C ∈ Sx → A ≠ B → A ≠ C → B ≠ C →
        K = {A, B, C, t₃, t₄} →
        pb ∈ A → pd1 ∈ B → pd2 ∈ B → pf1 ∈ C → pf2 ∈ C →
        x ≠ pb → x ≠ pd1 → x ≠ pd2 → x ≠ pf1 → x ≠ pf2 →
        t₃ = {pb, pd1, pf1} → t₄ = {pb, pd2, pf2} →
        ∃ a b c d e f g : Point,
          ([a, b, c, d, e, f, g] : List Point).Nodup ∧
          K = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}} := by
      intro A B C pb pd1 pd2 pf1 pf2 hA hB hC hAB hAC hBC hKeq hpb hpd1 hpd2 hpf1 hpf2
        hxpb hxpd1 hxpd2 hxpf1 hxpf2 ht3e ht4e
      have hAK : A ∈ K := (mem_filter.mp hA).1
      have hBK : B ∈ K := (mem_filter.mp hB).1
      have hCK : C ∈ K := (mem_filter.mp hC).1
      have hxA : x ∈ A := (mem_filter.mp hA).2
      have hxB : x ∈ B := (mem_filter.mp hB).2
      have hxC : x ∈ C := (mem_filter.mp hC).2
      have hd12 : pd1 ≠ pd2 := fun h => ht34 (pair_eq_block hlin
        (hne_petal hA hB hAB hpb hpd1 hxpb) ht₃K ht₄K
        (ht3e ▸ by simp) (ht3e ▸ by simp) (ht4e ▸ by simp) (ht4e ▸ by simp [h]))
      have hf12 : pf1 ≠ pf2 := fun h => ht34 (pair_eq_block hlin
        (hne_petal hA hC hAC hpb hpf1 hxpb) ht₃K ht₄K
        (ht3e ▸ by simp) (ht3e ▸ by simp) (ht4e ▸ by simp) (ht4e ▸ by simp [h]))
      have hAer : ((A.erase x).erase pb).card = 1 := by
        rw [card_erase_of_mem (mem_erase.mpr ⟨hxpb.symm, hpb⟩), card_erase_of_mem hxA, h3 A hAK]
      obtain ⟨pc, hpc_eq⟩ := card_eq_one.mp hAer
      have hpc_mem : pc ∈ (A.erase x).erase pb := hpc_eq ▸ mem_singleton_self pc
      have hpcA : pc ∈ A := (mem_erase.mp (mem_erase.mp hpc_mem).2).2
      have hxpc : x ≠ pc := (mem_erase.mp (mem_erase.mp hpc_mem).2).1.symm
      have hpbpc : pb ≠ pc := (mem_erase.mp hpc_mem).1.symm
      have hA_eq : A = {x, pb, pc} := mem_triple_eq (h3 A hAK) hxpb hxpc hpbpc hxA hpb hpcA
      have hB_eq : B = {x, pd1, pd2} := mem_triple_eq (h3 B hBK) hxpd1 hxpd2 hd12 hxB hpd1 hpd2
      have hC_eq : C = {x, pf1, pf2} := mem_triple_eq (h3 C hCK) hxpf1 hxpf2 hf12 hxC hpf1 hpf2
      refine ⟨x, pb, pc, pd1, pd2, pf1, pf2, ?_, ?_⟩
      · have h1 := hne_petal hA hB hAB hpb hpd1 hxpb
        have h2 := hne_petal hA hB hAB hpb hpd2 hxpb
        have h3' := hne_petal hA hC hAC hpb hpf1 hxpb
        have h4 := hne_petal hA hC hAC hpb hpf2 hxpb
        have h5 := hne_petal hA hB hAB hpcA hpd1 hxpc
        have h6 := hne_petal hA hB hAB hpcA hpd2 hxpc
        have h7 := hne_petal hA hC hAC hpcA hpf1 hxpc
        have h8 := hne_petal hA hC hAC hpcA hpf2 hxpc
        have h9 := hne_petal hB hC hBC hpd1 hpf1 hxpd1
        have h10 := hne_petal hB hC hBC hpd1 hpf2 hxpd1
        have h11 := hne_petal hB hC hBC hpd2 hpf1 hxpd2
        have h12 := hne_petal hB hC hBC hpd2 hpf2 hxpd2
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hxpb, hxpc, hxpd1, hxpd2, hxpf1, hxpf2⟩,
               ⟨hpbpc, h1, h2, h3', h4⟩,
               ⟨h5, h6, h7, h8⟩,
               ⟨hd12, h9, h10⟩,
               ⟨h11, h12⟩,
               hf12⟩
      · rw [hKeq, hA_eq, hB_eq, hC_eq, ht3e, ht4e]
    have hK_all : K = {t₀, t₁, t₂, t₃, t₄} := by
      have hSx_all : Sx = {t₀, t₁, t₂} := by rw [← insert_erase ht₀Sx, hSx_eq]
      have hu : Sx ∪ K \ Sx = K := union_sdiff_of_subset (filter_subset _ _)
      rw [hRem_eq, hSx_all] at hu
      rw [← hu]; ext t; simp only [mem_union, mem_insert, mem_singleton, or_assoc]
    simp only [mem_insert, mem_singleton] at hw3 hw4
    rcases hw3 with h3w | h3w | h3w <;> rcases hw4 with h4w | h4w | h4w
    · have hbb : b0 = b1 := h3w.symm.trans h4w
      exact finish t₀ t₁ t₂ b0 d0 d1 f0 f1 ht₀Sx ht₁Sx ht₂Sx ht01 ht02 ht12 hK_all
        hb0_0 hd0_1 hd1_1 hf0_2 hf1_2 hxb0 hxd0 hxd1 hxf0 hxf1 ht₃_eq (hbb ▸ ht₄_eq)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₀Sx ht₁Sx ht01 hb0_0 hd1_1 hxb0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₀Sx ht₂Sx ht02 hb0_0 hf1_2 hxb0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₁Sx ht₀Sx ht01.symm hd0_1 hb1_0 hxd0)
    · have hdd : d0 = d1 := h3w.symm.trans h4w
      have hK2 : K = {t₁, t₀, t₂, t₃, t₄} := by
        rw [hK_all]; ext t; simp only [mem_insert, mem_singleton, or_left_comm]
      have ht3' : t₃ = {d0, b0, f0} := by
        rw [ht₃_eq]; ext u; simp only [mem_insert, mem_singleton, or_left_comm]
      have ht4' : t₄ = {d0, b1, f1} := by
        rw [ht₄_eq, ← hdd]; ext u; simp only [mem_insert, mem_singleton, or_left_comm]
      exact finish t₁ t₀ t₂ d0 b0 b1 f0 f1 ht₁Sx ht₀Sx ht₂Sx ht01.symm ht12 ht02 hK2
        hd0_1 hb0_0 hb1_0 hf0_2 hf1_2 hxd0 hxb0 hxb1 hxf0 hxf1 ht3' ht4'
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₁Sx ht₂Sx ht12 hd0_1 hf1_2 hxd0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₂Sx ht₀Sx ht02.symm hf0_2 hb1_0 hxf0)
    · exact absurd (h3w.symm.trans h4w) (hne_petal ht₂Sx ht₁Sx ht12.symm hf0_2 hd1_1 hxf0)
    · have hff : f0 = f1 := h3w.symm.trans h4w
      have hK2 : K = {t₂, t₀, t₁, t₃, t₄} := by
        rw [hK_all]; ext t; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h) <;> simp [h]⟩
      have ht3' : t₃ = {f0, b0, d0} := by
        rw [ht₃_eq]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
      have ht4' : t₄ = {f0, b1, d1} := by
        rw [ht₄_eq, ← hff]; ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
      exact finish t₂ t₀ t₁ f0 b0 b1 d0 d1 ht₂Sx ht₀Sx ht₁Sx ht02.symm ht12.symm ht01 hK2
        hf0_2 hb0_0 hb1_0 hd0_1 hd1_1 hxf0 hxb0 hxb1 hxd0 hxd1 ht3' ht4'
private lemma six_clique_is_fano1 {F : Space} (hlin : Linear F)
    (h3 : ∀ t ∈ F, t.card = 3) (hcl : IsClique F) (hcard : F.card = 6) :
    ∃ a b c d e f g : Point,
      ([a, b, c, d, e, f, g] : List Point).Nodup ∧
      F = {{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}, {c, d, g}} := by
  obtain ⟨t₅, ht₅⟩ := card_pos.mp (by omega : 0 < F.card)
  let K := F.erase t₅
  have hKcard : K.card = 5 := by rw [card_erase_of_mem ht₅, hcard]
  have hKsub : K ⊆ F := erase_subset t₅ F
  have hKlin : Linear K := fun a ha b hb => hlin a (hKsub ha) b (hKsub hb)
  have hK3 : ∀ t ∈ K, t.card = 3 := fun t ht => h3 t (hKsub ht)
  have hKcl : IsClique K := fun a ha b hb => hcl a (hKsub ha) b (hKsub hb)
  rcases five_clique_structure hKlin hK3 hKcl hKcard with ⟨x, hx⟩ | ⟨a, b, c, d, e, f, g, hnd, hKeq⟩
  · have hdeg5 : 5 ≤ deg F x := by
      calc 5 = K.card := hKcard.symm
        _ ≤ (F.filter fun t => x ∈ t).card := card_le_card fun t ht => mem_filter.mpr ⟨hKsub ht, hx t ht⟩
    have := clique_deg_le_three_of_six hlin h3 hcl hcard x
    omega
  · have hnd' := hnd
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_true] at hnd'
    rcases hnd' with ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
      ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩
    have ht0 : ({a, b, c} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht1 : ({a, d, e} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht2 : ({a, f, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht3 : ({b, d, f} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht4 : ({b, e, g} : Block) ∈ F := hKsub (hKeq ▸ by simp)
    have ht₅_notK : t₅ ∉ K := notMem_erase t₅ F
    have hne50 : t₅ ≠ {a, b, c} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne51 : t₅ ≠ {a, d, e} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne52 : t₅ ≠ {a, f, g} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne53 : t₅ ≠ {b, d, f} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have hne54 : t₅ ≠ {b, e, g} := fun h => ht₅_notK (hKeq ▸ h ▸ by simp)
    have ha_not5 : a ∉ t₅ := by
      intro ha5
      have h4 : 4 ≤ deg F a := by
        have hsub : ({t₅, {a, b, c}, {a, d, e}, {a, f, g}} : Space) ⊆ F.filter fun t => a ∈ t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ht₅, ha5⟩
          · exact mem_filter.mpr ⟨ht0, by simp⟩
          · exact mem_filter.mpr ⟨ht1, by simp⟩
          · exact mem_filter.mpr ⟨ht2, by simp⟩
        have h01 : ({a, b, c} : Block) ≠ {a, d, e} := fun h => by
          have : b ∈ ({a, d, e} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'.symm
          · exact hbd h'
          · exact hbe h'
        have h02 : ({a, b, c} : Block) ≠ {a, f, g} := fun h => by
          have : b ∈ ({a, f, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'.symm
          · exact hbf h'
          · exact hbg h'
        have h12 : ({a, d, e} : Block) ≠ {a, f, g} := fun h => by
          have : d ∈ ({a, f, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact had h'.symm
          · exact hdf h'
          · exact hdg h'
        have hc4 : ({t₅, {a, b, c}, {a, d, e}, {a, f, g}} : Space).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne50, hne51, hne52]),
              card_insert_of_notMem (by simp [h01, h02]), card_pair h12]
        exact hc4 ▸ card_le_card hsub
      have := clique_deg_le_three_of_six hlin h3 hcl hcard a; omega
    have hb_not5 : b ∉ t₅ := by
      intro hb5
      have h4 : 4 ≤ deg F b := by
        have hsub : ({t₅, {a, b, c}, {b, d, f}, {b, e, g}} : Space) ⊆ F.filter fun t => b ∈ t := by
          intro t ht; simp only [mem_insert, mem_singleton] at ht
          rcases ht with rfl | rfl | rfl | rfl
          · exact mem_filter.mpr ⟨ht₅, hb5⟩
          · exact mem_filter.mpr ⟨ht0, by simp⟩
          · exact mem_filter.mpr ⟨ht3, by simp⟩
          · exact mem_filter.mpr ⟨ht4, by simp⟩
        have h03 : ({a, b, c} : Block) ≠ {b, d, f} := fun h => by
          have : a ∈ ({b, d, f} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'
          · exact had h'
          · exact haf h'
        have h04 : ({a, b, c} : Block) ≠ {b, e, g} := fun h => by
          have : a ∈ ({b, e, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hab h'
          · exact hae h'
          · exact hag h'
        have h34 : ({b, d, f} : Block) ≠ {b, e, g} := fun h => by
          have : d ∈ ({b, e, g} : Block) := h ▸ by simp
          simp only [mem_insert, mem_singleton] at this; rcases this with h' | h' | h'
          · exact hbd h'.symm
          · exact hde h'
          · exact hdg h'
        have hc4 : ({t₅, {a, b, c}, {b, d, f}, {b, e, g}} : Space).card = 4 := by
          rw [card_insert_of_notMem (by simp [hne50, hne53, hne54]),
              card_insert_of_notMem (by simp [h03, h04]), card_pair h34]
        exact hc4 ▸ card_le_card hsub
      have := clique_deg_le_three_of_six hlin h3 hcl hcard b; omega
    have hc5 : c ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, b, c} ht0
      have hu5 := (mem_inter.mp hu).1
      have hu0 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu0
      rcases hu0 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact absurd hu5 hb_not5
      · exact hu5
    have hde5 : d ∈ t₅ ∨ e ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, d, e} ht1
      have hu5 := (mem_inter.mp hu).1
      have hu1 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu1
      rcases hu1 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact Or.inl hu5
      · exact Or.inr hu5
    have hfg5 : f ∈ t₅ ∨ g ∈ t₅ := by
      obtain ⟨u, hu⟩ := hcl t₅ ht₅ {a, f, g} ht2
      have hu5 := (mem_inter.mp hu).1
      have hu2 := (mem_inter.mp hu).2
      simp only [mem_insert, mem_singleton] at hu2
      rcases hu2 with rfl | rfl | rfl
      · exact absurd hu5 ha_not5
      · exact Or.inl hu5
      · exact Or.inr hu5
    have hF_ins : F = insert t₅ K := (insert_erase ht₅).symm
    rcases hde5 with hd5 | he5 <;> rcases hfg5 with hf5 | hg5
    · exact absurd (pair_eq_block hlin hdf ht₅ ht3 hd5 hf5 (by simp) (by simp)) hne53
    · have ht5_eq : t₅ = {c, d, g} := mem_triple_eq (h3 t₅ ht₅) hcd hcg hdg hc5 hd5 hg5
      refine ⟨a, b, c, d, e, f, g, hnd, ?_⟩
      rw [hF_ins, ht5_eq, hKeq]; ext t; simp only [mem_insert, mem_singleton]
      exact ⟨by rintro (h|h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h|h) <;> simp [h]⟩
    · have ht5_eq : t₅ = {c, e, f} := mem_triple_eq (h3 t₅ ht₅) hce hcf hef hc5 he5 hf5
      refine ⟨a, b, c, e, d, g, f, ?_, ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          not_false_eq_true, List.nodup_nil, and_true]
        exact ⟨⟨hab, hac, hae, had, hag, haf⟩,
               ⟨hbc, hbe, hbd, hbg, hbf⟩,
               ⟨hce, hcd, hcg, hcf⟩,
               ⟨Ne.symm hde, heg, hef⟩,
               ⟨hdg, hdf⟩,
               Ne.symm hfg⟩
      · rw [hF_ins, ht5_eq, hKeq]
        have he1 : ({a, d, e} : Block) = {a, e, d} := by
          ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
        have he2 : ({a, f, g} : Block) = {a, g, f} := by
          ext u; simp only [mem_insert, mem_singleton]; exact ⟨by rintro (h|h|h) <;> simp [h], by rintro (h|h|h) <;> simp [h]⟩
        rw [he1, he2]; ext t; simp only [mem_insert, mem_singleton]
        exact ⟨by rintro (h|h|h|h|h|h) <;> simp [h], by rintro (h|h|h|h|h|h) <;> simp [h]⟩
    · exact absurd (pair_eq_block hlin heg ht₅ ht4 he5 hg5 (by simp) (by simp)) hne54
private lemma proper_col_of_card_le {k : ℕ} {T : Space} (hk : T.card ≤ k) :
    ∃ c : ↑T → Fin k, ProperCol T c := by
  let e : ↑T ≃ Fin T.card := Fintype.equivFinOfCardEq (by simp)
  refine ⟨fun A => ⟨(e A).val, by have := (e A).isLt; omega⟩, fun A B hne _ heq => ?_⟩
  have hval : (e A).val = (e B).val := by simpa using congrArg Fin.val heq
  exact hne (e.injective (Fin.ext hval))
private lemma col_succ_of_indep {k : ℕ} {T I : Space}
    (hind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint a b)
    (hc : ∃ c : ↑(T \ I) → Fin k, ProperCol (T \ I) c) :
    ∃ c : ↑T → Fin (k + 1), ProperCol T c := by
  obtain ⟨c, hc⟩ := hc
  refine ⟨fun A => if h : A.1 ∈ I then ⟨k, by omega⟩ else
      ⟨(c ⟨A.1, mem_sdiff.mpr ⟨A.2, h⟩⟩).val, by have := (c ⟨A.1, mem_sdiff.mpr ⟨A.2, h⟩⟩).isLt; omega⟩, ?_⟩
  intro A B hne hmeet heq
  by_cases hA : A.1 ∈ I <;> by_cases hB : B.1 ∈ I
  · have hAB : A.1 ≠ B.1 := fun h => hne (Subtype.ext h)
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp (hind A.1 hA B.1 hB hAB)) hmeet
  · simp only [dif_pos hA, dif_neg hB] at heq
    have := (c ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩).isLt
    have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · simp only [dif_neg hA, dif_pos hB] at heq
    have := (c ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩).isLt
    have hval := congrArg Fin.val heq; dsimp only at hval; omega
  · simp only [dif_neg hA, dif_neg hB] at heq
    have hval := congrArg Fin.val heq; dsimp only at hval
    exact hc ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
      (fun h => hne (Subtype.ext (by simpa using congrArg Subtype.val h))) hmeet (Fin.ext hval)
private lemma four_col_of_card_le_six {T : Space} (hne : ∀ t ∈ T, t.Nonempty)
    (h6 : T.card ≤ 6) (hno5 : ∀ K ⊆ T, K.card = 5 → ¬ IsClique K) :
    ∃ c : ↑T → Fin 4, ProperCol T c := by
  by_cases h4 : T.card ≤ 4
  · exact proper_col_of_card_le h4
  · by_cases h5 : T.card = 5
    · have hnc : ¬ IsClique T := hno5 T Subset.rfl h5
      unfold IsClique at hnc; push Not at hnc
      obtain ⟨a, ha, b, hb, hdisj⟩ := hnc
      have hab : a ≠ b := fun h => by subst h; rw [inter_self] at hdisj; exact (not_nonempty_iff_eq_empty.mpr hdisj) (hne a ha)
      have hI : ({a, b} : Space) ⊆ T := by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      have hcard3 : (T \ {a, b}).card ≤ 3 := by rw [card_sdiff_of_subset hI, card_pair hab, h5]
      exact col_succ_of_indep (I := {a, b}) (fun u hu v hv huv => by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact absurd rfl huv
        · exact disjoint_iff_inter_eq_empty.mpr hdisj
        · rw [inter_comm] at hdisj; exact disjoint_iff_inter_eq_empty.mpr hdisj
        · exact absurd rfl huv) (proper_col_of_card_le hcard3)
    · have hT6 : T.card = 6 := by omega
      obtain ⟨t0, ht0⟩ := card_pos.mp (by omega : 0 < T.card)
      have hnc5 : ¬ IsClique (T.erase t0) := hno5 (T.erase t0) (erase_subset _ _) (by rw [card_erase_of_mem ht0, hT6])
      unfold IsClique at hnc5; push Not at hnc5
      obtain ⟨a, ha', b, hb', hdisj_ab⟩ := hnc5
      have ha : a ∈ T := mem_of_mem_erase ha'
      have hb : b ∈ T := mem_of_mem_erase hb'
      have hab : a ≠ b := fun h => by subst h; rw [inter_self] at hdisj_ab; exact (not_nonempty_iff_eq_empty.mpr hdisj_ab) (hne a ha)
      have hIab : ({a, b} : Space) ⊆ T := by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
      let R := T \ {a, b}
      have hR4 : R.card = 4 := by rw [card_sdiff_of_subset hIab, card_pair hab, hT6]
      by_cases hRcl : IsClique R
      ·
        have ha_miss : ∃ x ∈ R, a ∩ x = ∅ := by
          by_contra hall; push Not at hall
          have hsub : insert a R ⊆ T := insert_subset ha sdiff_subset
          have hcard5 : (insert a R).card = 5 := by
            rw [card_insert_of_notMem (by simp [R]), hR4]
          refine hno5 (insert a R) hsub hcard5 (fun u hu v hv => ?_)
          simp only [mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · rw [inter_self]; exact hne _ ha
          · exact hall v hv
          · rw [inter_comm]; exact hall u hu
          · exact hRcl u hu v hv
        have hb_miss : ∃ y ∈ R, b ∩ y = ∅ := by
          by_contra hall; push Not at hall
          have hsub : insert b R ⊆ T := insert_subset hb sdiff_subset
          have hcard5 : (insert b R).card = 5 := by
            rw [card_insert_of_notMem (by simp [R]), hR4]
          refine hno5 (insert b R) hsub hcard5 (fun u hu v hv => ?_)
          simp only [mem_insert] at hu hv
          rcases hu with rfl | hu <;> rcases hv with rfl | hv
          · rw [inter_self]; exact hne _ hb
          · exact hall v hv
          · rw [inter_comm]; exact hall u hu
          · exact hRcl u hu v hv
        obtain ⟨x, hxR, hax⟩ := ha_miss
        obtain ⟨y, hyR, hby⟩ := hb_miss
        have hxT : x ∈ T := (mem_sdiff.mp hxR).1
        have hyT : y ∈ T := (mem_sdiff.mp hyR).1
        have hax_ne : a ≠ x := fun h => by subst h; rw [inter_self] at hax; exact (not_nonempty_iff_eq_empty.mpr hax) (hne a ha)
        have hby_ne : b ≠ y := fun h => by subst h; rw [inter_self] at hby; exact (not_nonempty_iff_eq_empty.mpr hby) (hne b hb)
        by_cases hxy : x = y
        ·
          subst hxy
          have hI3 : ({a, b, x} : Space) ⊆ T := by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
          have hbx_ne : b ≠ x := hby_ne
          have hcard3 : (T \ {a, b, x}).card ≤ 3 := by
            rw [card_sdiff_of_subset hI3, card_insert_of_notMem (by simp [hab, hax_ne]), card_pair hbx_ne, hT6]
          exact col_succ_of_indep (I := {a, b, x}) (fun u hu v hv huv => by
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
            · exact absurd rfl huv
            · exact disjoint_iff_inter_eq_empty.mpr hdisj_ab
            · exact disjoint_iff_inter_eq_empty.mpr hax
            · rw [inter_comm] at hdisj_ab; exact disjoint_iff_inter_eq_empty.mpr hdisj_ab
            · exact absurd rfl huv
            · exact disjoint_iff_inter_eq_empty.mpr hby
            · rw [inter_comm] at hax; exact disjoint_iff_inter_eq_empty.mpr hax
            · rw [inter_comm] at hby; exact disjoint_iff_inter_eq_empty.mpr hby
            · exact absurd rfl huv) (proper_col_of_card_le hcard3)
        ·
          have hI1 : ({a, x} : Space) ⊆ T := by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
          have hb_n1 : b ∉ ({a, x} : Space) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨hab.symm, fun h => (mem_sdiff.mp hxR).2 (by simp [h])⟩
          have hy_n1 : y ∉ ({a, x} : Space) := by
            simp only [mem_insert, mem_singleton, not_or]
            exact ⟨fun h => (mem_sdiff.mp hyR).2 (by simp [h]), fun h => hxy h.symm⟩
          have hI2 : ({b, y} : Space) ⊆ T \ {a, x} := by
            intro u hu; simp only [mem_insert, mem_singleton] at hu
            rcases hu with rfl | rfl
            · exact mem_sdiff.mpr ⟨hb, hb_n1⟩
            · exact mem_sdiff.mpr ⟨hyT, hy_n1⟩
          have hcard2 : ((T \ {a, x}) \ {b, y}).card ≤ 2 := by
            rw [card_sdiff_of_subset hI2, card_sdiff_of_subset hI1, card_pair hax_ne, card_pair hby_ne, hT6]
          refine col_succ_of_indep (I := {a, x}) (fun u hu v hv huv => by
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact disjoint_iff_inter_eq_empty.mpr hax
            · rw [inter_comm] at hax; exact disjoint_iff_inter_eq_empty.mpr hax
            · exact absurd rfl huv) ?_
          exact col_succ_of_indep (I := {b, y}) (fun u hu v hv huv => by
            simp only [mem_insert, mem_singleton] at hu hv
            rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
            · exact absurd rfl huv
            · exact disjoint_iff_inter_eq_empty.mpr hby
            · rw [inter_comm] at hby; exact disjoint_iff_inter_eq_empty.mpr hby
            · exact absurd rfl huv) (proper_col_of_card_le hcard2)
      ·
        unfold IsClique at hRcl; push Not at hRcl
        obtain ⟨x, hxR, y, hyR, hxy_disj⟩ := hRcl
        have hxy : x ≠ y := fun h => by subst h; rw [inter_self] at hxy_disj; exact (not_nonempty_iff_eq_empty.mpr hxy_disj) (hne x (mem_sdiff.mp hxR).1)
        have hI2 : ({x, y} : Space) ⊆ R := by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption
        have hcard2 : (R \ {x, y}).card ≤ 2 := by rw [card_sdiff_of_subset hI2, card_pair hxy, hR4]
        refine col_succ_of_indep (I := {a, b}) (fun u hu v hv huv => by
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact disjoint_iff_inter_eq_empty.mpr hdisj_ab
          · rw [inter_comm] at hdisj_ab; exact disjoint_iff_inter_eq_empty.mpr hdisj_ab
          · exact absurd rfl huv) ?_
        exact col_succ_of_indep (I := {x, y}) (fun u hu v hv huv => by
          simp only [mem_insert, mem_singleton] at hu hv
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
          · exact absurd rfl huv
          · exact disjoint_iff_inter_eq_empty.mpr hxy_disj
          · rw [inter_comm] at hxy_disj; exact disjoint_iff_inter_eq_empty.mpr hxy_disj
          · exact absurd rfl huv) (proper_col_of_card_le hcard2)
private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← card_union_of_disjoint (by
    rw [disjoint_left]; intro x h1 h2; exact (mem_filter.mp h2).2 (mem_filter.mp h1).2)]
  congr 1; ext x; simp only [mem_union, mem_filter]
  exact ⟨fun h => h.elim And.left And.left, fun hx => (em (p x)).imp (And.intro hx) (And.intro hx)⟩
set_option maxHeartbeats 400000 in
private lemma ramsey_three_three {S : Space} (hne : ∀ t ∈ S, t.Nonempty)
    (hcard : 6 ≤ S.card)
    (hno3ind : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)) :
    ∃ K ⊆ S, K.card = 3 ∧ IsClique K := by
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < S.card)
  let R := S.erase v
  let A := R.filter fun u => (v ∩ u).Nonempty
  let B := R.filter fun u => ¬ (v ∩ u).Nonempty
  have hAB : A.card + B.card = R.card := by convert card_filter_add_not R (fun u => (v ∩ u).Nonempty)
  have hR5 : 5 ≤ R.card := by rw [card_erase_of_mem hv]; omega
  by_cases hA3 : 3 ≤ A.card
  ·
    obtain ⟨A3, hA3sub, hA3card⟩ := exists_subset_card_eq hA3
    obtain ⟨x, hxA3⟩ := card_pos.mp (by omega : 0 < A3.card)
    have h2 : (A3.erase x).card = 2 := by rw [card_erase_of_mem hxA3, hA3card]
    obtain ⟨y, z, hyz, heq⟩ := card_eq_two.mp h2
    have hyA3 : y ∈ A3 := mem_of_mem_erase (heq ▸ mem_insert_self y {z})
    have hzA3 : z ∈ A3 := mem_of_mem_erase (heq ▸ mem_insert_of_mem (mem_singleton_self z))
    have hxy : x ≠ y := (mem_erase.mp (heq ▸ mem_insert_self y {z})).1.symm
    have hxz : x ≠ z := (mem_erase.mp (heq ▸ mem_insert_of_mem (mem_singleton_self z))).1.symm
    have hxA := hA3sub hxA3; have hyA := hA3sub hyA3; have hzA := hA3sub hzA3
    have hxS : x ∈ S := mem_of_mem_erase (mem_filter.mp hxA).1
    have hyS : y ∈ S := mem_of_mem_erase (mem_filter.mp hyA).1
    have hzS : z ∈ S := mem_of_mem_erase (mem_filter.mp hzA).1
    have hnot := hno3ind x hxS y hyS z hzS hxy hxz hyz
    have hpair : (x ∩ y).Nonempty ∨ (x ∩ z).Nonempty ∨ (y ∩ z).Nonempty := by
      by_contra hnone; push Not at hnone
      exact hnot ⟨disjoint_iff_inter_eq_empty.mpr hnone.1,
        disjoint_iff_inter_eq_empty.mpr hnone.2.1, disjoint_iff_inter_eq_empty.mpr hnone.2.2⟩
    have mk3 : ∀ {p q : Block}, p ∈ A → q ∈ A → p ≠ q → (p ∩ q).Nonempty →
        ∃ K ⊆ S, K.card = 3 ∧ IsClique K := by
      intro p q hp hq hpq hm
      have hpS : p ∈ S := mem_of_mem_erase (mem_filter.mp hp).1
      have hqS : q ∈ S := mem_of_mem_erase (mem_filter.mp hq).1
      have hvp : v ≠ p := (mem_erase.mp (mem_filter.mp hp).1).1.symm
      have hvq : v ≠ q := (mem_erase.mp (mem_filter.mp hq).1).1.symm
      refine ⟨{v, p, q}, ?_, ?_, ?_⟩
      · intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
      · rw [card_insert_of_notMem (by simp [hvp, hvq]), card_pair hpq]
      · intro a ha b hb; simp only [mem_insert, mem_singleton] at ha hb
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
        · rw [inter_self]; exact hne _ hv
        · exact (mem_filter.mp hp).2
        · exact (mem_filter.mp hq).2
        · rw [inter_comm]; exact (mem_filter.mp hp).2
        · rw [inter_self]; exact hne _ hpS
        · exact hm
        · rw [inter_comm]; exact (mem_filter.mp hq).2
        · rw [inter_comm]; exact hm
        · rw [inter_self]; exact hne _ hqS
    rcases hpair with h | h | h
    · exact mk3 hxA hyA hxy h
    · exact mk3 hxA hzA hxz h
    · exact mk3 hyA hzA hyz h
  ·
    have hB3 : 3 ≤ B.card := by omega
    obtain ⟨B3, hB3sub, hB3card⟩ := exists_subset_card_eq hB3
    refine ⟨B3, fun u hu => mem_of_mem_erase (mem_filter.mp (hB3sub hu)).1, hB3card, fun a ha b hb => ?_⟩
    by_cases hab : a = b
    · subst hab; rw [inter_self]; exact hne a (mem_of_mem_erase (mem_filter.mp (hB3sub ha)).1)
    · have haB := hB3sub ha; have hbB := hB3sub hb
      have hva : v ≠ a := (mem_erase.mp (mem_filter.mp haB).1).1.symm
      have hvb : v ≠ b := (mem_erase.mp (mem_filter.mp hbB).1).1.symm
      have haS : a ∈ S := mem_of_mem_erase (mem_filter.mp haB).1
      have hbS : b ∈ S := mem_of_mem_erase (mem_filter.mp hbB).1
      have hda : Disjoint v a := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp haB).2)
      have hdb : Disjoint v b := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (mem_filter.mp hbB).2)
      by_contra hnot
      exact hno3ind v hv a haS b hbS hva hvb hab ⟨hda, hdb, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩
private lemma exists_pair_clique_of_card_ge_three {S : Space} (hne : ∀ t ∈ S, t.Nonempty)
    (hcard : 3 ≤ S.card)
    (hno3ind : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a ≠ b → a ≠ c → b ≠ c →
      ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c)) :
    ∃ K ⊆ S, K.card = 2 ∧ IsClique K := by
  obtain ⟨S3, hS3sub, hS3card⟩ := exists_subset_card_eq hcard
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 < S3.card)
  have h2 : (S3.erase x).card = 2 := by rw [card_erase_of_mem hx, hS3card]
  obtain ⟨y, z, hyz, heq⟩ := card_eq_two.mp h2
  have hy : y ∈ S3 := mem_of_mem_erase (heq ▸ mem_insert_self y {z})
  have hz : z ∈ S3 := mem_of_mem_erase (heq ▸ mem_insert_of_mem (mem_singleton_self z))
  have hxy : x ≠ y := (mem_erase.mp (heq ▸ mem_insert_self y {z})).1.symm
  have hxz : x ≠ z := (mem_erase.mp (heq ▸ mem_insert_of_mem (mem_singleton_self z))).1.symm
  have hxS := hS3sub hx; have hyS := hS3sub hy; have hzS := hS3sub hz
  have hnot := hno3ind x hxS y hyS z hzS hxy hxz hyz
  have hpair : (x ∩ y).Nonempty ∨ (x ∩ z).Nonempty ∨ (y ∩ z).Nonempty := by
    by_contra hnone; push Not at hnone
    exact hnot ⟨disjoint_iff_inter_eq_empty.mpr hnone.1,
      disjoint_iff_inter_eq_empty.mpr hnone.2.1, disjoint_iff_inter_eq_empty.mpr hnone.2.2⟩
  have mk2 : ∀ {p q : Block}, p ∈ S → q ∈ S → p ≠ q → (p ∩ q).Nonempty →
      ∃ K ⊆ S, K.card = 2 ∧ IsClique K := by
    intro p q hp hq hpq hm
    refine ⟨{p, q}, by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption,
      card_pair hpq, fun a ha b hb => ?_⟩
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · rw [inter_self]; exact hne _ hp
    · exact hm
    · rw [inter_comm]; exact hm
    · rw [inter_self]; exact hne _ hq
  rcases hpair with h | h | h
  · exact mk2 hxS hyS hxy h
  · exact mk2 hxS hzS hxz h
  · exact mk2 hyS hzS hyz h
private lemma five_colorable_or_five_clique {T : Space} (hne : ∀ t ∈ T, t.Nonempty)
    (hT9 : T.card ≤ 9) :
    (∃ c : ↑T → Fin 5, ProperCol T c) ∨ (∃ K ⊆ T, K.card = 5 ∧ IsClique K) := by
  by_cases h5cl : ∃ K ⊆ T, K.card = 5 ∧ IsClique K
  · exact Or.inr h5cl
  · left
    push Not at h5cl
    have hno5 : ∀ K ⊆ T, K.card = 5 → ¬ IsClique K := h5cl
    by_cases h3ind : ∃ a ∈ T, ∃ b ∈ T, ∃ c ∈ T, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
        Disjoint a b ∧ Disjoint a c ∧ Disjoint b c
    · obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc, hdab, hdac, hdbc⟩ := h3ind
      have hI : ({a, b, c} : Space) ⊆ T := by
        intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
      have hcard6 : (T \ {a, b, c}).card ≤ 6 := by
        rw [card_sdiff_of_subset hI, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]; omega
      have h4 := four_col_of_card_le_six (fun t ht => hne t (mem_sdiff.mp ht).1) hcard6
        (fun K hK => hno5 K (hK.trans sdiff_subset))
      exact col_succ_of_indep (I := {a, b, c}) (fun u hu v hv huv => by
        simp only [mem_insert, mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact hdab
        · exact hdac
        · exact hdab.symm
        · exact absurd rfl huv
        · exact hdbc
        · exact hdac.symm
        · exact hdbc.symm
        · exact absurd rfl huv) h4
    · push Not at h3ind
      have hno3 : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T, a ≠ b → a ≠ c → b ≠ c →
          ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) := fun a ha b hb c hc hab hac hbc hd =>
        h3ind a ha b hb c hc hab hac hbc hd.1 hd.2.1 hd.2.2
      by_cases hntv : ∀ H : Space, H ⊆ T → H.card + (disjGraph H).oddComponents.ncard ≤ 10
      · obtain ⟨c, hc, _⟩ := paired_coloring_of_no_violator T 5 (by omega) hntv
        exact ⟨c, hc⟩
      · exfalso
        push Not at hntv
        obtain ⟨H, hHT, hviol⟩ := hntv
        let G := disjGraph H
        let comps : Finset G.ConnectedComponent := Finset.univ
        let suppF (C : G.ConnectedComponent) : Space :=
          (Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C).image Subtype.val
        have hsupp_sub : ∀ C, suppF C ⊆ H := fun C u hu => by
          obtain ⟨x, _, rfl⟩ := mem_image.mp hu; exact x.2
        have hsupp_card : ∀ C, (suppF C).card = Fintype.card C.supp := fun C => by
          rw [card_image_of_injective _ Subtype.val_injective, ← Fintype.card_coe]
          refine Fintype.card_congr
            ({ toFun := fun x => ⟨x.1, (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mpr (mem_filter.mp x.2).2⟩
               invFun := fun x => ⟨x.1, mem_filter.mpr ⟨mem_univ _, (SimpleGraph.ConnectedComponent.mem_supp_iff C x.1).mp x.2⟩⟩
               left_inv := fun ⟨_, _⟩ => rfl
               right_inv := fun ⟨_, _⟩ => rfl } : ↥(Finset.univ.filter fun x : ↑H => G.connectedComponentMk x = C) ≃ ↥C.supp)
        have hsupp_disj : (comps : Set G.ConnectedComponent).PairwiseDisjoint suppF := by
          intro C1 _ C2 _ hneC
          change Disjoint (suppF C1) (suppF C2)
          rw [disjoint_left]; intro u hu1 hu2
          obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hu1
          obtain ⟨x2, hx2, hx12⟩ := mem_image.mp hu2
          have hx_eq : x1 = x2 := Subtype.ext hx12.symm
          rw [← (mem_filter.mp hx1).2, hx_eq, (mem_filter.mp hx2).2] at hneC
          exact hneC rfl
        have hsupp_sum : ∑ C ∈ comps, (suppF C).card = H.card := by
          rw [← card_biUnion hsupp_disj]
          congr 1; ext u; simp only [mem_biUnion, comps, mem_univ, true_and, suppF, mem_image, mem_filter]
          constructor
          · rintro ⟨_, x, _, rfl⟩; exact x.2
          · intro hu; exact ⟨G.connectedComponentMk ⟨u, hu⟩, ⟨u, hu⟩, rfl, rfl⟩
        have hsupp_pos : ∀ C, 1 ≤ (suppF C).card := fun C => by
          obtain ⟨x, hx⟩ := C.nonempty_supp
          exact card_pos.mpr ⟨x.1, mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _,
            (SimpleGraph.ConnectedComponent.mem_supp_iff C x).mp hx⟩, rfl⟩⟩
        have hcross : ∀ C1 C2, C1 ≠ C2 → ∀ u ∈ suppF C1, ∀ v ∈ suppF C2, (u ∩ v).Nonempty := by
          intro C1 C2 hneC u hu v hv
          obtain ⟨x1, hx1, rfl⟩ := mem_image.mp hu
          obtain ⟨x2, hx2, rfl⟩ := mem_image.mp hv
          have hxne : x1 ≠ x2 := fun h => hneC ((mem_filter.mp hx1).2.symm.trans (h ▸ (mem_filter.mp hx2).2))
          by_contra hnot
          have hadj : G.Adj x1 x2 := ⟨hxne, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩
          have heqC : G.connectedComponentMk x1 = G.connectedComponentMk x2 :=
            SimpleGraph.ConnectedComponent.sound ⟨SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil⟩
          exact hneC ((mem_filter.mp hx1).2.symm.trans (heqC.trans (mem_filter.mp hx2).2))
        have hex_cl : ∀ C, ∃ K ⊆ suppF C,
            K.card = (if 6 ≤ (suppF C).card then 3 else if 3 ≤ (suppF C).card then 2 else 1) ∧ IsClique K := by
          intro C
          have hno3C : ∀ a ∈ suppF C, ∀ b ∈ suppF C, ∀ c ∈ suppF C, a ≠ b → a ≠ c → b ≠ c →
              ¬ (Disjoint a b ∧ Disjoint a c ∧ Disjoint b c) :=
            fun a ha b hb c hc => hno3 a (hHT (hsupp_sub C ha)) b (hHT (hsupp_sub C hb)) c (hHT (hsupp_sub C hc))
          have hneC : ∀ t ∈ suppF C, t.Nonempty := fun t ht => hne t (hHT (hsupp_sub C ht))
          split_ifs with h6 h3
          · exact ramsey_three_three hneC h6 hno3C
          · exact exists_pair_clique_of_card_ge_three hneC h3 hno3C
          · obtain ⟨u, hu⟩ := card_pos.mp (hsupp_pos C)
            refine ⟨{u}, singleton_subset_iff.mpr hu, card_singleton u, fun a ha b hb => ?_⟩
            rw [mem_singleton.mp ha, mem_singleton.mp hb, inter_self]; exact hneC u hu
        choose clK hclK_sub hclK_card hclK_cl using hex_cl
        let BigK : Space := comps.biUnion clK
        have hBigK_sub : BigK ⊆ T := by
          intro u hu; obtain ⟨C, _, hC⟩ := mem_biUnion.mp hu
          exact hHT (hsupp_sub C (hclK_sub C hC))
        have hBigK_cl : IsClique BigK := by
          intro u hu v hv
          obtain ⟨C1, _, h1⟩ := mem_biUnion.mp hu
          obtain ⟨C2, _, h2⟩ := mem_biUnion.mp hv
          by_cases hC : C1 = C2
          · subst hC; exact hclK_cl C1 u h1 v h2
          · exact hcross C1 C2 hC u (hclK_sub C1 h1) v (hclK_sub C2 h2)
        have hBigK_disj : (comps : Set G.ConnectedComponent).PairwiseDisjoint clK :=
          fun C1 h1 C2 h2 hneC => (hsupp_disj h1 h2 hneC).mono (hclK_sub C1) (hclK_sub C2)
        have hBigK_card : BigK.card = ∑ C ∈ comps, (clK C).card := card_biUnion hBigK_disj
        suffices hge5 : 5 ≤ BigK.card by
          obtain ⟨K5, hK5sub, hK5card⟩ := exists_subset_card_eq hge5
          exact hno5 K5 (hK5sub.trans hBigK_sub) hK5card (fun a ha b hb => hBigK_cl a (hK5sub ha) b (hK5sub hb))
        let oddC := comps.filter fun C => Odd (suppF C).card
        have hodd_eq : G.oddComponents.ncard = oddC.card := by
          have hset : G.oddComponents = (oddC : Set G.ConnectedComponent) := by
            ext C; simp only [SimpleGraph.oddComponents, Set.mem_ofPred_eq, mem_coe, oddC,
              mem_filter, comps, mem_univ, true_and, hsupp_card]
            rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
          rw [hset, Set.ncard_coe_finset]
        rw [hodd_eq] at hviol
        have hpar : Even (H.card + oddC.card) := by
          have hsum_mod : (∑ C ∈ comps, (suppF C).card) % 2 = oddC.card % 2 := by
            have h1 : ∀ C ∈ comps, (suppF C).card % 2 = if Odd (suppF C).card then 1 else 0 := fun C _ => by
              split_ifs with ho
              · exact Nat.odd_iff.mp ho
              · exact Nat.even_iff.mp (Nat.not_odd_iff_even.mp ho)
            rw [Finset.sum_nat_mod]
            have h2 : ∑ C ∈ comps, (suppF C).card % 2 = ∑ C ∈ comps, if Odd (suppF C).card then 1 else 0 :=
              sum_congr rfl h1
            rw [h2, ← card_filter]
          rw [Nat.even_iff, Nat.add_mod, ← hsupp_sum, hsum_mod]; omega
        have hviol12 : 12 ≤ H.card + oddC.card := by
          rcases hpar with ⟨m, hm⟩; omega
        have hHle9 : H.card ≤ 9 := (card_le_card hHT).trans hT9
        have hodd_le : oddC.card ≤ comps.card := card_le_card (filter_subset _ _)
        rw [hBigK_card]
        by_cases hc5 : 5 ≤ comps.card
        · calc 5 ≤ comps.card := hc5
            _ = ∑ _C ∈ comps, 1 := by simp
            _ ≤ ∑ C ∈ comps, (clK C).card := sum_le_sum fun C _ => by rw [hclK_card C]; split_ifs <;> omega
        ·
          by_cases hc4 : comps.card = 4
          ·
            have hHge8 : 8 ≤ H.card := by omega
            have hex3 : ∃ C ∈ comps, 3 ≤ (suppF C).card := by
              by_contra hall; push Not at hall
              have hle : ∑ C ∈ comps, (suppF C).card ≤ ∑ _C ∈ comps, 2 :=
                sum_le_sum fun C hC => by have := hall C hC; omega
              rw [hsupp_sum, sum_const, smul_eq_mul, hc4] at hle
              have hodd0 : oddC.card = 0 := by
                rw [card_eq_zero, filter_eq_empty_iff]
                intro C hC ho
                have h2 := hall C hC
                have h1 := hsupp_pos C
                have hc1 : (suppF C).card = 1 := by rcases ho with ⟨k, hk⟩; omega
                have hle7 : ∑ D ∈ comps, (suppF D).card ≤ 7 := by
                  have hsplit := add_sum_erase comps (fun D => (suppF D).card) hC
                  have her : ∑ D ∈ comps.erase C, (suppF D).card ≤ ∑ _D ∈ comps.erase C, 2 :=
                    sum_le_sum fun D hD => by have := hall D (mem_of_mem_erase hD); omega
                  rw [sum_const, smul_eq_mul, card_erase_of_mem hC, hc4] at her
                  omega
                omega
              omega
            obtain ⟨C0, hC0, hC0_3⟩ := hex3
            have hsplit := add_sum_erase comps (fun C => (clK C).card) hC0
            have h0 : 2 ≤ (clK C0).card := by rw [hclK_card C0]; split_ifs <;> omega
            have hrest : 3 ≤ ∑ C ∈ comps.erase C0, (clK C).card := by
              calc 3 = (comps.erase C0).card := by rw [card_erase_of_mem hC0, hc4]
                _ = ∑ _C ∈ comps.erase C0, 1 := by simp
                _ ≤ ∑ C ∈ comps.erase C0, (clK C).card := sum_le_sum fun C _ => by rw [hclK_card C]; split_ifs <;> omega
            omega
          ·
            have hc3 : comps.card = 3 := by omega
            have hH9 : H.card = 9 := by omega
            by_cases hex6 : ∃ C ∈ comps, 6 ≤ (suppF C).card
            · obtain ⟨C0, hC0, hC0_6⟩ := hex6
              have hsplit := add_sum_erase comps (fun C => (clK C).card) hC0
              have h0 : 3 ≤ (clK C0).card := by rw [hclK_card C0, if_pos hC0_6]
              have hrest : 2 ≤ ∑ C ∈ comps.erase C0, (clK C).card := by
                calc 2 = (comps.erase C0).card := by rw [card_erase_of_mem hC0, hc3]
                  _ = ∑ _C ∈ comps.erase C0, 1 := by simp
                  _ ≤ ∑ C ∈ comps.erase C0, (clK C).card := sum_le_sum fun C _ => by rw [hclK_card C]; split_ifs <;> omega
              omega
            · push Not at hex6
              let big := comps.filter fun C => 3 ≤ (suppF C).card
              have hbig2 : 2 ≤ big.card := by
                by_contra hlt; push Not at hlt
                have hle1 : big.card ≤ 1 := by omega
                have hpart := (sum_filter_add_sum_filter_not comps (fun C => 3 ≤ (suppF C).card) (fun C => (suppF C).card)).symm
                have h1 : ∑ C ∈ comps.filter (fun C => 3 ≤ (suppF C).card), (suppF C).card ≤ 5 * big.card := by
                  calc _ ≤ ∑ _C ∈ comps.filter (fun C => 3 ≤ (suppF C).card), 5 :=
                        sum_le_sum fun C hC => by have := hex6 C (mem_filter.mp hC).1; omega
                    _ = 5 * big.card := by rw [sum_const, smul_eq_mul, mul_comm]
                have hall_odd : ∀ C ∈ comps, Odd (suppF C).card := by
                  have heq_odd : oddC = comps := eq_of_subset_of_card_le (filter_subset _ _) (by omega)
                  intro C hC; rw [← heq_odd] at hC; exact (mem_filter.mp hC).2
                have h2 : ∑ C ∈ comps.filter (fun C => ¬ 3 ≤ (suppF C).card), (suppF C).card ≤
                    1 * (comps.filter (fun C => ¬ 3 ≤ (suppF C).card)).card := by
                  calc _ ≤ ∑ _C ∈ comps.filter (fun C => ¬ 3 ≤ (suppF C).card), 1 :=
                        sum_le_sum fun C hC => by
                          have hlt3 := (mem_filter.mp hC).2
                          rcases hall_odd C (mem_filter.mp hC).1 with ⟨k, hk⟩; omega
                    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]
                have hcnt : big.card + (comps.filter fun C => ¬ 3 ≤ (suppF C).card).card = comps.card := by
                  convert card_filter_add_not comps (fun C => 3 ≤ (suppF C).card)
                have hsum9 : ∑ C ∈ comps, (suppF C).card = 9 := hsupp_sum.trans hH9
                have h1' : ∑ C ∈ comps.filter (fun C => 3 ≤ (suppF C).card), (suppF C).card ≤ 5 * big.card := h1
                omega
              have hpart := (sum_filter_add_sum_filter_not comps (fun C => 3 ≤ (suppF C).card) (fun C => (clK C).card)).symm
              have h1 : 2 * big.card ≤ ∑ C ∈ comps.filter (fun C => 3 ≤ (suppF C).card), (clK C).card := by
                calc 2 * big.card = ∑ _C ∈ comps.filter (fun C => 3 ≤ (suppF C).card), 2 := by rw [sum_const, smul_eq_mul, mul_comm]
                  _ ≤ _ := sum_le_sum fun C hC => by
                      rw [hclK_card C]; have := (mem_filter.mp hC).2; split_ifs <;> omega
              have h2 : (comps.filter fun C => ¬ 3 ≤ (suppF C).card).card ≤
                  ∑ C ∈ comps.filter (fun C => ¬ 3 ≤ (suppF C).card), (clK C).card := by
                calc _ = ∑ _C ∈ comps.filter (fun C => ¬ 3 ≤ (suppF C).card), 1 := by simp
                  _ ≤ _ := sum_le_sum fun C _ => by rw [hclK_card C]; split_ifs <;> omega
              have hcnt : big.card + (comps.filter fun C => ¬ 3 ≤ (suppF C).card).card = comps.card := by
                convert card_filter_add_not comps (fun C => 3 ≤ (suppF C).card)
              omega
private lemma no_third_triple_on_six_with_disjoint_pair {T : Space} (hlin : Linear T)
    (h3 : ∀ t ∈ T, t.card = 3) {t₁ t₂ t₃ : Block} (h1 : t₁ ∈ T) (h2 : t₂ ∈ T) (h3m : t₃ ∈ T)
    (h13 : t₁ ≠ t₃) (h23 : t₂ ≠ t₃) (hdisj : Disjoint t₁ t₂) (hsub : t₃ ⊆ t₁ ∪ t₂) : False := by
  have hcard3 : t₃.card = (t₃ ∩ t₁).card + (t₃ ∩ t₂).card := by
    rw [← card_union_of_disjoint (hdisj.mono inter_subset_right inter_subset_right),
        ← inter_union_distrib_left, inter_eq_left.mpr hsub]
  have h1le := hlin t₃ h3m t₁ h1 h13.symm
  have h2le := hlin t₃ h3m t₂ h2 h23.symm
  have := h3 t₃ h3m
  omega
private lemma five_col_of_star_matching {T S : Space} (_hS : S ⊆ T) (hS5 : S.card = 5)
    (f : ↑(T \ S) → ↑S) (hf_inj : Function.Injective f)
    (hf_disj : ∀ r : ↑(T \ S), Disjoint r.1 (f r).1) :
    ∃ c : ↑T → Fin 5, ProperCol T c := by
  let eS : ↑S ≃ Fin 5 := Fintype.equivFinOfCardEq (by simp [hS5])
  let c : ↑T → Fin 5 := fun A =>
    if h : A.1 ∈ S then eS ⟨A.1, h⟩ else eS (f ⟨A.1, mem_sdiff.mpr ⟨A.2, h⟩⟩)
  refine ⟨c, fun A B hne hmeet heq => ?_⟩
  by_cases hA : A.1 ∈ S <;> by_cases hB : B.1 ∈ S
  · simp only [c, dif_pos hA, dif_pos hB] at heq
    exact hne (Subtype.ext (by simpa using congrArg Subtype.val (eS.injective heq)))
  · simp only [c, dif_pos hA, dif_neg hB] at heq
    have hfB : f ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩ = ⟨A.1, hA⟩ := (eS.injective heq).symm
    have hd : Disjoint B.1 A.1 := by simpa [hfB] using hf_disj ⟨B.1, mem_sdiff.mpr ⟨B.2, hB⟩⟩
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd.symm) hmeet
  · simp only [c, dif_neg hA, dif_pos hB] at heq
    have hfA : f ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩ = ⟨B.1, hB⟩ := eS.injective heq
    have hd : Disjoint A.1 B.1 := by simpa [hfA] using hf_disj ⟨A.1, mem_sdiff.mpr ⟨A.2, hA⟩⟩
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) hmeet
  · simp only [c, dif_neg hA, dif_neg hB] at heq
    have heq' := hf_inj (eS.injective heq)
    exact hne (Subtype.ext (by simpa using congrArg Subtype.val heq'))
private lemma five_col_of_star_pair_plus_match {T S : Space} (_hS : S ⊆ T) (hS5 : S.card = 5)
    {r₁ r₂ s₀ : Block} (hr₁ : r₁ ∈ T \ S) (hr₂ : r₂ ∈ T \ S) (hs₀ : s₀ ∈ S)
    (h12 : Disjoint r₁ r₂) (h1s : Disjoint r₁ s₀) (h2s : Disjoint r₂ s₀)
    (f : ↑((T \ S) \ {r₁, r₂}) → ↑(S.erase s₀)) (hf_inj : Function.Injective f)
    (hf_disj : ∀ r, Disjoint r.1 (f r).1) :
    ∃ c : ↑T → Fin 5, ProperCol T c := by
  let I : Space := {r₁, r₂, s₀}
  have hI_ind : ∀ a ∈ I, ∀ b ∈ I, a ≠ b → Disjoint a b := by
    intro a ha b hb hab; simp only [I, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact h12
    · exact h1s
    · exact h12.symm
    · exact absurd rfl hab
    · exact h2s
    · exact h1s.symm
    · exact h2s.symm
    · exact absurd rfl hab
  refine col_succ_of_indep (I := I) hI_ind ?_
  let S' := S.erase s₀
  have hS'4 : S'.card = 4 := by rw [card_erase_of_mem hs₀, hS5]
  let eS' : ↑S' ≃ Fin 4 := Fintype.equivFinOfCardEq (by simp [hS'4])
  have hT'sub : ∀ A ∈ T \ I, A ∉ S' → A ∈ (T \ S) \ {r₁, r₂} := by
    intro A hA hnotS'
    obtain ⟨hAT, hnotI⟩ := mem_sdiff.mp hA
    have hnotS : A ∉ S := fun hAS => by
      by_cases hAs0 : A = s₀
      · exact hnotI (by simp [I, hAs0])
      · exact hnotS' (mem_erase.mpr ⟨hAs0, hAS⟩)
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hAT, hnotS⟩, fun h12m => ?_⟩
    simp only [mem_insert, mem_singleton] at h12m
    rcases h12m with rfl | rfl <;> exact hnotI (by simp [I])
  let c : ↑(T \ I) → Fin 4 := fun A =>
    if h : A.1 ∈ S' then eS' ⟨A.1, h⟩ else eS' (f ⟨A.1, hT'sub A.1 A.2 h⟩)
  refine ⟨c, fun A B hne hmeet heq => ?_⟩
  by_cases hA : A.1 ∈ S' <;> by_cases hB : B.1 ∈ S'
  · simp only [c, dif_pos hA, dif_pos hB] at heq
    exact hne (Subtype.ext (by simpa using congrArg Subtype.val (eS'.injective heq)))
  · simp only [c, dif_pos hA, dif_neg hB] at heq
    have hfB : f ⟨B.1, hT'sub B.1 B.2 hB⟩ = ⟨A.1, hA⟩ := (eS'.injective heq).symm
    have hd : Disjoint B.1 A.1 := by simpa [hfB] using hf_disj ⟨B.1, hT'sub B.1 B.2 hB⟩
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd.symm) hmeet
  · simp only [c, dif_neg hA, dif_pos hB] at heq
    have hfA : f ⟨A.1, hT'sub A.1 A.2 hA⟩ = ⟨B.1, hB⟩ := eS'.injective heq
    have hd : Disjoint A.1 B.1 := by simpa [hfA] using hf_disj ⟨A.1, hT'sub A.1 A.2 hA⟩
    exact not_nonempty_iff_eq_empty.mpr (disjoint_iff_inter_eq_empty.mp hd) hmeet
  · simp only [c, dif_neg hA, dif_neg hB] at heq
    have heq' := hf_inj (eS'.injective heq)
    exact hne (Subtype.ext (by simpa using congrArg Subtype.val heq'))
private lemma five_col_or_six_clique_of_five_star {T : Space} (hlin : Linear T)
    (h3 : ∀ t ∈ T, t.card = 3) (hW11 : (T.biUnion id).card = 11) (hT9 : T.card ≤ 9)
    {S : Space} (hS : S ⊆ T) (hS5 : S.card = 5) {x : Point} (hx : ∀ t ∈ S, x ∈ t) :
    (∃ c : ↑T → Fin 5, ProperCol T c) ∨ (∃ F ⊆ T, F.card = 6 ∧ IsClique F) := by
  have hS_supp : S.biUnion id = T.biUnion id := by
    apply eq_of_subset_of_card_le (biUnion_subset_biUnion_of_subset_left id hS)
    rw [star_supp_card (fun a ha b hb => hlin a (hS ha) b (hS hb)) (fun t ht => h3 t (hS ht)) hx,
        if_neg (by intro h; rw [h] at hS5; simp at hS5), hS5, hW11]
  let R := T \ S
  have hR_le4 : R.card ≤ 4 := by rw [card_sdiff_of_subset hS, hS5]; omega
  have hr_notx : ∀ r ∈ R, x ∉ r := by
    intro r hr hxr
    have hrT : r ∈ T := (mem_sdiff.mp hr).1
    have hrnS : r ∉ S := (mem_sdiff.mp hr).2
    have h6 : 6 ≤ deg T x := by
      have hsub : insert r S ⊆ T.filter fun t => x ∈ t := by
        intro t ht; simp only [mem_insert] at ht
        rcases ht with rfl | ht
        · exact mem_filter.mpr ⟨hrT, hxr⟩
        · exact mem_filter.mpr ⟨hS ht, hx t ht⟩
      have := card_le_card hsub; rw [card_insert_of_notMem hrnS, hS5] at this; exact this
    have := deg_le_five_of_linear hlin h3 x; omega
  let N (r : Block) : Space := S.filter fun s => Disjoint r s
  have hN_card : ∀ r ∈ R, (N r).card = 2 := by
    intro r hr
    have hrT : r ∈ T := (mem_sdiff.mp hr).1
    have hrx : x ∉ r := hr_notx r hr
    have hex_s : ∀ y ∈ r, ∃ s ∈ S, y ∈ s := fun y hy => by
      have hyW : y ∈ S.biUnion id := hS_supp ▸ mem_biUnion.mpr ⟨r, hrT, hy⟩
      obtain ⟨s, hs, hys⟩ := mem_biUnion.mp hyW
      exact ⟨s, hs, hys⟩
    choose g hgS hgy using hex_s
    let hitS := S.filter fun s => (r ∩ s).Nonempty
    have hhit_eq : hitS = r.attach.image fun y => g y.1 y.2 := by
      ext s; simp only [hitS, mem_filter, mem_image, mem_attach, true_and, Subtype.exists]
      constructor
      · rintro ⟨hsS, y, hy⟩
        have hyr := (mem_inter.mp hy).1; have hys := (mem_inter.mp hy).2
        have hxy : x ≠ y := fun h => hrx (h ▸ hyr)
        refine ⟨y, hyr, pair_eq_block hlin hxy (hS (hgS y hyr)) (hS hsS)
          (hx _ (hgS y hyr)) (hgy y hyr) (hx s hsS) hys⟩
      · rintro ⟨y, hyr, rfl⟩
        exact ⟨hgS y hyr, y, mem_inter.mpr ⟨hyr, hgy y hyr⟩⟩
    have hginj : Function.Injective (fun y : ↑r => g y.1 y.2) := by
      intro y1 y2 heq
      dsimp only at heq
      by_contra hne
      have hne12 : y1.1 ≠ y2.1 := fun h => hne (Subtype.ext h)
      have hr_eq : r = g y1.1 y1.2 := pair_eq_block hlin hne12 hrT (hS (hgS y1.1 y1.2))
        y1.2 y2.2 (hgy y1.1 y1.2) (heq ▸ hgy y2.1 y2.2)
      exact (mem_sdiff.mp hr).2 (hr_eq ▸ hgS y1.1 y1.2)
    have hhit_card : hitS.card = 3 := by
      rw [hhit_eq, card_image_of_injective _ hginj, card_attach, h3 r hrT]
    have hpart : hitS.card + (N r).card = S.card := by
      have hN_eq : N r = S.filter fun s => ¬ (r ∩ s).Nonempty := by
        ext s; simp only [N, mem_filter, disjoint_iff_inter_eq_empty, not_nonempty_iff_eq_empty]
      rw [hN_eq]; convert card_filter_add_not S (fun s => (r ∩ s).Nonempty)
    omega
  have clique_of_A3 : ∀ A ⊆ R, A.card = 3 → (A.biUnion N).card ≤ 2 →
      ∃ F ⊆ T, F.card = 6 ∧ IsClique F := by
    intro A hAR hA3 hNA2
    let H := S \ A.biUnion N
    have hHsub : H ⊆ S := sdiff_subset
    have hHge3 : 3 ≤ H.card := by
      have hsub : A.biUnion N ⊆ S := biUnion_subset.mpr fun _ _ => filter_subset _ _
      rw [card_sdiff_of_subset hsub, hS5]; omega
    obtain ⟨H3, hH3sub, hH3card⟩ := exists_subset_card_eq hHge3
    have hA_cl : IsClique A := by
      intro a ha b hb
      by_cases hab : a = b
      · subst hab; rw [inter_self]; exact card_pos.mp (by rw [h3 a (mem_sdiff.mp (hAR ha)).1]; omega)
      · by_contra hdisj
        have hdisj' : Disjoint a b := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hdisj)
        have hrem : (A \ {a, b}).card = 1 := by
          rw [card_sdiff_of_subset (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption),
              card_pair hab, hA3]
        obtain ⟨c, hc_eq⟩ := card_eq_one.mp hrem
        have hc_mem : c ∈ A \ {a, b} := hc_eq ▸ mem_singleton_self c
        have hcA : c ∈ A := (mem_sdiff.mp hc_mem).1
        have hca : a ≠ c := fun h => (mem_sdiff.mp hc_mem).2 (by simp [h])
        have hcb : b ≠ c := fun h => (mem_sdiff.mp hc_mem).2 (by simp [h])
        have hU6 : ((H3.biUnion id).erase x).card = 6 := by
          have hH3S : H3 ⊆ S := hH3sub.trans hHsub
          have hsc := star_supp_card (fun u hu v hv => hlin u (hS (hH3S hu)) v (hS (hH3S hv)))
            (fun u hu => h3 u (hS (hH3S hu))) (fun u hu => hx u (hH3S hu))
          rw [if_neg (by intro h; rw [h] at hH3card; simp at hH3card), hH3card] at hsc
          obtain ⟨s0, hs0⟩ := card_pos.mp (by omega : 0 < H3.card)
          have hx_in : x ∈ H3.biUnion id := mem_biUnion.mpr ⟨s0, hs0, hx s0 (hH3S hs0)⟩
          rw [card_erase_of_mem hx_in, hsc]
        have hinU : ∀ r ∈ A, r ⊆ (H3.biUnion id).erase x := by
          intro r hr y hy
          have hrR := hAR hr
          have hyx : y ≠ x := fun h => hr_notx r hrR (h ▸ hy)
          refine mem_erase.mpr ⟨hyx, ?_⟩
          have hyS : y ∈ S.biUnion id := hS_supp ▸ mem_biUnion.mpr ⟨r, (mem_sdiff.mp hrR).1, hy⟩
          obtain ⟨s, hsS, hys⟩ := mem_biUnion.mp hyS
          have hs_notN : s ∉ A.biUnion N := by
            intro hsN
            have hNr_eq : N r = A.biUnion N := eq_of_subset_of_card_le (subset_biUnion_of_mem N hr)
              (by rw [hN_card r hrR]; exact hNA2)
            rw [← hNr_eq] at hsN
            exact (disjoint_left.mp (mem_filter.mp hsN).2) hy hys
          have hsH : s ∈ H := mem_sdiff.mpr ⟨hsS, hs_notN⟩
          have hH_card3 : H.card = 3 := by
            have hsub : A.biUnion N ⊆ S := biUnion_subset.mpr fun _ _ => filter_subset _ _
            have hge2 : 2 ≤ (A.biUnion N).card := by
              rw [← hN_card r hrR]; exact card_le_card (subset_biUnion_of_mem N hr)
            rw [card_sdiff_of_subset hsub, hS5]; omega
          have hH3_eq : H3 = H := eq_of_subset_of_card_le hH3sub (by omega)
          exact mem_biUnion.mpr ⟨s, hH3_eq ▸ hsH, hys⟩
        have hab_eq : a ∪ b = (H3.biUnion id).erase x := eq_of_subset_of_card_le
          (union_subset (hinU a ha) (hinU b hb))
          (by rw [card_union_of_disjoint hdisj', h3 a (mem_sdiff.mp (hAR ha)).1,
                  h3 b (mem_sdiff.mp (hAR hb)).1, hU6])
        exact no_third_triple_on_six_with_disjoint_pair hlin h3
          (mem_sdiff.mp (hAR ha)).1 (mem_sdiff.mp (hAR hb)).1 (mem_sdiff.mp (hAR hcA)).1
          hca hcb hdisj' (hab_eq ▸ hinU c hcA)
    refine ⟨A ∪ H3, union_subset (hAR.trans sdiff_subset) ((hH3sub.trans hHsub).trans hS), ?_, ?_⟩
    · have hdisjAH : Disjoint A H3 := by
        rw [disjoint_left]; intro t htA htH
        exact (mem_sdiff.mp (hAR htA)).2 (hHsub (hH3sub htH))
      rw [card_union_of_disjoint hdisjAH, hA3, hH3card]
    · intro u hu v hv
      rcases mem_union.mp hu with huA | huH <;> rcases mem_union.mp hv with hvA | hvH
      · exact hA_cl u huA v hvA
      · have hvnotN : v ∉ N u := fun h => (mem_sdiff.mp (hH3sub hvH)).2 (mem_biUnion.mpr ⟨u, huA, h⟩)
        by_contra hnot
        exact hvnotN (mem_filter.mpr ⟨hHsub (hH3sub hvH), disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩)
      · have hunotN : u ∉ N v := fun h => (mem_sdiff.mp (hH3sub huH)).2 (mem_biUnion.mpr ⟨v, hvA, h⟩)
        by_contra hnot
        rw [inter_comm] at hnot
        exact hunotN (mem_filter.mpr ⟨hHsub (hH3sub huH), disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩)
      · exact ⟨x, mem_inter.mpr ⟨hx u (hHsub (hH3sub huH)), hx v (hHsub (hH3sub hvH))⟩⟩
  by_cases hhall : ∀ A ⊆ R, A.card ≤ (A.biUnion N).card
  · left
    have hhall' : ∀ A : Finset ↑R, A.card ≤ (A.biUnion fun r => N r.1).card := fun A => by
      have h1 := hhall (A.image Subtype.val) (fun r hr => by obtain ⟨x, _, rfl⟩ := mem_image.mp hr; exact x.2)
      rw [card_image_of_injective _ Subtype.val_injective] at h1
      have h2 : (A.image Subtype.val).biUnion N = A.biUnion fun r => N r.1 := by
        ext s; simp only [mem_biUnion, mem_image]
        exact ⟨by rintro ⟨_, ⟨r, hrm, rfl⟩, hs⟩; exact ⟨r, hrm, hs⟩,
               by rintro ⟨r, hrm, hs⟩; exact ⟨r.1, ⟨r, hrm, rfl⟩, hs⟩⟩
      rwa [h2] at h1
    obtain ⟨f, hfinj, hfmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : ↑R => N r.1)).mp hhall'
    exact five_col_of_star_matching hS hS5 (fun r => ⟨f r, (mem_filter.mp (hfmem r)).1⟩)
      (fun a b h => hfinj (congrArg Subtype.val h))
      (fun r => (mem_filter.mp (hfmem r)).2)
  · push Not at hhall
    obtain ⟨A, hAR, hAfail⟩ := hhall
    have hAge3 : 3 ≤ A.card := by
      by_contra hlt; push Not at hlt
      by_cases h0 : A = ∅
      · simp [h0] at hAfail
      · obtain ⟨r, hrA⟩ := nonempty_iff_ne_empty.mpr h0
        have h2 : 2 ≤ (A.biUnion N).card := by
          rw [← hN_card r (hAR hrA)]; exact card_le_card (subset_biUnion_of_mem N hrA)
        omega
    by_cases hA3 : A.card = 3
    · right; exact clique_of_A3 A hAR hA3 (by omega)
    ·
      have hA4 : A.card = 4 := by have := card_le_card hAR; omega
      have hAR_eq : A = R := eq_of_subset_of_card_le hAR (by omega)
      by_cases hNR2 : (A.biUnion N).card ≤ 2
      · right
        obtain ⟨A3, hA3sub, hA3card⟩ := exists_subset_card_eq (by omega : 3 ≤ A.card)
        exact clique_of_A3 A3 (hA3sub.trans hAR) hA3card ((card_le_card (biUnion_subset_biUnion_of_subset_left N hA3sub)).trans hNR2)
      · have hNR3 : (A.biUnion N).card = 3 := by omega
        by_cases hAcl : IsClique A
        · right
          let H := S \ A.biUnion N
          have hH2 : H.card = 2 := by
            rw [card_sdiff_of_subset (biUnion_subset.mpr fun _ _ => filter_subset _ _), hS5, hNR3]
          refine ⟨A ∪ H, union_subset (hAR.trans sdiff_subset) (sdiff_subset.trans hS), ?_, ?_⟩
          · have hd : Disjoint A H := by rw [disjoint_left]; intro t htA htH; exact (mem_sdiff.mp (hAR htA)).2 (sdiff_subset htH)
            rw [card_union_of_disjoint hd, hA4, hH2]
          · intro u hu v hv
            rcases mem_union.mp hu with huA | huH <;> rcases mem_union.mp hv with hvA | hvH
            · exact hAcl u huA v hvA
            · by_contra hnot
              exact (mem_sdiff.mp hvH).2 (mem_biUnion.mpr ⟨u, huA, mem_filter.mpr ⟨(mem_sdiff.mp hvH).1,
                disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩⟩)
            · by_contra hnot; rw [inter_comm] at hnot
              exact (mem_sdiff.mp huH).2 (mem_biUnion.mpr ⟨v, hvA, mem_filter.mpr ⟨(mem_sdiff.mp huH).1,
                disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩⟩)
            · exact ⟨x, mem_inter.mpr ⟨hx u (mem_sdiff.mp huH).1, hx v (mem_sdiff.mp hvH).1⟩⟩
        ·
          by_cases hex3 : ∃ B ⊆ A, B.card = 3 ∧ (B.biUnion N).card ≤ 2
          · right; obtain ⟨B, hBA, hB3, hNB2⟩ := hex3; exact clique_of_A3 B (hBA.trans hAR) hB3 hNB2
          · left
            push Not at hex3
            unfold IsClique at hAcl; push Not at hAcl
            obtain ⟨r₁, hr₁, r₂, hr₂, hr12_eq⟩ := hAcl
            have hr12_disj : Disjoint r₁ r₂ := disjoint_iff_inter_eq_empty.mpr hr12_eq
            have hr12_ne : r₁ ≠ r₂ := fun h => by
              subst h; rw [inter_self] at hr12_eq
              have := h3 r₁ (mem_sdiff.mp (hAR hr₁)).1; simp [hr12_eq] at this
            have hrem2 : (A \ {r₁, r₂}).card = 2 := by
              rw [card_sdiff_of_subset (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption),
                  card_pair hr12_ne, hA4]
            obtain ⟨r₃, r₄, hr34, hrem_eq⟩ := card_eq_two.mp hrem2
            have hr₃_mem : r₃ ∈ A \ {r₁, r₂} := hrem_eq ▸ mem_insert_self r₃ {r₄}
            have hr₄_mem : r₄ ∈ A \ {r₁, r₂} := hrem_eq ▸ mem_insert_of_mem (mem_singleton_self r₄)
            have hr₃ : r₃ ∈ A := (mem_sdiff.mp hr₃_mem).1
            have hr₄ : r₄ ∈ A := (mem_sdiff.mp hr₄_mem).1
            have hint12 : (N r₁ ∩ N r₂).Nonempty := by
              have hle : (N r₁ ∪ N r₂).card ≤ 3 := by
                rw [← hNR3]; exact card_le_card (union_subset (subset_biUnion_of_mem N hr₁) (subset_biUnion_of_mem N hr₂))
              have hcu := card_union_add_card_inter (N r₁) (N r₂)
              rw [hN_card r₁ (hAR hr₁), hN_card r₂ (hAR hr₂)] at hcu
              exact card_pos.mp (by omega)
            have hex_match : ∃ s₀ ∈ N r₁ ∩ N r₂, ∃ s₃ ∈ N r₃, ∃ s₄ ∈ N r₄, s₃ ≠ s₀ ∧ s₄ ≠ s₀ ∧ s₃ ≠ s₄ := by
              obtain ⟨s₀, hs₀⟩ := hint12
              have hs₀_1 := (mem_inter.mp hs₀).1; have hs₀_2 := (mem_inter.mp hs₀).2
              have h3_er : ((N r₃).erase s₀).Nonempty := card_pos.mp (by
                have := hN_card r₃ (hAR hr₃)
                by_cases hm : s₀ ∈ N r₃
                · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega)
              have h4_er : ((N r₄).erase s₀).Nonempty := card_pos.mp (by
                have := hN_card r₄ (hAR hr₄)
                by_cases hm : s₀ ∈ N r₄
                · rw [card_erase_of_mem hm]; omega
                · rw [erase_eq_of_notMem hm]; omega)
              by_cases hdiff : ∃ s₃ ∈ (N r₃).erase s₀, ∃ s₄ ∈ (N r₄).erase s₀, s₃ ≠ s₄
              · obtain ⟨s₃, hs₃, s₄, hs₄, hne34⟩ := hdiff
                exact ⟨s₀, hs₀, s₃, mem_of_mem_erase hs₃, s₄, mem_of_mem_erase hs₄,
                  (mem_erase.mp hs₃).1, (mem_erase.mp hs₄).1, hne34⟩
              ·
                push Not at hdiff
                obtain ⟨sb, hsb3⟩ := h3_er
                obtain ⟨sb', hsb4⟩ := h4_er
                have hbb' : sb = sb' := hdiff sb hsb3 sb' hsb4
                subst hbb'
                have hsb_ne : sb ≠ s₀ := (mem_erase.mp hsb3).1
                have hs₀_in3 : s₀ ∈ N r₃ := by
                  by_contra hnot
                  have hcard2 : ((N r₃).erase s₀).card = 2 := by rw [erase_eq_of_notMem hnot, hN_card r₃ (hAR hr₃)]
                  obtain ⟨s', hs'⟩ := card_pos.mp (by rw [card_erase_of_mem hsb3, hcard2]; omega : 0 < (((N r₃).erase s₀).erase sb).card)
                  exact (mem_erase.mp hs').1 (hdiff s' (mem_of_mem_erase hs') sb hsb4)
                have hs₀_in4 : s₀ ∈ N r₄ := by
                  by_contra hnot
                  have hcard2 : ((N r₄).erase s₀).card = 2 := by rw [erase_eq_of_notMem hnot, hN_card r₄ (hAR hr₄)]
                  obtain ⟨s', hs'⟩ := card_pos.mp (by rw [card_erase_of_mem hsb4, hcard2]; omega : 0 < (((N r₄).erase s₀).erase sb).card)
                  exact (mem_erase.mp hs').1 (hdiff sb hsb3 s' (mem_of_mem_erase hs')).symm
                have hN3_eq : N r₃ = {s₀, sb} := eq_of_subset_of_card_le
                  (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact hs₀_in3; exact mem_of_mem_erase hsb3)
                  (by rw [hN_card r₃ (hAR hr₃), card_pair hsb_ne.symm]) |>.symm
                have hN4_eq : N r₄ = {s₀, sb} := eq_of_subset_of_card_le
                  (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact hs₀_in4; exact mem_of_mem_erase hsb4)
                  (by rw [hN_card r₄ (hAR hr₄), card_pair hsb_ne.symm]) |>.symm
                have h1_not : ¬ N r₁ ⊆ {s₀, sb} := by
                  intro hsub
                  have hB3 : ({r₁, r₃, r₄} : Space).card = 3 := by
                    rw [card_insert_of_notMem (by
                      simp only [mem_insert, mem_singleton, not_or]
                      exact ⟨fun h => (mem_sdiff.mp hr₃_mem).2 (by simp [h]),
                             fun h => (mem_sdiff.mp hr₄_mem).2 (by simp [h])⟩), card_pair hr34]
                  have hBsub : ({r₁, r₃, r₄} : Space) ⊆ A := by
                    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
                  have hNB : (({r₁, r₃, r₄} : Space).biUnion N) ⊆ {s₀, sb} :=
                    biUnion_subset.mpr fun u hu => by
                      simp only [mem_insert, mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact hsub
                      · rw [hN3_eq]
                      · rw [hN4_eq]
                  have := hex3 {r₁, r₃, r₄} hBsub hB3
                  have hle2 := (card_le_card hNB).trans (card_le_two)
                  omega
                have h2_not : ¬ N r₂ ⊆ {s₀, sb} := by
                  intro hsub
                  have hB3 : ({r₂, r₃, r₄} : Space).card = 3 := by
                    rw [card_insert_of_notMem (by
                      simp only [mem_insert, mem_singleton, not_or]
                      exact ⟨fun h => (mem_sdiff.mp hr₃_mem).2 (by simp [h]),
                             fun h => (mem_sdiff.mp hr₄_mem).2 (by simp [h])⟩), card_pair hr34]
                  have hBsub : ({r₂, r₃, r₄} : Space) ⊆ A := by
                    intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl | rfl <;> assumption
                  have hNB : (({r₂, r₃, r₄} : Space).biUnion N) ⊆ {s₀, sb} :=
                    biUnion_subset.mpr fun u hu => by
                      simp only [mem_insert, mem_singleton] at hu
                      rcases hu with rfl | rfl | rfl
                      · exact hsub
                      · rw [hN3_eq]
                      · rw [hN4_eq]
                  have := hex3 {r₂, r₃, r₄} hBsub hB3
                  have hle2 := (card_le_card hNB).trans (card_le_two)
                  omega
                have hsc_card : ((A.biUnion N) \ {s₀, sb}).card = 1 := by
                  rw [card_sdiff_of_subset (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl; exact mem_biUnion.mpr ⟨r₃, hr₃, hs₀_in3⟩; exact mem_biUnion.mpr ⟨r₃, hr₃, mem_of_mem_erase hsb3⟩),
                      card_pair hsb_ne.symm, hNR3]
                obtain ⟨sc, hsc_eq⟩ := card_eq_one.mp hsc_card
                have hsc_mem : sc ∈ (A.biUnion N) \ {s₀, sb} := hsc_eq ▸ mem_singleton_self sc
                have hsc_ne0 : sc ≠ s₀ := fun h => (mem_sdiff.mp hsc_mem).2 (by simp [h])
                have hsc_neb : sc ≠ sb := fun h => (mem_sdiff.mp hsc_mem).2 (by simp [h])
                have hsc_in1 : sc ∈ N r₁ := by
                  obtain ⟨u, hu1, hunot⟩ := not_subset.mp h1_not
                  have hu_sd : u ∈ (A.biUnion N) \ {s₀, sb} := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨r₁, hr₁, hu1⟩, hunot⟩
                  rw [hsc_eq, mem_singleton] at hu_sd; exact hu_sd ▸ hu1
                have hsc_in2 : sc ∈ N r₂ := by
                  obtain ⟨u, hu2, hunot⟩ := not_subset.mp h2_not
                  have hu_sd : u ∈ (A.biUnion N) \ {s₀, sb} := mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨r₂, hr₂, hu2⟩, hunot⟩
                  rw [hsc_eq, mem_singleton] at hu_sd; exact hu_sd ▸ hu2
                exact ⟨sc, mem_inter.mpr ⟨hsc_in1, hsc_in2⟩, s₀, hs₀_in3, sb, mem_of_mem_erase hsb4,
                  hsc_ne0.symm, hsc_neb.symm, hsb_ne.symm⟩
            obtain ⟨s₀, hs₀, s₃, hs₃, s₄, hs₄, h30, h40, h34⟩ := hex_match
            refine five_col_of_star_pair_plus_match hS hS5 (hAR hr₁) (hAR hr₂) (mem_filter.mp (mem_inter.mp hs₀).1).1
              hr12_disj (mem_filter.mp (mem_inter.mp hs₀).1).2 (mem_filter.mp (mem_inter.mp hs₀).2).2
              (fun r => if r.1 = r₃ then ⟨s₃, mem_erase.mpr ⟨h30, (mem_filter.mp hs₃).1⟩⟩
                        else ⟨s₄, mem_erase.mpr ⟨h40, (mem_filter.mp hs₄).1⟩⟩) ?_ ?_
            · intro a b hab
              have ha : a.1 ∈ ({r₃, r₄} : Space) := by rw [← hrem_eq, hAR_eq]; exact a.2
              have hb : b.1 ∈ ({r₃, r₄} : Space) := by rw [← hrem_eq, hAR_eq]; exact b.2
              simp only [mem_insert, mem_singleton] at ha hb
              rcases ha with ha | ha <;> rcases hb with hb | hb
              · exact Subtype.ext (ha.trans hb.symm)
              · simp only [ha, hb, ↓reduceIte, hr34.symm] at hab
                exact absurd (congrArg Subtype.val hab) h34
              · simp only [ha, hb, ↓reduceIte, hr34.symm] at hab
                exact absurd (congrArg Subtype.val hab).symm h34
              · exact Subtype.ext (ha.trans hb.symm)
            · intro r
              have hr : r.1 ∈ ({r₃, r₄} : Space) := by rw [← hrem_eq, hAR_eq]; exact r.2
              simp only [mem_insert, mem_singleton] at hr
              rcases hr with hr | hr
              · simp only [hr, ↓reduceIte]; exact (mem_filter.mp hs₃).2
              · simp only [hr, hr34.symm, ↓reduceIte]; exact (mem_filter.mp hs₄).2
private lemma fano2_solve_fstar {T F F' : Space} (hlin : Linear T) (h3 : ∀ t ∈ T, t.card = 3)
    (hFsub : F ⊆ T) (hF5 : F.card = 5)
    {t0 fS fO1 fO2 fO3 : Block} {pA pB c pD pE : Point}
    (hFeq : F = insert t0 F') (hF's : F' = {fS, fO1, fO2, fO3})
    (hfSe : fS = {pA, pD, pE}) (ht0e : t0 = {pA, pB, c})
    (hpAc : pA ≠ c) (hpAD : pA ≠ pD) (hcD : c ≠ pD) (hcE : c ≠ pE)
    (hR4 : (T \ F).card = 4)
    (hhit0 : ∀ r ∈ T \ F, (r ∩ t0).Nonempty)
    (hhitS : ∀ r ∈ T \ F, (r ∩ fS).Nonempty)
    (hdegA : ((T \ F).filter fun r => pA ∈ r).card ≤ 2)
    (hA_disj : ∀ r ∈ T \ F, pA ∈ r → Disjoint r fO2 ∧ Disjoint r fO3)
    (hcD_disj : ∀ r ∈ T \ F, c ∈ r → pD ∈ r → Disjoint r fO1 ∧ Disjoint r fO3)
    (hcE_disj : ∀ r ∈ T \ F, c ∈ r → pE ∈ r → Disjoint r fO1 ∧ Disjoint r fO2)
    (hB_no : ∀ r ∈ T \ F, pB ∈ r → pD ∉ r ∧ pE ∉ r ∧ pA ∉ r)
    (h32 : fO3 ≠ fO2) (h31 : fO3 ≠ fO1) (h21 : fO2 ≠ fO1) :
    ∃ col : ↑T → Fin 5, ProperCol T col := by
  let R := T \ F
  have hr_no_pair : ∀ r ∈ R, ∀ {u v : Point} {ft : Block}, ft ∈ F → u ≠ v → u ∈ ft → v ∈ ft → ¬ (u ∈ r ∧ v ∈ r) := by
    intro r hr u v ft hft huv hu hv ⟨hur, hvr⟩
    exact (mem_sdiff.mp hr).2 (pair_eq_block hlin huv (mem_sdiff.mp hr).1 (hFsub hft) hur hvr hu hv ▸ hft)
  have ht0F : t0 ∈ F := hFeq ▸ mem_insert_self t0 F'
  have hfSF : fS ∈ F := hFeq ▸ mem_insert_of_mem (hF's ▸ by simp)
  have hfO1F : fO1 ∈ F := hFeq ▸ mem_insert_of_mem (hF's ▸ by simp)
  have hfO2F : fO2 ∈ F := hFeq ▸ mem_insert_of_mem (hF's ▸ by simp)
  have hfO3F : fO3 ∈ F := hFeq ▸ mem_insert_of_mem (hF's ▸ by simp)
  let RA := R.filter fun r => pA ∈ r
  let RD := R.filter fun r => c ∈ r ∧ pD ∈ r
  let RE := R.filter fun r => c ∈ r ∧ pE ∈ r
  have hR_cov : R ⊆ RA ∪ RD ∪ RE := by
    intro r hr
    obtain ⟨u, hu⟩ := hhit0 r hr
    obtain ⟨v, hv⟩ := hhitS r hr
    have hu0 := (mem_inter.mp hu).2; rw [ht0e] at hu0; simp only [mem_insert, mem_singleton] at hu0
    have hvS := (mem_inter.mp hv).2; rw [hfSe] at hvS; simp only [mem_insert, mem_singleton] at hvS
    rcases hu0 with rfl | rfl | rfl
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, (mem_inter.mp hu).1⟩))
    · exfalso; have hB := hB_no r hr (mem_inter.mp hu).1
      rcases hvS with rfl | rfl | rfl
      · exact hB.2.2 (mem_inter.mp hv).1
      · exact hB.1 (mem_inter.mp hv).1
      · exact hB.2.1 (mem_inter.mp hv).1
    · rcases hvS with rfl | rfl | rfl
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, (mem_inter.mp hv).1⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hr, (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨hr, (mem_inter.mp hu).1, (mem_inter.mp hv).1⟩)
  have hRD_le1 : RD.card ≤ 1 := card_le_one.mpr fun r1 h1 r2 h2 =>
    pair_eq_block hlin hcD (mem_sdiff.mp (mem_filter.mp h1).1).1 (mem_sdiff.mp (mem_filter.mp h2).1).1
      (mem_filter.mp h1).2.1 (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1 (mem_filter.mp h2).2.2
  have hRE_le1 : RE.card ≤ 1 := card_le_one.mpr fun r1 h1 r2 h2 =>
    pair_eq_block hlin hcE (mem_sdiff.mp (mem_filter.mp h1).1).1 (mem_sdiff.mp (mem_filter.mp h2).1).1
      (mem_filter.mp h1).2.1 (mem_filter.mp h1).2.2 (mem_filter.mp h2).2.1 (mem_filter.mp h2).2.2
  have hsum_le : R.card ≤ RA.card + RD.card + RE.card :=
    (card_le_card hR_cov).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have hdegA' : RA.card ≤ 2 := hdegA
  have hR4' : R.card = 4 := hR4
  have hRA2 : RA.card = 2 := by omega
  have hRD1 : RD.card = 1 := by omega
  have hRE1 : RE.card = 1 := by omega
  obtain ⟨r1, r2, hr12, hRAeq⟩ := card_eq_two.mp hRA2
  obtain ⟨rD, hRDeq⟩ := card_eq_one.mp hRD1
  obtain ⟨rE, hREeq⟩ := card_eq_one.mp hRE1
  have hr1 : r1 ∈ RA := hRAeq ▸ mem_insert_self r1 {r2}
  have hr2 : r2 ∈ RA := hRAeq ▸ mem_insert_of_mem (mem_singleton_self r2)
  have hrD : rD ∈ RD := hRDeq ▸ mem_singleton_self rD
  have hrE : rE ∈ RE := hREeq ▸ mem_singleton_self rE
  have hr1R := (mem_filter.mp hr1).1; have hr2R := (mem_filter.mp hr2).1
  have hrDR := (mem_filter.mp hrD).1; have hrER := (mem_filter.mp hrE).1
  have hr1A := (mem_filter.mp hr1).2; have hr2A := (mem_filter.mp hr2).2
  have hrDc := (mem_filter.mp hrD).2.1; have hrDd := (mem_filter.mp hrD).2.2
  have hrEc := (mem_filter.mp hrE).2.1; have hrEe := (mem_filter.mp hrE).2.2
  have hz_ex : ((rD.erase c).erase pD).card = 1 := by
    rw [card_erase_of_mem (mem_erase.mpr ⟨hcD.symm, hrDd⟩), card_erase_of_mem hrDc, h3 rD (mem_sdiff.mp hrDR).1]
  obtain ⟨z, hzeq⟩ := card_eq_one.mp hz_ex
  have hz_mem : z ∈ (rD.erase c).erase pD := hzeq ▸ mem_singleton_self z
  have hzD : z ∈ rD := (mem_erase.mp (mem_erase.mp hz_mem).2).2
  have hzc : z ≠ c := (mem_erase.mp (mem_erase.mp hz_mem).2).1
  have hzd : z ≠ pD := (mem_erase.mp hz_mem).1
  have hrD_eq : rD = {c, pD, z} := mem_triple_eq (h3 rD (mem_sdiff.mp hrDR).1) hcD hzc.symm hzd.symm hrDc hrDd hzD
  have hza : z ≠ pA := fun h => hr_no_pair rD hrDR ht0F hpAc (ht0e ▸ by simp) (ht0e ▸ by simp) ⟨h ▸ hzD, hrDc⟩
  have hz_not_both : z ∉ r1 ∨ z ∉ r2 := by
    by_contra hbothz; push Not at hbothz
    exact hr12 (pair_eq_block hlin hza.symm (mem_sdiff.mp hr1R).1 (mem_sdiff.mp hr2R).1 hr1A hbothz.1 hr2A hbothz.2)
  obtain ⟨rg, ro, hrgR, hroR, hrgA, hroA, hz_ng, hRA_pair, hrg_ne⟩ :
      ∃ rg ro, rg ∈ R ∧ ro ∈ R ∧ pA ∈ rg ∧ pA ∈ ro ∧ z ∉ rg ∧ RA = {rg, ro} ∧ rg ≠ ro := by
    rcases hz_not_both with hz1 | hz2
    · exact ⟨r1, r2, hr1R, hr2R, hr1A, hr2A, hz1, hRAeq, hr12⟩
    · exact ⟨r2, r1, hr2R, hr1R, hr2A, hr1A, hz2, by rw [hRAeq]; exact pair_comm r1 r2, hr12.symm⟩
  have hrg_nc : c ∉ rg := fun h => hr_no_pair rg hrgR ht0F hpAc (ht0e ▸ by simp) (ht0e ▸ by simp) ⟨hrgA, h⟩
  have hrg_nd : pD ∉ rg := fun h => hr_no_pair rg hrgR hfSF hpAD (hfSe ▸ by simp) (hfSe ▸ by simp) ⟨hrgA, h⟩
  have hrg_disjD : Disjoint rg rD := by
    rw [hrD_eq, disjoint_left]; intro w hwg hwd
    simp only [mem_insert, mem_singleton] at hwd
    rcases hwd with rfl | rfl | rfl <;> contradiction
  have hfO2_er : fO2 ∈ F.erase fO3 := mem_erase.mpr ⟨h32.symm, hfO2F⟩
  have hfO1_er : fO1 ∈ F.erase fO3 := mem_erase.mpr ⟨h31.symm, hfO1F⟩
  have hro_ne_rE : ro ≠ rE := fun h => by
    subst h; exact hr_no_pair ro hroR ht0F hpAc (ht0e ▸ by simp) (ht0e ▸ by simp) ⟨hroA, hrEc⟩
  have hRrem_sub : R \ {rg, rD} ⊆ {ro, rE} := by
    intro r hr
    obtain ⟨hrR, hrnot⟩ := mem_sdiff.mp hr
    have hc := hR_cov hrR
    simp only [mem_union, hRA_pair, hRDeq, hREeq, mem_insert, mem_singleton] at hc
    rcases hc with ((rfl | rfl) | rfl) | rfl
    · exact absurd (by simp) hrnot
    · exact by simp
    · exact absurd (by simp) hrnot
    · exact by simp
  refine five_col_of_star_pair_plus_match hFsub hF5 hrgR hrDR hfO3F hrg_disjD (hA_disj rg hrgR hrgA).2 (hcD_disj rD hrDR hrDc hrDd).2
    (fun r => if r.1 = ro then ⟨fO2, hfO2_er⟩ else ⟨fO1, hfO1_er⟩) ?_ ?_
  · intro x y hxy
    have hx := hRrem_sub x.2; have hy := hRrem_sub y.2
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact Subtype.ext (hx.trans hy.symm)
    · simp only [hx, hy, ↓reduceIte, hro_ne_rE.symm] at hxy
      exact absurd (congrArg Subtype.val hxy) h21
    · simp only [hx, hy, ↓reduceIte, hro_ne_rE.symm] at hxy
      exact absurd (congrArg Subtype.val hxy).symm h21
    · exact Subtype.ext (hx.trans hy.symm)
  · intro r
    have hr := hRrem_sub r.2; simp only [mem_insert, mem_singleton] at hr
    rcases hr with hr | hr
    · simp only [hr, ↓reduceIte]; exact (hA_disj ro hroR hroA).1
    · simp only [hr, hro_ne_rE.symm, ↓reduceIte]; exact (hcE_disj rE hrER hrEc hrEe).1
private lemma fano2_deg_defg {T F R B1 : Space} (hlin : Linear T) (h3 : ∀ t ∈ T, t.card = 3)
    (hW11 : (T.biUnion id).card = 11) (hFsub : F ⊆ T) (hReq : R = T \ F)
    {x y : Point} (hyW : y ∈ T.biUnion id)
    (hdegF2 : (F.filter fun t => x ∈ t).card = 2)
    (hnotF : ∀ t ∈ F, x ∈ t → y ∉ t)
    (hnotR : ∀ r ∈ R \ B1, x ∈ r → y ∉ r) :
    ((R \ B1).filter fun r => x ∈ r).card ≤ 2 := by
  let Sx := (F.filter fun t => x ∈ t) ∪ ((R \ B1).filter fun r => x ∈ r)
  have hRsub : R ⊆ T := hReq ▸ sdiff_subset
  have hSx_sub : Sx ⊆ T := union_subset ((filter_subset _ _).trans hFsub) ((filter_subset _ _).trans (sdiff_subset.trans hRsub))
  have hSx_x : ∀ t ∈ Sx, x ∈ t := fun t ht => by rcases mem_union.mp ht with h | h <;> exact (mem_filter.mp h).2
  have hSx_disj : Disjoint (F.filter fun t => x ∈ t) ((R \ B1).filter fun r => x ∈ r) := by
    rw [disjoint_left]; intro t h1 h2
    have htR : t ∈ T \ F := hReq ▸ (mem_sdiff.mp (mem_filter.mp h2).1).1
    exact (mem_sdiff.mp htR).2 (mem_filter.mp h1).1
  have hSx_card : Sx.card = 2 + ((R \ B1).filter fun r => x ∈ r).card := by
    rw [card_union_of_disjoint hSx_disj, hdegF2]
  have hy_notSx : y ∉ Sx.biUnion id := by
    intro hy; obtain ⟨t, ht, hyt⟩ := mem_biUnion.mp hy
    rcases mem_union.mp ht with htF | htR
    · exact hnotF t (mem_filter.mp htF).1 (mem_filter.mp htF).2 hyt
    · exact hnotR t (mem_filter.mp htR).1 (mem_filter.mp htR).2 hyt
  have hsub10 : Sx.biUnion id ⊆ (T.biUnion id).erase y := fun z hz =>
    mem_erase.mpr ⟨fun hzy => hy_notSx (hzy ▸ hz), biUnion_subset_biUnion_of_subset_left id hSx_sub hz⟩
  have hle10 : (Sx.biUnion id).card ≤ 10 := by
    have := card_le_card hsub10; rw [card_erase_of_mem hyW, hW11] at this; exact this
  have hsc := star_supp_card (fun u hu v hv => hlin u (hSx_sub hu) v (hSx_sub hv))
    (fun u hu => h3 u (hSx_sub hu)) hSx_x
  have hne_empty : Sx ≠ ∅ := by intro h; rw [h, card_empty] at hSx_card; omega
  have hsc' : (Sx.biUnion id).card = 1 + 2 * Sx.card := by rw [hsc, if_neg hne_empty]
  omega
set_option maxHeartbeats 800000 in
private lemma five_col_or_six_clique_of_fano2 {T : Space} (hlin : Linear T)
    (h3 : ∀ t ∈ T, t.card = 3) (hW11 : (T.biUnion id).card = 11) (hT9 : T.card ≤ 9)
    {a b c d e f g : Point} (hnd : ([a, b, c, d, e, f, g] : List Point).Nodup)
    (hFsub : ({{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}} : Space) ⊆ T) :
    (∃ col : ↑T → Fin 5, ProperCol T col) ∨ (∃ F6 ⊆ T, F6.card = 6 ∧ IsClique F6) := by
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_true] at hnd'
  rcases hnd' with ⟨⟨hab, hac, had, hae, haf, hag⟩, ⟨hbc, hbd, hbe, hbf, hbg⟩,
    ⟨hcd, hce, hcf, hcg⟩, ⟨hde, hdf, hdg⟩, ⟨hef, heg⟩, hfg⟩
  let t0 : Block := {a, b, c}
  let t1 : Block := {a, d, e}
  let t2 : Block := {a, f, g}
  let t3 : Block := {b, d, f}
  let t4 : Block := {b, e, g}
  let F : Space := {t0, t1, t2, t3, t4}
  let F' : Space := {t1, t2, t3, t4}
  have ht0T : t0 ∈ T := hFsub (by simp [t0])
  have ht1T : t1 ∈ T := hFsub (by simp [t1])
  have ht2T : t2 ∈ T := hFsub (by simp [t2])
  have ht3T : t3 ∈ T := hFsub (by simp [t3])
  have ht4T : t4 ∈ T := hFsub (by simp [t4])
  have ne_of_mem_not : ∀ {A B : Block} {u : Point}, u ∈ A → u ∉ B → A ≠ B :=
    fun hu hnu h => hnu (h ▸ hu)
  have ht01 : t0 ≠ t1 := ne_of_mem_not (u := b) (by simp [t0]) (by simp only [t1, mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hab, hbd, hbe⟩)
  have ht02 : t0 ≠ t2 := ne_of_mem_not (u := b) (by simp [t0]) (by simp only [t2, mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hab, hbf, hbg⟩)
  have ht03 : t0 ≠ t3 := ne_of_mem_not (u := a) (by simp [t0]) (by simp only [t3, mem_insert, mem_singleton, not_or]; exact ⟨hab, had, haf⟩)
  have ht04 : t0 ≠ t4 := ne_of_mem_not (u := a) (by simp [t0]) (by simp only [t4, mem_insert, mem_singleton, not_or]; exact ⟨hab, hae, hag⟩)
  have ht12 : t1 ≠ t2 := ne_of_mem_not (u := d) (by simp [t1]) (by simp only [t2, mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm had, hdf, hdg⟩)
  have ht13 : t1 ≠ t3 := ne_of_mem_not (u := a) (by simp [t1]) (by simp only [t3, mem_insert, mem_singleton, not_or]; exact ⟨hab, had, haf⟩)
  have ht14 : t1 ≠ t4 := ne_of_mem_not (u := a) (by simp [t1]) (by simp only [t4, mem_insert, mem_singleton, not_or]; exact ⟨hab, hae, hag⟩)
  have ht23 : t2 ≠ t3 := ne_of_mem_not (u := a) (by simp [t2]) (by simp only [t3, mem_insert, mem_singleton, not_or]; exact ⟨hab, had, haf⟩)
  have ht24 : t2 ≠ t4 := ne_of_mem_not (u := a) (by simp [t2]) (by simp only [t4, mem_insert, mem_singleton, not_or]; exact ⟨hab, hae, hag⟩)
  have ht34 : t3 ≠ t4 := ne_of_mem_not (u := d) (by simp [t3]) (by simp only [t4, mem_insert, mem_singleton, not_or]; exact ⟨Ne.symm hbd, hde, hdg⟩)
  have hF5 : F.card = 5 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ht01, ht02, ht03, ht04⟩),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ht12, ht13, ht14⟩),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ht23, ht24⟩), card_pair ht34]
  have hF'4 : F'.card = 4 := by
    rw [card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ht12, ht13, ht14⟩),
        card_insert_of_notMem (by simp only [mem_insert, mem_singleton, not_or]; exact ⟨ht23, ht24⟩), card_pair ht34]
  have hF'eq : F.erase t0 = F' := by
    ext u; simp only [F, F', mem_erase, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hne, rfl | h⟩; exact absurd rfl hne; exact h
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨ht01.symm, Or.inr (Or.inl rfl)⟩
      · exact ⟨ht02.symm, Or.inr (Or.inr (Or.inl rfl))⟩
      · exact ⟨ht03.symm, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
      · exact ⟨ht04.symm, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
  have hFcl : IsClique F := by
    intro u hu v hv; simp only [F, mem_insert, mem_singleton] at hu hv
    rcases hu with rfl | rfl | rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨a, by simp [t0]⟩
    · exact ⟨a, by simp [t0, t1]⟩
    · exact ⟨a, by simp [t0, t2]⟩
    · exact ⟨b, by simp [t0, t3]⟩
    · exact ⟨b, by simp [t0, t4]⟩
    · exact ⟨a, by simp [t0, t1]⟩
    · exact ⟨a, by simp [t1]⟩
    · exact ⟨a, by simp [t1, t2]⟩
    · exact ⟨d, by simp [t1, t3]⟩
    · exact ⟨e, by simp [t1, t4]⟩
    · exact ⟨a, by simp [t0, t2]⟩
    · exact ⟨a, by simp [t1, t2]⟩
    · exact ⟨a, by simp [t2]⟩
    · exact ⟨f, by simp [t2, t3]⟩
    · exact ⟨g, by simp [t2, t4]⟩
    · exact ⟨b, by simp [t0, t3]⟩
    · exact ⟨d, by simp [t1, t3]⟩
    · exact ⟨f, by simp [t2, t3]⟩
    · exact ⟨b, by simp [t3]⟩
    · exact ⟨b, by simp [t3, t4]⟩
    · exact ⟨b, by simp [t0, t4]⟩
    · exact ⟨e, by simp [t1, t4]⟩
    · exact ⟨g, by simp [t2, t4]⟩
    · exact ⟨b, by simp [t3, t4]⟩
    · exact ⟨b, by simp [t4]⟩
  let R := T \ F
  have hR_le4 : R.card ≤ 4 := by rw [card_sdiff_of_subset hFsub, hF5]; omega
  by_cases hex6 : ∃ r ∈ R, ∀ u ∈ F, (r ∩ u).Nonempty
  · right
    obtain ⟨r, hr, hhit⟩ := hex6
    refine ⟨insert r F, insert_subset (mem_sdiff.mp hr).1 hFsub,
      by rw [card_insert_of_notMem (mem_sdiff.mp hr).2, hF5], fun u hu v hv => ?_⟩
    simp only [mem_insert] at hu hv
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · rw [inter_self]; exact card_pos.mp (by rw [h3 _ (mem_sdiff.mp hr).1]; omega)
    · exact hhit v hv
    · rw [inter_comm]; exact hhit u hu
    · exact hFcl u hu v hv
  push Not at hex6
  have hr_no_pair : ∀ r ∈ R, ∀ {u v : Point} {ft : Block}, ft ∈ F → u ≠ v → u ∈ ft → v ∈ ft → ¬ (u ∈ r ∧ v ∈ r) := by
    intro r hr u v ft hft huv hu hv ⟨hur, hvr⟩
    exact (mem_sdiff.mp hr).2 (pair_eq_block hlin huv (mem_sdiff.mp hr).1 (hFsub hft) hur hvr hu hv ▸ hft)
  have hr_not_cdg : ∀ r ∈ R, ¬ (c ∈ r ∧ d ∈ r ∧ g ∈ r) := by
    intro r hr ⟨hc, hd, hg⟩
    obtain ⟨u, hu, hemp⟩ := hex6 r hr
    simp only [F, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨c, mem_inter.mpr ⟨hc, by simp [t0]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨d, mem_inter.mpr ⟨hd, by simp [t1]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨g, mem_inter.mpr ⟨hg, by simp [t2]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨d, mem_inter.mpr ⟨hd, by simp [t3]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨g, mem_inter.mpr ⟨hg, by simp [t4]⟩⟩
  have hr_not_cef : ∀ r ∈ R, ¬ (c ∈ r ∧ e ∈ r ∧ f ∈ r) := by
    intro r hr ⟨hc, he, hf⟩
    obtain ⟨u, hu, hemp⟩ := hex6 r hr
    simp only [F, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨c, mem_inter.mpr ⟨hc, by simp [t0]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨e, mem_inter.mpr ⟨he, by simp [t1]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨f, mem_inter.mpr ⟨hf, by simp [t2]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨f, mem_inter.mpr ⟨hf, by simp [t3]⟩⟩
    · exact (not_nonempty_iff_eq_empty.mpr hemp) ⟨e, mem_inter.mpr ⟨he, by simp [t4]⟩⟩
  let B1 := R.filter fun r => (d ∈ r ∧ g ∈ r) ∨ (e ∈ r ∧ f ∈ r)
  let N' (r : Block) : Space := F'.filter fun ft => Disjoint r ft
  have disj_triple : ∀ {r : Block} {x y z : Point}, x ∉ r → y ∉ r → z ∉ r → Disjoint r {x, y, z} := by
    intro r x y z hx hy hz; rw [disjoint_left]; intro w hwr hwt
    simp only [mem_insert, mem_singleton] at hwt; rcases hwt with rfl | rfl | rfl; exact hx hwr; exact hy hwr; exact hz hwr
  have hN'_ge2 : ∀ r ∈ R \ B1, 2 ≤ (N' r).card := by
    intro r hr
    have hrR : r ∈ R := (mem_sdiff.mp hr).1
    have hnotB1 : ¬ ((d ∈ r ∧ g ∈ r) ∨ (e ∈ r ∧ f ∈ r)) := fun h => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨hrR, h⟩)
    by_cases ha : a ∈ r
    · have hnb : b ∉ r := fun h => hr_no_pair r hrR (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨ha, h⟩
      have hnd' : d ∉ r := fun h => hr_no_pair r hrR (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1]) ⟨ha, h⟩
      have hne' : e ∉ r := fun h => hr_no_pair r hrR (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1]) ⟨ha, h⟩
      have hnf : f ∉ r := fun h => hr_no_pair r hrR (ft := t2) (by simp [F]) haf (by simp [t2]) (by simp [t2]) ⟨ha, h⟩
      have hng : g ∉ r := fun h => hr_no_pair r hrR (ft := t2) (by simp [F]) hag (by simp [t2]) (by simp [t2]) ⟨ha, h⟩
      exact (card_pair ht34).symm.trans_le (card_le_card fun u hu => by
        simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
        · exact mem_filter.mpr ⟨by simp [F'], disj_triple hnb hnd' hnf⟩
        · exact mem_filter.mpr ⟨by simp [F'], disj_triple hnb hne' hng⟩)
    · by_cases hb : b ∈ r
      · have hnd' : d ∉ r := fun h => hr_no_pair r hrR (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3]) ⟨hb, h⟩
        have hne' : e ∉ r := fun h => hr_no_pair r hrR (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4]) ⟨hb, h⟩
        have hnf : f ∉ r := fun h => hr_no_pair r hrR (ft := t3) (by simp [F]) hbf (by simp [t3]) (by simp [t3]) ⟨hb, h⟩
        have hng : g ∉ r := fun h => hr_no_pair r hrR (ft := t4) (by simp [F]) hbg (by simp [t4]) (by simp [t4]) ⟨hb, h⟩
        exact (card_pair ht12).symm.trans_le (card_le_card fun u hu => by
          simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
          · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha hnd' hne'⟩
          · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha hnf hng⟩)
      · have h1 := hr_no_pair r hrR (ft := t1) (by simp [F]) hde (by simp [t1]) (by simp [t1])
        have h2 := hr_no_pair r hrR (ft := t2) (by simp [F]) hfg (by simp [t2]) (by simp [t2])
        have h3' := hr_no_pair r hrR (ft := t3) (by simp [F]) hdf (by simp [t3]) (by simp [t3])
        have h4' := hr_no_pair r hrR (ft := t4) (by simp [F]) heg (by simp [t4]) (by simp [t4])
        by_cases hd : d ∈ r
        · exact (card_pair ht24).symm.trans_le (card_le_card fun u hu => by
            simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
            · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha (fun h => h3' ⟨hd, h⟩) (fun h => hnotB1 (Or.inl ⟨hd, h⟩))⟩
            · exact mem_filter.mpr ⟨by simp [F'], disj_triple hb (fun h => h1 ⟨hd, h⟩) (fun h => hnotB1 (Or.inl ⟨hd, h⟩))⟩)
        · by_cases he : e ∈ r
          · exact (card_pair ht23).symm.trans_le (card_le_card fun u hu => by
              simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
              · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha (fun h => hnotB1 (Or.inr ⟨he, h⟩)) (fun h => h4' ⟨he, h⟩)⟩
              · exact mem_filter.mpr ⟨by simp [F'], disj_triple hb hd (fun h => hnotB1 (Or.inr ⟨he, h⟩))⟩)
          · by_cases hf : f ∈ r
            · exact (card_pair ht14).symm.trans_le (card_le_card fun u hu => by
                simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
                · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha hd he⟩
                · exact mem_filter.mpr ⟨by simp [F'], disj_triple hb he (fun h => h2 ⟨hf, h⟩)⟩)
            · exact (card_pair ht13).symm.trans_le (card_le_card fun u hu => by
                simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl
                · exact mem_filter.mpr ⟨by simp [F'], disj_triple ha hd he⟩
                · exact mem_filter.mpr ⟨by simp [F'], disj_triple hb hd hf⟩)
  by_cases hboth : (∃ r1 ∈ R, d ∈ r1 ∧ g ∈ r1) ∧ (∃ r2 ∈ R, e ∈ r2 ∧ f ∈ r2)
  · obtain ⟨⟨r1, hr1, hd1, hg1⟩, ⟨r2, hr2, he2, hf2⟩⟩ := hboth
    have hr1T := (mem_sdiff.mp hr1).1; have hr2T := (mem_sdiff.mp hr2).1
    have hr12_ne : r1 ≠ r2 := fun h => by
      subst h; exact hr_no_pair r1 hr1 (ft := t1) (by simp [F]) hde (by simp [t1]) (by simp [t1]) ⟨hd1, he2⟩
    have hr1_disj0 : Disjoint r1 t0 := disj_triple
      (fun h => hr_no_pair r1 hr1 (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1]) ⟨h, hd1⟩)
      (fun h => hr_no_pair r1 hr1 (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3]) ⟨h, hd1⟩)
      (fun h => hr_not_cdg r1 hr1 ⟨h, hd1, hg1⟩)
    have hr2_disj0 : Disjoint r2 t0 := disj_triple
      (fun h => hr_no_pair r2 hr2 (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1]) ⟨h, he2⟩)
      (fun h => hr_no_pair r2 hr2 (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4]) ⟨h, he2⟩)
      (fun h => hr_not_cef r2 hr2 ⟨h, he2, hf2⟩)
    by_cases hmeet12 : (r1 ∩ r2).Nonempty
    · right
      refine ⟨insert r1 (insert r2 F'), insert_subset hr1T (insert_subset hr2T (by intro u hu; exact hFsub (mem_insert_of_mem hu))), ?_, ?_⟩
      · have hr1n : r1 ∉ insert r2 F' := by simp only [mem_insert, not_or]; exact ⟨hr12_ne, fun h => (mem_sdiff.mp hr1).2 (mem_insert_of_mem h)⟩
        have hr2n : r2 ∉ F' := fun h => (mem_sdiff.mp hr2).2 (mem_insert_of_mem h)
        rw [card_insert_of_notMem hr1n, card_insert_of_notMem hr2n, hF'4]
      · intro u hu v hv; simp only [mem_insert] at hu hv
        have hr1_hit : ∀ w ∈ F', (r1 ∩ w).Nonempty := fun w hw => by
          simp only [F', mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact ⟨d, mem_inter.mpr ⟨hd1, by simp [t1]⟩⟩
          · exact ⟨g, mem_inter.mpr ⟨hg1, by simp [t2]⟩⟩
          · exact ⟨d, mem_inter.mpr ⟨hd1, by simp [t3]⟩⟩
          · exact ⟨g, mem_inter.mpr ⟨hg1, by simp [t4]⟩⟩
        have hr2_hit : ∀ w ∈ F', (r2 ∩ w).Nonempty := fun w hw => by
          simp only [F', mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl | rfl
          · exact ⟨e, mem_inter.mpr ⟨he2, by simp [t1]⟩⟩
          · exact ⟨f, mem_inter.mpr ⟨hf2, by simp [t2]⟩⟩
          · exact ⟨f, mem_inter.mpr ⟨hf2, by simp [t3]⟩⟩
          · exact ⟨e, mem_inter.mpr ⟨he2, by simp [t4]⟩⟩
        rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
        · rw [inter_self]; exact card_pos.mp (by rw [h3 _ hr1T]; omega)
        · exact hmeet12
        · exact hr1_hit v hv
        · rw [inter_comm]; exact hmeet12
        · rw [inter_self]; exact card_pos.mp (by rw [h3 _ hr2T]; omega)
        · exact hr2_hit v hv
        · rw [inter_comm]; exact hr1_hit u hu
        · rw [inter_comm]; exact hr2_hit u hu
        · exact hFcl u (mem_insert_of_mem hu) v (mem_insert_of_mem hv)
    · left
      have hdisj12 : Disjoint r1 r2 := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hmeet12)
      let R' := R \ {r1, r2}
      have hR'sub : R' ⊆ R \ B1 := by
        intro r hr; obtain ⟨hrR, hrnot⟩ := mem_sdiff.mp hr
        refine mem_sdiff.mpr ⟨hrR, fun hrB1 => ?_⟩
        rcases (mem_filter.mp hrB1).2 with ⟨hd, hg⟩ | ⟨he, hf⟩
        · exact hrnot (by simp [pair_eq_block hlin hdg (mem_sdiff.mp hrR).1 hr1T hd hg hd1 hg1])
        · exact hrnot (by simp [pair_eq_block hlin hef (mem_sdiff.mp hrR).1 hr2T he hf he2 hf2])
      have hR'le2 : R'.card ≤ 2 := by
        rw [card_sdiff_of_subset (by intro u hu; simp only [mem_insert, mem_singleton] at hu; rcases hu with rfl | rfl <;> assumption),
            card_pair hr12_ne]; omega
      have hhall' : ∀ A : Finset ↑R', A.card ≤ (A.biUnion fun r => N' r.1).card := fun A => by
        by_cases hE : A = ∅
        · simp [hE]
        · obtain ⟨r0, hr0⟩ := nonempty_iff_ne_empty.mpr hE
          have hA_le2 : A.card ≤ 2 := by have := card_le_univ A; rw [Fintype.card_coe] at this; omega
          exact hA_le2.trans ((hN'_ge2 r0.1 (hR'sub r0.2)).trans (card_le_card (subset_biUnion_of_mem (fun r : ↑R' => N' r.1) hr0)))
      obtain ⟨gM, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : ↑R' => N' r.1)).mp hhall'
      exact five_col_of_star_pair_plus_match hFsub hF5 hr1 hr2 (mem_insert_self t0 _) hdisj12 hr1_disj0 hr2_disj0
        (fun r => ⟨gM r, hF'eq ▸ (mem_filter.mp (hgmem r)).1⟩)
        (fun x y h => hginj (by simpa using congrArg Subtype.val h))
        (fun r => (mem_filter.mp (hgmem r)).2)
  left
  have hdeg_R_le2 : ∀ x : Point, (F.filter fun t => x ∈ t).card = 3 → (R.filter fun r => x ∈ r).card ≤ 2 := by
    intro x hdegF3
    have hdisj : Disjoint (F.filter fun t => x ∈ t) (R.filter fun r => x ∈ r) := by
      rw [disjoint_left]; intro t h1 h2; exact (mem_sdiff.mp (mem_filter.mp h2).1).2 (mem_filter.mp h1).1
    have hsub : (F.filter fun t => x ∈ t) ∪ (R.filter fun r => x ∈ r) ⊆ T.filter fun t => x ∈ t :=
      union_subset (filter_subset_filter _ hFsub) (filter_subset_filter _ sdiff_subset)
    have h5 := deg_le_five_of_linear hlin h3 x
    have hle := card_le_card hsub; rw [card_union_of_disjoint hdisj, hdegF3] at hle
    change 3 + (R.filter fun r => x ∈ r).card ≤ deg T x at hle; omega
  have hdegF_a : (F.filter fun t => a ∈ t).card = 3 := by
    have heq : F.filter (fun t => a ∈ t) = {t0, t1, t2} := by
      ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl, hat⟩; exact Or.inl rfl; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl); exfalso; simp only [t3, mem_insert, mem_singleton] at hat; rcases hat with h|h|h; exact hab h; exact had h; exact haf h; exfalso; simp only [t4, mem_insert, mem_singleton] at hat; rcases hat with h|h|h; exact hab h; exact hae h; exact hag h,
             by rintro (rfl | rfl | rfl) <;> simp [t0, t1, t2]⟩
    rw [heq, card_insert_of_notMem (by simp [ht01, ht02]), card_pair ht12]
  have hdegF_b : (F.filter fun t => b ∈ t).card = 3 := by
    have heq : F.filter (fun t => b ∈ t) = {t0, t3, t4} := by
      ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
      exact ⟨by rintro ⟨rfl | rfl | rfl | rfl | rfl, hbt⟩; exact Or.inl rfl; exfalso; simp only [t1, mem_insert, mem_singleton] at hbt; rcases hbt with h|h|h; exact hab h.symm; exact hbd h; exact hbe h; exfalso; simp only [t2, mem_insert, mem_singleton] at hbt; rcases hbt with h|h|h; exact hab h.symm; exact hbf h; exact hbg h; exact Or.inr (Or.inl rfl); exact Or.inr (Or.inr rfl),
             by rintro (rfl | rfl | rfl) <;> simp [t0, t3, t4]⟩
    rw [heq, card_insert_of_notMem (by simp [ht03, ht04]), card_pair ht34]
  have hdeg_RB1_a : ((R \ B1).filter fun r => a ∈ r).card ≤ 2 := (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg_R_le2 a hdegF_a)
  have hdeg_RB1_b : ((R \ B1).filter fun r => b ∈ r).card ≤ 2 := (card_le_card (filter_subset_filter _ sdiff_subset)).trans (hdeg_R_le2 b hdegF_b)
  have hdeg_RB1_d : ((R \ B1).filter fun r => d ∈ r).card ≤ 2 :=
    fano2_deg_defg hlin h3 hW11 hFsub rfl (mem_biUnion.mpr ⟨t2, ht2T, by simp [t2]⟩)
      (by have heq : F.filter (fun t => d ∈ t) = {t1, t3} := by
            ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
            exact ⟨by rintro ⟨rfl|rfl|rfl|rfl|rfl, h⟩; exfalso; simp only [t0, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact had h.symm; exact hbd h.symm; exact hcd h.symm; exact Or.inl rfl; exfalso; simp only [t2, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact had h.symm; exact hdf h; exact hdg h; exact Or.inr rfl; exfalso; simp only [t4, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hbd h.symm; exact hde h; exact hdg h,
                   by rintro (rfl | rfl) <;> simp [t1, t3]⟩
          rw [heq, card_pair ht13])
      (by intro t ht hd hg; simp only [F, mem_insert, mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl|rfl
          · simp only [t0, mem_insert, mem_singleton] at hd; rcases hd with h|h|h; exact had h.symm; exact hbd h.symm; exact hcd h.symm
          · simp only [t1, mem_insert, mem_singleton] at hg; rcases hg with h|h|h; exact hag h.symm; exact hdg h.symm; exact heg h.symm
          · simp only [t2, mem_insert, mem_singleton] at hd; rcases hd with h|h|h; exact had h.symm; exact hdf h; exact hdg h
          · simp only [t3, mem_insert, mem_singleton] at hg; rcases hg with h|h|h; exact hbg h.symm; exact hdg h.symm; exact hfg h.symm
          · simp only [t4, mem_insert, mem_singleton] at hd; rcases hd with h|h|h; exact hbd h.symm; exact hde h; exact hdg h)
      (fun r hr hd hg => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, Or.inl ⟨hd, hg⟩⟩))
  have hdeg_RB1_e : ((R \ B1).filter fun r => e ∈ r).card ≤ 2 :=
    fano2_deg_defg hlin h3 hW11 hFsub rfl (mem_biUnion.mpr ⟨t2, ht2T, by simp [t2]⟩)
      (by have heq : F.filter (fun t => e ∈ t) = {t1, t4} := by
            ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
            exact ⟨by rintro ⟨rfl|rfl|rfl|rfl|rfl, h⟩; exfalso; simp only [t0, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hae h.symm; exact hbe h.symm; exact hce h.symm; exact Or.inl rfl; exfalso; simp only [t2, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hae h.symm; exact hef h; exact heg h; exfalso; simp only [t3, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hbe h.symm; exact hde h.symm; exact hef h; exact Or.inr rfl,
                   by rintro (rfl | rfl) <;> simp [t1, t4]⟩
          rw [heq, card_pair ht14])
      (by intro t ht he hf; simp only [F, mem_insert, mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl|rfl
          · simp only [t0, mem_insert, mem_singleton] at he; rcases he with h|h|h; exact hae h.symm; exact hbe h.symm; exact hce h.symm
          · simp only [t1, mem_insert, mem_singleton] at hf; rcases hf with h|h|h; exact haf h.symm; exact hdf h.symm; exact hef h.symm
          · simp only [t2, mem_insert, mem_singleton] at he; rcases he with h|h|h; exact hae h.symm; exact hef h; exact heg h
          · simp only [t3, mem_insert, mem_singleton] at he; rcases he with h|h|h; exact hbe h.symm; exact hde h.symm; exact hef h
          · simp only [t4, mem_insert, mem_singleton] at hf; rcases hf with h|h|h; exact hbf h.symm; exact hef h.symm; exact hfg h)
      (fun r hr he hf => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, Or.inr ⟨he, hf⟩⟩))
  have hdeg_RB1_f : ((R \ B1).filter fun r => f ∈ r).card ≤ 2 :=
    fano2_deg_defg hlin h3 hW11 hFsub rfl (mem_biUnion.mpr ⟨t1, ht1T, by simp [t1]⟩)
      (by have heq : F.filter (fun t => f ∈ t) = {t2, t3} := by
            ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
            exact ⟨by rintro ⟨rfl|rfl|rfl|rfl|rfl, h⟩; exfalso; simp only [t0, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact haf h.symm; exact hbf h.symm; exact hcf h.symm; exfalso; simp only [t1, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact haf h.symm; exact hdf h.symm; exact hef h.symm; exact Or.inl rfl; exact Or.inr rfl; exfalso; simp only [t4, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hbf h.symm; exact hef h.symm; exact hfg h,
                   by rintro (rfl | rfl) <;> simp [t2, t3]⟩
          rw [heq, card_pair ht23])
      (by intro t ht hf he; simp only [F, mem_insert, mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl|rfl
          · simp only [t0, mem_insert, mem_singleton] at hf; rcases hf with h|h|h; exact haf h.symm; exact hbf h.symm; exact hcf h.symm
          · simp only [t1, mem_insert, mem_singleton] at hf; rcases hf with h|h|h; exact haf h.symm; exact hdf h.symm; exact hef h.symm
          · simp only [t2, mem_insert, mem_singleton] at he; rcases he with h|h|h; exact hae h.symm; exact hef h; exact heg h
          · simp only [t3, mem_insert, mem_singleton] at he; rcases he with h|h|h; exact hbe h.symm; exact hde h.symm; exact hef h
          · simp only [t4, mem_insert, mem_singleton] at hf; rcases hf with h|h|h; exact hbf h.symm; exact hef h.symm; exact hfg h)
      (fun r hr hf he => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, Or.inr ⟨he, hf⟩⟩))
  have hdeg_RB1_g : ((R \ B1).filter fun r => g ∈ r).card ≤ 2 :=
    fano2_deg_defg hlin h3 hW11 hFsub rfl (mem_biUnion.mpr ⟨t1, ht1T, by simp [t1]⟩)
      (by have heq : F.filter (fun t => g ∈ t) = {t2, t4} := by
            ext t; simp only [F, mem_filter, mem_insert, mem_singleton]
            exact ⟨by rintro ⟨rfl|rfl|rfl|rfl|rfl, h⟩; exfalso; simp only [t0, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hag h.symm; exact hbg h.symm; exact hcg h.symm; exfalso; simp only [t1, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hag h.symm; exact hdg h.symm; exact heg h.symm; exact Or.inl rfl; exfalso; simp only [t3, mem_insert, mem_singleton] at h; rcases h with h|h|h; exact hbg h.symm; exact hdg h.symm; exact hfg h.symm; exact Or.inr rfl,
                   by rintro (rfl | rfl) <;> simp [t2, t4]⟩
          rw [heq, card_pair ht24])
      (by intro t ht hg hd; simp only [F, mem_insert, mem_singleton] at ht; rcases ht with rfl|rfl|rfl|rfl|rfl
          · simp only [t0, mem_insert, mem_singleton] at hg; rcases hg with h|h|h; exact hag h.symm; exact hbg h.symm; exact hcg h.symm
          · simp only [t1, mem_insert, mem_singleton] at hg; rcases hg with h|h|h; exact hag h.symm; exact hdg h.symm; exact heg h.symm
          · simp only [t2, mem_insert, mem_singleton] at hd; rcases hd with h|h|h; exact had h.symm; exact hdf h; exact hdg h
          · simp only [t3, mem_insert, mem_singleton] at hg; rcases hg with h|h|h; exact hbg h.symm; exact hdg h.symm; exact hfg h.symm
          · simp only [t4, mem_insert, mem_singleton] at hd; rcases hd with h|h|h; exact hbd h.symm; exact hde h; exact hdg h)
      (fun r hr hg hd => (mem_sdiff.mp hr).2 (mem_filter.mpr ⟨(mem_sdiff.mp hr).1, Or.inl ⟨hd, hg⟩⟩))
  have hno3_in_2 : ∀ A ⊆ R \ B1, A.card = 3 → ¬ (A.biUnion N').card ≤ 2 := by
    intro A hAsub hA3 hNA2
    have hH2 : 2 ≤ (F' \ A.biUnion N').card := by
      have hsubN : A.biUnion N' ⊆ F' := biUnion_subset.mpr fun _ _ => filter_subset _ _
      rw [card_sdiff_of_subset hsubN, hF'4]; omega
    obtain ⟨H2, hH2sub, hH2card⟩ := exists_subset_card_eq hH2
    obtain ⟨f1, f2, hf12, hH2eq⟩ := card_eq_two.mp hH2card
    have hf1H : f1 ∈ F' \ A.biUnion N' := hH2sub (hH2eq ▸ mem_insert_self f1 {f2})
    have hf2H : f2 ∈ F' \ A.biUnion N' := hH2sub (hH2eq ▸ mem_insert_of_mem (mem_singleton_self f2))
    have hf1F' := (mem_sdiff.mp hf1H).1; have hf2F' := (mem_sdiff.mp hf2H).1
    have hhit : ∀ r ∈ A, (r ∩ f1).Nonempty ∧ (r ∩ f2).Nonempty := fun r hr =>
      ⟨by by_contra hnot; exact (mem_sdiff.mp hf1H).2 (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hf1F', disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩⟩),
       by by_contra hnot; exact (mem_sdiff.mp hf2H).2 (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hf2F', disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩⟩)⟩
    have hit_pair : ∀ x : Point, ((R \ B1).filter fun r => x ∈ r).card ≤ 2 → (∀ r ∈ A, x ∈ r) → False := fun x hle hall => by
      have := card_le_card (fun r hr => mem_filter.mpr ⟨hAsub hr, hall r hr⟩ : A ⊆ (R \ B1).filter fun r => x ∈ r); omega
    have hchk : ∀ r ∈ A, ∀ {u1 u2 u3 v1 v2 v3 : Point}, f1 = {u1, u2, u3} → f2 = {v1, v2, v3} →
        (u1 ∈ r ∨ u2 ∈ r ∨ u3 ∈ r) ∧ (v1 ∈ r ∨ v2 ∈ r ∨ v3 ∈ r) := by
      intro r hr u1 u2 u3 v1 v2 v3 h1 h2
      obtain ⟨⟨w1, hw1⟩, ⟨w2, hw2⟩⟩ := hhit r hr
      have h1m := (mem_inter.mp hw1).2; rw [h1] at h1m; simp only [mem_insert, mem_singleton] at h1m
      have h2m := (mem_inter.mp hw2).2; rw [h2] at h2m; simp only [mem_insert, mem_singleton] at h2m
      exact ⟨by rcases h1m with rfl | rfl | rfl; exact Or.inl (mem_inter.mp hw1).1; exact Or.inr (Or.inl (mem_inter.mp hw1).1); exact Or.inr (Or.inr (mem_inter.mp hw1).1),
             by rcases h2m with rfl | rfl | rfl; exact Or.inl (mem_inter.mp hw2).1; exact Or.inr (Or.inl (mem_inter.mp hw2).1); exact Or.inr (Or.inr (mem_inter.mp hw2).1)⟩
    have hn_ab : ∀ r ∈ A, ¬ (a ∈ r ∧ b ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0])
    have hn_de : ∀ r ∈ A, ¬ (d ∈ r ∧ e ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t1) (by simp [F]) hde (by simp [t1]) (by simp [t1])
    have hn_fg : ∀ r ∈ A, ¬ (f ∈ r ∧ g ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t2) (by simp [F]) hfg (by simp [t2]) (by simp [t2])
    have hn_df : ∀ r ∈ A, ¬ (d ∈ r ∧ f ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t3) (by simp [F]) hdf (by simp [t3]) (by simp [t3])
    have hn_eg : ∀ r ∈ A, ¬ (e ∈ r ∧ g ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t4) (by simp [F]) heg (by simp [t4]) (by simp [t4])
    have hn_af : ∀ r ∈ A, ¬ (a ∈ r ∧ f ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t2) (by simp [F]) haf (by simp [t2]) (by simp [t2])
    have hn_ag : ∀ r ∈ A, ¬ (a ∈ r ∧ g ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t2) (by simp [F]) hag (by simp [t2]) (by simp [t2])
    have hn_ad : ∀ r ∈ A, ¬ (a ∈ r ∧ d ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1])
    have hn_ae : ∀ r ∈ A, ¬ (a ∈ r ∧ e ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1])
    have hn_bd : ∀ r ∈ A, ¬ (b ∈ r ∧ d ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3])
    have hn_be : ∀ r ∈ A, ¬ (b ∈ r ∧ e ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4])
    have hn_bf : ∀ r ∈ A, ¬ (b ∈ r ∧ f ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t3) (by simp [F]) hbf (by simp [t3]) (by simp [t3])
    have hn_bg : ∀ r ∈ A, ¬ (b ∈ r ∧ g ∈ r) := fun r hr => hr_no_pair r (mem_sdiff.mp (hAsub hr)).1 (ft := t4) (by simp [F]) hbg (by simp [t4]) (by simp [t4])
    have hn_dg : ∀ r ∈ A, ¬ (d ∈ r ∧ g ∈ r) := fun r hr h => (mem_sdiff.mp (hAsub hr)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hAsub hr)).1, Or.inl h⟩)
    have hn_ef : ∀ r ∈ A, ¬ (e ∈ r ∧ f ∈ r) := fun r hr h => (mem_sdiff.mp (hAsub hr)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (hAsub hr)).1, Or.inr h⟩)
    simp only [F', mem_insert, mem_singleton] at hf1F' hf2F'
    rcases hf1F' with rfl | rfl | rfl | rfl <;> rcases hf2F' with rfl | rfl | rfl | rfl
    · exact absurd rfl hf12
    · exact hit_pair a hdeg_RB1_a fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact h1; exact h1; exact h1; exact h2; exact absurd ⟨h1,h2⟩ (hn_df r hr); exact absurd ⟨h1,h2⟩ (hn_dg r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_ef r hr); exact absurd ⟨h1,h2⟩ (hn_eg r hr)
    · exact hit_pair d hdeg_RB1_d fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h1,h2⟩ (hn_ab r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_af r hr); exact h1; exact h1; exact h1; exact absurd ⟨h2,h1⟩ (hn_be r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_ef r hr)
    · exact hit_pair e hdeg_RB1_e fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h1,h2⟩ (hn_ab r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_ag r hr); exact absurd ⟨h2,h1⟩ (hn_bd r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_dg r hr); exact h1; exact h1; exact h1
    · exact hit_pair a hdeg_RB1_a fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact h1; exact h1; exact h1; exact h2; exact absurd ⟨h2,h1⟩ (hn_df r hr); exact absurd ⟨h2,h1⟩ (hn_ef r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_dg r hr); exact absurd ⟨h2,h1⟩ (hn_eg r hr)
    · exact absurd rfl hf12
    · exact hit_pair f hdeg_RB1_f fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h1,h2⟩ (hn_ab r hr); exact absurd ⟨h1,h2⟩ (hn_ad r hr); exact h2; exact h1; exact h1; exact h1; exact absurd ⟨h2,h1⟩ (hn_bg r hr); exact absurd ⟨h2,h1⟩ (hn_dg r hr); exact h2
    · exact hit_pair g hdeg_RB1_g fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h1,h2⟩ (hn_ab r hr); exact absurd ⟨h1,h2⟩ (hn_ae r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_bf r hr); exact absurd ⟨h2,h1⟩ (hn_ef r hr); exact h2; exact h1; exact h1; exact h1
    · exact hit_pair d hdeg_RB1_d fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h2,h1⟩ (hn_ab r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_be r hr); exact h1; exact h1; exact h1; exact absurd ⟨h2,h1⟩ (hn_af r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_ef r hr)
    · exact hit_pair f hdeg_RB1_f fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h2,h1⟩ (hn_ab r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_bg r hr); exact absurd ⟨h2,h1⟩ (hn_ad r hr); exact h2; exact absurd ⟨h1,h2⟩ (hn_dg r hr); exact h1; exact h1; exact h1
    · exact absurd rfl hf12
    · exact hit_pair b hdeg_RB1_b fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact h1; exact h1; exact h1; exact h2; exact absurd ⟨h1,h2⟩ (hn_de r hr); exact absurd ⟨h1,h2⟩ (hn_dg r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_ef r hr); exact absurd ⟨h1,h2⟩ (hn_fg r hr)
    · exact hit_pair e hdeg_RB1_e fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h2,h1⟩ (hn_ab r hr); exact absurd ⟨h1,h2⟩ (hn_bd r hr); exact h2; exact h1; exact h1; exact h1; exact absurd ⟨h2,h1⟩ (hn_ag r hr); exact absurd ⟨h2,h1⟩ (hn_dg r hr); exact h2
    · exact hit_pair g hdeg_RB1_g fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact absurd ⟨h2,h1⟩ (hn_ab r hr); exact absurd ⟨h1,h2⟩ (hn_bf r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_ae r hr); exact absurd ⟨h1,h2⟩ (hn_ef r hr); exact h2; exact h1; exact h1; exact h1
    · exact hit_pair b hdeg_RB1_b fun r hr => by obtain ⟨h1|h1|h1, h2|h2|h2⟩ := hchk r hr rfl rfl; exact h1; exact h1; exact h1; exact h2; exact absurd ⟨h2,h1⟩ (hn_de r hr); exact absurd ⟨h1,h2⟩ (hn_ef r hr); exact h2; exact absurd ⟨h2,h1⟩ (hn_dg r hr); exact absurd ⟨h2,h1⟩ (hn_fg r hr)
    · exact absurd rfl hf12
  have hall_le3 : ∀ S0 : Space, S0 ⊆ R \ B1 → S0.card ≤ 3 →
      ∃ fM : ↑S0 → ↑F', Function.Injective fM ∧ ∀ r, Disjoint r.1 (fM r).1 := by
    intro S0 hS0sub hS0le3
    have hhall' : ∀ A : Finset ↑S0, A.card ≤ (A.biUnion fun r => N' r.1).card := fun A => by
      let A' : Space := A.image Subtype.val
      have hA'card : A'.card = A.card := card_image_of_injective _ Subtype.val_injective
      have hA'sub : A' ⊆ R \ B1 := fun r hr => by obtain ⟨x, _, rfl⟩ := mem_image.mp hr; exact hS0sub x.2
      have hA'eq : A'.biUnion N' = A.biUnion fun r => N' r.1 := by
        ext s; simp only [A', mem_biUnion, mem_image]
        exact ⟨by rintro ⟨_, ⟨r, hrm, rfl⟩, hs⟩; exact ⟨r, hrm, hs⟩,
               by rintro ⟨r, hrm, hs⟩; exact ⟨r.1, ⟨r, hrm, rfl⟩, hs⟩⟩
      rw [← hA'card, ← hA'eq]
      by_cases h0 : A' = ∅
      · simp [h0]
      · by_cases hle2 : A'.card ≤ 2
        · obtain ⟨r0, hr0⟩ := nonempty_iff_ne_empty.mpr h0
          exact hle2.trans ((hN'_ge2 r0 (hA'sub hr0)).trans (card_le_card (subset_biUnion_of_mem N' hr0)))
        · have hA'3 : A'.card = 3 := by have := card_le_univ A; rw [Fintype.card_coe] at this; omega
          have := hno3_in_2 A' hA'sub hA'3; omega
    obtain ⟨gM, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : ↑S0 => N' r.1)).mp hhall'
    exact ⟨fun r => ⟨gM r, (mem_filter.mp (hgmem r)).1⟩,
      fun x y h => hginj (by simpa using congrArg Subtype.val h),
      fun r => (mem_filter.mp (hgmem r)).2⟩
  have hB1_disj0 : ∀ r ∈ B1, Disjoint r t0 := fun r hr => by
    have hrR := (mem_filter.mp hr).1
    rcases (mem_filter.mp hr).2 with ⟨hd, hg⟩ | ⟨he, hf⟩
    · exact disj_triple (fun h => hr_no_pair r hrR (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1]) ⟨h, hd⟩)
        (fun h => hr_no_pair r hrR (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3]) ⟨h, hd⟩)
        (fun h => hr_not_cdg r hrR ⟨h, hd, hg⟩)
    · exact disj_triple (fun h => hr_no_pair r hrR (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1]) ⟨h, he⟩)
        (fun h => hr_no_pair r hrR (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4]) ⟨h, he⟩)
        (fun h => hr_not_cef r hrR ⟨h, he, hf⟩)
  have hB1_le1 : B1.card ≤ 1 := by
    by_contra hgt; push Not at hgt
    obtain ⟨r1, hr1, r2, hr2, hr12⟩ := one_lt_card.mp hgt
    have hr1R := (mem_filter.mp hr1).1; have hr2R := (mem_filter.mp hr2).1
    rcases (mem_filter.mp hr1).2 with h1 | h1 <;> rcases (mem_filter.mp hr2).2 with h2 | h2
    · exact hr12 (pair_eq_block hlin hdg (mem_sdiff.mp hr1R).1 (mem_sdiff.mp hr2R).1 h1.1 h1.2 h2.1 h2.2)
    · exact hboth ⟨⟨r1, hr1R, h1⟩, ⟨r2, hr2R, h2⟩⟩
    · exact hboth ⟨⟨r2, hr2R, h2⟩, ⟨r1, hr1R, h1⟩⟩
    · exact hr12 (pair_eq_block hlin hef (mem_sdiff.mp hr1R).1 (mem_sdiff.mp hr2R).1 h1.1 h1.2 h2.1 h2.2)
  by_cases hex_d0 : ∃ r0 ∈ R, Disjoint r0 t0
  · obtain ⟨r0, hr0R, hr0_d0, hRer_sub⟩ : ∃ r0 ∈ R, Disjoint r0 t0 ∧ R.erase r0 ⊆ R \ B1 := by
      by_cases hB1ne : B1.Nonempty
      · obtain ⟨r0, hr0⟩ := hB1ne
        have hB1eq : B1 = {r0} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr hr0) (by simpa using hB1_le1)).symm
        exact ⟨r0, (mem_filter.mp hr0).1, hB1_disj0 r0 hr0, fun r hr =>
          mem_sdiff.mpr ⟨mem_of_mem_erase hr, by rw [hB1eq, mem_singleton]; exact (mem_erase.mp hr).1⟩⟩
      · obtain ⟨r0, hr0R, hr0d⟩ := hex_d0
        exact ⟨r0, hr0R, hr0d, fun r hr => mem_sdiff.mpr ⟨mem_of_mem_erase hr, fun h => hB1ne ⟨r, h⟩⟩⟩
    have hcard_er : (R.erase r0).card ≤ 3 := by rw [card_erase_of_mem hr0R]; omega
    obtain ⟨fM, hfinj, hfdisj⟩ := hall_le3 (R.erase r0) hRer_sub hcard_er
    refine five_col_of_star_matching hFsub hF5
      (fun r => if h : r.1 = r0 then ⟨t0, mem_insert_self t0 _⟩
                else ⟨(fM ⟨r.1, mem_erase.mpr ⟨h, r.2⟩⟩).1, mem_insert_of_mem (fM _).2⟩) ?_ ?_
    · intro x y hxy
      by_cases hx : x.1 = r0 <;> by_cases hy : y.1 = r0
      · exact Subtype.ext (hx.trans hy.symm)
      · simp only [dif_pos hx, dif_neg hy] at hxy
        have hm := (fM ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).2
        have hval : t0 = (fM ⟨y.1, mem_erase.mpr ⟨hy, y.2⟩⟩).1 := by simpa using congrArg Subtype.val hxy
        rw [← hval] at hm; simp only [F', mem_insert, mem_singleton] at hm
        rcases hm with h|h|h|h; exact absurd h ht01; exact absurd h ht02; exact absurd h ht03; exact absurd h ht04
      · simp only [dif_neg hx, dif_pos hy] at hxy
        have hm := (fM ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).2
        have hval : (fM ⟨x.1, mem_erase.mpr ⟨hx, x.2⟩⟩).1 = t0 := by simpa using congrArg Subtype.val hxy
        rw [hval] at hm; simp only [F', mem_insert, mem_singleton] at hm
        rcases hm with h|h|h|h; exact absurd h ht01; exact absurd h ht02; exact absurd h ht03; exact absurd h ht04
      · simp only [dif_neg hx, dif_neg hy] at hxy
        have hval := hfinj (Subtype.ext (by simpa using congrArg Subtype.val hxy))
        exact Subtype.ext (by simpa using congrArg Subtype.val hval)
    · intro r; by_cases hr : r.1 = r0
      · simp only [dif_pos hr]; exact hr ▸ hr0_d0
      · simp only [dif_neg hr]; exact hfdisj ⟨r.1, mem_erase.mpr ⟨hr, r.2⟩⟩
  · have hB1_emp : B1 = ∅ := by
      by_contra hne; obtain ⟨r, hr⟩ := nonempty_iff_ne_empty.mpr hne
      exact hex_d0 ⟨r, (mem_filter.mp hr).1, hB1_disj0 r hr⟩
    have hRB1_eq : R \ B1 = R := by rw [hB1_emp, sdiff_empty]
    by_cases hRle3 : R.card ≤ 3
    · obtain ⟨fM, hfinj, hfdisj⟩ := hall_le3 R (by rw [hRB1_eq]) hRle3
      exact five_col_of_star_matching hFsub hF5
        (fun r => ⟨(fM r).1, mem_insert_of_mem (fM r).2⟩)
        (fun x y h => hfinj (Subtype.ext (by simpa using congrArg Subtype.val h)))
        (fun r => hfdisj r)
    · have hR4 : R.card = 4 := by omega
      by_cases hhall4 : ∀ A : Finset ↑R, A.card ≤ (A.biUnion fun r => N' r.1).card
      · obtain ⟨gM, hginj, hgmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (fun r : ↑R => N' r.1)).mp hhall4
        exact five_col_of_star_matching hFsub hF5
          (fun r => ⟨gM r, mem_insert_of_mem (mem_filter.mp (hgmem r)).1⟩)
          (fun x y h => hginj (by simpa using congrArg Subtype.val h))
          (fun r => (mem_filter.mp (hgmem r)).2)
      · push Not at hhall4
        obtain ⟨A, hAfail⟩ := hhall4
        have hA4 : A.card = 4 := by
          let A' : Space := A.image Subtype.val
          have hA'card : A'.card = A.card := card_image_of_injective _ Subtype.val_injective
          have hA'sub : A' ⊆ R \ B1 := by rw [hRB1_eq]; intro r hr; obtain ⟨x, _, rfl⟩ := mem_image.mp hr; exact x.2
          have hA'eq : A'.biUnion N' = A.biUnion fun r => N' r.1 := by
            ext s; simp only [A', mem_biUnion, mem_image]
            exact ⟨by rintro ⟨_, ⟨r, hrm, rfl⟩, hs⟩; exact ⟨r, hrm, hs⟩,
                   by rintro ⟨r, hrm, hs⟩; exact ⟨r.1, ⟨r, hrm, rfl⟩, hs⟩⟩
          have hle4 : A.card ≤ 4 := by have := card_le_univ A; rw [Fintype.card_coe] at this; omega
          by_contra hne4
          by_cases h0 : A' = ∅
          · rw [← hA'card, h0] at hAfail; simp at hAfail
          · by_cases hle2 : A'.card ≤ 2
            · obtain ⟨r0, hr0⟩ := nonempty_iff_ne_empty.mpr h0
              have := (hN'_ge2 r0 (hA'sub hr0)).trans (card_le_card (subset_biUnion_of_mem N' hr0))
              rw [hA'eq] at this; omega
            · have hA'3 : A'.card = 3 := by omega
              have := hno3_in_2 A' hA'sub hA'3; rw [hA'eq] at this; omega
        have hAuniv : A = Finset.univ := eq_of_subset_of_card_le (subset_univ _) (by rw [card_univ, Fintype.card_coe, hR4, hA4])
        have hNR_lt4 : (R.biUnion N').card < 4 := by
          have heq : R.biUnion N' = A.biUnion fun r => N' r.1 := by
            rw [hAuniv]; ext s; simp only [mem_biUnion, mem_univ, true_and]
            exact ⟨fun ⟨r, hr, hs⟩ => ⟨⟨r, hr⟩, hs⟩, fun ⟨r, hs⟩ => ⟨r.1, r.2, hs⟩⟩
          rw [heq]; omega
        obtain ⟨fstar, hfstar⟩ := card_pos.mp (by
          have hsubN : R.biUnion N' ⊆ F' := biUnion_subset.mpr fun _ _ => filter_subset _ _
          rw [card_sdiff_of_subset hsubN, hF'4]; omega : 0 < (F' \ R.biUnion N').card)
        have hfstarF' := (mem_sdiff.mp hfstar).1
        have hhitS : ∀ r ∈ R, (r ∩ fstar).Nonempty := fun r hr => by
          by_contra hnot
          exact (mem_sdiff.mp hfstar).2 (mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hfstarF', disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩⟩)
        have hhit0 : ∀ r ∈ R, (r ∩ t0).Nonempty := fun r hr => by
          by_contra hnot; exact hex_d0 ⟨r, hr, disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hnot)⟩
        have hFeq : F = insert t0 F' := rfl
        have hA_d : ∀ r ∈ R, a ∈ r → Disjoint r t3 ∧ Disjoint r t4 := fun r hr ha =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨ha, h⟩)
            (fun h => hr_no_pair r hr (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1]) ⟨ha, h⟩)
            (fun h => hr_no_pair r hr (ft := t2) (by simp [F]) haf (by simp [t2]) (by simp [t2]) ⟨ha, h⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨ha, h⟩)
            (fun h => hr_no_pair r hr (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1]) ⟨ha, h⟩)
            (fun h => hr_no_pair r hr (ft := t2) (by simp [F]) hag (by simp [t2]) (by simp [t2]) ⟨ha, h⟩)⟩
        have hB_d : ∀ r ∈ R, b ∈ r → Disjoint r t1 ∧ Disjoint r t2 := fun r hr hb =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨h, hb⟩)
            (fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3]) ⟨hb, h⟩)
            (fun h => hr_no_pair r hr (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4]) ⟨hb, h⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨h, hb⟩)
            (fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hbf (by simp [t3]) (by simp [t3]) ⟨hb, h⟩)
            (fun h => hr_no_pair r hr (ft := t4) (by simp [F]) hbg (by simp [t4]) (by simp [t4]) ⟨hb, h⟩)⟩
        have hcd_d : ∀ r ∈ R, c ∈ r → d ∈ r → Disjoint r t2 ∧ Disjoint r t4 := fun r hr hc hd =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hac (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hdf (by simp [t3]) (by simp [t3]) ⟨hd, h⟩)
            (fun h => hr_not_cdg r hr ⟨hc, hd, h⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hbc (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_no_pair r hr (ft := t1) (by simp [F]) hde (by simp [t1]) (by simp [t1]) ⟨hd, h⟩)
            (fun h => hr_not_cdg r hr ⟨hc, hd, h⟩)⟩
        have hce_d : ∀ r ∈ R, c ∈ r → e ∈ r → Disjoint r t2 ∧ Disjoint r t3 := fun r hr hc he =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hac (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_not_cef r hr ⟨hc, he, h⟩)
            (fun h => hr_no_pair r hr (ft := t4) (by simp [F]) heg (by simp [t4]) (by simp [t4]) ⟨he, h⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hbc (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_no_pair r hr (ft := t1) (by simp [F]) hde (by simp [t1]) (by simp [t1]) ⟨h, he⟩)
            (fun h => hr_not_cef r hr ⟨hc, he, h⟩)⟩
        have hcf_d : ∀ r ∈ R, c ∈ r → f ∈ r → Disjoint r t1 ∧ Disjoint r t4 := fun r hr hc hf =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hac (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hdf (by simp [t3]) (by simp [t3]) ⟨h, hf⟩)
            (fun h => hr_not_cef r hr ⟨hc, h, hf⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hbc (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_not_cef r hr ⟨hc, h, hf⟩)
            (fun h => hr_no_pair r hr (ft := t2) (by simp [F]) hfg (by simp [t2]) (by simp [t2]) ⟨hf, h⟩)⟩
        have hcg_d : ∀ r ∈ R, c ∈ r → g ∈ r → Disjoint r t1 ∧ Disjoint r t3 := fun r hr hc hg =>
          ⟨disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hac (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_not_cdg r hr ⟨hc, h, hg⟩)
            (fun h => hr_no_pair r hr (ft := t4) (by simp [F]) heg (by simp [t4]) (by simp [t4]) ⟨h, hg⟩),
           disj_triple (fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hbc (by simp [t0]) (by simp [t0]) ⟨h, hc⟩)
            (fun h => hr_not_cdg r hr ⟨hc, h, hg⟩)
            (fun h => hr_no_pair r hr (ft := t2) (by simp [F]) hfg (by simp [t2]) (by simp [t2]) ⟨h, hg⟩)⟩
        simp only [F', mem_insert, mem_singleton] at hfstarF'
        rcases hfstarF' with hfs | hfs | hfs | hfs
        · exact fano2_solve_fstar hlin h3 hFsub hF5 hFeq rfl rfl rfl hac had hcd hce hR4 hhit0 (fun r hr => by have := hhitS r hr; rwa [hfs] at this)
            (hdeg_R_le2 a hdegF_a) hA_d hcd_d hce_d
            (fun r hr hb => ⟨fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hbd (by simp [t3]) (by simp [t3]) ⟨hb, h⟩,
              fun h => hr_no_pair r hr (ft := t4) (by simp [F]) hbe (by simp [t4]) (by simp [t4]) ⟨hb, h⟩,
              fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨h, hb⟩⟩)
            ht34.symm ht24.symm ht23.symm
        · exact fano2_solve_fstar hlin h3 hFsub hF5 hFeq
            (by ext u; simp only [F', mem_insert, mem_singleton, or_left_comm]; rfl) rfl rfl hac haf hcf hcg hR4 hhit0 (fun r hr => by have := hhitS r hr; rwa [hfs] at this)
            (hdeg_R_le2 a hdegF_a) hA_d hcf_d hcg_d
            (fun r hr hb => ⟨fun h => hr_no_pair r hr (ft := t3) (by simp [F]) hbf (by simp [t3]) (by simp [t3]) ⟨hb, h⟩,
              fun h => hr_no_pair r hr (ft := t4) (by simp [F]) hbg (by simp [t4]) (by simp [t4]) ⟨hb, h⟩,
              fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨h, hb⟩⟩)
            ht34.symm ht14.symm ht13.symm
        · exact fano2_solve_fstar hlin h3 hFsub hF5 hFeq
            (by ext u; simp only [F', mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp [t1, t2, t3, t4], by rintro (rfl|rfl|rfl|rfl) <;> simp [t1, t2, t3, t4]⟩)
            rfl (by ext u; simp only [t0, mem_insert, mem_singleton, or_left_comm]) hbc hbd hcd hcf hR4 hhit0 (fun r hr => by have := hhitS r hr; rwa [hfs] at this)
            (hdeg_R_le2 b hdegF_b) hB_d (fun r hr hc hd => ⟨(hcd_d r hr hc hd).2, (hcd_d r hr hc hd).1⟩)
            (fun r hr hc hf => ⟨(hcf_d r hr hc hf).2, (hcf_d r hr hc hf).1⟩)
            (fun r hr ha => ⟨fun h => hr_no_pair r hr (ft := t1) (by simp [F]) had (by simp [t1]) (by simp [t1]) ⟨ha, h⟩,
              fun h => hr_no_pair r hr (ft := t2) (by simp [F]) haf (by simp [t2]) (by simp [t2]) ⟨ha, h⟩,
              fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨ha, h⟩⟩)
            ht12.symm ht24 ht14
        · exact fano2_solve_fstar hlin h3 hFsub hF5 hFeq
            (by ext u; simp only [F', mem_insert, mem_singleton]; exact ⟨by rintro (rfl|rfl|rfl|rfl) <;> simp [t1, t2, t3, t4], by rintro (rfl|rfl|rfl|rfl) <;> simp [t1, t2, t3, t4]⟩)
            rfl (by ext u; simp only [t0, mem_insert, mem_singleton, or_left_comm]) hbc hbe hce hcg hR4 hhit0 (fun r hr => by have := hhitS r hr; rwa [hfs] at this)
            (hdeg_R_le2 b hdegF_b) hB_d (fun r hr hc he => ⟨(hce_d r hr hc he).2, (hce_d r hr hc he).1⟩)
            (fun r hr hc hg => ⟨(hcg_d r hr hc hg).2, (hcg_d r hr hc hg).1⟩)
            (fun r hr ha => ⟨fun h => hr_no_pair r hr (ft := t1) (by simp [F]) hae (by simp [t1]) (by simp [t1]) ⟨ha, h⟩,
              fun h => hr_no_pair r hr (ft := t2) (by simp [F]) hag (by simp [t2]) (by simp [t2]) ⟨ha, h⟩,
              fun h => hr_no_pair r hr (ft := t0) (by simp [F]) hab (by simp [t0]) (by simp [t0]) ⟨ha, h⟩⟩)
            ht12.symm ht23 ht13
private lemma five_colorable_or_six_clique {T : Space} (hlin : Linear T)
    (h3 : ∀ t ∈ T, t.card = 3) (hW11 : (T.biUnion id).card = 11) (hT9 : T.card ≤ 9) :
    (∃ col : ↑T → Fin 5, ProperCol T col) ∨ (∃ F ⊆ T, F.card = 6 ∧ IsClique F) := by
  have hne : ∀ t ∈ T, t.Nonempty := fun t ht => card_pos.mp (by rw [h3 t ht]; omega)
  rcases five_colorable_or_five_clique hne hT9 with hcol | ⟨K, hKT, hK5, hKcl⟩
  · exact Or.inl hcol
  · rcases five_clique_structure (fun a ha b hb => hlin a (hKT ha) b (hKT hb))
      (fun t ht => h3 t (hKT ht)) hKcl hK5 with ⟨x, hx⟩ | ⟨a, b, c, d, e, f, g, hnd, hKeq⟩
    · exact five_col_or_six_clique_of_five_star hlin h3 hW11 hT9 hKT hK5 hx
    · exact five_col_or_six_clique_of_fano2 hlin h3 hW11 hT9 hnd (hKeq ▸ hKT)
end E19H2H4H1Part2
namespace E19H2H4H1Part3
private abbrev Point := Fin 12
private abbrev Block := Finset Point
private abbrev Space := Finset Block
private abbrev TSet (L : Space) : Space := L.filter fun b => 3 ≤ b.card
private abbrev PSet (L : Space) : Space := L.filter fun b => b.card = 2
private abbrev deg (S : Space) (v : Point) : ℕ := (S.filter fun a => v ∈ a).card
private abbrev Linear (K : Space) : Prop := ∀ a ∈ K, ∀ b ∈ K, a ≠ b → (a ∩ b).card ≤ 1
private lemma pair_eq_block {K : Space} (hlin : Linear K) {u v : Point} (huv : u ≠ v)
    {a b : Block} (ha : a ∈ K) (hb : b ∈ K) (hua : u ∈ a) (hva : v ∈ a)
    (hub : u ∈ b) (hvb : v ∈ b) : a = b := by
  by_contra hne
  have hsub : ({u, v} : Block) ⊆ a ∩ b := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact mem_inter.mpr ⟨hua, hub⟩
    · exact mem_inter.mpr ⟨hva, hvb⟩
  have h2 := card_le_card hsub
  rw [card_pair huv] at h2
  have := hlin a ha b hb hne
  omega
private lemma triple_card_eq3 {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {a : Block} (ha : a ∈ TSet L) : a.card = 3 := by
  obtain ⟨haL, ha3⟩ := mem_filter.mp ha
  have := hmax a haL
  omega
private lemma deg_pair_add_two_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3) (v : Point) :
    deg (PSet L) v + 2 * deg (TSet L) v = 11 := by
  have h := E19H4Analytic.deg_L2_add_sum_L3_12 L hsize hlin hcov v
  have hp : (L.filter fun e => e.card = 2 ∧ v ∈ e) = (PSet L).filter fun e => v ∈ e := by
    ext e; simp [PSet, and_assoc]
  have ht : ∑ a ∈ L.filter (fun b => 3 ≤ b.card ∧ v ∈ b), (a.card - 1) = 2 * deg (TSet L) v := by
    have hf : L.filter (fun b => 3 ≤ b.card ∧ v ∈ b) = (TSet L).filter fun b => v ∈ b := by
      ext b; simp [TSet, and_assoc]
    rw [hf]
    calc ∑ a ∈ (TSet L).filter (fun b => v ∈ b), (a.card - 1)
        = ∑ _a ∈ (TSet L).filter (fun b => v ∈ b), 2 :=
          sum_congr rfl fun a ha => by rw [triple_card_eq3 hmax (mem_filter.mp ha).1]
      _ = 2 * deg (TSet L) v := by simp [deg, mul_comm]
  rw [hp, ht] at h
  exact h
private lemma exists_cone {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11) :
    ∃ v₀ : Point, deg (TSet L) v₀ = 0 ∧
      ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v ∧ deg (TSet L) v ≤ 5 := by
  let W := (TSet L).biUnion id
  have hW : W.card = 11 := hsupp
  have hcomp : ((univ : Block) \ W).card = 1 := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, hW]
  obtain ⟨v₀, hv₀⟩ := card_eq_one.mp hcomp
  have hv₀_not : v₀ ∉ W := by
    have : v₀ ∈ (univ : Block) \ W := hv₀ ▸ mem_singleton_self v₀
    exact (mem_sdiff.mp this).2
  refine ⟨v₀, ?_, ?_⟩
  · apply card_eq_zero.mpr
    rw [eq_empty_iff_forall_notMem]
    intro a ha
    obtain ⟨haT, hv₀a⟩ := mem_filter.mp ha
    exact hv₀_not (mem_biUnion.mpr ⟨a, haT, hv₀a⟩)
  · intro v hne
    have hvW : v ∈ W := by
      by_contra hnot
      have hmem : v ∈ (univ : Block) \ W := mem_sdiff.mpr ⟨mem_univ _, hnot⟩
      rw [hv₀, mem_singleton] at hmem
      exact hne hmem
    obtain ⟨a, haT, hva⟩ := mem_biUnion.mp hvW
    have hpos : 1 ≤ deg (TSet L) v := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hva⟩⟩
    have hdeg := deg_pair_add_two_triple hsize hlin hcov hmax v
    omega
private lemma pair_mem_of_not_in_triple {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (_hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {u v : Point} (huv : u ≠ v) (hno : ∀ a ∈ TSet L, ¬ ({u, v} : Block) ⊆ a) :
    ({u, v} : Block) ∈ PSet L := by
  obtain ⟨e, heL, hue, hve⟩ := hcov u v huv
  have hsub : ({u, v} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hve⟩
  have he2 : e.card = 2 := by
    by_contra hne2
    have h3 : 3 ≤ e.card := by have := hsize e heL; omega
    exact hno e (mem_filter.mpr ⟨heL, h3⟩) hsub
  have heq : ({u, v} : Block) = e := eq_of_subset_of_card_le hsub (by rw [he2, card_pair huv])
  exact mem_filter.mpr ⟨heq ▸ heL, card_pair huv⟩
private lemma cone_pair_mem {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0) {v : Point} (hv : v ≠ v₀) :
    ({v₀, v} : Block) ∈ PSet L := by
  apply pair_mem_of_not_in_triple hsize hlin hcov hv.symm
  intro a haT hsub
  have hv₀a : v₀ ∈ a := hsub (by simp)
  have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨a, mem_filter.mpr ⟨haT, hv₀a⟩⟩
  omega
private lemma pair_comm' (u v : Point) : ({u, v} : Block) = {v, u} := by
  ext w; simp [or_comm]
private lemma ends_of_pair {e : Block} (he : e.card = 2) {x : Point} (hx : x ∈ e) :
    ∃ y ≠ x, e = {x, y} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp he
  rcases (show x = u ∨ x = v by simpa using hx) with rfl | rfl
  · exact ⟨v, huv.symm, rfl⟩
  · exact ⟨u, huv, pair_comm' u x⟩
private lemma insert_inj' {x y z : Point} (hy : y ≠ x)
    (h : ({x, y} : Block) = {x, z}) : y = z := by
  have hm : y ∈ ({x, z} : Block) := h ▸ (by simp : y ∈ ({x, y} : Block))
  simpa [hy] using hm
private lemma sum_choose_two_triples_le {K : Space} (hlin : Linear K) (U : Block) :
    ∑ a ∈ K, (a ∩ U).card.choose 2 ≤ U.card.choose 2 := by
  let KU := K.filter fun a => 2 ≤ (a ∩ U).card
  have hpw : (KU : Set Block).PairwiseDisjoint (fun a => (a ∩ U).powersetCard 2) := by
    intro a ha b hb hab
    change Disjoint ((a ∩ U).powersetCard 2) ((b ∩ U).powersetCard 2)
    rw [disjoint_left]; intro p hp1 hp2
    obtain ⟨hpa, hp2c⟩ := mem_powersetCard.mp hp1
    obtain ⟨hpb, _⟩ := mem_powersetCard.mp hp2
    have h2 : 2 ≤ (a ∩ b).card := hp2c ▸ card_le_card
      (subset_inter (hpa.trans inter_subset_left) (hpb.trans inter_subset_left))
    have := hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 hab
    omega
  have hsub : KU.biUnion (fun a => (a ∩ U).powersetCard 2) ⊆ U.powersetCard 2 := by
    intro p hp
    obtain ⟨a, _, hpa⟩ := mem_biUnion.mp hp
    obtain ⟨h1, h2⟩ := mem_powersetCard.mp hpa
    exact mem_powersetCard.mpr ⟨h1.trans inter_subset_right, h2⟩
  have hcard := card_le_card hsub
  rw [card_biUnion hpw, card_powersetCard] at hcard
  have hsum : ∑ a ∈ K, (a ∩ U).card.choose 2 = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card := by
    calc ∑ a ∈ K, (a ∩ U).card.choose 2
        = ∑ a ∈ K, if 2 ≤ (a ∩ U).card then (a ∩ U).card.choose 2 else 0 := by
          refine sum_congr rfl fun a _ => ?_
          split_ifs with h
          · rfl
          · have : (a ∩ U).card < 2 := by omega
            interval_cases (a ∩ U).card <;> decide
      _ = ∑ a ∈ KU, (a ∩ U).card.choose 2 := (sum_filter _ _).symm
      _ = ∑ a ∈ KU, ((a ∩ U).powersetCard 2).card :=
          sum_congr rfl fun a _ => (card_powersetCard 2 _).symm
  rw [hsum]; exact hcard
private lemma six_pts_le_four_triples {K : Space} (h3 : ∀ a ∈ K, a.card = 3)
    (hlin : Linear K) {U : Block} (hU : U.card ≤ 6) (hsub : K.biUnion id ⊆ U) :
    K.card ≤ 4 := by
  have hdeg2 : ∀ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 := by
    intro v hv
    let Sv := K.filter fun a => v ∈ a
    have hpw : (Sv : Set Block).PairwiseDisjoint (fun a => a.erase v) := by
      intro a ha b hb hab; change Disjoint (a.erase v) (b.erase v)
      rw [disjoint_left]; intro w hwa hwb
      exact hab (pair_eq_block hlin (mem_erase.mp hwa).1 (mem_filter.mp ha).1 (mem_filter.mp hb).1
        (mem_erase.mp hwa).2 (mem_filter.mp ha).2 (mem_erase.mp hwb).2 (mem_filter.mp hb).2)
    have hbi : Sv.biUnion (fun a => a.erase v) ⊆ U.erase v := by
      intro w hw; obtain ⟨a, ha, hwa⟩ := mem_biUnion.mp hw
      exact mem_erase.mpr ⟨(mem_erase.mp hwa).1, hsub (mem_biUnion.mpr ⟨a, (mem_filter.mp ha).1, (mem_erase.mp hwa).2⟩)⟩
    have h2s : 2 * Sv.card ≤ (U.erase v).card := by
      calc 2 * Sv.card = ∑ _a ∈ Sv, 2 := by simp [mul_comm]
        _ = ∑ a ∈ Sv, (a.erase v).card := sum_congr rfl fun a ha => by
            rw [card_erase_of_mem (mem_filter.mp ha).2, h3 a (mem_filter.mp ha).1]
        _ = (Sv.biUnion fun a => a.erase v).card := (card_biUnion hpw).symm
        _ ≤ (U.erase v).card := card_le_card hbi
    rw [card_erase_of_mem hv] at h2s; change Sv.card ≤ 2; omega
  have hsum : ∑ v ∈ U, (K.filter fun a => v ∈ a).card = 3 * K.card := by
    simp only [card_filter]; rw [sum_comm]
    calc ∑ a ∈ K, ∑ v ∈ U, (if v ∈ a then 1 else 0)
        = ∑ a ∈ K, a.card := sum_congr rfl fun a ha => by
            rw [← card_filter]
            have heq : U.filter (fun v => v ∈ a) = a := by
              ext v; simp only [mem_filter]
              exact ⟨fun h => h.2, fun h => ⟨hsub (mem_biUnion.mpr ⟨a, ha, h⟩), h⟩⟩
            rw [heq]
      _ = ∑ _a ∈ K, 3 := sum_congr rfl fun a ha => h3 a ha
      _ = 3 * K.card := by simp [mul_comm]
  have hle : ∑ v ∈ U, (K.filter fun a => v ∈ a).card ≤ 2 * U.card := by
    calc _ ≤ ∑ _v ∈ U, 2 := sum_le_sum hdeg2
      _ = 2 * U.card := by simp [mul_comm]
  omega
private structure Compatible {k : ℕ} (L : Space) (c : ↑(TSet L) → Fin k) (N : Fin k → Space) : Prop where
  pairs : ∀ i, N i ⊆ PSet L
  matching : ∀ i, ∀ a ∈ N i, ∀ b ∈ N i, a ≠ b → Disjoint a b
  avoids : ∀ (A : ↑(TSet L)) e, e ∈ N (c A) → Disjoint A.1 e
  unique : ∀ i j, i ≠ j → Disjoint (N i) (N j)
private abbrev Absorbed {k : ℕ} (N : Fin k → Space) : Space := univ.biUnion N
private lemma color_of_simple_seed {L : Space} (hsize : ∀ a ∈ L, 2 ≤ a.card)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N : Fin k → Space} (hN : Compatible L c N)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N).filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1) :
    Colorable L := by
  have hfilt_card (v : Point) :
      deg (PSet L \ Absorbed N) v =
        ((L.filter (fun e => e.card = 2 ∧ v ∈ e)) \ univ.biUnion N).card := by
    apply congrArg Finset.card
    ext e; simp only [PSet, Absorbed, mem_filter, mem_sdiff]; tauto
  refine E19H2R1Analytic.color_of_match_absorb_fournier_12 L hsize k hk c N hc hN.matching hN.avoids ?_ ?_
  · intro v
    have hv : deg (PSet L \ Absorbed N) v ≤ 12 - k := hdeg v
    have heq : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    convert (show k + deg (PSet L \ Absorbed N) v ≤ 12 by omega) using 1
    rw [heq]
  · intro B hB hne
    apply hforest B _ hne
    intro v hv
    have h := (mem_filter.mp (hB hv)).2
    have h1 : deg (PSet L \ Absorbed N) v = _ := hfilt_card v
    have h2 : k + deg (PSet L \ Absorbed N) v = 12 := by
      convert h using 1; rw [h1]
    exact mem_filter.mpr ⟨mem_univ _, by omega⟩
private lemma color_of_hard_seed {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {k : ℕ} (hk : k ≤ 12) {c : ↑(TSet L) → Fin k}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N₀ : Fin k → Space} (hN₀ : Compatible L c N₀)
    (hdeg : ∀ v : Point, deg (PSet L \ Absorbed N₀) v ≤ 12 - k)
    (hforest : ∀ B ⊆ univ.filter (fun v => deg (PSet L \ Absorbed N₀) v = 12 - k), B.Nonempty →
      ∃ x ∈ B, ((PSet L \ Absorbed N₀).filter fun e =>
        x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ k).card ≤ 1) :
    Colorable L := by
  let Feasible (m : ℕ) : Prop := ∃ N : Fin k → Space,
    Compatible L c N ∧ (∀ i, N₀ i ⊆ N i) ∧ (Absorbed N).card = m
  have hbound (N : Fin k → Space) (hN : Compatible L c N) : (Absorbed N).card ≤ (PSet L).card := by
    apply card_le_card; intro e he; obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hN.pairs i hi
  have hbest := Nat.findGreatest_spec (P := Feasible) (hbound N₀ hN₀)
    ⟨N₀, hN₀, fun _ => Subset.refl _, rfl⟩
  obtain ⟨N, hN, hN₀N, hcard⟩ := hbest
  have hmaxN (N' : Fin k → Space) (hN' : Compatible L c N') (hsub : ∀ i, N₀ i ⊆ N' i) :
      (Absorbed N').card ≤ (Absorbed N).card := by
    rw [hcard]; exact Nat.le_findGreatest (P := Feasible) (hbound N' hN') ⟨N', hN', hsub, rfl⟩
  let E := PSet L \ Absorbed N
  let E₀ := PSet L \ Absorbed N₀
  have hsubE : E ⊆ E₀ := fun e he => mem_sdiff.mpr
    ⟨(mem_sdiff.mp he).1, fun h => (mem_sdiff.mp he).2 (by
      obtain ⟨i, hi, hei⟩ := mem_biUnion.mp h; exact mem_biUnion.mpr ⟨i, hi, hN₀N i hei⟩)⟩
  have hdegE (v : Point) : deg E v ≤ 12 - k :=
    (card_le_card (filter_subset_filter _ hsubE)).trans (hdeg v)
  have hhard (u v : Point) (huv : u ≠ v) (he : ({u, v} : Block) ∈ E)
      (hu : deg E u = 12 - k) (hv : deg E v = 12 - k) :
      2 + (deg (TSet L) u + deg (TSet L) v) ≤ k := by
    by_contra! hgt
    let TC (w : Point) := ((TSet L).attach.filter fun A => w ∈ A.1).image c
    let PC (w : Point) := (univ : Finset (Fin k)).filter fun i => ∃ a ∈ N i, w ∈ a
    have hTC (w : Point) : (TC w).card ≤ deg (TSet L) w := by
      refine card_image_le.trans (le_of_eq ?_)
      refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
        (fun _ _ _ _ h => Subtype.ext h) (fun a ha => ⟨⟨a, (mem_filter.mp ha).1⟩,
          mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ha).2⟩, rfl⟩)
    have hPC (w : Point) (hw : deg E w = 12 - k) : (PC w).card ≤ deg (PSet L) w - (12 - k) := by
      let S := (PSet L).filter fun a => w ∈ a
      have hhit (i : PC w) : ∃ a ∈ S ∩ Absorbed N, a ∈ N i.1 := by
        obtain ⟨a, ha, hwa⟩ := (mem_filter.mp i.2).2
        exact ⟨a, mem_inter.mpr ⟨mem_filter.mpr ⟨hN.pairs i.1 ha, hwa⟩, mem_biUnion.mpr ⟨i.1, mem_univ _, ha⟩⟩, ha⟩
      let f : PC w → ↑(S ∩ Absorbed N) := fun i => ⟨(hhit i).choose, (hhit i).choose_spec.1⟩
      have hf : Function.Injective f := by
        intro i j h; apply Subtype.ext; by_contra hij
        have heq : (hhit i).choose = (hhit j).choose := congrArg Subtype.val h
        exact disjoint_left.mp (hN.unique i.1 j.1 hij) (hhit i).choose_spec.2 (heq ▸ (hhit j).choose_spec.2)
      have hc1 : (PC w).card ≤ (S ∩ Absorbed N).card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
      have hres : S \ Absorbed N = E.filter (fun a => w ∈ a) := by ext a; simp only [S, E, mem_sdiff, mem_filter]; tauto
      have hsp := card_sdiff_add_card_inter S (Absorbed N)
      rw [hres] at hsp; change deg E w + _ = deg (PSet L) w at hsp; omega
    let used (w : Point) := TC w ∪ PC w
    have hpu := deg_pair_add_two_triple hsize hlin hcov hmax u
    have hpv := deg_pair_add_two_triple hsize hlin hcov hmax v
    have hlu : (used u).card ≤ deg (TSet L) u + (deg (PSet L) u - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC u) (hPC u hu))
    have hlv : (used v).card ≤ deg (TSet L) v + (deg (PSet L) v - (12 - k)) :=
      (card_union_le _ _).trans (Nat.add_le_add (hTC v) (hPC v hv))
    have hsmall : (used u ∪ used v).card < k := by
      have h1 := (card_union_le (used u) (used v)).trans (Nat.add_le_add hlu hlv)
      have hu_ge : 12 - k ≤ deg (PSet L) u := hu ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      have hv_ge : 12 - k ≤ deg (PSet L) v := hv ▸ card_le_card (filter_subset_filter _ sdiff_subset)
      omega
    obtain ⟨i, _, hi⟩ := exists_mem_notMem_of_card_lt_card
      (s := used u ∪ used v) (t := (univ : Finset (Fin k))) (by simpa using hsmall)
    have hlu' : i ∉ used u := fun h => hi (mem_union_left _ h)
    have hlv' : i ∉ used v := fun h => hi (mem_union_right _ h)
    let N' := Function.update N i (insert {u, v} (N i))
    have hNN' (j : Fin k) : N j ⊆ N' j := by
      by_cases h : j = i
      · subst j; intro a ha; simp [N', ha]
      · simp [N', Function.update_of_ne h]
    have hdisj_i (a : Block) (ha : a ∈ N i) : Disjoint {u, v} a := by
      rw [disjoint_left]; intro w hw hwa
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with rfl | rfl
      · exact hlu' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
      · exact hlv' (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, a, ha, hwa⟩))
    have hN' : Compatible L c N' := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j a ha; by_cases h : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N']] at ha
          rcases mem_insert.mp ha with rfl | ha
          · exact (mem_sdiff.mp he).1
          · exact hN.pairs i ha
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha; exact hN.pairs j ha
      · intro j a ha b hb hab; by_cases h : j = i
        · subst j
          have heq : N' i = insert {u, v} (N i) := by simp [N']
          rw [heq] at ha hb
          rcases mem_insert.mp ha with rfl | ha <;> rcases mem_insert.mp hb with rfl | hb
          · exact (hab rfl).elim
          · exact hdisj_i b hb
          · exact (hdisj_i a ha).symm
          · exact hN.matching i a ha b hb hab
        · rw [show N' j = N j by simp [N', Function.update_of_ne h]] at ha hb; exact hN.matching j a ha b hb hab
      · intro A a ha; by_cases h : c A = i
        · rw [show N' (c A) = insert {u, v} (N (c A)) by simp [N', h]] at ha
          rcases mem_insert.mp ha with rfl | ha
          · rw [disjoint_left]; intro w hw hwp; simp only [mem_insert, mem_singleton] at hwp
            rcases hwp with rfl | rfl
            · exact hlu' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
            · exact hlv' (mem_union_left _ (mem_image.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hw⟩, h⟩))
          · exact hN.avoids A a ha
        · rw [show N' (c A) = N (c A) by simp [N', Function.update_of_ne h]] at ha; exact hN.avoids A a ha
      · intro j l hjl
        have fresh (t : Fin k) : ({u, v} : Block) ∉ N t := fun ht =>
          (mem_sdiff.mp he).2 (mem_biUnion.mpr ⟨t, mem_univ _, ht⟩)
        by_cases hj : j = i
        · subst j; rw [show N' i = insert {u, v} (N i) by simp [N'],
            show N' l = N l by simp [N', Function.update_of_ne hjl.symm], disjoint_insert_left]
          exact ⟨fresh l, hN.unique i l hjl⟩
        · by_cases hl : l = i
          · subst l; rw [show N' j = N j by simp [N', Function.update_of_ne hj],
              show N' i = insert {u, v} (N i) by simp [N'], disjoint_insert_right]
            exact ⟨fresh j, hN.unique j i hjl⟩
          · simpa [N', Function.update_of_ne hj, Function.update_of_ne hl] using hN.unique j l hjl
    have hlt : Absorbed N ⊂ Absorbed N' := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun e he => by obtain ⟨j, hj, hej⟩ := mem_biUnion.mp he; exact mem_biUnion.mpr ⟨j, hj, hNN' j hej⟩,
        fun heq => (mem_sdiff.mp he).2 (heq ▸ mem_biUnion.mpr ⟨i, mem_univ _, by simp [N']⟩)⟩
    exact (not_lt_of_ge (hmaxN N' hN' fun j => (hN₀N j).trans (hNN' j))) (card_lt_card hlt)
  refine color_of_simple_seed hsize hk hc hN hdegE ?_
  intro B hB hne
  have hB₀ : B ⊆ univ.filter (fun v => deg E₀ v = 12 - k) := by
    intro v hv
    have hvE : deg E v = 12 - k := (mem_filter.mp (hB hv)).2
    have hle := card_le_card (filter_subset_filter (fun e => v ∈ e) hsubE)
    have hge : deg E₀ v ≤ 12 - k := hdeg v
    exact mem_filter.mpr ⟨mem_univ _, by change deg E v ≤ deg E₀ v at hle; omega⟩
  obtain ⟨x, hx, hxf⟩ := hforest B hB₀ hne
  refine ⟨x, hx, (card_le_card ?_).trans hxf⟩
  intro e he
  obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (mem_filter.mp (mem_sdiff.mp heE).1).2
  have hu : deg E u = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  have hv : deg E v = 12 - k := (mem_filter.mp (hB (heB (by simp)))).2
  refine mem_filter.mpr ⟨hsubE heE, hxe, heB, ?_⟩
  rw [sum_insert (by simp [huv]), sum_singleton]
  exact hhard u v huv heE hu hv
private lemma forest_of_card_le_two {E : Space} {B : Block} (hB2 : B.card ≤ 2) (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  obtain ⟨x, hx⟩ := hne
  refine ⟨x, hx, ?_⟩
  refine (card_le_card (t := {B}) ?_).trans (by simp)
  intro e he
  obtain ⟨heE, _, heB⟩ := mem_filter.mp he
  exact mem_singleton.mpr (eq_of_subset_of_card_le heB (hB2.trans_eq (h2 e heE).symm))
private lemma forest_of_star_cover {E : Space} {B : Block} (hne : B.Nonempty)
    (h2 : ∀ e ∈ E, e.card = 2) {u : Point} (hstar : ∀ e ∈ E, e ⊆ B → u ∈ e) :
    ∃ x ∈ B, (E.filter fun e => x ∈ e ∧ e ⊆ B).card ≤ 1 := by
  by_cases h1 : B.card ≤ 1
  · exact forest_of_card_le_two (by omega) hne h2
  · obtain ⟨x, hx⟩ := card_pos.mp (show 0 < (B.erase u).card by
      by_cases hu : u ∈ B
      · rw [card_erase_of_mem hu]; omega
      · rw [erase_eq_of_notMem hu]; omega)
    obtain ⟨hxu, hxB⟩ := mem_erase.mp hx
    refine ⟨x, hxB, (card_le_card (t := {({u, x} : Block)}) ?_).trans (by simp)⟩
    intro e he
    obtain ⟨heE, hxe, heB⟩ := mem_filter.mp he
    have hue := hstar e heE heB
    have hsub : ({u, x} : Block) ⊆ e := insert_subset_iff.mpr ⟨hue, singleton_subset_iff.mpr hxe⟩
    exact mem_singleton.mpr (eq_of_subset_of_card_le hsub (by rw [h2 e heE, card_pair hxu.symm])).symm
private def profSz : Nat → Nat → Nat
  | 0, 0 => 2 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1 | 0, _ => 1
  | 1, 0 => 3 | 1, 1 => 2 | 1, 2 => 1 | 1, 3 => 1 | 1, _ => 1
  | 2, 0 => 2 | 2, 1 => 2 | 2, 2 => 2 | 2, 3 => 2 | 2, _ => 1
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 2 | 3, 3 => 1 | 3, _ => 1
  | _, 0 => 3 | _, 1 => 3 | _, 2 => 1 | _, 3 => 1 | _, _ => 1
private def profMaxR1 (p : Nat) : Nat := if p < 2 then 5 else 4
private def profM (p : Nat) : Nat := if p < 2 then 8 else 9
private def elems15 : List (Nat × Nat) :=
  [(1,0),(1,1),(1,2),(1,3),(1,4),(2,0),(2,1),(2,2),(2,3),(2,4),(3,0),(3,1),(3,2),(3,3),(3,4)]
private def genStatesGo : Nat → List (Nat × Nat) → Nat → List (List (Nat × Nat))
  | _, _, 0 => [[]]
  | 0, _, _ => []
  | _, [], _ => []
  | fuel + 1, e :: es, rem =>
      (if e.1 ≤ rem then
        (genStatesGo fuel (e :: es) (rem - e.1)).map (e :: ·)
       else []) ++ genStatesGo fuel es rem
private def genStates (es : List (Nat × Nat)) (rem : Nat) : List (List (Nat × Nat)) :=
  genStatesGo (es.length + rem + 1) es rem
private def validState (p : Nat) (gs : List (Nat × Nat)) : Bool :=
  let r := (gs.map Prod.fst).sum
  let ng := gs.length
  let ccnt := fun c => (gs.filter fun x => x.2 == c).length
  let outCnt := fun c => ((gs.filter fun x => x.2 != c).map Prod.fst).sum
  decide (2 ≤ r ∧ r ≤ profMaxR1 p) &&
  (!(r == 5) || decide (profM p - ng ≤ 4)) &&
  (List.range 5).all (fun c => decide (ccnt c ≤ profSz p c)) &&
  (List.range 5).all (fun c => !(profSz p c == 3) || decide (outCnt c ≤ 2)) &&
  (!(r == 5) || match gs with | [] => false | g0 :: _ => gs.any (fun x => x.2 != g0.2))
private def allValidStates : List (Nat × List (Nat × Nat)) :=
  (List.range 5).flatMap fun p =>
    ((List.range (profMaxR1 p - 1)).map (· + 2)).flatMap fun r =>
      ((genStates elems15 r).filter (validState p)).map fun gs => (p, gs)
private def expandGs (idx : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (k, c) :: rest => List.replicate k (idx, c) ++ expandGs (idx + 1) rest
private def getC0 (c0p u : Nat) : Nat := (c0p >>> (3 * u)) &&& 7
private def actKind (ap : Nat) : Nat := ap &&& 7
private def actA (ap : Nat) : Nat := (ap >>> 3) &&& 7
private def actB (ap : Nat) : Nat := (ap >>> 6) &&& 7
private def actC (ap : Nat) : Nat := (ap >>> 9) &&& 7
private def getAct (pl : Nat × Nat × Nat × Nat × Nat × Nat) : Nat → Nat
  | 0 => pl.2.1
  | 1 => pl.2.2.1
  | 2 => pl.2.2.2.1
  | 3 => pl.2.2.2.2.1
  | _ => pl.2.2.2.2.2
private def validPlan (p : Nat) (gs : List (Nat × Nat))
    (pl : Nat × Nat × Nat × Nat × Nat × Nat) : Bool :=
  let verts := expandGs 0 gs
  let r := verts.length
  let part := fun u => (verts.getD u (0, 0)).1
  let cT := fun u => (verts.getD u (0, 0)).2
  let c0 := fun u => getC0 pl.1 u
  let wOfCol := fun col => (List.range r).find? fun u => c0 u == col
  let avail := fun u col => decide (u < r) && (col != c0 u) && (col != cT u)
  let c0Valid :=
    (List.range r).all (fun u => decide (c0 u < 5) && (c0 u != cT u)) &&
    (List.range r).all (fun u1 => (List.range r).all fun u2 => (u1 == u2) || (c0 u1 != c0 u2)) &&
    (List.range 5).all (fun col =>
      !(profSz p col == 3) || !((List.range r).any fun u => cT u != col) || (wOfCol col).isSome)
  let actOk := fun col =>
    let ap := getAct pl col
    let k := actKind ap
    let a := actA ap
    let b := actB ap
    let c := actC ap
    let sz := profSz p col
    match k with
    | 0 => true
    | 1 => decide (sz ≤ 2) && avail a col
    | 2 => decide (sz ≤ 2 ∧ a < b) && avail a col && avail b col && (part a != part b)
    | 3 => (sz == 1) && decide (a < b) && avail a col && avail b col
    | 4 => (sz == 1) && decide (a < b) && avail a col && avail b col && (part a != part b) &&
           avail c col && (c != a) && (c != b)
    | 5 => (sz == 1) && decide (a < b ∧ b < c) && avail a col && avail b col && avail c col &&
           (part a == part b) && (part b == part c)
    | 6 => (sz == 2) && (a != b) && avail a col && avail b col && (part a == part b) &&
           match wOfCol col with | some w => part w == part a | none => false
    | _ => false
  let actsValid := (List.range 5).all actOk
  let pairDistinct :=
    (List.range 5).all fun c1 => (List.range 5).all fun c2 =>
      decide (c2 ≤ c1) ||
      let ap1 := getAct pl c1
      let ap2 := getAct pl c2
      let isP1 := (actKind ap1 == 2) || (actKind ap1 == 4)
      let isP2 := (actKind ap2 == 2) || (actKind ap2 == 4)
      !(isP1 && isP2) || (actA ap1 != actA ap2) || (actB ap1 != actB ap2)
  let hitCol := fun col u =>
    let ap := getAct pl col
    match actKind ap with
    | 1 => if actA ap == u then 1 else 0
    | 2 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | 3 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | 4 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0) + (if actC ap == u then 1 else 0)
    | 5 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0) + (if actC ap == u then 1 else 0)
    | 6 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | _ => 0
  let hit := fun u => ((List.range 5).map fun col => hitCol col u).sum
  let pcnt := fun u => ((List.range 5).filter fun col =>
    let ap := getAct pl col
    ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u))).length
  let pmate := fun u =>
    match (List.range 5).find? fun col =>
      let ap := getAct pl col
      ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u)) with
    | some col =>
      let ap := getAct pl col
      if actA ap == u then actB ap else actA ap
    | none => 0
  let sz2s := fun u => ((List.range 5).filter fun col =>
    let ap := getAct pl col
    (profSz p col == 2) &&
    (((actKind ap == 1) && (actA ap == u)) ||
     ((actKind ap == 6) && ((actA ap == u) || (actB ap == u))))).length
  let sz2TwoCnt := ((List.range 5).filter fun col => actKind (getAct pl col) == 6).length
  let hitValid :=
    decide (sz2TwoCnt ≤ 1) &&
    (List.range r).all (fun u => decide (1 ≤ hit u ∧ hit u ≤ 2)) &&
    decide (((List.range r).filter fun u => hit u == 1).length ≤ 1)
  let safeValid :=
    (List.range 5).all fun col =>
      if profSz p col != 2 then true
      else
        let ap := getAct pl col
        match actKind ap with
        | 6 => (pcnt (actB ap) == 0) && (sz2s (actB ap) == 1)
        | 1 =>
          let u := actA ap
          if pcnt u == 0 then true
          else if pcnt u == 1 then
            let v := pmate u
            (wOfCol col == some v) || (col == cT v) ||
            (match wOfCol col with | some w => part w == part u | none => false)
          else false
        | _ => true
  c0Valid && actsValid && pairDistinct && hitValid && safeValid
private def m89PlansPacked : List (Nat × Nat × Nat × Nat × Nat × Nat) := [
  (17,0,0,0,1,66),(1,0,0,0,1,66),(1,0,0,0,1,66),(1,0,0,0,1,66),
  (1,0,0,0,66,1),(16,0,0,0,1,66),(8,0,0,0,1,66),(8,0,0,0,1,66),
  (8,0,0,0,66,1),(8,0,0,0,1,66),(8,0,0,0,1,66),(8,0,0,0,66,1),
  (8,0,0,1,9,1),(17,0,0,0,1,67),(16,0,0,0,1,67),(8,0,0,0,1,67),
  (8,0,0,1,0,67),(8,0,0,1,67,0),(17,0,0,0,66,644),(17,0,0,0,66,644),
  (17,0,0,0,66,644),(17,0,0,0,1092,67),(129,0,0,0,66,644),(193,0,0,0,66,644),
  (129,0,0,0,66,644),(129,0,0,0,1092,67),(193,0,0,0,66,644),(129,0,0,0,66,644),
  (129,0,0,0,1092,67),(129,0,0,9,130,67),(209,0,0,0,66,644),(129,0,0,0,66,644),
  (193,0,0,0,66,644),(129,0,0,9,1,1092),(129,0,0,9,1092,1),(80,0,0,0,66,644),
  (80,0,0,0,66,644),(80,0,0,0,1092,67),(200,0,0,0,66,644),(136,0,0,0,66,644),
  (136,0,0,0,1092,67),(136,0,0,9,130,67),(136,0,0,0,66,644),(208,0,0,0,66,644),
  (200,0,0,0,66,644),(136,0,0,9,1,1092),(136,0,0,9,1092,1),(136,0,0,0,66,644),
  (136,0,0,0,1092,67),(136,0,0,9,130,66),(136,0,0,0,66,644),(208,0,0,0,66,644),
  (200,0,0,0,66,644),(136,0,0,9,1,1092),(136,0,0,9,1092,1),(136,0,0,0,139,1092),
  (208,0,0,1,9,1092),(200,0,0,1,9,1092),(136,0,0,66,139,1),(136,0,0,0,1092,139),
  (208,0,0,1,66,139),(200,0,0,1,66,139),(136,0,0,66,1,139),(209,0,0,0,67,1093),
  (208,0,0,0,67,1093),(200,0,0,0,67,1093),(136,0,0,70,0,1093),(136,0,0,70,1093,0),
  (1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),(2065,0,0,25,1092,644),(1553,0,0,25,1092,644),
  (1553,0,0,1,1092,1676),(2065,0,0,25,1092,644),(1553,0,0,25,1092,644),(1553,0,0,210,66,644),
  (1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),(2065,0,17,25,66,644),(1553,0,17,25,1092,67),
  (1665,0,0,1,644,1676),(2177,0,0,25,1092,644),(1665,0,0,25,1092,644),(2241,0,17,0,1604,644),
  (1217,0,17,1,67,1676),(1217,0,17,0,1604,644),(1665,0,17,25,66,644),(1665,0,0,1,644,1676),
  (1665,0,0,1,644,1676),(2241,0,17,0,1604,644),(2177,0,17,25,66,644),(1665,0,17,25,1092,67),
  (1217,0,17,1,66,1228),(1217,0,17,0,1604,644),(1665,0,17,25,66,644),(1665,0,0,1,1092,1676),
  (1665,0,0,1,1092,1676),(2241,0,17,0,1604,644),(2177,0,17,25,66,644),(1665,0,17,25,1092,67),
  (1665,0,0,66,130,1676),(1665,0,0,66,130,1676),(2241,0,17,9,194,644),(1665,0,17,202,130,66),
  (1665,0,0,9,644,1220),(1665,0,0,9,644,1220),(2241,0,17,9,708,130),(2177,0,17,202,66,130),
  (2257,0,0,17,1604,644),(1665,0,0,1,644,1677),(2241,0,17,0,1604,644),(2177,0,17,206,1,1092),
  (1665,0,17,206,1092,1),(1616,0,0,1,1092,1676),(2128,0,0,25,1092,644),(1616,0,0,25,1092,644),
  (1616,0,0,210,66,644),(1616,0,0,1,1092,1676),(1616,0,0,1,1092,1676),(2128,0,25,17,66,140),
  (1616,0,25,17,1092,67),(1224,0,17,1,66,1676),(1224,0,17,0,1604,644),(1672,0,17,25,66,644),
  (1672,0,0,1,1092,1676),(1672,0,0,1,1092,1676),(2248,0,17,0,1604,644),(2184,0,17,25,66,644),
  (1672,0,17,25,1092,67),(1672,0,0,66,130,1676),(1672,0,0,66,130,1676),(2248,0,17,9,194,644),
  (1672,0,17,202,130,66),(1672,0,0,9,644,1220),(1672,0,0,9,644,1220),(2248,0,17,9,708,130),
  (2184,0,17,202,66,130),(1672,0,0,1,644,1677),(2256,0,0,17,1604,644),(2248,0,17,0,1604,644),
  (2184,0,17,206,1,1092),(1672,0,17,206,1092,1),(1672,0,17,25,66,140),(1672,0,0,25,1092,644),
  (1672,0,0,25,1092,644),(2184,0,17,25,66,140),(1672,0,17,25,1092,67),(1672,0,0,202,130,1092),
  (1672,0,0,202,130,1092),(2248,0,17,9,194,1092),(1672,0,17,202,131,66),(1672,0,0,9,1092,1668),
  (1672,0,0,9,1092,1668),(2248,0,17,9,1604,131),(2184,0,17,202,66,131),(1672,0,0,9,1092,1668),
  (2256,0,0,17,1604,644),(2248,0,17,0,1604,644),(2184,0,17,206,1,1092),(1672,0,17,206,1092,1),
  (1672,0,0,66,138,1668),(1672,0,0,66,138,1668),(2248,0,17,66,202,131),(1672,0,0,66,139,1668),
  (2256,0,0,130,203,1092),(2248,0,17,1,203,1092),(1672,0,130,206,139,1),(1672,0,0,1,644,1677),
  (2256,0,0,130,1604,139),(2248,0,17,1,1604,139),(2184,0,130,206,1,139),(2257,0,0,17,708,140),
  (1553,0,0,1,644,1676),(1553,0,0,1,644,1676),(2065,0,17,25,67,644),(1553,0,17,25,644,67),
  (2256,0,0,17,708,140),(1616,0,0,1,644,1676),(2128,0,25,17,67,140),(1616,0,25,17,140,67),
  (2248,0,17,0,708,140),(2184,0,17,25,67,140),(1672,0,17,25,140,67),(1672,0,130,202,17,67),
  (17937,0,9,194,2180,1676),(17937,0,9,282,1092,1668),(14353,0,9,282,1668,1092),(17937,0,25,130,2116,1676),
  (17937,0,25,258,1092,1676),(14353,0,25,258,1676,1092),(14353,0,202,282,130,1092),(17937,0,9,194,2180,1676),
  (17937,0,25,130,2116,1676),(16593,0,202,274,66,1668),(12561,0,202,274,1668,66),(17937,0,25,258,1092,1676),
  (14353,0,25,258,1676,1092),(14353,0,202,282,130,1092),(17937,0,9,194,2180,1228),(17937,0,202,1,2180,1676),
  (16593,0,210,258,66,1676),(12561,0,210,258,1676,66),(17937,0,9,210,2116,1668),(17937,0,25,130,2116,1676),
  (12561,0,210,274,1604,67),(17937,0,9,210,2180,1604),(17937,0,25,130,2188,1604),(16593,0,210,274,66,708),
  (18049,0,25,66,2180,1676),(18049,0,25,258,1092,1676),(14465,0,25,258,1676,1092),(14465,0,282,194,138,1092),
  (18049,0,25,66,2180,1676),(18049,0,25,66,2180,1676),(17601,17,25,258,66,1676),(13569,17,25,258,1676,66),
  (10433,0,210,1,708,2188),(10433,0,210,1,2252,644),(10433,0,210,25,2116,644),(17601,0,17,66,2244,1676),
  (17601,0,17,66,2244,1676),(17937,0,210,1,2116,1676),(17601,0,210,258,66,1676),(13569,0,210,258,1676,66),
  (18049,0,17,194,2116,1676),(18049,0,17,194,2116,1676),(18049,0,210,1,772,1676),(13569,0,210,274,1604,67),
  (18049,0,17,194,2188,1604),(18049,0,17,194,2188,1604),(18049,0,210,1,2188,708),(17601,0,210,274,66,708),
  (10433,0,210,25,2116,644),(17601,0,9,258,2244,724),(17601,0,9,258,2244,1228),(17601,0,210,258,66,1676),
  (13569,0,210,258,1676,66),(18049,0,17,194,2116,1228),(18049,0,17,194,2116,1228),(18049,0,210,1,2116,1676),
  (13569,0,210,274,1604,67),(18049,0,17,194,1292,1604),(18049,0,17,194,1292,1604),(18049,0,210,1,2188,1604),
  (17601,0,210,274,66,708),(18049,0,17,202,2180,1604),(18049,0,17,202,2180,1604),(18049,0,210,9,2180,708),
  (18000,0,25,258,1092,1676),(14416,0,25,258,1676,1092),(14416,0,282,194,138,1092),(18000,0,25,194,2188,1092),
  (18000,9,25,1,2180,724),(17104,0,274,194,66,1676),(13072,0,274,194,1676,66),(18000,0,25,130,2116,1676),
  (18000,0,25,130,2116,1676),(13072,0,274,210,1604,67),(18000,0,25,130,2188,1604),(18000,0,25,130,2188,1604),
  (17104,0,274,210,66,708),(10440,0,210,25,2116,644),(17608,0,17,258,1604,1676),(17608,0,17,258,1604,1676),
  (17608,0,210,258,66,1676),(13576,0,210,258,1676,66),(18056,0,17,194,2116,1676),(18056,0,17,194,2116,1676),
  (18056,0,210,1,2116,1676),(13576,0,210,274,1604,67),(18056,0,17,194,2188,1604),(18056,0,17,194,2188,1604),
  (18056,0,210,1,2188,1604),(17608,0,210,274,66,708),(18056,0,17,202,2180,1604),(18056,0,17,202,2180,1604),
  (18056,0,210,9,2180,708),(18056,0,130,25,2116,1676),(18056,0,130,25,2116,1676),(13576,0,210,274,1604,67),
  (18056,0,130,25,2188,1604),(18056,0,130,25,2188,1604),(17608,0,210,274,66,708),(18056,0,17,202,1284,1604),
  (18056,0,17,202,1284,1604),(18056,0,210,9,2180,1604),(17,0,0,0,1,66),(1,0,0,0,1,66),
  (1,0,0,0,1,66),(1,0,0,0,1,66),(1,0,0,0,66,1),(16,0,0,0,1,66),
  (8,0,0,0,1,66),(8,0,0,0,1,66),(8,0,0,0,66,1),(8,0,0,0,1,66),
  (8,0,0,0,66,1),(8,0,0,1,9,1),(17,0,0,0,1,67),(16,0,0,0,1,67),
  (8,0,0,0,1,67),(8,0,0,1,0,67),(8,0,0,1,67,0),(209,0,0,0,66,644),
  (17,0,0,0,66,644),(17,0,0,0,66,644),(17,0,0,0,66,644),(17,0,0,0,1092,67),
  (129,0,0,0,66,644),(193,0,0,0,66,644),(129,0,0,0,66,644),(129,0,0,0,1092,67),
  (129,0,0,0,66,644),(129,0,0,0,1092,67),(129,0,0,9,130,66),(209,0,0,0,66,644),
  (129,0,0,0,66,644),(193,0,0,0,66,644),(129,0,0,9,1,1092),(129,0,0,9,1092,1),
  (136,0,0,0,66,644),(136,0,0,0,66,644),(136,0,0,0,139,1092),(136,0,0,0,1092,139),
  (209,0,0,0,67,1093),(209,0,0,1,1604,1676),(209,0,0,1,1604,1676),(209,0,0,130,66,1676),
  (209,0,0,17,1604,644),(1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),(2065,0,0,25,1092,644),
  (1553,0,0,25,1092,644),(2065,0,0,25,1092,644),(1553,0,0,25,1092,644),(1553,0,0,210,66,644),
  (2257,0,0,17,1604,644),(1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),(2065,0,0,211,66,644),
  (1553,0,0,211,1092,67),(1665,0,0,1,1092,1676),(1665,0,0,1,1092,1676),(1665,0,0,66,130,1676),
  (1665,0,0,9,1092,1668),(2257,0,0,17,1604,644),(1616,0,0,1,1092,1676),(1672,0,0,1,1092,1676),
  (1672,0,0,66,130,1676),(1672,0,0,9,1092,1668),(1672,0,0,1,1092,1677),(1672,0,0,202,130,1092),
  (1672,0,0,9,1092,1668),(1672,0,0,9,1092,1668),(1672,0,0,66,138,1668),(1672,0,0,66,139,1668),
  (1672,0,0,1,1092,1677),(2257,0,0,17,708,644),(1553,0,0,1,644,1676),(1553,0,0,1,644,1676),
  (2065,0,0,211,67,644),(1553,0,0,211,644,67),(16593,0,0,1668,2116,1676),(16593,0,0,1668,2116,1676),
  (16593,0,0,2180,1604,1676),(2257,0,0,1668,2252,1092),(16593,0,0,2180,1604,1676),(2257,0,0,2180,2252,1092),
  (2257,0,0,2260,2116,644),(16593,0,0,1668,2116,1676),(16593,0,9,130,2244,724),(16593,0,9,2260,66,1668),
  (12561,0,9,2260,1668,66),(17937,0,0,1668,2116,1676),(17937,0,0,2244,1092,1676),(17937,0,0,1668,2116,1676),
  (17937,0,0,1668,2188,1604),(18049,0,0,1604,2180,1676),(17601,0,0,2116,2244,1676),(18049,0,0,2244,2116,1676),
  (18049,0,0,2244,2188,1604),(18049,0,0,2244,2116,1676),(18049,0,0,2244,2188,1604),(18049,0,0,2252,2180,1604),
  (17,0,0,0,1,67),(1,0,0,0,1,67),(1,0,0,0,1,67),(1,0,0,0,1,66),
  (1,0,0,0,66,1),(16,0,0,0,1,67),(8,0,0,0,1,67),(8,0,0,0,1,66),
  (8,0,0,0,66,1),(8,0,0,0,1,67),(8,0,0,0,1,66),(8,0,0,0,66,1),
  (8,0,0,1,0,67),(8,0,0,1,9,1),(17,0,0,0,1,67),(16,0,0,0,1,67),
  (8,0,0,0,1,67),(8,0,0,1,0,67),(8,0,1,1,9,0),(17,0,0,0,66,644),
  (17,0,0,0,66,644),(17,0,0,0,66,644),(17,0,0,1,138,66),(129,0,0,0,66,644),
  (193,0,0,0,66,644),(129,0,0,0,66,644),(129,0,0,1,138,67),(193,0,0,0,66,644),
  (129,0,0,0,66,644),(129,0,0,1,138,66),(129,0,0,9,1,644),(129,0,0,9,130,67),
  (209,0,0,0,66,644),(129,0,0,0,66,644),(193,0,0,0,66,644),(129,0,0,9,1,1092),
  (129,0,9,9,130,1),(80,0,0,0,66,644),(80,0,0,0,66,644),(80,0,0,1,138,66),
  (200,0,0,0,66,644),(136,0,0,0,66,644),(136,0,0,1,138,66),(136,0,0,9,1,644),
  (136,0,0,9,130,67),(136,0,0,0,66,644),(208,0,0,0,66,644),(200,0,0,0,66,644),
  (136,0,0,9,1,1092),(136,0,17,9,66,1),(136,0,0,0,66,644),(136,0,1,0,138,66),
  (136,0,0,9,1,1092),(136,0,0,9,130,66),(136,0,0,0,66,644),(208,0,0,0,66,644),
  (200,0,0,0,66,644),(136,0,0,9,1,1092),(136,0,17,9,66,1),(136,0,0,66,17,67),
  (136,0,0,1,9,644),(208,0,0,1,9,1092),(200,0,0,1,9,1092),(136,0,0,66,0,644),
  (136,0,17,66,9,1),(136,0,0,1,130,139),(208,0,0,1,66,139),(200,0,0,1,66,139),
  (136,0,0,66,1,139),(209,0,0,0,70,1093),(208,0,0,0,70,1093),(200,0,0,0,70,1093),
  (136,0,0,70,0,1093),(136,9,17,14,17,0),(1553,0,0,130,66,1676),(1553,0,0,130,66,1676),
  (2065,0,0,194,138,1092),(1553,0,0,194,138,1092),(1553,0,9,1,130,724),(2065,0,0,194,138,1092),
  (1553,0,0,194,138,1092),(2065,0,0,210,66,644),(1553,0,0,210,66,644),(1553,0,0,130,66,1676),
  (1553,0,17,1,66,1228),(2065,0,17,25,66,644),(1553,0,25,130,138,66),(1665,0,0,66,130,1676),
  (2177,0,0,194,138,1092),(1665,0,0,194,138,1092),(2241,0,17,1,202,644),(1217,0,210,0,66,644),
  (1217,0,17,1,202,644),(2177,0,17,25,66,644),(1665,0,17,25,66,644),(1665,0,0,66,130,1676),
  (1665,0,0,66,130,1676),(2241,0,17,1,202,644),(2177,0,17,25,66,644),(1665,0,17,194,138,66),
  (1217,0,17,1,66,1228),(1217,0,17,1,202,1092),(2177,0,17,25,66,644),(1665,0,17,25,66,644),
  (1665,0,0,194,66,1676),(1665,0,0,194,66,1676),(2241,0,17,1,202,1092),(2177,0,17,25,66,644),
  (1665,0,25,194,138,66),(1665,0,17,202,1,1092),(1665,0,0,66,130,1676),(1665,0,0,66,130,1676),
  (2241,0,17,9,194,644),(2177,0,17,202,1,1092),(1665,0,17,202,130,66),(1665,0,0,66,138,1668),
  (1665,0,0,66,138,1668),(2241,0,17,66,202,130),(2177,0,17,202,66,130),(2257,0,0,130,206,1092),
  (1665,0,0,66,130,1677),(2241,0,17,1,206,1092),(2177,0,17,206,1,1092),(1665,17,9,206,130,1),
  (1616,0,25,1,66,1676),(2128,0,0,194,138,1092),(1616,0,0,194,138,1092),(2128,0,0,210,66,644),
  (1616,0,0,210,66,644),(1616,0,0,130,66,1676),(1616,0,25,1,66,1676),(2128,0,25,17,66,140),
  (1616,0,25,130,138,66),(1224,0,17,1,66,1676),(1224,0,17,1,202,1092),(2184,0,17,25,66,644),
  (1672,0,17,25,66,644),(1672,0,0,194,66,1676),(1672,0,0,194,66,1676),(2248,0,17,1,202,1092),
  (2184,0,17,25,66,644),(1672,0,17,194,138,66),(1672,0,17,202,1,1092),(1672,0,0,66,130,1676),
  (1672,0,0,66,130,1676),(2248,0,17,9,194,644),(2184,0,17,202,1,1092),(1672,0,17,202,130,66),
  (1672,0,0,66,138,1668),(1672,0,0,66,138,1668),(2248,0,17,66,202,130),(2184,0,17,202,66,130),
  (1672,0,0,66,130,1677),(2256,0,0,130,206,1092),(2248,0,17,1,206,1092),(2184,0,17,206,1,1092),
  (1672,9,17,206,130,1),(2184,0,17,25,66,140),(1672,0,17,25,66,140),(1672,0,1,25,66,1676),
  (1672,0,1,25,66,1676),(2184,0,17,25,66,140),(1672,0,130,25,138,66),(1672,0,17,202,1,1092),
  (1672,0,0,202,130,1092),(1672,0,0,202,130,1092),(2248,0,17,9,194,1092),(2184,0,17,202,1,1092),
  (1672,0,25,202,130,66),(1672,0,0,202,66,1668),(1672,0,0,202,66,1668),(2248,0,130,9,202,131),
  (2184,0,17,202,66,131),(1672,0,0,206,66,1668),(2256,0,0,214,66,644),(2248,0,130,0,206,1092),
  (2184,0,17,206,1,1092),(1672,9,17,206,130,1),(1672,0,1,66,17,1676),(1672,0,1,66,17,1676),
  (2248,0,17,66,25,140),(1672,0,130,202,17,66),(1672,0,0,66,138,1668),(1672,0,0,66,138,1668),
  (2248,0,17,66,202,131),(2184,0,130,202,9,131),(1672,0,0,66,142,1220),(2256,0,0,130,206,1092),
  (2248,0,17,1,206,1092),(2184,0,130,206,0,1092),(1672,9,25,194,142,1),(1672,0,0,66,130,1677),
  (2256,0,1,130,206,139),(2248,0,130,1,206,139),(2184,0,130,206,1,139),(2257,0,0,130,202,140),
  (1553,0,0,130,138,708),(1553,0,9,1,130,1676),(2065,0,17,194,9,644),(1553,0,25,130,138,67),
  (2256,0,0,130,202,140),(1616,0,25,1,130,1676),(2128,0,25,130,9,140),(1616,0,25,130,138,67),
  (2248,0,130,0,202,140),(2184,0,130,25,9,140),(1672,0,130,25,138,67),(2184,0,130,202,0,140),
  (1672,0,130,202,17,67),(17,0,0,0,1,66),(1,0,0,0,1,66),(1,0,0,0,1,66),
  (1,0,0,0,1,66),(1,0,0,0,66,1),(16,0,0,0,1,66),(8,0,0,0,1,66),
  (8,0,0,0,1,66),(8,0,0,0,66,1),(8,0,0,0,1,66),(8,0,0,0,1,66),
  (8,0,0,0,66,1),(8,0,0,1,9,1),(17,0,0,0,1,67),(16,0,0,0,1,67),
  (8,0,0,0,1,67),(8,0,0,1,0,67),(8,0,0,1,67,0),(209,0,0,0,66,644),
  (17,0,0,0,66,644),(17,0,0,0,66,644),(17,0,0,0,66,644),(17,0,0,0,1092,67),
  (129,0,0,0,66,644),(193,0,0,0,66,644),(129,0,0,0,66,644),(129,0,0,0,1092,67),
  (193,0,0,0,66,644),(129,0,0,0,66,644),(129,0,0,0,1092,67),(129,0,0,9,130,67),
  (209,0,0,0,66,644),(129,0,0,0,66,644),(193,0,0,0,66,644),(129,0,0,9,1,1092),
  (129,0,0,9,1092,1),(136,0,0,0,66,644),(136,0,0,0,66,644),(136,0,0,0,139,1092),
  (136,0,0,0,1092,139),(209,0,0,0,67,1093),(209,0,0,1,1604,1676),(209,0,0,1,1604,1676),
  (209,0,0,130,66,1676),(209,0,0,17,1604,140),(1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),
  (2065,0,0,25,1092,644),(1553,0,0,25,1092,644),(1553,0,0,1,1092,1676),(2065,0,0,25,1092,644),
  (1553,0,0,25,1092,644),(1553,0,0,210,66,644),(2257,0,0,17,1604,140),(1553,0,0,1,1092,1676),
  (1553,0,0,1,1092,1676),(2065,0,17,25,66,644),(1553,0,17,25,1092,67),(1665,0,0,1,644,1676),
  (1665,0,0,1,1092,1676),(1665,0,0,66,130,1676),(1665,0,0,9,644,1220),(2257,0,0,17,1604,644),
  (1616,0,0,1,1092,1676),(1672,0,0,1,1092,1676),(1672,0,0,66,130,1676),(1672,0,0,9,644,1220),
  (1672,0,0,1,644,1677),(1672,0,0,25,1092,644),(1672,0,0,202,130,1092),(1672,0,0,9,1092,1668),
  (1672,0,0,9,1092,1668),(1672,0,0,66,138,1668),(1672,0,0,66,139,1668),(1672,0,0,1,644,1677),
  (2257,0,0,17,708,140),(1553,0,0,1,644,1676),(1553,0,0,1,644,1676),(2065,0,17,25,67,644),
  (1553,0,17,25,644,67),(17,0,0,0,1,66),(1,0,0,0,1,66),(1,0,0,0,1,66),
  (1,0,0,0,1,66),(1,0,0,0,66,1),(16,0,0,0,1,66),(8,0,0,0,1,66),
  (8,0,0,0,1,66),(8,0,0,0,66,1),(8,0,0,0,1,66),(8,0,0,0,66,1),
  (8,0,0,1,9,1),(17,0,0,0,1,67),(16,0,0,0,1,67),(8,0,0,0,1,67),
  (8,0,0,1,0,67),(8,0,0,1,67,0),(17,0,0,0,66,644),(129,0,0,0,66,644),
  (193,0,0,0,66,644),(129,0,0,0,66,644),(129,0,0,0,1092,67),(129,0,0,0,66,644),
  (136,0,0,0,66,644),(1553,0,0,1,1092,1676),(1553,0,0,1,1092,1676),(1616,0,0,1,1092,1676),
  (1553,0,0,1,644,1676)
]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem m89_plans_len : allValidStates.length = m89PlansPacked.length := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
private theorem m89_plans_ok :
    (allValidStates.zip m89PlansPacked).all (fun x => validPlan x.1.1 x.1.2 x.2) = true := by
  decide +kernel
private lemma card_R1_bound {L : Space} (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11) :
    let W := (TSet L).biUnion id
    let R1 := W.filter fun v => deg (TSet L) v = 1
    3 * (TSet L).card ≤ (11 - R1.card).choose 2 + 2 * R1.card := by
  intro W R1
  let U := W \ R1
  have hR1sub : R1 ⊆ W := filter_subset _ _
  have hUcard : U.card = 11 - R1.card := by rw [card_sdiff_of_subset hR1sub, hsupp]
  have hlinT : Linear (TSet L) := fun a ha b hb => hlin a (mem_filter.mp ha).1 b (mem_filter.mp hb).1
  have hchoose := sum_choose_two_triples_le hlinT U
  rw [hUcard] at hchoose
  have hsum_R1 : ∑ t ∈ TSet L, (t ∩ R1).card = R1.card := by
    have h1 : ∑ t ∈ TSet L, (t ∩ R1).card = ∑ v ∈ R1, deg (TSet L) v := by
      trans (∑ t ∈ TSet L, ∑ v ∈ R1, if v ∈ t then 1 else 0)
      · refine sum_congr rfl fun t _ => ?_
        rw [← card_filter]; congr 1; ext v; simp [and_comm]
      · rw [sum_comm]; refine sum_congr rfl fun v _ => ?_
        rw [← card_filter]
    rw [h1]
    calc ∑ v ∈ R1, deg (TSet L) v = ∑ _v ∈ R1, 1 := sum_congr rfl fun v hv => (mem_filter.mp hv).2
      _ = R1.card := by simp
  have hpt : ∀ t ∈ TSet L, 3 ≤ (t ∩ U).card.choose 2 + 2 * (t ∩ R1).card := by
    intro t ht
    have ht3 : t.card = 3 := triple_card_eq3 hmax ht
    have htW : t ⊆ W := fun v hv => mem_biUnion.mpr ⟨t, ht, hv⟩
    have hsplit : (t ∩ U).card + (t ∩ R1).card = 3 := by
      rw [← card_union_of_disjoint (by
        rw [disjoint_left]; intro v h1 h2; exact (mem_sdiff.mp (mem_inter.mp h1).2).2 (mem_inter.mp h2).2),
        ← inter_union_distrib_left, sdiff_union_of_subset hR1sub, inter_eq_left.mpr htW, ht3]
    have ha_le : (t ∩ R1).card ≤ 3 := by omega
    have hUeq : (t ∩ U).card = 3 - (t ∩ R1).card := by omega
    rw [hUeq]; generalize (t ∩ R1).card = a at ha_le ⊢
    interval_cases a <;> decide
  calc 3 * (TSet L).card = ∑ _t ∈ TSet L, 3 := by simp [mul_comm]
    _ ≤ ∑ t ∈ TSet L, ((t ∩ U).card.choose 2 + 2 * (t ∩ R1).card) := sum_le_sum hpt
    _ = (∑ t ∈ TSet L, (t ∩ U).card.choose 2) + 2 * (∑ t ∈ TSet L, (t ∩ R1).card) := by
        rw [sum_add_distrib, ← mul_sum]
    _ ≤ (11 - R1.card).choose 2 + 2 * R1.card := by rw [hsum_R1]; omega
private lemma card_R1_le_of_m89 {L : Space} (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11) (hm8 : 8 ≤ (TSet L).card) :
    let W := (TSet L).biUnion id
    let R1 := W.filter fun v => deg (TSet L) v = 1
    R1.card ≤ (if (TSet L).card = 8 then 5 else 4) := by
  intro W R1
  have hb : 3 * (TSet L).card ≤ (11 - R1.card).choose 2 + 2 * R1.card := card_R1_bound hlin hmax hsupp
  have hle11 : R1.card ≤ 11 := by rw [← hsupp]; exact card_le_card (filter_subset _ _)
  split_ifs with h8
  · rw [h8] at hb
    by_contra hgt; push Not at hgt
    have : 6 ≤ R1.card := by omega
    have hle24 : 24 ≤ (11 - R1.card).choose 2 + 2 * R1.card := by omega
    generalize R1.card = r at hle11 this hle24
    interval_cases r <;> simp [Nat.choose] at hle24
  · have h9 : 9 ≤ (TSet L).card := by omega
    by_contra hgt; push Not at hgt
    have : 5 ≤ R1.card := by omega
    have hle27 : 27 ≤ (11 - R1.card).choose 2 + 2 * R1.card := by omega
    generalize R1.card = r at hle11 this hle27
    interval_cases r <;> simp [Nat.choose] at hle27
private lemma color_of_k5_star_plan {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hW : ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v)
    {c : ↑(TSet L) → Fin 5}
    (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {N₀ : Fin 5 → Space} (hN₀ : Compatible L c N₀)
    (hv₀_deg : deg (PSet L \ Absorbed N₀) v₀ ≤ 6)
    (hR1_deg : ∀ v : Point, deg (TSet L) v = 1 → deg (PSet L \ Absorbed N₀) v ≤ 7)
    (hR1_B : (univ.filter fun v : Point => deg (TSet L) v = 1 ∧ deg (PSet L \ Absorbed N₀) v = 7).card ≤ 1) :
    Colorable L := by
  let E₀ := PSet L \ Absorbed N₀
  have hdeg : ∀ v : Point, deg E₀ v ≤ 7 := by
    intro v
    by_cases hv : v = v₀
    · subst hv; exact hv₀_deg.trans (by omega)
    · by_cases hd1 : deg (TSet L) v = 1
      · exact hR1_deg v hd1
      · have hd2 : 2 ≤ deg (TSet L) v := by have := hW v hv; omega
        have hp := deg_pair_add_two_triple hsize hlin hcov hmax v
        have hle : deg E₀ v ≤ deg (PSet L) v := card_le_card (filter_subset_filter _ sdiff_subset)
        omega
  refine color_of_hard_seed hsize hlin hcov hmax (k := 5) (by decide) hc hN₀ hdeg ?_
  intro B hB hne
  let Z := univ.filter fun v : Point => deg (TSet L) v = 1 ∧ deg E₀ v = 7
  have hZ1 : Z.card ≤ 1 := hR1_B
  let Ehard := E₀.filter fun e => e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 5
  have hEhard2 : ∀ e ∈ Ehard, e.card = 2 := fun e he => (mem_filter.mp (mem_sdiff.mp (mem_filter.mp he).1).1).2
  have hhitZ : ∀ e ∈ Ehard, ∃ z ∈ Z, z ∈ e := by
    intro e he
    obtain ⟨heE₀, heB, hsum5⟩ := mem_filter.mp he
    obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp (hEhard2 e he)
    rw [sum_insert (by simp [huv]), sum_singleton] at hsum5
    have huB : deg E₀ u = 7 := (mem_filter.mp (hB (heB (by simp)))).2
    have hvB : deg E₀ v = 7 := (mem_filter.mp (hB (heB (by simp)))).2
    have hu0 : u ≠ v₀ := fun h => by subst h; change deg E₀ u ≤ 6 at hv₀_deg; omega
    have hv0 : v ≠ v₀ := fun h => by subst h; change deg E₀ v ≤ 6 at hv₀_deg; omega
    have hdu1 : 1 ≤ deg (TSet L) u := hW u hu0
    have hdv1 : 1 ≤ deg (TSet L) v := hW v hv0
    by_cases hdu : deg (TSet L) u = 1
    · exact ⟨u, mem_filter.mpr ⟨mem_univ _, hdu, huB⟩, by simp⟩
    · have hdv : deg (TSet L) v = 1 := by omega
      exact ⟨v, mem_filter.mpr ⟨mem_univ _, hdv, hvB⟩, by simp⟩
  have hfilt_eq : ∀ x : Point, (E₀.filter fun e => x ∈ e ∧ e ⊆ B ∧ 2 + (∑ w ∈ e, deg (TSet L) w) ≤ 5) =
      Ehard.filter fun e => x ∈ e ∧ e ⊆ B := fun x => by
    ext e; simp only [Ehard, mem_filter]; tauto
  by_cases hZ0 : Z.card = 0
  · obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, ?_⟩
    rw [hfilt_eq]
    have hemp : (Ehard.filter fun e => x ∈ e ∧ e ⊆ B) = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro e he
      obtain ⟨z, hz, _⟩ := hhitZ e (mem_filter.mp he).1
      rw [card_eq_zero.mp hZ0] at hz; exact notMem_empty _ hz
    rw [hemp, card_empty]; omega
  · obtain ⟨z, hz⟩ := card_eq_one.mp (by omega : Z.card = 1)
    obtain ⟨x, hx, hxf⟩ := forest_of_star_cover hne hEhard2 (u := z) fun e he _ => by
      obtain ⟨w, hwZ, hwe⟩ := hhitZ e he
      rw [hz, mem_singleton] at hwZ; exact hwZ ▸ hwe
    exact ⟨x, hx, by rw [hfilt_eq]; exact hxf⟩
private lemma class_card_le_three {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (γ : Fin 5) :
    ((TSet L).attach.filter fun A => c A = γ).card ≤ 3 := by
  let C := (TSet L).attach.filter fun A => c A = γ
  have hdisj : (C : Set ↑(TSet L)).PairwiseDisjoint fun A => A.1 := by
    intro A hA B hB hAB
    change Disjoint A.1 B.1
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hmeet
    exact hc A B hAB hmeet ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  have hsub : C.biUnion (fun A => A.1) ⊆ (TSet L).biUnion id := fun v hv => by
    obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hv; exact mem_biUnion.mpr ⟨A.1, A.2, hvA⟩
  have hcard : 3 * C.card = (C.biUnion fun A => A.1).card := by
    rw [card_biUnion hdisj]
    calc 3 * C.card = ∑ _A ∈ C, 3 := by simp [mul_comm]
      _ = ∑ A ∈ C, A.1.card := sum_congr rfl fun A _ => (triple_card_eq3 hmax A.2).symm
  have hle : (C.biUnion fun A => A.1).card ≤ 11 := hsupp ▸ card_le_card hsub
  change C.card ≤ 3; omega
private lemma nonempty_classes_five_col {L : Space} (hm5 : 5 ≤ (TSet L).card)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ c' : ↑(TSet L) → Fin 5,
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B) ∧
      (∀ γ : Fin 5, 1 ≤ ((TSet L).attach.filter fun A => c' A = γ).card) := by
  suffices h : ∀ k (c : ↑(TSet L) → Fin 5),
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) →
      (univ.filter fun γ : Fin 5 => ((TSet L).attach.filter fun A => c A = γ).card = 0).card = k →
      ∃ c' : ↑(TSet L) → Fin 5,
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B) ∧
        (∀ γ : Fin 5, 1 ≤ ((TSet L).attach.filter fun A => c' A = γ).card) from
    h _ c hc rfl
  intro k
  induction k with
  | zero =>
    intro c hc hk
    refine ⟨c, hc, fun γ => ?_⟩
    by_contra hlt; push Not at hlt
    have h0 : ((TSet L).attach.filter fun A => c A = γ).card = 0 := by omega
    have hmem : γ ∈ univ.filter fun γ : Fin 5 => ((TSet L).attach.filter fun A => c A = γ).card = 0 :=
      mem_filter.mpr ⟨mem_univ _, h0⟩
    rw [card_eq_zero.mp hk] at hmem; exact notMem_empty _ hmem
  | succ k ih =>
    intro c hc hk
    let Z := univ.filter fun γ : Fin 5 => ((TSet L).attach.filter fun A => c A = γ).card = 0
    obtain ⟨γ₀, hγ₀⟩ := card_pos.mp (by rw [hk]; omega : 0 < Z.card)
    have hγ₀_emp : ((TSet L).attach.filter fun A => c A = γ₀).card = 0 := (mem_filter.mp hγ₀).2
    have hsum : ∑ γ : Fin 5, ((TSet L).attach.filter fun A => c A = γ).card = (TSet L).card := by
      have h1 := card_eq_sum_card_fiberwise (f := c) (s := (TSet L).attach) (t := (univ : Finset (Fin 5))) (fun _ _ => mem_univ _)
      rw [card_attach] at h1; exact h1.symm
    obtain ⟨γ₁, hγ₁⟩ : ∃ γ₁ : Fin 5, 2 ≤ ((TSet L).attach.filter fun A => c A = γ₁).card := by
      by_contra hall; push Not at hall
      have hle : ∑ γ : Fin 5, ((TSet L).attach.filter fun A => c A = γ).card ≤ 4 := by
        have hsplit := add_sum_erase (univ : Finset (Fin 5)) (fun γ => ((TSet L).attach.filter fun A => c A = γ).card) (mem_univ γ₀)
        have her : ∑ γ ∈ (univ : Finset (Fin 5)).erase γ₀, ((TSet L).attach.filter fun A => c A = γ).card ≤
            ∑ _γ ∈ (univ : Finset (Fin 5)).erase γ₀, 1 := sum_le_sum fun γ _ => by have := hall γ; omega
        rw [sum_const, smul_eq_mul, card_erase_of_mem (mem_univ γ₀), card_univ, Fintype.card_fin] at her
        omega
      omega
    obtain ⟨A₀, hA₀⟩ := card_pos.mp (by omega : 0 < ((TSet L).attach.filter fun A => c A = γ₁).card)
    have hA₀c : c A₀ = γ₁ := (mem_filter.mp hA₀).2
    have hγ01 : γ₀ ≠ γ₁ := fun h => by rw [h] at hγ₀_emp; omega
    let c' : ↑(TSet L) → Fin 5 := fun A => if A = A₀ then γ₀ else c A
    have hc' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B := by
      intro A B hAB hmeet heq
      have hno0 : ∀ X : ↑(TSet L), c X ≠ γ₀ := fun X hX => by
        have : X ∈ (TSet L).attach.filter fun A => c A = γ₀ := mem_filter.mpr ⟨mem_attach _ _, hX⟩
        rw [card_eq_zero.mp hγ₀_emp] at this; exact notMem_empty _ this
      by_cases hA : A = A₀ <;> by_cases hB : B = A₀
      · exact hAB (hA.trans hB.symm)
      · simp only [c', if_pos hA, if_neg hB] at heq; exact hno0 B heq.symm
      · simp only [c', if_neg hA, if_pos hB] at heq; exact hno0 A heq
      · simp only [c', if_neg hA, if_neg hB] at heq; exact hc A B hAB hmeet heq
    have hZ'_eq : (univ.filter fun γ : Fin 5 => ((TSet L).attach.filter fun A => c' A = γ).card = 0) = Z.erase γ₀ := by
      ext γ; simp only [Z, mem_filter, mem_erase, mem_univ, true_and]
      by_cases hγ : γ = γ₀
      · have hpos : 0 < ((TSet L).attach.filter fun A => c' A = γ).card := by
          rw [hγ]; exact
          card_pos.mpr ⟨A₀, mem_filter.mpr ⟨mem_attach _ _, by simp [c']⟩⟩
        constructor
        · intro h; omega
        · rintro ⟨h, _⟩; exact absurd hγ h
      · by_cases hγ1 : γ = γ₁
        · have hpos : 0 < ((TSet L).attach.filter fun A => c' A = γ).card := by
            rw [hγ1]
            have hsub : (((TSet L).attach.filter fun A => c A = γ₁).erase A₀) ⊆
                ((TSet L).attach.filter fun A => c' A = γ₁) := by
              intro A hA; obtain ⟨hAne, hAf⟩ := mem_erase.mp hA
              exact mem_filter.mpr ⟨mem_attach _ _, by simp [c', hAne, (mem_filter.mp hAf).2]⟩
            have hge1 : 1 ≤ (((TSet L).attach.filter fun A => c A = γ₁).erase A₀).card := by
              rw [card_erase_of_mem hA₀]; omega
            exact lt_of_lt_of_le (by omega) (card_le_card hsub)
          constructor
          · intro h; omega
          · rintro ⟨_, h⟩; rw [hγ1] at h; omega
        · have heq_f : ((TSet L).attach.filter fun A => c' A = γ) = ((TSet L).attach.filter fun A => c A = γ) := by
            ext A; simp only [c', mem_filter, mem_attach, true_and]
            by_cases hA : A = A₀
            · subst hA; simp [hA₀c, Ne.symm hγ, Ne.symm hγ1]
            · simp [hA]
          rw [heq_f]; exact ⟨fun h => ⟨hγ, h⟩, fun h => h.2⟩
    refine ih c' hc' ?_
    rw [hZ'_eq, card_erase_of_mem hγ₀, hk]; rfl
private lemma sort_fin5 (f : Fin 5 → ℕ) :
    ∃ σ : Equiv.Perm (Fin 5), ∀ i j : Fin 5, i ≤ j → f (σ j) ≤ f (σ i) := by
  let score (σ : Equiv.Perm (Fin 5)) : ℕ := ∑ i : Fin 5, (5 - i.val) * f (σ i)
  obtain ⟨σ, _, hmax⟩ := exists_max_image (univ : Finset (Equiv.Perm (Fin 5))) score univ_nonempty
  refine ⟨σ, fun i j hij => ?_⟩
  by_contra hlt; push Not at hlt
  have hij_lt : i < j := lt_of_le_of_ne hij (fun h => by subst h; omega)
  let τ : Equiv.Perm (Fin 5) := σ * Equiv.swap i j
  have hle := hmax τ (mem_univ τ)
  have hdiff : score σ < score τ := by
    have hsplit : ∀ g : Fin 5 → ℕ, ∑ k : Fin 5, g k = g i + g j + ∑ k ∈ ((univ : Finset (Fin 5)).erase i).erase j, g k := by
      intro g
      rw [← add_sum_erase (univ : Finset (Fin 5)) g (mem_univ i)]
      have hj_er : j ∈ (univ : Finset (Fin 5)).erase i := mem_erase.mpr ⟨hij_lt.ne', mem_univ j⟩
      rw [← add_sum_erase ((univ : Finset (Fin 5)).erase i) g hj_er]; ring
    have hrest : ∑ k ∈ ((univ : Finset (Fin 5)).erase i).erase j, (5 - k.val) * f (σ k) =
        ∑ k ∈ ((univ : Finset (Fin 5)).erase i).erase j, (5 - k.val) * f (τ k) := by
      refine sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := (mem_erase.mp hk).1
      have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
      simp only [τ, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hki hkj]
    have h1 := hsplit (fun k => (5 - k.val) * f (σ k))
    have h2 := hsplit (fun k => (5 - k.val) * f (τ k))
    have hτi : τ i = σ j := by simp [τ]
    have hτj : τ j = σ i := by simp [τ]
    rw [hτi, hτj] at h2
    have hi5 : i.val < j.val := hij_lt
    have hj5 : j.val < 5 := j.isLt
    have hsublt : 5 - j.val < 5 - i.val := by omega
    change ∑ k : Fin 5, (5 - k.val) * f (σ k) < ∑ k : Fin 5, (5 - k.val) * f (τ k)
    rw [h1, h2, hrest]
    nlinarith
  omega
private lemma rebalance_five_col {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    (hm8 : 8 ≤ (TSet L).card) (hm9 : (TSet L).card ≤ 9)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B) :
    ∃ (p : ℕ) (c' : ↑(TSet L) → Fin 5),
      p < 5 ∧ profM p = (TSet L).card ∧
      (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B) ∧
      (∀ γ : Fin 5, ((TSet L).attach.filter fun A => c' A = γ).card = profSz p γ.val) := by
  obtain ⟨c1, hc1, hge1⟩ := nonempty_classes_five_col (by omega) hc
  let f (γ : Fin 5) : ℕ := ((TSet L).attach.filter fun A => c1 A = γ).card
  obtain ⟨σ, hsort⟩ := sort_fin5 f
  let c' : ↑(TSet L) → Fin 5 := fun A => σ.symm (c1 A)
  have hc' : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c' A ≠ c' B :=
    fun A B hAB hm heq => hc1 A B hAB hm (σ.symm.injective heq)
  have hcard_eq : ∀ γ : Fin 5, ((TSet L).attach.filter fun A => c' A = γ).card = f (σ γ) := fun γ => by
    congr 1; ext A; simp only [c', mem_filter, mem_attach, true_and]
    exact ⟨fun h => by rw [← h, Equiv.apply_symm_apply], fun h => by rw [h, Equiv.symm_apply_apply]⟩
  have hsum : f (σ 0) + f (σ 1) + f (σ 2) + f (σ 3) + f (σ 4) = (TSet L).card := by
    have h1 := card_eq_sum_card_fiberwise (f := c') (s := (TSet L).attach) (t := (univ : Finset (Fin 5))) (fun _ _ => mem_univ _)
    rw [card_attach, Fin.sum_univ_five] at h1
    simp only [hcard_eq] at h1; omega
  have hb0 : 1 ≤ f (σ 0) ∧ f (σ 0) ≤ 3 := ⟨hge1 _, class_card_le_three hmax hsupp hc1 _⟩
  have hb1 : 1 ≤ f (σ 1) ∧ f (σ 1) ≤ 3 := ⟨hge1 _, class_card_le_three hmax hsupp hc1 _⟩
  have hb2 : 1 ≤ f (σ 2) ∧ f (σ 2) ≤ 3 := ⟨hge1 _, class_card_le_three hmax hsupp hc1 _⟩
  have hb3 : 1 ≤ f (σ 3) ∧ f (σ 3) ≤ 3 := ⟨hge1 _, class_card_le_three hmax hsupp hc1 _⟩
  have hb4 : 1 ≤ f (σ 4) ∧ f (σ 4) ≤ 3 := ⟨hge1 _, class_card_le_three hmax hsupp hc1 _⟩
  have hs01 : f (σ 1) ≤ f (σ 0) := hsort 0 1 (by decide)
  have hs12 : f (σ 2) ≤ f (σ 1) := hsort 1 2 (by decide)
  have hs23 : f (σ 3) ≤ f (σ 2) := hsort 2 3 (by decide)
  have hs34 : f (σ 4) ≤ f (σ 3) := hsort 3 4 (by decide)
  have hcheck : ∀ p : ℕ, p < 5 → profM p = (TSet L).card →
      f (σ 0) = profSz p 0 → f (σ 1) = profSz p 1 → f (σ 2) = profSz p 2 →
      f (σ 3) = profSz p 3 → f (σ 4) = profSz p 4 →
      ∃ (p' : ℕ) (c'' : ↑(TSet L) → Fin 5), p' < 5 ∧ profM p' = (TSet L).card ∧
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c'' A ≠ c'' B) ∧
        (∀ γ : Fin 5, ((TSet L).attach.filter fun A => c'' A = γ).card = profSz p' γ.val) := by
    intro p hp hpm h0 h1 h2 h3 h4
    refine ⟨p, c', hp, hpm, hc', fun γ => ?_⟩
    rw [hcard_eq]; fin_cases γ <;> assumption
  rcases hb0 with ⟨h0l, h0u⟩; rcases hb1 with ⟨h1l, h1u⟩; rcases hb2 with ⟨h2l, h2u⟩
  rcases hb3 with ⟨h3l, h3u⟩; rcases hb4 with ⟨h4l, h4u⟩
  have hm89 : (TSet L).card = 8 ∨ (TSet L).card = 9 := by omega
  rcases hm89 with hm | hm
  · by_cases h0 : f (σ 0) = 2
    · exact hcheck 0 (by decide) (by simp [profM, hm]) h0 (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega)
    · exact hcheck 1 (by decide) (by simp [profM, hm]) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega)
  · by_cases h0 : f (σ 0) = 2
    · exact hcheck 2 (by decide) (by simp [profM, hm]) h0 (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega)
    · by_cases h1 : f (σ 1) = 2
      · exact hcheck 3 (by decide) (by simp [profM, hm]) (by simp [profSz]; omega) h1 (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega)
      · exact hcheck 4 (by decide) (by simp [profM, hm]) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega) (by simp [profSz]; omega)
private abbrev SCol (L : Space) (c : ↑(TSet L) → Fin 5) (γ : Fin 5) : Block :=
  ((TSet L).attach.filter fun A => c A = γ).biUnion fun A => A.1
private lemma SCol_card {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (γ : Fin 5) :
    (SCol L c γ).card = 3 * ((TSet L).attach.filter fun A => c A = γ).card := by
  let C := (TSet L).attach.filter fun A => c A = γ
  have hdisj : (C : Set ↑(TSet L)).PairwiseDisjoint fun A => A.1 := by
    intro A hA B hB hAB; change Disjoint A.1 B.1
    rw [disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty]
    intro hmeet; exact hc A B hAB hmeet ((mem_filter.mp hA).2.trans (mem_filter.mp hB).2.symm)
  rw [SCol, card_biUnion hdisj]
  calc ∑ A ∈ C, A.1.card = ∑ _A ∈ C, 3 := sum_congr rfl fun A _ => triple_card_eq3 hmax A.2
    _ = 3 * C.card := by simp [mul_comm]
private lemma SCol_sub_W {L : Space} (c : ↑(TSet L) → Fin 5) (γ : Fin 5) :
    SCol L c γ ⊆ (TSet L).biUnion id := fun v hv => by
  obtain ⟨A, _, hvA⟩ := mem_biUnion.mp hv; exact mem_biUnion.mpr ⟨A.1, A.2, hvA⟩
private lemma SCol_inter_le_four {L : Space} (hlin : Linear L)
    {c : ↑(TSet L) → Fin 5}
    {γ₁ γ₂ : Fin 5} (hne : γ₁ ≠ γ₂)
    (h1 : ((TSet L).attach.filter fun A => c A = γ₁).card ≤ 2)
    (h2 : ((TSet L).attach.filter fun A => c A = γ₂).card ≤ 2) :
    (SCol L c γ₁ ∩ SCol L c γ₂).card ≤ 4 := by
  let C1 := (TSet L).attach.filter fun A => c A = γ₁
  let C2 := (TSet L).attach.filter fun A => c A = γ₂
  have hsub : SCol L c γ₁ ∩ SCol L c γ₂ ⊆ C1.biUnion fun A => C2.biUnion fun B => A.1 ∩ B.1 := by
    intro v hv
    obtain ⟨h1m, h2m⟩ := mem_inter.mp hv
    obtain ⟨A, hA, hvA⟩ := mem_biUnion.mp h1m
    obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp h2m
    exact mem_biUnion.mpr ⟨A, hA, mem_biUnion.mpr ⟨B, hB, mem_inter.mpr ⟨hvA, hvB⟩⟩⟩
  calc (SCol L c γ₁ ∩ SCol L c γ₂).card
      ≤ (C1.biUnion fun A => C2.biUnion fun B => A.1 ∩ B.1).card := card_le_card hsub
    _ ≤ ∑ A ∈ C1, (C2.biUnion fun B => A.1 ∩ B.1).card := card_biUnion_le
    _ ≤ ∑ A ∈ C1, ∑ B ∈ C2, (A.1 ∩ B.1).card := sum_le_sum fun _ _ => card_biUnion_le
    _ ≤ ∑ _A ∈ C1, ∑ _B ∈ C2, 1 := sum_le_sum fun A hA => sum_le_sum fun B hB => by
        have hAB : A.1 ≠ B.1 := fun h => hne ((mem_filter.mp hA).2.symm.trans (by rw [Subtype.ext h]; exact (mem_filter.mp hB).2))
        exact hlin A.1 (mem_filter.mp A.2).1 B.1 (mem_filter.mp B.2).1 hAB
    _ = C1.card * C2.card := by simp
    _ ≤ 2 * 2 := Nat.mul_le_mul h1 h2
private lemma two_sz2_distinct_nbrs {L : Space} (hlin : Linear L) (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    {γ₁ γ₂ : Fin 5} (hne : γ₁ ≠ γ₂)
    (h1 : ((TSet L).attach.filter fun A => c A = γ₁).card = 2)
    (h2 : ((TSet L).attach.filter fun A => c A = γ₂).card = 2)
    (t : Block) (ht3 : t.card = 3) (w₁ w₂ : Point) :
    let W := (TSet L).biUnion id
    ∃ z₁ ∈ W \ (t ∪ SCol L c γ₁ ∪ {w₁}), ∃ z₂ ∈ W \ (t ∪ SCol L c γ₂ ∪ {w₂}), z₁ ≠ z₂ := by
  intro W
  let A1 := W \ (t ∪ SCol L c γ₁ ∪ {w₁})
  let A2 := W \ (t ∪ SCol L c γ₂ ∪ {w₂})
  have hS1 : (SCol L c γ₁).card = 6 := by rw [SCol_card hmax hc γ₁, h1]
  have hS2 : (SCol L c γ₂).card = 6 := by rw [SCol_card hmax hc γ₂, h2]
  have hA1_pos : 1 ≤ A1.card := by
    have hle : (t ∪ SCol L c γ₁ ∪ {w₁}).card ≤ 10 := by
      calc (t ∪ SCol L c γ₁ ∪ {w₁}).card ≤ (t ∪ SCol L c γ₁).card + ({w₁} : Block).card := card_union_le _ _
        _ ≤ t.card + (SCol L c γ₁).card + 1 := by have := card_union_le t (SCol L c γ₁); simp at *; omega
        _ = 10 := by omega
    have hsub := le_card_sdiff (t ∪ SCol L c γ₁ ∪ {w₁}) W
    have hW11 : W.card = 11 := hsupp
    change 1 ≤ (W \ (t ∪ SCol L c γ₁ ∪ {w₁})).card; omega
  have hA2_pos : 1 ≤ A2.card := by
    have hle : (t ∪ SCol L c γ₂ ∪ {w₂}).card ≤ 10 := by
      calc (t ∪ SCol L c γ₂ ∪ {w₂}).card ≤ (t ∪ SCol L c γ₂).card + ({w₂} : Block).card := card_union_le _ _
        _ ≤ t.card + (SCol L c γ₂).card + 1 := by have := card_union_le t (SCol L c γ₂); simp at *; omega
        _ = 10 := by omega
    have hsub := le_card_sdiff (t ∪ SCol L c γ₂ ∪ {w₂}) W
    have hW11 : W.card = 11 := hsupp
    change 1 ≤ (W \ (t ∪ SCol L c γ₂ ∪ {w₂})).card; omega
  by_cases h2gt : 2 ≤ A2.card
  · obtain ⟨z₁, hz₁⟩ := card_pos.mp hA1_pos
    obtain ⟨z₂, hz₂⟩ := card_pos.mp (by
      by_cases hm : z₁ ∈ A2
      · rw [card_erase_of_mem hm]; omega
      · rw [erase_eq_of_notMem hm]; omega : 0 < (A2.erase z₁).card)
    exact ⟨z₁, hz₁, z₂, mem_of_mem_erase hz₂, (mem_erase.mp hz₂).1.symm⟩
  · by_cases h1gt : 2 ≤ A1.card
    · obtain ⟨z₂, hz₂⟩ := card_pos.mp hA2_pos
      obtain ⟨z₁, hz₁⟩ := card_pos.mp (by
        by_cases hm : z₂ ∈ A1
        · rw [card_erase_of_mem hm]; omega
        · rw [erase_eq_of_notMem hm]; omega : 0 < (A1.erase z₂).card)
      exact ⟨z₁, mem_of_mem_erase hz₁, z₂, hz₂, (mem_erase.mp hz₁).1⟩
    ·
      obtain ⟨z₁, hz₁⟩ := card_eq_one.mp (by omega : A1.card = 1)
      obtain ⟨z₂, hz₂⟩ := card_eq_one.mp (by omega : A2.card = 1)
      have hz1m : z₁ ∈ A1 := hz₁ ▸ mem_singleton_self z₁
      have hz2m : z₂ ∈ A2 := hz₂ ▸ mem_singleton_self z₂
      by_cases hne12 : z₁ ≠ z₂
      · exact ⟨z₁, hz1m, z₂, hz2m, hne12⟩
      · exfalso
        push Not at hne12; subst hne12
        have hdisj_t1 : Disjoint t (SCol L c γ₁) := by
          rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
          by_contra hpos
          have hcu := card_union_add_card_inter t (SCol L c γ₁)
          have hle9 : (t ∪ SCol L c γ₁ ∪ {w₁}).card ≤ 9 := by
            have h1' := card_union_le (t ∪ SCol L c γ₁) {w₁}
            rw [card_singleton] at h1'; omega
          have hsd := le_card_sdiff (t ∪ SCol L c γ₁ ∪ {w₁}) W
          have hW11 : W.card = 11 := hsupp
          have hA1_le1 : (W \ (t ∪ SCol L c γ₁ ∪ {w₁})).card ≤ 1 := by change A1.card ≤ 1; omega
          omega
        have hdisj_t2 : Disjoint t (SCol L c γ₂) := by
          rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]
          by_contra hpos
          have hcu := card_union_add_card_inter t (SCol L c γ₂)
          have hle9 : (t ∪ SCol L c γ₂ ∪ {w₂}).card ≤ 9 := by
            have h1' := card_union_le (t ∪ SCol L c γ₂) {w₂}
            rw [card_singleton] at h1'; omega
          have hsd := le_card_sdiff (t ∪ SCol L c γ₂ ∪ {w₂}) W
          have hW11 : W.card = 11 := hsupp
          have hA2_le1 : (W \ (t ∪ SCol L c γ₂ ∪ {w₂})).card ≤ 1 := by change A2.card ≤ 1; omega
          omega
        have htW : t ⊆ W := by
          by_contra hnot
          obtain ⟨x, hxt, hxW⟩ := not_subset.mp hnot
          have hsub9 : (W ∩ (t ∪ SCol L c γ₁ ∪ {w₁})) ⊆ (t.erase x) ∪ SCol L c γ₁ ∪ {w₁} := by
            intro y hy; obtain ⟨hyW, hyu⟩ := mem_inter.mp hy
            simp only [mem_union, mem_singleton] at hyu ⊢
            rcases hyu with (hyt | hyS) | rfl
            · exact Or.inl (Or.inl (mem_erase.mpr ⟨fun h => hxW (h ▸ hyW), hyt⟩))
            · exact Or.inl (Or.inr hyS)
            · exact Or.inr rfl
          have hle9 : (W ∩ (t ∪ SCol L c γ₁ ∪ {w₁})).card ≤ 9 := by
            calc _ ≤ ((t.erase x) ∪ SCol L c γ₁ ∪ {w₁}).card := card_le_card hsub9
              _ ≤ (t.erase x).card + (SCol L c γ₁).card + 1 := by
                  have h1' := card_union_le ((t.erase x) ∪ SCol L c γ₁) {w₁}
                  have h2' := card_union_le (t.erase x) (SCol L c γ₁); simp at *; omega
              _ = 9 := by rw [card_erase_of_mem hxt, ht3, hS1]
          have hsd : W \ (t ∪ SCol L c γ₁ ∪ {w₁}) = W \ (W ∩ (t ∪ SCol L c γ₁ ∪ {w₁})) := by
            ext y; simp only [mem_sdiff, mem_inter]; tauto
          have hcardA1 : A1.card = W.card - (W ∩ (t ∪ SCol L c γ₁ ∪ {w₁})).card := by
            change (W \ (t ∪ SCol L c γ₁ ∪ {w₁})).card = _
            rw [hsd, card_sdiff_of_subset inter_subset_left]
          have hW11 : W.card = 11 := hsupp; omega
        have hsub7 : SCol L c γ₁ ∪ SCol L c γ₂ ⊆ W \ (t ∪ {z₁}) := by
          intro y hy
          have hz1_not1 : z₁ ∉ SCol L c γ₁ := fun h => (mem_sdiff.mp hz1m).2 (by simp [h])
          have hz1_not2 : z₁ ∉ SCol L c γ₂ := fun h => (mem_sdiff.mp hz2m).2 (by simp [h])
          rcases mem_union.mp hy with h1m | h2m
          · refine mem_sdiff.mpr ⟨SCol_sub_W c γ₁ h1m, fun hu => ?_⟩
            rcases mem_union.mp hu with hyt | hyz
            · exact disjoint_left.mp hdisj_t1 hyt h1m
            · exact hz1_not1 (mem_singleton.mp hyz ▸ h1m)
          · refine mem_sdiff.mpr ⟨SCol_sub_W c γ₂ h2m, fun hu => ?_⟩
            rcases mem_union.mp hu with hyt | hyz
            · exact disjoint_left.mp hdisj_t2 hyt h2m
            · exact hz1_not2 (mem_singleton.mp hyz ▸ h2m)
        have htz_sub : t ∪ {z₁} ⊆ W := union_subset htW (singleton_subset_iff.mpr (mem_sdiff.mp hz1m).1)
        have hz1_nt : z₁ ∉ t := fun h => (mem_sdiff.mp hz1m).2 (by simp [h])
        have htz4 : (t ∪ {z₁}).card = 4 := by rw [union_comm, ← insert_eq, card_insert_of_notMem hz1_nt, ht3]
        have hle7 : (SCol L c γ₁ ∪ SCol L c γ₂).card ≤ 7 := by
          have := card_le_card hsub7; rw [card_sdiff_of_subset htz_sub, hsupp, htz4] at this; exact this
        have hcu := card_union_add_card_inter (SCol L c γ₁) (SCol L c γ₂)
        have hinter4 := SCol_inter_le_four (c := c) hlin hne (by omega) (by omega)
        omega
private lemma mem_genStatesGo : ∀ (es : List (Nat × Nat)) (cnt : Nat × Nat → Nat) (fuel : Nat),
    (∀ e ∈ es, 0 < e.1) →
    es.length + ((es.flatMap fun e => List.replicate (cnt e) e).map Prod.fst).sum + 1 ≤ fuel →
    es.flatMap (fun e => List.replicate (cnt e) e) ∈
      genStatesGo fuel es ((es.flatMap fun e => List.replicate (cnt e) e).map Prod.fst).sum := by
  intro es
  induction es with
  | nil =>
    intro cnt fuel _ _
    simp [genStatesGo]
  | cons e es ih =>
    intro cnt fuel hpos hfuel
    have hepos : 0 < e.1 := hpos e (by simp)
    have hespos : ∀ x ∈ es, 0 < x.1 := fun x hx => hpos x (by simp [hx])
    suffices hrep : ∀ k (fuel' : Nat),
        (e :: es).length + (k * e.1 + ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum) + 1 ≤ fuel' →
        List.replicate k e ++ es.flatMap (fun x => List.replicate (cnt x) x) ∈
          genStatesGo fuel' (e :: es) (k * e.1 + ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum) by
      have hsum_rep : ((List.replicate (cnt e) e).map Prod.fst).sum = cnt e * e.1 := by
        rw [List.map_replicate, List.sum_replicate, smul_eq_mul]
      simpa only [List.flatMap_cons, List.map_append, List.sum_append, hsum_rep] using hrep (cnt e) fuel (by
        simpa only [List.flatMap_cons, List.map_append, List.sum_append, hsum_rep] using hfuel)
    intro k
    induction k with
    | zero =>
      intro fuel' hfuel'
      cases fuel' with
      | zero => simp at hfuel'
      | succ f' =>
        simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append] at hfuel' ⊢
        cases hrem : ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum with
        | zero =>
          have hemp : es.flatMap (fun x => List.replicate (cnt x) x) = [] := by
            cases hl : es.flatMap (fun x => List.replicate (cnt x) x) with
            | nil => rfl
            | cons y ys =>
              have hy : y ∈ es.flatMap (fun x => List.replicate (cnt x) x) := hl ▸ by simp
              obtain ⟨x, hx, hxy⟩ := List.mem_flatMap.mp hy
              have hypos : 0 < y.1 := (List.eq_of_mem_replicate hxy) ▸ hespos x hx
              rw [hl] at hrem; simp at hrem; omega
          simp [genStatesGo, hemp]
        | succ r' =>
          unfold genStatesGo
          refine List.mem_append_right _ ?_
          rw [← hrem]
          exact ih cnt f' hespos (by simp only [List.length_cons] at hfuel'; omega)
    | succ k ihk =>
      intro fuel' hfuel'
      cases fuel' with
      | zero => simp at hfuel'
      | succ f' =>
        have hrem_pos : 0 < (k + 1) * e.1 + ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum := by
          have : 1 * e.1 ≤ (k + 1) * e.1 := Nat.mul_le_mul_right e.1 (by omega)
          omega
        cases hrem : (k + 1) * e.1 + ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum with
        | zero => omega
        | succ r' =>
          unfold genStatesGo
          refine List.mem_append_left _ ?_
          have hle : e.1 ≤ r' + 1 := by rw [← hrem]; have : 1 * e.1 ≤ (k + 1) * e.1 := Nat.mul_le_mul_right e.1 (by omega); omega
          rw [if_pos hle]
          have hsub : r' + 1 - e.1 = k * e.1 + ((es.flatMap fun x => List.replicate (cnt x) x).map Prod.fst).sum := by
            have : (k + 1) * e.1 = k * e.1 + e.1 := Nat.succ_mul k e.1
            omega
          rw [hsub, List.replicate_succ, List.cons_append]
          refine List.mem_map.mpr ⟨_, ihk f' (by
            have : (k + 1) * e.1 = k * e.1 + e.1 := Nat.succ_mul k e.1
            omega), rfl⟩
private lemma exists_plan_of_validState {p : ℕ} {gs : List (Nat × Nat)}
    (hp : p < 5) (hgs : gs ∈ genStates elems15 (gs.map Prod.fst).sum)
    (hvalid : validState p gs = true) :
    ∃ pl, validPlan p gs pl = true := by
  have hmem : (p, gs) ∈ allValidStates := by
    have hr : 2 ≤ (gs.map Prod.fst).sum ∧ (gs.map Prod.fst).sum ≤ profMaxR1 p := by
      unfold validState at hvalid
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hvalid
      exact hvalid.1.1.1.1
    unfold allValidStates
    refine List.mem_flatMap.mpr ⟨p, List.mem_range.mpr hp, ?_⟩
    refine List.mem_flatMap.mpr ⟨(gs.map Prod.fst).sum, ?_, ?_⟩
    · refine List.mem_map.mpr ⟨(gs.map Prod.fst).sum - 2, List.mem_range.mpr (by omega), by omega⟩
    · exact List.mem_map.mpr ⟨gs, List.mem_filter.mpr ⟨hgs, hvalid⟩, rfl⟩
  have hlen := m89_plans_len
  have hok := m89_plans_ok
  generalize allValidStates = l1 at hlen hok hmem
  generalize m89PlansPacked = l2 at hlen hok
  induction l1 generalizing l2 with
  | nil => simp at hmem
  | cons x xs ih =>
    cases l2 with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true] at hok
      rcases List.mem_cons.mp hmem with heq | hmem'
      · cases heq; exact ⟨y, hok.1⟩
      · exact ih hmem' ys (by simpa using hlen) hok.2
private structure PartialSeed (L : Space) (v₀ : Point) (c : ↑(TSet L) → Fin 5)
    (w : Fin 5 → Point) (N : Fin 5 → Space) : Prop where
  compat : Compatible L c N
  hasStar : ∀ γ : Fin 5, ({v₀, w γ} : Block) ∈ N γ
  otherNoCone : ∀ γ : Fin 5, ∀ e ∈ N γ, e ≠ {v₀, w γ} → v₀ ∉ e
private abbrev usedIn (L : Space) (c : ↑(TSet L) → Fin 5) (N : Fin 5 → Space) (γ : Fin 5) : Block :=
  SCol L c γ ∪ (N γ).biUnion id
private abbrev extraEdges (v₀ : Point) (N : Fin 5 → Space) : Space :=
  (Absorbed N).filter fun e => v₀ ∉ e
private abbrev extraNbrs (v₀ : Point) (N : Fin 5 → Space) (x : Point) : Block :=
  univ.filter fun y => ({x, y} : Block) ∈ extraEdges v₀ N
private lemma star_seed_valid {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    {c : ↑(TSet L) → Fin 5}
    {w : Fin 5 → Point} (hw_inj : Function.Injective w)
    (hw_ne : ∀ γ, w γ ≠ v₀) (hw_av : ∀ γ, w γ ∉ SCol L c γ) :
    PartialSeed L v₀ c w (fun γ => {({v₀, w γ} : Block)}) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun γ => mem_singleton_self _, fun γ e he hne => absurd (mem_singleton.mp he) hne⟩
  · intro γ e he
    rw [mem_singleton.mp he]
    exact cone_pair_mem hsize hlin hcov hv₀ (hw_ne γ)
  · intro γ a ha b hb hab
    rw [mem_singleton.mp ha, mem_singleton.mp hb] at hab; exact absurd rfl hab
  · intro A e he
    rw [mem_singleton.mp he, disjoint_left]
    intro x hxA hxe
    simp only [mem_insert, mem_singleton] at hxe
    rcases hxe with hx0 | hxw
    · subst hx0
      have : 0 < deg (TSet L) x := card_pos.mpr ⟨A.1, mem_filter.mpr ⟨A.2, hxA⟩⟩
      omega
    · subst hxw
      exact hw_av (c A) (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, rfl⟩, hxA⟩)
  · intro i j hij
    rw [disjoint_left]; intro e hi hj
    have heq : ({v₀, w i} : Block) = {v₀, w j} := (mem_singleton.mp hi).symm.trans (mem_singleton.mp hj)
    exact hij (hw_inj (insert_inj' (hw_ne i) heq))
private lemma add_edge_to_seed {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    {v₀ : Point} {c : ↑(TSet L) → Fin 5} {w : Fin 5 → Point} {N : Fin 5 → Space}
    (hP : PartialSeed L v₀ c w N) (γ : Fin 5) {x y : Point}
    (hxy : x ≠ y) (hx0 : x ≠ v₀) (hy0 : y ≠ v₀)
    (hnoT : ∀ t ∈ TSet L, ¬ ({x, y} : Block) ⊆ t)
    (hx_free : x ∉ usedIn L c N γ) (hy_free : y ∉ usedIn L c N γ)
    (hnew : y ∉ extraNbrs v₀ N x) :
    let N' := Function.update N γ (insert ({x, y} : Block) (N γ))
    PartialSeed L v₀ c w N' ∧
    (∀ γ', γ' ≠ γ → N' γ' = N γ') ∧
    N' γ = insert ({x, y} : Block) (N γ) ∧
    (extraEdges v₀ N' = insert ({x, y} : Block) (extraEdges v₀ N)) ∧
    ({x, y} : Block) ∉ extraEdges v₀ N := by
  intro N'
  have hxyP : ({x, y} : Block) ∈ PSet L := pair_mem_of_not_in_triple hsize hlin hcov hxy hnoT
  have hnot0 : v₀ ∉ ({x, y} : Block) := by simp [hx0.symm, hy0.symm]
  have hnot_extra : ({x, y} : Block) ∉ extraEdges v₀ N := fun h => hnew (mem_filter.mpr ⟨mem_univ _, h⟩)
  have hnot_abs : ({x, y} : Block) ∉ Absorbed N := fun h => hnot_extra (mem_filter.mpr ⟨h, hnot0⟩)
  have hdisj_Nγ : ∀ e ∈ N γ, Disjoint ({x, y} : Block) e := fun e he => by
    rw [disjoint_left]; intro z hz hze
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hx_free (mem_union_right _ (mem_biUnion.mpr ⟨e, he, hze⟩))
    · exact hy_free (mem_union_right _ (mem_biUnion.mpr ⟨e, he, hze⟩))
  have hP' : PartialSeed L v₀ c w N' := by
    refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · intro i e he
      by_cases hi : i = γ
      · subst hi; simp only [N', Function.update_self] at he
        rcases mem_insert.mp he with rfl | he'
        · exact hxyP
        · exact hP.compat.pairs i he'
      · simp only [N', Function.update_of_ne hi] at he; exact hP.compat.pairs i he
    · intro i a ha b hb hab
      by_cases hi : i = γ
      · subst hi; simp only [N', Function.update_self] at ha hb
        rcases mem_insert.mp ha with rfl | ha' <;> rcases mem_insert.mp hb with rfl | hb'
        · exact absurd rfl hab
        · exact hdisj_Nγ b hb'
        · exact (hdisj_Nγ a ha').symm
        · exact hP.compat.matching i a ha' b hb' hab
      · simp only [N', Function.update_of_ne hi] at ha hb; exact hP.compat.matching i a ha b hb hab
    · intro A e he
      by_cases hi : c A = γ
      · simp only [N', hi, Function.update_self] at he
        rcases mem_insert.mp he with rfl | he'
        · rw [disjoint_left]; intro z hzA hze
          simp only [mem_insert, mem_singleton] at hze
          rcases hze with rfl | rfl
          · exact hx_free (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hi⟩, hzA⟩))
          · exact hy_free (mem_union_left _ (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, hi⟩, hzA⟩))
        · exact hP.compat.avoids A e (hi ▸ he')
      · simp only [N', Function.update_of_ne hi] at he; exact hP.compat.avoids A e he
    · intro i j hij
      rw [disjoint_left]; intro e hi hj
      by_cases hig : i = γ
      · subst hig; simp only [N', Function.update_self] at hi; simp only [N', Function.update_of_ne hij.symm] at hj
        rcases mem_insert.mp hi with rfl | hi'
        · exact hnot_abs (mem_biUnion.mpr ⟨j, mem_univ _, hj⟩)
        · exact disjoint_left.mp (hP.compat.unique i j hij) hi' hj
      · simp only [N', Function.update_of_ne hig] at hi
        by_cases hjg : j = γ
        · subst hjg; simp only [N', Function.update_self] at hj
          rcases mem_insert.mp hj with rfl | hj'
          · exact hnot_abs (mem_biUnion.mpr ⟨i, mem_univ _, hi⟩)
          · exact disjoint_left.mp (hP.compat.unique i j hij) hi hj'
        · simp only [N', Function.update_of_ne hjg] at hj
          exact disjoint_left.mp (hP.compat.unique i j hij) hi hj
    · intro i; by_cases hi : i = γ
      · subst hi; simp only [N', Function.update_self]; exact mem_insert_of_mem (hP.hasStar i)
      · simp only [N', Function.update_of_ne hi]; exact hP.hasStar i
    · intro i e he hne
      by_cases hi : i = γ
      · subst hi; simp only [N', Function.update_self] at he
        rcases mem_insert.mp he with rfl | he'
        · exact hnot0
        · exact hP.otherNoCone i e he' hne
      · simp only [N', Function.update_of_ne hi] at he; exact hP.otherNoCone i e he hne
  refine ⟨hP', fun γ' hne => Function.update_of_ne hne _ _, Function.update_self _ _ _, ?_, hnot_extra⟩
  ext e; simp only [extraEdges, Absorbed, mem_filter, mem_biUnion, mem_univ, true_and, mem_insert]
  constructor
  · rintro ⟨⟨i, hi⟩, hno0⟩
    by_cases hig : i = γ
    · subst hig; simp only [N', Function.update_self] at hi
      rcases mem_insert.mp hi with rfl | hi'
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i, hi'⟩, hno0⟩
    · simp only [N', Function.update_of_ne hig] at hi; exact Or.inr ⟨⟨i, hi⟩, hno0⟩
  · rintro (rfl | ⟨⟨i, hi⟩, hno0⟩)
    · exact ⟨⟨γ, by simp only [N', Function.update_self]; exact mem_insert_self _ _⟩, hnot0⟩
    · refine ⟨⟨i, ?_⟩, hno0⟩
      by_cases hig : i = γ
      · subst hig; simp only [N', Function.update_self]; exact mem_insert_of_mem hi
      · simp only [N', Function.update_of_ne hig]; exact hi
private lemma deg_of_partial_seed {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    {c : ↑(TSet L) → Fin 5} {w : Fin 5 → Point} (hw_inj : Function.Injective w)
    (hw_ne : ∀ γ, w γ ≠ v₀) {N : Fin 5 → Space} (hP : PartialSeed L v₀ c w N) :
    deg (PSet L \ Absorbed N) v₀ = 6 ∧
    (∀ γ : Fin 5, deg (PSet L \ Absorbed N) (w γ) = 10 - 2 * deg (TSet L) (w γ) - deg (extraEdges v₀ N) (w γ)) := by
  have hsub_abs : Absorbed N ⊆ PSet L := fun e he => by
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he; exact hP.compat.pairs i hi
  have hdeg_sdiff : ∀ v : Point, deg (PSet L \ Absorbed N) v = deg (PSet L) v - deg (Absorbed N) v := fun v => by
    have hfilt : (PSet L \ Absorbed N).filter (fun e => v ∈ e) =
        (PSet L).filter (fun e => v ∈ e) \ (Absorbed N).filter (fun e => v ∈ e) := by
      ext e; simp only [mem_filter, mem_sdiff]; tauto
    change ((PSet L \ Absorbed N).filter fun e => v ∈ e).card = _
    rw [hfilt, card_sdiff_of_subset (filter_subset_filter _ hsub_abs)]
  have hstar_eq : (Absorbed N).filter (fun e => v₀ ∈ e) = univ.image fun γ => ({v₀, w γ} : Block) := by
    ext e; simp only [Absorbed, mem_filter, mem_biUnion, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨⟨γ, hγ⟩, hv₀e⟩
      by_cases heq : e = {v₀, w γ}
      · exact ⟨γ, heq.symm⟩
      · exact absurd hv₀e (hP.otherNoCone γ e hγ heq)
    · rintro ⟨γ, rfl⟩
      exact ⟨⟨γ, hP.hasStar γ⟩, by simp⟩
  have hstar_card : deg (Absorbed N) v₀ = 5 := by
    change ((Absorbed N).filter fun e => v₀ ∈ e).card = 5
    rw [hstar_eq, card_image_of_injective _ (fun i j h => hw_inj (insert_inj' (hw_ne i) h)), card_univ, Fintype.card_fin]
  have hp0 := deg_pair_add_two_triple hsize hlin hcov hmax v₀
  constructor
  · rw [hdeg_sdiff v₀, hstar_card]; omega
  · intro γ
    have hpγ := deg_pair_add_two_triple hsize hlin hcov hmax (w γ)
    have hsplit : ((Absorbed N).filter fun e => w γ ∈ e) =
        insert ({v₀, w γ} : Block) ((extraEdges v₀ N).filter fun e => w γ ∈ e) := by
      ext e; simp only [extraEdges, mem_filter, mem_insert]
      constructor
      · rintro ⟨he, hwe⟩
        by_cases h0 : v₀ ∈ e
        · left
          obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
          have heq : e = {v₀, w i} := by
            by_contra hne; exact hP.otherNoCone i e hi hne h0
          rw [heq] at hwe; simp only [mem_insert, mem_singleton] at hwe
          rcases hwe with h | h
          · exact absurd h (hw_ne γ)
          · rw [heq, h]
        · exact Or.inr ⟨⟨he, h0⟩, hwe⟩
      · rintro (rfl | ⟨⟨he, _⟩, hwe⟩)
        · exact ⟨mem_biUnion.mpr ⟨γ, mem_univ _, hP.hasStar γ⟩, by simp⟩
        · exact ⟨he, hwe⟩
    have hnot_in : ({v₀, w γ} : Block) ∉ (extraEdges v₀ N).filter fun e => w γ ∈ e := by
      intro h; exact (mem_filter.mp (mem_filter.mp h).1).2 (by simp)
    have habs_card : deg (Absorbed N) (w γ) = 1 + deg (extraEdges v₀ N) (w γ) := by
      change ((Absorbed N).filter fun e => w γ ∈ e).card = 1 + ((extraEdges v₀ N).filter fun e => w γ ∈ e).card
      rw [hsplit, card_insert_of_notMem hnot_in]; omega
    rw [hdeg_sdiff (w γ), habs_card]; omega
private lemma extraNbrs_card_eq_deg {v₀ : Point} {N : Fin 5 → Space}
    (h2 : ∀ e ∈ extraEdges v₀ N, e.card = 2) (x : Point) :
    (extraNbrs v₀ N x).card = deg (extraEdges v₀ N) x := by
  refine card_bij (fun y _ => ({x, y} : Block)) ?_ ?_ ?_
  · intro y hy; exact mem_filter.mpr ⟨(mem_filter.mp hy).2, by simp⟩
  · intro y1 hy1 y2 hy2 heq
    have h2e := h2 {x, y1} (mem_filter.mp hy1).2
    have hne : y1 ≠ x := fun h => by subst h; simp at h2e
    exact insert_inj' hne heq
  · intro e he
    obtain ⟨heE, hxe⟩ := mem_filter.mp he
    obtain ⟨y, hyx, rfl⟩ := ends_of_pair (h2 e heE) hxe
    exact ⟨y, mem_filter.mpr ⟨mem_univ _, heE⟩, rfl⟩
private abbrev usedW (L : Space) (c : ↑(TSet L) → Fin 5) (v₀ : Point) (N : Fin 5 → Space) (γ : Fin 5) : Block :=
  SCol L c γ ∪ ((N γ).biUnion id).erase v₀
private lemma usedW_eq_of_star (L : Space) (c : ↑(TSet L) → Fin 5) {v₀ : Point} {N : Fin 5 → Space}
    {γ : Fin 5} {w₀ : Point} (hw0 : w₀ ≠ v₀) (hNγ : N γ = {({v₀, w₀} : Block)}) :
    usedW L c v₀ N γ = SCol L c γ ∪ {w₀} := by
  ext x; simp only [usedW, hNγ, mem_union, mem_erase, mem_biUnion, mem_singleton, id_eq]
  constructor
  · rintro (h | ⟨hx0, _, rfl, hmem⟩)
    · exact Or.inl h
    · simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with rfl | rfl
      · exact absurd rfl hx0
      · exact Or.inr rfl
  · rintro (h | rfl)
    · exact Or.inl h
    · exact Or.inr ⟨hw0, {v₀, x}, rfl, by simp⟩
private lemma usedW_of_insert (L : Space) (c : ↑(TSet L) → Fin 5) {v₀ : Point} {N : Fin 5 → Space}
    {γ : Fin 5} {x y : Point} (hx0 : x ≠ v₀) (hy0 : y ≠ v₀) :
    usedW L c v₀ (Function.update N γ (insert ({x, y} : Block) (N γ))) γ =
      usedW L c v₀ N γ ∪ {x, y} := by
  ext z
  simp only [usedW, Function.update_self, biUnion_insert, id_eq, mem_union, mem_erase, mem_insert,
    mem_singleton]
  constructor
  · rintro (h | ⟨hz0, (rfl | rfl) | h⟩)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl (Or.inr ⟨hz0, h⟩)
  · rintro ((h | ⟨hz0, h⟩) | (rfl | rfl))
    · exact Or.inl h
    · exact Or.inr ⟨hz0, Or.inr h⟩
    · exact Or.inr ⟨hx0, Or.inl (Or.inl rfl)⟩
    · exact Or.inr ⟨hy0, Or.inl (Or.inr rfl)⟩
private lemma not_mem_usedIn_of_not_mem_usedW {L : Space} {c : ↑(TSet L) → Fin 5} {v₀ : Point}
    {N : Fin 5 → Space} {γ : Fin 5} {x : Point} (hx0 : x ≠ v₀) (hx : x ∉ usedW L c v₀ N γ) :
    x ∉ usedIn L c N γ := by
  intro h; apply hx
  rcases mem_union.mp h with h1 | h2
  · exact mem_union_left _ h1
  · exact mem_union_right _ (mem_erase.mpr ⟨hx0, h2⟩)
private lemma deg_extra_of_insert {v₀ : Point} {N N' : Fin 5 → Space} {x y : Point}
    (_hxy : x ≠ y)
    (heq : extraEdges v₀ N' = insert ({x, y} : Block) (extraEdges v₀ N))
    (hnot : ({x, y} : Block) ∉ extraEdges v₀ N) :
    deg (extraEdges v₀ N') x = deg (extraEdges v₀ N) x + 1 ∧
    (∀ v : Point, deg (extraEdges v₀ N) v ≤ deg (extraEdges v₀ N') v) := by
  constructor
  · change ((extraEdges v₀ N').filter fun e => x ∈ e).card = _
    rw [heq, filter_insert, if_pos (by simp : x ∈ ({x, y} : Block)),
      card_insert_of_notMem (fun h => hnot (mem_filter.mp h).1)]
  · intro v
    refine card_le_card (filter_subset_filter _ ?_)
    rw [heq]; exact subset_insert _ _
private lemma extraEdges_card2 {L : Space} {v₀ : Point} {c : ↑(TSet L) → Fin 5}
    {w : Fin 5 → Point} {N : Fin 5 → Space} (hP : PartialSeed L v₀ c w N) :
    ∀ e ∈ extraEdges v₀ N, e.card = 2 := by
  intro e he
  obtain ⟨γ, _, hγ⟩ := mem_biUnion.mp (mem_filter.mp he).1
  exact (mem_filter.mp (hP.compat.pairs γ hγ)).2
private lemma add_singleton_step {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    {c : ↑(TSet L) → Fin 5} {w : Fin 5 → Point} {N : Fin 5 → Space}
    (hP : PartialSeed L v₀ c w N) (γ : Fin 5)
    {u : Point} {t : Block} (ht : t ∈ TSet L) (hut : u ∈ t) (hdu : deg (TSet L) u = 1)
    (hu_free : u ∉ usedW L c v₀ N γ) (F : Block)
    (hcard : (t ∪ usedW L c v₀ N γ ∪ F ∪ extraNbrs v₀ N u).card ≤ 10) :
    ∃ z ∈ (TSet L).biUnion id, ∃ N' : Fin 5 → Space,
      z ∉ t ∧ z ∉ F ∧ z ≠ u ∧
      PartialSeed L v₀ c w N' ∧
      (∀ γ', γ' ≠ γ → N' γ' = N γ') ∧
      usedW L c v₀ N' γ = usedW L c v₀ N γ ∪ {u, z} ∧
      deg (extraEdges v₀ N') u = deg (extraEdges v₀ N) u + 1 ∧
      (∀ v : Point, deg (extraEdges v₀ N) v ≤ deg (extraEdges v₀ N') v) := by
  let W := (TSet L).biUnion id
  let Bad := t ∪ usedW L c v₀ N γ ∪ F ∪ extraNbrs v₀ N u
  have hpos : 0 < (W \ Bad).card := by
    have h1 := le_card_sdiff Bad W
    have hW11 : W.card = 11 := hsupp
    have hB10 : Bad.card ≤ 10 := hcard
    omega
  obtain ⟨z, hz⟩ := card_pos.mp hpos
  obtain ⟨hzW, hzBad⟩ := mem_sdiff.mp hz
  have hzt : z ∉ t := fun h => hzBad (mem_union_left _ (mem_union_left _ (mem_union_left _ h)))
  have hzU : z ∉ usedW L c v₀ N γ := fun h => hzBad (mem_union_left _ (mem_union_left _ (mem_union_right _ h)))
  have hzF : z ∉ F := fun h => hzBad (mem_union_left _ (mem_union_right _ h))
  have hzN : z ∉ extraNbrs v₀ N u := fun h => hzBad (mem_union_right _ h)
  have hzu : z ≠ u := fun h => hzt (h ▸ hut)
  have hu0 : u ≠ v₀ := fun h => by subst h; omega
  have hz0 : z ≠ v₀ := fun h => by
    subst h
    obtain ⟨t', ht', hzt'⟩ := mem_biUnion.mp hzW
    have : 0 < deg (TSet L) z := card_pos.mpr ⟨t', mem_filter.mpr ⟨ht', hzt'⟩⟩
    omega
  have hnoT : ∀ t' ∈ TSet L, ¬ ({u, z} : Block) ⊆ t' := by
    intro t' ht' hsub
    have hu_t' : u ∈ t' := hsub (by simp)
    have hz_t' : z ∈ t' := hsub (by simp)
    have ht_eq : t' = t := by
      have h1 : t' ∈ (TSet L).filter fun b => u ∈ b := mem_filter.mpr ⟨ht', hu_t'⟩
      have h2 : t ∈ (TSet L).filter fun b => u ∈ b := mem_filter.mpr ⟨ht, hut⟩
      have hle1 : ((TSet L).filter fun b => u ∈ b).card ≤ 1 := by change deg (TSet L) u ≤ 1; omega
      exact card_le_one.mp hle1 _ h1 _ h2
    exact hzt (ht_eq ▸ hz_t')
  have hstep := add_edge_to_seed hsize hlin hcov hP γ hzu.symm hu0 hz0 hnoT
    (not_mem_usedIn_of_not_mem_usedW hu0 hu_free)
    (not_mem_usedIn_of_not_mem_usedW hz0 hzU) hzN
  obtain ⟨hP', hother, _, hex_eq, hnot_ex⟩ := hstep
  obtain ⟨hdu', hmono⟩ := deg_extra_of_insert hzu.symm hex_eq hnot_ex
  refine ⟨z, hzW, Function.update N γ (insert ({u, z} : Block) (N γ)), hzt, hzF, hzu, hP', hother,
    usedW_of_insert L c hu0 hz0, hdu', hmono⟩
private lemma colorable_of_five_col_r0_r1 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hW : ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v)
    {p : ℕ} (hp : p < 5)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hprof : ∀ γ : Fin 5, ((TSet L).attach.filter fun A => c A = γ).card = profSz p γ.val)
    (hr1 : (((TSet L).biUnion id).filter fun v => deg (TSet L) v = 1).card ≤ 1) :
    Colorable L := by
  let W := (TSet L).biUnion id
  let R1 := W.filter fun v => deg (TSet L) v = 1
  have hS_card : ∀ γ : Fin 5, (SCol L c γ).card = 3 * profSz p γ.val := fun γ => by
    rw [SCol_card hmax hc γ, hprof γ]
  have hS_le : ∀ γ : Fin 5, (SCol L c γ).card ≤ (if γ.val < 2 then 9 else 6) := fun γ => by
    rw [hS_card γ]; fin_cases γ <;> interval_cases p <;> decide
  have hW_ne0 : ∀ v ∈ W, v ≠ v₀ := fun v hv h => by
    subst h; obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
    have : 0 < deg (TSet L) v := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩; omega
  have hR1_all : ∀ v : Point, deg (TSet L) v = 1 → v ∈ R1 := fun v hd => by
    have hpos : 0 < ((TSet L).filter fun b => v ∈ b).card := by change 0 < deg (TSet L) v; omega
    obtain ⟨t, ht⟩ := card_pos.mp hpos
    exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩, hd⟩
  have hpick_tail : ∀ (w0 w1 : Point), w0 ∈ W → w1 ∈ W → w0 ≠ w1 →
      w0 ∉ SCol L c 0 → w1 ∉ SCol L c 1 →
      ∃ w : Fin 5 → Point, Function.Injective w ∧ (∀ γ, w γ ∈ W) ∧ (∀ γ, w γ ∉ SCol L c γ) ∧
        w 0 = w0 ∧ w 1 = w1 := by
    intro w0 w1 hw0W hw1W h01 hw0S hw1S
    have h2pos : 0 < (W \ (SCol L c 2 ∪ {w0, w1})).card := by
      have h1 := le_card_sdiff (SCol L c 2 ∪ {w0, w1}) W
      have h2 := card_union_le (SCol L c 2) {w0, w1}
      have h3 := card_insert_le w0 {w1}
      have hS2 : (SCol L c 2).card ≤ 6 := by simpa using hS_le 2
      have hW11 : W.card = 11 := hsupp; simp at h3; omega
    obtain ⟨w2, hw2⟩ := card_pos.mp h2pos
    have h3pos : 0 < (W \ (SCol L c 3 ∪ {w0, w1, w2})).card := by
      have h1 := le_card_sdiff (SCol L c 3 ∪ {w0, w1, w2}) W
      have h2 := card_union_le (SCol L c 3) {w0, w1, w2}
      have h3 : ({w0, w1, w2} : Block).card ≤ 3 := by
        have := card_insert_le w0 {w1, w2}; have := card_insert_le w1 {w2}; simp at *; omega
      have hS3 : (SCol L c 3).card ≤ 6 := by simpa using hS_le 3
      have hW11 : W.card = 11 := hsupp; omega
    obtain ⟨w3, hw3⟩ := card_pos.mp h3pos
    have h4pos : 0 < (W \ (SCol L c 4 ∪ {w0, w1, w2, w3})).card := by
      have h1 := le_card_sdiff (SCol L c 4 ∪ {w0, w1, w2, w3}) W
      have h2 := card_union_le (SCol L c 4) {w0, w1, w2, w3}
      have h3 : ({w0, w1, w2, w3} : Block).card ≤ 4 := by
        have := card_insert_le w0 {w1, w2, w3}; have := card_insert_le w1 {w2, w3}
        have := card_insert_le w2 {w3}; simp at *; omega
      have hS4 : (SCol L c 4).card ≤ 6 := by simpa using hS_le 4
      have hW11 : W.card = 11 := hsupp; omega
    obtain ⟨w4, hw4⟩ := card_pos.mp h4pos
    obtain ⟨hw2W, hw2B⟩ := mem_sdiff.mp hw2
    obtain ⟨hw3W, hw3B⟩ := mem_sdiff.mp hw3
    obtain ⟨hw4W, hw4B⟩ := mem_sdiff.mp hw4
    simp only [mem_union, mem_insert, mem_singleton, not_or] at hw2B hw3B hw4B
    let w : Fin 5 → Point := ![w0, w1, w2, w3, w4]
    refine ⟨w, ?_, ?_, ?_, rfl, rfl⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢ <;>
        first | rfl | exact absurd hij h01 | exact absurd hij.symm h01
              | exact absurd hij.symm hw2B.2.1 | exact absurd hij hw2B.2.1
              | exact absurd hij.symm hw2B.2.2 | exact absurd hij hw2B.2.2
              | exact absurd hij.symm hw3B.2.1 | exact absurd hij hw3B.2.1
              | exact absurd hij.symm hw3B.2.2.1 | exact absurd hij hw3B.2.2.1
              | exact absurd hij.symm hw3B.2.2.2 | exact absurd hij hw3B.2.2.2
              | exact absurd hij.symm hw4B.2.1 | exact absurd hij hw4B.2.1
              | exact absurd hij.symm hw4B.2.2.1 | exact absurd hij hw4B.2.2.1
              | exact absurd hij.symm hw4B.2.2.2.1 | exact absurd hij hw4B.2.2.2.1
              | exact absurd hij.symm hw4B.2.2.2.2 | exact absurd hij hw4B.2.2.2.2
    · intro γ; fin_cases γ <;> simp [w, hw0W, hw1W, hw2W, hw3W, hw4W]
    · intro γ; fin_cases γ <;> simp [w, hw0S, hw1S, hw2B.1, hw3B.1, hw4B.1]
  by_cases hr0 : R1.card = 0
  · have h0pos : 0 < (W \ SCol L c 0).card := by
      have := le_card_sdiff (SCol L c 0) W; have : (SCol L c 0).card ≤ 9 := by simpa using hS_le 0
      have hW11 : W.card = 11 := hsupp; omega
    obtain ⟨w0, hw0⟩ := card_pos.mp h0pos
    have h1pos : 0 < (W \ (SCol L c 1 ∪ {w0})).card := by
      have h1 := le_card_sdiff (SCol L c 1 ∪ {w0}) W
      have h2 := card_union_le (SCol L c 1) {w0}
      rw [card_singleton] at h2
      have hS1 : (SCol L c 1).card ≤ 9 := by simpa using hS_le 1
      have hW11 : W.card = 11 := hsupp; omega
    obtain ⟨w1, hw1⟩ := card_pos.mp h1pos
    obtain ⟨hw0W, hw0S⟩ := mem_sdiff.mp hw0
    obtain ⟨hw1W, hw1B⟩ := mem_sdiff.mp hw1
    simp only [mem_union, mem_singleton, not_or] at hw1B
    obtain ⟨w, hw_inj, hwW, hwS, _, _⟩ := hpick_tail w0 w1 hw0W hw1W (Ne.symm hw1B.2) hw0S hw1B.1
    let N0 : Fin 5 → Space := fun γ => {({v₀, w γ} : Block)}
    have hP0 := star_seed_valid hsize hlin hcov hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hwS
    have hdeg0 := deg_of_partial_seed hsize hlin hcov hmax hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hP0
    refine color_of_k5_star_plan hsize hlin hcov hmax hv₀ hW hc hP0.compat (by omega) ?_ ?_
    · intro v hdv; exfalso
      have hm := hR1_all v hdv; rw [card_eq_zero.mp hr0] at hm; exact notMem_empty _ hm
    · have hemp : (univ.filter fun v : Point => deg (TSet L) v = 1 ∧ deg (PSet L \ Absorbed N0) v = 7) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro v hv
        have hm := hR1_all v (mem_filter.mp hv).2.1; rw [card_eq_zero.mp hr0] at hm; exact notMem_empty _ hm
      rw [hemp, card_empty]; omega
  · have hr_eq1 : R1.card = 1 := by
      have hle : R1.card ≤ 1 := hr1; omega
    obtain ⟨u, hu_eq⟩ := card_eq_one.mp hr_eq1
    have huR1 : u ∈ R1 := hu_eq ▸ mem_singleton_self u
    obtain ⟨huW, hdu⟩ := mem_filter.mp huR1
    have htpos : 0 < ((TSet L).filter fun b => u ∈ b).card := by change 0 < deg (TSet L) u; omega
    obtain ⟨t, ht⟩ := card_pos.mp htpos
    obtain ⟨htT, hut⟩ := mem_filter.mp ht
    let cu : Fin 5 := c ⟨t, htT⟩
    have hu_notS : ∀ γ : Fin 5, γ ≠ cu → u ∉ SCol L c γ := by
      intro γ hγ hm
      obtain ⟨A, hA, huA⟩ := mem_biUnion.mp hm
      have hle1 : ((TSet L).filter fun b => u ∈ b).card ≤ 1 := by change deg (TSet L) u ≤ 1; omega
      have hAt : A.1 = t := card_le_one.mp hle1 _
        (mem_filter.mpr ⟨A.2, huA⟩) _ (mem_filter.mpr ⟨htT, hut⟩)
      have hAc : c A = cu := by
        have hsub : A = ⟨t, htT⟩ := Subtype.ext hAt
        rw [hsub]
      exact hγ ((mem_filter.mp hA).2.symm.trans hAc)
    obtain ⟨w, hw_inj, hwW, hwS, hu_in_w⟩ :
        ∃ w : Fin 5 → Point, Function.Injective w ∧ (∀ γ, w γ ∈ W) ∧ (∀ γ, w γ ∉ SCol L c γ) ∧
          (w 0 = u ∨ w 1 = u) := by
      by_cases hcu0 : cu = 0
      · have h0pos : 0 < (W \ SCol L c 0).card := by
          have := le_card_sdiff (SCol L c 0) W; have : (SCol L c 0).card ≤ 9 := by simpa using hS_le 0
          have hW11 : W.card = 11 := hsupp; omega
        obtain ⟨w0, hw0⟩ := card_pos.mp h0pos
        obtain ⟨hw0W, hw0S⟩ := mem_sdiff.mp hw0
        have huS0 : u ∈ SCol L c 0 := mem_biUnion.mpr ⟨⟨t, htT⟩, mem_filter.mpr ⟨mem_attach _ _, hcu0⟩, hut⟩
        have h0u : w0 ≠ u := fun h => hw0S (h ▸ huS0)
        obtain ⟨w, hi, hww, hws, _, h1⟩ := hpick_tail w0 u hw0W huW h0u hw0S (hu_notS 1 (by rw [hcu0]; decide))
        exact ⟨w, hi, hww, hws, Or.inr h1⟩
      · have h1pos : 0 < (W \ (SCol L c 1 ∪ {u})).card := by
          have h1 := le_card_sdiff (SCol L c 1 ∪ {u}) W
          have h2 := card_union_le (SCol L c 1) {u}
          rw [card_singleton] at h2
          have hS1 : (SCol L c 1).card ≤ 9 := by simpa using hS_le 1
          have hW11 : W.card = 11 := hsupp; omega
        obtain ⟨w1, hw1⟩ := card_pos.mp h1pos
        obtain ⟨hw1W, hw1B⟩ := mem_sdiff.mp hw1
        simp only [mem_union, mem_singleton, not_or] at hw1B
        obtain ⟨w, hi, hww, hws, h0, _⟩ := hpick_tail u w1 huW hw1W (Ne.symm hw1B.2)
          (hu_notS 0 (Ne.symm hcu0)) hw1B.1
        exact ⟨w, hi, hww, hws, Or.inl h0⟩
    let N0 : Fin 5 → Space := fun γ => {({v₀, w γ} : Block)}
    have hP0 := star_seed_valid hsize hlin hcov hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hwS
    let γ₁ : Fin 5 := if cu = 4 then 3 else 4
    have hγ₁_ne_cu : γ₁ ≠ cu := by
      dsimp only [γ₁]; split_ifs with h4
      · rw [h4]; decide
      · exact Ne.symm h4
    have hγ₁_ge3 : 2 ≤ γ₁.val := by dsimp only [γ₁]; split_ifs <;> decide
    have hu_ne_wγ₁ : u ≠ w γ₁ := by
      rcases hu_in_w with h0 | h1
      · intro h; have : (0 : Fin 5) = γ₁ := hw_inj (h0.trans h); rw [← this] at hγ₁_ge3; omega
      · intro h; have : (1 : Fin 5) = γ₁ := hw_inj (h1.trans h); rw [← this] at hγ₁_ge3; omega
    have husedW : usedW L c v₀ N0 γ₁ = SCol L c γ₁ ∪ {w γ₁} :=
      usedW_eq_of_star L c (hW_ne0 _ (hwW γ₁)) rfl
    have hu_free : u ∉ usedW L c v₀ N0 γ₁ := by
      rw [husedW]; simp [hu_notS γ₁ hγ₁_ne_cu, hu_ne_wγ₁]
    have hex0 : extraNbrs v₀ N0 u = ∅ := by
      rw [eq_empty_iff_forall_notMem]; intro y hy
      obtain ⟨habs, hno0⟩ := mem_filter.mp (mem_filter.mp hy).2
      obtain ⟨i, _, hi⟩ := mem_biUnion.mp habs
      rw [mem_singleton.mp hi] at hno0; exact hno0 (by simp)
    have hcard10 : (t ∪ usedW L c v₀ N0 γ₁ ∪ ∅ ∪ extraNbrs v₀ N0 u).card ≤ 10 := by
      rw [husedW, union_empty, hex0, union_empty]
      have ht3 := triple_card_eq3 hmax htT
      have hS6 : (SCol L c γ₁).card ≤ 6 := by
        have := hS_le γ₁; simp [show ¬ γ₁.val < 2 by omega] at this; exact this
      have h1 := card_union_le t (SCol L c γ₁ ∪ {w γ₁})
      have h2 := card_union_le (SCol L c γ₁) {w γ₁}
      rw [card_singleton] at h2; omega
    obtain ⟨z, _, N1, _, _, _, hP1, _, _, hdu1, _⟩ :=
      add_singleton_step hsize hlin hcov hsupp hv₀ hP0 γ₁ htT hut hdu hu_free ∅ hcard10
    have hdeg1 := deg_of_partial_seed hsize hlin hcov hmax hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hP1
    have hdu_E : deg (PSet L \ Absorbed N1) u ≤ 7 := by
      rcases hu_in_w with h0 | h1
      · have hd := hdeg1.2 0; rw [h0] at hd; omega
      · have hd := hdeg1.2 1; rw [h1] at hd; omega
    refine color_of_k5_star_plan hsize hlin hcov hmax hv₀ hW hc hP1.compat (by omega) ?_ ?_
    · intro v hdv
      have hvR1 : v ∈ R1 := hR1_all v hdv
      rw [hu_eq, mem_singleton] at hvR1; rw [hvR1]; exact hdu_E
    · have hsub : (univ.filter fun v : Point => deg (TSet L) v = 1 ∧ deg (PSet L \ Absorbed N1) v = 7) ⊆ R1 :=
        fun v hv => hR1_all v (mem_filter.mp hv).2.1
      exact (card_le_card hsub).trans hr1
private lemma expandGs_align {L : Space} (R1 : Block) (c : ↑(TSet L) → Fin 5) :
    ∀ (idx : ℕ) (ts : List ↑(TSet L)),
      (ts.flatMap fun A => (A.1 ∩ R1).toList).length =
        (expandGs idx (ts.map fun A => ((A.1 ∩ R1).card, (c A).val))).length ∧
      ∀ i (hi : i < (ts.flatMap fun A => (A.1 ∩ R1).toList).length),
        ∃ (j : ℕ) (hj : j < ts.length),
          ((expandGs idx (ts.map fun A => ((A.1 ∩ R1).card, (c A).val))).getD i (0, 0)).1 = idx + j ∧
          ((expandGs idx (ts.map fun A => ((A.1 ∩ R1).card, (c A).val))).getD i (0, 0)).2 = (c (ts[j])).val ∧
          (ts.flatMap fun A => (A.1 ∩ R1).toList)[i] ∈ (ts[j]).1 ∩ R1 := by
  intro idx ts
  induction ts generalizing idx with
  | nil =>
    exact ⟨rfl, fun i hi => by simp at hi⟩
  | cons A rest ih =>
    simp only [List.map_cons, List.flatMap_cons, expandGs]
    obtain ⟨hlen, hrest⟩ := ih (idx + 1)
    have hA_len : (A.1 ∩ R1).toList.length = (A.1 ∩ R1).card := length_toList _
    constructor
    · simp only [List.length_append, List.length_replicate, hA_len, hlen]
    · intro i hi
      by_cases hlt : i < (A.1 ∩ R1).toList.length
      · refine ⟨0, Nat.zero_lt_succ _, ?_, ?_, ?_⟩
        · have hget : (List.replicate (A.1 ∩ R1).card (idx, (c A).val) ++
              expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD i (0, 0) =
              (idx, (c A).val) := by
            rw [List.getD_eq_getElem _ _ (by simp [hA_len]; omega)]
            rw [List.getElem_append_left (by simp; omega)]
            exact List.getElem_replicate _
          rw [hget]; omega
        · have hget : (List.replicate (A.1 ∩ R1).card (idx, (c A).val) ++
              expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD i (0, 0) =
              (idx, (c A).val) := by
            rw [List.getD_eq_getElem _ _ (by simp [hA_len]; omega)]
            rw [List.getElem_append_left (by simp; omega)]
            exact List.getElem_replicate _
          rw [hget]; rfl
        · rw [List.getElem_append_left hlt]
          exact mem_toList.mp (List.getElem_mem hlt)
      · have hi' : i - (A.1 ∩ R1).toList.length < (rest.flatMap fun B => (B.1 ∩ R1).toList).length := by
          simp only [List.length_append] at hi; omega
        obtain ⟨j, hj, hp, hc', hmem⟩ := hrest (i - (A.1 ∩ R1).toList.length) hi'
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_, ?_, ?_⟩
        · have hget : (List.replicate (A.1 ∩ R1).card (idx, (c A).val) ++
              expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD i (0, 0) =
              (expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD
                (i - (A.1 ∩ R1).toList.length) (0, 0) := by
            rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp [hA_len]
          rw [hget, hp]; omega
        · have hget : (List.replicate (A.1 ∩ R1).card (idx, (c A).val) ++
              expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD i (0, 0) =
              (expandGs (idx + 1) (rest.map fun B => ((B.1 ∩ R1).card, (c B).val))).getD
                (i - (A.1 ∩ R1).toList.length) (0, 0) := by
            rw [List.getD_eq_getElem _ _ (by simp [hlen]; omega)]
            rw [List.getElem_append_right (by simp; omega)]
            rw [List.getD_eq_getElem _ _ (by omega)]
            simp [hA_len]
          rw [hget, hc']; rfl
        · rw [List.getElem_append_right (by omega)]
          exact hmem
private lemma profSz_pos {p g : ℕ} (hp : p < 5) (hg : g < 5) : 1 ≤ profSz p g := by
  interval_cases p <;> interval_cases g <;> decide
private lemma profSz_eq3_imp_le1 {p g : ℕ} (hp : p < 5) (hg : g < 5) (h : profSz p g = 3) : g ≤ 1 := by
  interval_cases p <;> interval_cases g <;> simp [profSz] at h ⊢
private lemma profSz_le2_of_ne3 {p g : ℕ} (hp : p < 5) (hg : g < 5) (h : profSz p g ≠ 3) : profSz p g ≤ 2 := by
  interval_cases p <;> interval_cases g <;> simp [profSz] at h ⊢
private lemma list_nodup_flatMap_disj {α β : Type*} {l : List α} {f : α → List β}
    (hnd : l.Nodup) (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hnd
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (by simp), ih hnd.2 (fun x hx => hf x (by simp [hx]))
      (fun x hx y hy hxy => hdisj x (by simp [hx]) y (by simp [hy]) hxy), ?_⟩
    intro x hxa y hyr heq
    subst heq
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hyr
    have hab : a ≠ b := fun h => hnd.1 (h ▸ hb)
    exact hdisj a (by simp) b (by simp [hb]) hab x hxa hxb
private lemma build_star_w {L : Space} (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {p : ℕ} (hp : p < 5)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hprof : ∀ γ : Fin 5, ((TSet L).attach.filter fun A => c A = γ).card = profSz p γ.val)
    {r : ℕ} (uAt : Fin r → Point) (hu_inj : Function.Injective uAt)
    (huW : ∀ u : Fin r, uAt u ∈ (TSet L).biUnion id)
    (c0 : Fin r → Fin 5) (hc0_inj : Function.Injective c0)
    (hc0_av : ∀ u : Fin r, uAt u ∉ SCol L c (c0 u))
    (hsz3_cov : ∀ γ : Fin 5, profSz p γ.val = 3 → (∀ u : Fin r, c0 u ≠ γ) →
      ∀ u : Fin r, uAt u ∈ SCol L c γ) :
    ∃ w : Fin 5 → Point,
      Function.Injective w ∧
      (∀ γ : Fin 5, w γ ∈ (TSet L).biUnion id) ∧
      (∀ γ : Fin 5, w γ ∉ SCol L c γ) ∧
      (∀ u : Fin r, w (c0 u) = uAt u) := by
  let W := (TSet L).biUnion id
  have hS_card : ∀ γ : Fin 5, (SCol L c γ).card = 3 * profSz p γ.val := fun γ => by
    rw [SCol_card hmax hc γ, hprof γ]
  suffices hstep : ∀ k : ℕ, k ≤ 5 →
      ∃ w : Fin 5 → Point,
        (∀ u : Fin r, w (c0 u) = uAt u) ∧
        (∀ γ : Fin 5, (γ.val < k ∨ ∃ u : Fin r, c0 u = γ) → w γ ∈ W ∧ w γ ∉ SCol L c γ) ∧
        (∀ i j : Fin 5, (i.val < k ∨ ∃ u : Fin r, c0 u = i) →
          (j.val < k ∨ ∃ u : Fin r, c0 u = j) → w i = w j → i = j) by
    obtain ⟨w, hw0, hwW, hwinj⟩ := hstep 5 (le_refl 5)
    exact ⟨w, fun i j h => hwinj i j (Or.inl i.isLt) (Or.inl j.isLt) h,
      fun γ => (hwW γ (Or.inl γ.isLt)).1, fun γ => (hwW γ (Or.inl γ.isLt)).2, hw0⟩
  intro k
  induction k with
  | zero =>
    intro _
    let w : Fin 5 → Point := fun γ =>
      if h : ∃ u : Fin r, c0 u = γ then uAt h.choose else 0
    refine ⟨w, ?_, ?_, ?_⟩
    · intro u
      have hex : ∃ u' : Fin r, c0 u' = c0 u := ⟨u, rfl⟩
      simp only [w, dif_pos hex]
      exact congrArg uAt (hc0_inj hex.choose_spec)
    · intro γ hγ
      rcases hγ with hlt | hex
      · omega
      · simp only [w, dif_pos hex]
        let u := hex.choose
        have hu : c0 u = γ := hex.choose_spec
        exact ⟨huW u, by show uAt u ∉ SCol L c γ; rw [← hu]; exact hc0_av u⟩
    · intro i j hi hj heq
      rcases hi with hlt | hi; · omega
      rcases hj with hlt | hj; · omega
      simp only [w, dif_pos hi, dif_pos hj] at heq
      have hch := hu_inj heq
      rw [← hi.choose_spec, ← hj.choose_spec, hch]
  | succ k ih =>
    intro hk5
    obtain ⟨w, hw0, hwW, hwinj⟩ := ih (by omega)
    let γ : Fin 5 := ⟨k, by omega⟩
    by_cases hex : ∃ u : Fin r, c0 u = γ
    · refine ⟨w, hw0, ?_, ?_⟩
      · intro i hi
        by_cases hik : i.val = k
        · have hiγ : i = γ := Fin.ext hik; rw [hiγ]; exact hwW γ (Or.inr hex)
        · exact hwW i (by rcases hi with h | h; exact Or.inl (by omega); exact Or.inr h)
      · intro i j hi hj hweq
        have hi' : i.val < k ∨ ∃ u : Fin r, c0 u = i := by
          rcases hi with h | h
          · by_cases hik : i.val = k
            · exact Or.inr ((Fin.ext hik : i = γ).symm ▸ hex)
            · exact Or.inl (by omega)
          · exact Or.inr h
        have hj' : j.val < k ∨ ∃ u : Fin r, c0 u = j := by
          rcases hj with h | h
          · by_cases hjk : j.val = k
            · exact Or.inr ((Fin.ext hjk : j = γ).symm ▸ hex)
            · exact Or.inl (by omega)
          · exact Or.inr h
        exact hwinj i j hi' hj' hweq
    ·
      let Dom : Finset (Fin 5) := univ.filter fun i : Fin 5 => i.val < k ∨ ∃ u : Fin r, c0 u = i
      let Used : Block := Dom.image w
      have hγ_notDom : γ ∉ Dom := by
        intro h; obtain ⟨_, hlt | h⟩ := mem_filter.mp h
        · change k < k at hlt; omega
        · exact hex h
      have hDom_le4 : Dom.card ≤ 4 := by
        have hsub : Dom ⊆ (univ : Finset (Fin 5)).erase γ := fun i hi =>
          mem_erase.mpr ⟨fun h => hγ_notDom (h ▸ hi), mem_univ i⟩
        have h1 := card_le_card hsub
        rw [card_erase_of_mem (mem_univ γ), card_univ, Fintype.card_fin] at h1
        exact h1
      have hbad_le10 : (SCol L c γ ∪ Used).card ≤ 10 := by
        by_cases hsz3 : profSz p γ.val = 3
        · have hk_le1 : k ≤ 1 := profSz_eq3_imp_le1 hp γ.isLt hsz3
          let DomLt : Finset (Fin 5) := univ.filter fun i : Fin 5 => i.val < k
          have hsub_union : SCol L c γ ∪ Used ⊆ SCol L c γ ∪ DomLt.image w := by
            intro x hx
            rcases mem_union.mp hx with hS | hU
            · exact mem_union_left _ hS
            · obtain ⟨i, hiDom, rfl⟩ := mem_image.mp hU
              obtain ⟨_, hilt | ⟨u, rfl⟩⟩ := mem_filter.mp hiDom
              · exact mem_union_right _ (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hilt⟩, rfl⟩)
              · rw [hw0 u]
                exact mem_union_left _ (hsz3_cov γ hsz3 (fun u' h => hex ⟨u', h⟩) u)
          have hDomLt_le1 : DomLt.card ≤ 1 := by
            have hsub' : DomLt ⊆ if k = 0 then ∅ else {(0 : Fin 5)} := by
              intro i hi
              have hilt : i.val < k := (mem_filter.mp hi).2
              split_ifs with hk0
              · omega
              · simp only [mem_singleton]; exact Fin.ext (by omega)
            have h1 := card_le_card hsub'
            split_ifs at h1 with hk0
            · rw [card_empty] at h1; omega
            · rw [card_singleton] at h1; exact h1
          have hImg := card_image_le (f := w) (s := DomLt)
          have hSc := hS_card γ
          calc (SCol L c γ ∪ Used).card ≤ (SCol L c γ ∪ DomLt.image w).card := card_le_card hsub_union
            _ ≤ (SCol L c γ).card + (DomLt.image w).card := card_union_le _ _
            _ ≤ 10 := by omega
        · have hsz_le2 : profSz p γ.val ≤ 2 := profSz_le2_of_ne3 hp γ.isLt hsz3
          have hU : Used.card ≤ Dom.card := card_image_le
          have hSc := hS_card γ
          calc (SCol L c γ ∪ Used).card ≤ (SCol L c γ).card + Used.card := card_union_le _ _
            _ ≤ 10 := by omega
      have hpos : 0 < (W \ (SCol L c γ ∪ Used)).card := by
        have := le_card_sdiff (SCol L c γ ∪ Used) W
        have hW11 : W.card = 11 := hsupp; omega
      obtain ⟨x, hx⟩ := card_pos.mp hpos
      obtain ⟨hxW, hxBad⟩ := mem_sdiff.mp hx
      have hxS : x ∉ SCol L c γ := fun h => hxBad (mem_union_left _ h)
      have hxU : x ∉ Used := fun h => hxBad (mem_union_right _ h)
      let w' : Fin 5 → Point := Function.update w γ x
      refine ⟨w', ?_, ?_, ?_⟩
      · intro u
        have hne : c0 u ≠ γ := fun h => hex ⟨u, h⟩
        simp only [w', Function.update_of_ne hne, hw0 u]
      · intro i hi
        by_cases hiγ : i = γ
        · subst hiγ; simp only [w', Function.update_self]; exact ⟨hxW, hxS⟩
        · simp only [w', Function.update_of_ne hiγ]
          have hi' : i.val < k ∨ ∃ u : Fin r, c0 u = i := by
            rcases hi with h | h
            · have : i.val ≠ k := fun heq => hiγ (Fin.ext heq)
              exact Or.inl (by omega)
            · exact Or.inr h
          exact hwW i hi'
      · intro i j hi hj hweq
        by_cases hiγ : i = γ <;> by_cases hjγ : j = γ
        · exact hiγ.trans hjγ.symm
        · exfalso; subst hiγ; simp only [w', Function.update_self, Function.update_of_ne hjγ] at hweq
          have hjDom : j ∈ Dom := mem_filter.mpr ⟨mem_univ _, by
            rcases hj with h | h
            · have : j.val ≠ k := fun heq => hjγ (Fin.ext heq); exact Or.inl (by omega)
            · exact Or.inr h⟩
          exact hxU (mem_image.mpr ⟨j, hjDom, hweq.symm⟩)
        · exfalso; subst hjγ; simp only [w', Function.update_self, Function.update_of_ne hiγ] at hweq
          have hiDom : i ∈ Dom := mem_filter.mpr ⟨mem_univ _, by
            rcases hi with h | h
            · have : i.val ≠ k := fun heq => hiγ (Fin.ext heq); exact Or.inl (by omega)
            · exact Or.inr h⟩
          exact hxU (mem_image.mpr ⟨i, hiDom, hweq⟩)
        · simp only [w', Function.update_of_ne hiγ, Function.update_of_ne hjγ] at hweq
          have hi' : i.val < k ∨ ∃ u : Fin r, c0 u = i := by
            rcases hi with h | h
            · have : i.val ≠ k := fun heq => hiγ (Fin.ext heq); exact Or.inl (by omega)
            · exact Or.inr h
          have hj' : j.val < k ∨ ∃ u : Fin r, c0 u = j := by
            rcases hj with h | h
            · have : j.val ≠ k := fun heq => hjγ (Fin.ext heq); exact Or.inl (by omega)
            · exact Or.inr h
          exact hwinj i j hi' hj' hweq
private lemma range5_eq_finRange : List.range 5 = (List.finRange 5).map Fin.val := by decide
private lemma filter_range5_len (f : ℕ → Bool) :
    ((List.range 5).filter f).length = ((univ : Finset (Fin 5)).filter fun γ => f γ.val = true).card := by
  rw [range5_eq_finRange, List.filter_map, List.length_map,
    ← List.toFinset_card_of_nodup ((List.nodup_finRange 5).filter _)]
  congr 1; ext γ; simp
private lemma map_range5_sum (f : ℕ → ℕ) :
    ((List.range 5).map f).sum = ∑ γ : Fin 5, f γ.val := by
  rw [range5_eq_finRange, List.map_map, Fin.sum_univ_def]; rfl
private lemma find?_range_some {r : ℕ} {f : ℕ → Bool} {u : ℕ}
    (h : (List.range r).find? f = some u) :
    u < r ∧ f u = true := by
  have h1 := List.mem_of_find?_eq_some h
  have h2 := List.find?_some h
  exact ⟨List.mem_range.mp h1, h2⟩
private lemma find?_range_none {r : ℕ} {f : ℕ → Bool}
    (h : (List.range r).find? f = none) :
    ∀ u < r, f u = false := by
  intro u hu
  have := List.find?_eq_none.mp h u (List.mem_range.mpr hu)
  cases hfu : f u
  · rfl
  · exact absurd hfu this
set_option maxHeartbeats 800000 in
private lemma realize_plan_m89 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hW : ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v)
    {p : ℕ} (hp : p < 5) (hpm : profM p = (TSet L).card)
    {c : ↑(TSet L) → Fin 5} (hc : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c A ≠ c B)
    (hprof : ∀ γ : Fin 5, ((TSet L).attach.filter fun A => c A = γ).card = profSz p γ.val)
    {gs : List (Nat × Nat)} {pl : Nat × Nat × Nat × Nat × Nat × Nat}
    (hvp : validPlan p gs pl = true)
    (r : ℕ) (hr_eq : (expandGs 0 gs).length = r)
    (uAt : ℕ → Point) (tAt : ℕ → ↑(TSet L))
    (hu_inj : ∀ i < r, ∀ j < r, uAt i = uAt j → i = j)
    (hu_mem_R1 : ∀ i < r, uAt i ∈ ((TSet L).biUnion id).filter fun v => deg (TSet L) v = 1)
    (hR1_surj : ∀ v : Point, deg (TSet L) v = 1 → ∃ i < r, uAt i = v)
    (hu_in_t : ∀ i < r, uAt i ∈ (tAt i).1)
    (hpart_iff : ∀ i < r, ∀ j < r,
      ((expandGs 0 gs).getD i (0, 0)).1 = ((expandGs 0 gs).getD j (0, 0)).1 ↔ tAt i = tAt j)
    (hcT_eq : ∀ i < r, ((expandGs 0 gs).getD i (0, 0)).2 = (c (tAt i)).val) :
    Colorable L := by
  let W := (TSet L).biUnion id
  let R1 := W.filter fun v => deg (TSet L) v = 1
  let verts := expandGs 0 gs
  let part := fun u => (verts.getD u (0, 0)).1
  let cT := fun u => (verts.getD u (0, 0)).2
  let c0 := fun u => getC0 pl.1 u
  let wOfCol := fun col => (List.range r).find? fun u => c0 u == col
  let hitCol := fun col u =>
    let ap := getAct pl col
    match actKind ap with
    | 1 => if actA ap == u then 1 else 0
    | 2 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | 3 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | 4 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0) + (if actC ap == u then 1 else 0)
    | 5 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0) + (if actC ap == u then 1 else 0)
    | 6 => (if actA ap == u then 1 else 0) + (if actB ap == u then 1 else 0)
    | _ => 0
  let hit := fun u => ((List.range 5).map fun col => hitCol col u).sum
  let pcnt := fun u => ((List.range 5).filter fun col =>
    let ap := getAct pl col
    ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u))).length
  let pmate := fun u =>
    match (List.range 5).find? fun col =>
      let ap := getAct pl col
      ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u)) with
    | some col =>
      let ap := getAct pl col
      if actA ap == u then actB ap else actA ap
    | none => 0
  let sz2s := fun u => ((List.range 5).filter fun col =>
    let ap := getAct pl col
    (profSz p col == 2) &&
    (((actKind ap == 1) && (actA ap == u)) ||
     ((actKind ap == 6) && ((actA ap == u) || (actB ap == u))))).length
  have hvp' :
      ((List.range r).all (fun u => decide (c0 u < 5) && (c0 u != cT u)) &&
       (List.range r).all (fun u1 => (List.range r).all fun u2 => (u1 == u2) || (c0 u1 != c0 u2)) &&
       (List.range 5).all (fun col =>
         !(profSz p col == 3) || !((List.range r).any fun u => cT u != col) || (wOfCol col).isSome)) = true ∧
      ((List.range 5).all fun col =>
        let ap := getAct pl col; let k := actKind ap; let a := actA ap; let b := actB ap; let cc := actC ap
        let sz := profSz p col
        let av := fun u => decide (u < r) && (col != c0 u) && (col != cT u)
        match k with
        | 0 => true
        | 1 => decide (sz ≤ 2) && av a
        | 2 => decide (sz ≤ 2 ∧ a < b) && av a && av b && (part a != part b)
        | 3 => (sz == 1) && decide (a < b) && av a && av b
        | 4 => (sz == 1) && decide (a < b) && av a && av b && (part a != part b) && av cc && (cc != a) && (cc != b)
        | 5 => (sz == 1) && decide (a < b ∧ b < cc) && av a && av b && av cc && (part a == part b) && (part b == part cc)
        | 6 => (sz == 2) && (a != b) && av a && av b && (part a == part b) &&
               match wOfCol col with | some ww => part ww == part a | none => false
        | _ => false) = true ∧
      ((List.range 5).all fun c1 => (List.range 5).all fun c2 =>
        decide (c2 ≤ c1) ||
        let ap1 := getAct pl c1; let ap2 := getAct pl c2
        !(((actKind ap1 == 2) || (actKind ap1 == 4)) && ((actKind ap2 == 2) || (actKind ap2 == 4))) ||
        (actA ap1 != actA ap2) || (actB ap1 != actB ap2)) = true ∧
      (decide (((List.range 5).filter fun col => actKind (getAct pl col) == 6).length ≤ 1) &&
       (List.range r).all (fun u => decide (1 ≤ hit u ∧ hit u ≤ 2)) &&
       decide (((List.range r).filter fun u => hit u == 1).length ≤ 1)) = true ∧
      ((List.range 5).all fun col =>
        if profSz p col != 2 then true
        else
          let ap := getAct pl col
          match actKind ap with
          | 6 => (pcnt (actB ap) == 0) && (sz2s (actB ap) == 1)
          | 1 =>
            let u := actA ap
            if pcnt u == 0 then true
            else if pcnt u == 1 then
              let v := pmate u
              (wOfCol col == some v) || (col == cT v) ||
              (match wOfCol col with | some ww => part ww == part u | none => false)
            else false
          | _ => true) = true := by
    unfold validPlan at hvp
    dsimp only at hvp
    rw [hr_eq] at hvp
    simp only [Bool.and_eq_true] at hvp
    refine ⟨?_, hvp.1.1.1.2, hvp.1.1.2, ?_, hvp.2⟩
    · simp only [Bool.and_eq_true]; exact ⟨⟨hvp.1.1.1.1.1.1, hvp.1.1.1.1.1.2⟩, hvp.1.1.1.1.2⟩
    · simp only [Bool.and_eq_true]; exact ⟨⟨hvp.1.2.1.1, hvp.1.2.1.2⟩, hvp.1.2.2⟩
  obtain ⟨hc0V, hactsV, hpairD, hhitV, hsafeV⟩ := hvp'
  simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, bne_iff_ne,
    beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at hc0V hhitV
  have huW : ∀ i < r, uAt i ∈ W := fun i hi => (mem_filter.mp (hu_mem_R1 i hi)).1
  have hu_deg1 : ∀ i < r, deg (TSet L) (uAt i) = 1 := fun i hi => (mem_filter.mp (hu_mem_R1 i hi)).2
  have hW_ne0 : ∀ v ∈ W, v ≠ v₀ := fun v hv h => by
    subst h; obtain ⟨t, ht, hvt⟩ := mem_biUnion.mp hv
    have : 0 < deg (TSet L) v := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hvt⟩⟩; omega
  have hu_notS : ∀ i < r, ∀ γ : Fin 5, γ.val ≠ cT i → uAt i ∉ SCol L c γ := by
    intro i hi γ hne hm
    obtain ⟨A, hA, huA⟩ := mem_biUnion.mp hm
    have hle1 : ((TSet L).filter fun b => uAt i ∈ b).card ≤ 1 := by
      change deg (TSet L) (uAt i) ≤ 1; have := hu_deg1 i hi; omega
    have hAt : A.1 = (tAt i).1 := card_le_one.mp hle1 _
      (mem_filter.mpr ⟨A.2, huA⟩) _ (mem_filter.mpr ⟨(tAt i).2, hu_in_t i hi⟩)
    have hAc : c A = c (tAt i) := by rw [Subtype.ext hAt]
    have hval : γ.val = (c (tAt i)).val := by rw [← (mem_filter.mp hA).2, hAc]
    exact hne (hval.trans (hcT_eq i hi).symm)
  have hu_inS : ∀ i < r, ∀ γ : Fin 5, γ.val = cT i → uAt i ∈ SCol L c γ := by
    intro i hi γ heq
    have hce : c (tAt i) = γ := Fin.ext ((hcT_eq i hi).symm.trans heq.symm)
    exact mem_biUnion.mpr ⟨tAt i, mem_filter.mpr ⟨mem_attach _ _, hce⟩, hu_in_t i hi⟩
  have hnoT_diff : ∀ i < r, ∀ j < r, part i ≠ part j → ∀ t ∈ TSet L, ¬ ({uAt i, uAt j} : Block) ⊆ t := by
    intro i hi j hj hne t ht hsub
    have hi_t : uAt i ∈ t := hsub (by simp)
    have hj_t : uAt j ∈ t := hsub (by simp)
    have hle1i : ((TSet L).filter fun b => uAt i ∈ b).card ≤ 1 := by
      change deg (TSet L) (uAt i) ≤ 1; have := hu_deg1 i hi; omega
    have hle1j : ((TSet L).filter fun b => uAt j ∈ b).card ≤ 1 := by
      change deg (TSet L) (uAt j) ≤ 1; have := hu_deg1 j hj; omega
    have h1 : t = (tAt i).1 := card_le_one.mp hle1i _
      (mem_filter.mpr ⟨ht, hi_t⟩) _ (mem_filter.mpr ⟨(tAt i).2, hu_in_t i hi⟩)
    have h2 : t = (tAt j).1 := card_le_one.mp hle1j _
      (mem_filter.mpr ⟨ht, hj_t⟩) _ (mem_filter.mpr ⟨(tAt j).2, hu_in_t j hj⟩)
    exact hne ((hpart_iff i hi j hj).mpr (Subtype.ext (h1.symm.trans h2)))
  have hc0_lt : ∀ i < r, c0 i < 5 := fun i hi => (hc0V.1.1 i hi).1
  have hc0_ne_cT : ∀ i < r, c0 i ≠ cT i := fun i hi => (hc0V.1.1 i hi).2
  have hc0_inj : ∀ i < r, ∀ j < r, c0 i = c0 j → i = j := fun i hi j hj heq => by
    rcases hc0V.1.2 i hi j hj with h | h
    · exact h
    · exact absurd heq h
  obtain ⟨w, hw_inj, hwW, hwS, hw_c0⟩ :
      ∃ w : Fin 5 → Point, Function.Injective w ∧ (∀ γ : Fin 5, w γ ∈ W) ∧
        (∀ γ : Fin 5, w γ ∉ SCol L c γ) ∧ (∀ i (hi : i < r), w ⟨c0 i, hc0_lt i hi⟩ = uAt i) := by
    let uFin : Fin r → Point := fun i => uAt i.val
    let c0Fin : Fin r → Fin 5 := fun i => ⟨c0 i.val, hc0_lt i.val i.isLt⟩
    obtain ⟨w, h1, h2, h3, h4⟩ := build_star_w hmax hsupp hp hc hprof uFin
      (fun i j h => Fin.ext (hu_inj i.val i.isLt j.val j.isLt h))
      (fun i => huW i.val i.isLt) c0Fin
      (fun i j h => Fin.ext (hc0_inj i.val i.isLt j.val j.isLt (congrArg Fin.val h)))
      (fun i => hu_notS i.val i.isLt (c0Fin i) (hc0_ne_cT i.val i.isLt))
      (fun γ hsz3 hno u => by
        have hcol := hc0V.2 γ.val γ.isLt
        have hnot_f : (profSz p γ.val == 3) = true := beq_iff_eq.mpr hsz3
        have hnot_some : (wOfCol γ.val).isSome = false := by
          cases hwf : wOfCol γ.val with
          | none => rfl
          | some i =>
            obtain ⟨hir, hic⟩ := find?_range_some hwf
            exact absurd (Fin.ext (beq_iff_eq.mp hic)) (hno ⟨i, hir⟩)
        rw [hnot_f, hnot_some] at hcol
        have hnoany : ((List.range r).any fun u => cT u != γ.val) = false := by
          simpa using hcol
        have hall : ∀ i < r, cT i = γ.val := by
          intro i hi; by_contra hne
          have hany : ((List.range r).any fun u => cT u != γ.val) = true :=
            List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, bne_iff_ne.mpr hne⟩
          rw [hany] at hnoany; exact Bool.noConfusion hnoany
        exact hu_inS u.val u.isLt γ (hall u.val u.isLt).symm)
    exact ⟨w, h1, h2, h3, fun i hi => h4 ⟨i, hi⟩⟩
  have hw_wOfCol : ∀ (γ : Fin 5) (u : ℕ), wOfCol γ.val = some u → u < r ∧ w γ = uAt u := by
    intro γ u h
    obtain ⟨hur, hcu⟩ := find?_range_some h
    have hcu' : c0 u = γ.val := beq_iff_eq.mp hcu
    refine ⟨hur, ?_⟩
    have : γ = ⟨c0 u, hc0_lt u hur⟩ := Fin.ext hcu'.symm
    rw [this]; exact hw_c0 u hur
  have hu_ne_w : ∀ i < r, ∀ γ : Fin 5, γ.val ≠ c0 i → uAt i ≠ w γ := by
    intro i hi γ hne heq
    have h1 : w ⟨c0 i, hc0_lt i hi⟩ = w γ := (hw_c0 i hi).trans heq
    have h2 : (⟨c0 i, hc0_lt i hi⟩ : Fin 5) = γ := hw_inj h1
    exact hne (congrArg Fin.val h2).symm
  have hS_card : ∀ γ : Fin 5, (SCol L c γ).card = 3 * profSz p γ.val := fun γ => by
    rw [SCol_card hmax hc γ, hprof γ]
  have hact_ok : ∀ γ : Fin 5,
      match actKind (getAct pl γ.val) with
      | 0 => True
      | 1 => profSz p γ.val ≤ 2 ∧ actA (getAct pl γ.val) < r ∧
             γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val))
      | 2 => profSz p γ.val ≤ 2 ∧ actA (getAct pl γ.val) < actB (getAct pl γ.val) ∧
             actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
             actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val)) ∧
             part (actA (getAct pl γ.val)) ≠ part (actB (getAct pl γ.val))
      | 3 => profSz p γ.val = 1 ∧ actA (getAct pl γ.val) < actB (getAct pl γ.val) ∧
             actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
             actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val))
      | 4 => profSz p γ.val = 1 ∧ actA (getAct pl γ.val) < actB (getAct pl γ.val) ∧
             actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
             actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val)) ∧
             part (actA (getAct pl γ.val)) ≠ part (actB (getAct pl γ.val)) ∧
             actC (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actC (getAct pl γ.val)) ∧ γ.val ≠ cT (actC (getAct pl γ.val)) ∧
             actC (getAct pl γ.val) ≠ actA (getAct pl γ.val) ∧ actC (getAct pl γ.val) ≠ actB (getAct pl γ.val)
      | 5 => profSz p γ.val = 1 ∧ actA (getAct pl γ.val) < actB (getAct pl γ.val) ∧
             actB (getAct pl γ.val) < actC (getAct pl γ.val) ∧
             actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
             actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val)) ∧
             actC (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actC (getAct pl γ.val)) ∧ γ.val ≠ cT (actC (getAct pl γ.val)) ∧
             part (actA (getAct pl γ.val)) = part (actB (getAct pl γ.val)) ∧
             part (actB (getAct pl γ.val)) = part (actC (getAct pl γ.val))
      | 6 => profSz p γ.val = 2 ∧ actA (getAct pl γ.val) ≠ actB (getAct pl γ.val) ∧
             actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
             actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val)) ∧
             part (actA (getAct pl γ.val)) = part (actB (getAct pl γ.val)) ∧
             ∃ ww, wOfCol γ.val = some ww ∧ part ww = part (actA (getAct pl γ.val))
      | _ => False := by
    intro γ
    have h := List.all_eq_true.mp hactsV γ.val (List.mem_range.mpr γ.isLt)
    dsimp only at h
    cases hk : actKind (getAct pl γ.val) with
    | zero => trivial
    | succ k' =>
      rw [hk] at h
      rcases k' with _ | _ | _ | _ | _ | _ | _
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        rcases h with ⟨h1, ⟨⟨h2, h3⟩, h4⟩⟩; exact ⟨h1, h2, h3, h4⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne] at h
        rcases h with ⟨⟨⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩⟩, ⟨⟨h6, h7⟩, h8⟩⟩, h9⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
        rcases h with ⟨⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩⟩, ⟨⟨h6, h7⟩, h8⟩⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, ⟨⟨h3, h4⟩, h5⟩⟩, ⟨⟨h6, h7⟩, h8⟩⟩, h9⟩, ⟨⟨h10, h11⟩, h12⟩⟩, h13⟩, h14⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
        rcases h with ⟨⟨⟨⟨⟨⟨h1, ⟨h2, h3⟩⟩, ⟨⟨h4, h5⟩, h6⟩⟩, ⟨⟨h7, h8⟩, h9⟩⟩, ⟨⟨h10, h11⟩, h12⟩⟩, h13⟩, h14⟩
        exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
      · simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at h
        refine ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2.1.1, h.1.1.1.2.1.2, h.1.1.1.2.2,
          h.1.1.2.1.1, h.1.1.2.1.2, h.1.1.2.2, h.1.2, ?_⟩
        cases hwf : wOfCol γ.val with
        | none => rw [hwf] at h; simp at h
        | some ww => rw [hwf] at h; exact ⟨ww, rfl, beq_iff_eq.mp h.2⟩
      · simp at h
  have hpair_ne : ∀ c1 c2 : Fin 5, c1 ≠ c2 →
      (actKind (getAct pl c1.val) = 2 ∨ actKind (getAct pl c1.val) = 4) →
      (actKind (getAct pl c2.val) = 2 ∨ actKind (getAct pl c2.val) = 4) →
      ({uAt (actA (getAct pl c1.val)), uAt (actB (getAct pl c1.val))} : Block) ≠
        {uAt (actA (getAct pl c2.val)), uAt (actB (getAct pl c2.val))} := by
    intro c1 c2 hne hp1 hp2 heq
    have hlt_or : c1.val < c2.val ∨ c2.val < c1.val := by
      have : c1.val ≠ c2.val := fun h => hne (Fin.ext h); omega
    have hne_ab : ∀ x y : Fin 5, x.val < y.val →
        (actKind (getAct pl x.val) = 2 ∨ actKind (getAct pl x.val) = 4) →
        (actKind (getAct pl y.val) = 2 ∨ actKind (getAct pl y.val) = 4) →
        actA (getAct pl x.val) ≠ actA (getAct pl y.val) ∨ actB (getAct pl x.val) ≠ actB (getAct pl y.val) := by
      intro x y hxy hpx hpy
      have h1 := List.all_eq_true.mp (List.all_eq_true.mp hpairD x.val (List.mem_range.mpr x.isLt))
        y.val (List.mem_range.mpr y.isLt)
      have hnot_le : decide (y.val ≤ x.val) = false := decide_eq_false (by omega)
      have ht1 : ((actKind (getAct pl x.val) == 2) || (actKind (getAct pl x.val) == 4)) = true := by
        rcases hpx with h | h <;> simp [h]
      have ht2 : ((actKind (getAct pl y.val) == 2) || (actKind (getAct pl y.val) == 4)) = true := by
        rcases hpy with h | h <;> simp [h]
      dsimp only at h1
      rw [hnot_le, ht1, ht2] at h1
      simpa [Bool.or_eq_true, bne_iff_ne] using h1
    have hord1 : actA (getAct pl c1.val) < actB (getAct pl c1.val) ∧ actA (getAct pl c1.val) < r ∧ actB (getAct pl c1.val) < r := by
      have h := hact_ok c1; rcases hp1 with hk | hk <;> rw [hk] at h
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
    have hord2 : actA (getAct pl c2.val) < actB (getAct pl c2.val) ∧ actA (getAct pl c2.val) < r ∧ actB (getAct pl c2.val) < r := by
      have h := hact_ok c2; rcases hp2 with hk | hk <;> rw [hk] at h
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
      · exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.2.1⟩
    have hsame : actA (getAct pl c1.val) = actA (getAct pl c2.val) ∧ actB (getAct pl c1.val) = actB (getAct pl c2.val) := by
      have h1 : uAt (actA (getAct pl c1.val)) ∈ ({uAt (actA (getAct pl c2.val)), uAt (actB (getAct pl c2.val))} : Block) := by
        rw [← heq]; simp
      have h2 : uAt (actB (getAct pl c1.val)) ∈ ({uAt (actA (getAct pl c2.val)), uAt (actB (getAct pl c2.val))} : Block) := by
        rw [← heq]; simp
      simp only [mem_insert, mem_singleton] at h1 h2
      rcases h1 with ha1 | ha1 <;> rcases h2 with hb1 | hb1
      · have := hu_inj _ hord1.2.1 _ hord2.2.1 ha1; have := hu_inj _ hord1.2.2 _ hord2.2.1 hb1; omega
      · exact ⟨hu_inj _ hord1.2.1 _ hord2.2.1 ha1, hu_inj _ hord1.2.2 _ hord2.2.2 hb1⟩
      · have := hu_inj _ hord1.2.1 _ hord2.2.2 ha1; have := hu_inj _ hord1.2.2 _ hord2.2.1 hb1; omega
      · have := hu_inj _ hord1.2.1 _ hord2.2.2 ha1; have := hu_inj _ hord1.2.2 _ hord2.2.2 hb1; omega
    rcases hlt_or with hlt | hlt
    · rcases hne_ab c1 c2 hlt hp1 hp2 with h | h <;> exact h (by tauto)
    · rcases hne_ab c2 c1 hlt hp2 hp1 with h | h <;> exact h (by tauto)
  let N0 : Fin 5 → Space := fun γ => {({v₀, w γ} : Block)}
  have hP0 := star_seed_valid hsize hlin hcov hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hwS
  let isPairCol (γ : Fin 5) : Prop := actKind (getAct pl γ.val) = 2 ∨ actKind (getAct pl γ.val) = 4
  let pairEdge (γ : Fin 5) : Block := {uAt (actA (getAct pl γ.val)), uAt (actB (getAct pl γ.val))}
  have hStage1 : ∀ k : ℕ, k ≤ 5 →
      ∃ N : Fin 5 → Space,
        PartialSeed L v₀ c w N ∧
        (∀ γ : Fin 5, k ≤ γ.val → N γ = {({v₀, w γ} : Block)}) ∧
        (∀ γ : Fin 5, γ.val < k →
          N γ = if isPairCol γ then insert (pairEdge γ) {({v₀, w γ} : Block)} else {({v₀, w γ} : Block)}) ∧
        extraEdges v₀ N = ((univ : Finset (Fin 5)).filter fun γ => γ.val < k ∧ isPairCol γ).image pairEdge := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨N0, hP0, fun _ _ => rfl, fun γ h => by omega, ?_⟩
      ext e; simp only [extraEdges, Absorbed, N0, mem_filter, mem_biUnion, mem_univ, true_and,
        mem_singleton, mem_image]
      constructor
      · rintro ⟨⟨γ, rfl⟩, hno0⟩; exact absurd (by simp) hno0
      · rintro ⟨γ, ⟨h, _⟩, _⟩; omega
    | succ k ih =>
      intro hk5
      obtain ⟨N, hP, hge, hlt, hex⟩ := ih (by omega)
      let γ : Fin 5 := ⟨k, by omega⟩
      by_cases hpc : isPairCol γ
      · have hok := hact_ok γ
        have hab : actA (getAct pl γ.val) < actB (getAct pl γ.val) ∧
            actA (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actA (getAct pl γ.val)) ∧ γ.val ≠ cT (actA (getAct pl γ.val)) ∧
            actB (getAct pl γ.val) < r ∧ γ.val ≠ c0 (actB (getAct pl γ.val)) ∧ γ.val ≠ cT (actB (getAct pl γ.val)) ∧
            part (actA (getAct pl γ.val)) ≠ part (actB (getAct pl γ.val)) := by
          rcases hpc with hk | hk <;> rw [hk] at hok
          · exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1,
              hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2⟩
          · exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2.1, hok.2.2.2.2.1,
              hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.1, hok.2.2.2.2.2.2.2.2.1⟩
        let a := actA (getAct pl γ.val)
        let b := actB (getAct pl γ.val)
        have hNγ : N γ = {({v₀, w γ} : Block)} := hge γ (le_refl k)
        have hused : usedW L c v₀ N γ = SCol L c γ ∪ {w γ} := usedW_eq_of_star L c (hW_ne0 _ (hwW γ)) hNγ
        have ha0 : uAt a ≠ v₀ := hW_ne0 _ (huW a hab.2.1)
        have hb0 : uAt b ≠ v₀ := hW_ne0 _ (huW b hab.2.2.2.2.1)
        have hab_ne : uAt a ≠ uAt b := fun h => by have := hu_inj a hab.2.1 b hab.2.2.2.2.1 h; omega
        have ha_free : uAt a ∉ usedIn L c N γ := not_mem_usedIn_of_not_mem_usedW ha0 (by
          rw [hused]; simp [hu_notS a hab.2.1 γ hab.2.2.2.1, hu_ne_w a hab.2.1 γ hab.2.2.1])
        have hb_free : uAt b ∉ usedIn L c N γ := not_mem_usedIn_of_not_mem_usedW hb0 (by
          rw [hused]; simp [hu_notS b hab.2.2.2.2.1 γ hab.2.2.2.2.2.2.1, hu_ne_w b hab.2.2.2.2.1 γ hab.2.2.2.2.2.1])
        have hnew : uAt b ∉ extraNbrs v₀ N (uAt a) := by
          intro h; have hm : pairEdge γ ∈ extraEdges v₀ N := (mem_filter.mp h).2
          rw [hex] at hm
          obtain ⟨γ', hγ', heq⟩ := mem_image.mp hm
          obtain ⟨_, hγ'lt, hγ'p⟩ := mem_filter.mp hγ'
          exact hpair_ne γ' γ (fun h => by rw [h] at hγ'lt; change k < k at hγ'lt; omega) hγ'p hpc heq
        have hstep := add_edge_to_seed hsize hlin hcov hP γ hab_ne ha0 hb0
          (hnoT_diff a hab.2.1 b hab.2.2.2.2.1 hab.2.2.2.2.2.2.2) ha_free hb_free hnew
        obtain ⟨hP', hoth, hself, hex', _⟩ := hstep
        refine ⟨Function.update N γ (insert (pairEdge γ) (N γ)), hP', ?_, ?_, ?_⟩
        · intro i hi; rw [hoth i (fun h => by rw [h] at hi; change k + 1 ≤ k at hi; omega)]; exact hge i (by omega)
        · intro i hi
          by_cases hig : i = γ
          · subst hig; rw [hself, hNγ, if_pos hpc]
          · rw [hoth i hig]; exact hlt i (by have : i.val ≠ k := fun h => hig (Fin.ext h); omega)
        · rw [hex', hex]; ext e
          simp only [mem_insert, mem_image, mem_filter, mem_univ, true_and]
          constructor
          · rintro (rfl | ⟨i, ⟨hilt, hip⟩, rfl⟩)
            · exact ⟨γ, ⟨Nat.lt_succ_self k, hpc⟩, rfl⟩
            · exact ⟨i, ⟨by omega, hip⟩, rfl⟩
          · rintro ⟨i, ⟨hilt, hip⟩, rfl⟩
            by_cases hig : i = γ
            · subst hig; exact Or.inl rfl
            · exact Or.inr ⟨i, ⟨by have : i.val ≠ k := fun h => hig (Fin.ext h); omega, hip⟩, rfl⟩
      · refine ⟨N, hP, fun i hi => hge i (by omega), ?_, ?_⟩
        · intro i hi
          by_cases hig : i = γ
          · subst hig; rw [if_neg hpc]; exact hge γ (le_refl k)
          · exact hlt i (by have : i.val ≠ k := fun h => hig (Fin.ext h); omega)
        · rw [hex]; congr 1; ext i
          simp only [mem_filter, mem_univ, true_and]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
          · rintro ⟨h1, h2⟩
            refine ⟨?_, h2⟩
            have : i.val ≠ k := fun heq => hpc ((Fin.ext heq : i = γ) ▸ h2)
            omega
  obtain ⟨N1, hP1, _, hN1_eq, hex1⟩ := hStage1 5 (le_refl 5)
  have hdeg_N1 : ∀ u < r, deg (extraEdges v₀ N1) (uAt u) = pcnt u := by
    intro u hu
    let S : Finset (Fin 5) := univ.filter fun γ =>
      isPairCol γ ∧ (actA (getAct pl γ.val) = u ∨ actB (getAct pl γ.val) = u)
    have hcard_eq : deg (extraEdges v₀ N1) (uAt u) = S.card := by
      change ((extraEdges v₀ N1).filter fun e => uAt u ∈ e).card = S.card
      symm
      refine card_bij (fun γ _ => pairEdge γ) ?_ ?_ ?_
      · intro γ hγ
        obtain ⟨_, hpc, hub⟩ := mem_filter.mp hγ
        refine mem_filter.mpr ⟨?_, ?_⟩
        · rw [hex1]; exact mem_image.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, γ.isLt, hpc⟩, rfl⟩
        · rcases hub with h | h <;> simp [pairEdge, h]
      · intro γ1 h1 γ2 h2 heq
        by_contra hne
        exact hpair_ne γ1 γ2 hne (mem_filter.mp h1).2.1 (mem_filter.mp h2).2.1 heq
      · intro e he
        obtain ⟨heE, hue⟩ := mem_filter.mp he
        rw [hex1] at heE
        obtain ⟨γ, hγ, rfl⟩ := mem_image.mp heE
        obtain ⟨_, _, hpc⟩ := mem_filter.mp hγ
        have hok := hact_ok γ
        have hab_lt : actA (getAct pl γ.val) < r ∧ actB (getAct pl γ.val) < r := by
          rcases hpc with hk | hk <;> rw [hk] at hok
          · exact ⟨hok.2.2.1, hok.2.2.2.2.2.1⟩
          · exact ⟨hok.2.2.1, hok.2.2.2.2.2.1⟩
        simp only [pairEdge, mem_insert, mem_singleton] at hue
        refine ⟨γ, mem_filter.mpr ⟨mem_univ _, hpc, ?_⟩, rfl⟩
        rcases hue with h | h
        · exact Or.inl (hu_inj _ hab_lt.1 _ hu h.symm)
        · exact Or.inr (hu_inj _ hab_lt.2 _ hu h.symm)
    rw [hcard_eq]
    have hpcnt_eq : pcnt u = ((univ : Finset (Fin 5)).filter fun γ =>
        (((actKind (getAct pl γ.val) == 2) || (actKind (getAct pl γ.val) == 4)) &&
        ((actA (getAct pl γ.val) == u) || (actB (getAct pl γ.val) == u))) = true).card :=
      filter_range5_len _
    rw [hpcnt_eq]; congr 1; ext γ
    simp only [S, isPairCol, mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  have hmate_N1 : ∀ u < r, pcnt u = 1 →
      pmate u < r ∧ extraNbrs v₀ N1 (uAt u) = {uAt (pmate u)} := by
    intro u hu hp1
    let f : ℕ → Bool := fun col =>
      let ap := getAct pl col
      ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u))
    have hlen1 : ((List.range 5).filter f).length = 1 := hp1
    cases hfind : (List.range 5).find? f with
    | none =>
      exfalso
      have hall := find?_range_none hfind
      have hemp : (List.range 5).filter f = [] := List.filter_eq_nil_iff.mpr fun x hx => by
        rw [hall x (List.mem_range.mp hx)]; decide
      rw [hemp] at hlen1; simp at hlen1
    | some col =>
      obtain ⟨hcol5, hfcol⟩ := find?_range_some hfind
      let γ : Fin 5 := ⟨col, hcol5⟩
      simp only [f, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at hfcol
      have hpc : isPairCol γ := hfcol.1
      have hok := hact_ok γ
      have hab_lt : actA (getAct pl col) < actB (getAct pl col) ∧ actA (getAct pl col) < r ∧ actB (getAct pl col) < r := by
        rcases hpc with hk | hk <;> rw [hk] at hok
        · exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2.2.2.1⟩
        · exact ⟨hok.2.1, hok.2.2.1, hok.2.2.2.2.2.1⟩
      have hpm_eq : pmate u = if actA (getAct pl col) == u then actB (getAct pl col) else actA (getAct pl col) := by
        dsimp only [pmate]; rw [hfind]
      have hpm_lt : pmate u < r := by rw [hpm_eq]; split_ifs <;> omega
      have hmem_nbr : uAt (pmate u) ∈ extraNbrs v₀ N1 (uAt u) := by
        refine mem_filter.mpr ⟨mem_univ _, ?_⟩
        rw [hex1]
        refine mem_image.mpr ⟨γ, mem_filter.mpr ⟨mem_univ _, γ.isLt, hpc⟩, ?_⟩
        rw [hpm_eq]
        rcases hfcol.2 with ha | hb
        · dsimp only [pairEdge, γ]; simp [ha]
        · have hne : (actA (getAct pl col) == u) = false := beq_false_of_ne (by omega)
          dsimp only [pairEdge, γ]; simp [hne, hb, pair_comm]
      have hcard1 : (extraNbrs v₀ N1 (uAt u)).card = 1 := by
        rw [extraNbrs_card_eq_deg (extraEdges_card2 hP1), hdeg_N1 u hu, hp1]
      obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
      have hy_eq : uAt (pmate u) = y := mem_singleton.mp (hy ▸ hmem_nbr)
      exact ⟨hpm_lt, by rw [hy, ← hy_eq]⟩
  let isSz2K1 (γ : Fin 5) (u : ℕ) : Prop :=
    profSz p γ.val = 2 ∧ actKind (getAct pl γ.val) = 1 ∧ actA (getAct pl γ.val) = u
  let sz2K1Cnt (u : ℕ) : ℕ := ((univ : Finset (Fin 5)).filter fun γ => isSz2K1 γ u).card
  have hhit_le2 : ∀ u < r, 1 ≤ hit u ∧ hit u ≤ 2 := fun u hu => hhitV.1.2 u hu
  have hhit_sum : ∀ u : ℕ, hit u = ∑ γ : Fin 5, hitCol γ.val u := fun u =>
    map_range5_sum (fun col => hitCol col u)
  have hStage2 : ∀ k : ℕ, k ≤ r →
      ∃ N : Fin 5 → Space,
        PartialSeed L v₀ c w N ∧
        extraEdges v₀ N1 ⊆ extraEdges v₀ N ∧
        (∀ γ : Fin 5, (∀ u < k, ¬ isSz2K1 γ u) → N γ = N1 γ) ∧
        (∀ u < k, pcnt u + sz2K1Cnt u ≤ deg (extraEdges v₀ N) (uAt u)) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨N1, hP1, Subset.refl _, fun _ _ => rfl, fun _ h => by omega⟩
    | succ k ih =>
      intro hkr
      obtain ⟨N, hP, hsub1, hN_eq, hdeg_prev⟩ := ih (by omega)
      have hkr_lt : k < r := by omega
      let C2 : Finset (Fin 5) := univ.filter fun γ => isSz2K1 γ k
      have hC2_le : pcnt k + C2.card ≤ hit k := by
        have hdisj : Disjoint (univ.filter fun γ : Fin 5 => isPairCol γ ∧ (actA (getAct pl γ.val) = k ∨ actB (getAct pl γ.val) = k)) C2 := by
          rw [disjoint_left]; intro γ h1 h2
          obtain ⟨_, hpc, _⟩ := mem_filter.mp h1
          obtain ⟨_, _, hk1, _⟩ := mem_filter.mp h2
          rcases hpc with h | h <;> omega
        let Pset := univ.filter fun γ : Fin 5 => isPairCol γ ∧ (actA (getAct pl γ.val) = k ∨ actB (getAct pl γ.val) = k)
        have hPcard : Pset.card = pcnt k := by
          have hpcnt_eq := filter_range5_len (fun col =>
            let ap := getAct pl col
            ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == k) || (actB ap == k)))
          dsimp only [pcnt]; rw [hpcnt_eq]; congr 1; ext γ
          simp only [Pset, isPairCol, mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        rw [← hPcard, ← card_union_of_disjoint hdisj, hhit_sum k]
        calc (Pset ∪ C2).card = ∑ _γ ∈ Pset ∪ C2, 1 := by simp
          _ ≤ ∑ γ ∈ Pset ∪ C2, hitCol γ.val k := sum_le_sum fun γ hγ => by
              rcases mem_union.mp hγ with h1 | h2
              · obtain ⟨_, hpc, hab⟩ := mem_filter.mp h1
                dsimp only [hitCol]
                rcases hpc with hk | hk <;> rw [hk]
                · show 1 ≤ (if actA (getAct pl γ.val) == k then 1 else 0) + (if actB (getAct pl γ.val) == k then 1 else 0)
                  rcases hab with ha | hb
                  · rw [ha]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                  · rw [hb]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                · show 1 ≤ (if actA (getAct pl γ.val) == k then 1 else 0) + (if actB (getAct pl γ.val) == k then 1 else 0) + (if actC (getAct pl γ.val) == k then 1 else 0)
                  rcases hab with ha | hb
                  · rw [ha]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                  · rw [hb]; simp only [beq_self_eq_true, ↓reduceIte]; omega
              · obtain ⟨_, _, hk1, ha⟩ := mem_filter.mp h2
                dsimp only [hitCol]; rw [hk1]; simp [ha]
          _ ≤ ∑ γ : Fin 5, hitCol γ.val k := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have hhit_k2 := (hhit_le2 k hkr_lt).2
      have hC2_le2 : C2.card ≤ 2 := by omega
      have hdeg_ge_pcnt : pcnt k ≤ deg (extraEdges v₀ N) (uAt k) := by
        rw [← hdeg_N1 k hkr_lt]; exact card_le_card (filter_subset_filter _ hsub1)
      by_cases hskip : pcnt k + C2.card ≤ deg (extraEdges v₀ N) (uAt k)
      · refine ⟨N, hP, hsub1, fun γ hnot => hN_eq γ (fun u hu => hnot u (by omega)), fun u hu => ?_⟩
        by_cases huk : u = k
        · subst huk; exact hskip
        · exact hdeg_prev u (by omega)
      ·
        have hC2_pos : 1 ≤ C2.card := by omega
        by_cases hC2_1 : C2.card = 1
        · obtain ⟨γ₁, hγ₁_eq⟩ := card_eq_one.mp hC2_1
          have hγ₁_mem : γ₁ ∈ C2 := hγ₁_eq ▸ mem_singleton_self γ₁
          have hγ₁ : isSz2K1 γ₁ k := (mem_filter.mp hγ₁_mem).2
          have hdeg_eq_p : deg (extraEdges v₀ N) (uAt k) = pcnt k := by omega
          have hNγ₁_star : N γ₁ = {({v₀, w γ₁} : Block)} := by
            rw [hN_eq γ₁ (fun u hu h => by have := h.2.2; omega)]
            rw [hN1_eq γ₁ γ₁.isLt, if_neg (fun h => by rcases h with h | h <;> have := hγ₁.2.1 <;> omega)]
          have husedW : usedW L c v₀ N γ₁ = SCol L c γ₁ ∪ {w γ₁} :=
            usedW_eq_of_star L c (hW_ne0 _ (hwW γ₁)) hNγ₁_star
          have hok₁ := hact_ok γ₁; rw [hγ₁.2.1, hγ₁.2.2] at hok₁
          have hu_free : uAt k ∉ usedW L c v₀ N γ₁ := by
            rw [husedW]; simp [hu_notS k hkr_lt γ₁ hok₁.2.2.2, hu_ne_w k hkr_lt γ₁ hok₁.2.2.1]
          have hnbr_eq : extraNbrs v₀ N (uAt k) = extraNbrs v₀ N1 (uAt k) := by
            symm
            refine eq_of_subset_of_card_le (fun y hy => mem_filter.mpr ⟨mem_univ _, hsub1 (mem_filter.mp hy).2⟩) ?_
            rw [extraNbrs_card_eq_deg (extraEdges_card2 hP), extraNbrs_card_eq_deg (extraEdges_card2 hP1),
              hdeg_eq_p, hdeg_N1 k hkr_lt]
          have hcard10 : ((tAt k).1 ∪ usedW L c v₀ N γ₁ ∪ ∅ ∪ extraNbrs v₀ N (uAt k)).card ≤ 10 := by
            rw [union_empty, husedW, hnbr_eq]
            have ht3 := triple_card_eq3 hmax (tAt k).2
            have hS6 : (SCol L c γ₁).card = 6 := by rw [hS_card γ₁, hγ₁.1]
            have hp_le1 : pcnt k ≤ 1 := by omega
            by_cases hp0 : pcnt k = 0
            · have hemp : extraNbrs v₀ N1 (uAt k) = ∅ := by
                rw [← card_eq_zero, extraNbrs_card_eq_deg (extraEdges_card2 hP1), hdeg_N1 k hkr_lt, hp0]
              rw [hemp, union_empty]
              have h1 := card_union_le (tAt k).1 (SCol L c γ₁ ∪ {w γ₁})
              have h2 := card_union_le (SCol L c γ₁) {w γ₁}
              rw [card_singleton] at h2; omega
            · have hp1 : pcnt k = 1 := by omega
              obtain ⟨hv_lt, hnbr_v⟩ := hmate_N1 k hkr_lt hp1
              rw [hnbr_v]
              have hs := List.all_eq_true.mp hsafeV γ₁.val (List.mem_range.mpr γ₁.isLt)
              simp only [hγ₁.1, bne_self_eq_false, Bool.false_eq_true, ite_false, hγ₁.2.1, hγ₁.2.2,
                show (pcnt k == 0) = false by simp [hp1],
                show (pcnt k == 1) = true by simp [hp1], ite_true] at hs
              simp only [Bool.or_eq_true, beq_iff_eq] at hs
              rcases hs with (hwv | hcolv) | hpartw
              ·
                have hw_eq : w γ₁ = uAt (pmate k) := (hw_wOfCol γ₁ (pmate k) hwv).2
                have hsub : (tAt k).1 ∪ (SCol L c γ₁ ∪ {w γ₁}) ∪ {uAt (pmate k)} ⊆ (tAt k).1 ∪ SCol L c γ₁ ∪ {w γ₁} := by
                  intro x hx; simp only [mem_union, mem_singleton] at hx ⊢
                  rcases hx with (h1 | h2 | h3) | rfl
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr h2)
                  · exact Or.inr h3
                  · exact Or.inr hw_eq.symm
                calc _ ≤ ((tAt k).1 ∪ SCol L c γ₁ ∪ {w γ₁}).card := card_le_card hsub
                  _ ≤ (tAt k).1.card + (SCol L c γ₁).card + 1 := by
                      have h1 := card_union_le ((tAt k).1 ∪ SCol L c γ₁) {w γ₁}
                      have h2 := card_union_le (tAt k).1 (SCol L c γ₁)
                      rw [card_singleton] at h1; omega
                  _ = 10 := by omega
              ·
                have hvS : uAt (pmate k) ∈ SCol L c γ₁ := hu_inS (pmate k) hv_lt γ₁ hcolv
                have hsub : (tAt k).1 ∪ (SCol L c γ₁ ∪ {w γ₁}) ∪ {uAt (pmate k)} ⊆ (tAt k).1 ∪ SCol L c γ₁ ∪ {w γ₁} := by
                  intro x hx; simp only [mem_union, mem_singleton] at hx ⊢
                  rcases hx with (h1 | h2 | h3) | rfl
                  · exact Or.inl (Or.inl h1)
                  · exact Or.inl (Or.inr h2)
                  · exact Or.inr h3
                  · exact Or.inl (Or.inr hvS)
                calc _ ≤ ((tAt k).1 ∪ SCol L c γ₁ ∪ {w γ₁}).card := card_le_card hsub
                  _ ≤ (tAt k).1.card + (SCol L c γ₁).card + 1 := by
                      have h1 := card_union_le ((tAt k).1 ∪ SCol L c γ₁) {w γ₁}
                      have h2 := card_union_le (tAt k).1 (SCol L c γ₁)
                      rw [card_singleton] at h1; omega
                  _ = 10 := by omega
              ·
                cases hwf : wOfCol γ₁.val with
                | none => rw [hwf] at hpartw; simp at hpartw
                | some ww =>
                  rw [hwf] at hpartw
                  have hpw : part ww = part k := beq_iff_eq.mp hpartw
                  obtain ⟨hww_lt, hww_eq⟩ := hw_wOfCol γ₁ ww hwf
                  have hw_in_t : w γ₁ ∈ (tAt k).1 := by
                    rw [hww_eq, ← (hpart_iff ww hww_lt k hkr_lt).mp hpw]; exact hu_in_t ww hww_lt
                  have hsub : (tAt k).1 ∪ (SCol L c γ₁ ∪ {w γ₁}) ∪ {uAt (pmate k)} ⊆
                      (tAt k).1 ∪ SCol L c γ₁ ∪ {uAt (pmate k)} := by
                    intro x hx; simp only [mem_union, mem_singleton] at hx ⊢
                    rcases hx with (h1 | h2 | rfl) | h4
                    · exact Or.inl (Or.inl h1)
                    · exact Or.inl (Or.inr h2)
                    · exact Or.inl (Or.inl hw_in_t)
                    · exact Or.inr h4
                  calc _ ≤ ((tAt k).1 ∪ SCol L c γ₁ ∪ {uAt (pmate k)}).card := card_le_card hsub
                    _ ≤ (tAt k).1.card + (SCol L c γ₁).card + 1 := by
                        have h1 := card_union_le ((tAt k).1 ∪ SCol L c γ₁) {uAt (pmate k)}
                        have h2 := card_union_le (tAt k).1 (SCol L c γ₁)
                        rw [card_singleton] at h1; omega
                    _ = 10 := by omega
          obtain ⟨z, _, N', _, _, _, hP', hoth, _, hdu', hmono⟩ :=
            add_singleton_step hsize hlin hcov hsupp hv₀ hP γ₁ (tAt k).2 (hu_in_t k hkr_lt)
              (hu_deg1 k hkr_lt) hu_free ∅ hcard10
          have hsub_N : extraEdges v₀ N ⊆ extraEdges v₀ N' := by
            intro e he
            obtain ⟨heA, hno0⟩ := mem_filter.mp he
            obtain ⟨i, _, hi⟩ := mem_biUnion.mp heA
            refine mem_filter.mpr ⟨mem_biUnion.mpr ⟨i, mem_univ _, ?_⟩, hno0⟩
            by_cases hi1 : i = γ₁
            · subst hi1; rw [hNγ₁_star, mem_singleton] at hi
              rw [hi] at hno0; exact absurd (by simp) hno0
            · rw [hoth i hi1]; exact hi
          refine ⟨N', hP', hsub1.trans hsub_N, ?_, ?_⟩
          · intro γ hnot
            have hne1 : γ ≠ γ₁ := fun h => hnot k (Nat.lt_succ_self k) (h ▸ hγ₁)
            rw [hoth γ hne1]; exact hN_eq γ (fun u hu => hnot u (by omega))
          · intro u hu
            by_cases huk : u = k
            · rw [huk]; change pcnt k + C2.card ≤ deg (extraEdges v₀ N') (uAt k); omega
            · exact (hdeg_prev u (by omega)).trans (hmono (uAt u))
        ·
          have hC2_2 : C2.card = 2 := by omega
          have hp0 : pcnt k = 0 := by omega
          obtain ⟨γ₁, γ₂, hne12, hC2_eq⟩ := card_eq_two.mp hC2_2
          have hγ₁_mem : γ₁ ∈ C2 := hC2_eq ▸ mem_insert_self γ₁ {γ₂}
          have hγ₂_mem : γ₂ ∈ C2 := hC2_eq ▸ mem_insert_of_mem (mem_singleton_self γ₂)
          have hγ₁ : isSz2K1 γ₁ k := (mem_filter.mp hγ₁_mem).2
          have hγ₂ : isSz2K1 γ₂ k := (mem_filter.mp hγ₂_mem).2
          have hNγ₁_star : N γ₁ = {({v₀, w γ₁} : Block)} := by
            rw [hN_eq γ₁ (fun u hu h => by have := h.2.2; omega)]
            rw [hN1_eq γ₁ γ₁.isLt, if_neg (fun h => by rcases h with h | h <;> have := hγ₁.2.1 <;> omega)]
          have hNγ₂_star : N γ₂ = {({v₀, w γ₂} : Block)} := by
            rw [hN_eq γ₂ (fun u hu h => by have := h.2.2; omega)]
            rw [hN1_eq γ₂ γ₂.isLt, if_neg (fun h => by rcases h with h | h <;> have := hγ₂.2.1 <;> omega)]
          have hok₁ := hact_ok γ₁; rw [hγ₁.2.1, hγ₁.2.2] at hok₁
          have hok₂ := hact_ok γ₂; rw [hγ₂.2.1, hγ₂.2.2] at hok₂
          have hu0 : uAt k ≠ v₀ := hW_ne0 _ (huW k hkr_lt)
          have hnoT_k : ∀ z : Point, z ∉ (tAt k).1 → ∀ t' ∈ TSet L, ¬ ({uAt k, z} : Block) ⊆ t' := by
            intro z hzt t' ht' hsub
            have hle1 : ((TSet L).filter fun b => uAt k ∈ b).card ≤ 1 := by
              change deg (TSet L) (uAt k) ≤ 1; have := hu_deg1 k hkr_lt; omega
            have ht_eq : t' = (tAt k).1 := card_le_one.mp hle1 _
              (mem_filter.mpr ⟨ht', hsub (by simp)⟩) _ (mem_filter.mpr ⟨(tAt k).2, hu_in_t k hkr_lt⟩)
            exact hzt (ht_eq ▸ hsub (by simp))
          obtain ⟨z₁, hz₁, z₂, hz₂, hz12⟩ := two_sz2_distinct_nbrs hlin hmax hsupp hc hne12
            (by rw [hprof γ₁, hγ₁.1]) (by rw [hprof γ₂, hγ₂.1]) (tAt k).1 (triple_card_eq3 hmax (tAt k).2)
            (w γ₁) (w γ₂)
          obtain ⟨hz1W, hz1B⟩ := mem_sdiff.mp hz₁
          obtain ⟨hz2W, hz2B⟩ := mem_sdiff.mp hz₂
          simp only [mem_union, mem_singleton, not_or] at hz1B hz2B
          have hz1_ne : uAt k ≠ z₁ := fun h => hz1B.1.1 (h ▸ hu_in_t k hkr_lt)
          have hz2_ne : uAt k ≠ z₂ := fun h => hz2B.1.1 (h ▸ hu_in_t k hkr_lt)
          have hz10 : z₁ ≠ v₀ := hW_ne0 _ hz1W
          have hz20 : z₂ ≠ v₀ := hW_ne0 _ hz2W
          have hfree_u1 : uAt k ∉ usedIn L c N γ₁ := not_mem_usedIn_of_not_mem_usedW hu0 (by
            rw [usedW_eq_of_star L c (hW_ne0 _ (hwW γ₁)) hNγ₁_star]
            simp [hu_notS k hkr_lt γ₁ hok₁.2.2.2, hu_ne_w k hkr_lt γ₁ hok₁.2.2.1])
          have hfree_z1 : z₁ ∉ usedIn L c N γ₁ := not_mem_usedIn_of_not_mem_usedW hz10 (by
            rw [usedW_eq_of_star L c (hW_ne0 _ (hwW γ₁)) hNγ₁_star]; simp [hz1B.1.2, hz1B.2])
          have hfree_u2 : uAt k ∉ usedIn L c N γ₂ := not_mem_usedIn_of_not_mem_usedW hu0 (by
            rw [usedW_eq_of_star L c (hW_ne0 _ (hwW γ₂)) hNγ₂_star]
            simp [hu_notS k hkr_lt γ₂ hok₂.2.2.2, hu_ne_w k hkr_lt γ₂ hok₂.2.2.1])
          have hfree_z2 : z₂ ∉ usedIn L c N γ₂ := not_mem_usedIn_of_not_mem_usedW hz20 (by
            rw [usedW_eq_of_star L c (hW_ne0 _ (hwW γ₂)) hNγ₂_star]; simp [hz2B.1.2, hz2B.2])
          by_cases hd0 : deg (extraEdges v₀ N) (uAt k) = 0
          ·
            have hnbr0 : extraNbrs v₀ N (uAt k) = ∅ := by
              rw [← card_eq_zero, extraNbrs_card_eq_deg (extraEdges_card2 hP), hd0]
            have hs1 := add_edge_to_seed hsize hlin hcov hP γ₁ hz1_ne hu0 hz10 (hnoT_k z₁ hz1B.1.1)
              hfree_u1 hfree_z1 (by rw [hnbr0]; exact notMem_empty _)
            obtain ⟨hP', hoth1, _, hex1', hnot1⟩ := hs1
            let N' := Function.update N γ₁ (insert ({uAt k, z₁} : Block) (N γ₁))
            obtain ⟨hdu1, hmono1⟩ := deg_extra_of_insert hz1_ne hex1' hnot1
            have hfree_u2' : uAt k ∉ usedIn L c N' γ₂ := by dsimp only [usedIn, N']; rw [hoth1 γ₂ hne12.symm]; exact hfree_u2
            have hfree_z2' : z₂ ∉ usedIn L c N' γ₂ := by dsimp only [usedIn, N']; rw [hoth1 γ₂ hne12.symm]; exact hfree_z2
            have hz2_new : z₂ ∉ extraNbrs v₀ N' (uAt k) := by
              intro hm
              have hm' : ({uAt k, z₂} : Block) ∈ extraEdges v₀ N' := (mem_filter.mp hm).2
              rw [hex1', mem_insert] at hm'
              rcases hm' with heq | hm0
              · exact hz12 (insert_inj' hz2_ne.symm heq).symm
              · have : z₂ ∈ extraNbrs v₀ N (uAt k) := mem_filter.mpr ⟨mem_univ _, hm0⟩
                rw [hnbr0] at this; exact notMem_empty _ this
            have hs2 := add_edge_to_seed hsize hlin hcov hP' γ₂ hz2_ne hu0 hz20 (hnoT_k z₂ hz2B.1.1)
              hfree_u2' hfree_z2' hz2_new
            obtain ⟨hP'', hoth2, _, hex2', hnot2⟩ := hs2
            let N'' := Function.update N' γ₂ (insert ({uAt k, z₂} : Block) (N' γ₂))
            obtain ⟨hdu2, hmono2⟩ := deg_extra_of_insert hz2_ne hex2' hnot2
            have hsub_all : extraEdges v₀ N ⊆ extraEdges v₀ N'' := fun e he => by
              rw [hex2', mem_insert]; right; rw [hex1', mem_insert]; right; exact he
            refine ⟨N'', hP'', hsub1.trans hsub_all, ?_, ?_⟩
            · intro γ hnot
              have hne1 : γ ≠ γ₁ := fun h => hnot k (Nat.lt_succ_self k) (h ▸ hγ₁)
              have hne2 : γ ≠ γ₂ := fun h => hnot k (Nat.lt_succ_self k) (h ▸ hγ₂)
              dsimp only [N'', N']; rw [hoth2 γ hne2, hoth1 γ hne1]; exact hN_eq γ (fun u hu => hnot u (by omega))
            · intro u hu
              by_cases huk : u = k
              · rw [huk]
                change pcnt k + C2.card ≤ deg (extraEdges v₀ N'') (uAt k)
                change deg (extraEdges v₀ N'') (uAt k) = deg (extraEdges v₀ N') (uAt k) + 1 at hdu2
                change deg (extraEdges v₀ N') (uAt k) = deg (extraEdges v₀ N) (uAt k) + 1 at hdu1
                omega
              · exact ((hdeg_prev u (by omega)).trans (hmono1 (uAt u))).trans (hmono2 (uAt u))
          ·
            have hd1 : deg (extraEdges v₀ N) (uAt k) = 1 := by omega
            have hcard1 : (extraNbrs v₀ N (uAt k)).card = 1 := by
              rw [extraNbrs_card_eq_deg (extraEdges_card2 hP), hd1]
            obtain ⟨y, hy⟩ := card_eq_one.mp hcard1
            by_cases hz1y : z₁ ≠ y
            · have hz1_new : z₁ ∉ extraNbrs v₀ N (uAt k) := by rw [hy, mem_singleton]; exact hz1y
              have hs1 := add_edge_to_seed hsize hlin hcov hP γ₁ hz1_ne hu0 hz10 (hnoT_k z₁ hz1B.1.1)
                hfree_u1 hfree_z1 hz1_new
              obtain ⟨hP', hoth1, _, hex1', hnot1⟩ := hs1
              obtain ⟨hdu1, hmono1⟩ := deg_extra_of_insert hz1_ne hex1' hnot1
              refine ⟨Function.update N γ₁ (insert ({uAt k, z₁} : Block) (N γ₁)), hP',
                hsub1.trans (fun e he => by rw [hex1']; exact mem_insert_of_mem he), ?_, ?_⟩
              · intro γ hnot
                have hne1 : γ ≠ γ₁ := fun h => hnot k (Nat.lt_succ_self k) (h ▸ hγ₁)
                rw [hoth1 γ hne1]; exact hN_eq γ (fun u hu => hnot u (by omega))
              · intro u hu
                by_cases huk : u = k
                · rw [huk]; change pcnt k + C2.card ≤ deg (extraEdges v₀ _) (uAt k); omega
                · exact (hdeg_prev u (by omega)).trans (hmono1 (uAt u))
            · have hz2y : z₂ ≠ y := fun h => hz12 (by push Not at hz1y; rw [hz1y, h])
              have hz2_new : z₂ ∉ extraNbrs v₀ N (uAt k) := by rw [hy, mem_singleton]; exact hz2y
              have hs2 := add_edge_to_seed hsize hlin hcov hP γ₂ hz2_ne hu0 hz20 (hnoT_k z₂ hz2B.1.1)
                hfree_u2 hfree_z2 hz2_new
              obtain ⟨hP', hoth2, _, hex2', hnot2⟩ := hs2
              obtain ⟨hdu2, hmono2⟩ := deg_extra_of_insert hz2_ne hex2' hnot2
              refine ⟨Function.update N γ₂ (insert ({uAt k, z₂} : Block) (N γ₂)), hP',
                hsub1.trans (fun e he => by rw [hex2']; exact mem_insert_of_mem he), ?_, ?_⟩
              · intro γ hnot
                have hne2 : γ ≠ γ₂ := fun h => hnot k (Nat.lt_succ_self k) (h ▸ hγ₂)
                rw [hoth2 γ hne2]; exact hN_eq γ (fun u hu => hnot u (by omega))
              · intro u hu
                by_cases huk : u = k
                · rw [huk]; change pcnt k + C2.card ≤ deg (extraEdges v₀ _) (uAt k); omega
                · exact (hdeg_prev u (by omega)).trans (hmono2 (uAt u))
  obtain ⟨N2, hP2, _, hN2_eq, hdeg_N2⟩ := hStage2 r (le_refl r)
  let hitSt3 (u : ℕ) : ℕ :=
    pcnt u + sz2K1Cnt u +
    ∑ γ ∈ (univ : Finset (Fin 5)).filter (fun γ => actKind (getAct pl γ.val) = 6), hitCol γ.val u
  have hStage3 :
      ∃ N3 : Fin 5 → Space,
        PartialSeed L v₀ c w N3 ∧
        (∀ γ : Fin 5, profSz p γ.val = 1 → N3 γ = N1 γ) ∧
        (∀ u < r, hitSt3 u ≤ deg (extraEdges v₀ N3) (uAt u)) := by
    let K6 := (univ : Finset (Fin 5)).filter fun γ => actKind (getAct pl γ.val) = 6
    have hK6_le1 : K6.card ≤ 1 := by
      have h1 := hhitV.1.1
      rw [filter_range5_len] at h1
      have hkeq : K6 = (univ : Finset (Fin 5)).filter fun γ => (actKind (getAct pl γ.val) == 6) = true := by
        ext γ; simp [K6]
      rw [hkeq]; exact h1
    by_cases hK6_0 : K6.card = 0
    · refine ⟨N2, hP2, fun γ hsz1 => hN2_eq γ (fun _ _ h => by omega), fun u hu => ?_⟩
      dsimp only [hitSt3]
      change pcnt u + sz2K1Cnt u + ∑ γ ∈ K6, hitCol γ.val u ≤ _
      rw [card_eq_zero.mp hK6_0, sum_empty, Nat.add_zero]
      exact hdeg_N2 u hu
    · obtain ⟨γ, hγ_eq⟩ := card_eq_one.mp (by omega : K6.card = 1)
      have hγ_mem : γ ∈ K6 := hγ_eq ▸ mem_singleton_self γ
      have hk6 : actKind (getAct pl γ.val) = 6 := (mem_filter.mp hγ_mem).2
      have hok := hact_ok γ; rw [hk6] at hok
      obtain ⟨hsz2, hab_ne, ha_lt, ha_c0, ha_cT, hb_lt, hb_c0, hb_cT, hpart_ab, ww, hww_find, hpart_ww⟩ := hok
      let a := actA (getAct pl γ.val)
      let b := actB (getAct pl γ.val)
      obtain ⟨hww_lt, hw_eq⟩ := hw_wOfCol γ ww hww_find
      have ht_ab : tAt a = tAt b := (hpart_iff a ha_lt b hb_lt).mp hpart_ab
      have ht_wa : tAt ww = tAt a := (hpart_iff ww hww_lt a ha_lt).mp hpart_ww
      have hw_in_ta : w γ ∈ (tAt a).1 := by rw [hw_eq, ← ht_wa]; exact hu_in_t ww hww_lt
      have hN2γ : N2 γ = {({v₀, w γ} : Block)} := by
        rw [hN2_eq γ (fun _ _ h => by have := h.2.1; omega)]
        rw [hN1_eq γ γ.isLt, if_neg (fun h => by rcases h with h | h <;> omega)]
      have hused0 : usedW L c v₀ N2 γ = SCol L c γ ∪ {w γ} := usedW_eq_of_star L c (hW_ne0 _ (hwW γ)) hN2γ
      have hS6 : (SCol L c γ).card = 6 := by rw [hS_card γ, hsz2]
      obtain ⟨Na, hPa, hoth_a, hused_a, hda_ok, hmono_a, hza_ex⟩ :
          ∃ Na : Fin 5 → Space,
            PartialSeed L v₀ c w Na ∧
            (∀ γ', γ' ≠ γ → Na γ' = N2 γ') ∧
            (∃ S_a : Block, S_a.card ≤ 1 ∧ usedW L c v₀ Na γ ⊆ SCol L c γ ∪ (tAt a).1 ∪ S_a ∧
              uAt b ∉ usedW L c v₀ Na γ) ∧
            pcnt a + sz2K1Cnt a + 1 ≤ deg (extraEdges v₀ Na) (uAt a) ∧
            (∀ v : Point, deg (extraEdges v₀ N2) v ≤ deg (extraEdges v₀ Na) v) ∧
            True := by
        have hda_prev := hdeg_N2 a ha_lt
        by_cases hskip_a : pcnt a + sz2K1Cnt a + 1 ≤ deg (extraEdges v₀ N2) (uAt a)
        · refine ⟨N2, hP2, fun _ _ => rfl, ⟨∅, by simp, ?_, ?_⟩, hskip_a, fun _ => le_refl _, trivial⟩
          · rw [hused0, union_empty]; intro x hx; simp only [mem_union, mem_singleton] at hx ⊢
            rcases hx with h | rfl
            · exact Or.inl h
            · exact Or.inr hw_in_ta
          · rw [hused0]; simp [hu_notS b hb_lt γ hb_cT, hu_ne_w b hb_lt γ hb_c0]
        · have hhit_a_ge : pcnt a + sz2K1Cnt a + 1 ≤ hit a := by
            have hdisj1 : Disjoint (univ.filter fun i : Fin 5 => isPairCol i ∧ (actA (getAct pl i.val) = a ∨ actB (getAct pl i.val) = a))
                (univ.filter fun i : Fin 5 => isSz2K1 i a) := by
              rw [disjoint_left]; intro i h1 h2
              rcases (mem_filter.mp h1).2.1 with h | h <;> have := (mem_filter.mp h2).2.2.1 <;> omega
            let Pa := univ.filter fun i : Fin 5 => isPairCol i ∧ (actA (getAct pl i.val) = a ∨ actB (getAct pl i.val) = a)
            let Sa := univ.filter fun i : Fin 5 => isSz2K1 i a
            have hγ_not : γ ∉ Pa ∪ Sa := by
              intro hm; rcases mem_union.mp hm with h1 | h2
              · rcases (mem_filter.mp h1).2.1 with h | h <;> omega
              · have := (mem_filter.mp h2).2.2.1; omega
            have hPcard : Pa.card = pcnt a := by
              have hpcnt_eq := filter_range5_len (fun col =>
                let ap := getAct pl col
                ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == a) || (actB ap == a)))
              dsimp only [pcnt]; rw [hpcnt_eq]; congr 1; ext i
              simp only [Pa, isPairCol, mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
            rw [← hPcard, show sz2K1Cnt a = Sa.card from rfl, ← card_union_of_disjoint hdisj1,
              ← card_insert_of_notMem hγ_not, hhit_sum a]
            calc (insert γ (Pa ∪ Sa)).card = ∑ _i ∈ insert γ (Pa ∪ Sa), 1 := by simp
              _ ≤ ∑ i ∈ insert γ (Pa ∪ Sa), hitCol i.val a := sum_le_sum fun i hi => by
                  rcases mem_insert.mp hi with rfl | hi'
                  · dsimp only [hitCol]; rw [hk6]; simp [a]
                  · rcases mem_union.mp hi' with h1 | h2
                    · dsimp only [hitCol]
                      rcases (mem_filter.mp h1).2.1 with hk | hk <;> rw [hk]
                      · show 1 ≤ (if actA (getAct pl i.val) == a then 1 else 0) + (if actB (getAct pl i.val) == a then 1 else 0)
                        rcases (mem_filter.mp h1).2.2 with h | h
                        · rw [h]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                        · rw [h]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                      · show 1 ≤ (if actA (getAct pl i.val) == a then 1 else 0) + (if actB (getAct pl i.val) == a then 1 else 0) + (if actC (getAct pl i.val) == a then 1 else 0)
                        rcases (mem_filter.mp h1).2.2 with h | h
                        · rw [h]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                        · rw [h]; simp only [beq_self_eq_true, ↓reduceIte]; omega
                    · dsimp only [hitCol]; rw [(mem_filter.mp h2).2.2.1]; simp [(mem_filter.mp h2).2.2.2]
              _ ≤ ∑ i : Fin 5, hitCol i.val a := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          have hda_le1 : deg (extraEdges v₀ N2) (uAt a) ≤ 1 := by have := (hhit_le2 a ha_lt).2; omega
          have hu_free_a : uAt a ∉ usedW L c v₀ N2 γ := by
            rw [hused0]; simp [hu_notS a ha_lt γ ha_cT, hu_ne_w a ha_lt γ ha_c0]
          have hcard10 : ((tAt a).1 ∪ usedW L c v₀ N2 γ ∪ ∅ ∪ extraNbrs v₀ N2 (uAt a)).card ≤ 10 := by
            rw [union_empty, hused0]
            have hsub : (tAt a).1 ∪ (SCol L c γ ∪ {w γ}) ∪ extraNbrs v₀ N2 (uAt a) ⊆
                (tAt a).1 ∪ SCol L c γ ∪ extraNbrs v₀ N2 (uAt a) := by
              intro x hx; simp only [mem_union, mem_singleton] at hx ⊢
              rcases hx with (h1 | h2 | rfl) | h4
              · exact Or.inl (Or.inl h1)
              · exact Or.inl (Or.inr h2)
              · exact Or.inl (Or.inl hw_in_ta)
              · exact Or.inr h4
            have ht3 := triple_card_eq3 hmax (tAt a).2
            have hnb1 : (extraNbrs v₀ N2 (uAt a)).card ≤ 1 := by
              rw [extraNbrs_card_eq_deg (extraEdges_card2 hP2)]; exact hda_le1
            calc _ ≤ ((tAt a).1 ∪ SCol L c γ ∪ extraNbrs v₀ N2 (uAt a)).card := card_le_card hsub
              _ ≤ (tAt a).1.card + (SCol L c γ).card + (extraNbrs v₀ N2 (uAt a)).card := by
                  have := card_union_le ((tAt a).1 ∪ SCol L c γ) (extraNbrs v₀ N2 (uAt a))
                  have := card_union_le (tAt a).1 (SCol L c γ); omega
              _ ≤ 10 := by omega
          obtain ⟨za, _, Na, hza_nt, _, _, hPa, hoth, hused_eq, hda', hmono⟩ :=
            add_singleton_step hsize hlin hcov hsupp hv₀ hP2 γ (tAt a).2 (hu_in_t a ha_lt)
              (hu_deg1 a ha_lt) hu_free_a ∅ hcard10
          refine ⟨Na, hPa, hoth, ⟨{za}, by simp, ?_, ?_⟩, by omega, hmono, trivial⟩
          · rw [hused_eq, hused0]; intro x hx; simp only [mem_union, mem_insert, mem_singleton] at hx ⊢
            rcases hx with (h1 | rfl) | (rfl | rfl)
            · exact Or.inl (Or.inl h1)
            · exact Or.inl (Or.inr hw_in_ta)
            · exact Or.inl (Or.inr (hu_in_t a ha_lt))
            · exact Or.inr rfl
          · rw [hused_eq, hused0]; simp only [mem_union, mem_insert, mem_singleton, not_or]
            refine ⟨⟨hu_notS b hb_lt γ hb_cT, hu_ne_w b hb_lt γ hb_c0⟩,
              fun h => hab_ne (hu_inj a ha_lt b hb_lt h.symm),
              fun h => hza_nt (h ▸ ht_ab ▸ hu_in_t b hb_lt)⟩
      have hsafe6 := List.all_eq_true.mp hsafeV γ.val (List.mem_range.mpr γ.isLt)
      simp only [hsz2, bne_self_eq_false, Bool.false_eq_true, ite_false, hk6, Bool.and_eq_true,
        beq_iff_eq] at hsafe6
      have hpb0 : pcnt b = 0 := hsafe6.1
      have hsz2K1_b0 : sz2K1Cnt b = 0 := by
        have hsz2s1 : sz2s b = 1 := hsafe6.2
        have hsz2s_eq : sz2s b = ((univ : Finset (Fin 5)).filter fun i =>
            profSz p i.val = 2 ∧ ((actKind (getAct pl i.val) = 1 ∧ actA (getAct pl i.val) = b) ∨
              (actKind (getAct pl i.val) = 6 ∧ (actA (getAct pl i.val) = b ∨ actB (getAct pl i.val) = b)))).card := by
          have h1 := filter_range5_len (fun col =>
            let ap := getAct pl col
            (profSz p col == 2) &&
            (((actKind ap == 1) && (actA ap == b)) ||
             ((actKind ap == 6) && ((actA ap == b) || (actB ap == b)))))
          change _ = _; rw [show sz2s b = _ from h1]; congr 1; ext i
          simp only [mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
        let S2 := (univ : Finset (Fin 5)).filter fun i =>
            profSz p i.val = 2 ∧ ((actKind (getAct pl i.val) = 1 ∧ actA (getAct pl i.val) = b) ∨
              (actKind (getAct pl i.val) = 6 ∧ (actA (getAct pl i.val) = b ∨ actB (getAct pl i.val) = b)))
        have hγ_in_S2 : γ ∈ S2 := mem_filter.mpr ⟨mem_univ _, hsz2, Or.inr ⟨hk6, Or.inr rfl⟩⟩
        have hsub : (univ.filter fun i : Fin 5 => isSz2K1 i b) ⊆ S2.erase γ := fun i hi => by
          obtain ⟨_, hs, hk1, ha⟩ := mem_filter.mp hi
          exact mem_erase.mpr ⟨fun h => by rw [h] at hk1; omega, mem_filter.mpr ⟨mem_univ _, hs, Or.inl ⟨hk1, ha⟩⟩⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hγ_in_S2, show S2.card = 1 by rw [← hsz2s_eq, hsz2s1]] at hle
        change ((univ.filter fun i : Fin 5 => isSz2K1 i b).card) = 0; omega
      obtain ⟨S_a, hSa_le1, hused_sub, hub_free⟩ := hused_a
      have hfin_check : ∀ N3 : Fin 5 → Space,
          PartialSeed L v₀ c w N3 →
          (∀ γ', γ' ≠ γ → N3 γ' = Na γ') →
          1 ≤ deg (extraEdges v₀ N3) (uAt b) →
          (∀ v : Point, deg (extraEdges v₀ Na) v ≤ deg (extraEdges v₀ N3) v) →
          ∃ N3' : Fin 5 → Space, PartialSeed L v₀ c w N3' ∧
            (∀ γ' : Fin 5, profSz p γ'.val = 1 → N3' γ' = N1 γ') ∧
            (∀ u < r, hitSt3 u ≤ deg (extraEdges v₀ N3') (uAt u)) := by
        intro N3 hP3 hoth3 hdb3 hmono3
        refine ⟨N3, hP3, ?_, ?_⟩
        · intro γ' hsz1
          have hne : γ' ≠ γ := fun h => by rw [h] at hsz1; omega
          rw [hoth3 γ' hne, hoth_a γ' hne]; exact hN2_eq γ' (fun _ _ h => by omega)
        · intro u hu
          dsimp only [hitSt3]
          change pcnt u + sz2K1Cnt u + ∑ i ∈ K6, hitCol i.val u ≤ _
          rw [hγ_eq, sum_singleton]
          dsimp only [hitCol]; rw [hk6]
          change pcnt u + sz2K1Cnt u + ((if a == u then 1 else 0) + (if b == u then 1 else 0)) ≤ _
          by_cases hua : a = u
          · subst hua
            have hne_ba : (b == a) = false := beq_false_of_ne hab_ne.symm
            simp only [beq_self_eq_true, ite_true, hne_ba, Bool.false_eq_true, ite_false, Nat.add_zero]
            exact hda_ok.trans (hmono3 (uAt a))
          · by_cases hub : b = u
            · subst hub
              have hne_ab : (a == b) = false := beq_false_of_ne hab_ne
              simp only [hne_ab, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true, Nat.zero_add]
              omega
            · have h1 : (a == u) = false := beq_false_of_ne hua
              have h2 : (b == u) = false := beq_false_of_ne hub
              simp only [h1, h2, Bool.false_eq_true, ite_false, Nat.add_zero]
              exact ((hdeg_N2 u hu).trans (hmono_a (uAt u))).trans (hmono3 (uAt u))
      by_cases hdb1 : 1 ≤ deg (extraEdges v₀ Na) (uAt b)
      · exact hfin_check Na hPa (fun _ _ => rfl) hdb1 (fun _ => le_refl _)
      · have hdb0 : deg (extraEdges v₀ Na) (uAt b) = 0 := by omega
        have hnb0 : extraNbrs v₀ Na (uAt b) = ∅ := by
          rw [← card_eq_zero, extraNbrs_card_eq_deg (extraEdges_card2 hPa), hdb0]
        have hcard10 : ((tAt b).1 ∪ usedW L c v₀ Na γ ∪ ∅ ∪ extraNbrs v₀ Na (uAt b)).card ≤ 10 := by
          rw [union_empty, hnb0, union_empty, ← ht_ab]
          have hsub : (tAt a).1 ∪ usedW L c v₀ Na γ ⊆ (tAt a).1 ∪ SCol L c γ ∪ S_a := by
            intro x hx; rcases mem_union.mp hx with h1 | h2
            · exact mem_union_left _ (mem_union_left _ h1)
            · have h2' := hused_sub h2; simp only [mem_union] at h2' ⊢; tauto
          have ht3 := triple_card_eq3 hmax (tAt a).2
          calc _ ≤ ((tAt a).1 ∪ SCol L c γ ∪ S_a).card := card_le_card hsub
            _ ≤ (tAt a).1.card + (SCol L c γ).card + S_a.card := by
                have := card_union_le ((tAt a).1 ∪ SCol L c γ) S_a
                have := card_union_le (tAt a).1 (SCol L c γ); omega
            _ ≤ 10 := by omega
        obtain ⟨_, _, Nb, _, _, _, hPb, hothb, _, hdb', hmonob⟩ :=
          add_singleton_step hsize hlin hcov hsupp hv₀ hPa γ (tAt b).2 (hu_in_t b hb_lt)
            (hu_deg1 b hb_lt) hub_free ∅ hcard10
        exact hfin_check Nb hPb hothb (by omega) hmonob
  obtain ⟨N3, hP3, hN3_sz1, hdeg_N3⟩ := hStage3
  let sz1ExtraHit (γ : Fin 5) (u : ℕ) : ℕ :=
    if profSz p γ.val = 1 then
      let ap := getAct pl γ.val
      match actKind ap with
      | 1 => if actA ap = u then 1 else 0
      | 3 => (if actA ap = u then 1 else 0) + (if actB ap = u then 1 else 0)
      | 4 => if actC ap = u then 1 else 0
      | 5 => (if actA ap = u then 1 else 0) + (if actB ap = u then 1 else 0) + (if actC ap = u then 1 else 0)
      | _ => 0
    else 0
  have hhit_all_eq : ∀ u < r, hitSt3 u + ∑ i : Fin 5, sz1ExtraHit i u = hit u := by
    intro u _
    rw [hhit_sum u]
    have hpcnt_sum : pcnt u = ∑ i : Fin 5,
        if isPairCol i then (if actA (getAct pl i.val) = u then 1 else 0) +
          (if actB (getAct pl i.val) = u then 1 else 0) else 0 := by
      have hpcnt_eq : pcnt u = ((univ : Finset (Fin 5)).filter fun i =>
          isPairCol i ∧ (actA (getAct pl i.val) = u ∨ actB (getAct pl i.val) = u)).card := by
        have h1 := filter_range5_len (fun col =>
          let ap := getAct pl col
          ((actKind ap == 2) || (actKind ap == 4)) && ((actA ap == u) || (actB ap == u)))
        change _ = _; rw [show pcnt u = _ from h1]; congr 1; ext i
        simp only [isPairCol, mem_filter, mem_univ, true_and, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
      rw [hpcnt_eq, card_eq_sum_ones, sum_filter]
      refine sum_congr rfl fun i _ => ?_
      by_cases hpc : isPairCol i
      · have hok := hact_ok i
        have hab : actA (getAct pl i.val) < actB (getAct pl i.val) := by
          rcases hpc with hk | hk <;> rw [hk] at hok <;> exact hok.2.1
        simp only [hpc, true_and, ite_true]
        by_cases ha : actA (getAct pl i.val) = u <;> by_cases hb : actB (getAct pl i.val) = u
        · omega
        · simp [ha, hb]
        · simp [ha, hb]
        · simp [ha, hb]
      · simp [hpc]
    have hsz2_sum : sz2K1Cnt u = ∑ i : Fin 5, if isSz2K1 i u then 1 else 0 := by
      dsimp only [sz2K1Cnt]; rw [card_eq_sum_ones, sum_filter]
    dsimp only [hitSt3]
    rw [hpcnt_sum, hsz2_sum, sum_filter, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    have hok := hact_ok i
    dsimp only [hitCol, sz1ExtraHit, isPairCol, isSz2K1]
    cases hk : actKind (getAct pl i.val) with
    | zero => simp
    | succ k' =>
      rw [hk] at hok
      rcases k' with _ | _ | _ | _ | _ | _ | _
      · have hsz_pos : 1 ≤ profSz p i.val := profSz_pos hp i.isLt
        have hsz12 : profSz p i.val = 1 ∨ profSz p i.val = 2 := by have := hok.1; omega
        rcases hsz12 with hs | hs <;> simp [hs]
      · simp
      · rw [hok.1]; simp
      · rw [hok.1]; simp
      · rw [hok.1]; simp
      · rw [hok.1]; simp
      · exact False.elim hok
  have hStage4 : ∀ k : ℕ, k ≤ 5 →
      ∃ N : Fin 5 → Space,
        PartialSeed L v₀ c w N ∧
        (∀ γ : Fin 5, k ≤ γ.val → profSz p γ.val = 1 → N γ = N1 γ) ∧
        (∀ u < r, hitSt3 u + ∑ γ ∈ (univ : Finset (Fin 5)).filter (fun γ => γ.val < k), sz1ExtraHit γ u ≤
          deg (extraEdges v₀ N) (uAt u)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨N3, hP3, fun γ _ h1 => hN3_sz1 γ h1, fun u hu => ?_⟩
      have hemp : ((univ : Finset (Fin 5)).filter fun γ => γ.val < 0) = ∅ := by
        rw [eq_empty_iff_forall_notMem]; intro γ h; have := (mem_filter.mp h).2; omega
      rw [hemp, sum_empty, Nat.add_zero]; exact hdeg_N3 u hu
    | succ k ih =>
      intro hk5
      obtain ⟨N, hP, hN_ge, hdeg_k⟩ := ih (by omega)
      let γ : Fin 5 := ⟨k, by omega⟩
      have hfilt_split : ((univ : Finset (Fin 5)).filter fun i => i.val < k + 1) =
          insert γ ((univ : Finset (Fin 5)).filter fun i => i.val < k) := by
        ext i; simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro h; by_cases heq : i = γ; exact Or.inl heq
          right; have : i.val ≠ k := fun h' => heq (Fin.ext h'); omega
        · rintro (rfl | h); exact Nat.lt_succ_self k; omega
      have hγ_not_prev : γ ∉ (univ : Finset (Fin 5)).filter fun i => i.val < k := by
        intro h; have := (mem_filter.mp h).2; change k < k at this; omega
      have hstep_one : ∀ (M : Fin 5 → Space) (hM : PartialSeed L v₀ c w M)
          (x : ℕ) (hx_lt : x < r) (hx_free : uAt x ∉ usedW L c v₀ M γ) (F : Block)
          (hcard : deg (extraEdges v₀ M) (uAt x) ≤ 1 →
            ((tAt x).1 ∪ usedW L c v₀ M γ ∪ F ∪ extraNbrs v₀ M (uAt x)).card ≤ 10),
          ∃ M' : Fin 5 → Space, ∃ S : Block,
            PartialSeed L v₀ c w M' ∧
            (∀ γ', γ' ≠ γ → M' γ' = M γ') ∧
            S.card ≤ 1 ∧
            usedW L c v₀ M' γ ⊆ usedW L c v₀ M γ ∪ insert (uAt x) S ∧
            Disjoint S ((tAt x).1 ∪ F) ∧
            (hit x ≤ deg (extraEdges v₀ M') (uAt x) ∨ deg (extraEdges v₀ M) (uAt x) + 1 ≤ deg (extraEdges v₀ M') (uAt x)) ∧
            (∀ v : Point, deg (extraEdges v₀ M) v ≤ deg (extraEdges v₀ M') v) := by
        intro M hM x hx_lt hx_free F hcard
        by_cases hge : hit x ≤ deg (extraEdges v₀ M) (uAt x)
        · exact ⟨M, ∅, hM, fun _ _ => rfl, by simp, subset_union_left, disjoint_empty_left _, Or.inl hge, fun _ => le_refl _⟩
        · have hdeg1 : deg (extraEdges v₀ M) (uAt x) ≤ 1 := by have := (hhit_le2 x hx_lt).2; omega
          obtain ⟨z, _, M', hzt, hzF, _, hM', hoth, hused', hdx', hmono⟩ :=
            add_singleton_step hsize hlin hcov hsupp hv₀ hM γ (tAt x).2 (hu_in_t x hx_lt)
              (hu_deg1 x hx_lt) hx_free F (hcard hdeg1)
          refine ⟨M', {z}, hM', hoth, by simp, ?_, ?_, Or.inr (by omega), hmono⟩
          · rw [hused']
          · rw [disjoint_singleton_left]; simp [hzt, hzF]
      have htot_le_hit : ∀ u < r, hitSt3 u + ∑ i ∈ (univ : Finset (Fin 5)).filter (fun i => i.val < k + 1), sz1ExtraHit i u ≤ hit u := by
        intro u hu
        have hall := hhit_all_eq u hu
        have hle := sum_le_univ_sum_of_nonneg (s := (univ : Finset (Fin 5)).filter fun i => i.val < k + 1)
          (f := fun i => sz1ExtraHit i u) (fun _ => Nat.zero_le _)
        omega
      by_cases hsz1 : profSz p γ.val = 1
      · have hS3 : (SCol L c γ).card = 3 := by rw [hS_card γ, hsz1]
        have hNγ_eq : N γ = N1 γ := hN_ge γ (le_refl k) hsz1
        have hok := hact_ok γ
        have hwrap : ∀ (N' : Fin 5 → Space),
            PartialSeed L v₀ c w N' →
            (∀ γ', γ' ≠ γ → N' γ' = N γ') →
            (∀ u < r, hitSt3 u + ∑ i ∈ (univ : Finset (Fin 5)).filter (fun i => i.val < k + 1), sz1ExtraHit i u ≤
              deg (extraEdges v₀ N') (uAt u)) →
            ∃ N'' : Fin 5 → Space, PartialSeed L v₀ c w N'' ∧
              (∀ i : Fin 5, k + 1 ≤ i.val → profSz p i.val = 1 → N'' i = N1 i) ∧
              (∀ u < r, hitSt3 u + ∑ i ∈ (univ : Finset (Fin 5)).filter (fun i => i.val < k + 1), sz1ExtraHit i u ≤
                deg (extraEdges v₀ N'') (uAt u)) := fun N' hP' hoth hdg =>
          ⟨N', hP', fun i hi h1 => by
            rw [hoth i (fun h => by rw [h] at hi; change k + 1 ≤ k at hi; omega)]
            exact hN_ge i (by omega) h1, hdg⟩
        cases hk : actKind (getAct pl γ.val) with
        | zero =>
          refine hwrap N hP (fun _ _ => rfl) fun u hu => ?_
          rw [hfilt_split, sum_insert hγ_not_prev]; dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]
          simpa using hdeg_k u hu
        | succ k' =>
          rw [hk] at hok
          rcases k' with _ | _ | _ | _ | _ | _ | _
          ·
            let a := actA (getAct pl γ.val)
            obtain ⟨_, ha_lt, ha_c0, ha_cT⟩ := hok
            have hNγ_s : N γ = {({v₀, w γ} : Block)} := by
              rw [hNγ_eq, hN1_eq γ γ.isLt, if_neg (fun h => by rcases h with h | h <;> omega)]
            have hused0 : usedW L c v₀ N γ = SCol L c γ ∪ {w γ} := usedW_eq_of_star L c (hW_ne0 _ (hwW γ)) hNγ_s
            have ha_free : uAt a ∉ usedW L c v₀ N γ := by rw [hused0]; simp [hu_notS a ha_lt γ ha_cT, hu_ne_w a ha_lt γ ha_c0]
            obtain ⟨N', _, hP', hoth, _, _, _, hda', hmono⟩ := hstep_one N hP a ha_lt ha_free ∅ (fun hd1 => by
              rw [union_empty, hused0]
              have ht3 := triple_card_eq3 hmax (tAt a).2
              have hnb1 : (extraNbrs v₀ N (uAt a)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hP)]; exact hd1
              have h1 := card_union_le ((tAt a).1 ∪ (SCol L c γ ∪ {w γ})) (extraNbrs v₀ N (uAt a))
              have h2 := card_union_le (tAt a).1 (SCol L c γ ∪ {w γ})
              have h3 := card_union_le (SCol L c γ) {w γ}
              rw [card_singleton] at h3; omega)
            refine hwrap N' hP' hoth fun u hu => ?_
            have hle_hit := htot_le_hit u hu
            rw [hfilt_split, sum_insert hγ_not_prev] at hle_hit ⊢
            have hsz_γ : sz1ExtraHit γ u = if a = u then 1 else 0 := by
              dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]; rfl
            rw [hsz_γ] at hle_hit ⊢
            by_cases hua : a = u
            · subst hua; simp only [ite_true] at hle_hit ⊢; have := hdeg_k a ha_lt; rcases hda' with h | h <;> omega
            · simp only [if_neg hua, Nat.zero_add]; exact (hdeg_k u hu).trans (hmono (uAt u))
          ·
            refine hwrap N hP (fun _ _ => rfl) fun u hu => ?_
            rw [hfilt_split, sum_insert hγ_not_prev]; dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]
            simpa using hdeg_k u hu
          ·
            let a := actA (getAct pl γ.val); let b := actB (getAct pl γ.val)
            obtain ⟨_, hab, ha_lt, ha_c0, ha_cT, hb_lt, hb_c0, hb_cT⟩ := hok
            have hNγ_s : N γ = {({v₀, w γ} : Block)} := by
              rw [hNγ_eq, hN1_eq γ γ.isLt, if_neg (fun h => by rcases h with h | h <;> omega)]
            have hused0 : usedW L c v₀ N γ = SCol L c γ ∪ {w γ} := usedW_eq_of_star L c (hW_ne0 _ (hwW γ)) hNγ_s
            have ha_free : uAt a ∉ usedW L c v₀ N γ := by rw [hused0]; simp [hu_notS a ha_lt γ ha_cT, hu_ne_w a ha_lt γ ha_c0]
            obtain ⟨Na, Sa, hPa, hotha, hSa1, huseda, hdisja, hda', hmonoa⟩ :=
              hstep_one N hP a ha_lt ha_free {uAt b} (fun hd1 => by
                rw [hused0]
                have ht3 := triple_card_eq3 hmax (tAt a).2
                have hnb1 : (extraNbrs v₀ N (uAt a)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hP)]; exact hd1
                have h1 := card_union_le ((tAt a).1 ∪ (SCol L c γ ∪ {w γ}) ∪ {uAt b}) (extraNbrs v₀ N (uAt a))
                have h2 := card_union_le ((tAt a).1 ∪ (SCol L c γ ∪ {w γ})) {uAt b}
                have h3 := card_union_le (tAt a).1 (SCol L c γ ∪ {w γ})
                have h4 := card_union_le (SCol L c γ) {w γ}
                rw [card_singleton] at h2 h4; omega)
            have hb_free : uAt b ∉ usedW L c v₀ Na γ := fun hm => by
              have hm' := huseda hm; rw [hused0] at hm'
              simp only [mem_union, mem_insert, mem_singleton] at hm'
              rcases hm' with (hS | hw) | (hab' | hSa)
              · exact hu_notS b hb_lt γ hb_cT hS
              · exact hu_ne_w b hb_lt γ hb_c0 hw
              · have := hu_inj b hb_lt a ha_lt hab'; omega
              · exact disjoint_left.mp hdisja hSa (by simp)
            obtain ⟨Nb, _, hPb, hothb, _, _, _, hdb', hmonob⟩ :=
              hstep_one Na hPa b hb_lt hb_free ∅ (fun hd1 => by
                rw [union_empty]
                have ht3 := triple_card_eq3 hmax (tAt b).2
                have hnb1 : (extraNbrs v₀ Na (uAt b)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hPa)]; exact hd1
                have hused_le : (usedW L c v₀ Na γ).card ≤ 6 := by
                  calc (usedW L c v₀ Na γ).card ≤ (usedW L c v₀ N γ ∪ insert (uAt a) Sa).card := card_le_card huseda
                    _ ≤ (SCol L c γ ∪ {w γ}).card + (insert (uAt a) Sa).card := by rw [hused0]; exact card_union_le _ _
                    _ ≤ (3 + 1) + (1 + 1) := by
                        have h1 := card_union_le (SCol L c γ) {w γ}
                        have h2 := card_insert_le (uAt a) Sa
                        rw [card_singleton] at h1; omega
                have := card_union_le ((tAt b).1 ∪ usedW L c v₀ Na γ) (extraNbrs v₀ Na (uAt b))
                have := card_union_le (tAt b).1 (usedW L c v₀ Na γ); omega)
            refine hwrap Nb hPb (fun i hi => (hothb i hi).trans (hotha i hi)) fun u hu => ?_
            have hle_hit := htot_le_hit u hu
            rw [hfilt_split, sum_insert hγ_not_prev] at hle_hit ⊢
            have hsz_γ : sz1ExtraHit γ u = (if a = u then 1 else 0) + (if b = u then 1 else 0) := by
              dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]; rfl
            rw [hsz_γ] at hle_hit ⊢
            by_cases hua : a = u
            · subst hua; have hba : b ≠ a := by omega
              simp only [ite_true, if_neg hba, Nat.add_zero] at hle_hit ⊢
              have := hdeg_k a ha_lt; have := hmonob (uAt a); rcases hda' with h | h <;> omega
            · by_cases hub : b = u
              · subst hub; simp only [if_neg hua, ite_true, Nat.zero_add] at hle_hit ⊢
                have := (hdeg_k b hb_lt).trans (hmonoa (uAt b)); rcases hdb' with h | h <;> omega
              · simp only [if_neg hua, if_neg hub, Nat.add_zero, Nat.zero_add]
                exact ((hdeg_k u hu).trans (hmonoa (uAt u))).trans (hmonob (uAt u))
          ·
            let a := actA (getAct pl γ.val); let b := actB (getAct pl γ.val); let cc := actC (getAct pl γ.val)
            obtain ⟨_, hab, ha_lt, _, _, hb_lt, _, _, _, hc_lt, hc_c0, hc_cT, hca, hcb⟩ := hok
            have hNγ_p : N γ = insert (pairEdge γ) {({v₀, w γ} : Block)} := by
              rw [hNγ_eq, hN1_eq γ γ.isLt, if_pos (Or.inr hk)]
            have hused0 : usedW L c v₀ N γ = SCol L c γ ∪ {w γ} ∪ {uAt a, uAt b} := by
              have hha0 : uAt a ≠ v₀ := hW_ne0 _ (huW a ha_lt)
              have hhb0 : uAt b ≠ v₀ := hW_ne0 _ (huW b hb_lt)
              have hhw0 : w γ ≠ v₀ := hW_ne0 _ (hwW γ)
              ext x; simp only [usedW, hNγ_p, pairEdge, mem_union, mem_erase, mem_biUnion,
                mem_insert, mem_singleton, id_eq]
              constructor
              · rintro (h | ⟨hx0, B, rfl | rfl, hxB⟩)
                · exact Or.inl (Or.inl h)
                · simp only [mem_insert, mem_singleton] at hxB
                  rcases hxB with rfl | rfl
                  · exact Or.inr (Or.inl rfl)
                  · exact Or.inr (Or.inr rfl)
                · simp only [mem_insert, mem_singleton] at hxB
                  rcases hxB with rfl | rfl
                  · exact absurd rfl hx0
                  · exact Or.inl (Or.inr rfl)
              · rintro ((h | rfl) | (rfl | rfl))
                · exact Or.inl h
                · exact Or.inr ⟨hhw0, {v₀, w γ}, Or.inr rfl, by simp⟩
                · exact Or.inr ⟨hha0, {uAt a, uAt b}, Or.inl rfl, by simp⟩
                · exact Or.inr ⟨hhb0, {uAt a, uAt b}, Or.inl rfl, by simp⟩
            have hc_free : uAt cc ∉ usedW L c v₀ N γ := by
              rw [hused0]; simp only [mem_union, mem_insert, mem_singleton, not_or]
              exact ⟨⟨hu_notS cc hc_lt γ hc_cT, hu_ne_w cc hc_lt γ hc_c0⟩,
                fun h => hca (hu_inj cc hc_lt a ha_lt h), fun h => hcb (hu_inj cc hc_lt b hb_lt h)⟩
            obtain ⟨N', _, hP', hoth, _, _, _, hdc', hmono⟩ := hstep_one N hP cc hc_lt hc_free ∅ (fun hd1 => by
              rw [union_empty, hused0]
              have ht3 := triple_card_eq3 hmax (tAt cc).2
              have hnb1 : (extraNbrs v₀ N (uAt cc)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hP)]; exact hd1
              have h1 := card_union_le ((tAt cc).1 ∪ (SCol L c γ ∪ {w γ} ∪ {uAt a, uAt b})) (extraNbrs v₀ N (uAt cc))
              have h2 := card_union_le (tAt cc).1 (SCol L c γ ∪ {w γ} ∪ {uAt a, uAt b})
              have h3 := card_union_le (SCol L c γ ∪ {w γ}) {uAt a, uAt b}
              have h4 := card_union_le (SCol L c γ) {w γ}
              have h5 := card_insert_le (uAt a) {uAt b}
              rw [card_singleton] at h4 h5; omega)
            refine hwrap N' hP' hoth fun u hu => ?_
            have hle_hit := htot_le_hit u hu
            rw [hfilt_split, sum_insert hγ_not_prev] at hle_hit ⊢
            have hsz_γ : sz1ExtraHit γ u = if cc = u then 1 else 0 := by
              dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]; rfl
            rw [hsz_γ] at hle_hit ⊢
            by_cases huc : cc = u
            · subst huc; simp only [ite_true] at hle_hit ⊢; have := hdeg_k cc hc_lt; rcases hdc' with h | h <;> omega
            · simp only [if_neg huc, Nat.zero_add]; exact (hdeg_k u hu).trans (hmono (uAt u))
          ·
            let a := actA (getAct pl γ.val); let b := actB (getAct pl γ.val); let cc := actC (getAct pl γ.val)
            obtain ⟨_, hab, hbc, ha_lt, ha_c0, ha_cT, hb_lt, hb_c0, hb_cT, hc_lt, hc_c0, hc_cT, hpab, hpbc⟩ := hok
            have htab : tAt a = tAt b := (hpart_iff a ha_lt b hb_lt).mp hpab
            have htbc : tAt b = tAt cc := (hpart_iff b hb_lt cc hc_lt).mp hpbc
            have hNγ_s : N γ = {({v₀, w γ} : Block)} := by
              rw [hNγ_eq, hN1_eq γ γ.isLt, if_neg (fun h => by rcases h with h | h <;> omega)]
            have hused0 : usedW L c v₀ N γ = SCol L c γ ∪ {w γ} := usedW_eq_of_star L c (hW_ne0 _ (hwW γ)) hNγ_s
            have ha_free : uAt a ∉ usedW L c v₀ N γ := by rw [hused0]; simp [hu_notS a ha_lt γ ha_cT, hu_ne_w a ha_lt γ ha_c0]
            obtain ⟨Na, Sa, hPa, hotha, hSa1, huseda, hdisja, hda', hmonoa⟩ :=
              hstep_one N hP a ha_lt ha_free ∅ (fun hd1 => by
                rw [union_empty, hused0]
                have ht3 := triple_card_eq3 hmax (tAt a).2
                have hnb1 : (extraNbrs v₀ N (uAt a)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hP)]; exact hd1
                have h1 := card_union_le ((tAt a).1 ∪ (SCol L c γ ∪ {w γ})) (extraNbrs v₀ N (uAt a))
                have h2 := card_union_le (tAt a).1 (SCol L c γ ∪ {w γ})
                have h3 := card_union_le (SCol L c γ) {w γ}
                rw [card_singleton] at h3; omega)
            have hb_free : uAt b ∉ usedW L c v₀ Na γ := fun hm => by
              have hm' := huseda hm; rw [hused0] at hm'
              simp only [mem_union, mem_insert, mem_singleton] at hm'
              rcases hm' with (hS | hw) | (hab' | hSa)
              · exact hu_notS b hb_lt γ hb_cT hS
              · exact hu_ne_w b hb_lt γ hb_c0 hw
              · have := hu_inj b hb_lt a ha_lt hab'; omega
              · exact disjoint_left.mp hdisja hSa (mem_union_left _ (htab ▸ hu_in_t b hb_lt))
            obtain ⟨Nb, Sb, hPb, hothb, hSb1, husedb, hdisjb, hdb', hmonob⟩ :=
              hstep_one Na hPa b hb_lt hb_free ∅ (fun hd1 => by
                rw [union_empty]
                have ht3 := triple_card_eq3 hmax (tAt b).2
                have hnb1 : (extraNbrs v₀ Na (uAt b)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hPa)]; exact hd1
                have hsub : (tAt b).1 ∪ usedW L c v₀ Na γ ⊆ (tAt b).1 ∪ SCol L c γ ∪ {w γ} ∪ Sa := by
                  intro x hx; rcases mem_union.mp hx with ht | hu
                  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ ht))
                  · have hu' := huseda hu; rw [hused0] at hu'
                    simp only [mem_union, mem_insert, mem_singleton] at hu' ⊢
                    rcases hu' with (hS | rfl) | (rfl | hSa)
                    · exact Or.inl (Or.inl (Or.inr hS))
                    · exact Or.inl (Or.inr rfl)
                    · exact Or.inl (Or.inl (Or.inl (htab ▸ hu_in_t a ha_lt)))
                    · exact Or.inr hSa
                have h1 := card_union_le ((tAt b).1 ∪ usedW L c v₀ Na γ) (extraNbrs v₀ Na (uAt b))
                have h2 := card_le_card hsub
                have h3 := card_union_le ((tAt b).1 ∪ SCol L c γ ∪ {w γ}) Sa
                have h4 := card_union_le ((tAt b).1 ∪ SCol L c γ) {w γ}
                have h5 := card_union_le (tAt b).1 (SCol L c γ)
                rw [card_singleton] at h4; omega)
            have hc_free : uAt cc ∉ usedW L c v₀ Nb γ := fun hm => by
              have hm' := husedb hm
              rcases mem_union.mp hm' with hNa | hSb
              · have hm'' := huseda hNa; rw [hused0] at hm''
                simp only [mem_union, mem_insert, mem_singleton] at hm''
                rcases hm'' with (hS | hw) | (hac' | hSa)
                · exact hu_notS cc hc_lt γ hc_cT hS
                · exact hu_ne_w cc hc_lt γ hc_c0 hw
                · have := hu_inj cc hc_lt a ha_lt hac'; omega
                · exact disjoint_left.mp hdisja hSa (mem_union_left _ (htab ▸ htbc ▸ hu_in_t cc hc_lt))
              · rcases mem_insert.mp hSb with hbc' | hSb'
                · have := hu_inj cc hc_lt b hb_lt hbc'; omega
                · exact disjoint_left.mp hdisjb hSb' (mem_union_left _ (htbc ▸ hu_in_t cc hc_lt))
            obtain ⟨Nc, _, hPc, hothc, _, _, _, hdc', hmonoc⟩ :=
              hstep_one Nb hPb cc hc_lt hc_free ∅ (fun hd1 => by
                rw [union_empty]
                have ht3 := triple_card_eq3 hmax (tAt cc).2
                have hnb1 : (extraNbrs v₀ Nb (uAt cc)).card ≤ 1 := by rw [extraNbrs_card_eq_deg (extraEdges_card2 hPb)]; exact hd1
                have hsub : (tAt cc).1 ∪ usedW L c v₀ Nb γ ⊆ (tAt cc).1 ∪ SCol L c γ ∪ {w γ} ∪ Sa ∪ Sb := by
                  intro x hx; rcases mem_union.mp hx with ht | hu
                  · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ ht)))
                  · rcases mem_union.mp (husedb hu) with hNa | hSb
                    · have hu' := huseda hNa; rw [hused0] at hu'
                      simp only [mem_union, mem_insert, mem_singleton] at hu' ⊢
                      rcases hu' with (hS | rfl) | (rfl | hSa)
                      · exact Or.inl (Or.inl (Or.inl (Or.inr hS)))
                      · exact Or.inl (Or.inl (Or.inr rfl))
                      · exact Or.inl (Or.inl (Or.inl (Or.inl (htbc ▸ htab ▸ hu_in_t a ha_lt))))
                      · exact Or.inl (Or.inr hSa)
                    · rcases mem_insert.mp hSb with rfl | hSb'
                      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (htbc ▸ hu_in_t b hb_lt))))
                      · exact mem_union_right _ hSb'
                have h1 := card_union_le ((tAt cc).1 ∪ usedW L c v₀ Nb γ) (extraNbrs v₀ Nb (uAt cc))
                have h2 := card_le_card hsub
                have h3 := card_union_le ((tAt cc).1 ∪ SCol L c γ ∪ {w γ} ∪ Sa) Sb
                have h4 := card_union_le ((tAt cc).1 ∪ SCol L c γ ∪ {w γ}) Sa
                have h5 := card_union_le ((tAt cc).1 ∪ SCol L c γ) {w γ}
                have h6 := card_union_le (tAt cc).1 (SCol L c γ)
                rw [card_singleton] at h5; omega)
            refine hwrap Nc hPc (fun i hi => ((hothc i hi).trans (hothb i hi)).trans (hotha i hi)) fun u hu => ?_
            have hle_hit := htot_le_hit u hu
            rw [hfilt_split, sum_insert hγ_not_prev] at hle_hit ⊢
            have hsz_γ : sz1ExtraHit γ u = (if a = u then 1 else 0) + (if b = u then 1 else 0) + (if cc = u then 1 else 0) := by
              dsimp only [sz1ExtraHit]; rw [if_pos hsz1, hk]; rfl
            rw [hsz_γ] at hle_hit ⊢
            by_cases hua : a = u
            · subst hua; have hba : b ≠ a := by omega
              have hca : cc ≠ a := by omega
              simp only [ite_true, if_neg hba, if_neg hca, Nat.add_zero] at hle_hit ⊢
              have := hdeg_k a ha_lt; have := hmonob (uAt a); have := hmonoc (uAt a); rcases hda' with h | h <;> omega
            · by_cases hub : b = u
              · subst hub; have hcb : cc ≠ b := by omega
                simp only [if_neg hua, ite_true, if_neg hcb, Nat.zero_add, Nat.add_zero] at hle_hit ⊢
                have := (hdeg_k b hb_lt).trans (hmonoa (uAt b)); have := hmonoc (uAt b); rcases hdb' with h | h <;> omega
              · by_cases huc : cc = u
                · subst huc; simp only [if_neg hua, if_neg hub, ite_true, Nat.zero_add] at hle_hit ⊢
                  have := ((hdeg_k cc hc_lt).trans (hmonoa (uAt cc))).trans (hmonob (uAt cc)); rcases hdc' with h | h <;> omega
                · simp only [if_neg hua, if_neg hub, if_neg huc, Nat.add_zero, Nat.zero_add]
                  exact (((hdeg_k u hu).trans (hmonoa (uAt u))).trans (hmonob (uAt u))).trans (hmonoc (uAt u))
          · have := hok.1; omega
          · exact False.elim hok
      · refine ⟨N, hP, fun i hi h1 => hN_ge i (by omega) h1, fun u hu => ?_⟩
        rw [hfilt_split, sum_insert hγ_not_prev]
        dsimp only [sz1ExtraHit]; rw [if_neg hsz1, Nat.zero_add]; exact hdeg_k u hu
  obtain ⟨N4, hP4, _, hdeg_N4⟩ := hStage4 5 (le_refl 5)
  have hhit_fin : ∀ u < r, hit u ≤ deg (extraEdges v₀ N4) (uAt u) := by
    intro u hu
    have h1 := hdeg_N4 u hu
    have huniv : ((univ : Finset (Fin 5)).filter fun γ => γ.val < 5) = univ := by
      ext γ; simp
    rw [huniv] at h1
    have hall := hhit_all_eq u hu
    omega
  have hdeg4 := deg_of_partial_seed hsize hlin hcov hmax hv₀ hw_inj (fun γ => hW_ne0 _ (hwW γ)) hP4
  have hdeg_uAt : ∀ u < r, deg (PSet L \ Absorbed N4) (uAt u) = 8 - deg (extraEdges v₀ N4) (uAt u) := fun u hu => by
    have h1 := hdeg4.2 ⟨c0 u, hc0_lt u hu⟩
    rw [hw_c0 u hu, hu_deg1 u hu] at h1; omega
  refine color_of_k5_star_plan hsize hlin hcov hmax hv₀ hW hc hP4.compat (by omega) ?_ ?_
  · intro v hdv
    obtain ⟨u, hu, rfl⟩ := hR1_surj v hdv
    have := hdeg_uAt u hu; have := hhit_fin u hu; have := (hhit_le2 u hu).1; omega
  · have hsub : (univ.filter fun v : Point => deg (TSet L) v = 1 ∧ deg (PSet L \ Absorbed N4) v = 7) ⊆
        ((List.range r).filter fun u => hit u == 1).toFinset.image uAt := by
      intro v hv
      obtain ⟨_, hdv, hde7⟩ := mem_filter.mp hv
      obtain ⟨u, hu, rfl⟩ := hR1_surj v hdv
      have := hdeg_uAt u hu; have := hhit_fin u hu; have := (hhit_le2 u hu).1
      have hhit1 : hit u = 1 := by omega
      exact mem_image.mpr ⟨u, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hu, beq_iff_eq.mpr hhit1⟩), rfl⟩
    calc _ ≤ (((List.range r).filter fun u => hit u == 1).toFinset.image uAt).card := card_le_card hsub
      _ ≤ ((List.range r).filter fun u => hit u == 1).toFinset.card := card_image_le
      _ ≤ ((List.range r).filter fun u => hit u == 1).length := List.toFinset_card_le _
      _ ≤ 1 := hhitV.2
private lemma colorable_of_five_col_m89 {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hcov : ∀ i j : Point, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hW : ∀ v : Point, v ≠ v₀ → 1 ≤ deg (TSet L) v)
    (hm8 : 8 ≤ (TSet L).card) (hm9 : (TSet L).card ≤ 9)
    {c₀ : ↑(TSet L) → Fin 5} (hc₀ : ∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c₀ A ≠ c₀ B) :
    Colorable L := by
  obtain ⟨p, c, hp, hpm, hc, hprof⟩ := rebalance_five_col hmax hsupp hm8 hm9 hc₀
  let W := (TSet L).biUnion id
  let R1 := W.filter fun v => deg (TSet L) v = 1
  by_cases hr1 : R1.card ≤ 1
  · exact colorable_of_five_col_r0_r1 hsize hlin hcov hmax hsupp hv₀ hW hp hc hprof hr1
  · have hr_ge2 : 2 ≤ R1.card := by omega
    have hr_le : R1.card ≤ profMaxR1 p := by
      have hb := card_R1_le_of_m89 hlin hmax hsupp hm8
      dsimp only [profMaxR1]
      have h8 : (TSet L).card = 8 ↔ p < 2 := by
        rw [← hpm]; dsimp only [profM]; split_ifs <;> omega
      split_ifs at hb with h8'
      · rw [if_pos (h8.mp h8')]; exact hb
      · rw [if_neg (fun h => h8' (h8.mpr h))]; exact hb
    let T1 : Finset ↑(TSet L) := (TSet L).attach.filter fun A => (A.1 ∩ R1).Nonempty
    let Te (e : Nat × Nat) : Finset ↑(TSet L) :=
      T1.filter fun A => (A.1 ∩ R1).card = e.1 ∧ (c A).val = e.2
    let tList : List ↑(TSet L) := elems15.flatMap fun e => (Te e).toList
    let gs : List (Nat × Nat) := elems15.flatMap fun e => List.replicate (Te e).card e
    let vList : List Point := tList.flatMap fun A => (A.1 ∩ R1).toList
    have hgs_eq : gs = tList.map fun A => ((A.1 ∩ R1).card, (c A).val) := by
      dsimp only [gs, tList]
      rw [List.map_flatMap]
      refine List.flatMap_congr fun e _ => ?_
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      rw [List.getElem_replicate, List.getElem_map]
      have hi_len : i < (Te e).toList.length := by simpa [length_toList] using h1
      have hmem : (Te e).toList[i] ∈ Te e := mem_toList.mp (List.getElem_mem hi_len)
      obtain ⟨_, hk, hc'⟩ := mem_filter.mp hmem
      exact Prod.ext hk.symm hc'.symm
    have hA_in_Te : ∀ A ∈ T1, ∃ e ∈ elems15, A ∈ Te e := by
      intro A hA
      have hpos : 1 ≤ (A.1 ∩ R1).card := card_pos.mpr (mem_filter.mp hA).2
      have hle3 : (A.1 ∩ R1).card ≤ 3 := (card_le_card inter_subset_left).trans (triple_card_eq3 hmax A.2).le
      have hc5 : (c A).val < 5 := (c A).isLt
      refine ⟨((A.1 ∩ R1).card, (c A).val), ?_, mem_filter.mpr ⟨hA, rfl, rfl⟩⟩
      generalize (A.1 ∩ R1).card = k at hpos hle3
      generalize (c A).val = col at hc5
      interval_cases k <;> interval_cases col <;> decide
    have htList_nd : tList.Nodup := by
      refine list_nodup_flatMap_disj (by decide : elems15.Nodup) (fun e _ => nodup_toList _) ?_
      intro e1 _ e2 _ hne A h1 h2
      have hm1 := (mem_filter.mp (mem_toList.mp h1)).2
      have hm2 := (mem_filter.mp (mem_toList.mp h2)).2
      exact hne (Prod.ext (hm1.1.symm.trans hm2.1) (hm1.2.symm.trans hm2.2))
    have htList_mem : ∀ A : ↑(TSet L), A ∈ tList ↔ A ∈ T1 := fun A => by
      simp only [tList, List.mem_flatMap, mem_toList]
      constructor
      · rintro ⟨e, _, hA⟩; exact (mem_filter.mp hA).1
      · intro hA; exact hA_in_Te A hA
    have htList_len : tList.length = T1.card := by
      rw [← List.toFinset_card_of_nodup htList_nd]; congr 1; ext A; simp [htList_mem]
    have hvList_nd : vList.Nodup := by
      refine list_nodup_flatMap_disj htList_nd (fun A _ => nodup_toList _) ?_
      intro A _ B _ hAB v h1 h2
      obtain ⟨hvA, hvR1⟩ := mem_inter.mp (mem_toList.mp h1)
      obtain ⟨hvB, _⟩ := mem_inter.mp (mem_toList.mp h2)
      have hdv : deg (TSet L) v = 1 := (mem_filter.mp hvR1).2
      have hle1 : ((TSet L).filter fun b => v ∈ b).card ≤ 1 := by change deg (TSet L) v ≤ 1; omega
      exact hAB (Subtype.ext (card_le_one.mp hle1 _
        (mem_filter.mpr ⟨A.2, hvA⟩) _ (mem_filter.mpr ⟨B.2, hvB⟩)))
    have hvList_mem : ∀ v : Point, v ∈ vList ↔ v ∈ R1 := fun v => by
      simp only [vList, List.mem_flatMap, mem_toList, mem_inter]
      constructor
      · rintro ⟨_, _, _, hvR1⟩; exact hvR1
      · intro hvR1
        have hdv : deg (TSet L) v = 1 := (mem_filter.mp hvR1).2
        have htpos : 0 < ((TSet L).filter fun b => v ∈ b).card := by change 0 < deg (TSet L) v; omega
        obtain ⟨t, ht⟩ := card_pos.mp htpos
        obtain ⟨htT, hvt⟩ := mem_filter.mp ht
        refine ⟨⟨t, htT⟩, (htList_mem ⟨t, htT⟩).mpr (mem_filter.mpr ⟨mem_attach _ _, ⟨v, mem_inter.mpr ⟨hvt, hvR1⟩⟩⟩), hvt, hvR1⟩
    have hvList_len : vList.length = R1.card := by
      rw [← List.toFinset_card_of_nodup hvList_nd]; congr 1; ext v; simp [hvList_mem]
    have hgs_sum : (gs.map Prod.fst).sum = R1.card := by
      rw [← hvList_len, hgs_eq]
      dsimp only [vList]
      rw [List.length_flatMap, List.map_map]
      congr 1; refine List.map_congr_left fun A _ => ?_; simp [length_toList]
    have hgs_in_gen : gs ∈ genStates elems15 R1.card := by
      rw [← hgs_sum]
      exact mem_genStatesGo elems15 (fun e => (Te e).card) _ (by decide) (le_refl _)
    have hvalid : validState p gs = true := by
      unfold validState
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
        Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, hgs_sum]
      have hng : gs.length = T1.card := by rw [hgs_eq, List.length_map, htList_len]
      have hccnt : ∀ col < 5, (gs.filter fun x => x.2 == col).length ≤ profSz p col := by
        intro col hcol
        have hflt : (gs.filter fun x => x.2 == col).length =
            (tList.filter fun A => (c A).val == col).length := by
          rw [hgs_eq, List.filter_map, List.length_map]; rfl
        rw [hflt, ← List.toFinset_card_of_nodup (htList_nd.filter _), ← hprof ⟨col, hcol⟩]
        refine card_le_card fun A hA => ?_
        have hA' := List.mem_filter.mp (List.mem_toFinset.mp hA)
        exact mem_filter.mpr ⟨mem_attach _ _, Fin.ext (beq_iff_eq.mp hA'.2)⟩
      have h64 : R1.card = 5 → profM p - T1.card ≤ 4 := by
        intro hr5
        let U := W \ R1
        have hU6 : U.card = 6 := by
          have hsub : R1 ⊆ W := filter_subset _ _
          rw [card_sdiff_of_subset hsub, hsupp, hr5]
        let T0 : Space := (TSet L).filter fun t => t ⊆ U
        have hT0_le4 : T0.card ≤ 4 := six_pts_le_four_triples
          (fun t ht => triple_card_eq3 hmax (mem_filter.mp ht).1)
          (fun a ha b hb hab => hlin a (mem_filter.mp (mem_filter.mp ha).1).1 b (mem_filter.mp (mem_filter.mp hb).1).1 hab)
          (le_of_eq hU6)
          (fun x hx => by obtain ⟨t, ht, hxt⟩ := mem_biUnion.mp hx; exact (mem_filter.mp ht).2 hxt)
        have hT1_card : ((TSet L).filter fun t => (t ∩ R1).Nonempty).card = T1.card := by
          symm
          refine card_bij (fun A _ => A.1) (fun A hA => mem_filter.mpr ⟨A.2, (mem_filter.mp hA).2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun t ht => ⟨⟨t, (mem_filter.mp ht).1⟩,
              mem_filter.mpr ⟨mem_attach _ _, (mem_filter.mp ht).2⟩, rfl⟩)
        have hT0_eq : T0 = TSet L \ (TSet L).filter (fun t => (t ∩ R1).Nonempty) := by
          ext t; simp only [T0, U, mem_filter, mem_sdiff]
          constructor
          · rintro ⟨htT, htU⟩
            refine ⟨htT, fun ⟨_, v, hv⟩ => (mem_sdiff.mp (htU (mem_inter.mp hv).1)).2 (mem_inter.mp hv).2⟩
          · rintro ⟨htT, hnot⟩
            refine ⟨htT, fun v hvt => mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨t, mem_filter.mpr htT, hvt⟩, fun hvR1 =>
              hnot ⟨htT, ⟨v, mem_inter.mpr ⟨hvt, hvR1⟩⟩⟩⟩⟩
        rw [hT0_eq, card_sdiff_of_subset (filter_subset _ _), hT1_card, ← hpm] at hT0_le4
        exact hT0_le4
      refine ⟨⟨⟨⟨⟨hr_ge2, hr_le⟩, ?_⟩, hccnt⟩, ?_⟩, ?_⟩
      · by_cases hr5 : R1.card = 5
        · right; rw [hng]; exact h64 hr5
        · left; exact beq_false_of_ne hr5
      · intro col hcol
        by_cases h3 : profSz p col = 3
        · right
          let γ : Fin 5 := ⟨col, hcol⟩
          have hout_eq : ((gs.filter fun x => x.2 != col).map Prod.fst).sum =
              (R1 \ SCol L c γ).card := by
            have h1 : ((gs.filter fun x => x.2 != col).map Prod.fst).sum =
                ((tList.filter fun A => (c A).val != col).flatMap fun A => (A.1 ∩ R1).toList).length := by
              rw [hgs_eq, List.filter_map, List.map_map, List.length_flatMap]
              congr 1; refine List.map_congr_left fun A _ => ?_; simp [length_toList]
            rw [h1]
            have hnd : ((tList.filter fun A => (c A).val != col).flatMap fun A => (A.1 ∩ R1).toList).Nodup :=
              list_nodup_flatMap_disj (htList_nd.filter _) (fun _ _ => nodup_toList _) (fun A _ B _ hAB v h1 h2 => by
                obtain ⟨hvA, hvR1⟩ := mem_inter.mp (mem_toList.mp h1)
                obtain ⟨hvB, _⟩ := mem_inter.mp (mem_toList.mp h2)
                have hdv : deg (TSet L) v = 1 := (mem_filter.mp hvR1).2
                have hle1 : ((TSet L).filter fun b => v ∈ b).card ≤ 1 := by change deg (TSet L) v ≤ 1; omega
                exact hAB (Subtype.ext (card_le_one.mp hle1 _
                  (mem_filter.mpr ⟨A.2, hvA⟩) _ (mem_filter.mpr ⟨B.2, hvB⟩))))
            rw [← List.toFinset_card_of_nodup hnd]; congr 1; ext v
            simp only [List.mem_toFinset, List.mem_flatMap, List.mem_filter, mem_toList, mem_inter,
              mem_sdiff, bne_iff_ne]
            constructor
            · rintro ⟨A, ⟨_, hAne⟩, hvA, hvR1⟩
              refine ⟨hvR1, fun hvS => ?_⟩
              obtain ⟨B, hB, hvB⟩ := mem_biUnion.mp hvS
              have hdv : deg (TSet L) v = 1 := (mem_filter.mp hvR1).2
              have hle1 : ((TSet L).filter fun b => v ∈ b).card ≤ 1 := by change deg (TSet L) v ≤ 1; omega
              have hAB : A = B := Subtype.ext (card_le_one.mp hle1 _
                (mem_filter.mpr ⟨A.2, hvA⟩) _ (mem_filter.mpr ⟨B.2, hvB⟩))
              exact hAne (by rw [hAB, (mem_filter.mp hB).2])
            · rintro ⟨hvR1, hvnotS⟩
              have hv := (hvList_mem v).mpr hvR1
              obtain ⟨A, hAt, hvA⟩ := List.mem_flatMap.mp hv
              obtain ⟨hvA', _⟩ := mem_inter.mp (mem_toList.mp hvA)
              refine ⟨A, ⟨hAt, fun heq => hvnotS (mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨mem_attach _ _, Fin.ext heq⟩, hvA'⟩)⟩, hvA', hvR1⟩
          rw [hout_eq]
          have hsub : R1 \ SCol L c γ ⊆ W \ SCol L c γ := sdiff_subset_sdiff (filter_subset _ _) (Subset.refl _)
          have hS9 : (SCol L c γ).card = 9 := by rw [SCol_card hmax hc γ, hprof γ, h3]
          calc (R1 \ SCol L c γ).card ≤ (W \ SCol L c γ).card := card_le_card hsub
            _ = W.card - (SCol L c γ).card := card_sdiff_of_subset (SCol_sub_W c γ)
            _ = 2 := by rw [hsupp, hS9]
        · left; exact beq_false_of_ne h3
      · by_cases hr5 : R1.card = 5
        · right
          have hT1_ge4 : 4 ≤ T1.card := by
            have := h64 hr5
            have hm8' : profM p = 8 := by
              have : p < 2 := by
                by_contra hge2; dsimp only [profMaxR1] at hr_le; rw [if_neg hge2] at hr_le; omega
              simp [profM, this]
            omega
          cases hgs_c : gs with
          | nil => rw [hgs_c] at hng; simp at hng; omega
          | cons g0 rest =>
            simp only [List.any_eq_true, bne_iff_ne]
            by_contra hall; push Not at hall
            have hcol_lt : g0.2 < 5 := by
              have hm : g0 ∈ gs := hgs_c ▸ by simp
              rw [hgs_eq] at hm
              obtain ⟨A, _, rfl⟩ := List.mem_map.mp hm
              exact (c A).isLt
            have hflt_all : (gs.filter fun x => x.2 == g0.2) = gs := by
              refine List.filter_eq_self.mpr fun x hx => beq_iff_eq.mpr (hall x (hgs_c ▸ hx))
            have hle3 := hccnt g0.2 hcol_lt
            rw [hflt_all, hng] at hle3
            have hp3 : profSz p g0.2 ≤ 3 := by
              generalize g0.2 = col at hcol_lt
              interval_cases p <;> interval_cases col <;> decide
            omega
        · left; exact beq_false_of_ne hr5
    obtain ⟨pl, hvp⟩ := exists_plan_of_validState hp (by rw [hgs_sum]; exact hgs_in_gen) hvalid
    obtain ⟨hexp_len, halign⟩ := expandGs_align R1 c 0 tList
    rw [← hgs_eq] at hexp_len halign
    have hT_ne : (TSet L).Nonempty := card_pos.mp (by omega)
    let defA : ↑(TSet L) := ⟨hT_ne.choose, hT_ne.choose_spec⟩
    let uAt (i : ℕ) : Point := vList.getD i v₀
    let tAt (i : ℕ) : ↑(TSet L) := tList.getD ((expandGs 0 gs).getD i (0, 0)).1 defA
    refine realize_plan_m89 hsize hlin hcov hmax hsupp hv₀ hW hp hpm hc hprof hvp
      R1.card (hexp_len.symm.trans hvList_len) uAt tAt ?_ ?_ ?_ ?_ ?_ ?_
    · intro i hi j hj heq
      have hi' : i < vList.length := hvList_len.symm ▸ hi
      have hj' : j < vList.length := hvList_len.symm ▸ hj
      dsimp only [uAt] at heq
      rw [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at heq
      exact (List.Nodup.getElem_inj_iff hvList_nd).mp heq
    · intro i hi
      have hi' : i < vList.length := hvList_len.symm ▸ hi
      dsimp only [uAt]; rw [List.getD_eq_getElem _ _ hi']
      exact (hvList_mem _).mp (List.getElem_mem hi')
    · intro v hdv
      have hvR1 : v ∈ R1 := by
        have htpos : 0 < ((TSet L).filter fun b => v ∈ b).card := by change 0 < deg (TSet L) v; omega
        obtain ⟨t, ht⟩ := card_pos.mp htpos
        exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨t, (mem_filter.mp ht).1, (mem_filter.mp ht).2⟩, hdv⟩
      obtain ⟨i, hi', hvi⟩ := List.getElem_of_mem ((hvList_mem v).mpr hvR1)
      exact ⟨i, hvList_len ▸ hi', by dsimp only [uAt]; rw [List.getD_eq_getElem _ _ hi', hvi]⟩
    · intro i hi
      have hi' : i < vList.length := hvList_len.symm ▸ hi
      obtain ⟨j, hj, hpj, _, hmem⟩ := halign i hi'
      dsimp only [uAt, tAt]
      rw [List.getD_eq_getElem _ _ hi', hpj, Nat.zero_add, List.getD_eq_getElem _ _ hj]
      exact (mem_inter.mp hmem).1
    · intro i hi j hj
      have hi' : i < vList.length := hvList_len.symm ▸ hi
      have hj' : j < vList.length := hvList_len.symm ▸ hj
      obtain ⟨ji, hji, hpi, _, _⟩ := halign i hi'
      obtain ⟨jj, hjj, hpj, _, _⟩ := halign j hj'
      dsimp only [tAt]
      rw [hpi, hpj, Nat.zero_add, Nat.zero_add, List.getD_eq_getElem _ _ hji, List.getD_eq_getElem _ _ hjj]
      exact (List.Nodup.getElem_inj_iff htList_nd).symm
    · intro i hi
      have hi' : i < vList.length := hvList_len.symm ▸ hi
      obtain ⟨ji, hji, hpi, hci, _⟩ := halign i hi'
      dsimp only [tAt]
      rw [hpi, Nat.zero_add, List.getD_eq_getElem _ _ hji, hci]
private lemma colorable_of_six_clique {L : Space}
    (hsize : ∀ a ∈ L, 2 ≤ a.card) (hlin : Linear L)
    (hmax : ∀ b ∈ L, b.card ≤ 3)
    (hsupp : ((TSet L).biUnion id).card = 11)
    {v₀ : Point} (hv₀ : deg (TSet L) v₀ = 0)
    (hm9 : (TSet L).card ≤ 9)
    {a b c d e f g : Point}
    (hnd7 : ([a, b, c, d, e, f, g] : List Point).Nodup)
    (hFsub : ({{a, b, c}, {a, d, e}, {a, f, g}, {b, d, f}, {b, e, g}, {c, d, g}} : Space) ⊆ TSet L) :
    Colorable L := by
  let W := (TSet L).biUnion id
  let L7 : List Point := [a, b, c, d, e, f, g]
  let S7 : Block := L7.toFinset
  have hS7_card : S7.card = 7 := by rw [List.toFinset_card_of_nodup hnd7]; rfl
  have hS7_sub : S7 ⊆ W := by
    intro x hx
    have hx' : x ∈ L7 := List.mem_toFinset.mp hx
    simp only [L7, List.mem_cons, List.not_mem_nil, or_false] at hx'
    rcases hx' with hx | hx | hx | hx | hx | hx | hx
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, b, c}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, d, e}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, d, e}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, f, g}, hFsub (by simp), by simp⟩
    · rw [hx]; exact mem_biUnion.mpr ⟨{a, f, g}, hFsub (by simp), by simp⟩
  have hv₀_notW : v₀ ∉ W := fun h => by
    obtain ⟨t, ht, hv₀t⟩ := mem_biUnion.mp h
    have : 0 < deg (TSet L) v₀ := card_pos.mpr ⟨t, mem_filter.mpr ⟨ht, hv₀t⟩⟩; omega
  let R4 : List Point := (W \ S7).toList
  have hR4_len : R4.length = 4 := by
    rw [length_toList, card_sdiff_of_subset hS7_sub, hsupp, hS7_card]
  have hR4_nd : R4.Nodup := nodup_toList _
  let all12 : List Point := L7 ++ R4 ++ [v₀]
  have hall12_len : all12.length = 12 := by simp [all12, L7, hR4_len]
  have hall12_nd : all12.Nodup := by
    have hnd11 : (L7 ++ R4).Nodup := by
      rw [List.nodup_append]
      refine ⟨hnd7, hR4_nd, fun x hx y hy heq => ?_⟩
      subst heq
      have hy' := mem_sdiff.mp (mem_toList.mp hy)
      exact hy'.2 (List.mem_toFinset.mpr hx)
    rw [List.nodup_append]
    refine ⟨hnd11, List.nodup_singleton v₀, fun x hx y hy heq => ?_⟩
    subst heq; rw [List.mem_singleton.mp hy] at hx
    rcases List.mem_append.mp hx with h7 | h4
    · exact hv₀_notW (hS7_sub (List.mem_toFinset.mpr h7))
    · exact hv₀_notW (mem_sdiff.mp (mem_toList.mp h4)).1
  let fwd : Point → Point := fun i => all12[i.val]'(hall12_len.symm ▸ i.isLt)
  have hfwd_inj : Function.Injective fwd := fun i j heq =>
    Fin.ext ((List.Nodup.getElem_inj_iff hall12_nd).mp heq)
  let σ : Equiv.Perm Point := (Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)).symm
  have hσ_fwd : ∀ i : Point, σ (fwd i) = i := fun i =>
    Equiv.symm_apply_apply (Equiv.ofBijective fwd (Finite.injective_iff_bijective.mp hfwd_inj)) i
  have hσ0 : σ a = 0 := hσ_fwd 0
  have hσ1 : σ b = 1 := hσ_fwd 1
  have hσ2 : σ c = 2 := hσ_fwd 2
  have hσ3 : σ d = 3 := hσ_fwd 3
  have hσ4 : σ e = 4 := hσ_fwd 4
  have hσ5 : σ f = 5 := hσ_fwd 5
  have hσ6 : σ g = 6 := hσ_fwd 6
  have hσ11 : σ v₀ = 11 := by
    have h11 : fwd 11 = v₀ := by
      dsimp only [fwd, all12]
      rw [List.getElem_append_right (by simp [L7, hR4_len])]
      simp [L7, hR4_len]
    rw [← h11]; exact hσ_fwd 11
  let mapB : Block → Block := fun B => B.map σ.toEmbedding
  have hmapB_inj : Function.Injective mapB := Finset.map_injective σ.toEmbedding
  let L' : Space := L.image mapB
  have hT'_eq : L'.filter (fun B => 3 ≤ B.card) = (TSet L).image mapB := by
    ext B; simp only [L', TSet, mem_filter, mem_image]
    constructor
    · rintro ⟨⟨A, hAL, rfl⟩, h3⟩; exact ⟨A, ⟨hAL, by simpa [mapB] using h3⟩, rfl⟩
    · rintro ⟨A, ⟨hAL, h3⟩, rfl⟩; exact ⟨⟨A, hAL, rfl⟩, by simpa [mapB] using h3⟩
  have hsub_fano1 : E19Fano1Cert.stateOf12 E19Fano1Cert.fano1Masks ⊆ L'.filter (fun B => 3 ≤ B.card) := by
    rw [hT'_eq]
    intro B hB
    have hB_cases : B = {0, 1, 2} ∨ B = {0, 3, 4} ∨ B = {0, 5, 6} ∨ B = {1, 3, 5} ∨ B = {1, 4, 6} ∨ B = {2, 3, 6} := by
      have hdec : E19Fano1Cert.stateOf12 E19Fano1Cert.fano1Masks =
          {{0, 1, 2}, {0, 3, 4}, {0, 5, 6}, {1, 3, 5}, {1, 4, 6}, {2, 3, 6}} := by decide
      rw [hdec] at hB; simpa [mem_insert, mem_singleton] using hB
    rcases hB_cases with rfl | rfl | rfl | rfl | rfl | rfl
    · exact mem_image.mpr ⟨{a, b, c}, hFsub (by simp), by simp [mapB, hσ0, hσ1, hσ2]⟩
    · exact mem_image.mpr ⟨{a, d, e}, hFsub (by simp), by simp [mapB, hσ0, hσ3, hσ4]⟩
    · exact mem_image.mpr ⟨{a, f, g}, hFsub (by simp), by simp [mapB, hσ0, hσ5, hσ6]⟩
    · exact mem_image.mpr ⟨{b, d, f}, hFsub (by simp), by simp [mapB, hσ1, hσ3, hσ5]⟩
    · exact mem_image.mpr ⟨{b, e, g}, hFsub (by simp), by simp [mapB, hσ1, hσ4, hσ6]⟩
    · exact mem_image.mpr ⟨{c, d, g}, hFsub (by simp), by simp [mapB, hσ2, hσ3, hσ6]⟩
  have hsize' : ∀ B ∈ L', 2 ≤ B.card := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; simpa [mapB] using hsize A hA
  have hlin' : ∀ B1 ∈ L', ∀ B2 ∈ L', B1 ≠ B2 → (B1 ∩ B2).card ≤ 1 := by
    intro B1 h1 B2 h2 hne
    obtain ⟨A1, hA1, rfl⟩ := mem_image.mp h1
    obtain ⟨A2, hA2, rfl⟩ := mem_image.mp h2
    have hAne : A1 ≠ A2 := fun h => hne (h ▸ rfl)
    have hinter : mapB A1 ∩ mapB A2 = mapB (A1 ∩ A2) := (Finset.map_inter (f := σ.toEmbedding) A1 A2).symm
    rw [hinter, show (mapB (A1 ∩ A2)).card = (A1 ∩ A2).card from card_map _]
    exact hlin A1 hA1 A2 hA2 hAne
  have hmax' : ∀ B ∈ L', B.card ≤ 3 := by
    intro B hB; obtain ⟨A, hA, rfl⟩ := mem_image.mp hB; simpa [mapB] using hmax A hA
  have hdom' : ∀ B ∈ L', 3 ≤ B.card → ∀ x ∈ B, x.val < 11 := by
    intro B hB h3 x hx
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hA3 : 3 ≤ A.card := by simpa [mapB] using h3
    obtain ⟨y, hyA, rfl⟩ := mem_map.mp hx
    have hyW : y ∈ W := mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, hA3⟩, hyA⟩
    have hyne : y ≠ v₀ := fun h => hv₀_notW (h ▸ hyW)
    have hσne : σ y ≠ 11 := fun h => hyne (σ.injective (h.trans hσ11.symm))
    have hlt12 : (σ y).val < 12 := (σ y).isLt
    have hne11 : (σ y).val ≠ 11 := fun h => hσne (Fin.ext h)
    exact Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt12) hne11
  have hm9' : (L'.filter fun B => 3 ≤ B.card).card ≤ 9 := by
    rw [hT'_eq, card_image_of_injective _ hmapB_inj]; exact hm9
  obtain ⟨c', hc'⟩ := E19Fano1Cert.color_of_canonical_fano1 L' hsize' hlin' hmax' hdom' hsub_fano1 hm9'
  refine ⟨fun A => c' ⟨mapB A.1, mem_image.mpr ⟨A.1, A.2, rfl⟩⟩, ?_⟩
  intro A B hAB hmeet
  refine hc' _ _ (fun h => hAB (Subtype.ext (hmapB_inj (congrArg Subtype.val h)))) ?_
  change (mapB A.1 ∩ mapB B.1).Nonempty
  rw [← Finset.map_inter]; exact hmeet.map
end E19H2H4H1Part3
theorem OMA.solution :
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H4_R1.H1 := by
  intro L hsetup hm8 hm9
  rcases hsetup with ⟨hsize, hlin, hcov, hmax, _, hsupp, _, _, _⟩
  have hlinT : E19H2H4H1Part2.Linear (E19H2H4H1Part3.TSet L) := fun a ha b hb hne =>
    hlin a (Finset.mem_filter.mp ha).1 b (Finset.mem_filter.mp hb).1 hne
  have h3T : ∀ t ∈ E19H2H4H1Part3.TSet L, t.card = 3 := fun t ht => by
    have h1 := (Finset.mem_filter.mp ht).2
    have h2 := hmax t (Finset.mem_filter.mp ht).1
    omega
  obtain ⟨v₀, hv₀, hW⟩ := E19H2H4H1Part3.exists_cone hsize hlin hcov hmax hsupp
  rcases E19H2H4H1Part2.five_colorable_or_six_clique hlinT h3T hsupp hm9 with
    ⟨c, hc⟩ | ⟨F, hFT, hF6, hFcl⟩
  · exact E19H2H4H1Part3.colorable_of_five_col_m89 hsize hlin hcov
      hmax hsupp hv₀ (fun v hv => (hW v hv).1) hm8 hm9 hc
  · have hFlin : E19H2H4H1Part2.Linear F := fun a ha b hb => hlinT a (hFT ha) b (hFT hb)
    have hF3 : ∀ t ∈ F, t.card = 3 := fun t ht => h3T t (hFT ht)
    obtain ⟨a, b, c, d, e, f, g, hnd7, hFeq⟩ := E19H2H4H1Part2.six_clique_is_fano1 hFlin hF3 hFcl hF6
    exact E19H2H4H1Part3.colorable_of_six_clique hsize hlin hmax
      hsupp hv₀ hm9 hnd7 (hFeq ▸ hFT)
